module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Agustín Martínez, "On the
   Existence and Uniqueness of Symmetric Structures Generating Complete Ordered Pairs",
   arXiv:2506.16414, https://arxiv.org/abs/2506.16414. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration
public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPermMatrix
public import Papers.arxiv_2506_16414.PermutatorConstruction

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Deterministic Sudoku Construction from Reduced Odd-Order Permutators

Formalization of the odd-order permutator reduction `β'_π` obtained by deleting the last row
and column of `β_π` of even order `n + 1` and completing the resulting empty column, conjugation
to `finRotate n`, full cycle order `n`, iterative Latin square generation, row-block interleaving
into `m^2 × m^2` Sudoku boards for arbitrary odd block order `m ≥ 3`, explicit `9 × 9`
verifications, symbol-relabeling families, and Dahl's S-permutation decomposition bridge, under
standard Lean axioms.

## Main declarations

- `reducedBetaPerm`, `reducedBetaPerm_val`, `reducedBetaPerm_symm_val`, `reducedBetaPermMatrix`,
  `reducedBetaPermMatrix_def`, `reducedBetaPermMatrix_apply`, `reducedBetaPermMatrix_row_sum`,
  `reducedBetaPermMatrix_col_sum`, `betaPermMatrix_submatrix_castSucc_apply`,
  `betaPermMatrix_submatrix_castSucc_col_sum`, `reducedBetaPermMatrix_eq_submatrix_castSucc`,
  `reducedBetaPermMatrix_eq_submatrix_castSucc_add`, `reducedBetaPermMatrix_nine_eq`: odd-order
  permutator reduction `β'_π` from `β_π` of order `n + 1` and explicit `9 × 9` verification.
- `oddCycleEquiv`, `oddCycleEquiv_val`, `oddCycleEquiv_symm_val`, `oddCycleEquiv_reducedBetaPerm`,
  `reducedBetaPerm_eq_permCongr`, `orderOf_reducedBetaPerm`,
  `oddCycleEquiv_iterPermMatrix_reducedBetaPerm`, `isLatinSquare_iterPermMatrix_reducedBetaPerm`,
  `sudokuPreMatrixNine`, `sudokuPreMatrixNine_def`, `isLatinSquare_sudokuPreMatrixNine`,
  `sudokuPreMatrixNine_oneBased_eq`, `sudokuPreMatrixNine_eq_vecMul`: cycle conjugation of `β'_π`
  to `finRotate n`, full order `n`, iterative Latin square property, and `9 × 9` pre-matrix.
- `rowInterleavePerm`, `rowInterleavePerm_def`, `rowInterleavePerm_sudokuBlockEquiv`,
  `sudokuBoard`, `sudokuBoard_def`, `sudokuBoard_apply`, `sudokuBoard_apply_sudokuBlockEquiv`,
  `oddCycleEquiv_sudokuBoard_sudokuBlockEquiv`, `isSudokuMatrixFinSq_sudokuBoard`,
  `isSudokuMatrix_submatrix_sudokuBoard`, `exists_isSudokuMatrixFinSq_of_odd`,
  `sudokuBlockNine`, `sudokuBlockNineA`, `sudokuBlockNineB`, `sudokuBlockNineC`,
  `sudokuBlockNineA_oneBased_eq`, `sudokuBlockNineB_oneBased_eq`,
  `sudokuBlockNineC_oneBased_eq`, `sudokuBoardNine`, `sudokuBoardNine_def`,
  `sudokuBoardNine_apply_sudokuBlockEquiv`, `isSudokuMatrixFinSq_sudokuBoardNine`,
  `sudokuBoardNine_oneBased_eq`, `isSudokuMatrixFinSq_sudokuSymbolRelabel_sudokuBoard`,
  `sudokuSymbolRelabel_sudokuBoard_injective`, `card_sudokuSymbolRelabel_sudokuBoard_image`,
  `sudokuBoard_sPermDecomp`: row-block interleaving, universal Sudoku validity for all odd
  block orders `m ≥ 3`, explicit `9 × 9` blocks and board, symbol-relabeling family, and Dahl's
  S-permutation decomposition.

## Source correspondence

Formalizes Section 5 and Section 6 (`arXiv:2506.16414v1`):
- Section 5.2 (reduction `β_π^(10) ⇒ β'_π`): `reducedBetaPerm`, `reducedBetaPermMatrix`,
  `betaPermMatrix_submatrix_castSucc_apply`, `betaPermMatrix_submatrix_castSucc_col_sum`,
  `reducedBetaPermMatrix_eq_submatrix_castSucc`, `reducedBetaPermMatrix_nine_eq`.
- Section 5.2 (iterative Latin square `A_i = a · (β'_π)^(i - 1)`): `oddCycleEquiv`,
  `oddCycleEquiv_reducedBetaPerm`, `orderOf_reducedBetaPerm`,
  `oddCycleEquiv_iterPermMatrix_reducedBetaPerm`, `isLatinSquare_iterPermMatrix_reducedBetaPerm`,
  `sudokuPreMatrixNine`, `sudokuPreMatrixNine_oneBased_eq`, `sudokuPreMatrixNine_eq_vecMul`.
- Section 5.1, Section 5.2 & Section 6 (block interleaving `A_1, B_1, C_1, ...`, arbitrary odd
  block order `m ≥ 3`, symbol relabeling, and Dahl S-permutation decomposition):
  `rowInterleavePerm`, `sudokuBoard`, `isSudokuMatrixFinSq_sudokuBoard`,
  `isSudokuMatrix_submatrix_sudokuBoard`, `exists_isSudokuMatrixFinSq_of_odd`,
  `sudokuBlockNineA`, `sudokuBlockNineB`, `sudokuBlockNineC`, `sudokuBoardNine`,
  `isSudokuMatrixFinSq_sudokuBoardNine`, `sudokuBoardNine_oneBased_eq`,
  `isSudokuMatrixFinSq_sudokuSymbolRelabel_sudokuBoard`, `sudokuBoard_sPermDecomp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16414

open Matrix

/-! ### Odd-order permutator reduction `β'_π` -/

section ReducedPermutator

/-- Reduced odd-order permutator `β'_π` on `Fin n` for odd `n ≥ 3`, obtained from `betaPerm`
of order `n + 1` by deleting row and column `n` and redirecting `n - 2` to `n - 1`. -/
@[expose]
def reducedBetaPerm (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h0 : i.val = 0 then
      ⟨1, by omega⟩
    else if hpen : i.val + 2 = n then
      ⟨n - 1, by omega⟩
    else if hodd : i.val % 2 = 1 then
      ⟨i.val + 2, by have := Nat.odd_iff.mp hn; have := i.isLt; omega⟩
    else
      ⟨i.val - 2, by have := i.isLt; omega⟩
  invFun j :=
    if h1 : j.val = 1 then
      ⟨0, by omega⟩
    else if hlast : j.val + 1 = n then
      ⟨n - 2, by omega⟩
    else if hodd : j.val % 2 = 1 then
      ⟨j.val - 2, by have := j.isLt; omega⟩
    else
      ⟨j.val + 2, by have := Nat.odd_iff.mp hn; have := j.isLt; omega⟩
  left_inv i := by
    have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
    have hi : i.val < n := i.isLt
    have hto : ∀ x : Fin n,
        (if h0 : x.val = 0 then
          (⟨1, by omega⟩ : Fin n)
        else if hpen : x.val + 2 = n then
          ⟨n - 1, by omega⟩
        else if hodd : x.val % 2 = 1 then
          ⟨x.val + 2, by have := Nat.odd_iff.mp hn; have := x.isLt; omega⟩
        else
          ⟨x.val - 2, by have := x.isLt; omega⟩).val =
          if x.val = 0 then 1 else if x.val + 2 = n then n - 1
          else if x.val % 2 = 1 then x.val + 2 else x.val - 2 := by
      intro x; split_ifs <;> rfl
    have hinv : ∀ y : Fin n,
        (if h1 : y.val = 1 then
          (⟨0, by omega⟩ : Fin n)
        else if hlast : y.val + 1 = n then
          ⟨n - 2, by omega⟩
        else if hodd : y.val % 2 = 1 then
          ⟨y.val - 2, by have := y.isLt; omega⟩
        else
          ⟨y.val + 2, by have := Nat.odd_iff.mp hn; have := y.isLt; omega⟩).val =
          if y.val = 1 then 0 else if y.val + 1 = n then n - 2
          else if y.val % 2 = 1 then y.val - 2 else y.val + 2 := by
      intro y; split_ifs <;> rfl
    ext
    dsimp only
    rw [hinv, hto]
    split_ifs <;> omega
  right_inv j := by
    have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
    have hj : j.val < n := j.isLt
    have hto : ∀ x : Fin n,
        (if h0 : x.val = 0 then
          (⟨1, by omega⟩ : Fin n)
        else if hpen : x.val + 2 = n then
          ⟨n - 1, by omega⟩
        else if hodd : x.val % 2 = 1 then
          ⟨x.val + 2, by have := Nat.odd_iff.mp hn; have := x.isLt; omega⟩
        else
          ⟨x.val - 2, by have := x.isLt; omega⟩).val =
          if x.val = 0 then 1 else if x.val + 2 = n then n - 1
          else if x.val % 2 = 1 then x.val + 2 else x.val - 2 := by
      intro x; split_ifs <;> rfl
    have hinv : ∀ y : Fin n,
        (if h1 : y.val = 1 then
          (⟨0, by omega⟩ : Fin n)
        else if hlast : y.val + 1 = n then
          ⟨n - 2, by omega⟩
        else if hodd : y.val % 2 = 1 then
          ⟨y.val - 2, by have := y.isLt; omega⟩
        else
          ⟨y.val + 2, by have := Nat.odd_iff.mp hn; have := y.isLt; omega⟩).val =
          if y.val = 1 then 0 else if y.val + 1 = n then n - 2
          else if y.val % 2 = 1 then y.val - 2 else y.val + 2 := by
      intro y; split_ifs <;> rfl
    ext
    dsimp only
    rw [hto, hinv]
    by_cases h1 : j.val = 1
    · simp only [h1, ↓reduceIte]
    · by_cases hlast : j.val + 1 = n
      · have h0 : n - 2 ≠ 0 := by omega
        have hpen : n - 2 + 2 = n := by omega
        simp only [h1, hlast, h0, hpen, ↓reduceIte]
        omega
      · by_cases hodd : j.val % 2 = 1
        · have h0 : j.val - 2 ≠ 0 := by omega
          have hpen : j.val - 2 + 2 ≠ n := by omega
          have hodd' : (j.val - 2) % 2 = 1 := by omega
          simp only [h1, hlast, hodd, h0, hpen, hodd', ↓reduceIte]
          omega
        · have h0 : j.val + 2 ≠ 0 := by omega
          have hpen : j.val + 2 + 2 ≠ n := by omega
          have hodd' : (j.val + 2) % 2 ≠ 1 := by omega
          simp only [h1, hlast, hodd, h0, hpen, hodd', ↓reduceIte]
          omega

/-- Entrywise natural-number value of `reducedBetaPerm n hn hn3 i`. -/
lemma reducedBetaPerm_val {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (i : Fin n) :
    (reducedBetaPerm n hn hn3 i).val =
      if i.val = 0 then 1
      else if i.val + 2 = n then n - 1
      else if i.val % 2 = 1 then i.val + 2
      else i.val - 2 := by
  dsimp [reducedBetaPerm]
  split_ifs <;> rfl

/-- Entrywise natural-number value of `(reducedBetaPerm n hn hn3).symm j`. -/
lemma reducedBetaPerm_symm_val {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (j : Fin n) :
    ((reducedBetaPerm n hn hn3).symm j).val =
      if j.val = 1 then 0
      else if j.val + 1 = n then n - 2
      else if j.val % 2 = 1 then j.val - 2
      else j.val + 2 := by
  dsimp [reducedBetaPerm]
  split_ifs <;> rfl

/-- The `n × n` permutation matrix over `ℕ` associated with `reducedBetaPerm n hn hn3`. -/
@[expose]
def reducedBetaPermMatrix (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) : Matrix (Fin n) (Fin n) ℕ :=
  (reducedBetaPerm n hn hn3).toPEquiv.toMatrix

/-- Definitional unfolding of `reducedBetaPermMatrix`. -/
lemma reducedBetaPermMatrix_def (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) :
    reducedBetaPermMatrix n hn hn3 = (reducedBetaPerm n hn hn3).toPEquiv.toMatrix :=
  rfl

private lemma perm_toMatrix_apply' {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j = if σ i = j then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, eq_comm]

/-- Entrywise evaluation of `reducedBetaPermMatrix`. -/
@[simp, grind =]
lemma reducedBetaPermMatrix_apply {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (i j : Fin n) :
    reducedBetaPermMatrix n hn hn3 i j = if reducedBetaPerm n hn hn3 i = j then 1 else 0 :=
  perm_toMatrix_apply' (reducedBetaPerm n hn hn3) i j

/-- Each row of `reducedBetaPermMatrix n hn hn3` sums to `1`. -/
theorem reducedBetaPermMatrix_row_sum {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (i : Fin n) :
    ∑ j : Fin n, reducedBetaPermMatrix n hn hn3 i j = 1 := by
  simp only [reducedBetaPermMatrix_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Each column of `reducedBetaPermMatrix n hn hn3` sums to `1`. -/
theorem reducedBetaPermMatrix_col_sum {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (j : Fin n) :
    ∑ i : Fin n, reducedBetaPermMatrix n hn hn3 i j = 1 := by
  simp only [reducedBetaPermMatrix_apply, ← Equiv.eq_symm_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Deleting the last row and column of `betaPermMatrix (n + 1) hn1` agrees with
`reducedBetaPermMatrix n hn hn3` outside row `n - 2`, where it vanishes identically. -/
theorem betaPermMatrix_submatrix_castSucc_apply {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hn1 : Even (n + 1)) (i j : Fin n) :
    (betaPermMatrix (n + 1) hn1).submatrix Fin.castSucc Fin.castSucc i j =
      if i.val + 2 = n then 0 else reducedBetaPermMatrix n hn hn3 i j := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  rw [Matrix.submatrix_apply, betaPermMatrix_apply, reducedBetaPermMatrix_apply]
  by_cases hpen : i.val + 2 = n
  · simp only [hpen, ↓reduceIte]
    have hne : betaPerm (n + 1) hn1 i.castSucc ≠ j.castSucc := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [betaPerm_val] at hval
      simp only [Fin.val_castSucc] at hval
      split_ifs at hval <;> omega
    simp only [hne, ↓reduceIte]
  · simp only [hpen, ↓reduceIte]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, Fin.ext_iff, betaPerm_val, reducedBetaPerm_val]
    simp only [Fin.val_castSucc]
    split_ifs <;> omega

/-- Deleting the last row and column of `betaPermMatrix (n + 1) hn1` leaves column `n - 1`
empty (column sum `0`) and every other column with a unique `1` (column sum `1`). -/
theorem betaPermMatrix_submatrix_castSucc_col_sum {n : ℕ} (hn3 : 3 ≤ n)
    (hn1 : Even (n + 1)) (j : Fin n) :
    ∑ i : Fin n, (betaPermMatrix (n + 1) hn1).submatrix Fin.castSucc Fin.castSucc i j =
      if j.val + 1 = n then 0 else 1 := by
  have hcol := betaPermMatrix_col_sum hn1 j.castSucc
  rw [Fin.sum_univ_castSucc] at hcol
  have hlast : betaPermMatrix (n + 1) hn1 (Fin.last n) j.castSucc =
      if j.val + 1 = n then 1 else 0 := by
    rw [betaPermMatrix_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, betaPerm_val]
    simp only [Fin.val_last, Fin.val_castSucc]
    have hj : j.val < n := j.isLt
    split_ifs <;> omega
  simp only [Matrix.submatrix_apply]
  split_ifs at hlast ⊢ <;> omega

/-- Completing the empty column `(n - 1)` in row `(n - 2)` of the truncated
`betaPermMatrix (n + 1) hn1` yields `reducedBetaPermMatrix n hn hn3`. -/
theorem reducedBetaPermMatrix_eq_submatrix_castSucc {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hn1 : Even (n + 1)) :
    reducedBetaPermMatrix n hn hn3 =
      Matrix.of fun i j : Fin n ↦
        if i.val + 2 = n ∧ j.val + 1 = n then 1
        else (betaPermMatrix (n + 1) hn1).submatrix Fin.castSucc Fin.castSucc i j := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have hi : ∀ x : Fin n, x.val < n := fun x ↦ x.isLt
  ext i j
  rw [Matrix.of_apply, betaPermMatrix_submatrix_castSucc_apply hn hn3 hn1 i j]
  by_cases hpen : i.val + 2 = n
  · by_cases hj : j.val + 1 = n
    · have heq : reducedBetaPerm n hn hn3 i = j := by
        rw [Fin.ext_iff, reducedBetaPerm_val]
        have := hi i
        have := hi j
        split_ifs <;> omega
      simp only [reducedBetaPermMatrix_apply, heq, hpen, hj, and_self, ↓reduceIte]
    · have hne : reducedBetaPerm n hn hn3 i ≠ j := by
        intro h
        have hval := congrArg Fin.val h
        rw [reducedBetaPerm_val] at hval
        have := hi i
        split_ifs at hval <;> omega
      simp only [reducedBetaPermMatrix_apply, hpen, hj, hne, and_false, ↓reduceIte]
  · simp only [hpen, false_and, ↓reduceIte]

/-- Additive decomposition of `reducedBetaPermMatrix n hn hn3` as the `(n × n)` leading
principal submatrix of `betaPermMatrix (n + 1) hn1` plus the repair entry `1` at
`(n - 2, n - 1)`. -/
theorem reducedBetaPermMatrix_eq_submatrix_castSucc_add {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hn1 : Even (n + 1)) :
    reducedBetaPermMatrix n hn hn3 =
      (betaPermMatrix (n + 1) hn1).submatrix Fin.castSucc Fin.castSucc +
        Matrix.of fun i j : Fin n ↦
          if i.val + 2 = n ∧ j.val + 1 = n then 1 else 0 := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have hi : ∀ x : Fin n, x.val < n := fun x ↦ x.isLt
  ext i j
  rw [Matrix.add_apply, Matrix.of_apply, betaPermMatrix_submatrix_castSucc_apply hn hn3 hn1 i j]
  by_cases hpen : i.val + 2 = n
  · by_cases hj : j.val + 1 = n
    · have heq : reducedBetaPerm n hn hn3 i = j := by
        rw [Fin.ext_iff, reducedBetaPerm_val]
        have := hi i
        have := hi j
        split_ifs <;> omega
      simp only [reducedBetaPermMatrix_apply, heq, hpen, hj, and_self, ↓reduceIte, zero_add]
    · have hne : reducedBetaPerm n hn hn3 i ≠ j := by
        intro h
        have hval := congrArg Fin.val h
        rw [reducedBetaPerm_val] at hval
        have := hi i
        split_ifs at hval <;> omega
      simp only [reducedBetaPermMatrix_apply, hpen, hj, hne, and_false, ↓reduceIte, add_zero]
  · simp only [hpen, false_and, ↓reduceIte, add_zero]

/-- Explicit `9 × 9` verification of `reducedBetaPermMatrix` obtained by reducing `β_π^(10)`. -/
theorem reducedBetaPermMatrix_nine_eq :
    reducedBetaPermMatrix 9 (by decide) (by decide) =
      Matrix.of
        ![![0, 1, 0, 0, 0, 0, 0, 0, 0],
          ![0, 0, 0, 1, 0, 0, 0, 0, 0],
          ![1, 0, 0, 0, 0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0, 0, 0, 1, 0],
          ![0, 0, 0, 0, 1, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0, 0, 0, 0, 1],
          ![0, 0, 0, 0, 0, 0, 1, 0, 0]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

end ReducedPermutator

/-! ### Cycle conjugation, order `n`, and iterative Latin square -/

section OddCycleAndLatinSquare

/-- Equivalence on `Fin n` (for odd `n ≥ 3`) ordering the orbit of `reducedBetaPerm n hn hn3`
into the standard cycle `(0, 1, ..., n - 1)`. -/
@[expose]
def oddCycleEquiv (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) : Fin n ≃ Fin n where
  toFun x :=
    if h0 : x.val = 0 then
      ⟨0, by omega⟩
    else if hodd : x.val % 2 = 1 then
      ⟨(x.val + 1) / 2, by have := Nat.odd_iff.mp hn; have := x.isLt; omega⟩
    else
      ⟨n - x.val / 2, by have := Nat.odd_iff.mp hn; have := x.isLt; omega⟩
  invFun t :=
    if h0 : t.val = 0 then
      ⟨0, by omega⟩
    else if hle : t.val ≤ n / 2 then
      ⟨2 * t.val - 1, by have := Nat.odd_iff.mp hn; have := t.isLt; omega⟩
    else
      ⟨2 * (n - t.val), by have := Nat.odd_iff.mp hn; have := t.isLt; omega⟩
  left_inv x := by
    have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
    have hx : x.val < n := x.isLt
    have hto : ∀ a : Fin n,
        (if h0 : a.val = 0 then
          (⟨0, by omega⟩ : Fin n)
        else if hodd : a.val % 2 = 1 then
          ⟨(a.val + 1) / 2, by have := Nat.odd_iff.mp hn; have := a.isLt; omega⟩
        else
          ⟨n - a.val / 2, by have := Nat.odd_iff.mp hn; have := a.isLt; omega⟩).val =
          if a.val = 0 then 0 else if a.val % 2 = 1 then (a.val + 1) / 2
          else n - a.val / 2 := by
      intro a; split_ifs <;> rfl
    have hinv : ∀ b : Fin n,
        (if h0 : b.val = 0 then
          (⟨0, by omega⟩ : Fin n)
        else if hle : b.val ≤ n / 2 then
          ⟨2 * b.val - 1, by have := Nat.odd_iff.mp hn; have := b.isLt; omega⟩
        else
          ⟨2 * (n - b.val), by have := Nat.odd_iff.mp hn; have := b.isLt; omega⟩).val =
          if b.val = 0 then 0 else if b.val ≤ n / 2 then 2 * b.val - 1
          else 2 * (n - b.val) := by
      intro b; split_ifs <;> rfl
    ext
    dsimp only
    rw [hinv, hto]
    split_ifs <;> omega
  right_inv t := by
    have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
    have ht : t.val < n := t.isLt
    have hto : ∀ a : Fin n,
        (if h0 : a.val = 0 then
          (⟨0, by omega⟩ : Fin n)
        else if hodd : a.val % 2 = 1 then
          ⟨(a.val + 1) / 2, by have := Nat.odd_iff.mp hn; have := a.isLt; omega⟩
        else
          ⟨n - a.val / 2, by have := Nat.odd_iff.mp hn; have := a.isLt; omega⟩).val =
          if a.val = 0 then 0 else if a.val % 2 = 1 then (a.val + 1) / 2
          else n - a.val / 2 := by
      intro a; split_ifs <;> rfl
    have hinv : ∀ b : Fin n,
        (if h0 : b.val = 0 then
          (⟨0, by omega⟩ : Fin n)
        else if hle : b.val ≤ n / 2 then
          ⟨2 * b.val - 1, by have := Nat.odd_iff.mp hn; have := b.isLt; omega⟩
        else
          ⟨2 * (n - b.val), by have := Nat.odd_iff.mp hn; have := b.isLt; omega⟩).val =
          if b.val = 0 then 0 else if b.val ≤ n / 2 then 2 * b.val - 1
          else 2 * (n - b.val) := by
      intro b; split_ifs <;> rfl
    ext
    dsimp only
    rw [hto, hinv]
    split_ifs <;> omega

/-- Entrywise natural-number value of `oddCycleEquiv n hn hn3 x`. -/
lemma oddCycleEquiv_val {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (x : Fin n) :
    (oddCycleEquiv n hn hn3 x).val =
      if x.val = 0 then 0
      else if x.val % 2 = 1 then (x.val + 1) / 2
      else n - x.val / 2 := by
  dsimp [oddCycleEquiv]
  split_ifs <;> rfl

/-- Entrywise natural-number value of `(oddCycleEquiv n hn hn3).symm t`. -/
lemma oddCycleEquiv_symm_val {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (t : Fin n) :
    ((oddCycleEquiv n hn hn3).symm t).val =
      if t.val = 0 then 0
      else if t.val ≤ n / 2 then 2 * t.val - 1
      else 2 * (n - t.val) := by
  dsimp [oddCycleEquiv]
  split_ifs <;> rfl

private lemma finRotate_val' {n : ℕ} (y : Fin n) :
    (finRotate n y).val = (y.val + 1) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero y.pos.ne'
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp
  · have hlt : y.val < m := Fin.val_lt_last h
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma finRotate_pow_val' {n : ℕ} (k : ℕ) (y : Fin n) :
    ((finRotate n ^ k) y).val = (y.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt y.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val', ih, Nat.mod_add_mod, add_assoc]

private lemma finRotate_inv_pow_apply' {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) (z : Fin n) :
    ((finRotate n)⁻¹ ^ k) z = z - ⟨k, hk⟩ := by
  induction k with
  | zero =>
    have hz0 : (⟨0, hk⟩ : Fin n) = 0 := rfl
    rw [pow_zero, Equiv.Perm.one_apply, hz0, sub_zero]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have h1 : 1 < n := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih hk', Equiv.Perm.inv_def, finRotate_symm_apply, sub_sub]
    congr 1
    ext
    change (k + (1 % n)) % n = k + 1
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk]

/-- `oddCycleEquiv n hn hn3` conjugates `reducedBetaPerm n hn hn3` to `finRotate n`. -/
theorem oddCycleEquiv_reducedBetaPerm {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (x : Fin n) :
    oddCycleEquiv n hn hn3 (reducedBetaPerm n hn hn3 x) =
      finRotate n (oddCycleEquiv n hn hn3 x) := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have hx : x.val < n := x.isLt
  ext
  rw [finRotate_val']
  have hmod :
      ((oddCycleEquiv n hn hn3 x).val + 1) % n =
        if (oddCycleEquiv n hn hn3 x).val + 1 = n then 0
        else (oddCycleEquiv n hn hn3 x).val + 1 := by
    have hlt : (oddCycleEquiv n hn hn3 x).val < n := (oddCycleEquiv n hn hn3 x).isLt
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod, oddCycleEquiv_val, reducedBetaPerm_val, oddCycleEquiv_val]
  split_ifs <;> omega

/-- `reducedBetaPerm n hn hn3` is conjugate to `finRotate n` via `(oddCycleEquiv n hn hn3).symm`. -/
theorem reducedBetaPerm_eq_permCongr {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    reducedBetaPerm n hn hn3 =
      Equiv.permCongr (oddCycleEquiv n hn hn3).symm (finRotate n) := by
  ext x
  simp [← oddCycleEquiv_reducedBetaPerm hn hn3]

private lemma oddCycleEquiv_reducedBetaPerm_pow {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (k : ℕ) (x : Fin n) :
    oddCycleEquiv n hn hn3 ((reducedBetaPerm n hn hn3 ^ k) x) =
      (finRotate n ^ k) (oddCycleEquiv n hn hn3 x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      oddCycleEquiv_reducedBetaPerm, ih]

private lemma oddCycleEquiv_reducedBetaPerm_inv {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (y : Fin n) :
    oddCycleEquiv n hn hn3 ((reducedBetaPerm n hn hn3)⁻¹ y) =
      (finRotate n)⁻¹ (oddCycleEquiv n hn hn3 y) := by
  apply (finRotate n).injective
  rw [← oddCycleEquiv_reducedBetaPerm hn hn3]
  change oddCycleEquiv n hn hn3 ((reducedBetaPerm n hn hn3) ((reducedBetaPerm n hn hn3)⁻¹ y)) =
    (finRotate n) ((finRotate n)⁻¹ (oddCycleEquiv n hn hn3 y))
  rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma oddCycleEquiv_reducedBetaPerm_inv_pow {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (k : ℕ) (y : Fin n) :
    oddCycleEquiv n hn hn3 (((reducedBetaPerm n hn hn3)⁻¹ ^ k) y) =
      ((finRotate n)⁻¹ ^ k) (oddCycleEquiv n hn hn3 y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      oddCycleEquiv_reducedBetaPerm_inv hn hn3, ih]

private lemma reducedBetaPerm_pow_self {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (reducedBetaPerm n hn hn3) ^ n = 1 := by
  refine Equiv.ext fun x ↦ ?_
  apply (oddCycleEquiv n hn hn3).injective
  rw [oddCycleEquiv_reducedBetaPerm_pow, Equiv.Perm.one_apply]
  ext
  rw [finRotate_pow_val', Nat.add_mod_right,
    Nat.mod_eq_of_lt (oddCycleEquiv n hn hn3 x).isLt]

private lemma reducedBetaPerm_pow_ne_one {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) :
    (reducedBetaPerm n hn hn3) ^ k ≠ 1 := by
  intro h
  let y₀ : Fin n := ⟨0, by omega⟩
  have hfix : (finRotate n ^ k) y₀ = y₀ := by
    have hx := DFunLike.congr_fun h ((oddCycleEquiv n hn hn3).symm y₀)
    have hcx := congrArg (oddCycleEquiv n hn hn3) hx
    rw [oddCycleEquiv_reducedBetaPerm_pow, Equiv.Perm.one_apply, Equiv.apply_symm_apply] at hcx
    exact hcx
  have hval := congrArg Fin.val hfix
  rw [finRotate_pow_val'] at hval
  dsimp [y₀] at hval
  rw [zero_add, Nat.mod_eq_of_lt hkn] at hval
  omega

/-- For odd `n ≥ 3`, the order of `reducedBetaPerm n hn hn3` in `Equiv.Perm (Fin n)` is `n`. -/
theorem orderOf_reducedBetaPerm {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    orderOf (reducedBetaPerm n hn hn3) = n := by
  have hdvd : orderOf (reducedBetaPerm n hn hn3) ∣ n :=
    orderOf_dvd_of_pow_eq_one (reducedBetaPerm_pow_self hn hn3)
  have hpos : 0 < orderOf (reducedBetaPerm n hn hn3) :=
    orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  have hle : orderOf (reducedBetaPerm n hn hn3) ≤ n := Nat.le_of_dvd (by omega) hdvd
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd (pow_orderOf_eq_one (reducedBetaPerm n hn hn3))
      (reducedBetaPerm_pow_ne_one hn hn3 hpos hlt)
  · exact heq

/-- Closed-form evaluation of `iterPermMatrix (reducedBetaPerm n hn hn3)` in `oddCycleEquiv`
coordinates: `φ (A i j) = φ j - i`. -/
theorem oddCycleEquiv_iterPermMatrix_reducedBetaPerm {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (i j : Fin n) :
    oddCycleEquiv n hn hn3 (iterPermMatrix (reducedBetaPerm n hn hn3) i j) =
      oddCycleEquiv n hn hn3 j - i := by
  let _ : NeZero n := ⟨by omega⟩
  rw [iterPermMatrix_apply, oddCycleEquiv_reducedBetaPerm_inv_pow hn hn3 i.val j,
    finRotate_inv_pow_apply' i.val i.isLt]

private lemma fin_sub_eq_sub_iff {n : ℕ} (a b c d : Fin n) :
    a - b = c - d ↔ a + d = c + b := by
  let _ : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    have h2 := congrArg (· + d) h1
    simpa [add_assoc, add_left_comm, add_comm] using h2
  · intro h
    have h1 := congrArg (· + (-b)) h
    have h2 := congrArg (· + (-d)) h1
    simpa [add_assoc, add_left_comm, add_comm] using h2

/-- For every odd `n ≥ 3`, `iterPermMatrix (reducedBetaPerm n hn hn3)` is a Latin square on
`Fin n`. -/
theorem isLatinSquare_iterPermMatrix_reducedBetaPerm {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    IsLatinSquare (iterPermMatrix (reducedBetaPerm n hn hn3)) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [isLatinSquare_iff (L := fun i j ↦ iterPermMatrix (reducedBetaPerm n hn hn3) i j)]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa only [iterPermMatrix_apply] using ((reducedBetaPerm n hn hn3)⁻¹ ^ i.val).bijective
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ h ↦ ?_, rfl⟩
    have hφ := congrArg (oddCycleEquiv n hn hn3) h
    rw [oddCycleEquiv_iterPermMatrix_reducedBetaPerm hn hn3 i₁ j,
      oddCycleEquiv_iterPermMatrix_reducedBetaPerm hn hn3 i₂ j] at hφ
    exact (add_left_cancel ((fin_sub_eq_sub_iff _ _ _ _).mp hφ)).symm

/-- The `9 × 9` iterative Latin square pre-matrix generated by `reducedBetaPerm 9`. -/
@[expose]
noncomputable def sudokuPreMatrixNine : Matrix (Fin 9) (Fin 9) (Fin 9) :=
  iterPermMatrix (reducedBetaPerm 9 (by decide) (by decide))

/-- Definitional unfolding of `sudokuPreMatrixNine`. -/
lemma sudokuPreMatrixNine_def :
    sudokuPreMatrixNine = iterPermMatrix (reducedBetaPerm 9 (by decide) (by decide)) :=
  rfl

/-- `sudokuPreMatrixNine` is a Latin square on `Fin 9`. -/
theorem isLatinSquare_sudokuPreMatrixNine : IsLatinSquare sudokuPreMatrixNine :=
  isLatinSquare_iterPermMatrix_reducedBetaPerm (by decide) (by decide)

/-- Explicit `1`-based verification of all `9` rows of `sudokuPreMatrixNine`. -/
theorem sudokuPreMatrixNine_oneBased_eq :
    sudokuPreMatrixNine.map (fun x ↦ x.val + 1) =
      Matrix.of
        ![![1, 2, 3, 4, 5, 6, 7, 8, 9],
          ![3, 1, 5, 2, 7, 4, 9, 6, 8],
          ![5, 3, 7, 1, 9, 2, 8, 4, 6],
          ![7, 5, 9, 3, 8, 1, 6, 2, 4],
          ![9, 7, 8, 5, 6, 3, 4, 1, 2],
          ![8, 9, 6, 7, 4, 5, 2, 3, 1],
          ![6, 8, 4, 9, 2, 7, 1, 5, 3],
          ![4, 6, 2, 8, 1, 9, 3, 7, 5],
          ![2, 4, 1, 6, 3, 8, 5, 9, 7]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Row-vector generation identity `A_i = (1, ..., 9) · (β'_π)^(i - 1)` for
`sudokuPreMatrixNine`. -/
theorem sudokuPreMatrixNine_eq_vecMul (i : Fin 9) :
    (fun k : Fin 9 ↦ k.val + 1) ᵥ*
        ((reducedBetaPermMatrix 9 (by decide) (by decide)) ^ i.val) =
      fun j : Fin 9 ↦ (sudokuPreMatrixNine i j).val + 1 :=
  iterPermMatrix_oneBased_eq_vecMul (reducedBetaPerm 9 (by decide) (by decide)) i

end OddCycleAndLatinSquare

/-! ### Row-block interleaving and deterministic Sudoku boards -/

section SudokuBoardConstruction

/-- Row-block interleaving involution on `Fin (m ^ 2)` swapping block index `k` and
within-block index `r` under `Matrix.sudokuBlockEquiv m`. -/
@[expose]
def rowInterleavePerm (m : ℕ) : Equiv.Perm (Fin (m ^ 2)) :=
  Equiv.permCongr (Matrix.sudokuBlockEquiv m) (Equiv.prodComm (Fin m) (Fin m))

/-- Definitional unfolding of `rowInterleavePerm`. -/
lemma rowInterleavePerm_def (m : ℕ) :
    rowInterleavePerm m =
      Equiv.permCongr (Matrix.sudokuBlockEquiv m) (Equiv.prodComm (Fin m) (Fin m)) :=
  rfl

/-- `rowInterleavePerm m` swaps block-row and within-block row indices under
`Matrix.sudokuBlockEquiv m`. -/
@[simp, grind =]
lemma rowInterleavePerm_sudokuBlockEquiv (m : ℕ) (k r : Fin m) :
    rowInterleavePerm m (Matrix.sudokuBlockEquiv m (k, r)) = Matrix.sudokuBlockEquiv m (r, k) := by
  simp [rowInterleavePerm]

/-- Deterministic `m^2 × m^2` Sudoku board over `Fin (m ^ 2)` for any odd block order `m ≥ 3`,
obtained by applying `rowInterleavePerm m` to `iterPermMatrix (reducedBetaPerm (m ^ 2))`. -/
@[expose]
noncomputable def sudokuBoard (m : ℕ) (hm : Odd m) (hm3 : 3 ≤ m) :
    Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)) :=
  Matrix.of fun i j ↦
    iterPermMatrix
      (reducedBetaPerm (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m)))
      (rowInterleavePerm m i) j

/-- Definitional unfolding of `sudokuBoard`. -/
lemma sudokuBoard_def (m : ℕ) (hm : Odd m) (hm3 : 3 ≤ m) :
    sudokuBoard m hm hm3 =
      Matrix.of fun i j ↦
        iterPermMatrix
          (reducedBetaPerm (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m)))
          (rowInterleavePerm m i) j :=
  rfl

/-- Entrywise evaluation of `sudokuBoard m hm hm3`. -/
@[simp, grind =]
lemma sudokuBoard_apply {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (i j : Fin (m ^ 2)) :
    sudokuBoard m hm hm3 i j =
      iterPermMatrix
        (reducedBetaPerm (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m)))
        (rowInterleavePerm m i) j :=
  rfl

/-- Block-row evaluation of `sudokuBoard m hm hm3`: row `(kr, dr)` equals row `(dr, kr)` of
`iterPermMatrix (reducedBetaPerm (m ^ 2))`. -/
theorem sudokuBoard_apply_sudokuBlockEquiv {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    (kr dr : Fin m) (j : Fin (m ^ 2)) :
    sudokuBoard m hm hm3 (Matrix.sudokuBlockEquiv m (kr, dr)) j =
      iterPermMatrix
        (reducedBetaPerm (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m)))
        (Matrix.sudokuBlockEquiv m (dr, kr)) j := by
  rw [sudokuBoard_apply, rowInterleavePerm_sudokuBlockEquiv]

/-- Closed-form `oddCycleEquiv` formula for `sudokuBoard m hm hm3` in block coordinates. -/
theorem oddCycleEquiv_sudokuBoard_sudokuBlockEquiv {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    (kr dr kc dc : Fin m) :
    oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
        (sudokuBoard m hm hm3 (Matrix.sudokuBlockEquiv m (kr, dr))
          (Matrix.sudokuBlockEquiv m (kc, dc))) =
      oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
          (Matrix.sudokuBlockEquiv m (kc, dc)) -
        Matrix.sudokuBlockEquiv m (dr, kr) := by
  rw [sudokuBoard_apply_sudokuBlockEquiv, oddCycleEquiv_iterPermMatrix_reducedBetaPerm]

private lemma two_mul_oddCycleEquiv_even {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (kc dc : Fin m)
    (heven : (Matrix.sudokuBlockEquiv m (kc, dc)).val % 2 = 0) :
    (2 * (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
        (Matrix.sudokuBlockEquiv m (kc, dc))).val) % m =
      (m - dc.val) % m := by
  set x : Fin (m ^ 2) := Matrix.sudokuBlockEquiv m (kc, dc)
  have hxval : x.val = dc.val + m * kc.val := Matrix.sudokuBlockEquiv_apply_val m (kc, dc)
  have hxlt : x.val < m ^ 2 := x.isLt
  have hdc : dc.val < m := dc.isLt
  have hkc : kc.val < m := kc.isLt
  rw [oddCycleEquiv_val]
  by_cases hx0 : x.val = 0
  · have hdc0 : dc.val = 0 := by nlinarith
    simp only [x, hx0, ↓reduceIte, hdc0, Nat.sub_zero, Nat.mod_self, mul_zero, Nat.zero_mod]
  · have hxodd : ¬ (x.val % 2 = 1) := by omega
    simp only [x, hx0, hxodd, ↓reduceIte]
    have h2mul : 2 * (m ^ 2 - x.val / 2) = 2 * m ^ 2 - x.val := by omega
    change (2 * (m ^ 2 - x.val / 2)) % m = (m - dc.val) % m
    rw [h2mul]
    by_cases hdc0 : dc.val = 0
    · have hsub : 2 * m ^ 2 - x.val = m * (2 * m - kc.val) := by
        rw [hxval, hdc0, zero_add]
        zify [show kc.val ≤ 2 * m by omega, show m * kc.val ≤ 2 * m ^ 2 by nlinarith]
        ring
      rw [hsub, Nat.mul_mod_right, hdc0, Nat.sub_zero, Nat.mod_self]
    · have hsub : 2 * m ^ 2 - x.val = (m - dc.val) + m * (2 * m - kc.val - 1) := by
        rw [hxval]
        zify [show dc.val + m * kc.val ≤ 2 * m ^ 2 by nlinarith,
          show dc.val ≤ m by omega, show 1 ≤ 2 * m - kc.val by omega,
          show kc.val ≤ 2 * m by omega]
        ring
      rw [hsub, Nat.add_mul_mod_self_left]

private lemma two_mul_oddCycleEquiv_odd {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (kc dc : Fin m)
    (hodd : (Matrix.sudokuBlockEquiv m (kc, dc)).val % 2 = 1) :
    (2 * (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
        (Matrix.sudokuBlockEquiv m (kc, dc))).val) % m =
      (dc.val + 1) % m := by
  set x : Fin (m ^ 2) := Matrix.sudokuBlockEquiv m (kc, dc)
  have hxval : x.val = dc.val + m * kc.val := Matrix.sudokuBlockEquiv_apply_val m (kc, dc)
  have hx0 : x.val ≠ 0 := by omega
  rw [oddCycleEquiv_val]
  simp only [x, hx0, hodd, ↓reduceIte]
  have h2mul : 2 * ((x.val + 1) / 2) = x.val + 1 := by omega
  change (2 * ((x.val + 1) / 2)) % m = (dc.val + 1) % m
  rw [h2mul, hxval, show dc.val + m * kc.val + 1 = (dc.val + 1) + m * kc.val by ring,
    Nat.add_mul_mod_self_left]

private lemma two_mul_oddCycleEquiv_mod {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (kc dc : Fin m) :
    (2 * (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
        (Matrix.sudokuBlockEquiv m (kc, dc))).val) % m =
      if (Matrix.sudokuBlockEquiv m (kc, dc)).val % 2 = 0 then (m - dc.val) % m
      else (dc.val + 1) % m := by
  by_cases hpar : (Matrix.sudokuBlockEquiv m (kc, dc)).val % 2 = 0
  · simp only [hpar, ↓reduceIte]
    exact two_mul_oddCycleEquiv_even hm hm3 kc dc hpar
  · have hodd : (Matrix.sudokuBlockEquiv m (kc, dc)).val % 2 = 1 := by omega
    simp only [hpar, ↓reduceIte]
    exact two_mul_oddCycleEquiv_odd hm hm3 kc dc hodd

private lemma subblock_col_inj {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (kc dc₁ dc₂ : Fin m)
    (hmod :
      (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
          (Matrix.sudokuBlockEquiv m (kc, dc₁))).val % m =
        (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
          (Matrix.sudokuBlockEquiv m (kc, dc₂))).val % m) :
    dc₁ = dc₂ := by
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hdc1 : dc₁.val < m := dc₁.isLt
  have hdc2 : dc₂.val < m := dc₂.isLt
  have h2 :
      (2 * (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
          (Matrix.sudokuBlockEquiv m (kc, dc₁))).val) % m =
        (2 * (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
          (Matrix.sudokuBlockEquiv m (kc, dc₂))).val) % m := by
    rw [Nat.mul_mod, Nat.mul_mod 2, hmod]
  rw [two_mul_oddCycleEquiv_mod hm hm3 kc dc₁, two_mul_oddCycleEquiv_mod hm hm3 kc dc₂] at h2
  have hmk : (m * kc.val) % 2 = kc.val % 2 := by
    rw [Nat.mul_mod, hm2, one_mul, Nat.mod_mod]
  have hx1_par : (Matrix.sudokuBlockEquiv m (kc, dc₁)).val % 2 = (dc₁.val + kc.val) % 2 := by
    rw [Matrix.sudokuBlockEquiv_apply_val]
    dsimp only
    omega
  have hx2_par : (Matrix.sudokuBlockEquiv m (kc, dc₂)).val % 2 = (dc₂.val + kc.val) % 2 := by
    rw [Matrix.sudokuBlockEquiv_apply_val]
    dsimp only
    omega
  have hsub_mod : ∀ d : Fin m, (m - d.val) % m = if d.val = 0 then 0 else m - d.val := by
    intro d
    have hd : d.val < m := d.isLt
    split_ifs with hd0
    · rw [hd0, Nat.sub_zero, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hsucc_mod : ∀ d : Fin m, (d.val + 1) % m = if d.val + 1 = m then 0 else d.val + 1 := by
    intro d
    have hd : d.val < m := d.isLt
    split_ifs with hdm
    · rw [hdm, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hsub_mod dc₁, hsub_mod dc₂, hsucc_mod dc₁, hsucc_mod dc₂] at h2
  ext
  split_ifs at h2 <;> omega

/-- Universal Sudoku validity theorem: for every odd block order `m ≥ 3`, `sudokuBoard m hm hm3`
is a valid `m^2 × m^2` flat Sudoku matrix over `Fin (m ^ 2)`. -/
theorem isSudokuMatrixFinSq_sudokuBoard {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    (sudokuBoard m hm hm3).IsSudokuMatrixFinSq := by
  let _ : NeZero (m ^ 2) := ⟨by positivity⟩
  have hLS := isLatinSquare_iterPermMatrix_reducedBetaPerm
    hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
  rw [Matrix.isSudokuMatrixFinSq_iff]
  refine ⟨fun r ↦ ?_, fun c ↦ ?_, fun kr kc p₁ p₂ h ↦ ?_⟩
  · exact (hLS.1 (rowInterleavePerm m r)).injective
  · exact (hLS.2 c).injective.comp (rowInterleavePerm m).injective
  · rcases p₁ with ⟨dr₁, dc₁⟩
    rcases p₂ with ⟨dr₂, dc₂⟩
    dsimp only at h
    have hφ := congrArg
      (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))) h
    rw [oddCycleEquiv_sudokuBoard_sudokuBlockEquiv,
      oddCycleEquiv_sudokuBoard_sudokuBlockEquiv] at hφ
    have hadd := (fin_sub_eq_sub_iff _ _ _ _).mp hφ
    have hval := congrArg Fin.val hadd
    rw [Fin.val_add, Fin.val_add] at hval
    have hmod_m := congrArg (· % m) hval
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self m (by decide)),
      Nat.mod_mod_of_dvd _ (dvd_pow_self m (by decide)),
      Matrix.sudokuBlockEquiv_apply_val, Matrix.sudokuBlockEquiv_apply_val,
      ← add_assoc, ← add_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod_m
    have hφmod :
        (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
            (Matrix.sudokuBlockEquiv m (kc, dc₁))).val % m =
          (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
            (Matrix.sudokuBlockEquiv m (kc, dc₂))).val % m := by
      have hkr : kr.val < m := kr.isLt
      have ha1 :
          (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
            (Matrix.sudokuBlockEquiv m (kc, dc₁))).val % m < m := Nat.mod_lt _ (by omega)
      have ha2 :
          (oddCycleEquiv (m ^ 2) hm.pow (le_trans hm3 (by rw [sq]; exact Nat.le_mul_self m))
            (Matrix.sudokuBlockEquiv m (kc, dc₂))).val % m < m := Nat.mod_lt _ (by omega)
      rw [Nat.add_mod, Nat.add_mod _ kr.val, Nat.mod_eq_of_lt hkr] at hmod_m
      have hmod_add : ∀ a : ℕ, (a % m + kr.val) % m =
          if a % m + kr.val < m then a % m + kr.val else a % m + kr.val - m := by
        intro a
        have ha : a % m < m := Nat.mod_lt _ (by omega)
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod_add, hmod_add] at hmod_m
      split_ifs at hmod_m <;> omega
    have hdc : dc₁ = dc₂ := subblock_col_inj hm hm3 kc dc₁ dc₂ hφmod
    subst hdc
    have hy : Matrix.sudokuBlockEquiv m (dr₂, kr) = Matrix.sudokuBlockEquiv m (dr₁, kr) :=
      add_left_cancel hadd
    have hdr : dr₁ = dr₂ := (congrArg Prod.fst ((Matrix.sudokuBlockEquiv m).injective hy)).symm
    exact Prod.ext hdr rfl

/-- Product-indexed Sudoku validity for `sudokuBoard m hm hm3`. -/
theorem isSudokuMatrix_submatrix_sudokuBoard {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    ((sudokuBoard m hm hm3).submatrix
      (Matrix.sudokuBlockEquiv m) (Matrix.sudokuBlockEquiv m)).IsSudokuMatrix :=
  Matrix.isSudokuMatrix_submatrix_sudokuBlockEquiv_iff.mpr
    (isSudokuMatrixFinSq_sudokuBoard hm hm3)

/-- Deterministic existence of valid `m^2 × m^2` Sudoku boards for arbitrary odd block order
`m ≥ 3`. -/
theorem exists_isSudokuMatrixFinSq_of_odd {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    ∃ M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)), M.IsSudokuMatrixFinSq :=
  ⟨sudokuBoard m hm hm3, isSudokuMatrixFinSq_sudokuBoard hm hm3⟩

/-- Horizontal `3 × 9` block `k` of `sudokuPreMatrixNine` (`k = 0, 1, 2` corresponding to
`A, B, C`). -/
@[expose]
noncomputable def sudokuBlockNine (k : Fin 3) : Matrix (Fin 3) (Fin 9) (Fin 9) :=
  Matrix.of fun i j ↦ sudokuPreMatrixNine (Matrix.sudokuBlockEquiv 3 (k, i)) j

/-- First horizontal `3 × 9` block `A` of `sudokuPreMatrixNine`. -/
@[expose]
noncomputable def sudokuBlockNineA : Matrix (Fin 3) (Fin 9) (Fin 9) :=
  sudokuBlockNine 0

/-- Second horizontal `3 × 9` block `B` of `sudokuPreMatrixNine`. -/
@[expose]
noncomputable def sudokuBlockNineB : Matrix (Fin 3) (Fin 9) (Fin 9) :=
  sudokuBlockNine 1

/-- Third horizontal `3 × 9` block `C` of `sudokuPreMatrixNine`. -/
@[expose]
noncomputable def sudokuBlockNineC : Matrix (Fin 3) (Fin 9) (Fin 9) :=
  sudokuBlockNine 2

/-- Explicit `1`-based verification of horizontal block `A`. -/
theorem sudokuBlockNineA_oneBased_eq :
    sudokuBlockNineA.map (fun x ↦ x.val + 1) =
      Matrix.of
        ![![1, 2, 3, 4, 5, 6, 7, 8, 9],
          ![3, 1, 5, 2, 7, 4, 9, 6, 8],
          ![5, 3, 7, 1, 9, 2, 8, 4, 6]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `1`-based verification of horizontal block `B`. -/
theorem sudokuBlockNineB_oneBased_eq :
    sudokuBlockNineB.map (fun x ↦ x.val + 1) =
      Matrix.of
        ![![7, 5, 9, 3, 8, 1, 6, 2, 4],
          ![9, 7, 8, 5, 6, 3, 4, 1, 2],
          ![8, 9, 6, 7, 4, 5, 2, 3, 1]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `1`-based verification of horizontal block `C`. -/
theorem sudokuBlockNineC_oneBased_eq :
    sudokuBlockNineC.map (fun x ↦ x.val + 1) =
      Matrix.of
        ![![6, 8, 4, 9, 2, 7, 1, 5, 3],
          ![4, 6, 2, 8, 1, 9, 3, 7, 5],
          ![2, 4, 1, 6, 3, 8, 5, 9, 7]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The canonical `9 × 9` Sudoku board `sudokuBoard 3` over `Fin (3 ^ 2)`. -/
@[expose]
noncomputable def sudokuBoardNine : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2)) :=
  sudokuBoard 3 (by decide) (by decide)

/-- Definitional unfolding of `sudokuBoardNine`. -/
lemma sudokuBoardNine_def :
    sudokuBoardNine = sudokuBoard 3 (by decide) (by decide) :=
  rfl

/-- Row `(k, i)` of `sudokuBoardNine` equals row `k` of `sudokuBlockNine i`, realizing the
interleaved order `A_1, B_1, C_1, A_2, B_2, C_2, A_3, B_3, C_3`. -/
theorem sudokuBoardNine_apply_sudokuBlockEquiv (k i : Fin 3) (j : Fin 9) :
    sudokuBoardNine (Matrix.sudokuBlockEquiv 3 (k, i)) j = sudokuBlockNine i k j := by
  rw [sudokuBoardNine_def, sudokuBoard_apply_sudokuBlockEquiv]
  rfl

/-- `sudokuBoardNine` is a valid `9 × 9` Sudoku matrix. -/
theorem isSudokuMatrixFinSq_sudokuBoardNine : sudokuBoardNine.IsSudokuMatrixFinSq :=
  isSudokuMatrixFinSq_sudokuBoard (by decide) (by decide)

/-- Explicit `1`-based verification of all `9` rows of `sudokuBoardNine`. -/
theorem sudokuBoardNine_oneBased_eq :
    sudokuBoardNine.map (fun x ↦ x.val + 1) =
      Matrix.of
        ![![1, 2, 3, 4, 5, 6, 7, 8, 9],
          ![7, 5, 9, 3, 8, 1, 6, 2, 4],
          ![6, 8, 4, 9, 2, 7, 1, 5, 3],
          ![3, 1, 5, 2, 7, 4, 9, 6, 8],
          ![9, 7, 8, 5, 6, 3, 4, 1, 2],
          ![4, 6, 2, 8, 1, 9, 3, 7, 5],
          ![5, 3, 7, 1, 9, 2, 8, 4, 6],
          ![8, 9, 6, 7, 4, 5, 2, 3, 1],
          ![2, 4, 1, 6, 3, 8, 5, 9, 7]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Every symbol relabeling `Matrix.sudokuSymbolRelabel σ (sudokuBoard m hm hm3)` is a valid
`m^2 × m^2` Sudoku matrix. -/
theorem isSudokuMatrixFinSq_sudokuSymbolRelabel_sudokuBoard {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    (σ : Equiv.Perm (Fin (m ^ 2))) :
    (Matrix.sudokuSymbolRelabel σ (sudokuBoard m hm hm3)).IsSudokuMatrixFinSq :=
  (isSudokuMatrixFinSq_sudokuBoard hm hm3).sudokuSymbolRelabel σ

/-- Distinct symbol permutations `σ : Equiv.Perm (Fin (m ^ 2))` produce distinct Sudoku boards
`Matrix.sudokuSymbolRelabel σ (sudokuBoard m hm hm3)`. -/
theorem sudokuSymbolRelabel_sudokuBoard_injective {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    Function.Injective
      (fun σ : Equiv.Perm (Fin (m ^ 2)) ↦ Matrix.sudokuSymbolRelabel σ (sudokuBoard m hm hm3)) := by
  intro σ₁ σ₂ h
  ext j
  let z : Fin (m ^ 2) := ⟨0, by positivity⟩
  let zm : Fin m := ⟨0, by omega⟩
  have hzj := congrFun (congrFun h z) j
  have hrow0 : sudokuBoard m hm hm3 z j = j := by
    have h0eq : z = Matrix.sudokuBlockEquiv m (zm, zm) := by
      ext
      simp [z, zm, Matrix.sudokuBlockEquiv_apply_val]
    rw [h0eq, sudokuBoard_apply_sudokuBlockEquiv, ← h0eq, iterPermMatrix_apply]
    rfl
  exact congrArg Fin.val (by simpa only [Matrix.sudokuSymbolRelabel_apply, hrow0] using hzj)

/-- The symbol-relabeling family generated by `sudokuBoard m hm hm3` has cardinality
`(m ^ 2)!`. -/
theorem card_sudokuSymbolRelabel_sudokuBoard_image {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    (Finset.univ.image
        (fun σ : Equiv.Perm (Fin (m ^ 2)) ↦
          Matrix.sudokuSymbolRelabel σ (sudokuBoard m hm hm3))).card =
      (m ^ 2).factorial := by
  rw [Finset.card_image_of_injective _ (sudokuSymbolRelabel_sudokuBoard_injective hm hm3),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Dahl S-permutation decomposition bridge for `sudokuBoard m hm hm3`: its symbol indicators
form a pairwise disjoint family of `m^2` S-permutation matrices whose weighted sum uniquely
reconstructs the `1`-based board. -/
theorem sudokuBoard_sPermDecomp {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    (∀ s, ((sudokuBoard m hm hm3).sudokuIndicatorFinSq (R := ℕ) s).IsSPermMatrixFinSq) ∧
      (Pairwise fun s t ↦ Matrix.AreDisjointBinary
        ((sudokuBoard m hm hm3).sudokuIndicatorFinSq (R := ℕ) s)
        ((sudokuBoard m hm hm3).sudokuIndicatorFinSq (R := ℕ) t)) ∧
      ((sudokuBoard m hm hm3).map (fun x ↦ x.val + 1) =
        ∑ s : Fin (m ^ 2),
          (s.val + 1) • (sudokuBoard m hm hm3).sudokuIndicatorFinSq (R := ℕ) s) ∧
      (∃! A : Fin (m ^ 2) → Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℕ,
        (∀ s, (A s).IsSPermMatrixFinSq) ∧
          (Pairwise fun s t ↦ Matrix.AreDisjointBinary (A s) (A t)) ∧
          (sudokuBoard m hm hm3).map (fun x ↦ x.val + 1) =
            ∑ s : Fin (m ^ 2), (s.val + 1) • A s) := by
  let M : {M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)) // M.IsSudokuMatrixFinSq} :=
    ⟨sudokuBoard m hm hm3, isSudokuMatrixFinSq_sudokuBoard hm hm3⟩
  have hdecomp := (Matrix.sudokuFinSqDecompEquiv m ℕ M).2
  simp only [Matrix.sudokuFinSqDecompEquiv_apply_coe, M] at hdecomp
  refine ⟨hdecomp.1, hdecomp.2, (Matrix.sudokuFinSq_weightedSum_eq (sudokuBoard m hm hm3)).symm, ?_⟩
  exact (Matrix.exists_isSudokuMatrixFinSq_map_succ_iff_existsUnique_sPerm_sum
    ((sudokuBoard m hm hm3).map (fun x ↦ x.val + 1))).mp
    ⟨sudokuBoard m hm hm3, isSudokuMatrixFinSq_sudokuBoard hm hm3, rfl⟩

end SudokuBoardConstruction

end Papers.arxiv_2506_16414
