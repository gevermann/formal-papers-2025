module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Alternating Power
   Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$",
   arXiv:2512.18169 (v1), https://arxiv.org/abs/2512.18169. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.SuperFactorial
public import Mathlib.LinearAlgebra.Vandermonde
public import PaperLib.LinearAlgebra.Matrix.PascalMatrix
public import Papers.arxiv_2512_18169.UniversalMatrixApd

import PaperLib.LinearAlgebra.Determinant.Cauchy
import Papers.arxiv_2512_18169.IdentityAndCirculant

/-!
# Standard Vandermonde Matrix and Pascal Matrix APD Formulas

This module formalizes Sections 10 and 12 of Kenichi Takemura, *Alternating Power Difference and
Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$*
(`arXiv:2512.18169v1`), proving unconditionally under standard Lean axioms all five conjectured
closed-form formulas for the $n$-th order standard Vandermonde matrix $V_n$ and the $n$-th order
symmetric Pascal matrix $P_n$, establishing the three-way Fact 1 Vandermonde determinant identity
$\det(V_n) = \prod_{1 \le i < j \le n} (j - i) = \prod_{k=1}^{n-1} k!$ and $\det(P_n) = 1$ (via
canonical `Matrix.symmPascal`), proving the identity--Pascal contrast
$\mathrm{APD}_{n-1}(I_n) = n \cdot \mathrm{APD}_{n-1}(P_n)$, verifying the concrete $7 \times 7$
Pascal matrix $P_7$, and verifying Tables 8 and 10 for $2 \le n \le 7$.

## Main declarations

* `Papers.arxiv_2512_18169.stdVandermondeMatrix`: the $n$-th order standard Vandermonde matrix
  $V_n$ with $(i, j)$-entry $i^{j-1}$ (in 1-based indexing).
* `Papers.arxiv_2512_18169.det_stdVandermondeMatrix`,
  `Papers.arxiv_2512_18169.det_stdVandermondeMatrix_three_way`: combinatorial superfactorial
  determinant $\det(V_n) = \prod_{k=1}^{n-1} k!$ and full three-way Fact 1 identity
  $\det(V_n) = \prod_{1 \le i < j \le n} (j - i) = \prod_{k=1}^{n-1} k!$.
* `Papers.arxiv_2512_18169.matrixApd_pred_stdVandermondeMatrix_eq_det`,
  `Papers.arxiv_2512_18169.matrixApd_pred_stdVandermondeMatrix`: exact evaluation
  $\mathrm{APD}_{n-1}(V_n) = (n-1)! \det(V_n) = (n-1)! \prod_{k=1}^{n-1} k!$.
* `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree_stdVandermondeMatrix`: proof that
  $m_1(V_n) = n - 1$ for all $n \ge 2$.
* `Papers.arxiv_2512_18169.pascalMatrix`, `Papers.arxiv_2512_18169.pascalMatrix_seven`:
  canonical abbreviation for `Matrix.symmPascal n R` with $(i, j)$-entry $\binom{i + j - 2}{i - 1}$
  (in 1-based indexing) and its full $7 \times 7$ numerical evaluation $P_7$.
* `Papers.arxiv_2512_18169.det_pascalMatrix`: proof that $\det(P_n) = 1$ for all $n \ge 0$ via
  `Matrix.det_symmPascal`.
* `Papers.arxiv_2512_18169.matrixApd_pred_pascalMatrix`,
  `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree_pascalMatrix`: proof that
  $\mathrm{APD}_{n-1}(P_n) = (n-1)!$ and $m_1(P_n) = n - 1$ for $n \ge 2$.
* `Papers.arxiv_2512_18169.matrixApd_pred_one_eq_mul_pascalMatrix`: identity--Pascal contrast
  $\mathrm{APD}_{n-1}(I_n) = n \cdot \mathrm{APD}_{n-1}(P_n)$.
* `Papers.arxiv_2512_18169.table_vandermonde_apd`,
  `Papers.arxiv_2512_18169.table_pascal_apd`: exact verification of Tables 8 and 10.

## Source correspondence

* Section 10 (Table 8 `\label{tab:vandermonde-apd-verification}`, Fact 1, Conjectures 13--15,
  Remark 4): `Matrix.vandermonde` (general $V(\mathbf{x})$), `stdVandermondeMatrix`,
  `det_stdVandermondeMatrix`, `det_stdVandermondeMatrix_three_way`,
  `matrixApd_pred_stdVandermondeMatrix_eq_det`, `matrixApd_pred_stdVandermondeMatrix`,
  `matrixFirstAppearanceDegree_stdVandermondeMatrix`, `table_vandermonde_apd`.
* Section 12 (Definitions 10 & 11, Table 10 `\label{tab:pascal-apd-verification}`,
  Conjectures 16--17, Remark 5): `pascalMatrix`, `pascalMatrix_seven`, `det_pascalMatrix`,
  `matrixApd_pred_pascalMatrix`, `matrixFirstAppearanceDegree_pascalMatrix`,
  `matrixApd_pred_one_eq_mul_pascalMatrix`, `table_pascal_apd`.
-/

public section

namespace Papers.arxiv_2512_18169

open Finset Matrix

/-! ### 1. Standard Vandermonde Matrix $V_n$ -/

/-- The $n$-th order **standard Vandermonde matrix** $V_n$ with $(i, j)$-entry $i^{j-1}$
in 1-based indexing, i.e., `(i.1 + 1) ^ j.1` on `Fin n` (specializing `Matrix.vandermonde`). -/
def stdVandermondeMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.vandermonde fun i : Fin n ↦ ((i.1 + 1 : ℕ) : R)

/-- Definitional unfolding of `stdVandermondeMatrix`. -/
theorem stdVandermondeMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    stdVandermondeMatrix R n = Matrix.vandermonde fun i : Fin n ↦ ((i.1 + 1 : ℕ) : R) := by rfl

@[simp, grind =]
theorem stdVandermondeMatrix_apply (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) :
    stdVandermondeMatrix R n i j = ((i.1 + 1 : ℕ) : R) ^ j.1 := by
  simp [stdVandermondeMatrix_def]

/-- Row `0` of the standard Vandermonde matrix consists entirely of `1`'s. -/
theorem stdVandermondeMatrix_row_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    stdVandermondeMatrix R n ⟨0, hn⟩ j = 1 := by
  simp [stdVandermondeMatrix_apply]

/-- **Combinatorial superfactorial identity for the standard Vandermonde determinant**: over any
commutative ring $R$, $\det(V_n) = (n - 1).\mathrm{superFactorial} = \prod_{k=1}^{n-1} k!$. -/
theorem det_stdVandermondeMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (stdVandermondeMatrix R n).det = (Nat.superFactorial (n - 1) : R) := by
  have hv : (fun i : Fin n ↦ ((i.1 + 1 : ℕ) : R)) = fun i : Fin n ↦ (i : R) + 1 := by
    ext i
    push_cast
    ring
  rw [stdVandermondeMatrix_def, hv, Matrix.det_vandermonde_add, Matrix.det_vandermonde_natCast]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    have hnat : ∏ i : Fin (m + 1), i.1.factorial = m.superFactorial := by
      rw [Fin.prod_univ_eq_prod_range, Nat.prod_range_succ_factorial]
    rw [← Nat.cast_prod, hnat]

/-- Product-over-`Icc` form $\det(V_n) = \prod_{k=1}^{n-1} k!$. -/
theorem det_stdVandermondeMatrix_eq_prod_Icc (R : Type*) [CommRing R] (n : ℕ) :
    (stdVandermondeMatrix R n).det = ∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : R) := by
  rw [det_stdVandermondeMatrix, ← Nat.prod_Icc_factorial]
  push_cast
  rfl

/-- **Three-way Fact 1 identity for the standard Vandermonde determinant**: over any commutative
ring $R$, $\det(V_n) = \prod_{1 \le i < j \le n} (j - i) = \prod_{k=1}^{n-1} k!$. -/
theorem det_stdVandermondeMatrix_three_way (R : Type*) [CommRing R] (n : ℕ) :
    (stdVandermondeMatrix R n).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((j.1 + 1 : ℕ) : R) - ((i.1 + 1 : ℕ) : R)) ∧
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((j.1 + 1 : ℕ) : R) - ((i.1 + 1 : ℕ) : R))) =
      ∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : R) := by
  have hdet : (stdVandermondeMatrix R n).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((j.1 + 1 : ℕ) : R) - ((i.1 + 1 : ℕ) : R)) := by
    rw [stdVandermondeMatrix_def, Matrix.det_vandermonde]
  exact ⟨hdet, hdet.symm.trans (det_stdVandermondeMatrix_eq_prod_Icc R n)⟩

/-- **Determinantal APD formula for $V_n$**: for all $n \ge 1$,
$\mathrm{APD}_{n-1}(V_n) = (n - 1)! \cdot \det(V_n)$. -/
theorem matrixApd_pred_stdVandermondeMatrix_eq_det {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) :
    matrixApd (n - 1) (stdVandermondeMatrix R n) =
      ((n - 1).factorial : R) * (stdVandermondeMatrix R n).det :=
  matrixApd_pred_eq_factorial_mul_det_of_row_zero_eq_one hn _ (stdVandermondeMatrix_row_zero R hn)

/-- **Closed-form first appearance value of $V_n$**: for all $n \ge 1$,
$\mathrm{APD}_{n-1}(V_n) = (n - 1)! \cdot \prod_{k=1}^{n-1} k!$. -/
theorem matrixApd_pred_stdVandermondeMatrix {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) :
    matrixApd (n - 1) (stdVandermondeMatrix R n) =
      ((n - 1).factorial : R) * (Nat.superFactorial (n - 1) : R) := by
  rw [matrixApd_pred_stdVandermondeMatrix_eq_det hn, det_stdVandermondeMatrix]

/-- Product-over-`Icc` form $\mathrm{APD}_{n-1}(V_n) = (n - 1)! \cdot \prod_{k=1}^{n-1} k!$. -/
theorem matrixApd_pred_stdVandermondeMatrix_eq_prod_Icc {n : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) :
    matrixApd (n - 1) (stdVandermondeMatrix R n) =
      ((n - 1).factorial : R) * ∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : R) := by
  rw [matrixApd_pred_stdVandermondeMatrix_eq_det hn, det_stdVandermondeMatrix_eq_prod_Icc]

/-- **First appearance degree of $V_n$**: for all $n \ge 2$ over a characteristic-zero
commutative ring, $m_1(V_n) = n - 1$. -/
theorem matrixFirstAppearanceDegree_stdVandermondeMatrix {n : ℕ} {R : Type*} [CommRing R]
    [CharZero R] (hn : 2 ≤ n) :
    matrixFirstAppearanceDegree (stdVandermondeMatrix R n) = ((n - 1 : ℕ) : WithTop ℕ) := by
  refine matrixFirstAppearanceDegree_eq_pred_of_row_zero_eq_one hn _
    (stdVandermondeMatrix_row_zero R (by omega)) ?_
  rw [det_stdVandermondeMatrix]
  norm_cast
  refine Nat.mul_ne_zero (Nat.factorial_ne_zero _) ?_
  rw [← Nat.prod_Icc_factorial]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.factorial_ne_zero k

/-- Exact verification of first appearance degrees $m_1(V_n) = n - 1$ and integer values
$\mathrm{APD}_{n-1}(V_n)$ for $2 \le n \le 7$. -/
theorem table_vandermonde_apd :
    (∀ n, 2 ≤ n → n ≤ 7 →
      matrixFirstAppearanceDegree (stdVandermondeMatrix ℤ n) = ((n - 1 : ℕ) : WithTop ℕ)) ∧
    matrixApd 1 (stdVandermondeMatrix ℤ 2) = 1 ∧
    matrixApd 2 (stdVandermondeMatrix ℤ 3) = 4 ∧
    matrixApd 3 (stdVandermondeMatrix ℤ 4) = 72 ∧
    matrixApd 4 (stdVandermondeMatrix ℤ 5) = 6912 ∧
    matrixApd 5 (stdVandermondeMatrix ℤ 6) = 4147200 ∧
    matrixApd 6 (stdVandermondeMatrix ℤ 7) = 17915904000 := by
  refine ⟨fun n hn _ ↦ matrixFirstAppearanceDegree_stdVandermondeMatrix hn, ?_⟩
  rw [show (1 : ℕ) = 2 - 1 from rfl, show (2 : ℕ) = 3 - 1 from rfl,
    show (3 : ℕ) = 4 - 1 from rfl, show (4 : ℕ) = 5 - 1 from rfl,
    show (5 : ℕ) = 6 - 1 from rfl, show (6 : ℕ) = 7 - 1 from rfl,
    matrixApd_pred_stdVandermondeMatrix (by decide : 1 ≤ 2),
    matrixApd_pred_stdVandermondeMatrix (by decide : 1 ≤ 3),
    matrixApd_pred_stdVandermondeMatrix (by decide : 1 ≤ 4),
    matrixApd_pred_stdVandermondeMatrix (by decide : 1 ≤ 5),
    matrixApd_pred_stdVandermondeMatrix (by decide : 1 ≤ 6),
    matrixApd_pred_stdVandermondeMatrix (by decide : 1 ≤ 7)]
  decide

/-! ### 2. Symmetric Pascal Matrix $P_n$ -/

/-- The $n$-th order symmetric **Pascal matrix** $P_n$ with $(i, j)$-entry
$\binom{i + j - 2}{i - 1}$ in 1-based indexing, i.e., `(i.1 + j.1).choose i.1` on `Fin n`,
abbreviating canonical `Matrix.symmPascal n R`. -/
public abbrev pascalMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.symmPascal n R

/-- Definitional unfolding of `pascalMatrix`. -/
theorem pascalMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    pascalMatrix R n = Matrix.symmPascal n R := rfl

@[simp, grind =]
theorem pascalMatrix_apply (R : Type*) [Semiring R] (n : ℕ) (i j : Fin n) :
    pascalMatrix R n i j = (((i.1 + j.1).choose i.1 : ℕ) : R) :=
  Matrix.symmPascal_apply n R i j

/-- Explicit $7 \times 7$ numerical evaluation of the $7$-th order symmetric Pascal matrix $P_7$. -/
theorem pascalMatrix_seven :
    pascalMatrix ℕ 7 =
      Matrix.of ![![1, 1, 1, 1, 1, 1, 1],
        ![1, 2, 3, 4, 5, 6, 7],
        ![1, 3, 6, 10, 15, 21, 28],
        ![1, 4, 10, 20, 35, 56, 84],
        ![1, 5, 15, 35, 70, 126, 210],
        ![1, 6, 21, 56, 126, 252, 462],
        ![1, 7, 28, 84, 210, 462, 924]] := by
  ext i j
  simp only [pascalMatrix_apply, Matrix.of_apply]
  revert i j
  decide

/-- Symmetry of `pascalMatrix` under transposition. -/
theorem pascalMatrix_transpose (R : Type*) [Semiring R] (n : ℕ) :
    (pascalMatrix R n)ᵀ = pascalMatrix R n :=
  Matrix.symmPascal_transpose n R

/-- Row `0` of the Pascal matrix consists entirely of `1`'s. -/
theorem pascalMatrix_row_zero (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    pascalMatrix R n ⟨0, hn⟩ j = 1 := by
  simp

/-- **Unimodularity of the symmetric Pascal matrix**: over any commutative ring $R$,
$\det(P_n) = 1$. -/
theorem det_pascalMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (pascalMatrix R n).det = 1 :=
  Matrix.det_symmPascal n R

/-- **Closed-form first appearance value of $P_n$**: for all $n \ge 1$,
$\mathrm{APD}_{n-1}(P_n) = (n - 1)!$. -/
theorem matrixApd_pred_pascalMatrix {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) :
    matrixApd (n - 1) (pascalMatrix R n) = ((n - 1).factorial : R) := by
  rw [matrixApd_pred_eq_factorial_mul_det_of_row_zero_eq_one hn _ (pascalMatrix_row_zero R hn),
    det_pascalMatrix, mul_one]

/-- **First appearance degree of $P_n$**: for all $n \ge 2$ over a characteristic-zero
commutative ring, $m_1(P_n) = n - 1$. -/
theorem matrixFirstAppearanceDegree_pascalMatrix {n : ℕ} {R : Type*} [CommRing R] [CharZero R]
    (hn : 2 ≤ n) :
    matrixFirstAppearanceDegree (pascalMatrix R n) = ((n - 1 : ℕ) : WithTop ℕ) := by
  refine matrixFirstAppearanceDegree_eq_pred_of_row_zero_eq_one hn _
    (pascalMatrix_row_zero R (by omega)) ?_
  rw [det_pascalMatrix, mul_one]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- **Contrast between the identity and Pascal matrices**: for all $n \ge 1$,
$\mathrm{APD}_{n-1}(I_n) = n \cdot \mathrm{APD}_{n-1}(P_n)$. -/
theorem matrixApd_pred_one_eq_mul_pascalMatrix {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) :
    matrixApd (n - 1) (1 : Matrix (Fin n) (Fin n) R) =
      (n : R) * matrixApd (n - 1) (pascalMatrix R n) := by
  rw [matrixApd_pred_one hn, matrixApd_pred_pascalMatrix hn]
  rw [← Nat.cast_mul, Nat.mul_factorial_pred (Nat.ne_of_gt hn)]

/-- Exact verification of first appearance degrees $m_1(P_n) = n - 1$ and integer values
$\mathrm{APD}_{n-1}(P_n) = (n - 1)!$ for $2 \le n \le 7$. -/
theorem table_pascal_apd :
    (∀ n, 2 ≤ n → n ≤ 7 →
      matrixFirstAppearanceDegree (pascalMatrix ℤ n) = ((n - 1 : ℕ) : WithTop ℕ)) ∧
    matrixApd 1 (pascalMatrix ℤ 2) = 1 ∧
    matrixApd 2 (pascalMatrix ℤ 3) = 2 ∧
    matrixApd 3 (pascalMatrix ℤ 4) = 6 ∧
    matrixApd 4 (pascalMatrix ℤ 5) = 24 ∧
    matrixApd 5 (pascalMatrix ℤ 6) = 120 ∧
    matrixApd 6 (pascalMatrix ℤ 7) = 720 := by
  refine ⟨fun n hn _ ↦ matrixFirstAppearanceDegree_pascalMatrix hn, ?_⟩
  rw [show (1 : ℕ) = 2 - 1 from rfl, show (2 : ℕ) = 3 - 1 from rfl,
    show (3 : ℕ) = 4 - 1 from rfl, show (4 : ℕ) = 5 - 1 from rfl,
    show (5 : ℕ) = 6 - 1 from rfl, show (6 : ℕ) = 7 - 1 from rfl,
    matrixApd_pred_pascalMatrix (by decide : 1 ≤ 2),
    matrixApd_pred_pascalMatrix (by decide : 1 ≤ 3),
    matrixApd_pred_pascalMatrix (by decide : 1 ≤ 4),
    matrixApd_pred_pascalMatrix (by decide : 1 ≤ 5),
    matrixApd_pred_pascalMatrix (by decide : 1 ≤ 6),
    matrixApd_pred_pascalMatrix (by decide : 1 ≤ 7)]
  decide

end Papers.arxiv_2512_18169
