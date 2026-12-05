module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.Defs
public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Roth Variety Jacobian Determinant, Cleared Minors, and Characteristic-Zero Base Change

This module develops the 10×10 Jacobian determinant identity, cleared integer derivative and
minor polynomials, and characteristic-zero base-change infrastructure for the Roth variety for
corners associated to rational functions `P, Q : RatFunc ℚ`:

- The 10×10 Jacobian matrix `rothJacMatrix` of the Roth variety in the first ten variables and its
  closed-form determinant factorization `prop_Jac`.
- Integer derivative and logarithmic-derivative polynomials `ratDerivNum`, `ratDerivDen`, `rNum`,
  `rDen`, `sNum`, `sDen`, together with cleared bivariate and trivariate determinant polynomials
  `jxClearedPoly` and `d3ClearedPoly` and the 3×3 matrix `rothD3Matrix`.
- Base change `ratFuncBaseChange` to an arbitrary field `L` of characteristic zero, preserving
  linear independence of `P, Q, 1` and expressing formal derivatives via `ratDerivNum` and
  `ratDerivDen`.

## Main declarations

- `rothJacMatrix`, `rothJacMatrix_apply`, `prop_Jac`: Jacobian matrix and determinant formula.
- `ratDerivNum`, `ratDerivDen`, `rNum`, `rDen`, `sNum`, `sDen`, `jxClearedPoly`,
  `d3ClearedPoly`, `rothD3Matrix`: cleared integer polynomials for derivatives and Jacobian minors.
- `ratFuncBaseChange`, `ratFuncBaseChange_linearIndependent`, `deriv_ratFuncBaseChange`:
  base change to `[Field L] [CharZero L]`.

## Source correspondence

Corresponds to Section 4 of Zi Li Lim (`arXiv:2501.04887v1`): Proposition 4.1 (`\label{prop: Jac}`,
`rothJacMatrix`, `prop_Jac`) and the cleared derivative and base-change constructions of Step 1
and Step 2 of Theorem 4.2 (`\label{thm: dim}`).
-/

@[expose] public section

namespace Papers.arxiv_2501_04887

open Finset Matrix
open scoped BigOperators Polynomial

/-! ### 1. The 10×10 Roth Jacobian matrix and Proposition 4.1 -/

section RothJacobianMatrix

/-- The 10×10 matrix formed by the first ten columns of the Jacobian of the Roth variety defining
equations in derivatives `dP, dQ : R → R` evaluated at `y : Fin 10 → R` (where `y i` corresponds
to `y_{i+1}`). -/
def rothJacMatrix {R : Type*} [CommRing R] (dP dQ : R → R) (y : Fin 10 → R) :
    Matrix (Fin 10) (Fin 10) R :=
  Matrix.of fun row col ↦
    match row.1, col.1 with
    | 0, 0 => dP (y 0)
    | 0, 2 => -dP (y 2)
    | 0, 8 => -dP (y 8)
    | 1, 1 => dP (y 1)
    | 1, 3 => -dP (y 3)
    | 1, 9 => -dP (y 9)
    | 2, 4 => dP (y 4)
    | 2, 6 => -dP (y 6)
    | 3, 5 => dP (y 5)
    | 3, 7 => -dP (y 7)
    | 4, 0 => dQ (y 0)
    | 4, 1 => -dQ (y 1)
    | 4, 8 => -dQ (y 8)
    | 4, 9 => dQ (y 9)
    | 5, 2 => dQ (y 2)
    | 5, 6 => -dQ (y 6)
    | 6, 3 => dQ (y 3)
    | 6, 7 => -dQ (y 7)
    | 7, 4 => dQ (y 4)
    | 7, 5 => -dQ (y 5)
    | 8, 8 => dP (y 8)
    | 8, 9 => -dP (y 9)
    | 9, 8 => dQ (y 8)
    | 9, 9 => -dQ (y 9)
    | _, _ => 0

/-- Entrywise characterization of `rothJacMatrix`. -/
theorem rothJacMatrix_apply {R : Type*} [CommRing R] (dP dQ : R → R) (y : Fin 10 → R)
    (row col : Fin 10) :
    rothJacMatrix dP dQ y row col =
      match row.1, col.1 with
      | 0, 0 => dP (y 0)
      | 0, 2 => -dP (y 2)
      | 0, 8 => -dP (y 8)
      | 1, 1 => dP (y 1)
      | 1, 3 => -dP (y 3)
      | 1, 9 => -dP (y 9)
      | 2, 4 => dP (y 4)
      | 2, 6 => -dP (y 6)
      | 3, 5 => dP (y 5)
      | 3, 7 => -dP (y 7)
      | 4, 0 => dQ (y 0)
      | 4, 1 => -dQ (y 1)
      | 4, 8 => -dQ (y 8)
      | 4, 9 => dQ (y 9)
      | 5, 2 => dQ (y 2)
      | 5, 6 => -dQ (y 6)
      | 6, 3 => dQ (y 3)
      | 6, 7 => -dQ (y 7)
      | 7, 4 => dQ (y 4)
      | 7, 5 => -dQ (y 5)
      | 8, 8 => dP (y 8)
      | 8, 9 => -dP (y 9)
      | 9, 8 => dQ (y 8)
      | 9, 9 => -dQ (y 9)
      | _, _ => 0 := rfl

private lemma det_eq_of_row_unique {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i k : Fin (n + 1))
    (hzero : ∀ j : Fin (n + 1), j ≠ k → A i j = 0) :
    A.det = (-1) ^ (i + k : ℕ) * A i k * (A.submatrix i.succAbove k.succAbove).det := by
  rw [Matrix.det_succ_row A i]
  refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
  rw [hzero j hj, mul_zero, zero_mul]

private lemma det_eq_of_col_unique {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k j : Fin (n + 1))
    (hzero : ∀ i : Fin (n + 1), i ≠ k → A i j = 0) :
    A.det = (-1) ^ (k + j : ℕ) * A k j * (A.submatrix k.succAbove j.succAbove).det := by
  rw [Matrix.det_succ_column A j]
  refine Finset.sum_eq_single k (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
  rw [hzero i hi, mul_zero, zero_mul]

private lemma det_eq_of_col_zero_two {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k₁ k₂ : Fin (n + 1)) (hne : k₁ ≠ k₂)
    (hzero : ∀ i : Fin (n + 1), i ≠ k₁ → i ≠ k₂ → A i 0 = 0) :
    A.det =
      (-1) ^ (k₁ : ℕ) * A k₁ 0 * (A.submatrix k₁.succAbove Fin.succ).det +
        (-1) ^ (k₂ : ℕ) * A k₂ 0 * (A.submatrix k₂.succAbove Fin.succ).det := by
  rw [Matrix.det_succ_column_zero A]
  have hsum := Finset.add_sum_erase Finset.univ
    (fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det)
    (Finset.mem_univ k₁)
  have hk2_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
  have hsum2 := Finset.add_sum_erase (Finset.univ.erase k₁)
    (fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det)
    hk2_mem
  have hrest :
      ∑ i ∈ (Finset.univ.erase k₁).erase k₂,
          (-1) ^ (i : ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [hzero i hi.2.1 hi.1, mul_zero, zero_mul]
  rw [← hsum, hsum2.symm, hrest, add_zero]

/-- Determinant identity for the 10×10 Jacobian matrix of the Roth variety for corners. -/
theorem prop_Jac {R : Type*} [CommRing R] (dP dQ : R → R) (y : Fin 10 → R) :
    (rothJacMatrix dP dQ y).det =
      (dP (y 0) * dQ (y 1) * dQ (y 2) * dP (y 3) * dQ (y 4) * dP (y 5) * dP (y 6) * dQ (y 7) -
        dQ (y 0) * dP (y 1) * dP (y 2) * dQ (y 3) * dP (y 4) * dQ (y 5) * dQ (y 6) * dP (y 7)) *
        (-dP (y 8) * dQ (y 9) + dQ (y 8) * dP (y 9)) := by
  let J1 : Matrix (Fin 8) (Fin 8) R :=
    Matrix.of fun i j ↦ rothJacMatrix dP dQ y (Fin.castAdd 2 i) (Fin.castAdd 2 j)
  let B : Matrix (Fin 8) (Fin 2) R :=
    Matrix.of fun i j ↦ rothJacMatrix dP dQ y (Fin.castAdd 2 i) (Fin.natAdd 8 j)
  let J2 : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ rothJacMatrix dP dQ y (Fin.natAdd 8 i) (Fin.natAdd 8 j)
  let e : Fin 8 ⊕ Fin 2 ≃ Fin 10 := finSumFinEquiv
  have hblocks :
      Matrix.reindex e.symm e.symm (rothJacMatrix dP dQ y) = Matrix.fromBlocks J1 B 0 J2 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · rfl
  have hdet_split : (rothJacMatrix dP dQ y).det = J1.det * J2.det := by
    rw [← Matrix.det_reindex_self e.symm (rothJacMatrix dP dQ y), hblocks,
      Matrix.det_fromBlocks_zero₂₁]
  have hJ2 : J2.det = -dP (y 8) * dQ (y 9) + dQ (y 8) * dP (y 9) := by
    rw [Matrix.det_fin_two]
    have h00 : J2 0 0 = dP (y 8) := rfl
    have h01 : J2 0 1 = -dP (y 9) := rfl
    have h10 : J2 1 0 = dQ (y 8) := rfl
    have h11 : J2 1 1 = -dQ (y 9) := rfl
    rw [h00, h01, h10, h11]
    ring
  have hJ1_col0 :
      J1.det =
        (-1) ^ (0 : ℕ) * J1 0 0 * (J1.submatrix (0 : Fin 8).succAbove Fin.succ).det +
          (-1) ^ (4 : ℕ) * J1 4 0 * (J1.submatrix (4 : Fin 8).succAbove Fin.succ).det := by
    refine det_eq_of_col_zero_two J1 0 4 (by decide) fun i hi0 hi4 ↦ ?_
    fin_cases i <;> first | exact (hi0 rfl).elim | exact (hi4 rfl).elim | rfl
  let A7 : Matrix (Fin 7) (Fin 7) R := J1.submatrix (0 : Fin 8).succAbove Fin.succ
  let A6 : Matrix (Fin 6) (Fin 6) R := A7.submatrix (3 : Fin 7).succAbove (0 : Fin 7).succAbove
  let A5 : Matrix (Fin 5) (Fin 5) R := A6.submatrix (3 : Fin 6).succAbove (0 : Fin 6).succAbove
  let A4 : Matrix (Fin 4) (Fin 4) R := A5.submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove
  let A3 : Matrix (Fin 3) (Fin 3) R := A4.submatrix (2 : Fin 4).succAbove (3 : Fin 4).succAbove
  let A2 : Matrix (Fin 2) (Fin 2) R := A3.submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove
  have hA : A7.det =
      dQ (y 1) * dQ (y 2) * dP (y 3) * dQ (y 4) * dP (y 5) * dP (y 6) * dQ (y 7) := by
    rw [det_eq_of_row_unique A7 3 0 fun j hj ↦ by
        fin_cases j <;> first | exact (hj rfl).elim | rfl,
      det_eq_of_col_unique A6 3 0 fun i hi ↦ by
        fin_cases i <;> first | exact (hi rfl).elim | rfl,
      det_eq_of_row_unique A5 0 0 fun j hj ↦ by
        fin_cases j <;> first | exact (hj rfl).elim | rfl,
      det_eq_of_row_unique A4 2 3 fun j hj ↦ by
        fin_cases j <;> first | exact (hj rfl).elim | rfl,
      det_eq_of_row_unique A3 1 1 fun j hj ↦ by
        fin_cases j <;> first | exact (hj rfl).elim | rfl,
      Matrix.det_fin_two A2]
    change (-1) ^ (3 + 0 : ℕ) * (-dQ (y 1)) * ((-1) ^ (3 + 0 : ℕ) * dQ (y 2) *
      ((-1) ^ (0 + 0 : ℕ) * (-dP (y 3)) * ((-1) ^ (2 + 3 : ℕ) * (-dQ (y 7)) *
      ((-1) ^ (1 + 1 : ℕ) * dP (y 5) * (dP (y 4) * 0 - (-dP (y 6)) * dQ (y 4)))))) = _
    ring
  let B7 : Matrix (Fin 7) (Fin 7) R := J1.submatrix (4 : Fin 8).succAbove Fin.succ
  let B6 : Matrix (Fin 6) (Fin 6) R := B7.submatrix (0 : Fin 7).succAbove (1 : Fin 7).succAbove
  let B5 : Matrix (Fin 5) (Fin 5) R := B6.submatrix (0 : Fin 6).succAbove (0 : Fin 6).succAbove
  let B4 : Matrix (Fin 4) (Fin 4) R := B5.submatrix (3 : Fin 5).succAbove (0 : Fin 5).succAbove
  let B3 : Matrix (Fin 3) (Fin 3) R := B4.submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove
  let B2 : Matrix (Fin 2) (Fin 2) R := B3.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove
  have hB : B7.det =
      -(dP (y 1) * dP (y 2) * dQ (y 3) * dP (y 4) * dQ (y 5) * dQ (y 6) * dP (y 7)) := by
    rw [det_eq_of_row_unique B7 0 1 fun j hj ↦ by
        fin_cases j <;> first | exact (hj rfl).elim | rfl,
      det_eq_of_col_unique B6 0 0 fun i hi ↦ by
        fin_cases i <;> first | exact (hi rfl).elim | rfl,
      det_eq_of_col_unique B5 3 0 fun i hi ↦ by
        fin_cases i <;> first | exact (hi rfl).elim | rfl,
      det_eq_of_row_unique B4 2 2 fun j hj ↦ by
        fin_cases j <;> first | exact (hj rfl).elim | rfl,
      det_eq_of_row_unique B3 0 0 fun j hj ↦ by
        fin_cases j <;> first | exact (hj rfl).elim | rfl,
      Matrix.det_fin_two B2]
    change (-1) ^ (0 + 1 : ℕ) * (-dP (y 2)) * ((-1) ^ (0 + 0 : ℕ) * dP (y 1) *
      ((-1) ^ (3 + 0 : ℕ) * dQ (y 3) * ((-1) ^ (2 + 2 : ℕ) * (-dQ (y 6)) *
      ((-1) ^ (0 + 0 : ℕ) * dP (y 4) * (dP (y 5) * 0 - (-dP (y 7)) * (-dQ (y 5))))))) = _
    ring
  have hJ1_eq : J1.det =
      dP (y 0) * dQ (y 1) * dQ (y 2) * dP (y 3) * dQ (y 4) * dP (y 5) * dP (y 6) * dQ (y 7) -
        dQ (y 0) * dP (y 1) * dP (y 2) * dQ (y 3) * dP (y 4) * dQ (y 5) * dQ (y 6) * dP (y 7) := by
    rw [hJ1_col0]
    change (-1) ^ 0 * dP (y 0) * A7.det + (-1) ^ 4 * dQ (y 0) * B7.det = _
    rw [hA, hB]
    ring
  rw [hdet_split, hJ1_eq, hJ2]

end RothJacobianMatrix

/-! ### 2. Integer derivative and cleared determinant polynomials -/

section ClearedPolynomials

/-- Integer numerator of the derivative `P'` obtained from `ratNum P` and `ratDen P`. -/
noncomputable def ratDerivNum (P : RatFunc ℚ) : ℤ[X] :=
  (ratNum P).derivative * ratDen P - ratNum P * (ratDen P).derivative

/-- Definitional expansion of `ratDerivNum`. -/
theorem ratDerivNum_def (P : RatFunc ℚ) :
    ratDerivNum P = (ratNum P).derivative * ratDen P - ratNum P * (ratDen P).derivative := rfl

/-- Integer denominator `ratDen P ^ 2` of the derivative `P'`. -/
noncomputable def ratDerivDen (P : RatFunc ℚ) : ℤ[X] :=
  ratDen P ^ 2

/-- Definitional expansion of `ratDerivDen`. -/
theorem ratDerivDen_def (P : RatFunc ℚ) :
    ratDerivDen P = ratDen P ^ 2 := rfl

/-- The cleared derivative denominator `ratDerivDen P` is nonzero. -/
theorem ratDerivDen_ne_zero (P : RatFunc ℚ) : ratDerivDen P ≠ 0 :=
  pow_ne_zero 2 (ratDen_ne_zero P)

/-- Integer numerator of `R = P' / Q'`. -/
noncomputable def rNum (P Q : RatFunc ℚ) : ℤ[X] :=
  ratDerivNum P * ratDerivDen Q

/-- Definitional expansion of `rNum`. -/
theorem rNum_def (P Q : RatFunc ℚ) : rNum P Q = ratDerivNum P * ratDerivDen Q := rfl

/-- Integer denominator of `R = P' / Q'`. -/
noncomputable def rDen (P Q : RatFunc ℚ) : ℤ[X] :=
  ratDerivDen P * ratDerivNum Q

/-- Definitional expansion of `rDen`. -/
theorem rDen_def (P Q : RatFunc ℚ) : rDen P Q = ratDerivDen P * ratDerivNum Q := rfl

/-- Integer numerator of the logarithmic derivative `S = R' / R`. -/
noncomputable def sNum (P Q : RatFunc ℚ) : ℤ[X] :=
  (rNum P Q).derivative * rDen P Q - rNum P Q * (rDen P Q).derivative

/-- Definitional expansion of `sNum`. -/
theorem sNum_def (P Q : RatFunc ℚ) :
    sNum P Q = (rNum P Q).derivative * rDen P Q - rNum P Q * (rDen P Q).derivative := rfl

/-- Integer denominator of the logarithmic derivative `S = R' / R`. -/
noncomputable def sDen (P Q : RatFunc ℚ) : ℤ[X] :=
  rNum P Q * rDen P Q

/-- Definitional expansion of `sDen`. -/
theorem sDen_def (P Q : RatFunc ℚ) : sDen P Q = rNum P Q * rDen P Q := rfl

/-- Rational derivative `P'(y)` evaluated over any field `K` along `φ : ℤ →+* K`. -/
noncomputable def ratDerivEvalIn {K : Type*} [Field K] (φ : ℤ →+* K) (P : RatFunc ℚ) (y : K) :
    K :=
  ((ratDerivNum P).map φ).eval y / ((ratDerivDen P).map φ).eval y

/-- Definitional expansion of `ratDerivEvalIn`. -/
theorem ratDerivEvalIn_def {K : Type*} [Field K] (φ : ℤ →+* K) (P : RatFunc ℚ) (y : K) :
    ratDerivEvalIn φ P y =
      ((ratDerivNum P).map φ).eval y / ((ratDerivDen P).map φ).eval y := rfl

/-- Logarithmic derivative `S(y) = R'(y) / R(y)` evaluated over a field `K` along `φ : ℤ →+* K`. -/
noncomputable def ratLogDerivREvalIn {K : Type*} [Field K] (φ : ℤ →+* K) (P Q : RatFunc ℚ)
    (y : K) : K :=
  ((sNum P Q).map φ).eval y / ((sDen P Q).map φ).eval y

/-- Definitional expansion of `ratLogDerivREvalIn`. -/
theorem ratLogDerivREvalIn_def {K : Type*} [Field K] (φ : ℤ →+* K) (P Q : RatFunc ℚ) (y : K) :
    ratLogDerivREvalIn φ P Q y =
      ((sNum P Q).map φ).eval y / ((sDen P Q).map φ).eval y := rfl

/-- Evaluation of a univariate polynomial `p : R[X]` at the `k`-th variable `MvPolynomial.X k`. -/
noncomputable def mvVarPoly {R : Type*} [CommSemiring R] {n : ℕ} (k : Fin n) (p : R[X]) :
    MvPolynomial (Fin n) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k) p

/-- Definitional expansion of `mvVarPoly`. -/
theorem mvVarPoly_def {R : Type*} [CommSemiring R] {n : ℕ} (k : Fin n) (p : R[X]) :
    mvVarPoly k p = Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k) p := rfl

/-- Evaluating `mvVarPoly k p` at `y : Fin n → R` equals `p.eval (y k)`. -/
@[simp, grind =]
theorem eval_mvVarPoly {R : Type*} [CommSemiring R] {n : ℕ} (k : Fin n) (p : R[X])
    (y : Fin n → R) :
    MvPolynomial.eval y (mvVarPoly k p) = p.eval (y k) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [mvVarPoly_def, map_add, Polynomial.eval_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | monomial d a =>
    simp [mvVarPoly_def, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.eval_monomial]

/-- Base change of `mvVarPoly k p` along a ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_mvVarPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {n : ℕ} (k : Fin n) (p : R[X]) :
    MvPolynomial.map φ (mvVarPoly k p) = mvVarPoly k (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [mvVarPoly_def, Polynomial.map_add, map_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | monomial d a => simp [mvVarPoly_def, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]

/-- Cleared bivariate integer polynomial whose zero locus at non-poles matches the 2×2 Jacobian
condition `-P'(y₀) Q'(y₁) + Q'(y₀) P'(y₁) = 0`. -/
noncomputable def jxClearedPoly (P Q : RatFunc ℚ) : MvPolynomial (Fin 2) ℤ :=
  -(mvVarPoly 0 (rNum P Q)) * mvVarPoly 1 (rDen P Q) +
    mvVarPoly 0 (rDen P Q) * mvVarPoly 1 (rNum P Q)

/-- Definitional expansion of `jxClearedPoly`. -/
theorem jxClearedPoly_def (P Q : RatFunc ℚ) :
    jxClearedPoly P Q =
      -(mvVarPoly 0 (rNum P Q)) * mvVarPoly 1 (rDen P Q) +
        mvVarPoly 0 (rDen P Q) * mvVarPoly 1 (rNum P Q) := rfl

/-- Evaluation of the base change of `jxClearedPoly P Q` along `φ : ℤ →+* R`. -/
theorem eval_jxClearedPoly {R : Type*} [CommRing R] (φ : ℤ →+* R) (P Q : RatFunc ℚ)
    (y : Fin 2 → R) :
    MvPolynomial.eval y ((jxClearedPoly P Q).map φ) =
      -((rNum P Q).map φ).eval (y 0) * ((rDen P Q).map φ).eval (y 1) +
        ((rDen P Q).map φ).eval (y 0) * ((rNum P Q).map φ).eval (y 1) := by
  rw [jxClearedPoly_def, map_add, map_mul, map_neg, map_mul, map_mvVarPoly, map_mvVarPoly,
    map_mvVarPoly, map_mvVarPoly, map_add, map_mul, map_neg, map_mul, eval_mvVarPoly,
    eval_mvVarPoly, eval_mvVarPoly, eval_mvVarPoly]

/-- The 3×3 matrix over `MvPolynomial (Fin 3) ℤ` whose `k`-th column consists of the cleared
numerators of `P', Q', S = R'/R` in variable `X k`. -/
noncomputable def d3ClearedMatrix (P Q : RatFunc ℚ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℤ) :=
  Matrix.of fun row col ↦
    match row.1 with
    | 0 => mvVarPoly col (ratDerivNum P * ratDerivDen Q * sDen P Q)
    | 1 => mvVarPoly col (ratDerivNum Q * ratDerivDen P * sDen P Q)
    | _ => mvVarPoly col (sNum P Q * ratDerivDen P * ratDerivDen Q)

/-- Cleared trivariate integer polynomial for the 3×3 determinant `D(y₀, y₁, y₂)` of columns
`[P'(y_k), Q'(y_k), S(y_k)]`. -/
noncomputable def d3ClearedPoly (P Q : RatFunc ℚ) : MvPolynomial (Fin 3) ℤ :=
  (d3ClearedMatrix P Q).det

/-- Definitional expansion of `d3ClearedPoly`. -/
theorem d3ClearedPoly_def (P Q : RatFunc ℚ) :
    d3ClearedPoly P Q = (d3ClearedMatrix P Q).det := rfl

/-- The 3×3 determinant matrix `D(y₀, y₁, y₂)` associated to three functions `dP, dQ, S`. -/
def rothD3Matrix {R : Type*} (dP dQ S : R → R) (y : Fin 3 → R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun row col ↦
    match row.1 with
    | 0 => dP (y col)
    | 1 => dQ (y col)
    | _ => S (y col)

/-- Entrywise characterization of `rothD3Matrix`. -/
theorem rothD3Matrix_apply {R : Type*} (dP dQ S : R → R) (y : Fin 3 → R)
    (row col : Fin 3) :
    rothD3Matrix dP dQ S y row col =
      match row.1 with
      | 0 => dP (y col)
      | 1 => dQ (y col)
      | _ => S (y col) := rfl

/-- Evaluation of the base change of `d3ClearedPoly P Q` along `φ : ℤ →+* R`. -/
theorem eval_d3ClearedPoly {R : Type*} [CommRing R] (φ : ℤ →+* R) (P Q : RatFunc ℚ)
    (y : Fin 3 → R) :
    MvPolynomial.eval y ((d3ClearedPoly P Q).map φ) =
      (rothD3Matrix
        (fun t ↦ ((ratDerivNum P * ratDerivDen Q * sDen P Q).map φ).eval t)
        (fun t ↦ ((ratDerivNum Q * ratDerivDen P * sDen P Q).map φ).eval t)
        (fun t ↦ ((sNum P Q * ratDerivDen P * ratDerivDen Q).map φ).eval t) y).det := by
  let ψ : MvPolynomial (Fin 3) ℤ →+* R := (MvPolynomial.eval y).comp (MvPolynomial.map φ)
  change ψ (d3ClearedMatrix P Q).det = _
  rw [RingHom.map_det]
  congr 1
  ext row col
  fin_cases row <;>
    simp [ψ, d3ClearedMatrix, rothD3Matrix_apply, map_mvVarPoly, eval_mvVarPoly]

end ClearedPolynomials

/-! ### 3. Base change of rational functions to fields of characteristic zero -/

section BaseChange

/-- Base change of `P : RatFunc ℚ` to `RatFunc L` via cleared integer numerator and denominator. -/
noncomputable def ratFuncBaseChange (L : Type*) [Field L] (P : RatFunc ℚ) :
    RatFunc L :=
  algebraMap L[X] (RatFunc L) ((ratNum P).map (Int.castRingHom L)) /
    algebraMap L[X] (RatFunc L) ((ratDen P).map (Int.castRingHom L))

/-- Definitional expansion of `ratFuncBaseChange`. -/
theorem ratFuncBaseChange_def (L : Type*) [Field L] (P : RatFunc ℚ) :
    ratFuncBaseChange L P =
      algebraMap L[X] (RatFunc L) ((ratNum P).map (Int.castRingHom L)) /
        algebraMap L[X] (RatFunc L) ((ratDen P).map (Int.castRingHom L)) := rfl

/-- Base change of `P : RatFunc ℚ` back to `ℚ` recovers `P`. -/
@[simp]
theorem ratFuncBaseChange_rat (P : RatFunc ℚ) : ratFuncBaseChange ℚ P = P := by
  rw [ratFuncBaseChange_def]
  exact algebraMap_ratNum_div_ratDen P

/-- The mapped denominator `(ratDen P).map (Int.castRingHom L)` is nonzero in `L[X]` whenever
`CharZero L`. -/
theorem ratDen_map_ne_zero (L : Type*) [Field L] [CharZero L] (P : RatFunc ℚ) :
    (ratDen P).map (Int.castRingHom L) ≠ 0 := by
  intro h0
  apply ratDen_ne_zero P
  exact Polynomial.map_injective (Int.castRingHom L) Int.cast_injective
    (h0.trans (Polynomial.map_zero _).symm)

private lemma linearIndependent_map_of_fieldHom {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) :
    ∀ {n : ℕ} (v : Fin n → K[X]),
      LinearIndependent K v → LinearIndependent L (fun i ↦ (v i).map φ)
  | 0, _, _ => by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact i.elim0
  | n + 1, v, hv => by
    have hv0 : v 0 ≠ 0 := hv.ne_zero 0
    let d : ℕ := (v 0).natDegree
    let a₀ : K := (v 0).coeff d
    have ha₀ : a₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv0
    have hφa₀ : φ a₀ ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr ha₀
    let r : Fin n → K := fun j ↦ (v j.succ).coeff d / a₀
    let w : Fin n → K[X] := fun j ↦ v j.succ - Polynomial.C (r j) * v 0
    have hw : LinearIndependent K w := by
      rw [Fintype.linearIndependent_iff]
      intro b hb
      let f : Fin (n + 1) → K := @Fin.cons n (fun _ ↦ K) (-∑ j : Fin n, b j * r j) b
      have hsum : ∑ i : Fin (n + 1), f i • v i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [f, Fin.cons_zero, Fin.cons_succ]
        calc (-∑ j : Fin n, b j * r j) • v 0 + ∑ j : Fin n, b j • v j.succ
            = ∑ j : Fin n, (-(b j * r j) • v 0 + b j • v j.succ) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_neg_distrib]
          _ = ∑ j : Fin n, b j • w j := Finset.sum_congr rfl fun j _ ↦ by
                simp only [w, Polynomial.smul_eq_C_mul, Polynomial.C_neg, Polynomial.C_mul]
                ring
          _ = 0 := hb
      have hcoeff := Fintype.linearIndependent_iff.mp hv f hsum
      intro j
      simpa [f] using hcoeff j.succ
    have ih := linearIndependent_map_of_fieldHom φ w hw
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c 0 = -∑ j : Fin n, c j.succ * φ (r j) := by
      have hcd : (∑ i : Fin (n + 1), c i • (v i).map φ).coeff d = 0 := by
        rw [hc, Polynomial.coeff_zero]
      rw [Fin.sum_univ_succ, Polynomial.coeff_add, Polynomial.smul_eq_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcd
      have hsum_d :
          (∑ j : Fin n, c j.succ • (v j.succ).map φ).coeff d =
            (∑ j : Fin n, c j.succ * φ (r j)) * φ a₀ := by
        rw [Polynomial.finsetSum_coeff, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          mul_assoc, ← map_mul]
        congr 2
        exact (div_mul_cancel₀ _ ha₀).symm
      rw [hsum_d] at hcd
      have hmul : (c 0 + ∑ j : Fin n, c j.succ * φ (r j)) * φ a₀ = 0 := by
        linear_combination hcd
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_right hφa₀)
    have hc_w : ∀ j : Fin n, c j.succ = 0 := by
      refine Fintype.linearIndependent_iff.mp ih (fun j ↦ c j.succ) ?_
      calc ∑ j : Fin n, c j.succ • (w j).map φ
          = ∑ j : Fin n, (-(c j.succ * φ (r j)) • (v 0).map φ + c j.succ • (v j.succ).map φ) :=
              Finset.sum_congr rfl fun j _ ↦ by
                simp only [w, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
                  Polynomial.smul_eq_C_mul, Polynomial.C_neg, Polynomial.C_mul]
                ring
        _ = (-∑ j : Fin n, c j.succ * φ (r j)) • (v 0).map φ +
              ∑ j : Fin n, c j.succ • (v j.succ).map φ := by
              rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_neg_distrib]
        _ = c 0 • (v 0).map φ + ∑ j : Fin n, c j.succ • (v j.succ).map φ := by rw [← hc0]
        _ = ∑ i : Fin (n + 1), c i • (v i).map φ :=
              (Fin.sum_univ_succ fun i : Fin (n + 1) ↦ c i • (v i).map φ).symm
        _ = 0 := hc
    intro i
    refine Fin.cases ?_ hc_w i
    simp [hc0, hc_w]

/-- Linear independence of integer polynomials over `ℚ` transfers to any field `L` of
characteristic zero. -/
theorem linearIndependent_map_of_charZero {L : Type*} [Field L] [CharZero L] {n : ℕ}
    (u : Fin n → ℤ[X]) (hu : LinearIndependent ℚ (fun i ↦ (u i).map (Int.castRingHom ℚ))) :
    LinearIndependent L (fun i ↦ (u i).map (Int.castRingHom L)) := by
  have hcomp : (fun i ↦ (u i).map (Int.castRingHom L)) =
      (fun i ↦ ((u i).map (Int.castRingHom ℚ)).map (algebraMap ℚ L)) := by
    funext i
    rw [Polynomial.map_map]
    congr 1
    ext k
    simp
  rw [hcomp]
  exact linearIndependent_map_of_fieldHom (algebraMap ℚ L) _ hu

/-- Base change preserves `L`-linear independence of `P, Q, 1` for every field `L` of
characteristic zero. -/
theorem ratFuncBaseChange_linearIndependent {L : Type*} [Field L] [CharZero L]
    {P Q : RatFunc ℚ} (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    LinearIndependent L ![ratFuncBaseChange L P, ratFuncBaseChange L Q, (1 : RatFunc L)] := by
  let u : Fin 3 → ℤ[X] := ![ratNum P * ratDen Q, ratNum Q * ratDen P, ratDen P * ratDen Q]
  have hu_rat : LinearIndependent ℚ (fun i ↦ (u i).map (Int.castRingHom ℚ)) :=
    cleared_triple_linearIndependent hPQ
  have hu_L : LinearIndependent L (fun i ↦ (u i).map (Int.castRingHom L)) :=
    linearIndependent_map_of_charZero u hu_rat
  have hbP : algebraMap L[X] (RatFunc L) ((ratDen P).map (Int.castRingHom L)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (ratDen_map_ne_zero L P)
  have hbQ : algebraMap L[X] (RatFunc L) ((ratDen Q).map (Int.castRingHom L)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (ratDen_map_ne_zero L Q)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.mp hu_L g ?_
  apply RatFunc.algebraMap_injective L
  rw [map_zero, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hg
  have hclear := congrArg
    (· * (algebraMap L[X] (RatFunc L) ((ratDen P).map (Int.castRingHom L)) *
      algebraMap L[X] (RatFunc L) ((ratDen Q).map (Int.castRingHom L)))) hg
  rw [zero_mul] at hclear
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def,
    Polynomial.algebraMap_eq, RatFunc.algebraMap_C, map_add, map_mul, Polynomial.map_mul, u]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def,
    IsScalarTower.algebraMap_apply L L[X] (RatFunc L), Polynomial.algebraMap_eq,
    RatFunc.algebraMap_C, ratFuncBaseChange_def] at hclear
  rw [← hclear]
  field_simp [hbP, hbQ]

/-- Formal derivative of `ratFuncBaseChange L P` as `ratDerivNum P / ratDerivDen P` over `L`. -/
theorem deriv_ratFuncBaseChange (L : Type*) [Field L] (P : RatFunc ℚ) :
    RatFunc.deriv (ratFuncBaseChange L P) =
      algebraMap L[X] (RatFunc L) ((ratDerivNum P).map (Int.castRingHom L)) /
        algebraMap L[X] (RatFunc L) ((ratDerivDen P).map (Int.castRingHom L)) := by
  rw [ratFuncBaseChange_def, RatFunc.deriv_div, ratDerivNum_def, ratDerivDen_def]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.derivative_map]

end BaseChange

end Papers.arxiv_2501_04887
