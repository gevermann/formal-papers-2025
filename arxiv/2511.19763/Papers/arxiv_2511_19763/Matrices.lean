module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bat-Od Battseren, Bayarmagnai Gombodorj, "A quadratic form of $p=3k+1$ primes", arXiv:2511.19763
(dated 2025-11-24), https://arxiv.org/abs/2511.19763. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases

/-!
# Matrix Generators, Piecewise Linear Involutions, and Quadratic-Form Invariance

This module formalizes the $3 \times 3$ integral matrix machinery from Section 2 of
Bat-Od Battseren and Bayarmagnai Gombodorj, *A quadratic form of $p = 3k + 1$ primes*
(`arXiv:2511.19763`, `prime_numbers_in_a_quadratic_form.tex`,
lines 138–160):

- The generating matrices `matB`, `matX`, and `matA = matB * matX` in `Matrix (Fin 3) (Fin 3) ℤ`
  satisfying `matB ^ 2 = 1`, `matX ^ 2 = 1`, `matA ^ 6 = 1`, and determinants `-1`, `1`, `-1`.
- The ten region matrices `matT : Fin 10 → Matrix (Fin 3) (Fin 3) ℤ` defined by `A`, `-X A^2`,
  `-A^2`, `X A^3`, `A^3`, `-X A^4`, `-A^4`, `X A^5`, `A^5`, `A^6`, together with the matrix
  involution and inverse relations `T₁ T₉ = T₃ T₇ = T₂² = T₄² = T₅² = T₆² = T₈² = T₁₀ = I₃`.
- Coordinate action `applyMatT` on `ℤ × ℤ × ℤ` and explicit preservation of the ternary quadratic
  form `quadForm3 (x, y, z) = 3 * x ^ 2 + y * z`.

## Main declarations

- `Papers.arxiv_2511_19763.matB`, `Papers.arxiv_2511_19763.matX`,
  `Papers.arxiv_2511_19763.matA`
- `Papers.arxiv_2511_19763.matB_sq`, `Papers.arxiv_2511_19763.matX_sq`,
  `Papers.arxiv_2511_19763.matA_pow_six`
- `Papers.arxiv_2511_19763.det_matB`, `Papers.arxiv_2511_19763.det_matX`,
  `Papers.arxiv_2511_19763.det_matA`
- `Papers.arxiv_2511_19763.matT`, `Papers.arxiv_2511_19763.matT_def`,
  `Papers.arxiv_2511_19763.vec3`
- `Papers.arxiv_2511_19763.applyMatT`, `Papers.arxiv_2511_19763.applyMatT_def`
- `Papers.arxiv_2511_19763.matT_zero_mul_eight`, `Papers.arxiv_2511_19763.matT_two_mul_six`,
  `Papers.arxiv_2511_19763.matT_one_sq`, `Papers.arxiv_2511_19763.matT_three_sq`,
  `Papers.arxiv_2511_19763.matT_four_sq`, `Papers.arxiv_2511_19763.matT_five_sq`,
  `Papers.arxiv_2511_19763.matT_seven_sq`, `Papers.arxiv_2511_19763.matT_nine_eq_one`
- `Papers.arxiv_2511_19763.quadFormVec`, `Papers.arxiv_2511_19763.quadForm3`,
  `Papers.arxiv_2511_19763.quadForm3_applyMatT`

## Source correspondence

- `prime_numbers_in_a_quadratic_form.tex`, Section 2 (lines 138–160):
  - Generating matrices $B, X, A = BX$: `matB`, `matX`, `matA`, `matA_def`.
  - Ten piecewise matrices $T_1, \dots, T_{10}$:
    `matT`, `applyMatT`, `applyMatT_zero`–`applyMatT_nine`.
  - Matrix relations `\label{formula}` (line 158): `matT_zero_mul_eight` through `matT_nine_eq_one`.
  - Quadratic form invariance: `quadForm3_applyMatT`.

## Formalization Notes

None in this module; the literal sign typo in the piecewise formula for $g|_{S_8}$ and missing
$y$ in $g|_{S_4}$ are recorded against `matT 3` and `matT 7` in `ErrataWitnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19763

/-- The reflection matrix $B \in \mathrm{GL}_3(\mathbb{Z})$ preserving $3x^2 + yz$. -/
def matB : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 6 | 2, 1 => -3 | 2, 2 => 1

/-- Definitional formula for `matB`. -/
theorem matB_def :
    matB = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 6 | 2, 1 => -3 | 2, 2 => 1) := rfl

/-- The coordinate-swap and sign-flip matrix $X \in \mathrm{SL}_3(\mathbb{Z})$ preserving
$3x^2 + yz$. -/
def matX : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0

/-- Definitional formula for `matX`. -/
theorem matX_def :
    matX = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0) := rfl

/-- The order-$6$ unimodular matrix $A = BX \in \mathrm{GL}_3(\mathbb{Z})$. -/
def matA : Matrix (Fin 3) (Fin 3) ℤ := matB * matX

/-- Definitional formula for `matA`. -/
theorem matA_def : matA = matB * matX := rfl

/-- Explicit entrywise formula for `matA`. -/
theorem matA_eq_of :
    matA = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => -6 | 2, 1 => 1 | 2, 2 => -3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA_def, matB_def, matX_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- `matB` is an involution: `matB ^ 2 = 1`. -/
@[simp] theorem matB_sq : matB ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, matB_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- `matX` is an involution: `matX ^ 2 = 1`. -/
@[simp] theorem matX_sq : matX ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, matX_def, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matA_sq_eq :
    matA ^ 2 = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => -5 | 0, 1 => 1 | 0, 2 => -2
      | 1, 0 => -6 | 1, 1 => 1 | 1, 2 => -3
      | 2, 0 => 12 | 2, 1 => -3 | 2, 2 => 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, matA_eq_of, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matA_cube_eq :
    matA ^ 3 = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 7 | 0, 1 => -2 | 0, 2 => 2
      | 1, 0 => 12 | 1, 1 => -3 | 1, 2 => 4
      | 2, 0 => -12 | 2, 1 => 4 | 2, 2 => -3) := by
  rw [pow_succ, matA_sq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA_eq_of, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matA_pow_four_eq :
    matA ^ 4 = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => -5 | 0, 1 => 2 | 0, 2 => -1
      | 1, 0 => -12 | 1, 1 => 4 | 1, 2 => -3
      | 2, 0 => 6 | 2, 1 => -3 | 2, 2 => 1) := by
  rw [pow_succ, matA_cube_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA_eq_of, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matA_pow_five_eq :
    matA ^ 5 = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0
      | 1, 0 => 6 | 1, 1 => -3 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0) := by
  rw [pow_succ, matA_pow_four_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA_eq_of, Matrix.mul_apply, Fin.sum_univ_three]

/-- `matA` has order dividing $6$: `matA ^ 6 = 1`. -/
@[simp] theorem matA_pow_six : matA ^ 6 = 1 := by
  rw [pow_succ, matA_pow_five_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA_eq_of, Matrix.mul_apply, Fin.sum_univ_three]

/-- `matB` has determinant `-1`. -/
@[simp] theorem det_matB : matB.det = -1 := by
  rw [Matrix.det_fin_three]
  simp [matB_def]

/-- `matX` has determinant `1`. -/
@[simp] theorem det_matX : matX.det = 1 := by
  rw [Matrix.det_fin_three]
  simp [matX_def]

/-- `matA` has determinant `-1`. -/
@[simp] theorem det_matA : matA.det = -1 := by
  rw [matA_def, Matrix.det_mul, det_matB, det_matX]
  norm_num

/-- The ten matrices `T₁, …, T₁₀` (indexed by `0, …, 9`) giving the piecewise action of $g$ on
the ten regions $S_1, \dots, S_{10}$. -/
def matT (i : Fin 10) : Matrix (Fin 3) (Fin 3) ℤ :=
  match i.1 with
  | 0 => matA
  | 1 => -(matX * matA ^ 2)
  | 2 => -(matA ^ 2)
  | 3 => matX * matA ^ 3
  | 4 => matA ^ 3
  | 5 => -(matX * matA ^ 4)
  | 6 => -(matA ^ 4)
  | 7 => matX * matA ^ 5
  | 8 => matA ^ 5
  | _ => matA ^ 6

/-- Definitional values of `matT`. -/
theorem matT_def :
    matT 0 = matA ∧ matT 1 = -(matX * matA ^ 2) ∧ matT 2 = -(matA ^ 2) ∧
      matT 3 = matX * matA ^ 3 ∧ matT 4 = matA ^ 3 ∧ matT 5 = -(matX * matA ^ 4) ∧
      matT 6 = -(matA ^ 4) ∧ matT 7 = matX * matA ^ 5 ∧ matT 8 = matA ^ 5 ∧
      matT 9 = matA ^ 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Inverse identity `T₁ * T₉ = I₃`. -/
@[simp] theorem matT_zero_mul_eight : matT 0 * matT 8 = 1 := by
  simp only [matT_def, ← pow_succ']
  exact matA_pow_six

/-- Inverse identity `T₉ * T₁ = I₃`. -/
@[simp] theorem matT_eight_mul_zero : matT 8 * matT 0 = 1 := by
  simp only [matT_def, ← pow_succ]
  exact matA_pow_six

/-- Inverse identity `T₃ * T₇ = I₃`. -/
@[simp] theorem matT_two_mul_six : matT 2 * matT 6 = 1 := by
  simp only [matT_def, neg_mul_neg, ← pow_add]
  exact matA_pow_six

/-- Inverse identity `T₇ * T₃ = I₃`. -/
@[simp] theorem matT_six_mul_two : matT 6 * matT 2 = 1 := by
  simp only [matT_def, neg_mul_neg, ← pow_add]
  exact matA_pow_six

/-- Involution identity `T₂² = I₃`. -/
@[simp] theorem matT_one_sq : matT 1 ^ 2 = 1 := by
  rw [matT_def.2.1, neg_sq, sq, matA_sq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Involution identity `T₄² = I₃`. -/
@[simp] theorem matT_three_sq : matT 3 ^ 2 = 1 := by
  rw [matT_def.2.2.2.1, sq, matA_cube_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Involution identity `T₅² = I₃`. -/
@[simp] theorem matT_four_sq : matT 4 ^ 2 = 1 := by
  simp only [matT_def, ← pow_mul]
  exact matA_pow_six

/-- Involution identity `T₆² = I₃`. -/
@[simp] theorem matT_five_sq : matT 5 ^ 2 = 1 := by
  rw [matT_def.2.2.2.2.2.1, neg_sq, sq, matA_pow_four_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Involution identity `T₈² = I₃`. -/
@[simp] theorem matT_seven_sq : matT 7 ^ 2 = 1 := by
  rw [matT_def.2.2.2.2.2.2.2.1, sq, matA_pow_five_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Identity `T₁₀ = I₃`. -/
@[simp] theorem matT_nine_eq_one : matT 9 = 1 := matA_pow_six

/-- Embeds a triple `(x, y, z) : ℤ × ℤ × ℤ` as a column vector in `Fin 3 → ℤ`. -/
def vec3 (v : ℤ × ℤ × ℤ) : Fin 3 → ℤ
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

/-- Definitional evaluation of `vec3`. -/
@[simp] theorem vec3_zero (v : ℤ × ℤ × ℤ) : vec3 v 0 = v.1 := rfl

/-- Definitional evaluation of `vec3` at coordinate `1`. -/
@[simp] theorem vec3_one (v : ℤ × ℤ × ℤ) : vec3 v 1 = v.2.1 := rfl

/-- Definitional evaluation of `vec3` at coordinate `2`. -/
@[simp] theorem vec3_two (v : ℤ × ℤ × ℤ) : vec3 v 2 = v.2.2 := rfl

/-- Action of the `i`-th matrix `matT i` on an integer triple `(x, y, z)`. -/
def applyMatT (i : Fin 10) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let u := (matT i).mulVec (vec3 v)
  (u 0, u 1, u 2)

/-- Definitional formula for `applyMatT`. -/
theorem applyMatT_def (i : Fin 10) (v : ℤ × ℤ × ℤ) :
    applyMatT i v =
      ((matT i).mulVec (vec3 v) 0, (matT i).mulVec (vec3 v) 1, (matT i).mulVec (vec3 v) 2) :=
  rfl

/-- Applying `applyMatT i` after `applyMatT j` corresponds to matrix multiplication
`matT i * matT j`. -/
theorem applyMatT_applyMatT (i j : Fin 10) (v : ℤ × ℤ × ℤ) :
    applyMatT i (applyMatT j v) =
      let u := (matT i * matT j).mulVec (vec3 v)
      (u 0, u 1, u 2) := by
  have hvec : vec3 (applyMatT j v) = (matT j).mulVec (vec3 v) := by
    ext k
    fin_cases k <;> rfl
  rw [applyMatT_def, hvec, Matrix.mulVec_mulVec]

/-- Explicit coordinate formula for `applyMatT 0` (`S₁`). -/
@[simp] theorem applyMatT_zero (x y z : ℤ) :
    applyMatT 0 (x, y, z) = (x + z, z, -6 * x + y - 3 * z) := by
  simp only [applyMatT_def, matT_def, matA_eq_of, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 1` (`S₂`). -/
@[simp] theorem applyMatT_one (x y z : ℤ) :
    applyMatT 1 (x, y, z) =
      (-5 * x + y - 2 * z, -12 * x + 3 * y - 4 * z, 6 * x - y + 3 * z) := by
  rw [applyMatT_def, matT_def.2.1, matA_sq_eq]
  simp only [matX_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.neg_apply,
    Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 2` (`S₃`). -/
@[simp] theorem applyMatT_two (x y z : ℤ) :
    applyMatT 2 (x, y, z) =
      (5 * x - y + 2 * z, 6 * x - y + 3 * z, -12 * x + 3 * y - 4 * z) := by
  rw [applyMatT_def, matT_def.2.2.1, matA_sq_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 3` (`S₄`). -/
@[simp] theorem applyMatT_three (x y z : ℤ) :
    applyMatT 3 (x, y, z) =
      (-7 * x + 2 * y - 2 * z, -12 * x + 4 * y - 3 * z, 12 * x - 3 * y + 4 * z) := by
  rw [applyMatT_def, matT_def.2.2.2.1, matA_cube_eq]
  simp only [matX_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 4` (`S₅`). -/
@[simp] theorem applyMatT_four (x y z : ℤ) :
    applyMatT 4 (x, y, z) =
      (7 * x - 2 * y + 2 * z, 12 * x - 3 * y + 4 * z, -12 * x + 4 * y - 3 * z) := by
  rw [applyMatT_def, matT_def.2.2.2.2.1, matA_cube_eq]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 5` (`S₆`). -/
@[simp] theorem applyMatT_five (x y z : ℤ) :
    applyMatT 5 (x, y, z) =
      (-5 * x + 2 * y - z, -6 * x + 3 * y - z, 12 * x - 4 * y + 3 * z) := by
  rw [applyMatT_def, matT_def.2.2.2.2.2.1, matA_pow_four_eq]
  simp only [matX_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.neg_apply,
    Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 6` (`S₇`). -/
@[simp] theorem applyMatT_six (x y z : ℤ) :
    applyMatT 6 (x, y, z) =
      (5 * x - 2 * y + z, 12 * x - 4 * y + 3 * z, -6 * x + 3 * y - z) := by
  rw [applyMatT_def, matT_def.2.2.2.2.2.2.1, matA_pow_four_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 7` (`S₈`). -/
@[simp] theorem applyMatT_seven (x y z : ℤ) :
    applyMatT 7 (x, y, z) = (-x + y, y, 6 * x - 3 * y + z) := by
  rw [applyMatT_def, matT_def.2.2.2.2.2.2.2.1, matA_pow_five_eq]
  simp only [matX_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 8` (`S₉`). -/
@[simp] theorem applyMatT_eight (x y z : ℤ) :
    applyMatT 8 (x, y, z) = (x - y, 6 * x - 3 * y + z, y) := by
  rw [applyMatT_def, matT_def.2.2.2.2.2.2.2.2.1, matA_pow_five_eq]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ext <;> (dsimp; ring)

/-- Explicit coordinate formula for `applyMatT 9` (`S₁₀`). -/
@[simp] theorem applyMatT_nine (x y z : ℤ) : applyMatT 9 (x, y, z) = (x, y, z) := by
  rw [applyMatT_def, matT_nine_eq_one, Matrix.one_mulVec]
  rfl

/-- Composition identity `applyMatT 0 (applyMatT 8 v) = v`. -/
theorem applyMatT_zero_eight (v : ℤ × ℤ × ℤ) : applyMatT 0 (applyMatT 8 v) = v := by
  rw [applyMatT_applyMatT, matT_zero_mul_eight, Matrix.one_mulVec]
  rfl

/-- Composition identity `applyMatT 8 (applyMatT 0 v) = v`. -/
theorem applyMatT_eight_zero (v : ℤ × ℤ × ℤ) : applyMatT 8 (applyMatT 0 v) = v := by
  rw [applyMatT_applyMatT, matT_eight_mul_zero, Matrix.one_mulVec]
  rfl

/-- Composition identity `applyMatT 2 (applyMatT 6 v) = v`. -/
theorem applyMatT_two_six (v : ℤ × ℤ × ℤ) : applyMatT 2 (applyMatT 6 v) = v := by
  rw [applyMatT_applyMatT, matT_two_mul_six, Matrix.one_mulVec]
  rfl

/-- Composition identity `applyMatT 6 (applyMatT 2 v) = v`. -/
theorem applyMatT_six_two (v : ℤ × ℤ × ℤ) : applyMatT 6 (applyMatT 2 v) = v := by
  rw [applyMatT_applyMatT, matT_six_mul_two, Matrix.one_mulVec]
  rfl

/-- Involution identity `applyMatT 1 (applyMatT 1 v) = v`. -/
theorem applyMatT_one_one (v : ℤ × ℤ × ℤ) : applyMatT 1 (applyMatT 1 v) = v := by
  rw [applyMatT_applyMatT, ← sq, matT_one_sq, Matrix.one_mulVec]
  rfl

/-- Involution identity `applyMatT 3 (applyMatT 3 v) = v`. -/
theorem applyMatT_three_three (v : ℤ × ℤ × ℤ) : applyMatT 3 (applyMatT 3 v) = v := by
  rw [applyMatT_applyMatT, ← sq, matT_three_sq, Matrix.one_mulVec]
  rfl

/-- Involution identity `applyMatT 4 (applyMatT 4 v) = v`. -/
theorem applyMatT_four_four (v : ℤ × ℤ × ℤ) : applyMatT 4 (applyMatT 4 v) = v := by
  rw [applyMatT_applyMatT, ← sq, matT_four_sq, Matrix.one_mulVec]
  rfl

/-- Involution identity `applyMatT 5 (applyMatT 5 v) = v`. -/
theorem applyMatT_five_five (v : ℤ × ℤ × ℤ) : applyMatT 5 (applyMatT 5 v) = v := by
  rw [applyMatT_applyMatT, ← sq, matT_five_sq, Matrix.one_mulVec]
  rfl

/-- Involution identity `applyMatT 7 (applyMatT 7 v) = v`. -/
theorem applyMatT_seven_seven (v : ℤ × ℤ × ℤ) : applyMatT 7 (applyMatT 7 v) = v := by
  rw [applyMatT_applyMatT, ← sq, matT_seven_sq, Matrix.one_mulVec]
  rfl

/-- The ternary quadratic form `3 * u 0 ^ 2 + u 1 * u 2` on column vectors `Fin 3 → ℤ`. -/
def quadFormVec (u : Fin 3 → ℤ) : ℤ := 3 * u 0 ^ 2 + u 1 * u 2

/-- Definitional formula for `quadFormVec`. -/
theorem quadFormVec_def (u : Fin 3 → ℤ) : quadFormVec u = 3 * u 0 ^ 2 + u 1 * u 2 := rfl

/-- The ternary quadratic form `3 * x ^ 2 + y * z` on integer triples `ℤ × ℤ × ℤ`. -/
def quadForm3 (v : ℤ × ℤ × ℤ) : ℤ := 3 * v.1 ^ 2 + v.2.1 * v.2.2

/-- Definitional formula for `quadForm3`. -/
theorem quadForm3_def (v : ℤ × ℤ × ℤ) : quadForm3 v = 3 * v.1 ^ 2 + v.2.1 * v.2.2 := rfl

/-- Agreement between `quadFormVec (vec3 v)` and `quadForm3 v`. -/
@[simp] theorem quadFormVec_vec3 (v : ℤ × ℤ × ℤ) : quadFormVec (vec3 v) = quadForm3 v := rfl

/-- `matB` preserves `quadFormVec`. -/
@[simp] theorem quadFormVec_matB_mulVec (u : Fin 3 → ℤ) :
    quadFormVec (matB.mulVec u) = quadFormVec u := by
  simp only [quadFormVec_def, matB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.of_apply]
  ring

/-- `matX` preserves `quadFormVec`. -/
@[simp] theorem quadFormVec_matX_mulVec (u : Fin 3 → ℤ) :
    quadFormVec (matX.mulVec u) = quadFormVec u := by
  simp only [quadFormVec_def, matX_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.of_apply]
  ring

/-- Negation preserves `quadFormVec`. -/
@[simp] theorem quadFormVec_neg (u : Fin 3 → ℤ) : quadFormVec (-u) = quadFormVec u := by
  simp only [quadFormVec_def, Pi.neg_apply]
  ring

/-- `matA = matB * matX` preserves `quadFormVec`. -/
@[simp] theorem quadFormVec_matA_mulVec (u : Fin 3 → ℤ) :
    quadFormVec (matA.mulVec u) = quadFormVec u := by
  rw [matA_def, ← Matrix.mulVec_mulVec, quadFormVec_matB_mulVec, quadFormVec_matX_mulVec]

private lemma quadFormVec_matA_pow_mulVec (k : ℕ) (u : Fin 3 → ℤ) :
    quadFormVec ((matA ^ k).mulVec u) = quadFormVec u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, quadFormVec_matA_mulVec, ih]

/-- Every matrix `matT i` preserves `quadForm3`. -/
@[simp] theorem quadForm3_applyMatT (i : Fin 10) (v : ℤ × ℤ × ℤ) :
    quadForm3 (applyMatT i v) = quadForm3 v := by
  have hvec : quadForm3 (applyMatT i v) = quadFormVec ((matT i).mulVec (vec3 v)) := rfl
  rw [hvec, ← quadFormVec_vec3]
  fin_cases i <;>
    simp only [matT, Matrix.neg_mulVec, quadFormVec_neg, ← Matrix.mulVec_mulVec,
      quadFormVec_matX_mulVec, quadFormVec_matA_mulVec, quadFormVec_matA_pow_mulVec]

end Papers.arxiv_2511_19763
