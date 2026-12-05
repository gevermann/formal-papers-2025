

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Laurent, Paul Underwood, "A Cubic
   Composite Test", arXiv:2505.02167v1, https://arxiv.org/abs/2505.02167v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import TauCeti.Algebra.Polynomial.XPow.SubC

/-!
# Companion Matrix Algebra and Third GCD Condition (`arXiv:2505.02167`, Section 4)

Lean 4 formalization of the companion-matrix algebra and characteristic-polynomial factorization in
Section 4 (*Third g.c.d.*) of Pierre Laurent and Paul Underwood, *A Cubic Composite Test*
(`arXiv:2505.02167`, `main.tex`, lines 64–90).

## Main declarations

- **Companion matrix of $x^3 - a x - a$**:
  - `CubicCompositeTest.cubicCompanion`, `CubicCompositeTest.cubicCompanion_def`,
    `CubicCompositeTest.cubicCompanion_apply`, `CubicCompositeTest.cubicCompanion_map`,
    `CubicCompositeTest.trace_cubicCompanion`, `CubicCompositeTest.det_cubicCompanion`,
    `CubicCompositeTest.charpoly_cubicCompanion`, `CubicCompositeTest.cubicCompanion_sq`,
    `CubicCompositeTest.cubicCompanion_cube`.
- **Scaled squared companion matrix and characteristic polynomial**:
  - `CubicCompositeTest.scaledSqCompanionUnit`, `CubicCompositeTest.scaledSqCompanionUnit_def`,
    `CubicCompositeTest.scaledSqCompanionUnit_eq`, `CubicCompositeTest.scaledSqCompanionUnit_map`,
    `CubicCompositeTest.trace_scaledSqCompanionUnit`,
    `CubicCompositeTest.det_scaledSqCompanionUnit`,
    `CubicCompositeTest.charpoly_scaledSqCompanionUnit`.
  - `CubicCompositeTest.scaledSqCompanion`, `CubicCompositeTest.scaledSqCompanion_def`,
    `CubicCompositeTest.scaledSqCompanion_zero`,
    `CubicCompositeTest.scaledSqCompanion_eq_scaledSqCompanionUnit`,
    `CubicCompositeTest.scaledSqCompanion_eq_of_ne_zero`,
    `CubicCompositeTest.scaledSqCompanion_map`,
    `CubicCompositeTest.trace_scaledSqCompanion`,
    `CubicCompositeTest.det_scaledSqCompanion`,
    `CubicCompositeTest.charpoly_scaledSqCompanion`.
- **The $a = 1 / 2$ factorization, $\gcd(2a - 1, n)$ bridge, and concrete witnesses**:
  - `CubicCompositeTest.charpoly_scaledSqCompanion_of_two_mul_sub_one_eq_zero`,
    `CubicCompositeTest.charpoly_scaledSqCompanion_half`,
    `CubicCompositeTest.charpoly_scaledSqCompanion_zmod_of_dvd`,
    `CubicCompositeTest.zmod_cast_ne_half_of_coprime`.
  - `CubicCompositeTest.charpoly_scaledSqCompanion_half_rat`,
    `CubicCompositeTest.charpoly_scaledSqCompanion_half_rat_irreducible`,
    `CubicCompositeTest.charpoly_scaledSqCompanion_seven_rat`,
    `CubicCompositeTest.composite_witness_13040299`.
  - Sharpness witnesses: `CubicCompositeTest.charpoly_scaledSqCompanion_zero_ne`,
    `CubicCompositeTest.charpoly_scaledSqCompanion_half_zmod2_ne`.

## Source correspondence

From `main.tex` (Section 4, `\section{Third g.c.d.}`, lines 64–90):
- Lines 66–79 (companion matrix of $x^3 - ax - a$ and characteristic polynomial of $-a^{-1} C_a^2$):
  `CubicCompositeTest.cubicCompanion`, `CubicCompositeTest.charpoly_cubicCompanion`,
  `CubicCompositeTest.cubicCompanion_sq`, `CubicCompositeTest.scaledSqCompanionUnit`,
  `CubicCompositeTest.scaledSqCompanion`, `CubicCompositeTest.charpoly_scaledSqCompanionUnit`,
  `CubicCompositeTest.charpoly_scaledSqCompanion`.
- Line 81 (factorization at $a = 1 / 2$ into $(z + 2)(z^2 + 1)$):
  `CubicCompositeTest.charpoly_scaledSqCompanion_of_two_mul_sub_one_eq_zero`,
  `CubicCompositeTest.charpoly_scaledSqCompanion_half`,
  `CubicCompositeTest.charpoly_scaledSqCompanion_half_rat`,
  `CubicCompositeTest.charpoly_scaledSqCompanion_half_rat_irreducible`.
- Lines 82–86 (checking $\gcd(2a - 1, n) = 1$ and the composite example $n = 13040299$,
  $a = 69121405197$):
  `CubicCompositeTest.charpoly_scaledSqCompanion_zmod_of_dvd`,
  `CubicCompositeTest.zmod_cast_ne_half_of_coprime`,
  `CubicCompositeTest.composite_witness_13040299`.

-/

@[expose] public section

namespace Papers.arxiv_2505_02167

open Matrix Polynomial

/-! ### Companion matrix of $x^3 - a x - a$ -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The $3 \times 3$ companion matrix
$\begin{pmatrix} 0 & a & a \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$
of the depressed cubic polynomial $X^3 - a X - a$ over a commutative ring `R`. -/
def cubicCompanion (a : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, a, a], ![1, 0, 0], ![0, 1, 0]]

/-- Definitional unfolding of `CubicCompositeTest.cubicCompanion`. -/
lemma cubicCompanion_def (a : R) :
    cubicCompanion a = Matrix.of ![![0, a, a], ![1, 0, 0], ![0, 1, 0]] :=
  rfl

/-- Entrywise evaluation of `CubicCompositeTest.cubicCompanion`. -/
lemma cubicCompanion_apply (a : R) (i j : Fin 3) :
    cubicCompanion a i j = ![![0, a, a], ![1, 0, 0], ![0, 1, 0]] i j :=
  rfl

/-- Coordinate `(0, 0)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_00 (a : R) : cubicCompanion a 0 0 = 0 := rfl

/-- Coordinate `(0, 1)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_01 (a : R) : cubicCompanion a 0 1 = a := rfl

/-- Coordinate `(0, 2)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_02 (a : R) : cubicCompanion a 0 2 = a := rfl

/-- Coordinate `(1, 0)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_10 (a : R) : cubicCompanion a 1 0 = 1 := rfl

/-- Coordinate `(1, 1)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_11 (a : R) : cubicCompanion a 1 1 = 0 := rfl

/-- Coordinate `(1, 2)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_12 (a : R) : cubicCompanion a 1 2 = 0 := rfl

/-- Coordinate `(2, 0)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_20 (a : R) : cubicCompanion a 2 0 = 0 := rfl

/-- Coordinate `(2, 1)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_21 (a : R) : cubicCompanion a 2 1 = 1 := rfl

/-- Coordinate `(2, 2)` of `cubicCompanion a`. -/
@[simp, grind =] lemma cubicCompanion_apply_22 (a : R) : cubicCompanion a 2 2 = 0 := rfl

/-- Applying a ring homomorphism `f : R →+* S` entrywise to `cubicCompanion a` yields
`cubicCompanion (f a)`. -/
@[simp, grind =]
theorem cubicCompanion_map {S : Type*} [CommRing S] (f : R →+* S) (a : R) :
    (cubicCompanion a).map f = cubicCompanion (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The trace of `cubicCompanion a` is `0`. -/
@[simp]
theorem trace_cubicCompanion (a : R) : (cubicCompanion a).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three]

/-- The determinant of `cubicCompanion a` equals `a`. -/
@[simp]
theorem det_cubicCompanion (a : R) : (cubicCompanion a).det = a := by
  simp [Matrix.det_fin_three]

/-- The characteristic polynomial of `cubicCompanion a` over any commutative ring `R` is
`X ^ 3 - C a * X - C a`. -/
theorem charpoly_cubicCompanion (a : R) :
    (cubicCompanion a).charpoly = X ^ 3 - C a * X - C a := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, cubicCompanion_apply_00, cubicCompanion_apply_11,
    cubicCompanion_apply_22, map_zero, sub_zero,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    cubicCompanion_apply_01, cubicCompanion_apply_02, cubicCompanion_apply_10,
    cubicCompanion_apply_12, cubicCompanion_apply_20, cubicCompanion_apply_21,
    map_one, neg_zero]
  ring

/-- Explicit entries of the squared companion matrix `(cubicCompanion a) ^ 2`. -/
theorem cubicCompanion_sq (a : R) :
    cubicCompanion a ^ 2 = Matrix.of ![![a, a, 0], ![0, a, a], ![1, 0, 0]] := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Cayley–Hamilton cubic identity for `cubicCompanion a`:
`cubicCompanion a ^ 3 = a • cubicCompanion a + a • 1`. -/
theorem cubicCompanion_cube (a : R) :
    cubicCompanion a ^ 3 = a • cubicCompanion a + a • 1 := by
  have h := Matrix.aeval_self_charpoly (cubicCompanion a)
  rw [charpoly_cubicCompanion, map_sub, map_sub, map_pow, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_sub, sub_eq_zero] at h
  exact h

/-! ### Scaled squared companion matrix over a commutative ring with unit `a` -/

/-- Over any commutative ring `R` and unit `a : Rˣ`, the scaled squared companion matrix
`(-((a⁻¹ : Rˣ) : R)) • (cubicCompanion (a : R) ^ 2)`. -/
def scaledSqCompanionUnit (a : Rˣ) : Matrix (Fin 3) (Fin 3) R :=
  (-((a⁻¹ : Rˣ) : R)) • (cubicCompanion (a : R) ^ 2)

/-- Definitional unfolding of `CubicCompositeTest.scaledSqCompanionUnit`. -/
lemma scaledSqCompanionUnit_def (a : Rˣ) :
    scaledSqCompanionUnit a = (-((a⁻¹ : Rˣ) : R)) • (cubicCompanion (a : R) ^ 2) :=
  rfl

/-- Explicit $3 \times 3$ matrix representation of `scaledSqCompanionUnit a`. -/
theorem scaledSqCompanionUnit_eq (a : Rˣ) :
    scaledSqCompanionUnit a =
      Matrix.of ![![-1, -1, 0], ![0, -1, -1], ![-((a⁻¹ : Rˣ) : R), 0, 0]] := by
  rw [scaledSqCompanionUnit_def, cubicCompanion_sq]
  have hinv : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, neg_mul, hinv]

/-- Coordinate `(0, 0)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_00 (a : Rˣ) :
    scaledSqCompanionUnit a 0 0 = -1 := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Coordinate `(0, 1)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_01 (a : Rˣ) :
    scaledSqCompanionUnit a 0 1 = -1 := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Coordinate `(0, 2)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_02 (a : Rˣ) :
    scaledSqCompanionUnit a 0 2 = 0 := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Coordinate `(1, 0)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_10 (a : Rˣ) :
    scaledSqCompanionUnit a 1 0 = 0 := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Coordinate `(1, 1)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_11 (a : Rˣ) :
    scaledSqCompanionUnit a 1 1 = -1 := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Coordinate `(1, 2)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_12 (a : Rˣ) :
    scaledSqCompanionUnit a 1 2 = -1 := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Coordinate `(2, 0)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_20 (a : Rˣ) :
    scaledSqCompanionUnit a 2 0 = -((a⁻¹ : Rˣ) : R) := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Coordinate `(2, 1)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_21 (a : Rˣ) :
    scaledSqCompanionUnit a 2 1 = 0 := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Coordinate `(2, 2)` of `scaledSqCompanionUnit a`. -/
@[simp, grind =] lemma scaledSqCompanionUnit_apply_22 (a : Rˣ) :
    scaledSqCompanionUnit a 2 2 = 0 := by
  rw [scaledSqCompanionUnit_eq]; rfl

/-- Applying a ring homomorphism `f : R →+* S` entrywise to `scaledSqCompanionUnit a` yields
`scaledSqCompanionUnit (Units.map f.toMonoidHom a)`. -/
@[simp, grind =]
theorem scaledSqCompanionUnit_map {S : Type*} [CommRing S] (f : R →+* S) (a : Rˣ) :
    (scaledSqCompanionUnit a).map f = scaledSqCompanionUnit (Units.map f.toMonoidHom a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The trace of `scaledSqCompanionUnit a` is `-2`. -/
@[simp]
theorem trace_scaledSqCompanionUnit (a : Rˣ) : (scaledSqCompanionUnit a).trace = -2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    scaledSqCompanionUnit_apply_00, scaledSqCompanionUnit_apply_11,
    scaledSqCompanionUnit_apply_22]
  ring

/-- The determinant of `scaledSqCompanionUnit a` is `-((a⁻¹ : Rˣ) : R)`. -/
@[simp]
theorem det_scaledSqCompanionUnit (a : Rˣ) :
    (scaledSqCompanionUnit a).det = -((a⁻¹ : Rˣ) : R) := by
  simp [Matrix.det_fin_three]

/-- Characteristic polynomial of `scaledSqCompanionUnit a` over any commutative ring `R`:
`(scaledSqCompanionUnit a).charpoly = X ^ 3 + C 2 * X ^ 2 + X + C ((a⁻¹ : Rˣ) : R)`. -/
theorem charpoly_scaledSqCompanionUnit (a : Rˣ) :
    (scaledSqCompanionUnit a).charpoly = X ^ 3 + C 2 * X ^ 2 + X + C ((a⁻¹ : Rˣ) : R) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, scaledSqCompanionUnit_apply_00,
    scaledSqCompanionUnit_apply_11, scaledSqCompanionUnit_apply_22,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    scaledSqCompanionUnit_apply_01, scaledSqCompanionUnit_apply_02,
    scaledSqCompanionUnit_apply_10, scaledSqCompanionUnit_apply_12,
    scaledSqCompanionUnit_apply_20, scaledSqCompanionUnit_apply_21,
    map_zero, map_neg, map_one, sub_zero, sub_neg_eq_add, neg_neg, neg_zero]
  rw [map_ofNat C 2]
  ring

end CommRing

/-! ### Scaled squared companion matrix over a field -/

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, the scaled squared companion matrix `(-a⁻¹) • (cubicCompanion a ^ 2)`.
For `a = 0`, totalized inversion `0⁻¹ = 0` yields the zero matrix. -/
def scaledSqCompanion (a : K) : Matrix (Fin 3) (Fin 3) K :=
  (-a⁻¹) • (cubicCompanion a ^ 2)

/-- Definitional unfolding of `CubicCompositeTest.scaledSqCompanion`. -/
lemma scaledSqCompanion_def (a : K) :
    scaledSqCompanion a = (-a⁻¹) • (cubicCompanion a ^ 2) :=
  rfl

/-- At `a = 0`, `scaledSqCompanion 0` is the zero matrix. -/
@[simp, grind =]
lemma scaledSqCompanion_zero : scaledSqCompanion (0 : K) = 0 := by
  simp [scaledSqCompanion_def]

/-- For nonzero `a : K`, `scaledSqCompanion a` coincides with
`scaledSqCompanionUnit (Units.mk0 a ha)`. -/
lemma scaledSqCompanion_eq_scaledSqCompanionUnit {a : K} (ha : a ≠ 0) :
    scaledSqCompanion a = scaledSqCompanionUnit (Units.mk0 a ha) :=
  rfl

/-- Explicit $3 \times 3$ matrix representation of `scaledSqCompanion a` for nonzero `a : K`. -/
theorem scaledSqCompanion_eq_of_ne_zero {a : K} (ha : a ≠ 0) :
    scaledSqCompanion a = Matrix.of ![![-1, -1, 0], ![0, -1, -1], ![-a⁻¹, 0, 0]] := by
  rw [scaledSqCompanion_eq_scaledSqCompanionUnit ha, scaledSqCompanionUnit_eq]
  rfl

/-- Coordinate `(0, 0)` of `scaledSqCompanion a` for nonzero `a : K`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_00 {a : K} (ha : a ≠ 0) :
    scaledSqCompanion a 0 0 = -1 := by
  rw [scaledSqCompanion_eq_of_ne_zero ha]; rfl

/-- Coordinate `(0, 1)` of `scaledSqCompanion a` for nonzero `a : K`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_01 {a : K} (ha : a ≠ 0) :
    scaledSqCompanion a 0 1 = -1 := by
  rw [scaledSqCompanion_eq_of_ne_zero ha]; rfl

/-- Coordinate `(0, 2)` of `scaledSqCompanion a`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_02 (a : K) :
    scaledSqCompanion a 0 2 = 0 := by
  simp [scaledSqCompanion_def, cubicCompanion_sq]

/-- Coordinate `(1, 0)` of `scaledSqCompanion a`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_10 (a : K) :
    scaledSqCompanion a 1 0 = 0 := by
  simp [scaledSqCompanion_def, cubicCompanion_sq]

/-- Coordinate `(1, 1)` of `scaledSqCompanion a` for nonzero `a : K`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_11 {a : K} (ha : a ≠ 0) :
    scaledSqCompanion a 1 1 = -1 := by
  rw [scaledSqCompanion_eq_of_ne_zero ha]; rfl

/-- Coordinate `(1, 2)` of `scaledSqCompanion a` for nonzero `a : K`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_12 {a : K} (ha : a ≠ 0) :
    scaledSqCompanion a 1 2 = -1 := by
  rw [scaledSqCompanion_eq_of_ne_zero ha]; rfl

/-- Coordinate `(2, 0)` of `scaledSqCompanion a`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_20 (a : K) :
    scaledSqCompanion a 2 0 = -a⁻¹ := by
  simp [scaledSqCompanion_def, cubicCompanion_sq]

/-- Coordinate `(2, 1)` of `scaledSqCompanion a`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_21 (a : K) :
    scaledSqCompanion a 2 1 = 0 := by
  simp [scaledSqCompanion_def, cubicCompanion_sq]

/-- Coordinate `(2, 2)` of `scaledSqCompanion a`. -/
@[simp, grind =] lemma scaledSqCompanion_apply_22 (a : K) :
    scaledSqCompanion a 2 2 = 0 := by
  simp [scaledSqCompanion_def, cubicCompanion_sq]

/-- Applying a field ring homomorphism `f : K →+* L` entrywise to `scaledSqCompanion a` yields
`scaledSqCompanion (f a)`. -/
@[simp, grind =]
theorem scaledSqCompanion_map {L : Type*} [Field L] (f : K →+* L) (a : K) :
    (scaledSqCompanion a).map f = scaledSqCompanion (f a) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hfa : f a ≠ 0 := (map_ne_zero f).mpr ha
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hfa]

/-- The trace of `scaledSqCompanion a` equals `-2` for `a ≠ 0`. -/
@[simp]
theorem trace_scaledSqCompanion {a : K} (ha : a ≠ 0) :
    (scaledSqCompanion a).trace = -2 := by
  rw [scaledSqCompanion_eq_scaledSqCompanionUnit ha, trace_scaledSqCompanionUnit]

/-- The determinant of `scaledSqCompanion a` equals `-a⁻¹` for every `a : K`. -/
@[simp]
theorem det_scaledSqCompanion (a : K) : (scaledSqCompanion a).det = -a⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [scaledSqCompanion_eq_scaledSqCompanionUnit ha, det_scaledSqCompanionUnit]
    rfl

/-- Characteristic polynomial of `scaledSqCompanion a` over a field `K` for `a ≠ 0`:
`(scaledSqCompanion a).charpoly = X ^ 3 + C 2 * X ^ 2 + X + C a⁻¹`. -/
theorem charpoly_scaledSqCompanion {a : K} (ha : a ≠ 0) :
    (scaledSqCompanion a).charpoly = X ^ 3 + C 2 * X ^ 2 + X + C a⁻¹ := by
  rw [scaledSqCompanion_eq_scaledSqCompanionUnit ha, charpoly_scaledSqCompanionUnit]
  rfl

/-- Sharpness of `ha : a ≠ 0` in `charpoly_scaledSqCompanion`: at `a = 0`, the characteristic
polynomial of `scaledSqCompanion 0 = 0` is `X ^ 3`, which differs from
`X ^ 3 + C 2 * X ^ 2 + X + C (0 : K)⁻¹` because the coefficient of `X` is `0 ≠ 1`. -/
theorem charpoly_scaledSqCompanion_zero_ne :
    (scaledSqCompanion (0 : K)).charpoly ≠ X ^ 3 + C 2 * X ^ 2 + X + C (0 : K)⁻¹ := by
  intro h
  rw [scaledSqCompanion_zero, Matrix.charpoly_zero, Fintype.card_fin] at h
  have h1 := congrArg (fun p : K[X] ↦ p.coeff 1) h
  simp [coeff_X] at h1

/-! ### Factorization at $a = 1 / 2$ and the $\gcd(2a - 1, n)$ bridge -/

/-- Whenever `2 * a - 1 = 0` in a field `K`, `(scaledSqCompanion a).charpoly` factors as
`(X + C 2) * (X ^ 2 + 1)`. -/
theorem charpoly_scaledSqCompanion_of_two_mul_sub_one_eq_zero {a : K} (ha : 2 * a - 1 = 0) :
    (scaledSqCompanion a).charpoly = (X + C 2) * (X ^ 2 + 1) := by
  have h2a : 2 * a = 1 := sub_eq_zero.mp ha
  have hne : a ≠ 0 := fun h ↦ by simp [h] at h2a
  have hinv : a⁻¹ = 2 := by
    rw [eq_comm]
    exact eq_inv_of_mul_eq_one_left h2a
  rw [charpoly_scaledSqCompanion hne, hinv]
  ring

/-- For `a = 1 / 2` in any field `K` with `(2 : K) ≠ 0`, `(scaledSqCompanion (1 / 2)).charpoly`
factors as `(X + C 2) * (X ^ 2 + 1)`. -/
theorem charpoly_scaledSqCompanion_half (h2 : (2 : K) ≠ 0) :
    (scaledSqCompanion (1 / 2 : K)).charpoly = (X + C 2) * (X ^ 2 + 1) := by
  apply charpoly_scaledSqCompanion_of_two_mul_sub_one_eq_zero
  rw [mul_one_div_cancel h2, sub_self]

end Field

section ZModAndRat

/-- Sharpness of `h2 : (2 : K) ≠ 0` in `charpoly_scaledSqCompanion_half`: over `ZMod 2`,
`(1 / 2 : ZMod 2) = 0`, so `(scaledSqCompanion (1 / 2 : ZMod 2)).charpoly = X ^ 3`, whereas
`(X + C 2) * (X ^ 2 + 1) = X ^ 3 + X`. -/
theorem charpoly_scaledSqCompanion_half_zmod2_ne :
    (scaledSqCompanion (1 / 2 : ZMod 2)).charpoly ≠ (X + C 2) * (X ^ 2 + 1) := by
  intro h
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, div_zero, scaledSqCompanion_zero, Matrix.charpoly_zero, Fintype.card_fin] at h
  have h1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h
  simp at h1

/-- If a prime `p` divides `2 * a - 1` in `ℤ`, then in `(ZMod p)[X]` the characteristic polynomial
`(scaledSqCompanion (a : ZMod p)).charpoly` factors as `(X + C 2) * (X ^ 2 + 1)`. -/
theorem charpoly_scaledSqCompanion_zmod_of_dvd {p : ℕ} [Fact p.Prime] {a : ℤ}
    (hdvd : (p : ℤ) ∣ 2 * a - 1) :
    (scaledSqCompanion (a : ZMod p)).charpoly = (X + C 2) * (X ^ 2 + 1) := by
  apply charpoly_scaledSqCompanion_of_two_mul_sub_one_eq_zero
  have hcast : ((2 * a - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  simpa using hcast

/-- If `Nat.Coprime (2 * a - 1).natAbs n` and `p` is a prime dividing `n`, then `2 * (a : ZMod p)
- 1 ≠ 0` (and in particular, for odd `p`, `(a : ZMod p) ≠ 1 / 2`). -/
theorem zmod_cast_ne_half_of_coprime {a : ℤ} {n p : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime (2 * a - 1).natAbs n) (hpn : p ∣ n) :
    2 * (a : ZMod p) - 1 ≠ 0 := by
  intro h0
  have hcast : ((2 * a - 1 : ℤ) : ZMod p) = 0 := by simpa using h0
  have hdvd_int : (p : ℤ) ∣ 2 * a - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hdvd_nat : p ∣ (2 * a - 1).natAbs := Int.natCast_dvd.mp hdvd_int
  have h1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd_nat hpn
  exact (Fact.out : p.Prime).not_dvd_one h1

/-- Over `ℚ`, for `a = 1 / 2`, the characteristic polynomial `(scaledSqCompanion (1 / 2)).charpoly`
equals `(X + 2) * (X ^ 2 + 1)`. -/
theorem charpoly_scaledSqCompanion_half_rat :
    (scaledSqCompanion (1 / 2 : ℚ)).charpoly = (X + 2) * (X ^ 2 + 1) := by
  have h := charpoly_scaledSqCompanion_half (K := ℚ) (by norm_num)
  simpa [map_ofNat] using h

/-- Over `ℚ`, `(scaledSqCompanion (1 / 2 : ℚ)).charpoly` factors into the two irreducible factors
`X + 2` and `X ^ 2 + 1`. -/
theorem charpoly_scaledSqCompanion_half_rat_irreducible :
    (scaledSqCompanion (1 / 2 : ℚ)).charpoly = (X + 2) * (X ^ 2 + 1) ∧
      Irreducible (X + 2 : ℚ[X]) ∧ Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  refine ⟨charpoly_scaledSqCompanion_half_rat, ?_, Polynomial.irreducible_X_sq_add_one ℚ⟩
  exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 2)

/-- Non-vacuity witness at the base parameter `a = 7 : ℚ`: `cubicCompanion 7` has characteristic
polynomial `X ^ 3 - 7 * X - 7` and `scaledSqCompanion 7` has characteristic polynomial
`X ^ 3 + 2 * X ^ 2 + X + C (1 / 7 : ℚ)`. -/
theorem charpoly_scaledSqCompanion_seven_rat :
    (cubicCompanion (7 : ℚ)).charpoly = X ^ 3 - 7 * X - 7 ∧
      (scaledSqCompanion (7 : ℚ)).charpoly = X ^ 3 + 2 * X ^ 2 + X + C (1 / 7 : ℚ) := by
  refine ⟨?_, ?_⟩
  · simpa [map_ofNat] using charpoly_cubicCompanion (7 : ℚ)
  · have h := charpoly_scaledSqCompanion (K := ℚ) (a := 7) (by norm_num)
    simpa [map_ofNat, one_div] using h

/-- Concrete composite witness from Section 4 (`n = 13040299 = 2833 * 4603`, `a = 69121405197`):
`n` is composite and `gcd (2 * a - 1) n = 2833`, revealing the nontrivial divisor `2833` of `n`. -/
theorem composite_witness_13040299 :
    ¬ Nat.Prime 13040299 ∧ Nat.gcd (2 * 69121405197 - 1) 13040299 = 2833 ∧
      1 < 2833 ∧ 2833 < 13040299 := by
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [show (13040299 : ℕ) = 2833 * 4603 by norm_num]
    exact Nat.not_prime_mul (by omega) (by omega)
  · have ha : 2 * 69121405197 - 1 = 2833 * 48797321 := by norm_num
    have hn : (13040299 : ℕ) = 2833 * 4603 := by norm_num
    rw [ha, hn, Nat.gcd_mul_left]
    have hcop : Nat.gcd 48797321 4603 = 1 := by
      refine Nat.dvd_one.mp ?_
      have hbez : 1770 * 48797321 = 18764123 * 4603 + 1 := by norm_num
      have hd1 : Nat.gcd 48797321 4603 ∣ 1770 * 48797321 :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 1770
      have hd2 : Nat.gcd 48797321 4603 ∣ 18764123 * 4603 :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 18764123
      rw [hbez] at hd1
      exact (Nat.dvd_add_right hd2).mp hd1
    rw [hcop, mul_one]

end ZModAndRat

end Papers.arxiv_2505_02167
