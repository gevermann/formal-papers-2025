module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On pairs
   of triangular numbers whose product is a perfect square and pairs of intervals of successive
   integers with equal sums of squares", arXiv:2508.06598v4, https://arxiv.org/abs/2508.06598.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Square-Product Triangular Pairs and Equal Square-Sum Intervals

This module defines the shared mathematical objects of Vladimir Gurvich and Mariya Naumova,
*On pairs of triangular numbers whose product is a perfect square and pairs of intervals of
successive integers with equal sums of squares* (`arXiv:2508.06598v4`), stated on canonical
`Mathlib` carriers (`ℤ`, `ℕ`, `ℚ`, `Finset.Icc`, `IsSquare`, `PythagoreanTriple`, `Polynomial`,
`Nat.factorial`, `Nat.doubleFactorial`).

## Main declarations

- `Papers.arxiv_2508_06598.intervalSumSq`: sum of squares over a closed integer interval `[a, b]`.
- `Papers.arxiv_2508_06598.EqualIntervalSumSq`: main Diophantine equation `(n - m)^2 + ⋯ +
  (n + k)^2 = (n + k + j + 1)^2 + ⋯ + (n + 2k + j)^2`.
- `Papers.arxiv_2508_06598.quadCoeffA`, `quadCoeffB`, `quadCoeffC`, `discriminant`: quadratic
  equation coefficients and discriminant `D(j, m, k)`.
- `Papers.arxiv_2508_06598.triangularNumber`, `IsSquareTriangular`, `quadraticNumber`,
  `IsSquarePair`, `IsBiPythagoreanPair`: triangular numbers, quadratic numbers `Π(k, j)`, and
  square / bi-Pythagorean pairs.
- `Papers.arxiv_2508_06598.pellX`, `sqTriangularIndex`, `pellTD`, `IsNearIsoscelesTriple`,
  `nearIsoscelesLeg`, `nearIsoscelesGap`: Pell sequence, Euler square-triangular parameterization,
  and near-isosceles Pythagorean triple sequences.
- `Papers.arxiv_2508_06598.evenCoeffA`, `evenCoeffB`, `evenCoeffC`, `oddCoeffA`, `oddCoeffB`,
  `oddCoeffC`, `polyA`, `polyB`, `polyC`, `polyJ`: explicit factorial and double-factorial
  coefficient sequences and polynomials realizing square quadratic numbers for `m = 0`.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Abstract (lines 132–151),
  Section 1 `\label{eq-a}`–`\label{eq-b}` (lines 254–264), Section 2 (lines 421–595), Sections 3–5
  (lines 596–1211), Section 8 `\label{eq1}` (lines 1788–1793), Section 8.3
  `\label{eq2a}`–`\label{e-disc}` (lines 1978–1990), and Sections 8.4.1–8.4.3 (lines 1992–2210).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2508_06598

open scoped BigOperators Nat Polynomial

/-! ### Interval sums of squares and quadratic reduction parameters -/

/-- The sum of squares `∑_{x = a}^b x^2` over the closed integer interval `Finset.Icc a b`. -/
def intervalSumSq (a b : ℤ) : ℤ :=
  ∑ x ∈ Finset.Icc a b, x ^ 2

lemma intervalSumSq_def (a b : ℤ) :
    intervalSumSq a b = ∑ x ∈ Finset.Icc a b, x ^ 2 := by
  rfl

@[simp]
lemma intervalSumSq_self (a : ℤ) : intervalSumSq a a = a ^ 2 := by
  simp [intervalSumSq]

lemma intervalSumSq_of_lt {a b : ℤ} (h : b < a) : intervalSumSq a b = 0 := by
  rw [intervalSumSq, Finset.Icc_eq_empty (not_le.mpr h), Finset.sum_empty]

/-- The main Diophantine equation `(n - m)^2 + ⋯ + (n + k)^2 =
(n + k + j + 1)^2 + ⋯ + (n + 2k + j)^2` on integers `j, m, k, n`. -/
def EqualIntervalSumSq (j m k n : ℤ) : Prop :=
  intervalSumSq (n - m) (n + k) = intervalSumSq (n + k + j + 1) (n + 2 * k + j)

lemma equalIntervalSumSq_def (j m k n : ℤ) :
    EqualIntervalSumSq j m k n ↔
      intervalSumSq (n - m) (n + k) = intervalSumSq (n + k + j + 1) (n + 2 * k + j) := by
  rfl

/-- Leading coefficient `a = m + 1` of the quadratic form of `EqualIntervalSumSq` in `n`. -/
def quadCoeffA (m : ℤ) : ℤ := m + 1

@[simp]
lemma quadCoeffA_apply (m : ℤ) : quadCoeffA m = m + 1 := by
  rfl

/-- Linear coefficient `b = -(2k(j + k) + m(m + 1))` of the quadratic form in `n`. -/
def quadCoeffB (j m k : ℤ) : ℤ := -(2 * k * (j + k) + m * (m + 1))

@[simp]
lemma quadCoeffB_apply (j m k : ℤ) :
    quadCoeffB j m k = -(2 * k * (j + k) + m * (m + 1)) := by
  rfl

/-- Constant term `c = -(k(j + k)(j + 2k + 1) - m(2m^2 + 3m + 1)/6)` over `ℚ`. -/
def quadCoeffC (j m k : ℤ) : ℚ :=
  -((k : ℚ) * (j + k) * (j + 2 * k + 1) - (m : ℚ) * (2 * m ^ 2 + 3 * m + 1) / 6)

lemma quadCoeffC_def (j m k : ℤ) :
    quadCoeffC j m k =
      -((k : ℚ) * (j + k) * (j + 2 * k + 1) - (m : ℚ) * (2 * m ^ 2 + 3 * m + 1) / 6) := by
  rfl

/-- Integer numerator `6 * c` of `quadCoeffC`, avoiding division. -/
def sixMulQuadCoeffC (j m k : ℤ) : ℤ :=
  -(6 * k * (j + k) * (j + 2 * k + 1) - m * (2 * m ^ 2 + 3 * m + 1))

lemma sixMulQuadCoeffC_def (j m k : ℤ) :
    sixMulQuadCoeffC j m k =
      -(6 * k * (j + k) * (j + 2 * k + 1) - m * (2 * m ^ 2 + 3 * m + 1)) := by
  rfl

/-- Every integer `m` satisfies `3 ∣ m * (m + 1)^2 * (m + 2)`. -/
theorem three_dvd_discriminant_subterm (m : ℤ) :
    (3 : ℤ) ∣ m * (m + 1) ^ 2 * (m + 2) := by
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    exact ⟨q * (3 * q + 1) ^ 2 * (3 * q + 2), by ring⟩
  · have hd : (3 : ℤ) ∣ m + 2 := Int.dvd_of_emod_eq_zero (by omega)
    rcases hd with ⟨q, hq⟩
    exact ⟨m * (m + 1) ^ 2 * q, by rw [hq]; ring⟩
  · have hd : (3 : ℤ) ∣ m + 1 := Int.dvd_of_emod_eq_zero (by omega)
    rcases hd with ⟨q, hq⟩
    exact ⟨m * (3 * q ^ 2) * (m + 2), by rw [hq]; ring⟩

/-- Every integer `m` satisfies `6 ∣ m * (2m^2 + 3m + 1)`. -/
theorem six_dvd_cubic_sum_term (m : ℤ) :
    (6 : ℤ) ∣ m * (2 * m ^ 2 + 3 * m + 1) := by
  have hmod :
      m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
  · obtain ⟨q, hq⟩ : (6 : ℤ) ∣ m := Int.dvd_of_emod_eq_zero h0
    exact ⟨q * (2 * m ^ 2 + 3 * m + 1), by rw [hq]; ring⟩
  · obtain ⟨q, hq⟩ : (6 : ℤ) ∣ m - 1 := Int.dvd_of_emod_eq_zero (by omega)
    have hm : m = 6 * q + 1 := by linarith
    exact ⟨(6 * q + 1) * (12 * q ^ 2 + 7 * q + 1), by rw [hm]; ring⟩
  · obtain ⟨q, hq⟩ : (6 : ℤ) ∣ m - 2 := Int.dvd_of_emod_eq_zero (by omega)
    have hm : m = 6 * q + 2 := by linarith
    exact ⟨(3 * q + 1) * (24 * q ^ 2 + 22 * q + 5), by rw [hm]; ring⟩
  · obtain ⟨q, hq⟩ : (6 : ℤ) ∣ m - 3 := Int.dvd_of_emod_eq_zero (by omega)
    have hm : m = 6 * q + 3 := by linarith
    exact ⟨(2 * q + 1) * (36 * q ^ 2 + 45 * q + 14), by rw [hm]; ring⟩
  · obtain ⟨q, hq⟩ : (6 : ℤ) ∣ m - 4 := Int.dvd_of_emod_eq_zero (by omega)
    have hm : m = 6 * q + 4 := by linarith
    exact ⟨(3 * q + 2) * (24 * q ^ 2 + 38 * q + 15), by rw [hm]; ring⟩
  · obtain ⟨q, hq⟩ : (6 : ℤ) ∣ m - 5 := Int.dvd_of_emod_eq_zero (by omega)
    have hm : m = 6 * q + 5 := by linarith
    exact ⟨(6 * q + 5) * (12 * q ^ 2 + 23 * q + 11), by rw [hm]; ring⟩

/-- Integer constant term `c` of the quadratic equation in `n` (well-defined in `ℤ` by
`six_dvd_cubic_sum_term`). -/
def quadCoeffCInt (j m k : ℤ) : ℤ :=
  -(k * (j + k) * (j + 2 * k + 1) - m * (2 * m ^ 2 + 3 * m + 1) / 6)

lemma cast_quadCoeffCInt (j m k : ℤ) :
    (quadCoeffCInt j m k : ℚ) = quadCoeffC j m k := by
  obtain ⟨q, hq⟩ := six_dvd_cubic_sum_term m
  have hdiv : m * (2 * m ^ 2 + 3 * m + 1) / 6 = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hqQ : (m : ℚ) * (2 * (m : ℚ) ^ 2 + 3 * (m : ℚ) + 1) = 6 * (q : ℚ) := by
    exact_mod_cast hq
  rw [quadCoeffCInt, quadCoeffC, hdiv, hqQ]
  push_cast
  ring

/-- The discriminant `D(j, m, k)` of the quadratic equation for `n`. -/
def discriminant (j m k : ℤ) : ℤ :=
  4 * k * (j * (k + m + 1) * (j + 2 * k + m + 1) + k * (k + m + 1) ^ 2) -
    m * (m + 1) ^ 2 * (m + 2) / 3

lemma discriminant_def (j m k : ℤ) :
    discriminant j m k =
      4 * k * (j * (k + m + 1) * (j + 2 * k + m + 1) + k * (k + m + 1) ^ 2) -
        m * (m + 1) ^ 2 * (m + 2) / 3 := by
  rfl

/-- Exact rational expression for `discriminant j m k`, matching equation `(24)`. -/
theorem cast_discriminant (j m k : ℤ) :
    (discriminant j m k : ℚ) =
      4 * (k : ℚ) *
          ((j : ℚ) * (k + m + 1) * (j + 2 * k + m + 1) + (k : ℚ) * (k + m + 1) ^ 2) -
        (m : ℚ) * (m + 1) ^ 2 * (m + 2) / 3 := by
  obtain ⟨q, hq⟩ := three_dvd_discriminant_subterm m
  have hdiv : m * (m + 1) ^ 2 * (m + 2) / 3 = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hqQ : (m : ℚ) * ((m : ℚ) + 1) ^ 2 * ((m : ℚ) + 2) = 3 * (q : ℚ) := by
    exact_mod_cast hq
  rw [discriminant, hdiv, hqQ]
  push_cast
  ring

/-! ### Triangular numbers, quadratic numbers, and square pairs -/

/-- The `t`-th triangular number `t(t + 1)/2` for `t : ℕ`. -/
def triangularNumber (t : ℕ) : ℕ :=
  t * (t + 1) / 2

lemma triangularNumber_def (t : ℕ) : triangularNumber t = t * (t + 1) / 2 := by
  rfl

@[simp]
lemma triangularNumber_zero : triangularNumber 0 = 0 := by
  rfl

@[simp]
lemma triangularNumber_one : triangularNumber 1 = 1 := by
  rfl

/-- Twice the `t`-th triangular number is `t * (t + 1)`. -/
theorem two_mul_triangularNumber (t : ℕ) :
    2 * triangularNumber t = t * (t + 1) := by
  rw [triangularNumber, Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd]

lemma cast_triangularNumber (t : ℕ) :
    (triangularNumber t : ℚ) = (t : ℚ) * (t + 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_triangularNumber t)
  push_cast at h
  linarith

/-- Predicate that the `t`-th triangular number `t(t + 1)/2` is a perfect square. -/
def IsSquareTriangular (t : ℕ) : Prop :=
  IsSquare (triangularNumber t)

@[simp]
lemma isSquareTriangular_iff (t : ℕ) :
    IsSquareTriangular t ↔ IsSquare (triangularNumber t) := by
  rfl

/-- Gurvich–Naumova quadratic number `Π(k, j) = k(k + 1)(k + j)(k + j + 1)` on `ℕ`. -/
def quadraticNumber (k j : ℕ) : ℕ :=
  k * (k + 1) * (k + j) * (k + j + 1)

lemma quadraticNumber_def (k j : ℕ) :
    quadraticNumber k j = k * (k + 1) * (k + j) * (k + j + 1) := by
  rfl

@[simp]
lemma quadraticNumber_zero_left (j : ℕ) : quadraticNumber 0 j = 0 := by
  simp [quadraticNumber]

@[simp]
lemma quadraticNumber_zero_right (k : ℕ) :
    quadraticNumber k 0 = (k * (k + 1)) ^ 2 := by
  simp [quadraticNumber]
  ring

/-- A quadratic number `Π(k, j)` is `4` times the product of the triangular numbers at `k` and
`k + j`. -/
theorem quadraticNumber_eq_four_mul_triangular (k j : ℕ) :
    quadraticNumber k j = 4 * triangularNumber k * triangularNumber (k + j) := by
  have hk := two_mul_triangularNumber k
  have hkj := two_mul_triangularNumber (k + j)
  calc
    quadraticNumber k j = (k * (k + 1)) * ((k + j) * (k + j + 1)) := by
      simp [quadraticNumber, mul_assoc]
    _ = (2 * triangularNumber k) * (2 * triangularNumber (k + j)) := by rw [hk, hkj]
    _ = 4 * triangularNumber k * triangularNumber (k + j) := by ring

/-- Integer extension `Π(k, j) = k(k + 1)(k + j)(k + j + 1)` on `ℤ`. -/
def quadraticNumberInt (k j : ℤ) : ℤ :=
  k * (k + 1) * (k + j) * (k + j + 1)

lemma quadraticNumberInt_def (k j : ℤ) :
    quadraticNumberInt k j = k * (k + 1) * (k + j) * (k + j + 1) := by
  rfl

@[simp]
lemma quadraticNumberInt_natCast (k j : ℕ) :
    quadraticNumberInt (k : ℤ) (j : ℤ) = (quadraticNumber k j : ℤ) := by
  simp [quadraticNumberInt, quadraticNumber]

/-- A pair `(k, j)` is square if `Π(k, j) = k(k + 1)(k + j)(k + j + 1)` is a perfect square. -/
def IsSquarePair (k j : ℕ) : Prop :=
  IsSquare (quadraticNumber k j)

@[simp]
lemma isSquarePair_iff (k j : ℕ) :
    IsSquarePair k j ↔ IsSquare (quadraticNumber k j) := by
  rfl

/-- A pair `(k, j)` is bi-Pythagorean if both `k(k + 1)/2` and `(k + j)(k + j + 1)/2` are perfect
squares. -/
def IsBiPythagoreanPair (k j : ℕ) : Prop :=
  IsSquareTriangular k ∧ IsSquareTriangular (k + j)

@[simp]
lemma isBiPythagoreanPair_iff (k j : ℕ) :
    IsBiPythagoreanPair k j ↔ IsSquareTriangular k ∧ IsSquareTriangular (k + j) := by
  rfl

/-! ### Pell numbers, square-triangular sequence, and near-isosceles Pythagorean triples -/

/-- The Pell sequence `x_0 = 0, x_1 = 1, x_{i+2} = 2 x_{i+1} + x_i`. -/
def pellX : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => 2 * pellX (i + 1) + pellX i

@[simp] lemma pellX_zero : pellX 0 = 0 := by rfl
@[simp] lemma pellX_one : pellX 1 = 1 := by rfl
lemma pellX_two : pellX 2 = 2 := by rfl
@[simp] lemma pellX_add_two (i : ℕ) : pellX (i + 2) = 2 * pellX (i + 1) + pellX i := by rfl

/-- Sequence `t_i` of square-triangular indices defined via `pellX`: `2 x_i^2` when `i` is even,
and `(x_{i-1} + x_i)^2` when `i` is odd. -/
def sqTriangularIndex (i : ℕ) : ℕ :=
  if Even i then 2 * pellX i ^ 2 else (pellX (i - 1) + pellX i) ^ 2

lemma sqTriangularIndex_def (i : ℕ) :
    sqTriangularIndex i =
      if Even i then 2 * pellX i ^ 2 else (pellX (i - 1) + pellX i) ^ 2 := by
  rfl

lemma sqTriangularIndex_of_even {i : ℕ} (hi : Even i) :
    sqTriangularIndex i = 2 * pellX i ^ 2 := by
  simp [sqTriangularIndex, hi]

lemma sqTriangularIndex_of_odd {i : ℕ} (hi : Odd i) :
    sqTriangularIndex i = (pellX (i - 1) + pellX i) ^ 2 := by
  simp [sqTriangularIndex, Nat.not_even_iff_odd.mpr hi]

@[simp]
lemma sqTriangularIndex_zero : sqTriangularIndex 0 = 0 := by
  simp [sqTriangularIndex]

@[simp]
lemma sqTriangularIndex_one : sqTriangularIndex 1 = 1 := by
  decide

/-- Coupled Pell-Fermat recursion `(t_0, d_0) = (0, 0)` and
`(t_{k+1}, d_{k+1}) = (3 t_k + 4 d_k + 1, 2 t_k + 3 d_k + 1)` solving `t(t + 1) = 2 d^2`. -/
def pellTD : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := pellTD k
    (3 * p.1 + 4 * p.2 + 1, 2 * p.1 + 3 * p.2 + 1)

/-- First component `t_k` of the recursive Euler-Pell solution `pellTD`. -/
def pellT (k : ℕ) : ℕ := (pellTD k).1

/-- Second component `d_k` of the recursive Euler-Pell solution `pellTD`. -/
def pellD (k : ℕ) : ℕ := (pellTD k).2

@[simp] lemma pellT_zero : pellT 0 = 0 := by rfl
@[simp] lemma pellD_zero : pellD 0 = 0 := by rfl

@[simp]
lemma pellT_succ (k : ℕ) : pellT (k + 1) = 3 * pellT k + 4 * pellD k + 1 := by rfl

@[simp]
lemma pellD_succ (k : ℕ) : pellD (k + 1) = 2 * pellT k + 3 * pellD k + 1 := by rfl

/-- A Pythagorean triple `(n, n + 1, n + c)` with consecutive legs is near-isosceles. -/
def IsNearIsoscelesTriple (n c : ℤ) : Prop :=
  PythagoreanTriple n (n + 1) (n + c)

@[simp]
lemma isNearIsoscelesTriple_iff (n c : ℤ) :
    IsNearIsoscelesTriple n c ↔ PythagoreanTriple n (n + 1) (n + c) := by
  rfl

/-- Leg `n_i` of the `i`-th near-isosceles Pythagorean triple `(n_i, n_i + 1, n_i + j_i + 2)`. -/
def nearIsoscelesLeg (i : ℕ) : ℤ :=
  if Odd i then (pellX (i + 1) : ℤ) ^ 2 - (pellX i : ℤ) ^ 2
  else 2 * (pellX i : ℤ) * (pellX (i + 1) : ℤ)

lemma nearIsoscelesLeg_of_odd {i : ℕ} (hi : Odd i) :
    nearIsoscelesLeg i = (pellX (i + 1) : ℤ) ^ 2 - (pellX i : ℤ) ^ 2 := by
  simp [nearIsoscelesLeg, hi]

lemma nearIsoscelesLeg_of_even {i : ℕ} (hi : Even i) :
    nearIsoscelesLeg i = 2 * (pellX i : ℤ) * (pellX (i + 1) : ℤ) := by
  have hno : ¬ Odd i := Nat.not_odd_iff_even.mpr hi
  simp [nearIsoscelesLeg, hno]

/-- Gap parameter `j_i` of the `i`-th near-isosceles Pythagorean triple
`(n_i, n_i + 1, n_i + j_i + 2)`. -/
def nearIsoscelesGap (i : ℕ) : ℤ :=
  (if Odd i then 2 * (pellX i : ℤ) ^ 2
   else ((pellX (i + 1) : ℤ) - (pellX i : ℤ)) ^ 2) - 2

lemma nearIsoscelesGap_add_two_of_odd {i : ℕ} (hi : Odd i) :
    nearIsoscelesGap i + 2 = 2 * (pellX i : ℤ) ^ 2 := by
  simp [nearIsoscelesGap, hi]

lemma nearIsoscelesGap_add_two_of_even {i : ℕ} (hi : Even i) :
    nearIsoscelesGap i + 2 = ((pellX (i + 1) : ℤ) - (pellX i : ℤ)) ^ 2 := by
  have hno : ¬ Odd i := Nat.not_odd_iff_even.mpr hi
  simp [nearIsoscelesGap, hno]

/-! ### Explicit coefficient sequences and polynomials for `m = 0` (Sections 3–5) -/

/-- Explicit rational coefficient `a_t(ℓ)` for even `i = 2ℓ` (`0 ≤ t ≤ ℓ`), defined verbatim from
equation `(13)`: `2^{2t} ((ℓ + t)! / ((2t + 1)! (ℓ - t)!)) (2ℓ + 1)`. -/
def evenCoeffA (ℓ t : ℕ) : ℚ :=
  if t ≤ ℓ then
    (2 : ℚ) ^ (2 * t) * (((ℓ + t)! : ℚ) / (((2 * t + 1)! : ℚ) * ((ℓ - t)! : ℚ))) * (2 * ℓ + 1)
  else 0

lemma evenCoeffA_of_le {ℓ t : ℕ} (ht : t ≤ ℓ) :
    evenCoeffA ℓ t =
      (2 : ℚ) ^ (2 * t) * (((ℓ + t)! : ℚ) / (((2 * t + 1)! : ℚ) * ((ℓ - t)! : ℚ))) *
        (2 * ℓ + 1) := by
  simp [evenCoeffA, ht]

@[simp]
lemma evenCoeffA_of_gt {ℓ t : ℕ} (ht : ℓ < t) : evenCoeffA ℓ t = 0 := by
  simp [evenCoeffA, not_le.mpr ht]

/-- Explicit rational coefficient `b_t(ℓ)` for even `i = 2ℓ` (`0 ≤ t ≤ ℓ`), defined verbatim from
equation `(13)`: `2^{2t} ((ℓ + t)! / ((2t)! (ℓ - t)!))`. -/
def evenCoeffB (ℓ t : ℕ) : ℚ :=
  if t ≤ ℓ then
    (2 : ℚ) ^ (2 * t) * (((ℓ + t)! : ℚ) / (((2 * t)! : ℚ) * ((ℓ - t)! : ℚ)))
  else 0

lemma evenCoeffB_of_le {ℓ t : ℕ} (ht : t ≤ ℓ) :
    evenCoeffB ℓ t =
      (2 : ℚ) ^ (2 * t) * (((ℓ + t)! : ℚ) / (((2 * t)! : ℚ) * ((ℓ - t)! : ℚ))) := by
  simp [evenCoeffB, ht]

@[simp]
lemma evenCoeffB_of_gt {ℓ t : ℕ} (ht : ℓ < t) : evenCoeffB ℓ t = 0 := by
  simp [evenCoeffB, not_le.mpr ht]

/-- Explicit rational coefficient `c_t(ℓ)` for even `i = 2ℓ` (`0 ≤ t ≤ 2ℓ + 1`), defined verbatim
from the three-branch double-factorial / factorial formula `(14)`. -/
def evenCoeffC (ℓ t : ℕ) : ℚ :=
  if t = 0 then 1
  else if t ≤ ℓ then
    if Even t then
      (2 : ℚ) ^ (3 * t - 1) / ((2 * t)! : ℚ) *
        (((ℓ + t / 2)! : ℚ) / ((ℓ - t / 2)! : ℚ)) *
        (((2 * ℓ + (t - 1))‼ : ℚ) / ((2 * ℓ - (t - 1))‼ : ℚ)) * (2 * ℓ + 1)
    else
      (2 : ℚ) ^ (3 * t - 2) / ((2 * t)! : ℚ) *
        (((ℓ + (t - 1) / 2)! : ℚ) / ((ℓ - (t - 1) / 2)! : ℚ)) *
        (((2 * ℓ + t)‼ : ℚ) / ((2 * ℓ - t)‼ : ℚ)) * (2 * ℓ + 1)
  else if t ≤ 2 * ℓ + 1 then
    (2 : ℚ) ^ (2 * t - 1) *
      (((2 * ℓ + t)! : ℚ) / (((2 * t)! : ℚ) * ((2 * ℓ + 1 - t)! : ℚ))) * (2 * ℓ + 1)
  else 0

@[simp]
lemma evenCoeffC_zero (ℓ : ℕ) : evenCoeffC ℓ 0 = 1 := by
  simp [evenCoeffC]

lemma evenCoeffC_even_le {ℓ t : ℕ} (ht0 : t ≠ 0) (htℓ : t ≤ ℓ) (hte : Even t) :
    evenCoeffC ℓ t =
      (2 : ℚ) ^ (3 * t - 1) / ((2 * t)! : ℚ) *
        (((ℓ + t / 2)! : ℚ) / ((ℓ - t / 2)! : ℚ)) *
        (((2 * ℓ + (t - 1))‼ : ℚ) / ((2 * ℓ - (t - 1))‼ : ℚ)) * (2 * ℓ + 1) := by
  simp [evenCoeffC, ht0, htℓ, hte]

lemma evenCoeffC_odd_le {ℓ t : ℕ} (htℓ : t ≤ ℓ) (hto : Odd t) :
    evenCoeffC ℓ t =
      (2 : ℚ) ^ (3 * t - 2) / ((2 * t)! : ℚ) *
        (((ℓ + (t - 1) / 2)! : ℚ) / ((ℓ - (t - 1) / 2)! : ℚ)) *
        (((2 * ℓ + t)‼ : ℚ) / ((2 * ℓ - t)‼ : ℚ)) * (2 * ℓ + 1) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at hto
  simp [evenCoeffC, ht0, htℓ, Nat.not_even_iff_odd.mpr hto]

lemma evenCoeffC_gt_le {ℓ t : ℕ} (htℓ : ℓ < t) (ht : t ≤ 2 * ℓ + 1) :
    evenCoeffC ℓ t =
      (2 : ℚ) ^ (2 * t - 1) *
        (((2 * ℓ + t)! : ℚ) / (((2 * t)! : ℚ) * ((2 * ℓ + 1 - t)! : ℚ))) * (2 * ℓ + 1) := by
  have ht0 : t ≠ 0 := by omega
  simp [evenCoeffC, ht0, not_le.mpr htℓ, ht]

@[simp]
lemma evenCoeffC_of_gt {ℓ t : ℕ} (ht : 2 * ℓ + 1 < t) : evenCoeffC ℓ t = 0 := by
  have ht0 : t ≠ 0 := by omega
  have htℓ : ¬ t ≤ ℓ := by omega
  simp [evenCoeffC, ht0, htℓ, not_le.mpr ht]

/-- Explicit rational coefficient `a_t(ℓ)` for odd `i = 2ℓ + 1` (`0 ≤ t ≤ ℓ`), defined verbatim
from equation `(15)`: `2^{2t+1} ((ℓ + t + 1)! / ((2t + 1)! (ℓ - t)!))`. -/
def oddCoeffA (ℓ t : ℕ) : ℚ :=
  if t ≤ ℓ then
    (2 : ℚ) ^ (2 * t + 1) * (((ℓ + t + 1)! : ℚ) / (((2 * t + 1)! : ℚ) * ((ℓ - t)! : ℚ)))
  else 0

lemma oddCoeffA_of_le {ℓ t : ℕ} (ht : t ≤ ℓ) :
    oddCoeffA ℓ t =
      (2 : ℚ) ^ (2 * t + 1) *
        (((ℓ + t + 1)! : ℚ) / (((2 * t + 1)! : ℚ) * ((ℓ - t)! : ℚ))) := by
  simp [oddCoeffA, ht]

@[simp]
lemma oddCoeffA_of_gt {ℓ t : ℕ} (ht : ℓ < t) : oddCoeffA ℓ t = 0 := by
  simp [oddCoeffA, not_le.mpr ht]

/-- Explicit rational coefficient `b_t(ℓ)` for odd `i = 2ℓ + 1` (`0 ≤ t ≤ ℓ + 1`), with `b_0 = 1`
and `b_t = 2^{2t-1} ((ℓ + t)! / ((2t - 1)! (ℓ + 1 - t)!)) ((ℓ + 1) / t)` from equation `(15)`. -/
def oddCoeffB (ℓ t : ℕ) : ℚ :=
  if t = 0 then 1
  else if t ≤ ℓ + 1 then
    (2 : ℚ) ^ (2 * t - 1) *
      (((ℓ + t)! : ℚ) / (((2 * t - 1)! : ℚ) * ((ℓ + 1 - t)! : ℚ))) * ((ℓ + 1 : ℚ) / t)
  else 0

@[simp]
lemma oddCoeffB_zero (ℓ : ℕ) : oddCoeffB ℓ 0 = 1 := by
  simp [oddCoeffB]

lemma oddCoeffB_of_pos_le {ℓ t : ℕ} (ht0 : t ≠ 0) (ht : t ≤ ℓ + 1) :
    oddCoeffB ℓ t =
      (2 : ℚ) ^ (2 * t - 1) *
        (((ℓ + t)! : ℚ) / (((2 * t - 1)! : ℚ) * ((ℓ + 1 - t)! : ℚ))) * ((ℓ + 1 : ℚ) / t) := by
  simp [oddCoeffB, ht0, ht]

@[simp]
lemma oddCoeffB_of_gt {ℓ t : ℕ} (ht : ℓ + 1 < t) : oddCoeffB ℓ t = 0 := by
  have ht0 : t ≠ 0 := by omega
  simp [oddCoeffB, ht0, not_le.mpr ht]

/-- Explicit rational coefficient `c_t(ℓ)` for odd `i = 2ℓ + 1` (`0 ≤ t ≤ 2(ℓ + 1)`), defined
verbatim from the three-branch double-factorial / factorial formula `(16)`. -/
def oddCoeffC (ℓ t : ℕ) : ℚ :=
  if t = 0 then 1
  else if t ≤ ℓ then
    if Even t then
      (2 : ℚ) ^ (3 * t - 1) / ((2 * t)! : ℚ) *
        (((ℓ + t / 2)! : ℚ) / ((ℓ + 1 - t / 2)! : ℚ)) *
        (((2 * ℓ + t + 1)‼ : ℚ) / ((2 * ℓ + 1 - t)‼ : ℚ)) * (ℓ + 1)
    else
      (2 : ℚ) ^ (3 * t) / ((2 * t)! : ℚ) *
        (((ℓ + (t + 1) / 2)! : ℚ) / ((ℓ - (t - 1) / 2)! : ℚ)) *
        (((2 * ℓ + t)‼ : ℚ) / ((2 * ℓ + 2 - t)‼ : ℚ)) * (ℓ + 1)
  else if t ≤ 2 * (ℓ + 1) then
    (2 : ℚ) ^ (2 * t) *
      (((2 * ℓ + t + 1)! : ℚ) / (((2 * t)! : ℚ) * ((2 * ℓ + 2 - t)! : ℚ))) * (ℓ + 1)
  else 0

@[simp]
lemma oddCoeffC_zero (ℓ : ℕ) : oddCoeffC ℓ 0 = 1 := by
  simp [oddCoeffC]

lemma oddCoeffC_even_le {ℓ t : ℕ} (ht0 : t ≠ 0) (htℓ : t ≤ ℓ) (hte : Even t) :
    oddCoeffC ℓ t =
      (2 : ℚ) ^ (3 * t - 1) / ((2 * t)! : ℚ) *
        (((ℓ + t / 2)! : ℚ) / ((ℓ + 1 - t / 2)! : ℚ)) *
        (((2 * ℓ + t + 1)‼ : ℚ) / ((2 * ℓ + 1 - t)‼ : ℚ)) * (ℓ + 1) := by
  simp [oddCoeffC, ht0, htℓ, hte]

lemma oddCoeffC_odd_le {ℓ t : ℕ} (htℓ : t ≤ ℓ) (hto : Odd t) :
    oddCoeffC ℓ t =
      (2 : ℚ) ^ (3 * t) / ((2 * t)! : ℚ) *
        (((ℓ + (t + 1) / 2)! : ℚ) / ((ℓ - (t - 1) / 2)! : ℚ)) *
        (((2 * ℓ + t)‼ : ℚ) / ((2 * ℓ + 2 - t)‼ : ℚ)) * (ℓ + 1) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at hto
  simp [oddCoeffC, ht0, htℓ, Nat.not_even_iff_odd.mpr hto]

lemma oddCoeffC_gt_le {ℓ t : ℕ} (htℓ : ℓ < t) (ht : t ≤ 2 * (ℓ + 1)) :
    oddCoeffC ℓ t =
      (2 : ℚ) ^ (2 * t) *
        (((2 * ℓ + t + 1)! : ℚ) / (((2 * t)! : ℚ) * ((2 * ℓ + 2 - t)! : ℚ))) * (ℓ + 1) := by
  have ht0 : t ≠ 0 := by omega
  simp [oddCoeffC, ht0, not_le.mpr htℓ, ht]

@[simp]
lemma oddCoeffC_of_gt {ℓ t : ℕ} (ht : 2 * (ℓ + 1) < t) : oddCoeffC ℓ t = 0 := by
  have ht0 : t ≠ 0 := by omega
  have htℓ : ¬ t ≤ ℓ := by omega
  simp [oddCoeffC, ht0, htℓ, not_le.mpr ht]

/-- Polynomial `A_{2ℓ}(k) = ∑_{t=0}^ℓ a_t(ℓ) k^t` over `ℚ` for even `i = 2ℓ`. -/
noncomputable def evenPolyA (ℓ : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.range (ℓ + 1), Polynomial.C (evenCoeffA ℓ t) * Polynomial.X ^ t

/-- Polynomial `B_{2ℓ}(k) = ∑_{t=0}^ℓ b_t(ℓ) k^t` over `ℚ` for even `i = 2ℓ`. -/
noncomputable def evenPolyB (ℓ : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.range (ℓ + 1), Polynomial.C (evenCoeffB ℓ t) * Polynomial.X ^ t

/-- Polynomial `C_{2ℓ}(k) = ∑_{t=0}^{2ℓ+1} c_t(ℓ) k^t` over `ℚ` for even `i = 2ℓ`. -/
noncomputable def evenPolyC (ℓ : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.range (2 * ℓ + 2), Polynomial.C (evenCoeffC ℓ t) * Polynomial.X ^ t

/-- Polynomial `j_{2ℓ}(k) = C_{2ℓ}(k) - k - 1` over `ℚ` for even `i = 2ℓ`. -/
noncomputable def evenPolyJ (ℓ : ℕ) : ℚ[X] :=
  evenPolyC ℓ - Polynomial.X - 1

/-- Polynomial `A_{2ℓ+1}(k) = ∑_{t=0}^ℓ a_t(ℓ) k^t` over `ℚ` for odd `i = 2ℓ + 1`. -/
noncomputable def oddPolyA (ℓ : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.range (ℓ + 1), Polynomial.C (oddCoeffA ℓ t) * Polynomial.X ^ t

/-- Polynomial `B_{2ℓ+1}(k) = ∑_{t=0}^{ℓ+1} b_t(ℓ) k^t` over `ℚ` for odd `i = 2ℓ + 1`. -/
noncomputable def oddPolyB (ℓ : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.range (ℓ + 2), Polynomial.C (oddCoeffB ℓ t) * Polynomial.X ^ t

/-- Polynomial `C_{2ℓ+1}(k) = ∑_{t=0}^{2(ℓ+1)} c_t(ℓ) k^t` over `ℚ` for odd `i = 2ℓ + 1`. -/
noncomputable def oddPolyC (ℓ : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.range (2 * ℓ + 3), Polynomial.C (oddCoeffC ℓ t) * Polynomial.X ^ t

/-- Polynomial `j_{2ℓ+1}(k) = C_{2ℓ+1}(k) - k - 1` over `ℚ` for odd `i = 2ℓ + 1`. -/
noncomputable def oddPolyJ (ℓ : ℕ) : ℚ[X] :=
  oddPolyC ℓ - Polynomial.X - 1

@[simp]
lemma coeff_evenPolyA (ℓ t : ℕ) : (evenPolyA ℓ).coeff t = evenCoeffA ℓ t := by
  rw [evenPolyA, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases ht : t ≤ ℓ
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; simp only [ite_eq_right_iff]; intro h; exact absurd h (hbt.symm)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hmem
  · rw [Finset.sum_eq_zero, evenCoeffA_of_gt (not_le.mp ht)]
    intro b hb
    have hbℓ : b ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : t ≠ b := by omega
    simp [hne]

@[simp]
lemma coeff_evenPolyB (ℓ t : ℕ) : (evenPolyB ℓ).coeff t = evenCoeffB ℓ t := by
  rw [evenPolyB, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases ht : t ≤ ℓ
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; simp only [ite_eq_right_iff]; intro h; exact absurd h (hbt.symm)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hmem
  · rw [Finset.sum_eq_zero, evenCoeffB_of_gt (not_le.mp ht)]
    intro b hb
    have hbℓ : b ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : t ≠ b := by omega
    simp [hne]

@[simp]
lemma coeff_evenPolyC (ℓ t : ℕ) : (evenPolyC ℓ).coeff t = evenCoeffC ℓ t := by
  rw [evenPolyC, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases ht : t ≤ 2 * ℓ + 1
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; simp only [ite_eq_right_iff]; intro h; exact absurd h (hbt.symm)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hmem
  · rw [Finset.sum_eq_zero, evenCoeffC_of_gt (not_le.mp ht)]
    intro b hb
    have hbℓ : b ≤ 2 * ℓ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : t ≠ b := by omega
    simp [hne]

lemma evenPolyJ_def (ℓ : ℕ) : evenPolyJ ℓ = evenPolyC ℓ - Polynomial.X - 1 := by
  rfl

@[simp]
lemma coeff_oddPolyA (ℓ t : ℕ) : (oddPolyA ℓ).coeff t = oddCoeffA ℓ t := by
  rw [oddPolyA, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases ht : t ≤ ℓ
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; simp only [ite_eq_right_iff]; intro h; exact absurd h (hbt.symm)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hmem
  · rw [Finset.sum_eq_zero, oddCoeffA_of_gt (not_le.mp ht)]
    intro b hb
    have hbℓ : b ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : t ≠ b := by omega
    simp [hne]

@[simp]
lemma coeff_oddPolyB (ℓ t : ℕ) : (oddPolyB ℓ).coeff t = oddCoeffB ℓ t := by
  rw [oddPolyB, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases ht : t ≤ ℓ + 1
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; simp only [ite_eq_right_iff]; intro h; exact absurd h (hbt.symm)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hmem
  · rw [Finset.sum_eq_zero, oddCoeffB_of_gt (not_le.mp ht)]
    intro b hb
    have hbℓ : b ≤ ℓ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : t ≠ b := by omega
    simp [hne]

@[simp]
lemma coeff_oddPolyC (ℓ t : ℕ) : (oddPolyC ℓ).coeff t = oddCoeffC ℓ t := by
  rw [oddPolyC, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases ht : t ≤ 2 * (ℓ + 1)
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; simp only [ite_eq_right_iff]; intro h; exact absurd h (hbt.symm)
    · intro hmem
      have ht' : t < 2 * ℓ + 3 := by omega
      exact absurd (Finset.mem_range.mpr ht') hmem
  · rw [Finset.sum_eq_zero, oddCoeffC_of_gt (not_le.mp ht)]
    intro b hb
    have hbℓ : b < 2 * ℓ + 3 := Finset.mem_range.mp hb
    have hne : t ≠ b := by omega
    simp [hne]

lemma oddPolyJ_def (ℓ : ℕ) : oddPolyJ ℓ = oddPolyC ℓ - Polynomial.X - 1 := by
  rfl

/-- Unified family `A_i(k)` indexed by `i : ℕ` (`evenPolyA (i / 2)` for even `i`,
`oddPolyA (i / 2)` for odd `i`). -/
noncomputable def polyA (i : ℕ) : ℚ[X] :=
  if Even i then evenPolyA (i / 2) else oddPolyA (i / 2)

/-- Unified family `B_i(k)` indexed by `i : ℕ`. -/
noncomputable def polyB (i : ℕ) : ℚ[X] :=
  if Even i then evenPolyB (i / 2) else oddPolyB (i / 2)

/-- Unified family `C_i(k)` indexed by `i : ℕ`. -/
noncomputable def polyC (i : ℕ) : ℚ[X] :=
  if Even i then evenPolyC (i / 2) else oddPolyC (i / 2)

/-- Unified family `j_i(k) = C_i(k) - k - 1` indexed by `i : ℕ`. -/
noncomputable def polyJ (i : ℕ) : ℚ[X] :=
  polyC i - Polynomial.X - 1

@[simp]
lemma polyA_two_mul (ℓ : ℕ) : polyA (2 * ℓ) = evenPolyA ℓ := by
  simp [polyA]

@[simp]
lemma polyA_two_mul_add_one (ℓ : ℕ) : polyA (2 * ℓ + 1) = oddPolyA ℓ := by
  have ho : ¬ Even (2 * ℓ + 1) := by simp
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [polyA, ho, hdiv]

@[simp]
lemma polyB_two_mul (ℓ : ℕ) : polyB (2 * ℓ) = evenPolyB ℓ := by
  simp [polyB]

@[simp]
lemma polyB_two_mul_add_one (ℓ : ℕ) : polyB (2 * ℓ + 1) = oddPolyB ℓ := by
  have ho : ¬ Even (2 * ℓ + 1) := by simp
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [polyB, ho, hdiv]

@[simp]
lemma polyC_two_mul (ℓ : ℕ) : polyC (2 * ℓ) = evenPolyC ℓ := by
  simp [polyC]

@[simp]
lemma polyC_two_mul_add_one (ℓ : ℕ) : polyC (2 * ℓ + 1) = oddPolyC ℓ := by
  have ho : ¬ Even (2 * ℓ + 1) := by simp
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [polyC, ho, hdiv]

lemma polyJ_def (i : ℕ) : polyJ i = polyC i - Polynomial.X - 1 := by
  rfl

@[simp]
lemma polyJ_two_mul (ℓ : ℕ) : polyJ (2 * ℓ) = evenPolyJ ℓ := by
  simp [polyJ, evenPolyJ]

@[simp]
lemma polyJ_two_mul_add_one (ℓ : ℕ) : polyJ (2 * ℓ + 1) = oddPolyJ ℓ := by
  simp [polyJ, oddPolyJ]

lemma eval_evenPolyA (ℓ : ℕ) (x : ℚ) :
    (evenPolyA ℓ).eval x = ∑ t ∈ Finset.range (ℓ + 1), evenCoeffA ℓ t * x ^ t := by
  simp [evenPolyA, Polynomial.eval_finsetSum]

lemma eval_evenPolyB (ℓ : ℕ) (x : ℚ) :
    (evenPolyB ℓ).eval x = ∑ t ∈ Finset.range (ℓ + 1), evenCoeffB ℓ t * x ^ t := by
  simp [evenPolyB, Polynomial.eval_finsetSum]

lemma eval_evenPolyC (ℓ : ℕ) (x : ℚ) :
    (evenPolyC ℓ).eval x = ∑ t ∈ Finset.range (2 * ℓ + 2), evenCoeffC ℓ t * x ^ t := by
  simp [evenPolyC, Polynomial.eval_finsetSum]

lemma eval_oddPolyA (ℓ : ℕ) (x : ℚ) :
    (oddPolyA ℓ).eval x = ∑ t ∈ Finset.range (ℓ + 1), oddCoeffA ℓ t * x ^ t := by
  simp [oddPolyA, Polynomial.eval_finsetSum]

lemma eval_oddPolyB (ℓ : ℕ) (x : ℚ) :
    (oddPolyB ℓ).eval x = ∑ t ∈ Finset.range (ℓ + 2), oddCoeffB ℓ t * x ^ t := by
  simp [oddPolyB, Polynomial.eval_finsetSum]

lemma eval_oddPolyC (ℓ : ℕ) (x : ℚ) :
    (oddPolyC ℓ).eval x = ∑ t ∈ Finset.range (2 * ℓ + 3), oddCoeffC ℓ t * x ^ t := by
  simp [oddPolyC, Polynomial.eval_finsetSum]

end Papers.arxiv_2508_06598
