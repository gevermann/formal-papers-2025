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

public import Papers.arxiv_2508_06598.EvenIdentities

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Index and Unified Polynomial Identities for Square Quadratic Numbers

This module formalizes the odd-index (`i = 2ℓ + 1`) polynomial family and the unified (`i : ℕ`)
Chebyshev and integer square-pair API realizing perfect-square quadratic numbers `Π(k, j_i(k))`
for `m = 0` in Vladimir Gurvich and Mariya Naumova, *On pairs of triangular numbers whose product
is a perfect square and pairs of intervals of successive integers with equal sums of squares*
(`arXiv:2508.06598v4`, Sections 3 and 5).

## Main declarations

- `Papers.arxiv_2508_06598.oddCoeffA_eq_two_pow_mul_choose_sub`,
  `oddCoeffB_eq_two_pow_mul_choose_of_pos_le`, `oddCoeffB_eq_two_pow_mul_choose_sub`: binomial
  rewritings of `a_t(ℓ)` and `b_t(ℓ)` for odd `i = 2ℓ + 1`.
- `Papers.arxiv_2508_06598.oddCoeffA_div_two_pow_pos_nat`, `oddCoeffB_div_two_pow_pos_nat`,
  `oddCoeffA_pos_nat`, `oddCoeffB_pos_nat`: integrality and strict positivity of `a_t(ℓ)` and
  `b_t(ℓ)`.
- `Papers.arxiv_2508_06598.oddCoeffC_eq_unified`: unification of the three double-factorial and
  factorial branches of `c_t(ℓ)` for `1 ≤ t ≤ 2(ℓ + 1)`.
- `Papers.arxiv_2508_06598.two_mul_oddPolyC_sub_one`, `two_mul_polyC_sub_one`: Chebyshev
  representations `2 C_{2ℓ+1}(X) - 1 = T_{2ℓ+2}(2X + 1)` and `2 C_i(X) - 1 = T_{i+1}(2X + 1)`.
- `Papers.arxiv_2508_06598.odd_polynomial_identities`: strict integer positivity of
  `a_t, b_t, c_t` and `X + j_{2ℓ+1}(X) + 1 = X(X + 1) A_{2ℓ+1}(X)^2 + 1 = B_{2ℓ+1}(X)^2 =
  C_{2ℓ+1}(X)`.
- `Papers.arxiv_2508_06598.oddPoly_unique_of_pos_coeffs`: uniqueness of
  `(A_{2ℓ+1}, B_{2ℓ+1}, C_{2ℓ+1})` with positive coefficients.
- `Papers.arxiv_2508_06598.polyANat`, `polyBNat`, `polyCNat`, `polyJNat`,
  `quadraticNumber_polyJNat`, `isSquarePair_polyJNat`: natural-number evaluations of
  `A_i, B_i, C_i, j_i` and the square-pair identity `Π(k, j_i(k)) = (k(k + 1) A_i(k) B_i(k))^2`.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 3
  (`\label{eq-odd-new}`, lines 611–668) and Section 5 (lines 1142–1427):
  `a_t, b_t` formulas (lines 1151–1161), Observation 3 (`\label{obs-integer-odd}`, lines
  1166–1182), `c_t` definition (lines 1186–1211), Theorem (lines 1213–1231), small-`t`
  specializations (lines 1265–1309), and near-leading `τ` specializations (lines 1316–1426).

## Source notes

- `main.tex`, line 1174 (proof of Observation 3): the printed power
  `b_t / 2^{2t+1}` is a typographical error for `b_t / 2^{2t-1}` (at `ℓ = 0, t = 1`, `b_1 = 2`, so
  `b_1 / 2^3 = 1/4 ∉ ℤ`; see `oddCoeffB_div_two_pow_add_one_not_int` and the sharp statement
  `oddCoeffB_div_two_pow_pos_nat`).
- `main.tex`, lines 1268–1270 and 1275: in the displayed small-`t`
  specializations, `a_1` has a spurious factor `(2ℓ + 1)`, `a_2` has `(2ℓ + 1)` in place of
  `(ℓ + 3)`, `a_3` has a spurious factor `(2ℓ + 1)`, and `b_3` has `(ℓ - 2)` in place of the second
  `(ℓ + 1)` factor (see `oddCoeffA_one_paper_counterexample`, `oddCoeffA_two_paper_counterexample`,
  `oddCoeffA_three_paper_counterexample`, `oddCoeffB_three_paper_counterexample`, and the repaired
  identities `oddCoeffA_one`, `oddCoeffA_two`, `oddCoeffA_three`, `oddCoeffB_three`).
-/

public section

namespace Papers.arxiv_2508_06598

open Polynomial
open scoped BigOperators Nat Polynomial

/-! ### Binomial rewritings, boundary values, degrees, and integrality of `a_t(ℓ)` and `b_t(ℓ)` -/

/-- Symmetric binomial rewriting `a_t(ℓ) = 2^{2t+1} C(ℓ + t + 1, ℓ - t)` for `t ≤ ℓ`. -/
theorem oddCoeffA_eq_two_pow_mul_choose_sub {ℓ t : ℕ} (ht : t ≤ ℓ) :
    oddCoeffA ℓ t = (2 : ℚ) ^ (2 * t + 1) * ((ℓ + t + 1).choose (ℓ - t) : ℚ) := by
  rw [oddCoeffA_eq_two_pow_mul_choose]
  have hsub : ℓ + t + 1 - (ℓ - t) = 2 * t + 1 := by omega
  rw [← Nat.choose_symm (by omega : ℓ - t ≤ ℓ + t + 1), hsub]

/-- Binomial rewriting `b_t(ℓ) = 2^{2t-1} C(ℓ + t, 2t - 1) ((ℓ + 1) / t)` for
`1 ≤ t ≤ ℓ + 1`. -/
theorem oddCoeffB_eq_two_pow_mul_choose_of_pos_le {ℓ t : ℕ} (ht0 : 1 ≤ t) (ht : t ≤ ℓ + 1) :
    oddCoeffB ℓ t =
      (2 : ℚ) ^ (2 * t - 1) * ((ℓ + t).choose (2 * t - 1) : ℚ) * ((ℓ + 1 : ℚ) / t) := by
  rw [oddCoeffB_of_pos_le (by omega) ht]
  have hle : 2 * t - 1 ≤ ℓ + t := by omega
  have hsub : ℓ + t - (2 * t - 1) = ℓ + 1 - t := by omega
  have hdvd : (2 * t - 1)! * (ℓ + t - (2 * t - 1))! ∣ (ℓ + t)! :=
    Nat.factorial_mul_factorial_dvd_factorial hle
  have hq : (((ℓ + t).choose (2 * t - 1) : ℕ) : ℚ) =
      (((ℓ + t)! : ℚ) / (((2 * t - 1)! : ℚ) * ((ℓ + 1 - t)! : ℚ))) := by
    have hne : (((2 * t - 1)! * (ℓ + t - (2 * t - 1))! : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.choose_eq_factorial_div_factorial hle, Nat.cast_div hdvd hne, hsub, Nat.cast_mul]
  rw [hq]

/-- Symmetric binomial rewriting `b_t(ℓ) = 2^{2t-1} C(ℓ + t, ℓ + 1 - t) ((ℓ + 1) / t)` for
`1 ≤ t ≤ ℓ + 1`. -/
theorem oddCoeffB_eq_two_pow_mul_choose_sub {ℓ t : ℕ} (ht0 : 1 ≤ t) (ht : t ≤ ℓ + 1) :
    oddCoeffB ℓ t =
      (2 : ℚ) ^ (2 * t - 1) * ((ℓ + t).choose (ℓ + 1 - t) : ℚ) * ((ℓ + 1 : ℚ) / t) := by
  rw [oddCoeffB_eq_two_pow_mul_choose_of_pos_le ht0 ht]
  have hsub : ℓ + t - (ℓ + 1 - t) = 2 * t - 1 := by omega
  rw [← Nat.choose_symm (by omega : ℓ + 1 - t ≤ ℓ + t), hsub]

/-- Constant term `a_0(ℓ) = 2(ℓ + 1)`. -/
@[simp]
theorem oddCoeffA_zero (ℓ : ℕ) : oddCoeffA ℓ 0 = 2 * (ℓ + 1) := by
  rw [oddCoeffA_eq_two_pow_mul_choose]
  simp [Nat.choose_one_right]

/-- Leading coefficient `a_ℓ(ℓ) = 2^{2ℓ+1}`. -/
@[simp]
theorem oddCoeffA_self (ℓ : ℕ) : oddCoeffA ℓ ℓ = (2 : ℚ) ^ (2 * ℓ + 1) := by
  rw [oddCoeffA_eq_two_pow_mul_choose]
  have h : ℓ + ℓ + 1 = 2 * ℓ + 1 := by omega
  simp [h]

/-- Leading coefficient `b_{ℓ+1}(ℓ) = 2^{2ℓ+1}`. -/
@[simp]
theorem oddCoeffB_self_succ (ℓ : ℕ) : oddCoeffB ℓ (ℓ + 1) = (2 : ℚ) ^ (2 * ℓ + 1) := by
  rw [oddCoeffB_succ_eq_two_pow_mul_add_choose]
  have h0 : (ℓ + ℓ + 1).choose (2 * ℓ + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h1 : (ℓ + ℓ + 2).choose (2 * ℓ + 2) = 1 := by
    have : ℓ + ℓ + 2 = 2 * ℓ + 2 := by omega
    rw [this, Nat.choose_self]
  simp [h0, h1]

/-- For every `t ≤ ℓ`, `a_t(ℓ) / 2^{2t+1}` is a strictly positive integer. -/
theorem oddCoeffA_div_two_pow_pos_nat {ℓ t : ℕ} (ht : t ≤ ℓ) :
    ∃ m : ℕ, 0 < m ∧ oddCoeffA ℓ t = (2 : ℚ) ^ (2 * t + 1) * m :=
  ⟨(ℓ + t + 1).choose (2 * t + 1), Nat.choose_pos (by omega),
    oddCoeffA_eq_two_pow_mul_choose ℓ t⟩

/-- Every coefficient `a_t(ℓ)` (`t ≤ ℓ`) is a strictly positive integer. -/
theorem oddCoeffA_pos_nat {ℓ t : ℕ} (ht : t ≤ ℓ) :
    ∃ n : ℕ, 0 < n ∧ oddCoeffA ℓ t = n := by
  obtain ⟨m, hm, h⟩ := oddCoeffA_div_two_pow_pos_nat ht
  refine ⟨2 ^ (2 * t + 1) * m, by positivity, ?_⟩
  rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- For every `1 ≤ t ≤ ℓ + 1`, `b_t(ℓ) / 2^{2t-1}` is a strictly positive integer. -/
theorem oddCoeffB_div_two_pow_pos_nat {ℓ t : ℕ} (ht0 : 1 ≤ t) (ht : t ≤ ℓ + 1) :
    ∃ m : ℕ, 0 < m ∧ oddCoeffB ℓ t = (2 : ℚ) ^ (2 * t - 1) * m := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  refine ⟨(ℓ + s + 1).choose (2 * s + 2) + (ℓ + s + 2).choose (2 * s + 2), ?_, ?_⟩
  · have hpos : 0 < (ℓ + s + 2).choose (2 * s + 2) := Nat.choose_pos (by omega)
    omega
  · have hexp : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    rw [hexp, oddCoeffB_succ_eq_two_pow_mul_add_choose]

/-- At `ℓ = 0, t = 1`, `b_1(0) = 2` is not an integer multiple of `2^{2t+1} = 8`. -/
theorem oddCoeffB_div_two_pow_add_one_not_int :
    ¬ ∃ m : ℤ, oddCoeffB 0 1 = (2 : ℚ) ^ (2 * 1 + 1) * m := by
  rintro ⟨m, hm⟩
  have hb : oddCoeffB 0 1 = 2 := by simp
  rw [hb] at hm
  norm_num at hm
  have h4 : (4 * m : ℤ) = 1 := by
    exact_mod_cast (by linarith : (4 : ℚ) * m = 1)
  omega

/-- Every coefficient `b_t(ℓ)` (`t ≤ ℓ + 1`) is a strictly positive integer. -/
theorem oddCoeffB_pos_nat {ℓ t : ℕ} (ht : t ≤ ℓ + 1) :
    ∃ n : ℕ, 0 < n ∧ oddCoeffB ℓ t = n := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨1, Nat.one_pos, by simp⟩
  · obtain ⟨m, hm, h⟩ := oddCoeffB_div_two_pow_pos_nat (Nat.pos_of_ne_zero ht0) ht
    refine ⟨2 ^ (2 * t - 1) * m, by positivity, ?_⟩
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

lemma oddCoeffA_pos {ℓ t : ℕ} (ht : t ≤ ℓ) : 0 < oddCoeffA ℓ t := by
  obtain ⟨n, hn, h⟩ := oddCoeffA_pos_nat ht
  rw [h]; exact_mod_cast hn

lemma oddCoeffB_pos {ℓ t : ℕ} (ht : t ≤ ℓ + 1) : 0 < oddCoeffB ℓ t := by
  obtain ⟨n, hn, h⟩ := oddCoeffB_pos_nat ht
  rw [h]; exact_mod_cast hn

lemma oddCoeffA_nonneg (ℓ t : ℕ) : 0 ≤ oddCoeffA ℓ t := by
  rw [oddCoeffA_eq_two_pow_mul_choose]; positivity

lemma oddCoeffB_nonneg (ℓ t : ℕ) : 0 ≤ oddCoeffB ℓ t := by
  rcases t with _ | s
  · simp
  · rw [oddCoeffB_succ_eq_two_pow_mul_add_choose]; positivity

/-- The polynomial `A_{2ℓ+1}(X)` has degree `ℓ`. -/
@[simp]
theorem natDegree_oddPolyA (ℓ : ℕ) : (oddPolyA ℓ).natDegree = ℓ := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_oddPolyA, oddCoeffA_of_gt hn]
  · rw [coeff_oddPolyA, oddCoeffA_self]; positivity

/-- The polynomial `B_{2ℓ+1}(X)` has degree `ℓ + 1`. -/
@[simp]
theorem natDegree_oddPolyB (ℓ : ℕ) : (oddPolyB ℓ).natDegree = ℓ + 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_oddPolyB, oddCoeffB_of_gt hn]
  · rw [coeff_oddPolyB, oddCoeffB_self_succ]; positivity

/-- The leading coefficient of `A_{2ℓ+1}(X)` is `2^{2ℓ+1}`. -/
@[simp]
theorem leadingCoeff_oddPolyA (ℓ : ℕ) :
    (oddPolyA ℓ).leadingCoeff = (2 : ℚ) ^ (2 * ℓ + 1) := by
  rw [Polynomial.leadingCoeff, natDegree_oddPolyA, coeff_oddPolyA, oddCoeffA_self]

/-- The leading coefficient of `B_{2ℓ+1}(X)` is `2^{2ℓ+1}`. -/
@[simp]
theorem leadingCoeff_oddPolyB (ℓ : ℕ) :
    (oddPolyB ℓ).leadingCoeff = (2 : ℚ) ^ (2 * ℓ + 1) := by
  rw [Polynomial.leadingCoeff, natDegree_oddPolyB, coeff_oddPolyB, oddCoeffB_self_succ]

/-! ### Double-factorial unification of `oddCoeffC`, Chebyshev representation, and uniqueness -/

/-- Unification of the three double-factorial and factorial branches of `c_t(ℓ)` for odd
`i = 2ℓ + 1` across all `1 ≤ t ≤ 2(ℓ + 1)`. -/
theorem oddCoeffC_eq_unified {ℓ t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * (ℓ + 1)) :
    oddCoeffC ℓ t =
      (2 : ℚ) ^ (2 * t) *
        (((2 * ℓ + t + 1)! : ℚ) / (((2 * t)! : ℚ) * ((2 * ℓ + 2 - t)! : ℚ))) * (ℓ + 1) := by
  by_cases htℓ : t ≤ ℓ
  · rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [oddCoeffC_even_le (by omega) htℓ (Even.add_self s)]
      have hdiv : (s + s) / 2 = s := by omega
      have hnum_nat : (2 * ℓ + (s + s) + 1)! =
          (2 * ℓ + (s + s) + 1)‼ * (2 ^ (ℓ + s) * (ℓ + s)!) := by
        have h1 : 2 * ℓ + (s + s) + 1 = 2 * (ℓ + s) + 1 := by omega
        rw [h1, Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
      have hden_nat : (2 * ℓ + 2 - (s + s))! =
          2 ^ (ℓ + 1 - s) * (ℓ + 1 - s)! * (2 * ℓ + 1 - (s + s))‼ := by
        have h1 : 2 * ℓ + 2 - (s + s) = (2 * ℓ + 1 - (s + s)) + 1 := by omega
        have h2 : (2 * ℓ + 1 - (s + s)) + 1 = 2 * (ℓ + 1 - s) := by omega
        rw [h1, Nat.factorial_eq_mul_doubleFactorial, h2, Nat.doubleFactorial_two_mul]
      have hnum : (((2 * ℓ + (s + s) + 1)! : ℚ)) =
          ((2 * ℓ + (s + s) + 1)‼ : ℚ) * ((2 : ℚ) ^ (ℓ + s) * ((ℓ + s)! : ℚ)) := by
        exact_mod_cast hnum_nat
      have hden : (((2 * ℓ + 2 - (s + s))! : ℚ)) =
          (2 : ℚ) ^ (ℓ + 1 - s) * ((ℓ + 1 - s)! : ℚ) * ((2 * ℓ + 1 - (s + s))‼ : ℚ) := by
        exact_mod_cast hden_nat
      have hne4 : (2 : ℚ) ^ (ℓ + 1 - s) ≠ 0 := by positivity
      have hexp : (2 : ℚ) ^ (3 * (s + s) - 1) =
          (2 : ℚ) ^ (2 * (s + s)) * (2 : ℚ) ^ (ℓ + s) / (2 : ℚ) ^ (ℓ + 1 - s) := by
        refine eq_div_of_mul_eq hne4 ?_
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hdiv, hnum, hden, hexp]
      have hne1 : ((2 * (s + s))! : ℚ) ≠ 0 := by positivity
      have hne2 : ((ℓ + 1 - s)! : ℚ) ≠ 0 := by positivity
      have hne3 : ((2 * ℓ + 1 - (s + s))‼ : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      field_simp
    · rw [oddCoeffC_odd_le htℓ ⟨s, rfl⟩]
      have hdiv1 : (2 * s + 1 + 1) / 2 = s + 1 := by omega
      have hdiv2 : (2 * s + 1 - 1) / 2 = s := by omega
      have hnum_nat : (2 * ℓ + (2 * s + 1) + 1)! =
          2 ^ (ℓ + (s + 1)) * (ℓ + (s + 1))! * (2 * ℓ + (2 * s + 1))‼ := by
        have h1 : 2 * ℓ + (2 * s + 1) + 1 = (2 * ℓ + (2 * s + 1)) + 1 := by omega
        have h2 : (2 * ℓ + (2 * s + 1)) + 1 = 2 * (ℓ + (s + 1)) := by omega
        rw [h1, Nat.factorial_eq_mul_doubleFactorial, h2, Nat.doubleFactorial_two_mul]
      have hden_nat : (2 * ℓ + 2 - (2 * s + 1))! =
          (2 * ℓ + 2 - (2 * s + 1))‼ * (2 ^ (ℓ - s) * (ℓ - s)!) := by
        have h1 : 2 * ℓ + 2 - (2 * s + 1) = 2 * (ℓ - s) + 1 := by omega
        rw [h1, Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul, ← h1]
      have hnum : (((2 * ℓ + (2 * s + 1) + 1)! : ℚ)) =
          (2 : ℚ) ^ (ℓ + (s + 1)) * ((ℓ + (s + 1))! : ℚ) * ((2 * ℓ + (2 * s + 1))‼ : ℚ) := by
        exact_mod_cast hnum_nat
      have hden : (((2 * ℓ + 2 - (2 * s + 1))! : ℚ)) =
          ((2 * ℓ + 2 - (2 * s + 1))‼ : ℚ) * ((2 : ℚ) ^ (ℓ - s) * ((ℓ - s)! : ℚ)) := by
        exact_mod_cast hden_nat
      have hne4 : (2 : ℚ) ^ (ℓ - s) ≠ 0 := by positivity
      have hexp : (2 : ℚ) ^ (3 * (2 * s + 1)) =
          (2 : ℚ) ^ (2 * (2 * s + 1)) * (2 : ℚ) ^ (ℓ + (s + 1)) / (2 : ℚ) ^ (ℓ - s) := by
        refine eq_div_of_mul_eq hne4 ?_
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hdiv1, hdiv2, hnum, hden, hexp]
      have hne1 : ((2 * (2 * s + 1))! : ℚ) ≠ 0 := by positivity
      have hne2 : ((ℓ - s)! : ℚ) ≠ 0 := by positivity
      have hne3 : ((2 * ℓ + 2 - (2 * s + 1))‼ : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      field_simp
  · exact oddCoeffC_gt_le (not_le.mp htℓ) ht2

private lemma odd_pair_ode {ℓ : ℕ} {A B : ℚ[X]} (hdA : A.natDegree = ℓ)
    (hlA : 0 < A.leadingCoeff) (hlB : 0 < B.leadingCoeff)
    (hab : X * (X + 1) * A ^ 2 + 1 = B ^ 2) :
    let P := B ^ 2
    P.coeff 0 = 1 ∧ derivative P ≠ 0 ∧
      X * (X + 1) * (derivative P) ^ 2 = ((2 * ℓ + 2 : ℕ) : ℚ[X]) ^ 2 * P * (P - 1) := by
  intro P
  have hP_def : P = B ^ 2 := rfl
  have hA0 : A ≠ 0 := fun h ↦ by simp [h] at hlA
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hlB
  have hX1 : (X + 1 : ℚ[X]) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hXX1 : X * (X + 1 : ℚ[X]) ≠ 0 := mul_ne_zero X_ne_zero hX1
  have hdXX1A2 : (X * (X + 1) * A ^ 2).natDegree = 2 * ℓ + 2 := by
    rw [Polynomial.natDegree_mul hXX1 (pow_ne_zero 2 hA0),
      Polynomial.natDegree_mul X_ne_zero hX1, Polynomial.natDegree_X,
      show (X + 1 : ℚ[X]) = X + C 1 by simp, Polynomial.natDegree_X_add_C,
      Polynomial.natDegree_pow' (by positivity), hdA]
    omega
  have hXP1 : (X * (X + 1) * A ^ 2 + 1).natDegree = 2 * ℓ + 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hdXX1A2
    · rw [Polynomial.natDegree_one, hdXX1A2]; omega
  have hlXP1 : (X * (X + 1) * A ^ 2 + 1).leadingCoeff = A.leadingCoeff ^ 2 := by
    have hne : X * (X + 1) * A ^ 2 ≠ 0 := mul_ne_zero hXX1 (pow_ne_zero 2 hA0)
    have hd1 : (1 : ℚ[X]).degree < (X * (X + 1) * A ^ 2).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hne, hdXX1A2]
      exact_mod_cast (by omega : 0 < 2 * ℓ + 2)
    rw [Polynomial.leadingCoeff_add_of_degree_lt' hd1, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
      show (X + 1 : ℚ[X]) = X + C 1 by simp, Polynomial.leadingCoeff_X_add_C, one_mul,
      Polynomial.leadingCoeff_pow]
  have hP_deg : P.natDegree = 2 * ℓ + 2 := by rw [hP_def, ← hab, hXP1]
  have hdB : B.natDegree = ℓ + 1 := by
    have h := hP_deg
    rw [hP_def, Polynomial.natDegree_pow' (by positivity)] at h
    omega
  have hlAB : B.leadingCoeff = A.leadingCoeff := by
    have hsq : B.leadingCoeff ^ 2 = A.leadingCoeff ^ 2 := by
      rw [← Polynomial.leadingCoeff_pow, ← hab, hlXP1]
    nlinarith
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP_def, ← hab]
    simp
  have hdP_ne : derivative P ≠ 0 :=
    Polynomial.derivative_ne_zero.mpr (by rw [hP_deg]; omega)
  have hdvdA : A ∣ derivative P := by
    refine ⟨(2 * X + 1) * A + 2 * X * (X + 1) * derivative A, ?_⟩
    rw [hP_def, ← hab]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, C_eq_natCast]
    ring
  have hdvdB : B ∣ derivative P := by
    refine ⟨2 * derivative B, ?_⟩
    simp only [hP_def, Polynomial.derivative_pow, C_eq_natCast]
    ring
  have hcop : IsCoprime A B := ⟨-(X * (X + 1) * A), B, by linear_combination -hab⟩
  obtain ⟨Q, hQ⟩ := hcop.mul_dvd hdvdA hdvdB
  have hQ0 : Q ≠ 0 := fun h ↦ hdP_ne (by rw [hQ, h, mul_zero])
  have hAB0 : A * B ≠ 0 := mul_ne_zero hA0 hB0
  have hdQ : Q.natDegree = 0 := by
    have h1 := congr_arg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_derivative, hP_deg, Polynomial.natDegree_mul hAB0 hQ0,
      Polynomial.natDegree_mul hA0 hB0, hdA, hdB] at h1
    omega
  have hQ_eq : Q = C (2 * ℓ + 2 : ℚ) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdQ]
    congr 1
    have hlc := congr_arg Polynomial.leadingCoeff hQ
    rw [Polynomial.leadingCoeff_derivative, hP_deg, hP_def, ← hab, hlXP1,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlAB,
      Polynomial.eq_C_of_natDegree_eq_zero hdQ, Polynomial.leadingCoeff_C] at hlc
    have hne : A.leadingCoeff ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    push_cast at hlc ⊢
    linarith
  have hdP_eq : derivative P = ((2 * ℓ + 2 : ℕ) : ℚ[X]) * A * B := by
    rw [hQ, hQ_eq]
    push_cast
    simp only [map_add, map_mul, map_ofNat, map_natCast]
    ring
  refine ⟨hP0, hdP_ne, ?_⟩
  rw [hdP_eq]
  have hPm1 : P - 1 = X * (X + 1) * A ^ 2 := by rw [hP_def]; linear_combination -hab
  rw [hPm1, hP_def]
  ring

/-- Identity `B_{2ℓ+1}(X)^2 = C_{2ℓ+1}(X)`. -/
theorem oddPolyB_sq_eq_oddPolyC (ℓ : ℕ) :
    (oddPolyB ℓ) ^ 2 = oddPolyC ℓ := by
  have hlA : 0 < (oddPolyA ℓ).leadingCoeff := by rw [leadingCoeff_oddPolyA]; positivity
  have hlB : 0 < (oddPolyB ℓ).leadingCoeff := by rw [leadingCoeff_oddPolyB]; positivity
  obtain ⟨hP0, hdP, hsq⟩ := odd_pair_ode (natDegree_oddPolyA ℓ) hlA hlB (oddPolyA_sq_identity ℓ)
  have hode := shifted_ode_of_first_order_sq hdP hsq
  have hm : 1 ≤ 2 * ℓ + 2 := by omega
  obtain ⟨_, hclosed, hzero⟩ := eq_chebyshev_and_coeff_of_shifted_ode hm hP0 hode
  ext t
  rw [coeff_oddPolyC]
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [hP0, oddCoeffC_zero]
  · by_cases ht : t ≤ 2 * (ℓ + 1)
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have ht' : t ≤ 2 * ℓ + 2 := by omega
      rw [hclosed t ht1 ht', oddCoeffC_eq_unified ht1 ht]
      have h1 : 2 * ℓ + 2 + t - 1 = 2 * ℓ + t + 1 := by omega
      have hpow : (2 : ℚ) ^ (2 * t) = 2 * (2 : ℚ) ^ (2 * t - 1) := by
        rw [← pow_succ', show 2 * t - 1 + 1 = 2 * t by omega]
      rw [h1, hpow]; push_cast; ring
    · have hgt : 2 * ℓ + 2 < t := by omega
      rw [hzero t hgt, oddCoeffC_of_gt (not_le.mp ht)]

/-- Shifted Chebyshev representation `2 C_{2ℓ+1}(X) - 1 = T_{2ℓ+2}(2X + 1)`. -/
theorem two_mul_oddPolyC_sub_one (ℓ : ℕ) :
    2 * oddPolyC ℓ - 1 = (Polynomial.Chebyshev.T ℚ (2 * ℓ + 2)).comp (2 * X + 1) := by
  have hlA : 0 < (oddPolyA ℓ).leadingCoeff := by rw [leadingCoeff_oddPolyA]; positivity
  have hlB : 0 < (oddPolyB ℓ).leadingCoeff := by rw [leadingCoeff_oddPolyB]; positivity
  obtain ⟨hP0, hdP, hsq⟩ := odd_pair_ode (natDegree_oddPolyA ℓ) hlA hlB (oddPolyA_sq_identity ℓ)
  have hode := shifted_ode_of_first_order_sq hdP hsq
  obtain ⟨hcheb, _, _⟩ := eq_chebyshev_and_coeff_of_shifted_ode (by omega : 1 ≤ 2 * ℓ + 2) hP0 hode
  rw [← oddPolyB_sq_eq_oddPolyC]
  exact hcheb

/-- Leading coefficient `c_{2(ℓ+1)}(ℓ) = 2^{4ℓ+2}`. -/
@[simp]
theorem oddCoeffC_two_mul_add_two (ℓ : ℕ) :
    oddCoeffC ℓ (2 * (ℓ + 1)) = (2 : ℚ) ^ (4 * ℓ + 2) := by
  rw [oddCoeffC_eq_unified (by omega) (le_refl _)]
  have hsub : 2 * ℓ + 2 - 2 * (ℓ + 1) = 0 := by omega
  have hsum : 2 * ℓ + 2 * (ℓ + 1) + 1 = 4 * ℓ + 3 := by omega
  have h2t : 2 * (2 * (ℓ + 1)) = 4 * ℓ + 4 := by omega
  have hfac : ((4 * ℓ + 4)! : ℚ) = (4 * (ℓ : ℚ) + 4) * ((4 * ℓ + 3)! : ℚ) := by
    exact_mod_cast Nat.factorial_succ (4 * ℓ + 3)
  have hpow : (2 : ℚ) ^ (4 * ℓ + 4) = 4 * (2 : ℚ) ^ (4 * ℓ + 2) := by
    have : 4 * ℓ + 4 = (4 * ℓ + 2) + 2 := by omega
    rw [this, pow_add]; ring
  rw [hsub, hsum, h2t, Nat.factorial_zero, Nat.cast_one, mul_one, hfac, hpow]
  have hne1 : ((4 * ℓ + 3)! : ℚ) ≠ 0 := by positivity
  have hne2 : ((ℓ : ℚ) + 1) ≠ 0 := by positivity
  have h44 : (4 * (ℓ : ℚ) + 4) = 4 * ((ℓ : ℚ) + 1) := by ring
  rw [h44]
  field_simp

/-- Every coefficient `c_t(ℓ)` (`t ≤ 2(ℓ + 1)`) for odd `i = 2ℓ + 1` is a strictly positive
integer. -/
theorem oddCoeffC_pos_nat {ℓ t : ℕ} (ht : t ≤ 2 * (ℓ + 1)) :
    ∃ n : ℕ, 0 < n ∧ oddCoeffC ℓ t = n := by
  have hpos : 0 < oddCoeffC ℓ t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · rw [oddCoeffC_eq_unified (Nat.pos_of_ne_zero ht0) ht]; positivity
  let Bnat : ℕ[X] := ∑ s ∈ Finset.range (ℓ + 2),
    Polynomial.C (oddCoeffB ℓ s).num.toNat * Polynomial.X ^ s
  have hmapB : Bnat.map (algebraMap ℕ ℚ) = oddPolyB ℓ := by
    ext s
    rw [Polynomial.coeff_map, coeff_oddPolyB]
    simp only [Bnat, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hs : s ≤ ℓ + 1
    · rw [Finset.sum_eq_single s]
      · obtain ⟨n, _, hn⟩ := oddCoeffB_pos_nat hs
        rw [hn]; simp
      · intro b _ hbs; simp [hbs.symm]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) hm
    · rw [Finset.sum_eq_zero, oddCoeffB_of_gt (not_le.mp hs)]
      · rfl
      · intro b hb
        have hbℓ : b < ℓ + 2 := Finset.mem_range.mp hb
        have hne : s ≠ b := by omega
        simp [hne]
  let Cnat : ℕ[X] := Bnat ^ 2
  have hC : oddCoeffC ℓ t = (Cnat.coeff t : ℚ) := by
    rw [← coeff_oddPolyC, ← oddPolyB_sq_eq_oddPolyC, ← hmapB]
    have hmapC : Cnat.map (algebraMap ℕ ℚ) = (Bnat.map (algebraMap ℕ ℚ)) ^ 2 := by
      simp [Cnat]
    rw [← hmapC, Polynomial.coeff_map]; rfl
  refine ⟨Cnat.coeff t, ?_, hC⟩
  rw [hC] at hpos
  exact_mod_cast hpos

/-- Main identity chain and strict integer positivity for the odd-index polynomial family
`(A_{2ℓ+1}, B_{2ℓ+1}, C_{2ℓ+1}, j_{2ℓ+1})`. -/
theorem odd_polynomial_identities (ℓ : ℕ) :
    (∀ t ≤ ℓ, ∃ n : ℕ, 0 < n ∧ oddCoeffA ℓ t = n) ∧
      (∀ t ≤ ℓ + 1, ∃ n : ℕ, 0 < n ∧ oddCoeffB ℓ t = n) ∧
      (∀ t ≤ 2 * (ℓ + 1), ∃ n : ℕ, 0 < n ∧ oddCoeffC ℓ t = n) ∧
      X + oddPolyJ ℓ + 1 = X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 ∧
      X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 = (oddPolyB ℓ) ^ 2 ∧
      (oddPolyB ℓ) ^ 2 = oddPolyC ℓ := by
  refine ⟨fun t ht ↦ oddCoeffA_pos_nat ht, fun t ht ↦ oddCoeffB_pos_nat ht,
    fun t ht ↦ oddCoeffC_pos_nat ht, ?_, oddPolyA_sq_identity ℓ, oddPolyB_sq_eq_oddPolyC ℓ⟩
  rw [oddPolyJ_def, oddPolyA_sq_identity, oddPolyB_sq_eq_oddPolyC]
  ring

/-- Polynomial square-product identity for `j_{2ℓ+1}(X)`:
`X(X + 1)(X + oddPolyJ ℓ)(X + oddPolyJ ℓ + 1) = (X(X + 1) A_{2ℓ+1}(X) B_{2ℓ+1}(X))^2`. -/
theorem oddPolyJ_quadratic_sq (ℓ : ℕ) :
    X * (X + 1) * (X + oddPolyJ ℓ) * (X + oddPolyJ ℓ + 1) =
      (X * (X + 1) * oddPolyA ℓ * oddPolyB ℓ) ^ 2 := by
  have h1 : X + oddPolyJ ℓ + 1 = (oddPolyB ℓ) ^ 2 := by
    rw [oddPolyJ_def, ← oddPolyB_sq_eq_oddPolyC]; ring
  have h2 : X + oddPolyJ ℓ = X * (X + 1) * (oddPolyA ℓ) ^ 2 := by
    linear_combination h1 - oddPolyA_sq_identity ℓ
  calc
    X * (X + 1) * (X + oddPolyJ ℓ) * (X + oddPolyJ ℓ + 1)
      = X * (X + 1) * (X * (X + 1) * (oddPolyA ℓ) ^ 2) * (oddPolyB ℓ) ^ 2 := by
          rw [h1, h2]
    _ = (X * (X + 1) * oddPolyA ℓ * oddPolyB ℓ) ^ 2 := by ring

/-- Uniqueness of `(A_{2ℓ+1}, B_{2ℓ+1}, C_{2ℓ+1})` over `ℚ[X]` with `A.natDegree = ℓ` and
positive leading coefficients. -/
theorem oddPoly_unique {ℓ : ℕ} {A B C : ℚ[X]} (hdA : A.natDegree = ℓ)
    (hlA : 0 < A.leadingCoeff) (hlB : 0 < B.leadingCoeff)
    (hab : X * (X + 1) * A ^ 2 + 1 = B ^ 2) (hbc : B ^ 2 = C) :
    A = oddPolyA ℓ ∧ B = oddPolyB ℓ ∧ C = oddPolyC ℓ := by
  obtain ⟨hP0, hdP, hsq⟩ := odd_pair_ode hdA hlA hlB hab
  have hode := shifted_ode_of_first_order_sq hdP hsq
  obtain ⟨hcheb, _, _⟩ := eq_chebyshev_and_coeff_of_shifted_ode (by omega : 1 ≤ 2 * ℓ + 2) hP0 hode
  have hC : C = oddPolyC ℓ := by
    have h2 : 2 * C - 1 = 2 * oddPolyC ℓ - 1 := by
      rw [← hbc, two_mul_oddPolyC_sub_one]
      exact hcheb
    have hsub : (2 : ℚ[X]) * (C - oddPolyC ℓ) = 0 := by linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left two_ne_zero)
  have hBsq : B ^ 2 = (oddPolyB ℓ) ^ 2 := by rw [hbc, hC, oddPolyB_sq_eq_oddPolyC]
  have hAsq : A ^ 2 = (oddPolyA ℓ) ^ 2 := by
    have hXX1 : X * (X + 1 : ℚ[X]) ≠ 0 := mul_ne_zero X_ne_zero (Polynomial.X_add_C_ne_zero 1)
    have hmul : (X * (X + 1)) * (A ^ 2 - (oddPolyA ℓ) ^ 2) = 0 := by
      have h1 : X * (X + 1) * A ^ 2 + 1 = oddPolyC ℓ := by rw [hab, hbc, hC]
      have h2 : X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 = oddPolyC ℓ := by
        rw [oddPolyA_sq_identity, oddPolyB_sq_eq_oddPolyC]
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hXX1)
  have hA : A = oddPolyA ℓ := by
    have hmul : (A - oddPolyA ℓ) * (A + oddPolyA ℓ) = 0 := by linear_combination hAsq
    rcases mul_eq_zero.mp hmul with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hc := congr_arg (fun p ↦ p.coeff ℓ) h
      rw [Polynomial.coeff_add, Polynomial.coeff_zero, coeff_oddPolyA, oddCoeffA_self] at hc
      have hlcA : A.coeff ℓ = A.leadingCoeff := by rw [Polynomial.leadingCoeff, hdA]
      rw [hlcA] at hc
      have : (0 : ℚ) < (2 : ℚ) ^ (2 * ℓ + 1) := by positivity
      linarith
  have hB : B = oddPolyB ℓ := by
    have hmul : (B - oddPolyB ℓ) * (B + oddPolyB ℓ) = 0 := by linear_combination hBsq
    rcases mul_eq_zero.mp hmul with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hBdeg : B.natDegree = ℓ + 1 := by
        have := congr_arg Polynomial.natDegree hBsq
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, natDegree_oddPolyB] at this
        omega
      have hc := congr_arg (fun p ↦ p.coeff (ℓ + 1)) h
      rw [Polynomial.coeff_add, Polynomial.coeff_zero, coeff_oddPolyB, oddCoeffB_self_succ] at hc
      have hlcB : B.coeff (ℓ + 1) = B.leadingCoeff := by rw [Polynomial.leadingCoeff, hBdeg]
      rw [hlcB] at hc
      have : (0 : ℚ) < (2 : ℚ) ^ (2 * ℓ + 1) := by positivity
      linarith
  exact ⟨hA, hB, hC⟩

/-- Uniqueness of the triplet `(A_{2ℓ+1}, B_{2ℓ+1}, C_{2ℓ+1})` among polynomials of degrees
`≤ ℓ` and `≤ ℓ + 1` with strictly positive coefficients. -/
theorem oddPoly_unique_of_pos_coeffs {ℓ : ℕ} {A B C : ℚ[X]}
    (hdA : A.natDegree ≤ ℓ) (hposA : ∀ t ≤ ℓ, 0 < A.coeff t)
    (hdB : B.natDegree ≤ ℓ + 1) (hposB : ∀ t ≤ ℓ + 1, 0 < B.coeff t)
    (hab : X * (X + 1) * A ^ 2 + 1 = B ^ 2) (hbc : B ^ 2 = C) :
    A = oddPolyA ℓ ∧ B = oddPolyB ℓ ∧ C = oddPolyC ℓ := by
  have hAdeg : A.natDegree = ℓ :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdA (hposA ℓ (le_refl _)).ne'
  have hBdeg : B.natDegree = ℓ + 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdB (hposB (ℓ + 1) (le_refl _)).ne'
  refine oddPoly_unique hAdeg ?_ ?_ hab hbc
  · rw [Polynomial.leadingCoeff, hAdeg]; exact hposA ℓ (le_refl _)
  · rw [Polynomial.leadingCoeff, hBdeg]; exact hposB (ℓ + 1) (le_refl _)

/-! ### Unified `i : ℕ` Chebyshev representation and natural-number square-pair API -/

/-- Unified shifted Chebyshev representation `2 C_i(X) - 1 = T_{i+1}(2X + 1)` for all `i : ℕ`. -/
theorem two_mul_polyC_sub_one (i : ℕ) :
    2 * polyC i - 1 = (Polynomial.Chebyshev.T ℚ (i + 1)).comp (2 * X + 1) := by
  rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · have h2 : ℓ + ℓ = 2 * ℓ := by omega
    rw [h2, polyC_two_mul, two_mul_evenPolyC_sub_one]
    congr 2
  · rw [polyC_two_mul_add_one, two_mul_oddPolyC_sub_one]
    congr 2

/-- At `i = 0`, `C_0(X) = X + 1`. -/
@[simp]
theorem polyC_zero : polyC 0 = X + 1 := by
  have h0 : polyC 0 = evenPolyC 0 := polyC_two_mul 0
  rw [h0]
  ext t
  rcases t with _ | _ | t
  · simp
  · simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- At `i = 0`, `j_0(X) = 0`. -/
@[simp]
theorem polyJ_zero : polyJ 0 = 0 := by
  rw [polyJ_def, polyC_zero]
  ring

/-- Unified polynomial square-product identity for all `i : ℕ`:
`X(X + 1)(X + j_i(X))(X + j_i(X) + 1) = (X(X + 1) A_i(X) B_i(X))^2`. -/
theorem polyJ_quadratic_sq (i : ℕ) :
    X * (X + 1) * (X + polyJ i) * (X + polyJ i + 1) =
      (X * (X + 1) * polyA i * polyB i) ^ 2 := by
  rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · have h2 : ℓ + ℓ = 2 * ℓ := by omega
    rw [h2, polyJ_two_mul, polyA_two_mul, polyB_two_mul, evenPolyJ_quadratic_sq]
  · rw [polyJ_two_mul_add_one, polyA_two_mul_add_one, polyB_two_mul_add_one, oddPolyJ_quadratic_sq]

/-- Computable natural-number evaluation of `A_i(k)` at `k : ℕ`. -/
def polyANat (i k : ℕ) : ℕ :=
  let ℓ := i / 2
  if i % 2 = 0 then
    ∑ t ∈ Finset.range (ℓ + 1),
      2 ^ (2 * t) * ((ℓ + t).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 1)) * k ^ t
  else
    ∑ t ∈ Finset.range (ℓ + 1),
      2 ^ (2 * t + 1) * (ℓ + t + 1).choose (2 * t + 1) * k ^ t

/-- Computable natural-number evaluation of `B_i(k)` at `k : ℕ`. -/
def polyBNat (i k : ℕ) : ℕ :=
  let ℓ := i / 2
  if i % 2 = 0 then
    ∑ t ∈ Finset.range (ℓ + 1), 2 ^ (2 * t) * (ℓ + t).choose (2 * t) * k ^ t
  else
    1 + ∑ t ∈ Finset.range (ℓ + 1),
      2 ^ (2 * t + 1) * ((ℓ + t + 1).choose (2 * t + 2) + (ℓ + t + 2).choose (2 * t + 2)) *
        k ^ (t + 1)

/-- Computable natural-number evaluation of `C_i(k)` at `k : ℕ`. -/
def polyCNat (i k : ℕ) : ℕ :=
  if i % 2 = 0 then (k + 1) * (polyBNat i k) ^ 2 else (polyBNat i k) ^ 2

/-- Computable natural-number evaluation `j_i(k) = C_i(k) - (k + 1)` at `k : ℕ`. -/
def polyJNat (i k : ℕ) : ℕ :=
  polyCNat i k - (k + 1)

lemma polyANat_def (i k : ℕ) :
    polyANat i k =
      let ℓ := i / 2
      if i % 2 = 0 then
        ∑ t ∈ Finset.range (ℓ + 1),
          2 ^ (2 * t) * ((ℓ + t).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 1)) * k ^ t
      else
        ∑ t ∈ Finset.range (ℓ + 1),
          2 ^ (2 * t + 1) * (ℓ + t + 1).choose (2 * t + 1) * k ^ t := by
  rfl

lemma polyBNat_def (i k : ℕ) :
    polyBNat i k =
      let ℓ := i / 2
      if i % 2 = 0 then
        ∑ t ∈ Finset.range (ℓ + 1), 2 ^ (2 * t) * (ℓ + t).choose (2 * t) * k ^ t
      else
        1 + ∑ t ∈ Finset.range (ℓ + 1),
          2 ^ (2 * t + 1) * ((ℓ + t + 1).choose (2 * t + 2) + (ℓ + t + 2).choose (2 * t + 2)) *
            k ^ (t + 1) := by
  rfl

lemma polyCNat_def (i k : ℕ) :
    polyCNat i k = if i % 2 = 0 then (k + 1) * (polyBNat i k) ^ 2 else (polyBNat i k) ^ 2 := by
  rfl

lemma polyJNat_def (i k : ℕ) : polyJNat i k = polyCNat i k - (k + 1) := by
  rfl

/-- Rational cast of `polyANat i k` agrees with `(polyA i).eval (k : ℚ)`. -/
@[simp]
theorem cast_polyANat (i k : ℕ) : (polyANat i k : ℚ) = (polyA i).eval (k : ℚ) := by
  rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · have h2 : ℓ + ℓ = 2 * ℓ := by omega
    have hmod : (2 * ℓ) % 2 = 0 := by omega
    have hdiv : (2 * ℓ) / 2 = ℓ := by omega
    rw [h2, polyA_two_mul, eval_evenPolyA, polyANat]
    simp only [hmod, ↓reduceIte, hdiv, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [evenCoeffA_eq_two_pow_mul_add_choose]
    push_cast; ring
  · have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
    have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
    rw [polyA_two_mul_add_one, eval_oddPolyA, polyANat]
    simp only [hmod, one_ne_zero, ↓reduceIte, hdiv, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [oddCoeffA_eq_two_pow_mul_choose]
    push_cast; ring

/-- Rational cast of `polyBNat i k` agrees with `(polyB i).eval (k : ℚ)`. -/
@[simp]
theorem cast_polyBNat (i k : ℕ) : (polyBNat i k : ℚ) = (polyB i).eval (k : ℚ) := by
  rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · have h2 : ℓ + ℓ = 2 * ℓ := by omega
    have hmod : (2 * ℓ) % 2 = 0 := by omega
    have hdiv : (2 * ℓ) / 2 = ℓ := by omega
    rw [h2, polyB_two_mul, eval_evenPolyB, polyBNat]
    simp only [hmod, ↓reduceIte, hdiv, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [evenCoeffB_eq_two_pow_mul_choose]
    push_cast; ring
  · have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
    have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
    rw [polyB_two_mul_add_one, eval_oddPolyB, Finset.sum_range_succ', oddCoeffB_zero, pow_zero,
      mul_one, polyBNat]
    simp only [hmod, one_ne_zero, ↓reduceIte, hdiv, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [oddCoeffB_succ_eq_two_pow_mul_add_choose]
    push_cast; ring

/-- Rational cast of `polyCNat i k` agrees with `(polyC i).eval (k : ℚ)`. -/
@[simp]
theorem cast_polyCNat (i k : ℕ) : (polyCNat i k : ℚ) = (polyC i).eval (k : ℚ) := by
  rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · have h2 : ℓ + ℓ = 2 * ℓ := by omega
    have hmod : (2 * ℓ) % 2 = 0 := by omega
    rw [h2, polyC_two_mul, ← evenPolyB_sq_eq_evenPolyC, polyCNat]
    simp only [hmod, ↓reduceIte, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      cast_polyBNat, polyB_two_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow]
  · have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
    rw [polyC_two_mul_add_one, ← oddPolyB_sq_eq_oddPolyC, polyCNat]
    simp only [hmod, one_ne_zero, ↓reduceIte, Nat.cast_pow, cast_polyBNat,
      polyB_two_mul_add_one, Polynomial.eval_pow]

/-- Every evaluation `A_i(k)` on `k : ℕ` satisfies `1 ≤ A_i(k)`. -/
theorem one_le_polyANat (i k : ℕ) : 1 ≤ polyANat i k := by
  have hq : (1 : ℚ) ≤ (polyANat i k : ℚ) := by
    rw [cast_polyANat]
    rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · have h2 : ℓ + ℓ = 2 * ℓ := by omega
      rw [h2, polyA_two_mul, eval_evenPolyA, Finset.sum_range_succ', evenCoeffA_zero, pow_zero,
        mul_one]
      have hnn : 0 ≤ ∑ t ∈ Finset.range ℓ, evenCoeffA ℓ (t + 1) * (k : ℚ) ^ (t + 1) :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (evenCoeffA_nonneg ℓ (t + 1)) (by positivity)
      have hℓ : (0 : ℚ) ≤ ℓ := Nat.cast_nonneg ℓ
      linarith
    · rw [polyA_two_mul_add_one, eval_oddPolyA, Finset.sum_range_succ', oddCoeffA_zero, pow_zero,
        mul_one]
      have hnn : 0 ≤ ∑ t ∈ Finset.range ℓ, oddCoeffA ℓ (t + 1) * (k : ℚ) ^ (t + 1) :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (oddCoeffA_nonneg ℓ (t + 1)) (by positivity)
      have hℓ : (0 : ℚ) ≤ ℓ := Nat.cast_nonneg ℓ
      linarith
  exact_mod_cast hq

/-- Every evaluation `B_i(k)` on `k : ℕ` satisfies `1 ≤ B_i(k)`. -/
theorem one_le_polyBNat (i k : ℕ) : 1 ≤ polyBNat i k := by
  have hq : (1 : ℚ) ≤ (polyBNat i k : ℚ) := by
    rw [cast_polyBNat]
    rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · have h2 : ℓ + ℓ = 2 * ℓ := by omega
      rw [h2, polyB_two_mul, eval_evenPolyB, Finset.sum_range_succ', evenCoeffB_zero, pow_zero,
        mul_one]
      have hnn : 0 ≤ ∑ t ∈ Finset.range ℓ, evenCoeffB ℓ (t + 1) * (k : ℚ) ^ (t + 1) :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (evenCoeffB_nonneg ℓ (t + 1)) (by positivity)
      linarith
    · rw [polyB_two_mul_add_one, eval_oddPolyB, Finset.sum_range_succ', oddCoeffB_zero, pow_zero,
        mul_one]
      have hnn : 0 ≤ ∑ t ∈ Finset.range (ℓ + 1), oddCoeffB ℓ (t + 1) * (k : ℚ) ^ (t + 1) :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (oddCoeffB_nonneg ℓ (t + 1)) (by positivity)
      linarith
  exact_mod_cast hq

/-- Every evaluation `C_i(k)` on `k : ℕ` satisfies `k + 1 ≤ C_i(k)`. -/
theorem add_one_le_polyCNat (i k : ℕ) : k + 1 ≤ polyCNat i k := by
  have hA : 1 ≤ (polyANat i k) ^ 2 := by
    have := one_le_polyANat i k
    nlinarith
  have hq : ((k + 1 : ℕ) : ℚ) ≤ (polyCNat i k : ℚ) := by
    rw [cast_polyCNat]
    rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · have h2 : ℓ + ℓ = 2 * ℓ := by omega
      have heq : (polyC (2 * ℓ)).eval (k : ℚ) =
          (k : ℚ) * (polyANat (2 * ℓ) k : ℚ) ^ 2 + 1 := by
        rw [polyC_two_mul, ← evenPolyB_sq_eq_evenPolyC, ← evenPolyA_sq_identity,
          cast_polyANat, polyA_two_mul]
        simp
      rw [h2] at hA ⊢
      rw [heq]
      have hAQ : (1 : ℚ) ≤ (polyANat (2 * ℓ) k : ℚ) ^ 2 := by exact_mod_cast hA
      have hkQ : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith
    · have heq : (polyC (2 * ℓ + 1)).eval (k : ℚ) =
          (k : ℚ) * ((k : ℚ) + 1) * (polyANat (2 * ℓ + 1) k : ℚ) ^ 2 + 1 := by
        rw [polyC_two_mul_add_one, ← oddPolyB_sq_eq_oddPolyC, ← oddPolyA_sq_identity,
          cast_polyANat, polyA_two_mul_add_one]
        simp
      rw [heq]
      have hAQ : (1 : ℚ) ≤ (polyANat (2 * ℓ + 1) k : ℚ) ^ 2 := by exact_mod_cast hA
      have hkQ : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      have hkk : (k : ℚ) ≤ (k : ℚ) * ((k : ℚ) + 1) := by nlinarith
      push_cast
      nlinarith
  exact_mod_cast hq

/-- Rational cast of `polyJNat i k` agrees with `(polyJ i).eval (k : ℚ)`. -/
@[simp]
theorem cast_polyJNat (i k : ℕ) : (polyJNat i k : ℚ) = (polyJ i).eval (k : ℚ) := by
  rw [polyJNat_def, Nat.cast_sub (add_one_le_polyCNat i k), cast_polyCNat, polyJ_def]
  simp [sub_sub]

/-- At `i = 0`, `polyJNat 0 k = 0` for all `k : ℕ`. -/
@[simp]
theorem polyJNat_zero (k : ℕ) : polyJNat 0 k = 0 := by
  have h : (polyJNat 0 k : ℚ) = ((0 : ℕ) : ℚ) := by simp
  exact_mod_cast h

/-- Exact natural-number square identity `Π(k, j_i(k)) = (k(k + 1) A_i(k) B_i(k))^2` for all
`i, k : ℕ`. -/
theorem quadraticNumber_polyJNat (i k : ℕ) :
    quadraticNumber k (polyJNat i k) = (k * (k + 1) * polyANat i k * polyBNat i k) ^ 2 := by
  have hev := congr_arg (Polynomial.eval (k : ℚ)) (polyJ_quadratic_sq i)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, ← cast_polyJNat, ← cast_polyANat, ← cast_polyBNat] at hev
  have hcast : (quadraticNumber k (polyJNat i k) : ℚ) =
      (((k * (k + 1) * polyANat i k * polyBNat i k) ^ 2 : ℕ) : ℚ) := by
    rw [quadraticNumber_def]
    push_cast
    exact hev
  exact_mod_cast hcast

/-- For every `i, k : ℕ`, `(k, j_i(k))` is a square pair (`Π(k, j_i(k))` is a perfect square). -/
theorem isSquarePair_polyJNat (i k : ℕ) : IsSquarePair k (polyJNat i k) := by
  rw [isSquarePair_iff, quadraticNumber_polyJNat]
  exact ⟨k * (k + 1) * polyANat i k * polyBNat i k, sq _⟩

/-! ### Small-`t` and near-leading `τ` specializations -/

/-- Closed form `a_1(ℓ) = (4/3) ℓ (ℓ + 1) (ℓ + 2)` for odd `i = 2ℓ + 1`, valid for all `ℓ : ℕ`. -/
theorem oddCoeffA_one (ℓ : ℕ) :
    oddCoeffA ℓ 1 = (4 / 3 : ℚ) * ℓ * (ℓ + 1) * (ℓ + 2) := by
  rcases ℓ with _ | r
  · simp [oddCoeffA_of_gt]
  · rw [oddCoeffA_of_le (by omega)]
    have hfac : ((r + 1 + 1 + 1)! : ℚ) =
        ((r : ℚ) + 3) * (r + 2) * (r + 1) * ((r ! : ℚ)) := by
      have : r + 1 + 1 + 1 = r + 3 := by omega
      rw [this]
      simp only [Nat.factorial_succ]
      push_cast; ring
    have hf3 : ((2 * 1 + 1)! : ℚ) = 6 := by norm_num [Nat.factorial]
    have hsub : r + 1 - 1 = r := by omega
    rw [hfac, hf3, hsub]
    have hne : (r ! : ℚ) ≠ 0 := by positivity
    field_simp
    push_cast; ring

/-- At `ℓ = 1`, `a_1(1) = 8`, whereas the formula with an extra `(2ℓ + 1)` factor evaluates to
`24`. -/
theorem oddCoeffA_one_paper_counterexample :
    oddCoeffA 1 1 ≠ (4 / 3 : ℚ) * 1 * (1 + 1) * (1 + 2) * (2 * 1 + 1) := by
  rw [oddCoeffA_one]
  norm_num

/-- Closed form `a_2(ℓ) = (4/15) (ℓ - 1) ℓ (ℓ + 1) (ℓ + 2) (ℓ + 3)` for odd `i = 2ℓ + 1`, valid
for all `ℓ : ℕ`. -/
theorem oddCoeffA_two (ℓ : ℕ) :
    oddCoeffA ℓ 2 = (4 / 15 : ℚ) * ((ℓ : ℚ) - 1) * ℓ * (ℓ + 1) * (ℓ + 2) * (ℓ + 3) := by
  by_cases h : 2 ≤ ℓ
  · rw [oddCoeffA_of_le h]
    have hfac : ((ℓ + 2 + 1)! : ℚ) =
        ((ℓ : ℚ) + 3) * (ℓ + 2) * (ℓ + 1) * ℓ * (ℓ - 1) * (((ℓ - 2)! : ℚ)) := by
      obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
      have : r + 2 + 2 + 1 = r + 5 := by omega
      rw [this, Nat.add_sub_cancel]
      simp only [Nat.factorial_succ]
      push_cast; ring
    have hf5 : ((2 * 2 + 1)! : ℚ) = 120 := by norm_num [Nat.factorial]
    rw [hfac, hf5]
    have hne : ((ℓ - 2)! : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · interval_cases ℓ <;> simp [oddCoeffA_of_gt]

/-- At `ℓ = 3`, `a_2(3) = 192`, whereas replacing `(ℓ + 3)` by `(2ℓ + 1)` yields `224`. -/
theorem oddCoeffA_two_paper_counterexample :
    oddCoeffA 3 2 ≠ (4 / 15 : ℚ) * ((3 : ℚ) - 1) * 3 * (3 + 1) * (3 + 2) * (2 * 3 + 1) := by
  rw [oddCoeffA_two]
  norm_num

/-- Closed form `a_3(ℓ) = (8/315) (ℓ - 2) (ℓ - 1) ℓ (ℓ + 1) (ℓ + 2) (ℓ + 3) (ℓ + 4)` for odd
`i = 2ℓ + 1`, valid for all `ℓ : ℕ`. -/
theorem oddCoeffA_three (ℓ : ℕ) :
    oddCoeffA ℓ 3 =
      (8 / 315 : ℚ) * ((ℓ : ℚ) - 2) * (ℓ - 1) * ℓ * (ℓ + 1) * (ℓ + 2) * (ℓ + 3) * (ℓ + 4) := by
  by_cases h : 3 ≤ ℓ
  · rw [oddCoeffA_of_le h]
    have hfac : ((ℓ + 3 + 1)! : ℚ) =
        ((ℓ : ℚ) + 4) * (ℓ + 3) * (ℓ + 2) * (ℓ + 1) * ℓ * (ℓ - 1) * (ℓ - 2) *
          (((ℓ - 3)! : ℚ)) := by
      obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
      have : r + 3 + 3 + 1 = r + 7 := by omega
      rw [this, Nat.add_sub_cancel]
      simp only [Nat.factorial_succ]
      push_cast; ring
    have hf7 : ((2 * 3 + 1)! : ℚ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac, hf7]
    have hne : ((ℓ - 3)! : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · interval_cases ℓ <;> simp [oddCoeffA_of_gt]

/-- At `ℓ = 3`, `a_3(3) = 128`, whereas multiplying by an extra `(2ℓ + 1)` yields `896`. -/
theorem oddCoeffA_three_paper_counterexample :
    oddCoeffA 3 3 ≠
      (8 / 315 : ℚ) * ((3 : ℚ) - 2) * (3 - 1) * 3 * (3 + 1) * (3 + 2) * (3 + 3) * (3 + 4) *
        (2 * 3 + 1) := by
  rw [oddCoeffA_three]
  norm_num

/-- Closed form `b_1(ℓ) = 2 (ℓ + 1)^2` for odd `i = 2ℓ + 1`, valid for all `ℓ : ℕ`. -/
theorem oddCoeffB_one (ℓ : ℕ) :
    oddCoeffB ℓ 1 = 2 * ((ℓ : ℚ) + 1) ^ 2 := by
  rw [oddCoeffB_eq_two_pow_mul_choose_of_pos_le (le_refl 1) (by omega)]
  simp [Nat.choose_one_right]
  ring

/-- Closed form `b_2(ℓ) = (2/3) ℓ (ℓ + 1)^2 (ℓ + 2)` for odd `i = 2ℓ + 1`, valid for all
`ℓ : ℕ`. -/
theorem oddCoeffB_two (ℓ : ℕ) :
    oddCoeffB ℓ 2 = (2 / 3 : ℚ) * ℓ * ((ℓ : ℚ) + 1) ^ 2 * (ℓ + 2) := by
  rcases ℓ with _ | r
  · simp [oddCoeffB_of_gt]
  · rw [oddCoeffB_of_pos_le (by omega) (by omega)]
    have hfac : ((r + 1 + 2)! : ℚ) =
        ((r : ℚ) + 3) * (r + 2) * (r + 1) * ((r ! : ℚ)) := by
      have : r + 1 + 2 = r + 3 := by omega
      rw [this]
      simp only [Nat.factorial_succ]
      push_cast; ring
    have hf3 : ((2 * 2 - 1)! : ℚ) = 6 := by norm_num [Nat.factorial]
    have hsub : r + 1 + 1 - 2 = r := by omega
    rw [hfac, hf3, hsub]
    have hne : (r ! : ℚ) ≠ 0 := by positivity
    field_simp
    push_cast; ring

/-- Closed form `b_3(ℓ) = (4/45) (ℓ - 1) ℓ (ℓ + 1)^2 (ℓ + 2) (ℓ + 3)` for odd `i = 2ℓ + 1`, valid
for all `ℓ : ℕ`. -/
theorem oddCoeffB_three (ℓ : ℕ) :
    oddCoeffB ℓ 3 =
      (4 / 45 : ℚ) * ((ℓ : ℚ) - 1) * ℓ * ((ℓ : ℚ) + 1) ^ 2 * (ℓ + 2) * (ℓ + 3) := by
  by_cases h : 2 ≤ ℓ
  · rw [oddCoeffB_of_pos_le (by omega) (by omega)]
    have hfac : ((ℓ + 3)! : ℚ) =
        ((ℓ : ℚ) + 3) * (ℓ + 2) * (ℓ + 1) * ℓ * (ℓ - 1) * (((ℓ - 2)! : ℚ)) := by
      obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
      have h1 : r + 2 + 3 = r + 5 := by omega
      have h2 : r + 2 - 2 = r := by omega
      rw [h1, h2]
      simp only [Nat.factorial_succ]
      push_cast; ring
    have hf5 : ((2 * 3 - 1)! : ℚ) = 120 := by norm_num [Nat.factorial]
    have hsub : ℓ + 1 - 3 = ℓ - 2 := by omega
    rw [hfac, hf5, hsub]
    have hne : ((ℓ - 2)! : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · interval_cases ℓ <;> simp [oddCoeffB_of_gt]

/-- At `ℓ = 2`, `b_3(2) = 32`, whereas replacing a factor `(ℓ + 1)` by `(ℓ - 2)` gives `0`. -/
theorem oddCoeffB_three_paper_counterexample :
    oddCoeffB 2 3 ≠ (4 / 45 : ℚ) * ((2 : ℚ) - 2) * (2 - 1) * 2 * (2 + 1) * (2 + 2) * (2 + 3) := by
  rw [oddCoeffB_three]
  norm_num

/-- Closed form `c_1(ℓ) = (2(ℓ + 1))^2` for odd `i = 2ℓ + 1`, valid for all `ℓ : ℕ`. -/
theorem oddCoeffC_one (ℓ : ℕ) :
    oddCoeffC ℓ 1 = (2 * ((ℓ : ℚ) + 1)) ^ 2 := by
  have hc := congr_arg (fun p ↦ p.coeff 1) (oddPolyB_sq_eq_oddPolyC ℓ)
  have hl : ((oddPolyB ℓ) ^ 2).coeff 1 = 2 * oddCoeffB ℓ 0 * oddCoeffB ℓ 1 := by
    rw [sq, Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
    simp; ring
  rw [coeff_oddPolyC] at hc
  rw [← hc, hl, oddCoeffB_zero, oddCoeffB_one]
  ring

/-- Closed form `c_2(ℓ) = (4/3) (ℓ + 1)^2 (2ℓ + 1) (2ℓ + 3)` for odd `i = 2ℓ + 1`, valid for all
`ℓ : ℕ`. -/
theorem oddCoeffC_two (ℓ : ℕ) :
    oddCoeffC ℓ 2 = (4 / 3 : ℚ) * ((ℓ : ℚ) + 1) ^ 2 * (2 * ℓ + 1) * (2 * ℓ + 3) := by
  have hc := congr_arg (fun p ↦ p.coeff 2) (oddPolyB_sq_eq_oddPolyC ℓ)
  have hl : ((oddPolyB ℓ) ^ 2).coeff 2 =
      2 * oddCoeffB ℓ 0 * oddCoeffB ℓ 2 + oddCoeffB ℓ 1 ^ 2 := by
    rw [sq, Polynomial.coeff_mul,
      show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
    simp; ring
  rw [coeff_oddPolyC] at hc
  rw [← hc, hl, oddCoeffB_zero, oddCoeffB_one, oddCoeffB_two]
  ring

/-- Near-leading specialization (`τ = 1`) for odd `i = 2ℓ + 1`: for `1 ≤ ℓ`,
`a_{ℓ-1}(ℓ) = 2^{2ℓ} ℓ`, `b_ℓ(ℓ) = 2^{2ℓ} (ℓ + 1)`, and `c_{2ℓ+1}(ℓ) = 2^{4ℓ+2} (ℓ + 1)`. -/
theorem oddCoeff_sub_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    oddCoeffA ℓ (ℓ - 1) = (2 : ℚ) ^ (2 * ℓ) * ℓ ∧
      oddCoeffB ℓ ℓ = (2 : ℚ) ^ (2 * ℓ) * (ℓ + 1) ∧
      oddCoeffC ℓ (2 * ℓ + 1) = (2 : ℚ) ^ (4 * ℓ + 2) * (ℓ + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub]
  have ha : oddCoeffA (r + 1) r = (2 : ℚ) ^ (2 * (r + 1)) * (r + 1 : ℕ) := by
    rw [oddCoeffA_eq_two_pow_mul_choose]
    have hch : (r + 1 + r + 1).choose (2 * r + 1) = 2 * r + 2 := by
      have : r + 1 + r + 1 = (2 * r + 1) + 1 := by omega
      rw [this, Nat.choose_succ_self_right]
    have hpow : (2 : ℚ) ^ (2 * (r + 1)) = 2 * (2 : ℚ) ^ (2 * r + 1) := by
      have : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hch, hpow]; push_cast; ring
  have hb : oddCoeffB (r + 1) (r + 1) = (2 : ℚ) ^ (2 * (r + 1)) * ((r + 1 : ℕ) + 1) := by
    rw [oddCoeffB_succ_eq_two_pow_mul_add_choose]
    have h1 : (r + 1 + r + 1).choose (2 * r + 2) = 1 := by
      have : r + 1 + r + 1 = 2 * r + 2 := by omega
      rw [this, Nat.choose_self]
    have h2 : (r + 1 + r + 2).choose (2 * r + 2) = 2 * r + 3 := by
      have : r + 1 + r + 2 = (2 * r + 2) + 1 := by omega
      rw [this, Nat.choose_succ_self_right]
    have hpow : (2 : ℚ) ^ (2 * (r + 1)) = 2 * (2 : ℚ) ^ (2 * r + 1) := by
      have : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [h1, h2, hpow]; push_cast; ring
  have hc : oddCoeffC (r + 1) (2 * (r + 1) + 1) =
      (2 : ℚ) ^ (4 * (r + 1) + 2) * ((r + 1 : ℕ) + 1) := by
    rw [oddCoeffC_eq_unified (by omega) (by omega)]
    have hs1 : 2 * (r + 1) + (2 * (r + 1) + 1) + 1 = 4 * r + 6 := by omega
    have hs2 : 2 * (2 * (r + 1) + 1) = 4 * r + 6 := by omega
    have hs3 : 2 * (r + 1) + 2 - (2 * (r + 1) + 1) = 1 := by omega
    rw [hs1, hs2, hs3, Nat.factorial_one, Nat.cast_one, mul_one]
    have hne : ((4 * r + 6)! : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨ha, hb, hc⟩

/-- Second near-leading specialization (`τ = 2`) for odd `i = 2ℓ + 1`: for `2 ≤ ℓ`,
`a_{ℓ-2}(ℓ) = 2^{2ℓ-3} (ℓ - 1) (2ℓ - 1)`, `b_{ℓ-1}(ℓ) = 2^{2ℓ-3} (ℓ + 1) (2ℓ - 1)`, and
`c_{2ℓ}(ℓ) = 2^{4ℓ-1} (ℓ + 1) (4ℓ + 1)`. -/
theorem oddCoeff_sub_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    oddCoeffA ℓ (ℓ - 2) = (2 : ℚ) ^ (2 * ℓ - 3) * ((ℓ : ℚ) - 1) * (2 * ℓ - 1) ∧
      oddCoeffB ℓ (ℓ - 1) = (2 : ℚ) ^ (2 * ℓ - 3) * (ℓ + 1) * (2 * ℓ - 1) ∧
      oddCoeffC ℓ (2 * ℓ) = (2 : ℚ) ^ (4 * ℓ - 1) * (ℓ + 1) * (4 * ℓ + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
  have hsub2 : r + 2 - 2 = r := by omega
  have hsub1 : r + 2 - 1 = r + 1 := by omega
  have hexp : 2 * (r + 2) - 3 = 2 * r + 1 := by omega
  rw [hsub2, hsub1, hexp]
  have hf2 : ((2 : ℕ)! : ℚ) = 2 := by norm_num [Nat.factorial]
  have ha : oddCoeffA (r + 2) r =
      (2 : ℚ) ^ (2 * r + 1) * (((r + 2 : ℕ) : ℚ) - 1) * (2 * (r + 2 : ℕ) - 1) := by
    rw [oddCoeffA_of_le (by omega)]
    have hfac : ((r + 2 + r + 1)! : ℚ) =
        (2 * (r : ℚ) + 3) * (2 * r + 2) * (((2 * r + 1)! : ℚ)) := by
      have : r + 2 + r + 1 = (2 * r + 1) + 2 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hs : r + 2 - r = 2 := by omega
    rw [hfac, hs, hf2]
    have hne : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb : oddCoeffB (r + 2) (r + 1) =
      (2 : ℚ) ^ (2 * r + 1) * ((r + 2 : ℕ) + 1) * (2 * (r + 2 : ℕ) - 1) := by
    rw [oddCoeffB_of_pos_le (by omega) (by omega)]
    have hfac : ((r + 2 + (r + 1))! : ℚ) =
        (2 * (r : ℚ) + 3) * (2 * r + 2) * (((2 * r + 1)! : ℚ)) := by
      have : r + 2 + (r + 1) = (2 * r + 1) + 2 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hs1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have hs2 : r + 2 + 1 - (r + 1) = 2 := by omega
    rw [hfac, hs1, hs2, hf2]
    have hne1 : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    have hne2 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hc : oddCoeffC (r + 2) (2 * (r + 2)) =
      (2 : ℚ) ^ (4 * (r + 2) - 1) * ((r + 2 : ℕ) + 1) * (4 * (r + 2 : ℕ) + 1) := by
    rw [oddCoeffC_eq_unified (by omega) (by omega)]
    have hs1 : 2 * (r + 2) + 2 * (r + 2) + 1 = 4 * r + 9 := by omega
    have hs2 : 2 * (2 * (r + 2)) = 4 * r + 8 := by omega
    have hs3 : 2 * (r + 2) + 2 - 2 * (r + 2) = 2 := by omega
    have hs4 : 4 * (r + 2) - 1 = 4 * r + 7 := by omega
    have hfac : ((4 * r + 9)! : ℚ) = (4 * (r : ℚ) + 9) * (((4 * r + 8)! : ℚ)) := by
      exact_mod_cast Nat.factorial_succ (4 * r + 8)
    have hpow : (2 : ℚ) ^ (4 * r + 8) = 2 * (2 : ℚ) ^ (4 * r + 7) := by rw [pow_succ]; ring
    rw [hs1, hs2, hs3, hs4, hfac, hpow, hf2]
    have hne : ((4 * r + 8)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  exact ⟨ha, hb, hc⟩

end Papers.arxiv_2508_06598

