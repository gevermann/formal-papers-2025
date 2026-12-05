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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2508_06598.Defs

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
# Even-Index Polynomial Identities for Square Quadratic Numbers

This module formalizes the even-index (`i = 2ℓ`) polynomial family realizing perfect-square
quadratic numbers `Π(k, j_{2ℓ}(k))` for `m = 0` in Vladimir Gurvich and Mariya Naumova, *On pairs
of triangular numbers whose product is a perfect square and pairs of intervals of successive
integers with equal sums of squares* (`arXiv:2508.06598v4`, Sections 3–4).

## Main declarations

- `Papers.arxiv_2508_06598.evenCoeffB_eq_two_pow_mul_choose`,
  `evenCoeffA_eq_two_pow_mul_add_choose`: binomial rewritings of `a_t(ℓ)` and `b_t(ℓ)`.
- `Papers.arxiv_2508_06598.evenCoeffA_div_two_pow_pos_nat`, `evenCoeffA_pos_nat`: integrality and
  positivity of `a_t(ℓ) / 2^{2t}` and `a_t(ℓ)`.
- `Papers.arxiv_2508_06598.oddPolyA_eq_evenPolyB_add_evenPolyA`,
  `oddPolyB_eq_evenPolyB_evenPolyA`, `evenPolyB_succ_eq_oddPolyB_oddPolyA`,
  `evenPolyA_succ_eq_oddPolyB_oddPolyA`: coupled one-step polynomial recurrences linking `A_i, B_i`.
- `Papers.arxiv_2508_06598.evenCoeffC_eq_unified`: unification of the three double-factorial and
  factorial branches of `c_t(ℓ)`.
- `Papers.arxiv_2508_06598.two_mul_evenPolyC_sub_one`: Chebyshev representation
  `2 C_{2ℓ}(X) - 1 = T_{2ℓ+1}(2X + 1)`.
- `Papers.arxiv_2508_06598.even_polynomial_identities`: positivity, integrality, and the identity
  `X + j_{2ℓ}(X) + 1 = X A_{2ℓ}(X)^2 + 1 = (X + 1) B_{2ℓ}(X)^2 = C_{2ℓ}(X)`.
- `Papers.arxiv_2508_06598.evenPoly_unique_of_pos_coeffs`: uniqueness of
  `(A_{2ℓ}, B_{2ℓ}, C_{2ℓ})` with positive coefficients.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 3
  (`\label{eq-even-new}`, lines 596–668) and Section 4 (lines 705–1141):
  `\label{eq-ab-even}` (lines 709–716), Observation 2 (`\label{obs-integer-even}`, lines
  722–743), `c_t` definition (lines 747–782), and Theorem (lines 793–807).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2508_06598

open Polynomial
open scoped BigOperators Nat Polynomial

/-! ### Binomial rewritings, boundary values, and integrality of `a_t(ℓ)` and `b_t(ℓ)` -/

/-- Binomial rewriting `b_t(ℓ) = 2^{2t} C(ℓ + t, 2t)` valid for all `ℓ, t : ℕ`. -/
theorem evenCoeffB_eq_two_pow_mul_choose (ℓ t : ℕ) :
    evenCoeffB ℓ t = (2 : ℚ) ^ (2 * t) * ((ℓ + t).choose (2 * t) : ℚ) := by
  by_cases ht : t ≤ ℓ
  · rw [evenCoeffB_of_le ht]
    have hsub : ℓ + t - 2 * t = ℓ - t := by omega
    have hle : 2 * t ≤ ℓ + t := by omega
    have hch := Nat.choose_eq_factorial_div_factorial hle
    have hdvd : (2 * t)! * (ℓ + t - 2 * t)! ∣ (ℓ + t)! := by
      rw [← mul_comm]
      exact mul_comm ((2 * t)!) _ ▸ Nat.factorial_mul_factorial_dvd_factorial hle
    have hq : (((ℓ + t).choose (2 * t) : ℕ) : ℚ) =
        (((ℓ + t)! : ℚ) / (((2 * t)! : ℚ) * ((ℓ - t)! : ℚ))) := by
      have hne : (((2 * t)! * (ℓ + t - 2 * t)! : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hch, Nat.cast_div hdvd hne, hsub, Nat.cast_mul]
    rw [hq]
  · have hgt : ℓ < t := not_le.mp ht
    rw [evenCoeffB_of_gt hgt, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Symmetric binomial rewriting `b_t(ℓ) = 2^{2t} C(ℓ + t, ℓ - t)` for `t ≤ ℓ`. -/
theorem evenCoeffB_eq_two_pow_mul_choose_sub {ℓ t : ℕ} (ht : t ≤ ℓ) :
    evenCoeffB ℓ t = (2 : ℚ) ^ (2 * t) * ((ℓ + t).choose (ℓ - t) : ℚ) := by
  rw [evenCoeffB_eq_two_pow_mul_choose]
  have hsub : ℓ + t - (ℓ - t) = 2 * t := by omega
  rw [← Nat.choose_symm (by omega : ℓ - t ≤ ℓ + t), hsub]

/-- Binomial rewriting `a_t(ℓ) = 2^{2t} ((2ℓ + 1) / (2t + 1)) C(ℓ + t, 2t)` for `t ≤ ℓ`. -/
theorem evenCoeffA_eq_two_pow_mul_choose_of_le {ℓ t : ℕ} (ht : t ≤ ℓ) :
    evenCoeffA ℓ t =
      (2 : ℚ) ^ (2 * t) * ((2 * ℓ + 1 : ℚ) / (2 * t + 1)) * ((ℓ + t).choose (2 * t) : ℚ) := by
  have hb := evenCoeffB_eq_two_pow_mul_choose ℓ t
  rw [evenCoeffB_of_le ht] at hb
  rw [evenCoeffA_of_le ht]
  have hfac : (((2 * t + 1)! : ℚ)) = (2 * t + 1 : ℚ) * ((2 * t)! : ℚ) := by
    exact_mod_cast Nat.factorial_succ (2 * t)
  have hne1 : ((2 * t)! : ℚ) ≠ 0 := by positivity
  have hne2 : ((ℓ - t)! : ℚ) ≠ 0 := by positivity
  have hne3 : (2 * t + 1 : ℚ) ≠ 0 := by positivity
  rw [hfac]
  calc
    (2 : ℚ) ^ (2 * t) * (((ℓ + t)! : ℚ) / ((2 * t + 1 : ℚ) * ((2 * t)! : ℚ) * ((ℓ - t)! : ℚ))) *
        (2 * ℓ + 1)
      = ((2 : ℚ) ^ (2 * t) * (((ℓ + t)! : ℚ) / (((2 * t)! : ℚ) * ((ℓ - t)! : ℚ)))) *
          ((2 * ℓ + 1 : ℚ) / (2 * t + 1)) := by
        field_simp
    _ = (2 : ℚ) ^ (2 * t) * ((2 * ℓ + 1 : ℚ) / (2 * t + 1)) * ((ℓ + t).choose (2 * t) : ℚ) := by
        rw [hb]; ring

/-- Single-binomial sum identity `a_t(ℓ) = 2^{2t} (C(ℓ + t, 2t + 1) + C(ℓ + t + 1, 2t + 1))`
valid for all `ℓ, t : ℕ`. -/
theorem evenCoeffA_eq_two_pow_mul_add_choose (ℓ t : ℕ) :
    evenCoeffA ℓ t =
      (2 : ℚ) ^ (2 * t) *
        (((ℓ + t).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 1) : ℕ) : ℚ) := by
  by_cases ht : t ≤ ℓ
  · rw [evenCoeffA_eq_two_pow_mul_choose_of_le ht]
    have h1 : (ℓ + t).choose (2 * t) * (ℓ - t) = (ℓ + t).choose (2 * t + 1) * (2 * t + 1) := by
      have hsub : ℓ + t - 2 * t = ℓ - t := by omega
      rw [← hsub]
      exact (Nat.choose_succ_right_eq (ℓ + t) (2 * t)).symm
    have h2 : (ℓ + t + 1) * (ℓ + t).choose (2 * t) =
        (ℓ + t + 1).choose (2 * t + 1) * (2 * t + 1) :=
      Nat.add_one_mul_choose_eq (ℓ + t) (2 * t)
    have hsum : (2 * ℓ + 1) * (ℓ + t).choose (2 * t) =
        ((ℓ + t).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 1)) * (2 * t + 1) := by
      calc
        (2 * ℓ + 1) * (ℓ + t).choose (2 * t)
          = (ℓ + t).choose (2 * t) * (ℓ - t) + (ℓ + t + 1) * (ℓ + t).choose (2 * t) := by
            have : 2 * ℓ + 1 = (ℓ - t) + (ℓ + t + 1) := by omega
            rw [this, add_mul, mul_comm ((ℓ - t))]
        _ = ((ℓ + t).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 1)) * (2 * t + 1) := by
            rw [h1, h2, add_mul]
    have hsumQ : (2 * (ℓ : ℚ) + 1) * ((ℓ + t).choose (2 * t) : ℚ) =
        (((ℓ + t).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 1) : ℕ) : ℚ) *
          (2 * t + 1 : ℚ) := by
      exact_mod_cast hsum
    have hne : (2 * (t : ℚ) + 1) ≠ 0 := by positivity
    have hdiv : ((2 * (ℓ : ℚ) + 1) / (2 * t + 1)) * ((ℓ + t).choose (2 * t) : ℚ) =
        (((ℓ + t).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 1) : ℕ) : ℚ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hne, hsumQ]
    rw [mul_assoc, hdiv]
  · have hgt : ℓ < t := not_le.mp ht
    rw [evenCoeffA_of_gt hgt, Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega), add_zero, Nat.cast_zero, mul_zero]

/-- Constant term `a_0(ℓ) = 2ℓ + 1`. -/
@[simp]
theorem evenCoeffA_zero (ℓ : ℕ) : evenCoeffA ℓ 0 = 2 * ℓ + 1 := by
  rw [evenCoeffA_eq_two_pow_mul_add_choose]
  simp [Nat.choose_one_right]
  ring

/-- Constant term `b_0(ℓ) = 1`. -/
@[simp]
theorem evenCoeffB_zero (ℓ : ℕ) : evenCoeffB ℓ 0 = 1 := by
  rw [evenCoeffB_eq_two_pow_mul_choose]
  simp

/-- Leading coefficient `a_ℓ(ℓ) = 2^{2ℓ}`. -/
@[simp]
theorem evenCoeffA_self (ℓ : ℕ) : evenCoeffA ℓ ℓ = (2 : ℚ) ^ (2 * ℓ) := by
  rw [evenCoeffA_eq_two_pow_mul_add_choose]
  have h0 : (ℓ + ℓ).choose (2 * ℓ + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h1 : (ℓ + ℓ + 1).choose (2 * ℓ + 1) = 1 := by
    have : ℓ + ℓ + 1 = 2 * ℓ + 1 := by omega
    rw [this, Nat.choose_self]
  simp [h0, h1]

/-- Leading coefficient `b_ℓ(ℓ) = 2^{2ℓ}`. -/
@[simp]
theorem evenCoeffB_self (ℓ : ℕ) : evenCoeffB ℓ ℓ = (2 : ℚ) ^ (2 * ℓ) := by
  rw [evenCoeffB_eq_two_pow_mul_choose]
  have : ℓ + ℓ = 2 * ℓ := by omega
  simp [this]

/-- For every `t ≤ ℓ`, `a_t(ℓ) / 2^{2t}` is a strictly positive integer. -/
theorem evenCoeffA_div_two_pow_pos_nat {ℓ t : ℕ} (ht : t ≤ ℓ) :
    ∃ m : ℕ, 0 < m ∧ evenCoeffA ℓ t = (2 : ℚ) ^ (2 * t) * m := by
  refine ⟨(ℓ + t).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 1), ?_,
    evenCoeffA_eq_two_pow_mul_add_choose ℓ t⟩
  have hpos : 0 < (ℓ + t + 1).choose (2 * t + 1) := Nat.choose_pos (by omega)
  omega

/-- Every coefficient `a_t(ℓ)` (`t ≤ ℓ`) is a strictly positive integer. -/
theorem evenCoeffA_pos_nat {ℓ t : ℕ} (ht : t ≤ ℓ) :
    ∃ n : ℕ, 0 < n ∧ evenCoeffA ℓ t = n := by
  obtain ⟨m, hm, h⟩ := evenCoeffA_div_two_pow_pos_nat ht
  refine ⟨2 ^ (2 * t) * m, by positivity, ?_⟩
  rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Every coefficient `b_t(ℓ)` (`t ≤ ℓ`) is a strictly positive integer. -/
theorem evenCoeffB_pos_nat {ℓ t : ℕ} (ht : t ≤ ℓ) :
    ∃ n : ℕ, 0 < n ∧ evenCoeffB ℓ t = n := by
  refine ⟨2 ^ (2 * t) * (ℓ + t).choose (2 * t), ?_, ?_⟩
  · have hpos : 0 < (ℓ + t).choose (2 * t) := Nat.choose_pos (by omega)
    positivity
  · rw [evenCoeffB_eq_two_pow_mul_choose, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

lemma evenCoeffA_pos {ℓ t : ℕ} (ht : t ≤ ℓ) : 0 < evenCoeffA ℓ t := by
  obtain ⟨n, hn, h⟩ := evenCoeffA_pos_nat ht
  rw [h]; exact_mod_cast hn

lemma evenCoeffB_pos {ℓ t : ℕ} (ht : t ≤ ℓ) : 0 < evenCoeffB ℓ t := by
  obtain ⟨n, hn, h⟩ := evenCoeffB_pos_nat ht
  rw [h]; exact_mod_cast hn

lemma evenCoeffA_nonneg (ℓ t : ℕ) : 0 ≤ evenCoeffA ℓ t := by
  rw [evenCoeffA_eq_two_pow_mul_add_choose]; positivity

lemma evenCoeffB_nonneg (ℓ t : ℕ) : 0 ≤ evenCoeffB ℓ t := by
  rw [evenCoeffB_eq_two_pow_mul_choose]; positivity

/-- The polynomial `A_{2ℓ}(X)` has degree `ℓ`. -/
@[simp]
theorem natDegree_evenPolyA (ℓ : ℕ) : (evenPolyA ℓ).natDegree = ℓ := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_evenPolyA, evenCoeffA_of_gt hn]
  · rw [coeff_evenPolyA, evenCoeffA_self]; positivity

/-- The polynomial `B_{2ℓ}(X)` has degree `ℓ`. -/
@[simp]
theorem natDegree_evenPolyB (ℓ : ℕ) : (evenPolyB ℓ).natDegree = ℓ := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_evenPolyB, evenCoeffB_of_gt hn]
  · rw [coeff_evenPolyB, evenCoeffB_self]; positivity

/-- The leading coefficient of `A_{2ℓ}(X)` is `2^{2ℓ}`. -/
@[simp]
theorem leadingCoeff_evenPolyA (ℓ : ℕ) : (evenPolyA ℓ).leadingCoeff = (2 : ℚ) ^ (2 * ℓ) := by
  rw [Polynomial.leadingCoeff, natDegree_evenPolyA, coeff_evenPolyA, evenCoeffA_self]

/-- The leading coefficient of `B_{2ℓ}(X)` is `2^{2ℓ}`. -/
@[simp]
theorem leadingCoeff_evenPolyB (ℓ : ℕ) : (evenPolyB ℓ).leadingCoeff = (2 : ℚ) ^ (2 * ℓ) := by
  rw [Polynomial.leadingCoeff, natDegree_evenPolyB, coeff_evenPolyB, evenCoeffB_self]

/-! ### Coupled one-step polynomial recurrences and `X A^2 + 1 = (X + 1) B^2` -/

/-- Binomial rewriting `a_t(ℓ) = 2^{2t+1} C(ℓ + t + 1, 2t + 1)` for odd `i = 2ℓ + 1`, valid for all
`ℓ, t : ℕ`. -/
theorem oddCoeffA_eq_two_pow_mul_choose (ℓ t : ℕ) :
    oddCoeffA ℓ t = (2 : ℚ) ^ (2 * t + 1) * ((ℓ + t + 1).choose (2 * t + 1) : ℚ) := by
  by_cases ht : t ≤ ℓ
  · rw [oddCoeffA_of_le ht]
    have hle : 2 * t + 1 ≤ ℓ + t + 1 := by omega
    have hsub : ℓ + t + 1 - (2 * t + 1) = ℓ - t := by omega
    have hch := Nat.choose_eq_factorial_div_factorial hle
    have hdvd : (2 * t + 1)! * (ℓ + t + 1 - (2 * t + 1))! ∣ (ℓ + t + 1)! :=
      Nat.factorial_mul_factorial_dvd_factorial hle
    have hq : (((ℓ + t + 1).choose (2 * t + 1) : ℕ) : ℚ) =
        (((ℓ + t + 1)! : ℚ) / (((2 * t + 1)! : ℚ) * ((ℓ - t)! : ℚ))) := by
      have hne : (((2 * t + 1)! * (ℓ + t + 1 - (2 * t + 1))! : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hch, Nat.cast_div hdvd hne, hsub, Nat.cast_mul]
    rw [hq]
  · have hgt : ℓ < t := not_le.mp ht
    rw [oddCoeffA_of_gt hgt, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Single-binomial sum identity `b_{t+1}(ℓ) = 2^{2t+1} (C(ℓ+t+1, 2t+2) + C(ℓ+t+2, 2t+2))` for odd
`i = 2ℓ + 1`, valid for all `ℓ, t : ℕ`. -/
theorem oddCoeffB_succ_eq_two_pow_mul_add_choose (ℓ t : ℕ) :
    oddCoeffB ℓ (t + 1) =
      (2 : ℚ) ^ (2 * t + 1) *
        (((ℓ + t + 1).choose (2 * t + 2) + (ℓ + t + 2).choose (2 * t + 2) : ℕ) : ℚ) := by
  by_cases ht : t ≤ ℓ
  · rw [oddCoeffB_of_pos_le (Nat.succ_ne_zero t) (by omega)]
    have hle : 2 * t + 1 ≤ ℓ + t + 1 := by omega
    have hsub : ℓ + t + 1 - (2 * t + 1) = ℓ - t := by omega
    have hdvd : (2 * t + 1)! * (ℓ + t + 1 - (2 * t + 1))! ∣ (ℓ + t + 1)! :=
      Nat.factorial_mul_factorial_dvd_factorial hle
    have hch : (((ℓ + t + 1).choose (2 * t + 1) : ℕ) : ℚ) =
        (((ℓ + t + 1)! : ℚ) / (((2 * t + 1)! : ℚ) * ((ℓ - t)! : ℚ))) := by
      have hne : (((2 * t + 1)! * (ℓ + t + 1 - (2 * t + 1))! : ℕ) : ℚ) ≠ 0 := by positivity
      rw [Nat.choose_eq_factorial_div_factorial hle, Nat.cast_div hdvd hne, hsub, Nat.cast_mul]
    have h1 : (ℓ + t + 1).choose (2 * t + 1) * (ℓ - t) =
        (ℓ + t + 1).choose (2 * t + 2) * (2 * t + 2) := by
      rw [← hsub]
      exact (Nat.choose_succ_right_eq (ℓ + t + 1) (2 * t + 1)).symm
    have h2 : (ℓ + t + 2) * (ℓ + t + 1).choose (2 * t + 1) =
        (ℓ + t + 2).choose (2 * t + 2) * (2 * t + 2) :=
      Nat.add_one_mul_choose_eq (ℓ + t + 1) (2 * t + 1)
    have hsum : 2 * (ℓ + 1) * (ℓ + t + 1).choose (2 * t + 1) =
        ((ℓ + t + 1).choose (2 * t + 2) + (ℓ + t + 2).choose (2 * t + 2)) * (2 * (t + 1)) := by
      calc
        2 * (ℓ + 1) * (ℓ + t + 1).choose (2 * t + 1)
          = (ℓ + t + 1).choose (2 * t + 1) * (ℓ - t) +
              (ℓ + t + 2) * (ℓ + t + 1).choose (2 * t + 1) := by
            have : 2 * (ℓ + 1) = (ℓ - t) + (ℓ + t + 2) := by omega
            rw [this, add_mul, mul_comm (ℓ - t)]
        _ = ((ℓ + t + 1).choose (2 * t + 2) + (ℓ + t + 2).choose (2 * t + 2)) *
              (2 * (t + 1)) := by
            rw [h1, h2, ← add_mul]; ring
    have hsumQ : 2 * ((ℓ : ℚ) + 1) * ((ℓ + t + 1).choose (2 * t + 1) : ℚ) =
        (((ℓ + t + 1).choose (2 * t + 2) + (ℓ + t + 2).choose (2 * t + 2) : ℕ) : ℚ) *
          (2 * ((t : ℚ) + 1)) := by
      exact_mod_cast hsum
    have hexp : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
    have hsub2 : ℓ + 1 - (t + 1) = ℓ - t := by omega
    have hlt1 : ℓ + (t + 1) = ℓ + t + 1 := by omega
    rw [hexp, hsub2, hlt1, ← hch]
    have hne : ((t : ℚ) + 1) ≠ 0 := by positivity
    have hdiv : ((ℓ + t + 1).choose (2 * t + 1) : ℚ) * (((ℓ : ℚ) + 1) / ((t + 1 : ℕ) : ℚ)) =
        (((ℓ + t + 1).choose (2 * t + 2) + (ℓ + t + 2).choose (2 * t + 2) : ℕ) : ℚ) := by
      push_cast at hsumQ ⊢
      rw [← mul_div_assoc, div_eq_iff hne]
      linarith
    rw [mul_assoc, hdiv]
  · have hgt : ℓ + 1 < t + 1 := by omega
    rw [oddCoeffB_of_gt hgt, Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega), add_zero, Nat.cast_zero, mul_zero]

/-- Coupled step `A_{2ℓ+1}(X) = B_{2ℓ}(X) + A_{2ℓ}(X)`. -/
theorem oddPolyA_eq_evenPolyB_add_evenPolyA (ℓ : ℕ) :
    oddPolyA ℓ = evenPolyB ℓ + evenPolyA ℓ := by
  ext t
  rw [Polynomial.coeff_add, coeff_oddPolyA, coeff_evenPolyB, coeff_evenPolyA,
    oddCoeffA_eq_two_pow_mul_choose, evenCoeffB_eq_two_pow_mul_choose,
    evenCoeffA_eq_two_pow_mul_add_choose]
  have hpas : (ℓ + t).choose (2 * t) + (ℓ + t).choose (2 * t + 1) =
      (ℓ + t + 1).choose (2 * t + 1) := Nat.choose_succ_succ (ℓ + t) (2 * t)
  have hpasQ : ((ℓ + t).choose (2 * t) : ℚ) + ((ℓ + t).choose (2 * t + 1) : ℚ) =
      ((ℓ + t + 1).choose (2 * t + 1) : ℚ) := by exact_mod_cast hpas
  push_cast
  rw [← hpasQ]
  ring

/-- Coupled step `B_{2ℓ+1}(X) = (X + 1) B_{2ℓ}(X) + X A_{2ℓ}(X)`. -/
theorem oddPolyB_eq_evenPolyB_evenPolyA (ℓ : ℕ) :
    oddPolyB ℓ = (X + 1) * evenPolyB ℓ + X * evenPolyA ℓ := by
  ext t
  rcases t with _ | t
  · simp [add_mul]
  · have hcoeff : ((X + 1) * evenPolyB ℓ + X * evenPolyA ℓ).coeff (t + 1) =
        evenCoeffB ℓ (t + 1) + (evenCoeffB ℓ t + evenCoeffA ℓ t) := by
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, coeff_evenPolyB, coeff_evenPolyB,
        coeff_evenPolyA]
      ring
    have hA : evenCoeffB ℓ t + evenCoeffA ℓ t = oddCoeffA ℓ t := by
      have := congr_arg (fun p ↦ p.coeff t) (oddPolyA_eq_evenPolyB_add_evenPolyA ℓ)
      simpa using this.symm
    rw [coeff_oddPolyB, hcoeff, hA, oddCoeffB_succ_eq_two_pow_mul_add_choose,
      evenCoeffB_eq_two_pow_mul_choose, oddCoeffA_eq_two_pow_mul_choose]
    have hpas : (ℓ + t + 1).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 2) =
        (ℓ + t + 2).choose (2 * t + 2) := Nat.choose_succ_succ (ℓ + t + 1) (2 * t + 1)
    have hpasQ : ((ℓ + t + 1).choose (2 * t + 1) : ℚ) + ((ℓ + t + 1).choose (2 * t + 2) : ℚ) =
        ((ℓ + t + 2).choose (2 * t + 2) : ℚ) := by exact_mod_cast hpas
    have h1 : ℓ + (t + 1) = ℓ + t + 1 := by omega
    have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h1, h2]
    push_cast
    rw [← hpasQ]
    ring

/-- Coupled step `B_{2(ℓ+1)}(X) = B_{2ℓ+1}(X) + X A_{2ℓ+1}(X)`. -/
theorem evenPolyB_succ_eq_oddPolyB_oddPolyA (ℓ : ℕ) :
    evenPolyB (ℓ + 1) = oddPolyB ℓ + X * oddPolyA ℓ := by
  ext t
  rcases t with _ | t
  · simp
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_evenPolyB, coeff_oddPolyB,
      coeff_oddPolyA, evenCoeffB_eq_two_pow_mul_choose, oddCoeffB_succ_eq_two_pow_mul_add_choose,
      oddCoeffA_eq_two_pow_mul_choose]
    have hpas : (ℓ + t + 1).choose (2 * t + 1) + (ℓ + t + 1).choose (2 * t + 2) =
        (ℓ + t + 2).choose (2 * t + 2) := Nat.choose_succ_succ (ℓ + t + 1) (2 * t + 1)
    have hpasQ : ((ℓ + t + 1).choose (2 * t + 1) : ℚ) + ((ℓ + t + 1).choose (2 * t + 2) : ℚ) =
        ((ℓ + t + 2).choose (2 * t + 2) : ℚ) := by exact_mod_cast hpas
    have h1 : ℓ + 1 + (t + 1) = ℓ + t + 2 := by omega
    have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h1, h2]
    push_cast
    rw [← hpasQ]
    ring

/-- Coupled step `A_{2(ℓ+1)}(X) = B_{2ℓ+1}(X) + (X + 1) A_{2ℓ+1}(X)`. -/
theorem evenPolyA_succ_eq_oddPolyB_oddPolyA (ℓ : ℕ) :
    evenPolyA (ℓ + 1) = oddPolyB ℓ + (X + 1) * oddPolyA ℓ := by
  have hB := evenPolyB_succ_eq_oddPolyB_oddPolyA ℓ
  have hsplit : oddPolyB ℓ + (X + 1) * oddPolyA ℓ = evenPolyB (ℓ + 1) + oddPolyA ℓ := by
    linear_combination -hB
  rw [hsplit]
  ext t
  rw [Polynomial.coeff_add, coeff_evenPolyA, coeff_evenPolyB, coeff_oddPolyA,
    evenCoeffA_eq_two_pow_mul_add_choose, evenCoeffB_eq_two_pow_mul_choose,
    oddCoeffA_eq_two_pow_mul_choose]
  have hpas : (ℓ + 1 + t).choose (2 * t) + (ℓ + 1 + t).choose (2 * t + 1) =
      (ℓ + 1 + t + 1).choose (2 * t + 1) := Nat.choose_succ_succ (ℓ + 1 + t) (2 * t)
  have h1 : ℓ + 1 + t = ℓ + t + 1 := by omega
  have h2 : ℓ + t + 1 + 1 = ℓ + t + 2 := by omega
  rw [h1, h2] at hpas ⊢
  have hpasQ : ((ℓ + t + 1).choose (2 * t) : ℚ) + ((ℓ + t + 1).choose (2 * t + 1) : ℚ) =
      ((ℓ + t + 2).choose (2 * t + 1) : ℚ) := by exact_mod_cast hpas
  push_cast
  rw [← hpasQ]
  ring

private lemma even_and_odd_sq_identity (ℓ : ℕ) :
    (X * (evenPolyA ℓ) ^ 2 + 1 = (X + 1) * (evenPolyB ℓ) ^ 2) ∧
      (X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 = (oddPolyB ℓ) ^ 2) := by
  induction ℓ with
  | zero =>
    have hA0 : evenPolyA 0 = 1 := by
      ext t; rcases t with _ | t
      · simp
      · simp [Polynomial.coeff_one]
    have hB0 : evenPolyB 0 = 1 := by
      ext t; rcases t with _ | t
      · simp
      · simp [Polynomial.coeff_one]
    have hev : X * (evenPolyA 0) ^ 2 + 1 = (X + 1) * (evenPolyB 0) ^ 2 := by
      rw [hA0, hB0]; ring
    refine ⟨hev, ?_⟩
    rw [oddPolyA_eq_evenPolyB_add_evenPolyA 0, oddPolyB_eq_evenPolyB_evenPolyA 0]
    linear_combination hev
  | succ ℓ ih =>
    have hev : X * (evenPolyA (ℓ + 1)) ^ 2 + 1 = (X + 1) * (evenPolyB (ℓ + 1)) ^ 2 := by
      rw [evenPolyA_succ_eq_oddPolyB_oddPolyA ℓ, evenPolyB_succ_eq_oddPolyB_oddPolyA ℓ]
      linear_combination ih.2
    refine ⟨hev, ?_⟩
    rw [oddPolyA_eq_evenPolyB_add_evenPolyA (ℓ + 1), oddPolyB_eq_evenPolyB_evenPolyA (ℓ + 1)]
    linear_combination hev

/-- Core polynomial identity `X A_{2ℓ}(X)^2 + 1 = (X + 1) B_{2ℓ}(X)^2`. -/
theorem evenPolyA_sq_identity (ℓ : ℕ) :
    X * (evenPolyA ℓ) ^ 2 + 1 = (X + 1) * (evenPolyB ℓ) ^ 2 :=
  (even_and_odd_sq_identity ℓ).1

/-- Core polynomial identity `X(X + 1) A_{2ℓ+1}(X)^2 + 1 = B_{2ℓ+1}(X)^2`. -/
theorem oddPolyA_sq_identity (ℓ : ℕ) :
    X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 = (oddPolyB ℓ) ^ 2 :=
  (even_and_odd_sq_identity ℓ).2

/-! ### Shifted Chebyshev differential equation, uniqueness, and double-factorial unification -/

private lemma coeff_X_sq_mul_succ (q : ℚ[X]) (s : ℕ) :
    (X ^ 2 * derivative (derivative q)).coeff (s + 1) =
      q.coeff (s + 1) * (s + 1 : ℚ) * (s : ℚ) := by
  have hmul : X ^ 2 * derivative (derivative q) = derivative (derivative q) * X * X := by ring
  rw [hmul]
  rcases s with _ | r
  · simp
  · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    push_cast; ring

/-- Any polynomial `P : ℚ[X]` satisfying `P(0) = 1` and the shifted Chebyshev differential equation
`2 X (X + 1) P'' + (2 X + 1) P' = m^2 (2 P - 1)` satisfies the one-step coefficient recurrence
`P.coeff 1 = m^2` and `(t + 1)(2t + 1) P.coeff (t + 1) = 2 (m^2 - t^2) P.coeff t` for `t ≥ 1`. -/
theorem coeff_recurrence_of_shifted_chebyshev_ode {m : ℕ} {P : ℚ[X]} (h0 : P.coeff 0 = 1)
    (hode : 2 * X * (X + 1) * derivative (derivative P) + (2 * X + 1) * derivative P =
      (m : ℚ[X]) ^ 2 * (2 * P - 1)) :
    P.coeff 1 = (m : ℚ) ^ 2 ∧
      ∀ t : ℕ, 1 ≤ t →
        ((t + 1 : ℚ) * (2 * t + 1)) * P.coeff (t + 1) =
          2 * ((m : ℚ) ^ 2 - (t : ℚ) ^ 2) * P.coeff t := by
  constructor
  · have hev := congr_arg (Polynomial.eval 0) hode
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_natCast] at hev
    have hp0 : P.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, h0]
    have hdp0 : (derivative P).eval 0 = P.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [hp0, hdp0] at hev
    linarith
  · intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hc := congr_arg (fun q : ℚ[X] ↦ q.coeff (s + 1)) hode
    have hlhs : (2 * X * (X + 1) * derivative (derivative P) + (2 * X + 1) * derivative P).coeff
          (s + 1) =
        2 * (X ^ 2 * derivative (derivative P)).coeff (s + 1) +
          2 * (derivative (derivative P) * X).coeff (s + 1) +
          2 * (derivative P * X).coeff (s + 1) + (derivative P).coeff (s + 1) := by
      have hrew : 2 * X * (X + 1) * derivative (derivative P) + (2 * X + 1) * derivative P =
          C 2 * (X ^ 2 * derivative (derivative P)) + C 2 * (derivative (derivative P) * X) +
            C 2 * (derivative P * X) + derivative P := by
        simp only [map_ofNat]; ring
      rw [hrew]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [hlhs, coeff_X_sq_mul_succ, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hc
    have hrhs : ((m : ℚ[X]) ^ 2 * (2 * P - 1)).coeff (s + 1) =
        2 * (m : ℚ) ^ 2 * P.coeff (s + 1) := by
      have hrew : (m : ℚ[X]) ^ 2 * (2 * P - 1) = C (2 * (m : ℚ) ^ 2) * P - C ((m : ℚ) ^ 2) := by
        simp only [map_mul, map_pow, map_natCast, map_ofNat]; ring
      rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_succ, sub_zero]
    rw [hrhs] at hc
    push_cast at hc ⊢
    linarith

private lemma chebyshev_shifted_satisfies_ode (m : ℕ) :
    let P : ℚ[X] := C (1 / 2 : ℚ) * (1 + (Polynomial.Chebyshev.T ℚ m).comp (2 * X + 1))
    P.coeff 0 = 1 ∧
      2 * X * (X + 1) * derivative (derivative P) + (2 * X + 1) * derivative P =
        (m : ℚ[X]) ^ 2 * (2 * P - 1) := by
  intro P
  have h0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [P, Polynomial.eval_comp, Polynomial.Chebyshev.T_eval_one]
    norm_num
  refine ⟨h0, ?_⟩
  set Tm : ℚ[X] := Polynomial.Chebyshev.T ℚ m
  have hT := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℚ) m
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at hT
  have hcomp := congr_arg (fun q : ℚ[X] ↦ q.comp (2 * X + 1)) hT
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.natCast_comp, Int.cast_natCast] at hcomp
  have hd1 : derivative (Tm.comp (2 * X + 1)) = 2 * (derivative Tm).comp (2 * X + 1) := by
    rw [Polynomial.derivative_comp]
    simp [mul_comm]
  have hd2 : derivative (derivative (Tm.comp (2 * X + 1))) =
      4 * (derivative (derivative Tm)).comp (2 * X + 1) := by
    have hC2 : (2 : ℚ[X]) = C 2 := (map_ofNat C 2).symm
    rw [hd1, hC2, Polynomial.derivative_C_mul, Polynomial.derivative_comp]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_X, Polynomial.derivative_one, zero_mul, mul_one, add_zero, zero_add,
      map_ofNat]
    ring
  have hP1 : derivative P = C (1 / 2 : ℚ) * derivative (Tm.comp (2 * X + 1)) := by
    dsimp only [P]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_one, zero_add]
  have hP2 : derivative (derivative P) =
      C (1 / 2 : ℚ) * derivative (derivative (Tm.comp (2 * X + 1))) := by
    rw [hP1, Polynomial.derivative_C_mul]
  have h2P : 2 * P - 1 = Tm.comp (2 * X + 1) := by
    have hc : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    calc
      2 * P - 1 = (2 * C (1 / 2 : ℚ)) * (1 + Tm.comp (2 * X + 1)) - 1 := by ring
      _ = Tm.comp (2 * X + 1) := by rw [hc]; ring
  rw [hP2, hP1, hd2, hd1, h2P]
  have hc2 : C (1 / 2 : ℚ) * 2 = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hc4 : C (1 / 2 : ℚ) * 4 = 2 := by
    rw [← map_ofNat C 4, ← map_mul, ← map_ofNat C 2]
    congr 1; norm_num
  have h1 : C (1 / 2 : ℚ) * (4 * (derivative (derivative Tm)).comp (2 * X + 1)) =
      2 * (derivative (derivative Tm)).comp (2 * X + 1) := by
    rw [← mul_assoc, hc4]
  have h2 : C (1 / 2 : ℚ) * (2 * (derivative Tm).comp (2 * X + 1)) =
      (derivative Tm).comp (2 * X + 1) := by
    rw [← mul_assoc, hc2, one_mul]
  rw [h1, h2]
  linear_combination -hcomp

/-- Any polynomial `P : ℚ[X]` satisfying `P(0) = 1` and the shifted Chebyshev ODE satisfies
`2 P - 1 = T_m(2X + 1)` and has closed-form factorial coefficients for `1 ≤ t ≤ m` (and `0` above
`m`). -/
theorem eq_chebyshev_and_coeff_of_shifted_ode {m : ℕ} (hm : 1 ≤ m) {P : ℚ[X]}
    (h0 : P.coeff 0 = 1)
    (hode : 2 * X * (X + 1) * derivative (derivative P) + (2 * X + 1) * derivative P =
      (m : ℚ[X]) ^ 2 * (2 * P - 1)) :
    (2 * P - 1 = (Polynomial.Chebyshev.T ℚ m).comp (2 * X + 1)) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ m →
        P.coeff t =
          (2 : ℚ) ^ (2 * t - 1) *
            (((m + t - 1)! : ℚ) / (((2 * t)! : ℚ) * ((m - t)! : ℚ))) * m) ∧
      (∀ t : ℕ, m < t → P.coeff t = 0) := by
  obtain ⟨hP1, hPrec⟩ := coeff_recurrence_of_shifted_chebyshev_ode h0 hode
  let Q : ℚ[X] := C (1 / 2 : ℚ) * (1 + (Polynomial.Chebyshev.T ℚ m).comp (2 * X + 1))
  obtain ⟨hQ0, hQode⟩ := chebyshev_shifted_satisfies_ode m
  obtain ⟨hQ1, hQrec⟩ := coeff_recurrence_of_shifted_chebyshev_ode hQ0 hQode
  have hPQ : P = Q := by
    ext t
    induction t with
    | zero => rw [h0, hQ0]
    | succ t ih =>
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [hP1, hQ1]
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have hp := hPrec t ht1
        have hq := hQrec t ht1
        rw [ih] at hp
        have hne : ((t + 1 : ℚ) * (2 * t + 1)) ≠ 0 := by positivity
        exact mul_left_cancel₀ hne (hp.trans hq.symm)
  have hcheb : 2 * P - 1 = (Polynomial.Chebyshev.T ℚ m).comp (2 * X + 1) := by
    rw [hPQ]
    have hc : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    calc
      2 * Q - 1 =
          (2 * C (1 / 2 : ℚ)) * (1 + (Polynomial.Chebyshev.T ℚ m).comp (2 * X + 1)) - 1 := by
        ring
      _ = (Polynomial.Chebyshev.T ℚ m).comp (2 * X + 1) := by rw [hc]; ring
  have hclosed : ∀ t : ℕ, 1 ≤ t → t ≤ m →
      P.coeff t =
        (2 : ℚ) ^ (2 * t - 1) *
          (((m + t - 1)! : ℚ) / (((2 * t)! : ℚ) * ((m - t)! : ℚ))) * m := by
    intro t ht1 htm
    induction t with
    | zero => omega
    | succ s ih =>
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [hP1]
        have hm1 : m + 1 - 1 = m := by omega
        have hfac : (m ! : ℚ) = (m : ℚ) * ((m - 1)! : ℚ) := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          simpa using congr_arg (Nat.cast (R := ℚ)) (Nat.factorial_succ r)
        have hf2 : ((2 * 1)! : ℚ) = 2 := by norm_num [Nat.factorial]
        rw [hm1, hfac, hf2]
        have hne : ((m - 1)! : ℚ) ≠ 0 := by positivity
        field_simp
        ring
      · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hsrec := hPrec s hs1
        rw [ih hs1 (by omega)] at hsrec
        have h2s2 : ((2 * (s + 1))! : ℚ) =
            2 * (s + 1 : ℚ) * (2 * s + 1) * ((2 * s)! : ℚ) := by
          have : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
          rw [this, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hnum : ((m + (s + 1) - 1)! : ℚ) = (m + s : ℚ) * ((m + s - 1)! : ℚ) := by
          have h1 : m + (s + 1) - 1 = (m + s - 1) + 1 := by omega
          have h2 : (m + s - 1) + 1 = m + s := by omega
          rw [h1, Nat.factorial_succ, h2]
          push_cast; rfl
        have hden : ((m - s)! : ℚ) = (m - s : ℚ) * ((m - (s + 1))! : ℚ) := by
          have h1 : m - s = (m - (s + 1)) + 1 := by omega
          rw [h1, Nat.factorial_succ, Nat.cast_mul]
          have h2 : ((m - (s + 1) + 1 : ℕ) : ℚ) = (m : ℚ) - s := by
            rw [← h1, Nat.cast_sub (by omega)]
          rw [h2]
        have hexp : (2 : ℚ) ^ (2 * (s + 1) - 1) = 4 * (2 : ℚ) ^ (2 * s - 1) := by
          have : 2 * (s + 1) - 1 = (2 * s - 1) + 2 := by omega
          rw [this, pow_add]; ring
        have hne_lhs : ((s + 1 : ℚ) * (2 * s + 1)) ≠ 0 := by positivity
        have hne1 : ((2 * s)! : ℚ) ≠ 0 := by positivity
        have hne2 : ((m - (s + 1))! : ℚ) ≠ 0 := by positivity
        have hne3 : (m : ℚ) - s ≠ 0 := by
          have hlt : (s : ℚ) < m := by exact_mod_cast htm
          linarith
        apply mul_left_cancel₀ hne_lhs
        rw [hsrec, hexp, hnum, h2s2, hden]
        field_simp
        ring
  have hzero : ∀ t : ℕ, m < t → P.coeff t = 0 := by
    intro t hmt
    obtain ⟨d, rfl⟩ : ∃ d, t = m + 1 + d := ⟨t - (m + 1), by omega⟩
    induction d with
    | zero =>
      have h := hPrec m hm
      have hne : ((m + 1 : ℚ) * (2 * m + 1)) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      rw [mul_zero, add_zero, h]
      ring
    | succ d ih =>
      have h := hPrec (m + 1 + d) (by omega)
      rw [ih (by omega), mul_zero, show m + 1 + d + 1 = m + 1 + (d + 1) by omega] at h
      have hne : (((m + 1 + d : ℕ) + 1 : ℚ) * (2 * (m + 1 + d : ℕ) + 1)) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (h.trans (mul_zero _).symm)
  exact ⟨hcheb, hclosed, hzero⟩

/-- Differentiating `X(X + 1) (P')^2 = m^2 P (P - 1)` when `P' ≠ 0` yields the linear second-order
shifted Chebyshev differential equation. -/
theorem shifted_ode_of_first_order_sq {m : ℕ} {P : ℚ[X]} (hd : derivative P ≠ 0)
    (hsq : X * (X + 1) * (derivative P) ^ 2 = (m : ℚ[X]) ^ 2 * P * (P - 1)) :
    2 * X * (X + 1) * derivative (derivative P) + (2 * X + 1) * derivative P =
      (m : ℚ[X]) ^ 2 * (2 * P - 1) := by
  have hd_eq := congr_arg derivative hsq
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
    Polynomial.derivative_natCast, C_eq_natCast] at hd_eq
  norm_num at hd_eq
  apply mul_left_cancel₀ hd
  linear_combination hd_eq

/-- Unification of the three double-factorial and factorial branches of `c_t(ℓ)` for all
`1 ≤ t ≤ 2ℓ + 1`. -/
theorem evenCoeffC_eq_unified {ℓ t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * ℓ + 1) :
    evenCoeffC ℓ t =
      (2 : ℚ) ^ (2 * t - 1) *
        (((2 * ℓ + t)! : ℚ) / (((2 * t)! : ℚ) * ((2 * ℓ + 1 - t)! : ℚ))) * (2 * ℓ + 1) := by
  by_cases htℓ : t ≤ ℓ
  · rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [evenCoeffC_even_le (by omega) htℓ (Even.add_self s)]
      have hs1 : 1 ≤ s := by omega
      have hdiv : (s + s) / 2 = s := by omega
      have hnum_nat : (2 * ℓ + (s + s))! =
          2 ^ (ℓ + s) * (ℓ + s)! * (2 * ℓ + (s + s - 1))‼ := by
        have h1 : 2 * ℓ + (s + s) = (2 * ℓ + (s + s - 1)) + 1 := by omega
        have h2 : (2 * ℓ + (s + s - 1)) + 1 = 2 * (ℓ + s) := by omega
        rw [h1, Nat.factorial_eq_mul_doubleFactorial, h2, Nat.doubleFactorial_two_mul]
      have hden_nat : (2 * ℓ + 1 - (s + s))! =
          (2 * ℓ - (s + s - 1))‼ * (2 ^ (ℓ - s) * (ℓ - s)!) := by
        have h1 : 2 * ℓ + 1 - (s + s) = 2 * (ℓ - s) + 1 := by omega
        have h2 : 2 * (ℓ - s) + 1 = 2 * ℓ - (s + s - 1) := by omega
        rw [h1, Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul, h2]
      have hnum : (((2 * ℓ + (s + s))! : ℚ)) =
          (2 : ℚ) ^ (ℓ + s) * ((ℓ + s)! : ℚ) * ((2 * ℓ + (s + s - 1))‼ : ℚ) := by
        exact_mod_cast hnum_nat
      have hden : (((2 * ℓ + 1 - (s + s))! : ℚ)) =
          ((2 * ℓ - (s + s - 1))‼ : ℚ) * ((2 : ℚ) ^ (ℓ - s) * ((ℓ - s)! : ℚ)) := by
        exact_mod_cast hden_nat
      have hne4 : (2 : ℚ) ^ (ℓ - s) ≠ 0 := by positivity
      have hexp : (2 : ℚ) ^ (3 * (s + s) - 1) =
          (2 : ℚ) ^ (2 * (s + s) - 1) * (2 : ℚ) ^ (ℓ + s) / (2 : ℚ) ^ (ℓ - s) := by
        refine eq_div_of_mul_eq hne4 ?_
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hdiv, hnum, hden, hexp]
      have hne1 : ((2 * (s + s))! : ℚ) ≠ 0 := by positivity
      have hne2 : ((ℓ - s)! : ℚ) ≠ 0 := by positivity
      have hne3 : ((2 * ℓ - (s + s - 1))‼ : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      field_simp
    · rw [evenCoeffC_odd_le htℓ ⟨s, rfl⟩]
      have hdiv : (2 * s + 1 - 1) / 2 = s := by omega
      have hnum_nat : (2 * ℓ + (2 * s + 1))! =
          (2 * ℓ + (2 * s + 1))‼ * (2 ^ (ℓ + s) * (ℓ + s)!) := by
        have h1 : 2 * ℓ + (2 * s + 1) = 2 * (ℓ + s) + 1 := by omega
        rw [h1, Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
      have hden_nat : (2 * ℓ + 1 - (2 * s + 1))! =
          2 ^ (ℓ - s) * (ℓ - s)! * (2 * ℓ - (2 * s + 1))‼ := by
        have h1 : 2 * ℓ + 1 - (2 * s + 1) = (2 * ℓ - (2 * s + 1)) + 1 := by omega
        have h2 : (2 * ℓ - (2 * s + 1)) + 1 = 2 * (ℓ - s) := by omega
        rw [h1, Nat.factorial_eq_mul_doubleFactorial, h2, Nat.doubleFactorial_two_mul]
      have hnum : (((2 * ℓ + (2 * s + 1))! : ℚ)) =
          ((2 * ℓ + (2 * s + 1))‼ : ℚ) * ((2 : ℚ) ^ (ℓ + s) * ((ℓ + s)! : ℚ)) := by
        exact_mod_cast hnum_nat
      have hden : (((2 * ℓ + 1 - (2 * s + 1))! : ℚ)) =
          (2 : ℚ) ^ (ℓ - s) * ((ℓ - s)! : ℚ) * ((2 * ℓ - (2 * s + 1))‼ : ℚ) := by
        exact_mod_cast hden_nat
      have hne4 : (2 : ℚ) ^ (ℓ - s) ≠ 0 := by positivity
      have hexp : (2 : ℚ) ^ (3 * (2 * s + 1) - 2) =
          (2 : ℚ) ^ (2 * (2 * s + 1) - 1) * (2 : ℚ) ^ (ℓ + s) / (2 : ℚ) ^ (ℓ - s) := by
        refine eq_div_of_mul_eq hne4 ?_
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hdiv, hnum, hden, hexp]
      have hne1 : ((2 * (2 * s + 1))! : ℚ) ≠ 0 := by positivity
      have hne2 : ((ℓ - s)! : ℚ) ≠ 0 := by positivity
      have hne3 : ((2 * ℓ - (2 * s + 1))‼ : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      field_simp
  · exact evenCoeffC_gt_le (not_le.mp htℓ) ht2

/-- Any pair `(A, B)` of polynomials over `ℚ` with `A.natDegree = ℓ`, positive leading
coefficients, and `X A^2 + 1 = (X + 1) B^2` satisfies `P = (X + 1) B^2 = evenPolyC ℓ` and
`A = evenPolyA ℓ, B = evenPolyB ℓ`. -/
private lemma even_pair_ode {ℓ : ℕ} {A B : ℚ[X]} (hdA : A.natDegree = ℓ)
    (hlA : 0 < A.leadingCoeff) (hlB : 0 < B.leadingCoeff)
    (hab : X * A ^ 2 + 1 = (X + 1) * B ^ 2) :
    let P := (X + 1) * B ^ 2
    P.coeff 0 = 1 ∧ derivative P ≠ 0 ∧
      X * (X + 1) * (derivative P) ^ 2 = ((2 * ℓ + 1 : ℕ) : ℚ[X]) ^ 2 * P * (P - 1) := by
  intro P
  have hP_def : P = (X + 1) * B ^ 2 := rfl
  have hA0 : A ≠ 0 := fun h ↦ by simp [h] at hlA
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hlB
  have hXP1 : (X * A ^ 2 + 1).natDegree = 2 * ℓ + 1 := by
    have hd1 : (X * A ^ 2).natDegree = 2 * ℓ + 1 := by
      rw [Polynomial.natDegree_mul X_ne_zero (pow_ne_zero 2 hA0), Polynomial.natDegree_X,
        Polynomial.natDegree_pow' (by positivity), hdA]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hd1
    · rw [Polynomial.natDegree_one, hd1]; omega
  have hlXP1 : (X * A ^ 2 + 1).leadingCoeff = A.leadingCoeff ^ 2 := by
    have hXA2_ne : X * A ^ 2 ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero 2 hA0)
    have hd1 : (1 : ℚ[X]).degree < (X * A ^ 2).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hXA2_ne,
        Polynomial.natDegree_mul X_ne_zero (pow_ne_zero 2 hA0), Polynomial.natDegree_X,
        Polynomial.natDegree_pow' (by positivity), hdA]
      exact_mod_cast (by omega : 0 < 1 + 2 * ℓ)
    rw [Polynomial.leadingCoeff_add_of_degree_lt' hd1, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_X, one_mul, Polynomial.leadingCoeff_pow]
  have hP_deg : P.natDegree = 2 * ℓ + 1 := by rw [hP_def, ← hab, hXP1]
  have hdB : B.natDegree = ℓ := by
    have hX1 : (X + 1 : ℚ[X]) ≠ 0 := Polynomial.X_add_C_ne_zero 1
    have h := hP_deg
    rw [hP_def, Polynomial.natDegree_mul hX1 (pow_ne_zero 2 hB0),
      show (X + 1 : ℚ[X]) = X + C 1 by simp, Polynomial.natDegree_X_add_C,
      Polynomial.natDegree_pow' (by positivity)] at h
    omega
  have hlAB : B.leadingCoeff = A.leadingCoeff := by
    have h1 : P.leadingCoeff = B.leadingCoeff ^ 2 := by
      rw [hP_def, Polynomial.leadingCoeff_mul,
        show (X + 1 : ℚ[X]) = X + C 1 by simp, Polynomial.leadingCoeff_X_add_C, one_mul,
        Polynomial.leadingCoeff_pow]
    have hsq : B.leadingCoeff ^ 2 = A.leadingCoeff ^ 2 := by rw [← h1, hP_def, ← hab, hlXP1]
    nlinarith
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP_def, ← hab]
    simp
  have hdP_ne : derivative P ≠ 0 :=
    Polynomial.derivative_ne_zero.mpr (by rw [hP_deg]; omega)
  have hdvdA : A ∣ derivative P := by
    refine ⟨A + 2 * X * derivative A, ?_⟩
    rw [hP_def, ← hab]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, C_eq_natCast]
    ring
  have hdvdB : B ∣ derivative P := by
    refine ⟨B + 2 * (X + 1) * derivative B, ?_⟩
    simp only [hP_def, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one, C_eq_natCast]
    ring
  have hcop : IsCoprime A B := ⟨-(X * A), (X + 1) * B, by linear_combination -hab⟩
  obtain ⟨Q, hQ⟩ := hcop.mul_dvd hdvdA hdvdB
  have hQ0 : Q ≠ 0 := fun h ↦ hdP_ne (by rw [hQ, h, mul_zero])
  have hAB0 : A * B ≠ 0 := mul_ne_zero hA0 hB0
  have hdQ : Q.natDegree = 0 := by
    have h1 := congr_arg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_derivative, hP_deg, Polynomial.natDegree_mul hAB0 hQ0,
      Polynomial.natDegree_mul hA0 hB0, hdA, hdB] at h1
    omega
  have hQ_eq : Q = C (2 * ℓ + 1 : ℚ) := by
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
  have hdP_eq : derivative P = ((2 * ℓ + 1 : ℕ) : ℚ[X]) * A * B := by
    rw [hQ, hQ_eq]
    push_cast
    simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
    ring
  refine ⟨hP0, hdP_ne, ?_⟩
  rw [hdP_eq]
  have hPm1 : P - 1 = X * A ^ 2 := by rw [hP_def]; linear_combination -hab
  rw [hPm1, hP_def]
  ring

/-- Identity `(X + 1) B_{2ℓ}(X)^2 = C_{2ℓ}(X)`. -/
theorem evenPolyB_sq_eq_evenPolyC (ℓ : ℕ) :
    (X + 1) * (evenPolyB ℓ) ^ 2 = evenPolyC ℓ := by
  have hlA : 0 < (evenPolyA ℓ).leadingCoeff := by rw [leadingCoeff_evenPolyA]; positivity
  have hlB : 0 < (evenPolyB ℓ).leadingCoeff := by rw [leadingCoeff_evenPolyB]; positivity
  obtain ⟨hP0, hdP, hsq⟩ := even_pair_ode (natDegree_evenPolyA ℓ) hlA hlB (evenPolyA_sq_identity ℓ)
  have hode := shifted_ode_of_first_order_sq hdP hsq
  have hm : 1 ≤ 2 * ℓ + 1 := by omega
  obtain ⟨_, hclosed, hzero⟩ := eq_chebyshev_and_coeff_of_shifted_ode hm hP0 hode
  ext t
  rw [coeff_evenPolyC]
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [hP0, evenCoeffC_zero]
  · by_cases ht : t ≤ 2 * ℓ + 1
    · rw [hclosed t (Nat.pos_of_ne_zero ht0) ht, evenCoeffC_eq_unified (Nat.pos_of_ne_zero ht0) ht]
      have h1 : 2 * ℓ + 1 + t - 1 = 2 * ℓ + t := by omega
      rw [h1]; push_cast; ring
    · rw [hzero t (not_le.mp ht), evenCoeffC_of_gt (not_le.mp ht)]

/-- Shifted Chebyshev representation `2 C_{2ℓ}(X) - 1 = T_{2ℓ+1}(2X + 1)`. -/
theorem two_mul_evenPolyC_sub_one (ℓ : ℕ) :
    2 * evenPolyC ℓ - 1 = (Polynomial.Chebyshev.T ℚ (2 * ℓ + 1)).comp (2 * X + 1) := by
  have hlA : 0 < (evenPolyA ℓ).leadingCoeff := by rw [leadingCoeff_evenPolyA]; positivity
  have hlB : 0 < (evenPolyB ℓ).leadingCoeff := by rw [leadingCoeff_evenPolyB]; positivity
  obtain ⟨hP0, hdP, hsq⟩ := even_pair_ode (natDegree_evenPolyA ℓ) hlA hlB (evenPolyA_sq_identity ℓ)
  have hode := shifted_ode_of_first_order_sq hdP hsq
  obtain ⟨hcheb, _, _⟩ := eq_chebyshev_and_coeff_of_shifted_ode (by omega : 1 ≤ 2 * ℓ + 1) hP0 hode
  rw [← evenPolyB_sq_eq_evenPolyC]
  exact hcheb

/-- Leading coefficient `c_{2ℓ+1}(ℓ) = 2^{4ℓ}`. -/
@[simp]
theorem evenCoeffC_two_mul_add_one (ℓ : ℕ) :
    evenCoeffC ℓ (2 * ℓ + 1) = (2 : ℚ) ^ (4 * ℓ) := by
  rw [evenCoeffC_eq_unified (by omega) (le_refl _)]
  have hsub : 2 * ℓ + 1 - (2 * ℓ + 1) = 0 := by omega
  have hsum : 2 * ℓ + (2 * ℓ + 1) = 4 * ℓ + 1 := by omega
  have h2t : 2 * (2 * ℓ + 1) = 4 * ℓ + 2 := by omega
  have hexp : 4 * ℓ + 2 - 1 = 4 * ℓ + 1 := by omega
  have hfac : ((4 * ℓ + 2)! : ℚ) = (4 * ℓ + 2 : ℚ) * ((4 * ℓ + 1)! : ℚ) := by
    exact_mod_cast Nat.factorial_succ (4 * ℓ + 1)
  have hpow : (2 : ℚ) ^ (4 * ℓ + 1) = 2 * (2 : ℚ) ^ (4 * ℓ) := by rw [pow_succ]; ring
  rw [hsub, hsum, h2t, hexp, Nat.factorial_zero, Nat.cast_one, mul_one, hfac, hpow]
  have hne1 : ((4 * ℓ + 1)! : ℚ) ≠ 0 := by positivity
  have hne2 : (2 * (ℓ : ℚ) + 1) ≠ 0 := by positivity
  have h42 : (4 * (ℓ : ℚ) + 2) = 2 * (2 * (ℓ : ℚ) + 1) := by ring
  rw [h42]
  field_simp

/-- Every coefficient `c_t(ℓ)` (`t ≤ 2ℓ + 1`) is a strictly positive integer. -/
theorem evenCoeffC_pos_nat {ℓ t : ℕ} (ht : t ≤ 2 * ℓ + 1) :
    ∃ n : ℕ, 0 < n ∧ evenCoeffC ℓ t = n := by
  have hpos : 0 < evenCoeffC ℓ t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · rw [evenCoeffC_eq_unified (Nat.pos_of_ne_zero ht0) ht]; positivity
  let Bnat : ℕ[X] := ∑ s ∈ Finset.range (ℓ + 1),
    Polynomial.C (2 ^ (2 * s) * (ℓ + s).choose (2 * s)) * Polynomial.X ^ s
  have hmapB : Bnat.map (algebraMap ℕ ℚ) = evenPolyB ℓ := by
    ext s
    rw [Polynomial.coeff_map, coeff_evenPolyB, evenCoeffB_eq_two_pow_mul_choose]
    simp only [Bnat, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hs : s ≤ ℓ
    · rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hbs; simp [hbs.symm]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) hm
    · rw [Finset.sum_eq_zero]
      · simp [Nat.choose_eq_zero_of_lt (by omega : ℓ + s < 2 * s)]
      · intro b hb
        have hbℓ : b < ℓ + 1 := Finset.mem_range.mp hb
        have hne : s ≠ b := by omega
        simp [hne]
  let Cnat : ℕ[X] := (Polynomial.X + 1) * Bnat ^ 2
  have hC : evenCoeffC ℓ t = (Cnat.coeff t : ℚ) := by
    rw [← coeff_evenPolyC, ← evenPolyB_sq_eq_evenPolyC, ← hmapB]
    have hmapC : Cnat.map (algebraMap ℕ ℚ) =
        (X + 1) * (Bnat.map (algebraMap ℕ ℚ)) ^ 2 := by
      simp [Cnat]
    rw [← hmapC, Polynomial.coeff_map]; rfl
  refine ⟨Cnat.coeff t, ?_, hC⟩
  rw [hC] at hpos
  exact_mod_cast hpos

/-- Main identity chain and strict integer positivity for the even-index polynomial family
`(A_{2ℓ}, B_{2ℓ}, C_{2ℓ}, j_{2ℓ})`. -/
theorem even_polynomial_identities (ℓ : ℕ) :
    (∀ t ≤ ℓ, ∃ n : ℕ, 0 < n ∧ evenCoeffA ℓ t = n) ∧
      (∀ t ≤ ℓ, ∃ n : ℕ, 0 < n ∧ evenCoeffB ℓ t = n) ∧
      (∀ t ≤ 2 * ℓ + 1, ∃ n : ℕ, 0 < n ∧ evenCoeffC ℓ t = n) ∧
      X + evenPolyJ ℓ + 1 = X * (evenPolyA ℓ) ^ 2 + 1 ∧
      X * (evenPolyA ℓ) ^ 2 + 1 = (X + 1) * (evenPolyB ℓ) ^ 2 ∧
      (X + 1) * (evenPolyB ℓ) ^ 2 = evenPolyC ℓ := by
  refine ⟨fun t ht ↦ evenCoeffA_pos_nat ht, fun t ht ↦ evenCoeffB_pos_nat ht,
    fun t ht ↦ evenCoeffC_pos_nat ht, ?_, evenPolyA_sq_identity ℓ, evenPolyB_sq_eq_evenPolyC ℓ⟩
  rw [evenPolyJ_def, evenPolyA_sq_identity, evenPolyB_sq_eq_evenPolyC]
  ring

/-- Polynomial square-product identity for `j_{2ℓ}(X)`:
`X(X + 1)(X + evenPolyJ ℓ)(X + evenPolyJ ℓ + 1) = (X(X + 1) A_{2ℓ}(X) B_{2ℓ}(X))^2`. -/
theorem evenPolyJ_quadratic_sq (ℓ : ℕ) :
    X * (X + 1) * (X + evenPolyJ ℓ) * (X + evenPolyJ ℓ + 1) =
      (X * (X + 1) * evenPolyA ℓ * evenPolyB ℓ) ^ 2 := by
  have h1 : X + evenPolyJ ℓ + 1 = (X + 1) * (evenPolyB ℓ) ^ 2 := by
    rw [evenPolyJ_def, ← evenPolyB_sq_eq_evenPolyC]; ring
  have h2 : X + evenPolyJ ℓ = X * (evenPolyA ℓ) ^ 2 := by
    linear_combination h1 - evenPolyA_sq_identity ℓ
  calc
    X * (X + 1) * (X + evenPolyJ ℓ) * (X + evenPolyJ ℓ + 1)
      = X * (X + 1) * (X * (evenPolyA ℓ) ^ 2) * ((X + 1) * (evenPolyB ℓ) ^ 2) := by
          rw [h1, h2]
    _ = (X * (X + 1) * evenPolyA ℓ * evenPolyB ℓ) ^ 2 := by ring

/-- Uniqueness of `(A_{2ℓ}, B_{2ℓ}, C_{2ℓ})` over `ℚ[X]` with `A.natDegree = ℓ` and positive
leading coefficients. -/
theorem evenPoly_unique {ℓ : ℕ} {A B C : ℚ[X]} (hdA : A.natDegree = ℓ)
    (hlA : 0 < A.leadingCoeff) (hlB : 0 < B.leadingCoeff)
    (hab : X * A ^ 2 + 1 = (X + 1) * B ^ 2) (hbc : (X + 1) * B ^ 2 = C) :
    A = evenPolyA ℓ ∧ B = evenPolyB ℓ ∧ C = evenPolyC ℓ := by
  obtain ⟨hP0, hdP, hsq⟩ := even_pair_ode hdA hlA hlB hab
  have hode := shifted_ode_of_first_order_sq hdP hsq
  obtain ⟨hcheb, _, _⟩ := eq_chebyshev_and_coeff_of_shifted_ode (by omega : 1 ≤ 2 * ℓ + 1) hP0 hode
  have hC : C = evenPolyC ℓ := by
    have h2 : 2 * C - 1 = 2 * evenPolyC ℓ - 1 := by
      rw [← hbc, two_mul_evenPolyC_sub_one]
      exact hcheb
    have hsub : (2 : ℚ[X]) * (C - evenPolyC ℓ) = 0 := by linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left two_ne_zero)
  have hAsq : A ^ 2 = (evenPolyA ℓ) ^ 2 := by
    have hX : X * (A ^ 2 - (evenPolyA ℓ) ^ 2) = 0 := by
      have h1 : X * A ^ 2 + 1 = evenPolyC ℓ := by rw [hab, hbc, hC]
      have h2 : X * (evenPolyA ℓ) ^ 2 + 1 = evenPolyC ℓ := by
        rw [evenPolyA_sq_identity, evenPolyB_sq_eq_evenPolyC]
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left X_ne_zero)
  have hBsq : B ^ 2 = (evenPolyB ℓ) ^ 2 := by
    have hX1 : (X + 1) * (B ^ 2 - (evenPolyB ℓ) ^ 2) = 0 := by
      have h1 : (X + 1) * B ^ 2 = evenPolyC ℓ := by rw [hbc, hC]
      linear_combination h1 - evenPolyB_sq_eq_evenPolyC ℓ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hX1).resolve_left (Polynomial.X_add_C_ne_zero 1))
  have hA : A = evenPolyA ℓ := by
    have hmul : (A - evenPolyA ℓ) * (A + evenPolyA ℓ) = 0 := by linear_combination hAsq
    rcases mul_eq_zero.mp hmul with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hc := congr_arg (fun p ↦ p.coeff ℓ) h
      rw [Polynomial.coeff_add, Polynomial.coeff_zero, coeff_evenPolyA, evenCoeffA_self] at hc
      have hlcA : A.coeff ℓ = A.leadingCoeff := by rw [Polynomial.leadingCoeff, hdA]
      rw [hlcA] at hc
      have : (0 : ℚ) < (2 : ℚ) ^ (2 * ℓ) := by positivity
      linarith
  have hB : B = evenPolyB ℓ := by
    have hmul : (B - evenPolyB ℓ) * (B + evenPolyB ℓ) = 0 := by linear_combination hBsq
    rcases mul_eq_zero.mp hmul with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hBdeg : B.natDegree = ℓ := by
        have := congr_arg Polynomial.natDegree hBsq
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, natDegree_evenPolyB] at this
        omega
      have hc := congr_arg (fun p ↦ p.coeff ℓ) h
      rw [Polynomial.coeff_add, Polynomial.coeff_zero, coeff_evenPolyB, evenCoeffB_self] at hc
      have hlcB : B.coeff ℓ = B.leadingCoeff := by rw [Polynomial.leadingCoeff, hBdeg]
      rw [hlcB] at hc
      have : (0 : ℚ) < (2 : ℚ) ^ (2 * ℓ) := by positivity
      linarith
  exact ⟨hA, hB, hC⟩

/-- Uniqueness of the triplet `(A_{2ℓ}, B_{2ℓ}, C_{2ℓ})` among polynomials of degree `≤ ℓ` with
positive coefficients for `0 ≤ t ≤ ℓ`. -/
theorem evenPoly_unique_of_pos_coeffs {ℓ : ℕ} {A B C : ℚ[X]}
    (hdA : A.natDegree ≤ ℓ) (hposA : ∀ t ≤ ℓ, 0 < A.coeff t)
    (hdB : B.natDegree ≤ ℓ) (hposB : ∀ t ≤ ℓ, 0 < B.coeff t)
    (hab : X * A ^ 2 + 1 = (X + 1) * B ^ 2) (hbc : (X + 1) * B ^ 2 = C) :
    A = evenPolyA ℓ ∧ B = evenPolyB ℓ ∧ C = evenPolyC ℓ := by
  have hAdeg : A.natDegree = ℓ :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdA (hposA ℓ (le_refl _)).ne'
  have hBdeg : B.natDegree = ℓ :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdB (hposB ℓ (le_refl _)).ne'
  refine evenPoly_unique hAdeg ?_ ?_ hab hbc
  · rw [Polynomial.leadingCoeff, hAdeg]; exact hposA ℓ (le_refl _)
  · rw [Polynomial.leadingCoeff, hBdeg]; exact hposB ℓ (le_refl _)

/-! ### Small-`t` and small-`τ` specializations (Section 4) -/

/-- Closed form `a_1(ℓ) = (2/3) ℓ (ℓ + 1) (2ℓ + 1)` for all `ℓ : ℕ`. -/
theorem evenCoeffA_one (ℓ : ℕ) :
    evenCoeffA ℓ 1 = (2 / 3 : ℚ) * ℓ * (ℓ + 1) * (2 * ℓ + 1) := by
  rcases ℓ with _ | ℓ
  · simp [evenCoeffA_of_gt]
  · rw [evenCoeffA_eq_two_pow_mul_choose_of_le (by omega)]
    have hch : (ℓ + 1 + 1).choose 2 = (ℓ + 2) * (ℓ + 1) / 2 := Nat.choose_two_right (ℓ + 2)
    have hdvd : 2 ∣ (ℓ + 2) * (ℓ + 1) := by
      simpa [mul_comm] using (Nat.even_mul_succ_self (ℓ + 1)).two_dvd
    rw [hch, Nat.cast_div hdvd (by positivity)]
    push_cast; ring

/-- Closed form `b_1(ℓ) = 2 ℓ (ℓ + 1)` for all `ℓ : ℕ`. -/
theorem evenCoeffB_one (ℓ : ℕ) :
    evenCoeffB ℓ 1 = 2 * (ℓ : ℚ) * (ℓ + 1) := by
  rw [evenCoeffB_eq_two_pow_mul_choose]
  have hch : (ℓ + 1).choose 2 = (ℓ + 1) * ℓ / 2 := Nat.choose_two_right (ℓ + 1)
  have hdvd : 2 ∣ (ℓ + 1) * ℓ := by
    simpa [mul_comm] using (Nat.even_mul_succ_self ℓ).two_dvd
  rw [hch, Nat.cast_div hdvd (by positivity)]
  push_cast; ring

/-- Closed form `c_1(ℓ) = (2ℓ + 1)^2` for all `ℓ : ℕ`. -/
theorem evenCoeffC_one (ℓ : ℕ) :
    evenCoeffC ℓ 1 = (2 * (ℓ : ℚ) + 1) ^ 2 := by
  have hc := congr_arg (fun p ↦ p.coeff 1) (evenPolyB_sq_eq_evenPolyC ℓ)
  rw [← evenPolyA_sq_identity] at hc
  have hl : (X * (evenPolyA ℓ) ^ 2 + 1).coeff 1 = evenCoeffA ℓ 0 ^ 2 := by
    rw [Polynomial.coeff_add, show (1 : ℚ[X]).coeff 1 = 0 by simp [Polynomial.coeff_one], add_zero,
      Polynomial.coeff_X_mul, sq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero]
    simp; ring
  rw [coeff_evenPolyC] at hc
  rw [← hc, hl, evenCoeffA_zero]

/-- Closed form `c_2(ℓ) = (4/3) ℓ (ℓ + 1) (2ℓ + 1)^2` for all `ℓ : ℕ`. -/
theorem evenCoeffC_two (ℓ : ℕ) :
    evenCoeffC ℓ 2 = (4 / 3 : ℚ) * ℓ * (ℓ + 1) * (2 * ℓ + 1) ^ 2 := by
  have hc := congr_arg (fun p ↦ p.coeff 2)
    ((evenPolyA_sq_identity ℓ).trans (evenPolyB_sq_eq_evenPolyC ℓ))
  have hl : (X * (evenPolyA ℓ) ^ 2 + 1).coeff 2 = 2 * evenCoeffA ℓ 0 * evenCoeffA ℓ 1 := by
    rw [Polynomial.coeff_add, show (1 : ℚ[X]).coeff 2 = 0 by simp [Polynomial.coeff_one], add_zero,
      Polynomial.coeff_X_mul, sq, Polynomial.coeff_mul,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
    simp; ring
  rw [coeff_evenPolyC] at hc
  rw [← hc, hl, evenCoeffA_zero, evenCoeffA_one]
  ring

/-- Closed form `a_2(ℓ) = (2/15) (ℓ - 1) ℓ (ℓ + 1) (ℓ + 2) (2ℓ + 1)` for all `ℓ : ℕ`. -/
theorem evenCoeffA_two (ℓ : ℕ) :
    evenCoeffA ℓ 2 =
      (2 / 15 : ℚ) * ((ℓ : ℚ) - 1) * ℓ * (ℓ + 1) * (ℓ + 2) * (2 * ℓ + 1) := by
  by_cases h : 2 ≤ ℓ
  · rw [evenCoeffA_of_le h]
    have hfac : ((ℓ + 2)! : ℚ) =
        ((ℓ : ℚ) + 2) * (ℓ + 1) * ℓ * (ℓ - 1) * (((ℓ - 2)! : ℚ)) := by
      obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
      have : r + 2 + 2 = r + 4 := by omega
      rw [this, Nat.add_sub_cancel]
      simp only [Nat.factorial_succ]
      push_cast; ring
    have hf5 : ((2 * 2 + 1)! : ℚ) = 120 := by norm_num [Nat.factorial]
    rw [hfac, hf5]
    have hne : ((ℓ - 2)! : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · interval_cases ℓ <;> simp [evenCoeffA_of_gt]

/-- Closed form `b_2(ℓ) = (2/3) (ℓ - 1) ℓ (ℓ + 1) (ℓ + 2)` for all `ℓ : ℕ`. -/
theorem evenCoeffB_two (ℓ : ℕ) :
    evenCoeffB ℓ 2 = (2 / 3 : ℚ) * ((ℓ : ℚ) - 1) * ℓ * (ℓ + 1) * (ℓ + 2) := by
  by_cases h : 2 ≤ ℓ
  · rw [evenCoeffB_of_le h]
    have hfac : ((ℓ + 2)! : ℚ) =
        ((ℓ : ℚ) + 2) * (ℓ + 1) * ℓ * (ℓ - 1) * (((ℓ - 2)! : ℚ)) := by
      obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
      have : r + 2 + 2 = r + 4 := by omega
      rw [this, Nat.add_sub_cancel]
      simp only [Nat.factorial_succ]
      push_cast; ring
    have hf4 : ((2 * 2)! : ℚ) = 24 := by norm_num [Nat.factorial]
    rw [hfac, hf4]
    have hne : ((ℓ - 2)! : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · interval_cases ℓ <;> simp [evenCoeffB_of_gt]

/-- Closed form `b_3(ℓ) = (4/45) (ℓ - 2) (ℓ - 1) ℓ (ℓ + 1) (ℓ + 2) (ℓ + 3)` for all `ℓ : ℕ`. -/
theorem evenCoeffB_three (ℓ : ℕ) :
    evenCoeffB ℓ 3 =
      (4 / 45 : ℚ) * ((ℓ : ℚ) - 2) * (ℓ - 1) * ℓ * (ℓ + 1) * (ℓ + 2) * (ℓ + 3) := by
  by_cases h : 3 ≤ ℓ
  · rw [evenCoeffB_of_le h]
    have hfac : ((ℓ + 3)! : ℚ) =
        ((ℓ : ℚ) + 3) * (ℓ + 2) * (ℓ + 1) * ℓ * (ℓ - 1) * (ℓ - 2) * (((ℓ - 3)! : ℚ)) := by
      obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
      have : r + 3 + 3 = r + 6 := by omega
      rw [this, Nat.add_sub_cancel]
      simp only [Nat.factorial_succ]
      push_cast; ring
    have hf6 : ((2 * 3)! : ℚ) = 720 := by norm_num [Nat.factorial]
    rw [hfac, hf6]
    have hne : ((ℓ - 3)! : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · interval_cases ℓ <;> simp [evenCoeffB_of_gt]

/-- Closed form `c_3(ℓ) = (8/45) ℓ (ℓ + 1) (2ℓ - 1) (2ℓ + 1)^2 (2ℓ + 3)` for all `ℓ : ℕ`. -/
theorem evenCoeffC_three (ℓ : ℕ) :
    evenCoeffC ℓ 3 =
      (8 / 45 : ℚ) * ℓ * (ℓ + 1) * (2 * ℓ - 1) * (2 * ℓ + 1) ^ 2 * (2 * ℓ + 3) := by
  have hc := congr_arg (fun p ↦ p.coeff 3)
    ((evenPolyA_sq_identity ℓ).trans (evenPolyB_sq_eq_evenPolyC ℓ))
  have hl : (X * (evenPolyA ℓ) ^ 2 + 1).coeff 3 =
      2 * evenCoeffA ℓ 0 * evenCoeffA ℓ 2 + evenCoeffA ℓ 1 ^ 2 := by
    rw [Polynomial.coeff_add, show (1 : ℚ[X]).coeff 3 = 0 by simp [Polynomial.coeff_one], add_zero,
      Polynomial.coeff_X_mul, sq, Polynomial.coeff_mul,
      show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
    simp; ring
  rw [coeff_evenPolyC] at hc
  rw [← hc, hl, evenCoeffA_zero, evenCoeffA_one, evenCoeffA_two]
  ring

/-- Near-leading specialization (`τ = 1`): for `1 ≤ ℓ`, `a_{ℓ-1}(ℓ) = 2^{2(ℓ-1)} (2ℓ + 1)`,
`b_{ℓ-1}(ℓ) = 2^{2(ℓ-1)} (2ℓ - 1)`, and `c_{2ℓ}(ℓ) = 2^{4ℓ-1} (2ℓ + 1)`. -/
theorem evenCoeff_sub_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    evenCoeffA ℓ (ℓ - 1) = (2 : ℚ) ^ (2 * (ℓ - 1)) * (2 * ℓ + 1) ∧
      evenCoeffB ℓ (ℓ - 1) = (2 : ℚ) ^ (2 * (ℓ - 1)) * (2 * ℓ - 1) ∧
      evenCoeffC ℓ (2 * ℓ) = (2 : ℚ) ^ (4 * ℓ - 1) * (2 * ℓ + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub]
  have ha : evenCoeffA (r + 1) r = (2 : ℚ) ^ (2 * r) * (2 * (r + 1 : ℕ) + 1) := by
    rw [evenCoeffA_eq_two_pow_mul_add_choose]
    have h1 : (r + 1 + r).choose (2 * r + 1) = 1 := by
      have : r + 1 + r = 2 * r + 1 := by omega
      rw [this, Nat.choose_self]
    have h2 : (r + 1 + r + 1).choose (2 * r + 1) = 2 * r + 2 := by
      have : r + 1 + r + 1 = (2 * r + 1) + 1 := by omega
      rw [this, Nat.choose_succ_self_right]
    rw [h1, h2]; push_cast; ring
  have hb : evenCoeffB (r + 1) r = (2 : ℚ) ^ (2 * r) * (2 * (r + 1 : ℚ) - 1) := by
    rw [evenCoeffB_eq_two_pow_mul_choose]
    have h1 : (r + 1 + r).choose (2 * r) = 2 * r + 1 := by
      have : r + 1 + r = 2 * r + 1 := by omega
      rw [this, Nat.choose_succ_self_right]
    rw [h1]; push_cast; ring
  have hc : evenCoeffC (r + 1) (2 * (r + 1)) =
      (2 : ℚ) ^ (4 * (r + 1) - 1) * (2 * (r + 1 : ℚ) + 1) := by
    rw [evenCoeffC_eq_unified (by omega) (by omega)]
    have hs1 : 2 * (r + 1) + 2 * (r + 1) = 4 * r + 4 := by omega
    have hs2 : 2 * (2 * (r + 1)) = 4 * r + 4 := by omega
    have hs3 : 2 * (r + 1) + 1 - 2 * (r + 1) = 1 := by omega
    have hs4 : 2 * (2 * (r + 1)) - 1 = 4 * (r + 1) - 1 := by omega
    rw [hs4, hs1, hs2, hs3, Nat.factorial_one, Nat.cast_one, mul_one]
    have hne : ((4 * r + 4)! : ℚ) ≠ 0 := by positivity
    field_simp
    push_cast; ring
  exact ⟨by simpa using ha, by simpa using hb, by simpa using hc⟩

/-- Second near-leading specialization (`τ = 2`): for `2 ≤ ℓ`,
`a_{ℓ-2}(ℓ) = 2^{2ℓ-4} (ℓ - 1) (2ℓ + 1)`, `b_{ℓ-2}(ℓ) = 2^{2ℓ-4} (2ℓ - 3) (ℓ - 1)`, and
`c_{2ℓ-1}(ℓ) = 2^{4ℓ-4} (2ℓ + 1) (4ℓ - 1)`. -/
theorem evenCoeff_sub_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    evenCoeffA ℓ (ℓ - 2) = (2 : ℚ) ^ (2 * ℓ - 4) * ((ℓ : ℚ) - 1) * (2 * ℓ + 1) ∧
      evenCoeffB ℓ (ℓ - 2) = (2 : ℚ) ^ (2 * ℓ - 4) * (2 * ℓ - 3) * ((ℓ : ℚ) - 1) ∧
      evenCoeffC ℓ (2 * ℓ - 1) = (2 : ℚ) ^ (4 * ℓ - 4) * (2 * ℓ + 1) * (4 * ℓ - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
  have hsub : r + 2 - 2 = r := by omega
  have hexp : 2 * (r + 2) - 4 = 2 * r := by omega
  rw [hsub, hexp]
  have hf2 : ((2 : ℕ)! : ℚ) = 2 := by norm_num [Nat.factorial]
  have ha : evenCoeffA (r + 2) r =
      (2 : ℚ) ^ (2 * r) * (((r + 2 : ℕ) : ℚ) - 1) * (2 * (r + 2 : ℕ) + 1) := by
    rw [evenCoeffA_of_le (by omega)]
    have hfac : ((r + 2 + r)! : ℚ) = (2 * (r : ℚ) + 2) * (((2 * r + 1)! : ℚ)) := by
      have : r + 2 + r = (2 * r + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hs : r + 2 - r = 2 := by omega
    rw [hfac, hs, hf2]
    have hne : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb : evenCoeffB (r + 2) r =
      (2 : ℚ) ^ (2 * r) * (2 * ((r + 2 : ℕ) : ℚ) - 3) * (((r + 2 : ℕ) : ℚ) - 1) := by
    rw [evenCoeffB_of_le (by omega)]
    have hfac : ((r + 2 + r)! : ℚ) =
        (2 * (r : ℚ) + 2) * (2 * r + 1) * (((2 * r)! : ℚ)) := by
      have : r + 2 + r = (2 * r + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hs : r + 2 - r = 2 := by omega
    rw [hfac, hs, hf2]
    have hne : ((2 * r)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hc : evenCoeffC (r + 2) (2 * (r + 2) - 1) =
      (2 : ℚ) ^ (4 * (r + 2) - 4) * (2 * (r + 2 : ℕ) + 1) * (4 * (r + 2 : ℕ) - 1) := by
    rw [evenCoeffC_eq_unified (by omega) (by omega)]
    have hs1 : 2 * (r + 2) + (2 * (r + 2) - 1) = 4 * r + 7 := by omega
    have hs2 : 2 * (2 * (r + 2) - 1) = 4 * r + 6 := by omega
    have hs3 : 2 * (r + 2) + 1 - (2 * (r + 2) - 1) = 2 := by omega
    have hs4 : 2 * (2 * (r + 2) - 1) - 1 = 4 * r + 5 := by omega
    have hs5 : 4 * (r + 2) - 4 = 4 * r + 4 := by omega
    have hfac : ((4 * r + 7)! : ℚ) = (4 * (r : ℚ) + 7) * (((4 * r + 6)! : ℚ)) := by
      exact_mod_cast Nat.factorial_succ (4 * r + 6)
    have hpow : (2 : ℚ) ^ (4 * r + 5) = 2 * (2 : ℚ) ^ (4 * r + 4) := by rw [pow_succ]; ring
    rw [hs1, hs4, hs2, hs3, hs5, hfac, hpow, hf2]
    have hne : ((4 * r + 6)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  exact ⟨ha, hb, hc⟩

end Papers.arxiv_2508_06598
