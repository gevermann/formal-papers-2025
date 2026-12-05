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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2508_06598.TailIdentities

import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized `E_i` Rigidity, Swapped Impossibility, and General-Index Convolutions

This module completes the formalization of Section 8.1's discriminant square-root typo, the
Section 3 Remark on `E_i`-generalized and swapped polynomial equations, and the general-index
(`t = 2u`, `t = 2u + 1` and `τ = 2u`, `τ = 2u + 1`) coefficient convolution identities and
source-note counterexamples in Vladimir Gurvich and Mariya Naumova, *On pairs of triangular
numbers whose product is a perfect square and pairs of intervals of successive integers with equal
sums of squares* (`arXiv:2508.06598v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06598.discriminant_sqrt_typo_counterexample`: counterexample to the printed
  typo `D = √(b^2 - 4ac)` paired with `n = (-b ± √D)/(2a)` at `(j, m, k) = (0, 0, 1)`.
- `Papers.arxiv_2508_06598.evenPolyE_quadratic_sq`,
  `Papers.arxiv_2508_06598.oddPolyE_quadratic_sq`,
  `Papers.arxiv_2508_06598.polyE_nat_eq_one`, `Papers.arxiv_2508_06598.evenPolyE_int_eq_one`,
  `Papers.arxiv_2508_06598.oddPolyE_int_eq_one`, `Papers.arxiv_2508_06598.polyE_rat_isUnit`,
  `Papers.arxiv_2508_06598.swapped_poly_impossibility`: generalized `E_i` square-pair identity,
  rigidity (`E = 1` over `ℕ` and `ℤ[X]`, `IsUnit E` over `ℚ[X]`), and impossibility of swapped
  polynomial forms over `ℝ[X]`.
- `Papers.arxiv_2508_06598.evenCoeffC_conv_two_mul`,
  `Papers.arxiv_2508_06598.evenCoeffC_conv_two_mul_add_one`,
  `Papers.arxiv_2508_06598.evenCoeffC_conv_sub_two_mul`,
  `Papers.arxiv_2508_06598.evenCoeffC_conv_sub_two_mul_add_one`,
  `Papers.arxiv_2508_06598.oddCoeffC_conv_two_mul`,
  `Papers.arxiv_2508_06598.oddCoeffC_conv_two_mul_add_one`,
  `Papers.arxiv_2508_06598.oddCoeffC_conv_sub_two_mul`,
  `Papers.arxiv_2508_06598.oddCoeffC_conv_sub_two_mul_add_one`: general-index coefficient
  convolution identities for `t = 2u, 2u + 1` and `τ = 2u, 2u + 1` in both parities.
- `Papers.arxiv_2508_06598.general_conv_paper_counterexamples`: concrete counterexamples
  refuting the printed general-`t`/`τ` convolution typos in `main.tex`.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 8.1 (lines
  1855–1858), Section 3 Remark (lines 670–690), Section 4 (lines 825–832, 1019–1038), and Section 5
  (lines 1247–1250, 1316–1321).

## Source notes

- `main.tex:1855–1858`: printed `D = √(b^2 - 4ac)` paired with `n = (-b ± √D)/(2a)` yields `2`
  instead of `3` at `(0, 0, 1)` (`discriminant_sqrt_typo_counterexample`).
- `main.tex:828–829`: the `t = 2u` even convolution omits `2 b_{u-1} b_{u+1}` (`ℓ = 4, u = 2,
  t = 4`: `114048 ≠ 78208`).
- `main.tex:1020–1026`: the `τ = 2u` even convolution omits `2 b_{ℓ-u+1} b_{ℓ-u-1}` (e.g., at
  `ℓ = 4, τ = 4`; see also `evenCoeff_sub_four_paper_counterexample`).
- `main.tex:1035–1037`: the `τ = 2u + 1` even convolution copies the `τ = 2u` indices and omits
  `2 b_{ℓ-u} b_{ℓ-u-1}` (`ℓ = 3, u = 1, t = 4`: `13440 ≠ 19712`).
- `main.tex:1247–1248`: the `t = 2u` odd convolution ends with `+ a_u^2` instead of `+ a_{u-1}^2`
  (`ℓ = 1, u = 1, t = 2`: `80 ≠ 128`, and `ℓ = 3, u = 2, t = 4`: `42240 ≠ 72704`).
-/

public section

namespace Papers.arxiv_2508_06598

open Polynomial
open scoped BigOperators Nat Polynomial

/-! ### Section 8.1: Discriminant square-root typo counterexample -/

/-- Counterexample at `(j, m, k) = (0, 0, 1)` refuting the printed discriminant typo
`D = √(b^2 - 4ac)` paired with `n = (-b ± √D)/(2a)` (`main.tex` lines 1855–1858):
`discriminant 0 0 1 = 16 ≠ √16 = 4`, the positive root `(2 + √16)/2 = 3` solves
`EqualIntervalSumSq 0 0 1 3`, whereas `(2 + √(√16))/2 = 2` fails `EqualIntervalSumSq 0 0 1 2`. -/
theorem discriminant_sqrt_typo_counterexample :
    discriminant 0 0 1 = 16 ∧
      Real.sqrt 16 = 4 ∧
      (discriminant 0 0 1 : ℝ) ≠ Real.sqrt 16 ∧
      ((-(quadCoeffB 0 0 1 : ℝ) + Real.sqrt 16) / (2 * (quadCoeffA 0 : ℝ)) = 3 ∧
        EqualIntervalSumSq 0 0 1 3) ∧
      ((-(quadCoeffB 0 0 1 : ℝ) + Real.sqrt (Real.sqrt 16)) / (2 * (quadCoeffA 0 : ℝ)) = 2 ∧
        ¬ EqualIntervalSumSq 0 0 1 2) := by
  have hD : discriminant 0 0 1 = 16 := by rw [discriminant_def]; norm_num
  have hB : quadCoeffB 0 0 1 = -2 := by rw [quadCoeffB_apply]; norm_num
  have hA : quadCoeffA 0 = 1 := by rw [quadCoeffA_apply]; norm_num
  have hsq16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hD, hsq16, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hD, hsq16]; norm_num
  · rw [hA, hB, hsq16]; norm_num
  · rw [equalIntervalSumSq_mZero_iff 0 (by norm_num) 3]; norm_num
  · rw [hA, hB, hsq16, hsq4]; norm_num
  · rw [equalIntervalSumSq_mZero_iff 0 (by norm_num) 2]; norm_num

/-! ### Section 3 Remark: Generalized `E_i` equations, rigidity, and swapped impossibility -/

/-- Even generalized identity `X A^2 E + 1 = (X + 1) B^2 E = X + j + 1` in `ℚ[X]` realizes the
polynomial square-product factorization `X(X + 1)(X + j)(X + j + 1) = (X(X + 1) A B E)^2`. -/
theorem evenPolyE_quadratic_sq {A B E j : ℚ[X]}
    (h1 : X * A ^ 2 * E + 1 = (X + 1) * B ^ 2 * E) (h2 : X + j + 1 = (X + 1) * B ^ 2 * E) :
    X * (X + 1) * (X + j) * (X + j + 1) = (X * (X + 1) * A * B * E) ^ 2 := by
  have h3 : X + j = X * A ^ 2 * E := by linear_combination h2 - h1
  rw [h2, h3]
  ring

/-- Odd generalized identity `X(X + 1) A^2 E + 1 = B^2 E = X + j + 1` in `ℚ[X]` realizes the
polynomial square-product factorization `X(X + 1)(X + j)(X + j + 1) = (X(X + 1) A B E)^2`. -/
theorem oddPolyE_quadratic_sq {A B E j : ℚ[X]}
    (h1 : X * (X + 1) * A ^ 2 * E + 1 = B ^ 2 * E) (h2 : X + j + 1 = B ^ 2 * E) :
    X * (X + 1) * (X + j) * (X + j + 1) = (X * (X + 1) * A * B * E) ^ 2 := by
  have h3 : X + j = X * (X + 1) * A ^ 2 * E := by linear_combination h2 - h1
  rw [h2, h3]
  ring

/-- Over `ℕ`, both `k A^2 E + 1 = (k + 1) B^2 E` and `k(k + 1) A^2 E + 1 = B^2 E` force `E = 1` and
produce square pairs `(k, j)`. -/
theorem polyE_nat_eq_one :
    (∀ k A B E : ℕ, k * A ^ 2 * E + 1 = (k + 1) * B ^ 2 * E →
      E = 1 ∧ (k + 1 ≤ (k + 1) * B ^ 2 * E →
        IsSquarePair k ((k + 1) * B ^ 2 * E - (k + 1)) ∧
          quadraticNumber k ((k + 1) * B ^ 2 * E - (k + 1)) = (k * (k + 1) * A * B * E) ^ 2)) ∧
      (∀ k A B E : ℕ, k * (k + 1) * A ^ 2 * E + 1 = B ^ 2 * E →
        E = 1 ∧ (k + 1 ≤ B ^ 2 * E →
          IsSquarePair k (B ^ 2 * E - (k + 1)) ∧
            quadraticNumber k (B ^ 2 * E - (k + 1)) = (k * (k + 1) * A * B * E) ^ 2)) := by
  refine ⟨fun k A B E h ↦ ?_, fun k A B E h ↦ ?_⟩
  · have hE : E = 1 := by
      have hdvd1 : E ∣ k * A ^ 2 * E := ⟨k * A ^ 2, by ring⟩
      have hdvd2 : E ∣ k * A ^ 2 * E + 1 := ⟨(k + 1) * B ^ 2, by rw [h]; ring⟩
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hdvd1).mp hdvd2)
    refine ⟨hE, fun hle ↦ ?_⟩
    have hq : quadraticNumber k ((k + 1) * B ^ 2 * E - (k + 1)) =
        (k * (k + 1) * A * B * E) ^ 2 := by
      rw [quadraticNumber_def, show k + ((k + 1) * B ^ 2 * E - (k + 1)) = k * A ^ 2 * E by omega,
        h]
      ring
    exact ⟨(isSquarePair_iff _ _).mpr ⟨_, by rw [hq, sq]⟩, hq⟩
  · have hE : E = 1 := by
      have hdvd1 : E ∣ k * (k + 1) * A ^ 2 * E := ⟨k * (k + 1) * A ^ 2, by ring⟩
      have hdvd2 : E ∣ k * (k + 1) * A ^ 2 * E + 1 := ⟨B ^ 2, by rw [h]; ring⟩
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hdvd1).mp hdvd2)
    refine ⟨hE, fun hle ↦ ?_⟩
    have hq : quadraticNumber k (B ^ 2 * E - (k + 1)) = (k * (k + 1) * A * B * E) ^ 2 := by
      rw [quadraticNumber_def,
        show k + (B ^ 2 * E - (k + 1)) = k * (k + 1) * A ^ 2 * E by omega, h]
      ring
    exact ⟨(isSquarePair_iff _ _).mpr ⟨_, by rw [hq, sq]⟩, hq⟩

private lemma polyE_int_eq_one_of_mul {E Q B : ℤ[X]} (hmul : E * Q = 1)
    (heval : B.eval 0 ^ 2 * E.eval 0 = 1) : E = 1 := by
  have hE0 : E ≠ 0 := fun h ↦ by simp [h] at hmul
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hmul
  have hdeg : E.natDegree = 0 := by
    have h := congr_arg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul hE0 hQ0, Polynomial.natDegree_one] at h
    omega
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  have hc : c * Q.eval 0 = 1 := by
    have h := congr_arg (Polynomial.eval 0) hmul
    simpa using h
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rfl
  · exfalso
    have h0 : B.eval 0 ^ 2 * (-1) = 1 := by simpa using heval
    have hsq : 0 ≤ B.eval 0 ^ 2 := sq_nonneg _
    linarith

/-- Over `ℤ[X]`, `X A^2 E + 1 = (X + 1) B^2 E` forces `E = 1`. -/
theorem evenPolyE_int_eq_one {A B E : ℤ[X]}
    (h : X * A ^ 2 * E + 1 = (X + 1) * B ^ 2 * E) : E = 1 := by
  refine polyE_int_eq_one_of_mul (Q := (X + 1) * B ^ 2 - X * A ^ 2) (B := B)
    (by linear_combination -h) ?_
  have hev := congr_arg (Polynomial.eval 0) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_pow, zero_mul, zero_add] at hev
  linarith

/-- Over `ℤ[X]`, `X(X + 1) A^2 E + 1 = B^2 E` forces `E = 1`. -/
theorem oddPolyE_int_eq_one {A B E : ℤ[X]}
    (h : X * (X + 1) * A ^ 2 * E + 1 = B ^ 2 * E) : E = 1 := by
  refine polyE_int_eq_one_of_mul (Q := B ^ 2 - X * (X + 1) * A ^ 2) (B := B)
    (by linear_combination -h) ?_
  have hev := congr_arg (Polynomial.eval 0) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_pow, zero_mul, zero_add] at hev
  linarith

/-- Over `ℚ[X]`, both `E`-generalized polynomial identities force `E` to be a nonzero constant
`C ((B.eval 0 ^ 2)⁻¹)`. -/
theorem polyE_rat_isUnit :
    (∀ A B E : ℚ[X], X * A ^ 2 * E + 1 = (X + 1) * B ^ 2 * E →
      IsUnit E ∧ E = C ((B.eval 0 ^ 2)⁻¹)) ∧
      (∀ A B E : ℚ[X], X * (X + 1) * A ^ 2 * E + 1 = B ^ 2 * E →
        IsUnit E ∧ E = C ((B.eval 0 ^ 2)⁻¹)) := by
  have aux : ∀ {Q B E : ℚ[X]}, E * Q = 1 → B.eval 0 ^ 2 * E.eval 0 = 1 →
      IsUnit E ∧ E = C ((B.eval 0 ^ 2)⁻¹) := by
    intro Q B E hmul hev
    have hE0 : E ≠ 0 := fun h ↦ by simp [h] at hmul
    have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hmul
    have hdeg : E.natDegree = 0 := by
      have h := congr_arg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul hE0 hQ0, Polynomial.natDegree_one] at h
      omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have hc : B.eval 0 ^ 2 * c = 1 := by simpa using hev
    have hc_eq : c = (B.eval 0 ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hc
    have hunit : IsUnit (C c) := ⟨⟨C c, C (B.eval 0 ^ 2), by
      rw [← C_mul, mul_comm, hc, C_1], by rw [← C_mul, hc, C_1]⟩, rfl⟩
    exact ⟨hunit, by rw [hc_eq]⟩
  refine ⟨fun A B E h ↦ aux (Q := (X + 1) * B ^ 2 - X * A ^ 2) (by linear_combination -h) ?_,
    fun A B E h ↦ aux (Q := B ^ 2 - X * (X + 1) * A ^ 2) (by linear_combination -h) ?_⟩
  · have hev := congr_arg (Polynomial.eval 0) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, zero_mul, zero_add] at hev
    linarith
  · have hev := congr_arg (Polynomial.eval 0) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, zero_mul, zero_add] at hev
    linarith

/-- Over `ℝ[X]`, swapping the `X` and `X + 1` (or `X(X + 1)` and `1`) polynomial roles in
`(X + 1) A^2 E + 1 = X B^2 E` or `A^2 E + 1 = X(X + 1) B^2 E` has no solutions whenever
`0 ≤ E.eval 0` (in particular for `E = 1`). -/
theorem swapped_poly_impossibility :
    (¬ ∃ A B : ℝ[X], (X + 1) * A ^ 2 + 1 = X * B ^ 2) ∧
      (¬ ∃ A B : ℝ[X], A ^ 2 + 1 = X * (X + 1) * B ^ 2) ∧
      (∀ E : ℝ[X], 0 ≤ E.eval 0 →
        ¬ ∃ A B : ℝ[X], (X + 1) * A ^ 2 * E + 1 = X * B ^ 2 * E) ∧
      (∀ E : ℝ[X], 0 ≤ E.eval 0 →
        ¬ ∃ A B : ℝ[X], A ^ 2 * E + 1 = X * (X + 1) * B ^ 2 * E) := by
  refine ⟨?_, ?_, fun E hE ↦ ?_, fun E hE ↦ ?_⟩
  · rintro ⟨A, B, h⟩
    have hev := congr_arg (Polynomial.eval 0) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, zero_add, one_mul, zero_mul] at hev
    nlinarith [sq_nonneg (A.eval 0)]
  · rintro ⟨A, B, h⟩
    have hev := congr_arg (Polynomial.eval 0) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, zero_mul] at hev
    nlinarith [sq_nonneg (A.eval 0)]
  · rintro ⟨A, B, h⟩
    have hev := congr_arg (Polynomial.eval 0) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, zero_add, one_mul, zero_mul] at hev
    nlinarith [mul_nonneg (sq_nonneg (A.eval 0)) hE]
  · rintro ⟨A, B, h⟩
    have hev := congr_arg (Polynomial.eval 0) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, zero_mul] at hev
    nlinarith [mul_nonneg (sq_nonneg (A.eval 0)) hE]

/-! ### Private pairing and convolution helpers -/

private lemma sum_antidiagonal_range (m : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ x ∈ Finset.antidiagonal m, f x.1 x.2 = ∑ k ∈ Finset.range (m + 1), f k (m - k) := by
  refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [Finset.mem_range]
    omega
  · intro x hx y hy hxy
    rw [Finset.mem_antidiagonal] at hx hy
    exact Prod.ext hxy (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨(k, m - k), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [show m - x.1 = x.2 by omega]

private lemma sum_range_reflect_local (u : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ Finset.range u, g (u - 1 - k) = ∑ k ∈ Finset.range u, g k := by
  refine Finset.sum_bij (fun k _ ↦ u - 1 - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨u - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩

private lemma sum_pair_even (f : ℕ → ℚ) (u : ℕ) :
    ∑ k ∈ Finset.range (2 * u + 1), f k * f (2 * u - k) =
      (∑ k ∈ Finset.range u, 2 * f k * f (2 * u - k)) + f u ^ 2 := by
  rw [show 2 * u + 1 = u + (u + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ']
  have hrefl : ∑ k ∈ Finset.range u, f (u + (k + 1)) * f (2 * u - (u + (k + 1))) =
      ∑ k ∈ Finset.range u, f k * f (2 * u - k) := by
    rw [← sum_range_reflect_local u (fun k ↦ f (u + (k + 1)) * f (2 * u - (u + (k + 1))))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hku : k < u := Finset.mem_range.mp hk
    rw [show u + (u - 1 - k + 1) = 2 * u - k by omega,
      show 2 * u - (2 * u - k) = k by omega, mul_comm]
  rw [hrefl]
  have hadd : (∑ k ∈ Finset.range u, f k * f (2 * u - k)) +
      (∑ k ∈ Finset.range u, f k * f (2 * u - k)) =
      ∑ k ∈ Finset.range u, 2 * f k * f (2 * u - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [add_zero, show 2 * u - u = u by omega, ← sq]
  linarith

private lemma sum_pair_odd (f : ℕ → ℚ) (u : ℕ) :
    ∑ k ∈ Finset.range (2 * u + 2), f k * f (2 * u + 1 - k) =
      ∑ k ∈ Finset.range (u + 1), 2 * f k * f (2 * u + 1 - k) := by
  rw [show 2 * u + 2 = (u + 1) + (u + 1) by omega, Finset.sum_range_add]
  have hrefl : ∑ k ∈ Finset.range (u + 1), f (u + 1 + k) * f (2 * u + 1 - (u + 1 + k)) =
      ∑ k ∈ Finset.range (u + 1), f k * f (2 * u + 1 - k) := by
    rw [← sum_range_reflect_local (u + 1)
      (fun k ↦ f (u + 1 + k) * f (2 * u + 1 - (u + 1 + k)))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hku : k < u + 1 := Finset.mem_range.mp hk
    rw [show u + 1 + (u + 1 - 1 - k) = 2 * u + 1 - k by omega,
      show 2 * u + 1 - (2 * u + 1 - k) = k by omega, mul_comm]
  rw [hrefl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma coeff_sq_range (p : ℚ[X]) (m : ℕ) :
    (p ^ 2).coeff m = ∑ k ∈ Finset.range (m + 1), p.coeff k * p.coeff (m - k) := by
  rw [sq, Polynomial.coeff_mul, sum_antidiagonal_range m (fun i j ↦ p.coeff i * p.coeff j)]

private lemma coeff_sq_two_mul_sub_local {p : ℚ[X]} {d s : ℕ} (hs : s ≤ d)
    (hzero : ∀ t, d < t → p.coeff t = 0) :
    (p ^ 2).coeff (2 * d - s) =
      ∑ j ∈ Finset.range (s + 1), p.coeff (d - j) * p.coeff (d - (s - j)) := by
  rw [sq, Polynomial.coeff_mul]
  have hfilter :
      ∑ x ∈ Finset.antidiagonal (2 * d - s), p.coeff x.1 * p.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal (2 * d - s)).filter (fun x ↦ x.1 ≤ d ∧ x.2 ≤ d),
          p.coeff x.1 * p.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x.1 ≤ d ∧ x.2 ≤ d
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      rcases (by omega : d < x.1 ∨ d < x.2) with h1 | h2
      · rw [hzero x.1 h1, zero_mul]
      · rw [hzero x.2 h2, mul_zero]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun j _ ↦ (d - j, d - (s - j))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega
  · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂
    have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    refine ⟨d - x.1, Finset.mem_range.mpr (by omega), Prod.ext (by omega) (by omega)⟩

private lemma evenCoeffC_conv_A_local {ℓ s : ℕ} (hs : s ≤ ℓ) (hpos : 1 ≤ 2 * ℓ + 1 - s) :
    evenCoeffC ℓ (2 * ℓ + 1 - s) =
      ∑ j ∈ Finset.range (s + 1), evenCoeffA ℓ (ℓ - j) * evenCoeffA ℓ (ℓ - (s - j)) := by
  have hid := congr_arg (fun p ↦ p.coeff (2 * ℓ + 1 - s))
    ((evenPolyA_sq_identity ℓ).trans (evenPolyB_sq_eq_evenPolyC ℓ))
  have h1 : (1 : ℚ[X]).coeff (2 * ℓ + 1 - s) = 0 := by
    rw [Polynomial.coeff_one]; simp [show 2 * ℓ + 1 - s ≠ 0 by omega]
  have hX : (X * (evenPolyA ℓ) ^ 2 + 1).coeff (2 * ℓ + 1 - s) =
      ((evenPolyA ℓ) ^ 2).coeff (2 * ℓ - s) := by
    have ht : 2 * ℓ + 1 - s = (2 * ℓ - s) + 1 := by omega
    rw [Polynomial.coeff_add, h1, add_zero, ht, Polynomial.coeff_X_mul]
  rw [← coeff_evenPolyC, ← hid, hX]
  rw [coeff_sq_two_mul_sub_local hs (fun t ht ↦ by rw [coeff_evenPolyA, evenCoeffA_of_gt ht])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_evenPolyA, coeff_evenPolyA]

private lemma evenCoeffC_conv_B_local {ℓ s : ℕ} (hs : 1 ≤ s) (hsℓ : s ≤ ℓ) :
    evenCoeffC ℓ (2 * ℓ + 1 - s) =
      (∑ j ∈ Finset.range (s + 1), evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - (s - j))) +
        (∑ j ∈ Finset.range s, evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - (s - 1 - j))) := by
  have hid := congr_arg (fun p ↦ p.coeff (2 * ℓ + 1 - s)) (evenPolyB_sq_eq_evenPolyC ℓ)
  have hX : ((X + 1) * (evenPolyB ℓ) ^ 2).coeff (2 * ℓ + 1 - s) =
      ((evenPolyB ℓ) ^ 2).coeff (2 * ℓ - s) + ((evenPolyB ℓ) ^ 2).coeff (2 * ℓ - (s - 1)) := by
    have ht : 2 * ℓ + 1 - s = (2 * ℓ - s) + 1 := by omega
    have ht' : 2 * ℓ + 1 - s = 2 * ℓ - (s - 1) := by omega
    rw [add_mul, one_mul, Polynomial.coeff_add, ht, Polynomial.coeff_X_mul, ← ht, ht']
  rw [← coeff_evenPolyC, ← hid, hX]
  have hz : ∀ t, ℓ < t → (evenPolyB ℓ).coeff t = 0 := fun t ht ↦ by
    rw [coeff_evenPolyB, evenCoeffB_of_gt ht]
  rw [coeff_sq_two_mul_sub_local hsℓ hz, coeff_sq_two_mul_sub_local (by omega : s - 1 ≤ ℓ) hz,
    show s - 1 + 1 = s by omega]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> rw [coeff_evenPolyB, coeff_evenPolyB]

private lemma oddCoeffC_conv_B_local {ℓ s : ℕ} (hs : s ≤ ℓ + 1) :
    oddCoeffC ℓ (2 * (ℓ + 1) - s) =
      ∑ j ∈ Finset.range (s + 1), oddCoeffB ℓ (ℓ + 1 - j) * oddCoeffB ℓ (ℓ + 1 - (s - j)) := by
  have hid := congr_arg (fun p ↦ p.coeff (2 * (ℓ + 1) - s)) (oddPolyB_sq_eq_oddPolyC ℓ)
  rw [← coeff_oddPolyC, ← hid,
    coeff_sq_two_mul_sub_local hs (fun t ht ↦ by rw [coeff_oddPolyB, oddCoeffB_of_gt ht])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_oddPolyB, coeff_oddPolyB]

private lemma oddCoeffC_conv_A_local {ℓ s : ℕ} (hs : 1 ≤ s) (hsℓ : s ≤ ℓ) :
    oddCoeffC ℓ (2 * (ℓ + 1) - s) =
      (∑ j ∈ Finset.range (s + 1), oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - (s - j))) +
        (∑ j ∈ Finset.range s, oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - (s - 1 - j))) := by
  have hid := congr_arg (fun p ↦ p.coeff (2 * (ℓ + 1) - s))
    ((oddPolyA_sq_identity ℓ).trans (oddPolyB_sq_eq_oddPolyC ℓ))
  have h1 : (1 : ℚ[X]).coeff (2 * (ℓ + 1) - s) = 0 := by
    rw [Polynomial.coeff_one]; simp [show 2 * (ℓ + 1) - s ≠ 0 by omega]
  have hrew : X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 =
      (oddPolyA ℓ) ^ 2 * X ^ 2 + (oddPolyA ℓ) ^ 2 * X + 1 := by ring
  have hX : (X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1).coeff (2 * (ℓ + 1) - s) =
      ((oddPolyA ℓ) ^ 2).coeff (2 * ℓ - s) + ((oddPolyA ℓ) ^ 2).coeff (2 * ℓ - (s - 1)) := by
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_add, h1, add_zero,
      show 2 * (ℓ + 1) - s = (2 * ℓ - s) + 2 by omega, Polynomial.coeff_mul_X_pow,
      show (2 * ℓ - s) + 2 = (2 * ℓ - (s - 1)) + 1 by omega, Polynomial.coeff_mul_X]
  rw [← coeff_oddPolyC, ← hid, hX]
  have hz : ∀ t, ℓ < t → (oddPolyA ℓ).coeff t = 0 := fun t ht ↦ by
    rw [coeff_oddPolyA, oddCoeffA_of_gt ht]
  rw [coeff_sq_two_mul_sub_local hsℓ hz, coeff_sq_two_mul_sub_local (by omega : s - 1 ≤ ℓ) hz,
    show s - 1 + 1 = s by omega]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> rw [coeff_oddPolyA, coeff_oddPolyA]

/-! ### General-index (`t = 2u, 2u + 1` and `τ = 2u, 2u + 1`) convolution identities -/

/-- General even-degree (`t = 2u`, `1 ≤ u`) coefficient convolution identities for even
`i = 2ℓ`: both the `A`-convolution and the repaired `B`-convolution (including `2 b_{u-1} b_{u+1}`)
equal `evenCoeffC ℓ (2 * u)`. -/
theorem evenCoeffC_conv_two_mul {ℓ u : ℕ} (hu : 1 ≤ u) :
    (∑ k ∈ Finset.range u, 2 * evenCoeffA ℓ k * evenCoeffA ℓ (2 * u - 1 - k)) =
        evenCoeffC ℓ (2 * u) ∧
      (∑ k ∈ Finset.range u,
          (2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - 1 - k) +
            2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - k))) +
          evenCoeffB ℓ u ^ 2 =
        evenCoeffC ℓ (2 * u) := by
  have hidA := congr_arg (fun p ↦ p.coeff (2 * u))
    ((evenPolyA_sq_identity ℓ).trans (evenPolyB_sq_eq_evenPolyC ℓ))
  have hidB := congr_arg (fun p ↦ p.coeff (2 * u)) (evenPolyB_sq_eq_evenPolyC ℓ)
  have h1 : (1 : ℚ[X]).coeff (2 * u) = 0 := by
    rw [Polynomial.coeff_one]
    simp [show 2 * u ≠ 0 by omega]
  have hA : (X * (evenPolyA ℓ) ^ 2 + 1).coeff (2 * u) =
      ∑ k ∈ Finset.range u, 2 * evenCoeffA ℓ k * evenCoeffA ℓ (2 * u - 1 - k) := by
    conv_lhs =>
      rw [Polynomial.coeff_add, h1, add_zero, show 2 * u = (2 * u - 1) + 1 by omega,
        Polynomial.coeff_X_mul, coeff_sq_range, show 2 * u - 1 + 1 = 2 * (u - 1) + 2 by omega,
        show 2 * u - 1 = 2 * (u - 1) + 1 by omega,
        sum_pair_odd (fun k ↦ (evenPolyA ℓ).coeff k) (u - 1), show u - 1 + 1 = u by omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_evenPolyA, coeff_evenPolyA, show 2 * (u - 1) + 1 = 2 * u - 1 by omega]
  have hB : ((X + 1) * (evenPolyB ℓ) ^ 2).coeff (2 * u) =
      (∑ k ∈ Finset.range u,
          (2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - 1 - k) +
            2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - k))) +
        evenCoeffB ℓ u ^ 2 := by
    conv_lhs =>
      rw [add_mul, one_mul, Polynomial.coeff_add, show 2 * u = (2 * u - 1) + 1 by omega,
        Polynomial.coeff_X_mul, show (2 * u - 1) + 1 = 2 * u by omega, coeff_sq_range,
        coeff_sq_range, show 2 * u - 1 + 1 = 2 * (u - 1) + 2 by omega,
        show 2 * u - 1 = 2 * (u - 1) + 1 by omega,
        sum_pair_odd (fun k ↦ (evenPolyB ℓ).coeff k) (u - 1),
        sum_pair_even (fun k ↦ (evenPolyB ℓ).coeff k) u, show u - 1 + 1 = u by omega]
    have hodd :
        ∑ k ∈ Finset.range u,
            2 * (evenPolyB ℓ).coeff k * (evenPolyB ℓ).coeff (2 * (u - 1) + 1 - k) =
          ∑ k ∈ Finset.range u, 2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - 1 - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_evenPolyB, coeff_evenPolyB, show 2 * (u - 1) + 1 = 2 * u - 1 by omega]
    rw [hodd]
    simp only [coeff_evenPolyB]
    rw [← add_assoc, ← Finset.sum_add_distrib]
  rw [coeff_evenPolyC] at hidA hidB
  exact ⟨hA.symm.trans hidA, hB.symm.trans hidB⟩

/-- General odd-degree (`t = 2u + 1`) coefficient convolution identities for even `i = 2ℓ`: both
the `A`-convolution and the `B`-convolution equal `evenCoeffC ℓ (2 * u + 1)`. -/
theorem evenCoeffC_conv_two_mul_add_one (ℓ u : ℕ) :
    (∑ k ∈ Finset.range u, 2 * evenCoeffA ℓ k * evenCoeffA ℓ (2 * u - k)) +
          evenCoeffA ℓ u ^ 2 =
        evenCoeffC ℓ (2 * u + 1) ∧
      (∑ k ∈ Finset.range u,
          (2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u + 1 - k) +
            2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - k))) +
          (2 * evenCoeffB ℓ u * evenCoeffB ℓ (u + 1) + evenCoeffB ℓ u ^ 2) =
        evenCoeffC ℓ (2 * u + 1) := by
  have hidA := congr_arg (fun p ↦ p.coeff (2 * u + 1))
    ((evenPolyA_sq_identity ℓ).trans (evenPolyB_sq_eq_evenPolyC ℓ))
  have hidB := congr_arg (fun p ↦ p.coeff (2 * u + 1)) (evenPolyB_sq_eq_evenPolyC ℓ)
  have h1 : (1 : ℚ[X]).coeff (2 * u + 1) = 0 := by rw [Polynomial.coeff_one]; simp
  have hA : (X * (evenPolyA ℓ) ^ 2 + 1).coeff (2 * u + 1) =
      (∑ k ∈ Finset.range u, 2 * evenCoeffA ℓ k * evenCoeffA ℓ (2 * u - k)) +
        evenCoeffA ℓ u ^ 2 := by
    rw [Polynomial.coeff_add, h1, add_zero, Polynomial.coeff_X_mul, coeff_sq_range,
      sum_pair_even (fun k ↦ (evenPolyA ℓ).coeff k) u]
    simp only [coeff_evenPolyA]
  have hB : ((X + 1) * (evenPolyB ℓ) ^ 2).coeff (2 * u + 1) =
      (∑ k ∈ Finset.range u,
          (2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u + 1 - k) +
            2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - k))) +
        (2 * evenCoeffB ℓ u * evenCoeffB ℓ (u + 1) + evenCoeffB ℓ u ^ 2) := by
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_sq_range,
      coeff_sq_range, sum_pair_even (fun k ↦ (evenPolyB ℓ).coeff k) u,
      show 2 * u + 1 + 1 = 2 * u + 2 by omega,
      sum_pair_odd (fun k ↦ (evenPolyB ℓ).coeff k) u, Finset.sum_range_succ,
      show 2 * u + 1 - u = u + 1 by omega]
    simp only [coeff_evenPolyB]
    have hswap :
        (∑ k ∈ Finset.range u, 2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u + 1 - k)) +
            ∑ k ∈ Finset.range u, 2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - k) =
          ∑ k ∈ Finset.range u,
            (2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u + 1 - k) +
              2 * evenCoeffB ℓ k * evenCoeffB ℓ (2 * u - k)) := by
      rw [← Finset.sum_add_distrib]
    linarith
  rw [coeff_evenPolyC] at hidA hidB
  exact ⟨hA.symm.trans hidA, hB.symm.trans hidB⟩

/-- General even-offset (`τ = 2u`, `1 ≤ u`, `2 * u ≤ ℓ`) near-leading convolution identities for
even `i = 2ℓ`: both the `A`-convolution and the repaired `B`-convolution (including
`2 b_{ℓ-u+1} b_{ℓ-u-1}`) equal `evenCoeffC ℓ (2 * ℓ + 1 - 2 * u)`. -/
theorem evenCoeffC_conv_sub_two_mul {ℓ u : ℕ} (hu : 1 ≤ u) (hℓ : 2 * u ≤ ℓ) :
    (∑ j ∈ Finset.range u, 2 * evenCoeffA ℓ (ℓ - j) * evenCoeffA ℓ (ℓ - 2 * u + j)) +
          evenCoeffA ℓ (ℓ - u) ^ 2 =
        evenCoeffC ℓ (2 * ℓ + 1 - 2 * u) ∧
      (∑ j ∈ Finset.range u,
          (2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + 1 + j) +
            2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + j))) +
          evenCoeffB ℓ (ℓ - u) ^ 2 =
        evenCoeffC ℓ (2 * ℓ + 1 - 2 * u) := by
  have hcA := evenCoeffC_conv_A_local (ℓ := ℓ) (s := 2 * u) hℓ (by omega)
  have hcB := evenCoeffC_conv_B_local (ℓ := ℓ) (s := 2 * u) (by omega) hℓ
  rw [sum_pair_even (fun j ↦ evenCoeffA ℓ (ℓ - j)) u] at hcA
  have hA_sum :
      ∑ j ∈ Finset.range u, 2 * evenCoeffA ℓ (ℓ - j) * evenCoeffA ℓ (ℓ - (2 * u - j)) =
        ∑ j ∈ Finset.range u, 2 * evenCoeffA ℓ (ℓ - j) * evenCoeffA ℓ (ℓ - 2 * u + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * u - j) = ℓ - 2 * u + j by omega]
  rw [hA_sum] at hcA
  rw [sum_pair_even (fun j ↦ evenCoeffB ℓ (ℓ - j)) u] at hcB
  have hB_sum1 :
      ∑ j ∈ Finset.range u, 2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - (2 * u - j)) =
        ∑ j ∈ Finset.range u, 2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * u - j) = ℓ - 2 * u + j by omega]
  have hB_sum2 :
      ∑ j ∈ Finset.range (2 * u),
          evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - (2 * u - 1 - j)) =
        ∑ j ∈ Finset.range u, 2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + 1 + j) := by
    conv_lhs =>
      rw [show 2 * u = 2 * (u - 1) + 2 by omega]
      simp only [show 2 * (u - 1) + 2 - 1 = 2 * (u - 1) + 1 by omega]
      rw [sum_pair_odd (fun j ↦ evenCoeffB ℓ (ℓ - j)) (u - 1), show u - 1 + 1 = u by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * (u - 1) + 1 - j) = ℓ - 2 * u + 1 + j by omega]
  rw [hB_sum1, hB_sum2] at hcB
  have hsum :
      (∑ j ∈ Finset.range u, 2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + 1 + j)) +
          ∑ j ∈ Finset.range u, 2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + j) =
        ∑ j ∈ Finset.range u,
          (2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + 1 + j) +
            2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + j)) := by
    rw [← Finset.sum_add_distrib]
  exact ⟨hcA.symm, by linarith⟩

/-- General odd-offset (`τ = 2u + 1`, `2 * u + 1 ≤ ℓ`) near-leading convolution identities for
even `i = 2ℓ`: both the `A`-convolution and the repaired `B`-convolution equal
`evenCoeffC ℓ (2 * ℓ - 2 * u)`. -/
theorem evenCoeffC_conv_sub_two_mul_add_one {ℓ u : ℕ} (hℓ : 2 * u + 1 ≤ ℓ) :
    (∑ j ∈ Finset.range (u + 1),
          2 * evenCoeffA ℓ (ℓ - j) * evenCoeffA ℓ (ℓ - 2 * u - 1 + j)) =
        evenCoeffC ℓ (2 * ℓ - 2 * u) ∧
      (∑ j ∈ Finset.range u,
          (2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + j) +
            2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u - 1 + j))) +
          (2 * evenCoeffB ℓ (ℓ - u) * evenCoeffB ℓ (ℓ - u - 1) + evenCoeffB ℓ (ℓ - u) ^ 2) =
        evenCoeffC ℓ (2 * ℓ - 2 * u) := by
  have hcA := evenCoeffC_conv_A_local (ℓ := ℓ) (s := 2 * u + 1) hℓ (by omega)
  have hcB := evenCoeffC_conv_B_local (ℓ := ℓ) (s := 2 * u + 1) (by omega) hℓ
  rw [show 2 * ℓ + 1 - (2 * u + 1) = 2 * ℓ - 2 * u by omega] at hcA hcB
  rw [show 2 * u + 1 + 1 = 2 * u + 2 by omega,
    sum_pair_odd (fun j ↦ evenCoeffA ℓ (ℓ - j)) u] at hcA
  have hA_sum :
      ∑ j ∈ Finset.range (u + 1),
          2 * evenCoeffA ℓ (ℓ - j) * evenCoeffA ℓ (ℓ - (2 * u + 1 - j)) =
        ∑ j ∈ Finset.range (u + 1),
          2 * evenCoeffA ℓ (ℓ - j) * evenCoeffA ℓ (ℓ - 2 * u - 1 + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u + 1 := Finset.mem_range.mp hj
    rw [show ℓ - (2 * u + 1 - j) = ℓ - 2 * u - 1 + j by omega]
  rw [hA_sum] at hcA
  rw [show 2 * u + 1 + 1 = 2 * u + 2 by omega,
    sum_pair_odd (fun j ↦ evenCoeffB ℓ (ℓ - j)) u,
    show 2 * u + 1 - 1 = 2 * u by omega,
    sum_pair_even (fun j ↦ evenCoeffB ℓ (ℓ - j)) u, Finset.sum_range_succ] at hcB
  have hB_sum1 :
      ∑ j ∈ Finset.range u,
          2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - (2 * u + 1 - j)) =
        ∑ j ∈ Finset.range u,
          2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u - 1 + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * u + 1 - j) = ℓ - 2 * u - 1 + j by omega]
  have hB_sum2 :
      ∑ j ∈ Finset.range u,
          2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - (2 * u - j)) =
        ∑ j ∈ Finset.range u,
          2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * u - j) = ℓ - 2 * u + j by omega]
  rw [hB_sum1, hB_sum2, show ℓ - (2 * u + 1 - u) = ℓ - u - 1 by omega] at hcB
  have hsum :
      (∑ j ∈ Finset.range u, 2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + j)) +
          ∑ j ∈ Finset.range u, 2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u - 1 + j) =
        ∑ j ∈ Finset.range u,
          (2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u + j) +
            2 * evenCoeffB ℓ (ℓ - j) * evenCoeffB ℓ (ℓ - 2 * u - 1 + j)) := by
    rw [← Finset.sum_add_distrib]
  exact ⟨hcA.symm, by linarith⟩

/-- General even-degree (`t = 2u`, `1 ≤ u`) coefficient convolution identities for odd
`i = 2ℓ + 1`: both the repaired `A`-convolution (ending with `+ a_{u-1}^2` rather than `+ a_u^2`)
and the `B`-convolution equal `oddCoeffC ℓ (2 * u)`. -/
theorem oddCoeffC_conv_two_mul {ℓ u : ℕ} (hu : 1 ≤ u) :
    (∑ k ∈ Finset.range (u - 1),
          (2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 1 - k) +
            2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 2 - k))) +
          (2 * oddCoeffA ℓ (u - 1) * oddCoeffA ℓ u + oddCoeffA ℓ (u - 1) ^ 2) =
        oddCoeffC ℓ (2 * u) ∧
      (∑ k ∈ Finset.range u, 2 * oddCoeffB ℓ k * oddCoeffB ℓ (2 * u - k)) + oddCoeffB ℓ u ^ 2 =
        oddCoeffC ℓ (2 * u) := by
  have hidA := congr_arg (fun p ↦ p.coeff (2 * u))
    ((oddPolyA_sq_identity ℓ).trans (oddPolyB_sq_eq_oddPolyC ℓ))
  have hidB := congr_arg (fun p ↦ p.coeff (2 * u)) (oddPolyB_sq_eq_oddPolyC ℓ)
  have h1 : (1 : ℚ[X]).coeff (2 * u) = 0 := by
    rw [Polynomial.coeff_one]; simp [show 2 * u ≠ 0 by omega]
  have hrew : X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 =
      (oddPolyA ℓ) ^ 2 * X ^ 2 + (oddPolyA ℓ) ^ 2 * X + 1 := by ring
  have hA : (X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1).coeff (2 * u) =
      (∑ k ∈ Finset.range (u - 1),
          (2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 1 - k) +
            2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 2 - k))) +
        (2 * oddCoeffA ℓ (u - 1) * oddCoeffA ℓ u + oddCoeffA ℓ (u - 1) ^ 2) := by
    conv_lhs =>
      rw [hrew, Polynomial.coeff_add, Polynomial.coeff_add, h1, add_zero,
        show 2 * u = (2 * u - 2) + 2 by omega, Polynomial.coeff_mul_X_pow,
        show 2 * u - 2 + 2 = (2 * u - 1) + 1 by omega, Polynomial.coeff_mul_X,
        coeff_sq_range, coeff_sq_range,
        show 2 * u - 2 + 1 = 2 * (u - 1) + 1 by omega,
        show 2 * u - 2 = 2 * (u - 1) by omega,
        show 2 * u - 1 + 1 = 2 * (u - 1) + 2 by omega,
        show 2 * u - 1 = 2 * (u - 1) + 1 by omega,
        sum_pair_even (fun k ↦ (oddPolyA ℓ).coeff k) (u - 1),
        sum_pair_odd (fun k ↦ (oddPolyA ℓ).coeff k) (u - 1),
        Finset.sum_range_succ, show 2 * (u - 1) + 1 - (u - 1) = u by omega]
    simp only [coeff_oddPolyA]
    have hsum :
        (∑ k ∈ Finset.range (u - 1),
            2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * (u - 1) + 1 - k)) +
            ∑ k ∈ Finset.range (u - 1),
              2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * (u - 1) - k) =
          ∑ k ∈ Finset.range (u - 1),
            (2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 1 - k) +
              2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 2 - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 * (u - 1) + 1 = 2 * u - 1 by omega, show 2 * (u - 1) = 2 * u - 2 by omega]
    linarith
  have hB : ((oddPolyB ℓ) ^ 2).coeff (2 * u) =
      (∑ k ∈ Finset.range u, 2 * oddCoeffB ℓ k * oddCoeffB ℓ (2 * u - k)) + oddCoeffB ℓ u ^ 2 := by
    rw [coeff_sq_range, sum_pair_even (fun k ↦ (oddPolyB ℓ).coeff k) u]
    simp only [coeff_oddPolyB]
  rw [coeff_oddPolyC] at hidA hidB
  exact ⟨hA.symm.trans hidA, hB.symm.trans hidB⟩

/-- General odd-degree (`t = 2u + 1`, `1 ≤ u`) coefficient convolution identities for odd
`i = 2ℓ + 1`: both the `A`-convolution and the `B`-convolution equal `oddCoeffC ℓ (2 * u + 1)`. -/
theorem oddCoeffC_conv_two_mul_add_one {ℓ u : ℕ} (hu : 1 ≤ u) :
    (∑ k ∈ Finset.range u,
          (2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - k) +
            2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 1 - k))) +
          oddCoeffA ℓ u ^ 2 =
        oddCoeffC ℓ (2 * u + 1) ∧
      (∑ k ∈ Finset.range (u + 1), 2 * oddCoeffB ℓ k * oddCoeffB ℓ (2 * u + 1 - k)) =
        oddCoeffC ℓ (2 * u + 1) := by
  have hidA := congr_arg (fun p ↦ p.coeff (2 * u + 1))
    ((oddPolyA_sq_identity ℓ).trans (oddPolyB_sq_eq_oddPolyC ℓ))
  have hidB := congr_arg (fun p ↦ p.coeff (2 * u + 1)) (oddPolyB_sq_eq_oddPolyC ℓ)
  have h1 : (1 : ℚ[X]).coeff (2 * u + 1) = 0 := by rw [Polynomial.coeff_one]; simp
  have hrew : X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 =
      (oddPolyA ℓ) ^ 2 * X ^ 2 + (oddPolyA ℓ) ^ 2 * X + 1 := by ring
  have hA : (X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1).coeff (2 * u + 1) =
      (∑ k ∈ Finset.range u,
          (2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - k) +
            2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 1 - k))) +
        oddCoeffA ℓ u ^ 2 := by
    conv_lhs =>
      rw [hrew, Polynomial.coeff_add, Polynomial.coeff_add, h1, add_zero,
        show 2 * u + 1 = (2 * u - 1) + 2 by omega, Polynomial.coeff_mul_X_pow,
        show (2 * u - 1) + 2 = 2 * u + 1 by omega, Polynomial.coeff_mul_X,
        coeff_sq_range, coeff_sq_range,
        show 2 * u - 1 + 1 = 2 * (u - 1) + 2 by omega,
        show 2 * u - 1 = 2 * (u - 1) + 1 by omega,
        sum_pair_odd (fun k ↦ (oddPolyA ℓ).coeff k) (u - 1),
        sum_pair_even (fun k ↦ (oddPolyA ℓ).coeff k) u, show u - 1 + 1 = u by omega]
    simp only [coeff_oddPolyA]
    have hsum :
        (∑ k ∈ Finset.range u, 2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - k)) +
            ∑ k ∈ Finset.range u, 2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * (u - 1) + 1 - k) =
          ∑ k ∈ Finset.range u,
            (2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - k) +
              2 * oddCoeffA ℓ k * oddCoeffA ℓ (2 * u - 1 - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 * (u - 1) + 1 = 2 * u - 1 by omega]
    linarith
  have hB : ((oddPolyB ℓ) ^ 2).coeff (2 * u + 1) =
      ∑ k ∈ Finset.range (u + 1), 2 * oddCoeffB ℓ k * oddCoeffB ℓ (2 * u + 1 - k) := by
    rw [coeff_sq_range, show 2 * u + 1 + 1 = 2 * u + 2 by omega,
      sum_pair_odd (fun k ↦ (oddPolyB ℓ).coeff k) u]
    simp only [coeff_oddPolyB]
  rw [coeff_oddPolyC] at hidA hidB
  exact ⟨hA.symm.trans hidA, hB.symm.trans hidB⟩

/-- General even-offset (`τ = 2u`, `1 ≤ u`, `2 * u ≤ ℓ`) near-leading convolution identities for
odd `i = 2ℓ + 1`: both the `B`-convolution and the `A`-convolution equal
`oddCoeffC ℓ (2 * (ℓ + 1) - 2 * u)`. -/
theorem oddCoeffC_conv_sub_two_mul {ℓ u : ℕ} (hu : 1 ≤ u) (hℓ : 2 * u ≤ ℓ) :
    (∑ j ∈ Finset.range u,
          2 * oddCoeffB ℓ (ℓ + 1 - j) * oddCoeffB ℓ (ℓ + 1 - 2 * u + j)) +
          oddCoeffB ℓ (ℓ + 1 - u) ^ 2 =
        oddCoeffC ℓ (2 * (ℓ + 1) - 2 * u) ∧
      (∑ j ∈ Finset.range u,
          (2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + 1 + j) +
            2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + j))) +
          oddCoeffA ℓ (ℓ - u) ^ 2 =
        oddCoeffC ℓ (2 * (ℓ + 1) - 2 * u) := by
  have hcB := oddCoeffC_conv_B_local (ℓ := ℓ) (s := 2 * u) (by omega)
  have hcA := oddCoeffC_conv_A_local (ℓ := ℓ) (s := 2 * u) (by omega) hℓ
  rw [sum_pair_even (fun j ↦ oddCoeffB ℓ (ℓ + 1 - j)) u] at hcB
  have hB_sum :
      ∑ j ∈ Finset.range u, 2 * oddCoeffB ℓ (ℓ + 1 - j) * oddCoeffB ℓ (ℓ + 1 - (2 * u - j)) =
        ∑ j ∈ Finset.range u, 2 * oddCoeffB ℓ (ℓ + 1 - j) * oddCoeffB ℓ (ℓ + 1 - 2 * u + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ + 1 - (2 * u - j) = ℓ + 1 - 2 * u + j by omega]
  rw [hB_sum] at hcB
  rw [sum_pair_even (fun j ↦ oddCoeffA ℓ (ℓ - j)) u] at hcA
  have hA_sum1 :
      ∑ j ∈ Finset.range u, 2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - (2 * u - j)) =
        ∑ j ∈ Finset.range u, 2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * u - j) = ℓ - 2 * u + j by omega]
  have hA_sum2 :
      ∑ j ∈ Finset.range (2 * u),
          oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - (2 * u - 1 - j)) =
        ∑ j ∈ Finset.range u, 2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + 1 + j) := by
    conv_lhs =>
      rw [show 2 * u = 2 * (u - 1) + 2 by omega]
      simp only [show 2 * (u - 1) + 2 - 1 = 2 * (u - 1) + 1 by omega]
      rw [sum_pair_odd (fun j ↦ oddCoeffA ℓ (ℓ - j)) (u - 1), show u - 1 + 1 = u by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * (u - 1) + 1 - j) = ℓ - 2 * u + 1 + j by omega]
  rw [hA_sum1, hA_sum2] at hcA
  have hsum :
      (∑ j ∈ Finset.range u, 2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + 1 + j)) +
          ∑ j ∈ Finset.range u, 2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + j) =
        ∑ j ∈ Finset.range u,
          (2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + 1 + j) +
            2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + j)) := by
    rw [← Finset.sum_add_distrib]
  exact ⟨hcB.symm, by linarith⟩

/-- General odd-offset (`τ = 2u + 1`, `2 * u + 1 ≤ ℓ`) near-leading convolution identities for
odd `i = 2ℓ + 1`: both the `B`-convolution and the `A`-convolution equal
`oddCoeffC ℓ (2 * (ℓ + 1) - (2 * u + 1))`. -/
theorem oddCoeffC_conv_sub_two_mul_add_one {ℓ u : ℕ} (hℓ : 2 * u + 1 ≤ ℓ) :
    (∑ j ∈ Finset.range (u + 1),
          2 * oddCoeffB ℓ (ℓ + 1 - j) * oddCoeffB ℓ (ℓ + 1 - 2 * u - 1 + j)) =
        oddCoeffC ℓ (2 * (ℓ + 1) - (2 * u + 1)) ∧
      (∑ j ∈ Finset.range u,
          (2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + j) +
            2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u - 1 + j))) +
          (2 * oddCoeffA ℓ (ℓ - u) * oddCoeffA ℓ (ℓ - u - 1) + oddCoeffA ℓ (ℓ - u) ^ 2) =
        oddCoeffC ℓ (2 * (ℓ + 1) - (2 * u + 1)) := by
  have hcB := oddCoeffC_conv_B_local (ℓ := ℓ) (s := 2 * u + 1) (by omega)
  have hcA := oddCoeffC_conv_A_local (ℓ := ℓ) (s := 2 * u + 1) (by omega) hℓ
  rw [show 2 * u + 1 + 1 = 2 * u + 2 by omega,
    sum_pair_odd (fun j ↦ oddCoeffB ℓ (ℓ + 1 - j)) u] at hcB
  have hB_sum :
      ∑ j ∈ Finset.range (u + 1),
          2 * oddCoeffB ℓ (ℓ + 1 - j) * oddCoeffB ℓ (ℓ + 1 - (2 * u + 1 - j)) =
        ∑ j ∈ Finset.range (u + 1),
          2 * oddCoeffB ℓ (ℓ + 1 - j) * oddCoeffB ℓ (ℓ + 1 - 2 * u - 1 + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u + 1 := Finset.mem_range.mp hj
    rw [show ℓ + 1 - (2 * u + 1 - j) = ℓ + 1 - 2 * u - 1 + j by omega]
  rw [hB_sum] at hcB
  rw [show 2 * u + 1 + 1 = 2 * u + 2 by omega,
    sum_pair_odd (fun j ↦ oddCoeffA ℓ (ℓ - j)) u,
    show 2 * u + 1 - 1 = 2 * u by omega,
    sum_pair_even (fun j ↦ oddCoeffA ℓ (ℓ - j)) u, Finset.sum_range_succ] at hcA
  have hA_sum1 :
      ∑ j ∈ Finset.range u,
          2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - (2 * u + 1 - j)) =
        ∑ j ∈ Finset.range u,
          2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u - 1 + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * u + 1 - j) = ℓ - 2 * u - 1 + j by omega]
  have hA_sum2 :
      ∑ j ∈ Finset.range u,
          2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - (2 * u - j)) =
        ∑ j ∈ Finset.range u,
          2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju : j < u := Finset.mem_range.mp hj
    rw [show ℓ - (2 * u - j) = ℓ - 2 * u + j by omega]
  rw [hA_sum1, hA_sum2, show ℓ - (2 * u + 1 - u) = ℓ - u - 1 by omega] at hcA
  have hsum :
      (∑ j ∈ Finset.range u, 2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + j)) +
          ∑ j ∈ Finset.range u, 2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u - 1 + j) =
        ∑ j ∈ Finset.range u,
          (2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u + j) +
            2 * oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - 2 * u - 1 + j)) := by
    rw [← Finset.sum_add_distrib]
  exact ⟨hcB.symm, by linarith⟩

/-- Counterexamples refuting the printed general-`t` and general-`τ` convolution displays:
(1) `main.tex:828–829` (`ℓ = 4, u = 2, t = 4`: `evenCoeffC 4 4 = 114048 ≠ 78208`);
(2) `main.tex:1035–1037` (`ℓ = 3, u = 1, t = 4`: `evenCoeffC 3 4 = 13440 ≠ 19712`);
(3) `main.tex:1247–1248` (`ℓ = 1, u = 1, t = 2`: `80 ≠ 128`, and `ℓ = 3, u = 2, t = 4`:
`42240 ≠ 72704`). -/
theorem general_conv_paper_counterexamples :
    (evenCoeffC 4 4 = 114048 ∧
        evenCoeffC 4 4 ≠
          (2 * evenCoeffB 4 0 * evenCoeffB 4 3 + 2 * evenCoeffB 4 0 * evenCoeffB 4 4) +
            (2 * evenCoeffB 4 1 * evenCoeffB 4 2 + evenCoeffB 4 2 ^ 2)) ∧
      (evenCoeffC 3 4 = 13440 ∧
        evenCoeffC 3 4 ≠
          2 * evenCoeffB 3 3 * evenCoeffB 3 2 + 2 * evenCoeffB 3 3 * evenCoeffB 3 1 +
            evenCoeffB 3 2 ^ 2) ∧
      (oddCoeffC 1 2 = 80 ∧
        oddCoeffC 1 2 ≠ 2 * oddCoeffA 1 1 * oddCoeffA 1 0 + oddCoeffA 1 1 ^ 2) ∧
      (oddCoeffC 3 4 = 42240 ∧
        oddCoeffC 3 4 ≠
          (2 * oddCoeffA 3 0 * oddCoeffA 3 3 + 2 * oddCoeffA 3 0 * oddCoeffA 3 2) +
            (2 * oddCoeffA 3 2 * oddCoeffA 3 1 + oddCoeffA 3 2 ^ 2)) := by
  have hB4_0 : evenCoeffB 4 0 = 1 := evenCoeffB_zero 4
  have hB4_1 : evenCoeffB 4 1 = 40 := by rw [evenCoeffB_one]; norm_num
  have hB4_2 : evenCoeffB 4 2 = 240 := by rw [evenCoeffB_two]; norm_num
  have hB4_3 : evenCoeffB 4 3 = 448 := by rw [evenCoeffB_three]; norm_num
  have hB4_4 : evenCoeffB 4 4 = 256 := by rw [evenCoeffB_self]; norm_num
  have hC44 : evenCoeffC 4 4 = 114048 := by
    have h := (evenCoeffC_conv_two_mul (ℓ := 4) (u := 2) (by decide)).2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [hB4_0, hB4_1, hB4_2, hB4_3, hB4_4] at h
    exact h.symm
  have hB3_1 : evenCoeffB 3 1 = 24 := by rw [evenCoeffB_one]; norm_num
  have hB3_2 : evenCoeffB 3 2 = 80 := by rw [evenCoeffB_two]; norm_num
  have hB3_3 : evenCoeffB 3 3 = 64 := by rw [evenCoeffB_self]; norm_num
  have hC34 : evenCoeffC 3 4 = 13440 := evenCoeff_tau_three_paper_counterexample.1
  have hA1_0 : oddCoeffA 1 0 = 4 := by rw [oddCoeffA_zero]; norm_num
  have hA1_1 : oddCoeffA 1 1 = 8 := by rw [oddCoeffA_one]; norm_num
  have hC12 : oddCoeffC 1 2 = 80 := by
    have h := (oddCoeffC_conv_two_mul (ℓ := 1) (u := 1) (by decide)).1
    rw [show (1 : ℕ) - 1 = 0 by rfl, Finset.sum_range_zero, zero_add] at h
    norm_num [hA1_0, hA1_1] at h
    exact h.symm
  have hA3_0 : oddCoeffA 3 0 = 8 := by rw [oddCoeffA_zero]; norm_num
  have hA3_1 : oddCoeffA 3 1 = 80 := by rw [oddCoeffA_one]; norm_num
  have hA3_2 : oddCoeffA 3 2 = 192 := by rw [oddCoeffA_two]; norm_num
  have hA3_3 : oddCoeffA 3 3 = 128 := by rw [oddCoeffA_three]; norm_num
  have hC34_odd : oddCoeffC 3 4 = 42240 := by
    have h := (oddCoeffC_conv_two_mul (ℓ := 3) (u := 2) (by decide)).1
    rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.sum_range_one] at h
    norm_num [hA3_0, hA3_1, hA3_2, hA3_3] at h
    exact h.symm
  refine ⟨⟨hC44, ?_⟩, ⟨hC34, ?_⟩, ⟨hC12, ?_⟩, ⟨hC34_odd, ?_⟩⟩
  · rw [hC44, hB4_0, hB4_1, hB4_2, hB4_3, hB4_4]; norm_num
  · rw [hC34, hB3_1, hB3_2, hB3_3]; norm_num
  · rw [hC12, hA1_0, hA1_1]; norm_num
  · rw [hC34_odd, hA3_0, hA3_1, hA3_2, hA3_3]; norm_num

end Papers.arxiv_2508_06598
