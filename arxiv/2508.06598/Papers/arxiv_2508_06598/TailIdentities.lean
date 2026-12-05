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
public import Papers.arxiv_2508_06598.ExtensionsDiscriminant
public import Papers.arxiv_2508_06598.OddIdentities
public import Papers.arxiv_2508_06598.PellPythagorean
public import Papers.arxiv_2508_06598.SmallIndexIdentities

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remaining Identities, Real-Root Formulas, and Source-Note Verification

This module completes the formalization of the remaining identities, real-root square-root
representations, near-leading (`τ = 3, 4, 5`) polynomial coefficient specializations, and
source-note counterexamples with repaired statements from Vladimir Gurvich and Mariya Naumova,
*On pairs of triangular numbers whose product is a perfect square and pairs of intervals of
successive integers with equal sums of squares* (`arXiv:2508.06598v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06598.sum_sq_sub_sq_zero_left`,
  `Papers.arxiv_2508_06598.sum_sq_sub_sq_zero_left_paper_counterexample`: Section 8.3 `j = 0`
  difference-of-squares formula and counterexample.
- `Papers.arxiv_2508_06598.mZero_real_roots_sqrt_iff`,
  `equalIntervalSumSq_mZero_iff_real_sqrt`: real-root `Real.sqrt` formula for `m = 0`.
- `Papers.arxiv_2508_06598.euclid_pythagorean_triple`,
  `euclid_pythagorean_triple_paper_counterexample`: Euclid's Pythagorean triple parametrization
  and counterexample to `a^2 = y^2 - z^2`.
- `Papers.arxiv_2508_06598.polyJ_even_odd_index_clarification`: exact `j_{2ℓ}` vs `j_{2ℓ+1}`
  parity correspondence.
- `Papers.arxiv_2508_06598.evenCoeff_sub_three`, `evenCoeff_tau_three_paper_counterexample`,
  `evenCoeff_sub_four`, `evenCoeff_sub_four_paper_counterexample`, `evenCoeff_sub_five`,
  `evenCoeff_sub_five_paper_counterexample`: even `i = 2ℓ`, `τ = 3, 4, 5` coefficient identities,
  exact polynomial-product convolutions, and source-note counterexamples.
- `Papers.arxiv_2508_06598.oddCoeff_sub_three`, `oddCoeff_sub_four`,
  `oddCoeff_tau_four_paper_counterexample`, `oddCoeff_sub_five`,
  `oddCoeff_sub_five_paper_counterexample`: odd `i = 2ℓ + 1`, `τ = 3, 4, 5` coefficient
  identities, exact polynomial-product convolutions, and source-note counterexamples.
- `Papers.arxiv_2508_06598.i3_coeff_derivation_paper_counterexample`,
  `discriminant_zero_four_five_six`, `discriminant_zero_four_five_six_paper_counterexamples`:
  counterexamples for the `i = 3` derivation typos and `m = 4, 5, 6` discriminant display typos.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 3 (lines 659–662),
  Section 4 (lines 1001–1015, 1085–1141), Section 5 (lines 1328–1425), Section 6 `i = 3` derivation
  (lines 1535–1540), Section 8.3 (lines 1943–1955), Sections 8.4.1 & 8.4.4 (lines 2009–2011,
  2222–2223), Section 8.4.2 (lines 2153–2158), and Section 8.6 (lines 2431–2454).

## Source notes

- `main.tex:1955`: `R = k(k + 1)` at `j = 0` instead of `k^2 (2k + 2n + 1)` (`k = 1, n = 3` gives
  `9 ≠ 2`).
- `main.tex:2156`: `a^2 = y^2 - z^2` instead of `a = y^2 - z^2` (`(3, 4, 5)` with `(2, 1)` gives
  `3^2 ≠ 2^2 - 1^2`).
- `main.tex:1004, 1012–1014, 1089, 1108, 1127–1139`: missing `2 b_{ℓ-1} b_{ℓ-2}` at `τ = 3`
  (`1004`) and `2 b_{ℓ-1} b_{ℓ-3}` at `τ = 4` (`1012–1014`), wrong power `2^{2ℓ-8}` in `b_{ℓ-3}`
  (`1089`), missing `/ 3` in `b_{ℓ-4}` (`1108`), corrupted formula for `b_{ℓ-5}` (`1127–1128`),
  and wrong power `2^{4ℓ-6}` in `c_{2ℓ-4}` (`1139`); the second `τ = 3` and `τ = 4` displays at
  `1096–1097` and `1115–1116` were corrected in `v4`.
- `main.tex:1335, 1348–1349, 1405, 1424`: wrong denominator `/ 45` in `a_{ℓ-5}` (`1335`), wrong
  denominator and extra `ℓ` in `b_{ℓ-4}` (`1348`), extra `ℓ` in `b_{ℓ-5}` (`1349`), missing
  `a_{ℓ-2}^2` at `τ = 4` (`1405`), and wrong power `2^{4ℓ-9}` in `c_{2ℓ-3}` (`1424`).
- `main.tex:1538–1539`: `a_0^2 / 4` for `a_0^4 / 4` and `a_1^2` for `a_1` in the `i = 3` derivation.
- `main.tex:2431–2454`: swapped `D(m, 0, k)` for `D(0, m, k)` (`1 ≤ m ≤ 6`, lines 2435–2454)
  and `(k + 4)` in place of `(k + m + 1)` (`m = 4, 5, 6`, lines 2446, 2450, 2454).
-/

public section

namespace Papers.arxiv_2508_06598

open Polynomial
open scoped BigOperators Nat Polynomial

/-! ### Section 8.3: `j = 0` difference-of-squares sum -/

/-- Closed-form right-hand side `∑_{i=1}^k ((n + k + i)^2 - (n + i)^2) = k^2 (2k + 2n + 1)` when
`j = 0` and `0 ≤ k`. -/
theorem sum_sq_sub_sq_zero_left {k : ℤ} (hk : 0 ≤ k) (n : ℤ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) k, ((n + k + i) ^ 2 - (n + i) ^ 2) =
      k ^ 2 * (2 * k + 2 * n + 1) := by
  have h := sum_sq_sub_sq_eq 0 hk n
  simp only [add_zero, zero_add] at h
  rw [h]
  ring

/-- Counterexample at `k = 1, n = 3` showing that at `j = 0`, the right-hand sum equals `9` rather
than `1 * (1 + 1) = 2`. -/
theorem sum_sq_sub_sq_zero_left_paper_counterexample :
    ∑ i ∈ Finset.Icc (1 : ℤ) 1, ((3 + 1 + i) ^ 2 - (3 + i) ^ 2) = 9 ∧
      ∑ i ∈ Finset.Icc (1 : ℤ) 1, ((3 + 1 + i) ^ 2 - (3 + i) ^ 2) ≠ (1 : ℤ) * (1 + 1) := by
  norm_num

/-! ### Sections 8.4.1 & 8.4.4: Real-root `Real.sqrt` formula for `m = 0` -/

/-- Over `ℝ`, the `m = 0` quadratic equation admits the factored square-root root formula
`x = √(k(k + j)) (√(k(k + j)) ± √((k + 1)(k + j + 1)))` for all `k, j : ℕ`. -/
theorem mZero_real_roots_sqrt_iff (k j : ℕ) (x : ℝ) :
    x ^ 2 - 2 * (k : ℝ) * (j + k) * x - (k : ℝ) * (j + k) * (j + 2 * k + 1) = 0 ↔
      x = Real.sqrt ((k : ℝ) * (k + j)) *
          (Real.sqrt ((k : ℝ) * (k + j)) + Real.sqrt (((k : ℝ) + 1) * (k + j + 1))) ∨
        x = Real.sqrt ((k : ℝ) * (k + j)) *
          (Real.sqrt ((k : ℝ) * (k + j)) - Real.sqrt (((k : ℝ) + 1) * (k + j + 1))) := by
  set A : ℝ := (k : ℝ) * (k + j)
  set B : ℝ := ((k : ℝ) + 1) * (k + j + 1)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hAB : 0 ≤ A * B := by positivity
  have hrA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
  have hrAB : Real.sqrt A * Real.sqrt B = Real.sqrt (A * B) := (Real.sqrt_mul hA B).symm
  have hplus : Real.sqrt A * (Real.sqrt A + Real.sqrt B) = A + Real.sqrt (A * B) := by
    rw [mul_add, hrA, hrAB]
  have hminus : Real.sqrt A * (Real.sqrt A - Real.sqrt B) = A - Real.sqrt (A * B) := by
    rw [mul_sub, hrA, hrAB]
  have hquad :
      x ^ 2 - 2 * (k : ℝ) * (j + k) * x - (k : ℝ) * (j + k) * (j + 2 * k + 1) =
        (x - (A + Real.sqrt (A * B))) * (x - (A - Real.sqrt (A * B))) := by
    have hsq : Real.sqrt (A * B) ^ 2 = A * B := Real.sq_sqrt hAB
    calc
      x ^ 2 - 2 * (k : ℝ) * (j + k) * x - (k : ℝ) * (j + k) * (j + 2 * k + 1)
          = (x - A) ^ 2 - A * B := by dsimp only [A, B]; ring
      _ = (x - A) ^ 2 - Real.sqrt (A * B) ^ 2 := by rw [hsq]
      _ = (x - (A + Real.sqrt (A * B))) * (x - (A - Real.sqrt (A * B))) := by ring
  rw [hquad, mul_eq_zero, sub_eq_zero, sub_eq_zero, hplus, hminus]

/-- Real square-root root characterization of `EqualIntervalSumSq (j : ℤ) 0 (k : ℤ) n` for all
`k, j : ℕ` and `n : ℤ`. -/
theorem equalIntervalSumSq_mZero_iff_real_sqrt (k j : ℕ) (n : ℤ) :
    EqualIntervalSumSq (j : ℤ) 0 (k : ℤ) n ↔
      (n : ℝ) = Real.sqrt ((k : ℝ) * (k + j)) *
          (Real.sqrt ((k : ℝ) * (k + j)) + Real.sqrt (((k : ℝ) + 1) * (k + j + 1))) ∨
        (n : ℝ) = Real.sqrt ((k : ℝ) * (k + j)) *
          (Real.sqrt ((k : ℝ) * (k + j)) - Real.sqrt (((k : ℝ) + 1) * (k + j + 1))) := by
  rw [equalIntervalSumSq_mZero_iff (j : ℤ) (Nat.cast_nonneg k) n]
  have hcast :
      (n ^ 2 - 2 * (k : ℤ) * (j + k) * n - (k : ℤ) * (j + k) * (j + 2 * k + 1) = 0) ↔
        ((n : ℝ) ^ 2 - 2 * (k : ℝ) * (j + k) * (n : ℝ) -
          (k : ℝ) * (j + k) * (j + 2 * k + 1) = 0) := by
    exact_mod_cast Iff.rfl
  rw [hcast, mZero_real_roots_sqrt_iff]

/-! ### Section 8.4.2: Euclid Pythagorean triple parametrization -/

/-- Euclid's parametrization `(y^2 - z^2, 2yz, y^2 + z^2)` produces a Pythagorean triple for all
integers `y, z : ℤ`. -/
theorem euclid_pythagorean_triple (y z : ℤ) :
    PythagoreanTriple (y ^ 2 - z ^ 2) (2 * y * z) (y ^ 2 + z ^ 2) := by
  rw [PythagoreanTriple]
  ring

/-- Counterexample at `(a, b, c) = (3, 4, 5)` and `(y, z) = (2, 1)` refuting `a^2 = y^2 - z^2`:
`3^2 + 4^2 = 5^2`, `4 = 2 * 2 * 1`, and `5 = 2^2 + 1^2`, whereas `3^2 ≠ 2^2 - 1^2`. -/
theorem euclid_pythagorean_triple_paper_counterexample :
    PythagoreanTriple (3 : ℤ) 4 5 ∧ (4 : ℤ) = 2 * 2 * 1 ∧ (5 : ℤ) = 2 ^ 2 + 1 ^ 2 ∧
      (3 : ℤ) ^ 2 ≠ 2 ^ 2 - 1 ^ 2 := by
  rw [PythagoreanTriple]
  norm_num

/-! ### Section 3: Even/odd subscript correspondence for `j_i` -/

/-- Exact even/odd parity correspondence for the unified polynomial family `(A_i, B_i, j_i)`:
`X + j_{2ℓ}(X) + 1 = X A_{2ℓ}(X)^2 + 1 = (X + 1) B_{2ℓ}(X)^2` and
`X + j_{2ℓ+1}(X) + 1 = X(X + 1) A_{2ℓ+1}(X)^2 + 1 = B_{2ℓ+1}(X)^2`. -/
theorem polyJ_even_odd_index_clarification (ℓ : ℕ) :
    (X + polyJ (2 * ℓ) + 1 = X * (polyA (2 * ℓ)) ^ 2 + 1 ∧
        X * (polyA (2 * ℓ)) ^ 2 + 1 = (X + 1) * (polyB (2 * ℓ)) ^ 2) ∧
      (X + polyJ (2 * ℓ + 1) + 1 = X * (X + 1) * (polyA (2 * ℓ + 1)) ^ 2 + 1 ∧
        X * (X + 1) * (polyA (2 * ℓ + 1)) ^ 2 + 1 = (polyB (2 * ℓ + 1)) ^ 2) := by
  have hev := even_polynomial_identities ℓ
  have hod := odd_polynomial_identities ℓ
  rw [polyJ_two_mul, polyA_two_mul, polyB_two_mul, polyJ_two_mul_add_one, polyA_two_mul_add_one,
    polyB_two_mul_add_one]
  exact ⟨⟨hev.2.2.2.1, hev.2.2.2.2.1⟩, ⟨hod.2.2.2.1, hod.2.2.2.2.1⟩⟩

/-! ### Private convolution helpers for near-leading polynomial coefficients -/

private lemma coeff_sq_two_mul_sub {p : ℚ[X]} {d s : ℕ} (hs : s ≤ d)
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
      have hgt : d < x.1 ∨ d < x.2 := by omega
      rcases hgt with h1 | h2
      · rw [hzero x.1 h1, zero_mul]
      · rw [hzero x.2 h2, mul_zero]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun j _ ↦ (d - j, d - (s - j))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_range] at hj₁ hj₂
    have h1 := congrArg Prod.fst heq
    dsimp only at h1
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    refine ⟨d - x.1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (by omega) (by omega)

private lemma evenCoeffC_conv_A {ℓ s : ℕ} (hs : s ≤ ℓ) (hpos : 1 ≤ 2 * ℓ + 1 - s) :
    evenCoeffC ℓ (2 * ℓ + 1 - s) =
      ∑ j ∈ Finset.range (s + 1), evenCoeffA ℓ (ℓ - j) * evenCoeffA ℓ (ℓ - (s - j)) := by
  have hid := congr_arg (fun p ↦ p.coeff (2 * ℓ + 1 - s))
    ((evenPolyA_sq_identity ℓ).trans (evenPolyB_sq_eq_evenPolyC ℓ))
  have h1 : (1 : ℚ[X]).coeff (2 * ℓ + 1 - s) = 0 := by
    rw [Polynomial.coeff_one]
    simp [show 2 * ℓ + 1 - s ≠ 0 by omega]
  have hX : (X * (evenPolyA ℓ) ^ 2 + 1).coeff (2 * ℓ + 1 - s) =
      ((evenPolyA ℓ) ^ 2).coeff (2 * ℓ - s) := by
    have ht : 2 * ℓ + 1 - s = (2 * ℓ - s) + 1 := by omega
    rw [Polynomial.coeff_add, h1, add_zero, ht, Polynomial.coeff_X_mul]
  rw [← coeff_evenPolyC, ← hid, hX]
  have hzero : ∀ t, ℓ < t → (evenPolyA ℓ).coeff t = 0 := fun t ht ↦ by
    rw [coeff_evenPolyA, evenCoeffA_of_gt ht]
  rw [coeff_sq_two_mul_sub hs hzero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_evenPolyA, coeff_evenPolyA]

private lemma evenCoeffC_conv_B {ℓ s : ℕ} (hs : 1 ≤ s) (hsℓ : s ≤ ℓ) :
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
  have hzero : ∀ t, ℓ < t → (evenPolyB ℓ).coeff t = 0 := fun t ht ↦ by
    rw [coeff_evenPolyB, evenCoeffB_of_gt ht]
  rw [coeff_sq_two_mul_sub hsℓ hzero, coeff_sq_two_mul_sub (by omega : s - 1 ≤ ℓ) hzero]
  have hr : s - 1 + 1 = s := by omega
  rw [hr]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> rw [coeff_evenPolyB, coeff_evenPolyB]

private lemma oddCoeffC_conv_B {ℓ s : ℕ} (hs : s ≤ ℓ + 1) :
    oddCoeffC ℓ (2 * (ℓ + 1) - s) =
      ∑ j ∈ Finset.range (s + 1), oddCoeffB ℓ (ℓ + 1 - j) * oddCoeffB ℓ (ℓ + 1 - (s - j)) := by
  have hid := congr_arg (fun p ↦ p.coeff (2 * (ℓ + 1) - s)) (oddPolyB_sq_eq_oddPolyC ℓ)
  rw [← coeff_oddPolyC, ← hid]
  have hzero : ∀ t, ℓ + 1 < t → (oddPolyB ℓ).coeff t = 0 := fun t ht ↦ by
    rw [coeff_oddPolyB, oddCoeffB_of_gt ht]
  rw [coeff_sq_two_mul_sub hs hzero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_oddPolyB, coeff_oddPolyB]

private lemma oddCoeffC_conv_A {ℓ s : ℕ} (hs : 1 ≤ s) (hsℓ : s ≤ ℓ) :
    oddCoeffC ℓ (2 * (ℓ + 1) - s) =
      (∑ j ∈ Finset.range (s + 1), oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - (s - j))) +
        (∑ j ∈ Finset.range s, oddCoeffA ℓ (ℓ - j) * oddCoeffA ℓ (ℓ - (s - 1 - j))) := by
  have hid := congr_arg (fun p ↦ p.coeff (2 * (ℓ + 1) - s))
    ((oddPolyA_sq_identity ℓ).trans (oddPolyB_sq_eq_oddPolyC ℓ))
  have h1 : (1 : ℚ[X]).coeff (2 * (ℓ + 1) - s) = 0 := by
    rw [Polynomial.coeff_one]
    simp [show 2 * (ℓ + 1) - s ≠ 0 by omega]
  have hrew : X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1 =
      X * (X * (oddPolyA ℓ) ^ 2) + X * (oddPolyA ℓ) ^ 2 + 1 := by ring
  have hX : (X * (X + 1) * (oddPolyA ℓ) ^ 2 + 1).coeff (2 * (ℓ + 1) - s) =
      ((oddPolyA ℓ) ^ 2).coeff (2 * ℓ - s) + ((oddPolyA ℓ) ^ 2).coeff (2 * ℓ - (s - 1)) := by
    have ht2 : 2 * (ℓ + 1) - s = ((2 * ℓ - s) + 1) + 1 := by omega
    have ht1 : 2 * (ℓ + 1) - s = (2 * ℓ - (s - 1)) + 1 := by omega
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_add, h1, add_zero]
    rw [ht2, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
    rw [← ht2, ht1, Polynomial.coeff_X_mul]
  rw [← coeff_oddPolyC, ← hid, hX]
  have hzero : ∀ t, ℓ < t → (oddPolyA ℓ).coeff t = 0 := fun t ht ↦ by
    rw [coeff_oddPolyA, oddCoeffA_of_gt ht]
  rw [coeff_sq_two_mul_sub hsℓ hzero, coeff_sq_two_mul_sub (by omega : s - 1 ≤ ℓ) hzero]
  have hr : s - 1 + 1 = s := by omega
  rw [hr]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> rw [coeff_oddPolyA, coeff_oddPolyA]

/-! ### Section 4: Even `i = 2ℓ`, `τ = 3, 4, 5` coefficient formulas and source notes -/

/-- Third near-leading specialization (`τ = 3`) for even `i = 2ℓ` (`3 ≤ ℓ`): closed forms for
`a_{ℓ-3}`, `b_{ℓ-3}`, `c_{2ℓ-2}`, and both repaired coefficient-equating convolution identities. -/
theorem evenCoeff_sub_three {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    evenCoeffA ℓ (ℓ - 3) =
        (2 : ℚ) ^ (2 * ℓ - 6) / 3 * (2 * ℓ + 1) * (ℓ - 2) * (2 * ℓ - 3) ∧
      evenCoeffB ℓ (ℓ - 3) =
        (2 : ℚ) ^ (2 * ℓ - 6) / 3 * (2 * ℓ - 5) * (ℓ - 2) * (2 * ℓ - 3) ∧
      evenCoeffC ℓ (2 * ℓ - 2) =
        (2 : ℚ) ^ (4 * ℓ - 5) / 3 * (2 * ℓ + 1) * (2 * ℓ - 1) * (4 * ℓ - 3) ∧
      2 * evenCoeffA ℓ ℓ * evenCoeffA ℓ (ℓ - 3) +
          2 * evenCoeffA ℓ (ℓ - 1) * evenCoeffA ℓ (ℓ - 2) =
        evenCoeffC ℓ (2 * ℓ - 2) ∧
      (2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 3) +
            2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 2)) +
          (2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 2) + evenCoeffB ℓ (ℓ - 1) ^ 2) =
        evenCoeffC ℓ (2 * ℓ - 2) := by
  have ha3 : evenCoeffA ℓ (ℓ - 3) =
      (2 : ℚ) ^ (2 * ℓ - 6) / 3 * (2 * ℓ + 1) * (ℓ - 2) * (2 * ℓ - 3) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
    rw [show r + 3 - 3 = r by omega, show 2 * (r + 3) - 6 = 2 * r by omega,
      evenCoeffA_of_le (by omega)]
    have hfac : ((r + 3 + r)! : ℚ) =
        (2 * (r : ℚ) + 3) * (2 * r + 2) * (((2 * r + 1)! : ℚ)) := by
      rw [show r + 3 + r = (2 * r + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf3 : ((3 : ℕ)! : ℚ) = 6 := by norm_num [Nat.factorial]
    rw [hfac, show r + 3 - r = 3 by omega, hf3]
    have hne : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb3 : evenCoeffB ℓ (ℓ - 3) =
      (2 : ℚ) ^ (2 * ℓ - 6) / 3 * (2 * ℓ - 5) * (ℓ - 2) * (2 * ℓ - 3) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
    rw [show r + 3 - 3 = r by omega, show 2 * (r + 3) - 6 = 2 * r by omega,
      evenCoeffB_of_le (by omega)]
    have hfac : ((r + 3 + r)! : ℚ) =
        (2 * (r : ℚ) + 3) * (2 * r + 2) * (2 * r + 1) * (((2 * r)! : ℚ)) := by
      rw [show r + 3 + r = 2 * r + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hf3 : ((3 : ℕ)! : ℚ) = 6 := by norm_num [Nat.factorial]
    rw [hfac, show r + 3 - r = 3 by omega, hf3]
    have hne : ((2 * r)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hconvA :
      2 * evenCoeffA ℓ ℓ * evenCoeffA ℓ (ℓ - 3) +
          2 * evenCoeffA ℓ (ℓ - 1) * evenCoeffA ℓ (ℓ - 2) =
        evenCoeffC ℓ (2 * ℓ - 2) := by
    have h := evenCoeffC_conv_A (ℓ := ℓ) (s := 3) hℓ (by omega)
    rw [show 2 * ℓ + 1 - 3 = 2 * ℓ - 2 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self]
    ring
  have hconvB :
      (2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 3) +
            2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 2)) +
          (2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 2) + evenCoeffB ℓ (ℓ - 1) ^ 2) =
        evenCoeffC ℓ (2 * ℓ - 2) := by
    have h := evenCoeffC_conv_B (ℓ := ℓ) (s := 3) (by omega) hℓ
    rw [show 2 * ℓ + 1 - 3 = 2 * ℓ - 2 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self]
    ring
  have hc : evenCoeffC ℓ (2 * ℓ - 2) =
      (2 : ℚ) ^ (4 * ℓ - 5) / 3 * (2 * ℓ + 1) * (2 * ℓ - 1) * (4 * ℓ - 3) := by
    obtain ⟨ha1, _, _⟩ := evenCoeff_sub_one (by omega : 1 ≤ ℓ)
    obtain ⟨ha2, _, _⟩ := evenCoeff_sub_two (by omega : 2 ≤ ℓ)
    rw [← hconvA, evenCoeffA_self, ha1, ha2, ha3]
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
    have h0 : 2 * (r + 3) = 2 * r + 6 := by omega
    have h1 : 2 * (r + 3 - 1) = 2 * r + 4 := by omega
    have h2 : 2 * (r + 3) - 4 = 2 * r + 2 := by omega
    have h3 : 2 * (r + 3) - 6 = 2 * r := by omega
    have h4 : 4 * (r + 3) - 5 = 4 * r + 7 := by omega
    rw [h3, h2, h1, h0, h4,
      show (2 : ℚ) ^ (2 * r + 6) = 64 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 4) = 16 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 2) = 4 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (4 * r + 7) = 128 * ((2 : ℚ) ^ (2 * r)) ^ 2 by
        rw [show 4 * r + 7 = 2 * r + 2 * r + 7 by omega, pow_add, pow_add]; ring]
    push_cast; ring
  exact ⟨ha3, hb3, hc, hconvA, hconvB⟩

/-- Counterexample at `ℓ = 3` refuting both the omitted `2 b_{ℓ-1} b_{ℓ-2}` term in the `τ = 3`
convolution (`main.tex:1004`: `13440 ≠ 9600`; the second display at `1096–1097` was corrected in
`v4`) and the wrong exponent `2^{2ℓ-8}` in `b_{ℓ-3}` (`main.tex:1089`: `1 ≠ 1/4`). -/
theorem evenCoeff_tau_three_paper_counterexample :
    evenCoeffC 3 4 = 13440 ∧
      2 * evenCoeffB 3 3 * evenCoeffB 3 1 + 2 * evenCoeffB 3 3 * evenCoeffB 3 0 +
          evenCoeffB 3 2 ^ 2 =
        9600 ∧
      evenCoeffC 3 4 ≠
        2 * evenCoeffB 3 3 * evenCoeffB 3 1 + 2 * evenCoeffB 3 3 * evenCoeffB 3 0 +
          evenCoeffB 3 2 ^ 2 ∧
      evenCoeffB 3 0 = 1 ∧
      evenCoeffB 3 0 ≠
        (2 : ℚ) ^ (2 * (3 : ℤ) - 8) / 3 * (2 * 3 - 5) * (3 - 2) * (2 * 3 - 3) := by
  have hb3 : evenCoeffB 3 3 = 64 := by rw [evenCoeffB_self]; norm_num
  obtain ⟨_, hb2, _⟩ := evenCoeff_sub_two (by decide : 2 ≤ 3)
  obtain ⟨_, hb1, _⟩ := evenCoeff_sub_one (by decide : 1 ≤ 3)
  have hb0 : evenCoeffB 3 0 = 1 := evenCoeffB_zero 3
  obtain ⟨_, _, hc, _, _⟩ := evenCoeff_sub_three (by decide : 3 ≤ 3)
  norm_num at hb2 hb1 hc
  refine ⟨hc, ?_, ?_, hb0, ?_⟩
  · rw [hb3, hb2, hb1, hb0]; norm_num
  · rw [hc, hb3, hb2, hb1, hb0]; norm_num
  · rw [hb0]; norm_num

/-- Fourth near-leading specialization (`τ = 4`) for even `i = 2ℓ` (`4 ≤ ℓ`): closed forms for
`a_{ℓ-4}`, `b_{ℓ-4}`, `c_{2ℓ-3}`, and both convolution identities. -/
theorem evenCoeff_sub_four {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    evenCoeffA ℓ (ℓ - 4) =
        (2 : ℚ) ^ (2 * (ℓ : ℤ) - 9) / 3 * (2 * ℓ + 1) * (2 * ℓ - 5) * (ℓ - 2) * (ℓ - 3) ∧
      evenCoeffB ℓ (ℓ - 4) =
        (2 : ℚ) ^ (2 * (ℓ : ℤ) - 9) / 3 * (2 * ℓ - 7) * (ℓ - 3) * (2 * ℓ - 5) * (ℓ - 2) ∧
      evenCoeffC ℓ (2 * ℓ - 3) =
        (2 : ℚ) ^ (4 * ℓ - 8) / 3 * (2 * ℓ + 1) * (4 * ℓ - 5) * (ℓ - 1) * (4 * ℓ - 3) ∧
      2 * evenCoeffA ℓ ℓ * evenCoeffA ℓ (ℓ - 4) +
          2 * evenCoeffA ℓ (ℓ - 1) * evenCoeffA ℓ (ℓ - 3) + evenCoeffA ℓ (ℓ - 2) ^ 2 =
        evenCoeffC ℓ (2 * ℓ - 3) ∧
      (2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 3) +
            2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 4)) +
          (2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 2) +
            2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 3)) +
          evenCoeffB ℓ (ℓ - 2) ^ 2 =
        evenCoeffC ℓ (2 * ℓ - 3) := by
  have ha4 : evenCoeffA ℓ (ℓ - 4) =
      (2 : ℚ) ^ (2 * (ℓ : ℤ) - 9) / 3 * (2 * ℓ + 1) * (2 * ℓ - 5) * (ℓ - 2) * (ℓ - 3) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 4 := ⟨ℓ - 4, by omega⟩
    rw [show r + 4 - 4 = r by omega, evenCoeffA_of_le (by omega)]
    have hfac : ((r + 4 + r)! : ℚ) =
        (2 * (r : ℚ) + 4) * (2 * r + 3) * (2 * r + 2) * (((2 * r + 1)! : ℚ)) := by
      rw [show r + 4 + r = (2 * r + 1) + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hf4 : ((4 : ℕ)! : ℚ) = 24 := by norm_num [Nat.factorial]
    have hz : (2 : ℚ) ^ (2 * ((r + 4 : ℕ) : ℤ) - 9) = (2 : ℚ) ^ (2 * r) / 2 := by
      rw [show 2 * ((r + 4 : ℕ) : ℤ) - 9 = ((2 * r : ℕ) : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    rw [hfac, show r + 4 - r = 4 by omega, hf4, hz]
    have hne : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb4 : evenCoeffB ℓ (ℓ - 4) =
      (2 : ℚ) ^ (2 * (ℓ : ℤ) - 9) / 3 * (2 * ℓ - 7) * (ℓ - 3) * (2 * ℓ - 5) * (ℓ - 2) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 4 := ⟨ℓ - 4, by omega⟩
    rw [show r + 4 - 4 = r by omega, evenCoeffB_of_le (by omega)]
    have hfac : ((r + 4 + r)! : ℚ) =
        (2 * (r : ℚ) + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) * (((2 * r)! : ℚ)) := by
      rw [show r + 4 + r = 2 * r + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf4 : ((4 : ℕ)! : ℚ) = 24 := by norm_num [Nat.factorial]
    have hz : (2 : ℚ) ^ (2 * ((r + 4 : ℕ) : ℤ) - 9) = (2 : ℚ) ^ (2 * r) / 2 := by
      rw [show 2 * ((r + 4 : ℕ) : ℤ) - 9 = ((2 * r : ℕ) : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    rw [hfac, show r + 4 - r = 4 by omega, hf4, hz]
    have hne : ((2 * r)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hconvA :
      2 * evenCoeffA ℓ ℓ * evenCoeffA ℓ (ℓ - 4) +
          2 * evenCoeffA ℓ (ℓ - 1) * evenCoeffA ℓ (ℓ - 3) + evenCoeffA ℓ (ℓ - 2) ^ 2 =
        evenCoeffC ℓ (2 * ℓ - 3) := by
    have h := evenCoeffC_conv_A (ℓ := ℓ) (s := 4) hℓ (by omega)
    rw [show 2 * ℓ + 1 - 4 = 2 * ℓ - 3 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
      show 4 - 3 = 1 by rfl, Nat.sub_self]
    ring
  have hconvB :
      (2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 3) +
            2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 4)) +
          (2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 2) +
            2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 3)) +
          evenCoeffB ℓ (ℓ - 2) ^ 2 =
        evenCoeffC ℓ (2 * ℓ - 3) := by
    have h := evenCoeffC_conv_B (ℓ := ℓ) (s := 4) (by omega) hℓ
    rw [show 2 * ℓ + 1 - 4 = 2 * ℓ - 3 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
      show 4 - 3 = 1 by rfl, Nat.sub_self]
    ring
  have hc : evenCoeffC ℓ (2 * ℓ - 3) =
      (2 : ℚ) ^ (4 * ℓ - 8) / 3 * (2 * ℓ + 1) * (4 * ℓ - 5) * (ℓ - 1) * (4 * ℓ - 3) := by
    obtain ⟨ha1, _, _⟩ := evenCoeff_sub_one (by omega : 1 ≤ ℓ)
    obtain ⟨ha2, _, _⟩ := evenCoeff_sub_two (by omega : 2 ≤ ℓ)
    obtain ⟨ha3, _, _, _, _⟩ := evenCoeff_sub_three (by omega : 3 ≤ ℓ)
    rw [← hconvA, evenCoeffA_self, ha1, ha2, ha3, ha4]
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 4 := ⟨ℓ - 4, by omega⟩
    have hz : (2 : ℚ) ^ (2 * ((r + 4 : ℕ) : ℤ) - 9) = (2 : ℚ) ^ (2 * r) / 2 := by
      rw [show 2 * ((r + 4 : ℕ) : ℤ) - 9 = ((2 * r : ℕ) : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    rw [hz, show 2 * (r + 4) - 6 = 2 * r + 2 by omega,
      show 2 * (r + 4) - 4 = 2 * r + 4 by omega,
      show 2 * (r + 4 - 1) = 2 * r + 6 by omega,
      show 2 * (r + 4) = 2 * r + 8 by omega,
      show 4 * (r + 4) - 8 = 4 * r + 8 by omega,
      show (2 : ℚ) ^ (2 * r + 8) = 256 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 6) = 64 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 4) = 16 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 2) = 4 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (4 * r + 8) = 256 * ((2 : ℚ) ^ (2 * r)) ^ 2 by
        rw [show 4 * r + 8 = 2 * r + 2 * r + 8 by omega, pow_add, pow_add]; ring]
    push_cast; ring
  exact ⟨ha4, hb4, hc, hconvA, hconvB⟩

/-- Counterexample at `ℓ = 4` refuting the omitted `/ 3` in the printed formula for `b_{ℓ-4}`
(`main.tex:1108`: `1 ≠ 3`), and refuting the `τ = 4` display omitting `2 b_{ℓ-1} b_{ℓ-3}`
(`main.tex:1012–1014`: `329472 ≠ 293632`; the second display at `1115–1116` was corrected in
`v4`). -/
theorem evenCoeff_sub_four_paper_counterexample :
    evenCoeffB 4 0 = 1 ∧
      evenCoeffB 4 0 ≠
        (2 : ℚ) ^ (2 * (4 : ℤ) - 9) * (2 * 4 - 7) * (4 - 3) * (2 * 4 - 5) * (4 - 2) ∧
      evenCoeffC 4 5 = 329472 ∧
      evenCoeffC 4 5 ≠
        2 * evenCoeffB 4 4 * evenCoeffB 4 1 + 2 * evenCoeffB 4 4 * evenCoeffB 4 0 +
          2 * evenCoeffB 4 3 * evenCoeffB 4 2 + evenCoeffB 4 2 ^ 2 := by
  have hb0 : evenCoeffB 4 0 = 1 := evenCoeffB_zero 4
  have hb4 : evenCoeffB 4 4 = 256 := by rw [evenCoeffB_self]; norm_num
  obtain ⟨_, hb3, _⟩ := evenCoeff_sub_one (by decide : 1 ≤ 4)
  obtain ⟨_, hb2, _⟩ := evenCoeff_sub_two (by decide : 2 ≤ 4)
  obtain ⟨_, hb1, _⟩ := evenCoeff_sub_three (by decide : 3 ≤ 4)
  obtain ⟨_, _, hc, _, _⟩ := evenCoeff_sub_four (by decide : 4 ≤ 4)
  norm_num at hb3 hb2 hb1 hc
  refine ⟨hb0, ?_, hc, ?_⟩
  · rw [hb0]; norm_num
  · rw [hc, hb4, hb3, hb2, hb1, hb0]; norm_num

/-- Fifth near-leading specialization (`τ = 5`) for even `i = 2ℓ` (`5 ≤ ℓ`): closed forms for
`a_{ℓ-5}`, `b_{ℓ-5}`, `c_{2ℓ-4}`, and both convolution identities. -/
theorem evenCoeff_sub_five {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    evenCoeffA ℓ (ℓ - 5) =
        (2 : ℚ) ^ (2 * (ℓ : ℤ) - 11) / 15 * (2 * ℓ + 1) * (ℓ - 4) * (2 * ℓ - 7) * (ℓ - 3) *
          (2 * ℓ - 5) ∧
      evenCoeffB ℓ (ℓ - 5) =
        (2 : ℚ) ^ (2 * (ℓ : ℤ) - 11) / 15 * (2 * ℓ - 9) * (ℓ - 4) * (2 * ℓ - 7) * (ℓ - 3) *
          (2 * ℓ - 5) ∧
      evenCoeffC ℓ (2 * ℓ - 4) =
        (2 : ℚ) ^ (4 * ℓ - 9) / 15 * (2 * ℓ + 1) * (4 * ℓ - 7) * (2 * ℓ - 3) * (4 * ℓ - 5) *
          (ℓ - 1) ∧
      2 * evenCoeffA ℓ ℓ * evenCoeffA ℓ (ℓ - 5) +
          2 * evenCoeffA ℓ (ℓ - 1) * evenCoeffA ℓ (ℓ - 4) +
          2 * evenCoeffA ℓ (ℓ - 2) * evenCoeffA ℓ (ℓ - 3) =
        evenCoeffC ℓ (2 * ℓ - 4) ∧
      (2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 5) +
            2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 4)) +
          (2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 4) +
            2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 3)) +
          (2 * evenCoeffB ℓ (ℓ - 2) * evenCoeffB ℓ (ℓ - 3) + evenCoeffB ℓ (ℓ - 2) ^ 2) =
        evenCoeffC ℓ (2 * ℓ - 4) := by
  have ha5 : evenCoeffA ℓ (ℓ - 5) =
      (2 : ℚ) ^ (2 * (ℓ : ℤ) - 11) / 15 * (2 * ℓ + 1) * (ℓ - 4) * (2 * ℓ - 7) * (ℓ - 3) *
        (2 * ℓ - 5) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 5 := ⟨ℓ - 5, by omega⟩
    rw [show r + 5 - 5 = r by omega, evenCoeffA_of_le (by omega)]
    have hfac : ((r + 5 + r)! : ℚ) =
        (2 * (r : ℚ) + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) *
          (((2 * r + 1)! : ℚ)) := by
      rw [show r + 5 + r = (2 * r + 1) + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf5 : ((5 : ℕ)! : ℚ) = 120 := by norm_num [Nat.factorial]
    have hz : (2 : ℚ) ^ (2 * ((r + 5 : ℕ) : ℤ) - 11) = (2 : ℚ) ^ (2 * r) / 2 := by
      rw [show 2 * ((r + 5 : ℕ) : ℤ) - 11 = ((2 * r : ℕ) : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    rw [hfac, show r + 5 - r = 5 by omega, hf5, hz]
    have hne : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb5 : evenCoeffB ℓ (ℓ - 5) =
      (2 : ℚ) ^ (2 * (ℓ : ℤ) - 11) / 15 * (2 * ℓ - 9) * (ℓ - 4) * (2 * ℓ - 7) * (ℓ - 3) *
        (2 * ℓ - 5) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 5 := ⟨ℓ - 5, by omega⟩
    rw [show r + 5 - 5 = r by omega, evenCoeffB_of_le (by omega)]
    have hfac : ((r + 5 + r)! : ℚ) =
        (2 * (r : ℚ) + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) *
          (((2 * r)! : ℚ)) := by
      rw [show r + 5 + r = 2 * r + 5 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf5 : ((5 : ℕ)! : ℚ) = 120 := by norm_num [Nat.factorial]
    have hz : (2 : ℚ) ^ (2 * ((r + 5 : ℕ) : ℤ) - 11) = (2 : ℚ) ^ (2 * r) / 2 := by
      rw [show 2 * ((r + 5 : ℕ) : ℤ) - 11 = ((2 * r : ℕ) : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    rw [hfac, show r + 5 - r = 5 by omega, hf5, hz]
    have hne : ((2 * r)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hconvA :
      2 * evenCoeffA ℓ ℓ * evenCoeffA ℓ (ℓ - 5) +
          2 * evenCoeffA ℓ (ℓ - 1) * evenCoeffA ℓ (ℓ - 4) +
          2 * evenCoeffA ℓ (ℓ - 2) * evenCoeffA ℓ (ℓ - 3) =
        evenCoeffC ℓ (2 * ℓ - 4) := by
    have h := evenCoeffC_conv_A (ℓ := ℓ) (s := 5) hℓ (by omega)
    rw [show 2 * ℓ + 1 - 5 = 2 * ℓ - 4 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl,
      show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl, Nat.sub_self]
    ring
  have hconvB :
      (2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 5) +
            2 * evenCoeffB ℓ ℓ * evenCoeffB ℓ (ℓ - 4)) +
          (2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 4) +
            2 * evenCoeffB ℓ (ℓ - 1) * evenCoeffB ℓ (ℓ - 3)) +
          (2 * evenCoeffB ℓ (ℓ - 2) * evenCoeffB ℓ (ℓ - 3) + evenCoeffB ℓ (ℓ - 2) ^ 2) =
        evenCoeffC ℓ (2 * ℓ - 4) := by
    have h := evenCoeffC_conv_B (ℓ := ℓ) (s := 5) (by omega) hℓ
    rw [show 2 * ℓ + 1 - 5 = 2 * ℓ - 4 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl,
      show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl, Nat.sub_self]
    ring
  have hc : evenCoeffC ℓ (2 * ℓ - 4) =
      (2 : ℚ) ^ (4 * ℓ - 9) / 15 * (2 * ℓ + 1) * (4 * ℓ - 7) * (2 * ℓ - 3) * (4 * ℓ - 5) *
        (ℓ - 1) := by
    obtain ⟨ha1, _, _⟩ := evenCoeff_sub_one (by omega : 1 ≤ ℓ)
    obtain ⟨ha2, _, _⟩ := evenCoeff_sub_two (by omega : 2 ≤ ℓ)
    obtain ⟨ha3, _, _, _, _⟩ := evenCoeff_sub_three (by omega : 3 ≤ ℓ)
    obtain ⟨ha4, _, _, _, _⟩ := evenCoeff_sub_four (by omega : 4 ≤ ℓ)
    rw [← hconvA, evenCoeffA_self, ha1, ha2, ha3, ha4, ha5]
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 5 := ⟨ℓ - 5, by omega⟩
    have hz9 : (2 : ℚ) ^ (2 * ((r + 5 : ℕ) : ℤ) - 9) = 2 * (2 : ℚ) ^ (2 * r) := by
      rw [show 2 * ((r + 5 : ℕ) : ℤ) - 9 = ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_succ']
    have hz11 : (2 : ℚ) ^ (2 * ((r + 5 : ℕ) : ℤ) - 11) = (2 : ℚ) ^ (2 * r) / 2 := by
      rw [show 2 * ((r + 5 : ℕ) : ℤ) - 11 = ((2 * r : ℕ) : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    rw [hz9, hz11, show 2 * (r + 5) - 6 = 2 * r + 4 by omega,
      show 2 * (r + 5) - 4 = 2 * r + 6 by omega,
      show 2 * (r + 5 - 1) = 2 * r + 8 by omega,
      show 2 * (r + 5) = 2 * r + 10 by omega,
      show 4 * (r + 5) - 9 = 4 * r + 11 by omega,
      show (2 : ℚ) ^ (2 * r + 10) = 1024 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 8) = 256 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 6) = 64 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 4) = 16 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (4 * r + 11) = 2048 * ((2 : ℚ) ^ (2 * r)) ^ 2 by
        rw [show 4 * r + 11 = 2 * r + 2 * r + 11 by omega, pow_add, pow_add]; ring]
    push_cast; ring
  exact ⟨ha5, hb5, hc, hconvA, hconvB⟩

/-- Counterexample at `ℓ = 5` refuting both the corrupted printed expression for `b_{ℓ-5}`
(`1 ≠ 42042`) and the wrong exponent `2^{4ℓ-6}` in `c_{2ℓ-4}` (`8200192 ≠ 65601536`). -/
theorem evenCoeff_sub_five_paper_counterexample :
    evenCoeffB 5 0 = 1 ∧
      evenCoeffB 5 0 ≠
        (2 : ℚ) ^ (2 * 5 - 10) / 15 * (2 * 5 + 1) * (4 * 5 - 6) * (5 - 2) * (4 * 5 - 7) *
          (2 * 5 - 3) * (4 * 5 - 5) ∧
      evenCoeffC 5 6 = 8200192 ∧
      evenCoeffC 5 6 ≠
        (2 : ℚ) ^ (4 * 5 - 6) / 15 * (2 * 5 + 1) * (4 * 5 - 7) * (2 * 5 - 3) * (4 * 5 - 5) *
          (5 - 1) := by
  have hb0 : evenCoeffB 5 0 = 1 := evenCoeffB_zero 5
  obtain ⟨_, _, hc, _, _⟩ := evenCoeff_sub_five (by decide : 5 ≤ 5)
  norm_num at hc
  refine ⟨hb0, ?_, hc, ?_⟩
  · rw [hb0]; norm_num
  · rw [hc]; norm_num

/-! ### Section 5: Odd `i = 2ℓ + 1`, `τ = 3, 4, 5` coefficient formulas and source notes -/

/-- Third near-leading specialization (`τ = 3`) for odd `i = 2ℓ + 1` (`3 ≤ ℓ`): closed forms for
`a_{ℓ-3}`, `b_{ℓ-2}`, `c_{2ℓ-1}`, and both coefficient-equating convolution identities. -/
theorem oddCoeff_sub_three {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    oddCoeffA ℓ (ℓ - 3) = (2 : ℚ) ^ (2 * ℓ - 4) / 3 * (ℓ - 2) * (2 * ℓ - 3) * (ℓ - 1) ∧
      oddCoeffB ℓ (ℓ - 2) = (2 : ℚ) ^ (2 * ℓ - 4) / 3 * (ℓ + 1) * (2 * ℓ - 3) * (ℓ - 1) ∧
      oddCoeffC ℓ (2 * ℓ - 1) = (2 : ℚ) ^ (4 * ℓ - 1) / 3 * (ℓ + 1) * (4 * ℓ - 1) * ℓ ∧
      2 * oddCoeffB ℓ (ℓ + 1) * oddCoeffB ℓ (ℓ - 2) +
          2 * oddCoeffB ℓ ℓ * oddCoeffB ℓ (ℓ - 1) =
        oddCoeffC ℓ (2 * ℓ - 1) ∧
      (2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 2) + 2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 3)) +
          (2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 2) + oddCoeffA ℓ (ℓ - 1) ^ 2) =
        oddCoeffC ℓ (2 * ℓ - 1) := by
  have ha3 : oddCoeffA ℓ (ℓ - 3) =
      (2 : ℚ) ^ (2 * ℓ - 4) / 3 * (ℓ - 2) * (2 * ℓ - 3) * (ℓ - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
    rw [show r + 3 - 3 = r by omega, show 2 * (r + 3) - 4 = 2 * r + 2 by omega,
      oddCoeffA_of_le (by omega)]
    have hfac : ((r + 3 + r + 1)! : ℚ) =
        (2 * (r : ℚ) + 4) * (2 * r + 3) * (2 * r + 2) * (((2 * r + 1)! : ℚ)) := by
      rw [show r + 3 + r + 1 = (2 * r + 1) + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hf3 : ((3 : ℕ)! : ℚ) = 6 := by norm_num [Nat.factorial]
    rw [hfac, show r + 3 - r = 3 by omega, hf3,
      show (2 : ℚ) ^ (2 * r + 2) = 2 * (2 : ℚ) ^ (2 * r + 1) by rw [pow_succ]; ring]
    have hne : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb2 : oddCoeffB ℓ (ℓ - 2) =
      (2 : ℚ) ^ (2 * ℓ - 4) / 3 * (ℓ + 1) * (2 * ℓ - 3) * (ℓ - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
    rw [show r + 3 - 2 = r + 1 by omega, show 2 * (r + 3) - 4 = 2 * r + 2 by omega,
      oddCoeffB_of_pos_le (by omega) (by omega)]
    have hfac : ((r + 3 + (r + 1))! : ℚ) =
        (2 * (r : ℚ) + 4) * (2 * r + 3) * (2 * r + 2) * (((2 * r + 1)! : ℚ)) := by
      rw [show r + 3 + (r + 1) = (2 * r + 1) + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hf3 : ((3 : ℕ)! : ℚ) = 6 := by norm_num [Nat.factorial]
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show r + 3 + 1 - (r + 1) = 3 by omega, hfac,
      hf3, show (2 : ℚ) ^ (2 * r + 2) = 2 * (2 : ℚ) ^ (2 * r + 1) by rw [pow_succ]; ring]
    have hne1 : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    have hne2 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hconvB :
      2 * oddCoeffB ℓ (ℓ + 1) * oddCoeffB ℓ (ℓ - 2) +
          2 * oddCoeffB ℓ ℓ * oddCoeffB ℓ (ℓ - 1) =
        oddCoeffC ℓ (2 * ℓ - 1) := by
    have h := oddCoeffC_conv_B (ℓ := ℓ) (s := 3) (by omega)
    rw [show 2 * (ℓ + 1) - 3 = 2 * ℓ - 1 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self,
      show ℓ + 1 - 1 = ℓ by omega, show ℓ + 1 - 2 = ℓ - 1 by omega,
      show ℓ + 1 - 3 = ℓ - 2 by omega]
    ring
  have hconvA :
      (2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 2) + 2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 3)) +
          (2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 2) + oddCoeffA ℓ (ℓ - 1) ^ 2) =
        oddCoeffC ℓ (2 * ℓ - 1) := by
    have h := oddCoeffC_conv_A (ℓ := ℓ) (s := 3) (by omega) hℓ
    rw [show 2 * (ℓ + 1) - 3 = 2 * ℓ - 1 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self]
    ring
  have hc : oddCoeffC ℓ (2 * ℓ - 1) =
      (2 : ℚ) ^ (4 * ℓ - 1) / 3 * (ℓ + 1) * (4 * ℓ - 1) * ℓ := by
    obtain ⟨_, hb_self, _⟩ := oddCoeff_sub_one (by omega : 1 ≤ ℓ)
    obtain ⟨_, hb1, _⟩ := oddCoeff_sub_two (by omega : 2 ≤ ℓ)
    rw [← hconvB, oddCoeffB_self_succ, hb_self, hb1, hb2]
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
    rw [show 2 * (r + 3) + 1 = 2 * r + 7 by omega,
      show 2 * (r + 3) - 3 = 2 * r + 3 by omega,
      show 2 * (r + 3) - 4 = 2 * r + 2 by omega,
      show 2 * (r + 3) = 2 * r + 6 by omega,
      show 4 * (r + 3) - 1 = 4 * r + 11 by omega,
      show (2 : ℚ) ^ (2 * r + 7) = 128 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 6) = 64 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 3) = 8 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 2) = 4 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (4 * r + 11) = 2048 * ((2 : ℚ) ^ (2 * r)) ^ 2 by
        rw [show 4 * r + 11 = 2 * r + 2 * r + 11 by omega, pow_add, pow_add]; ring]
    push_cast; ring
  exact ⟨ha3, hb2, hc, hconvB, hconvA⟩

/-- Fourth near-leading specialization (`τ = 4`) for odd `i = 2ℓ + 1` (`4 ≤ ℓ`): closed forms for
`a_{ℓ-4}`, `b_{ℓ-3}`, `c_{2ℓ-2}`, and both repaired convolution identities (restoring
`+ a_{ℓ-2}^2`). -/
theorem oddCoeff_sub_four {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    oddCoeffA ℓ (ℓ - 4) =
        (2 : ℚ) ^ (2 * ℓ - 8) / 3 * (ℓ - 3) * (2 * ℓ - 5) * (ℓ - 2) * (2 * ℓ - 3) ∧
      oddCoeffB ℓ (ℓ - 3) =
        (2 : ℚ) ^ (2 * ℓ - 8) / 3 * (ℓ + 1) * (2 * ℓ - 5) * (ℓ - 2) * (2 * ℓ - 3) ∧
      oddCoeffC ℓ (2 * ℓ - 2) =
        (2 : ℚ) ^ (4 * ℓ - 6) / 3 * (ℓ + 1) * (4 * ℓ - 3) * (2 * ℓ - 1) * (4 * ℓ - 1) ∧
      2 * oddCoeffB ℓ (ℓ + 1) * oddCoeffB ℓ (ℓ - 3) +
          2 * oddCoeffB ℓ ℓ * oddCoeffB ℓ (ℓ - 2) + oddCoeffB ℓ (ℓ - 1) ^ 2 =
        oddCoeffC ℓ (2 * ℓ - 2) ∧
      (2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 4) + 2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 3)) +
          (2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 3) +
            2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 2)) +
          oddCoeffA ℓ (ℓ - 2) ^ 2 =
        oddCoeffC ℓ (2 * ℓ - 2) := by
  have ha4 : oddCoeffA ℓ (ℓ - 4) =
      (2 : ℚ) ^ (2 * ℓ - 8) / 3 * (ℓ - 3) * (2 * ℓ - 5) * (ℓ - 2) * (2 * ℓ - 3) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 4 := ⟨ℓ - 4, by omega⟩
    rw [show r + 4 - 4 = r by omega, show 2 * (r + 4) - 8 = 2 * r by omega,
      oddCoeffA_of_le (by omega)]
    have hfac : ((r + 4 + r + 1)! : ℚ) =
        (2 * (r : ℚ) + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) *
          (((2 * r + 1)! : ℚ)) := by
      rw [show r + 4 + r + 1 = (2 * r + 1) + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf4 : ((4 : ℕ)! : ℚ) = 24 := by norm_num [Nat.factorial]
    rw [hfac, show r + 4 - r = 4 by omega, hf4,
      show (2 : ℚ) ^ (2 * r + 1) = 2 * (2 : ℚ) ^ (2 * r) by rw [pow_succ]; ring]
    have hne : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb3 : oddCoeffB ℓ (ℓ - 3) =
      (2 : ℚ) ^ (2 * ℓ - 8) / 3 * (ℓ + 1) * (2 * ℓ - 5) * (ℓ - 2) * (2 * ℓ - 3) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 4 := ⟨ℓ - 4, by omega⟩
    rw [show r + 4 - 3 = r + 1 by omega, show 2 * (r + 4) - 8 = 2 * r by omega,
      oddCoeffB_of_pos_le (by omega) (by omega)]
    have hfac : ((r + 4 + (r + 1))! : ℚ) =
        (2 * (r : ℚ) + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) *
          (((2 * r + 1)! : ℚ)) := by
      rw [show r + 4 + (r + 1) = (2 * r + 1) + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf4 : ((4 : ℕ)! : ℚ) = 24 := by norm_num [Nat.factorial]
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show r + 4 + 1 - (r + 1) = 4 by omega, hfac,
      hf4, show (2 : ℚ) ^ (2 * r + 1) = 2 * (2 : ℚ) ^ (2 * r) by rw [pow_succ]; ring]
    have hne1 : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    have hne2 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hconvB :
      2 * oddCoeffB ℓ (ℓ + 1) * oddCoeffB ℓ (ℓ - 3) +
          2 * oddCoeffB ℓ ℓ * oddCoeffB ℓ (ℓ - 2) + oddCoeffB ℓ (ℓ - 1) ^ 2 =
        oddCoeffC ℓ (2 * ℓ - 2) := by
    have h := oddCoeffC_conv_B (ℓ := ℓ) (s := 4) (by omega)
    rw [show 2 * (ℓ + 1) - 4 = 2 * ℓ - 2 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
      show 4 - 3 = 1 by rfl, Nat.sub_self, show ℓ + 1 - 1 = ℓ by omega,
      show ℓ + 1 - 2 = ℓ - 1 by omega, show ℓ + 1 - 3 = ℓ - 2 by omega,
      show ℓ + 1 - 4 = ℓ - 3 by omega]
    ring
  have hconvA :
      (2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 4) + 2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 3)) +
          (2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 3) +
            2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 2)) +
          oddCoeffA ℓ (ℓ - 2) ^ 2 =
        oddCoeffC ℓ (2 * ℓ - 2) := by
    have h := oddCoeffC_conv_A (ℓ := ℓ) (s := 4) (by omega) hℓ
    rw [show 2 * (ℓ + 1) - 4 = 2 * ℓ - 2 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
      show 4 - 3 = 1 by rfl, Nat.sub_self]
    ring
  have hc : oddCoeffC ℓ (2 * ℓ - 2) =
      (2 : ℚ) ^ (4 * ℓ - 6) / 3 * (ℓ + 1) * (4 * ℓ - 3) * (2 * ℓ - 1) * (4 * ℓ - 1) := by
    obtain ⟨_, hb_self, _⟩ := oddCoeff_sub_one (by omega : 1 ≤ ℓ)
    obtain ⟨_, hb1, _⟩ := oddCoeff_sub_two (by omega : 2 ≤ ℓ)
    obtain ⟨_, hb2, _, _, _⟩ := oddCoeff_sub_three (by omega : 3 ≤ ℓ)
    rw [← hconvB, oddCoeffB_self_succ, hb_self, hb1, hb2, hb3]
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 4 := ⟨ℓ - 4, by omega⟩
    rw [show 2 * (r + 4) + 1 = 2 * r + 9 by omega,
      show 2 * (r + 4) - 3 = 2 * r + 5 by omega,
      show 2 * (r + 4) - 4 = 2 * r + 4 by omega,
      show 2 * (r + 4) - 8 = 2 * r by omega,
      show 2 * (r + 4) = 2 * r + 8 by omega,
      show 4 * (r + 4) - 6 = 4 * r + 10 by omega,
      show (2 : ℚ) ^ (2 * r + 9) = 512 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 8) = 256 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 5) = 32 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 4) = 16 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (4 * r + 10) = 1024 * ((2 : ℚ) ^ (2 * r)) ^ 2 by
        rw [show 4 * r + 10 = 2 * r + 2 * r + 10 by omega, pow_add, pow_add]; ring]
    push_cast; ring
  exact ⟨ha4, hb3, hc, hconvB, hconvA⟩

/-- Counterexample at `ℓ = 4` refuting the `τ = 4` odd convolution display omitting `+ a_{ℓ-2}^2`
(`2329600 ≠ 1878016`). -/
theorem oddCoeff_tau_four_paper_counterexample :
    oddCoeffC 4 6 = 2329600 ∧
      (2 * oddCoeffA 4 4 * oddCoeffA 4 0 + 2 * oddCoeffA 4 4 * oddCoeffA 4 1) +
          (2 * oddCoeffA 4 3 * oddCoeffA 4 1 + 2 * oddCoeffA 4 3 * oddCoeffA 4 2) =
        1878016 ∧
      oddCoeffC 4 6 ≠
        (2 * oddCoeffA 4 4 * oddCoeffA 4 0 + 2 * oddCoeffA 4 4 * oddCoeffA 4 1) +
          (2 * oddCoeffA 4 3 * oddCoeffA 4 1 + 2 * oddCoeffA 4 3 * oddCoeffA 4 2) := by
  have ha4 : oddCoeffA 4 4 = 512 := by rw [oddCoeffA_self]; norm_num
  have ha0 : oddCoeffA 4 0 = 10 := by rw [oddCoeffA_zero]; norm_num
  obtain ⟨ha3, _, _⟩ := oddCoeff_sub_one (by decide : 1 ≤ 4)
  obtain ⟨ha2, _, _⟩ := oddCoeff_sub_two (by decide : 2 ≤ 4)
  obtain ⟨ha1, _, _, _, _⟩ := oddCoeff_sub_three (by decide : 3 ≤ 4)
  obtain ⟨_, _, hc, _, _⟩ := oddCoeff_sub_four (by decide : 4 ≤ 4)
  norm_num at ha3 ha2 ha1 hc
  refine ⟨hc, ?_, ?_⟩
  · rw [ha4, ha3, ha2, ha1, ha0]; norm_num
  · rw [hc, ha4, ha3, ha2, ha1, ha0]; norm_num

/-- Fifth near-leading specialization (`τ = 5`) for odd `i = 2ℓ + 1` (`5 ≤ ℓ`): closed forms for
`a_{ℓ-5}`, `b_{ℓ-4}`, `b_{ℓ-5}`, `c_{2ℓ-3}`, and both convolution identities. -/
theorem oddCoeff_sub_five {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    oddCoeffA ℓ (ℓ - 5) =
        (2 : ℚ) ^ (2 * ℓ - 9) / 15 * (ℓ - 4) * (2 * ℓ - 7) * (ℓ - 3) * (2 * ℓ - 5) * (ℓ - 2) ∧
      oddCoeffB ℓ (ℓ - 4) =
        (2 : ℚ) ^ (2 * ℓ - 9) / 15 * (ℓ + 1) * (2 * ℓ - 7) * (ℓ - 3) * (2 * ℓ - 5) * (ℓ - 2) ∧
      oddCoeffB ℓ (ℓ - 5) =
        (2 : ℚ) ^ (2 * (ℓ : ℤ) - 12) / 45 * (ℓ + 1) * (2 * ℓ - 9) * (ℓ - 4) * (2 * ℓ - 7) *
          (ℓ - 3) * (2 * ℓ - 5) ∧
      oddCoeffC ℓ (2 * ℓ - 3) =
        (2 : ℚ) ^ (4 * ℓ - 6) / 15 * (ℓ + 1) * (4 * ℓ - 5) * (ℓ - 1) * (4 * ℓ - 3) * (2 * ℓ - 1) ∧
      2 * oddCoeffB ℓ (ℓ + 1) * oddCoeffB ℓ (ℓ - 4) +
          2 * oddCoeffB ℓ ℓ * oddCoeffB ℓ (ℓ - 3) +
          2 * oddCoeffB ℓ (ℓ - 1) * oddCoeffB ℓ (ℓ - 2) =
        oddCoeffC ℓ (2 * ℓ - 3) ∧
      (2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 5) + 2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 4)) +
          (2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 4) +
            2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 3)) +
          (2 * oddCoeffA ℓ (ℓ - 2) * oddCoeffA ℓ (ℓ - 3) + oddCoeffA ℓ (ℓ - 2) ^ 2) =
        oddCoeffC ℓ (2 * ℓ - 3) := by
  have ha5 : oddCoeffA ℓ (ℓ - 5) =
      (2 : ℚ) ^ (2 * ℓ - 9) / 15 * (ℓ - 4) * (2 * ℓ - 7) * (ℓ - 3) * (2 * ℓ - 5) * (ℓ - 2) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 5 := ⟨ℓ - 5, by omega⟩
    rw [show r + 5 - 5 = r by omega, show 2 * (r + 5) - 9 = 2 * r + 1 by omega,
      oddCoeffA_of_le (by omega)]
    have hfac : ((r + 5 + r + 1)! : ℚ) =
        (2 * (r : ℚ) + 6) * (2 * r + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) *
          (((2 * r + 1)! : ℚ)) := by
      rw [show r + 5 + r + 1 = (2 * r + 1) + 5 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf5 : ((5 : ℕ)! : ℚ) = 120 := by norm_num [Nat.factorial]
    rw [hfac, show r + 5 - r = 5 by omega, hf5]
    have hne : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb4 : oddCoeffB ℓ (ℓ - 4) =
      (2 : ℚ) ^ (2 * ℓ - 9) / 15 * (ℓ + 1) * (2 * ℓ - 7) * (ℓ - 3) * (2 * ℓ - 5) * (ℓ - 2) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 5 := ⟨ℓ - 5, by omega⟩
    rw [show r + 5 - 4 = r + 1 by omega, show 2 * (r + 5) - 9 = 2 * r + 1 by omega,
      oddCoeffB_of_pos_le (by omega) (by omega)]
    have hfac : ((r + 5 + (r + 1))! : ℚ) =
        (2 * (r : ℚ) + 6) * (2 * r + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) *
          (((2 * r + 1)! : ℚ)) := by
      rw [show r + 5 + (r + 1) = (2 * r + 1) + 5 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf5 : ((5 : ℕ)! : ℚ) = 120 := by norm_num [Nat.factorial]
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show r + 5 + 1 - (r + 1) = 5 by omega, hfac,
      hf5]
    have hne1 : ((2 * r + 1)! : ℚ) ≠ 0 := by positivity
    have hne2 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hb5 : oddCoeffB ℓ (ℓ - 5) =
      (2 : ℚ) ^ (2 * (ℓ : ℤ) - 12) / 45 * (ℓ + 1) * (2 * ℓ - 9) * (ℓ - 4) * (2 * ℓ - 7) *
        (ℓ - 3) * (2 * ℓ - 5) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 5 := ⟨ℓ - 5, by omega⟩
    rw [show r + 5 - 5 = r by omega]
    have hz : (2 : ℚ) ^ (2 * ((r + 5 : ℕ) : ℤ) - 12) = (2 : ℚ) ^ (2 * r) / 4 := by
      rw [show 2 * ((r + 5 : ℕ) : ℤ) - 12 = ((2 * r : ℕ) : ℤ) - 2 by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast]
      norm_num
    rw [hz]
    rcases r with _ | s
    · rw [oddCoeffB_zero]; norm_num
    · rw [oddCoeffB_of_pos_le (by omega) (by omega)]
      have hfac : ((s + 1 + 5 + (s + 1))! : ℚ) =
          (2 * (s : ℚ) + 7) * (2 * s + 6) * (2 * s + 5) * (2 * s + 4) * (2 * s + 3) *
            (2 * s + 2) * (((2 * s + 1)! : ℚ)) := by
        rw [show s + 1 + 5 + (s + 1) = (2 * s + 1) + 6 by omega, Nat.factorial_succ,
          Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast; ring
      have hf6 : ((6 : ℕ)! : ℚ) = 720 := by norm_num [Nat.factorial]
      rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega,
        show s + 1 + 5 + 1 - (s + 1) = 6 by omega, hfac, hf6,
        show 2 * (s + 1) = (2 * s + 1) + 1 by omega, pow_succ']
      have hne1 : ((2 * s + 1)! : ℚ) ≠ 0 := by positivity
      have hne2 : ((s + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp; push_cast; ring
  have hconvB :
      2 * oddCoeffB ℓ (ℓ + 1) * oddCoeffB ℓ (ℓ - 4) +
          2 * oddCoeffB ℓ ℓ * oddCoeffB ℓ (ℓ - 3) +
          2 * oddCoeffB ℓ (ℓ - 1) * oddCoeffB ℓ (ℓ - 2) =
        oddCoeffC ℓ (2 * ℓ - 3) := by
    have h := oddCoeffC_conv_B (ℓ := ℓ) (s := 5) (by omega)
    rw [show 2 * (ℓ + 1) - 5 = 2 * ℓ - 3 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl,
      show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl, Nat.sub_self,
      show ℓ + 1 - 1 = ℓ by omega, show ℓ + 1 - 2 = ℓ - 1 by omega,
      show ℓ + 1 - 3 = ℓ - 2 by omega, show ℓ + 1 - 4 = ℓ - 3 by omega,
      show ℓ + 1 - 5 = ℓ - 4 by omega]
    ring
  have hconvA :
      (2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 5) + 2 * oddCoeffA ℓ ℓ * oddCoeffA ℓ (ℓ - 4)) +
          (2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 4) +
            2 * oddCoeffA ℓ (ℓ - 1) * oddCoeffA ℓ (ℓ - 3)) +
          (2 * oddCoeffA ℓ (ℓ - 2) * oddCoeffA ℓ (ℓ - 3) + oddCoeffA ℓ (ℓ - 2) ^ 2) =
        oddCoeffC ℓ (2 * ℓ - 3) := by
    have h := oddCoeffC_conv_A (ℓ := ℓ) (s := 5) (by omega) hℓ
    rw [show 2 * (ℓ + 1) - 5 = 2 * ℓ - 3 by omega] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl,
      show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl, Nat.sub_self]
    ring
  have hc : oddCoeffC ℓ (2 * ℓ - 3) =
      (2 : ℚ) ^ (4 * ℓ - 6) / 15 * (ℓ + 1) * (4 * ℓ - 5) * (ℓ - 1) * (4 * ℓ - 3) * (2 * ℓ - 1) := by
    obtain ⟨_, hb_self, _⟩ := oddCoeff_sub_one (by omega : 1 ≤ ℓ)
    obtain ⟨_, hb1, _⟩ := oddCoeff_sub_two (by omega : 2 ≤ ℓ)
    obtain ⟨_, hb2, _, _, _⟩ := oddCoeff_sub_three (by omega : 3 ≤ ℓ)
    obtain ⟨_, hb3, _, _, _⟩ := oddCoeff_sub_four (by omega : 4 ≤ ℓ)
    rw [← hconvB, oddCoeffB_self_succ, hb_self, hb1, hb2, hb3, hb4]
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 5 := ⟨ℓ - 5, by omega⟩
    rw [show 2 * (r + 5) + 1 = 2 * r + 11 by omega,
      show 2 * (r + 5) - 3 = 2 * r + 7 by omega,
      show 2 * (r + 5) - 4 = 2 * r + 6 by omega,
      show 2 * (r + 5) - 8 = 2 * r + 2 by omega,
      show 2 * (r + 5) - 9 = 2 * r + 1 by omega,
      show 2 * (r + 5) = 2 * r + 10 by omega,
      show 4 * (r + 5) - 6 = 4 * r + 14 by omega,
      show (2 : ℚ) ^ (2 * r + 11) = 2048 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 10) = 1024 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 7) = 128 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 6) = 64 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 2) = 4 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (2 * r + 1) = 2 * (2 : ℚ) ^ (2 * r) by rw [pow_add]; ring,
      show (2 : ℚ) ^ (4 * r + 14) = 16384 * ((2 : ℚ) ^ (2 * r)) ^ 2 by
        rw [show 4 * r + 14 = 2 * r + 2 * r + 14 by omega, pow_add, pow_add]; ring]
    push_cast; ring
  exact ⟨ha5, hb4, hb5, hc, hconvB, hconvA⟩

/-- Counterexample at `ℓ = 5` refuting the printed `a_{ℓ-5}` denominator (`/ 45`, `12 ≠ 4`), the
corrupted `b_{ℓ-4}` formula (`72 ≠ 1800`), the extra `ℓ` factor in `b_{ℓ-5}` (`1 ≠ 5`), and the
wrong exponent `2^{4ℓ-9}` in `c_{2ℓ-3}` (`60162048 ≠ 7520256`). -/
theorem oddCoeff_sub_five_paper_counterexample :
    (oddCoeffA 5 0 = 12 ∧
        oddCoeffA 5 0 ≠
          (2 : ℚ) ^ (2 * 5 - 9) / 45 * (5 - 4) * (2 * 5 - 7) * (5 - 3) * (2 * 5 - 5) *
            (5 - 2)) ∧
      (oddCoeffB 5 1 = 72 ∧
        oddCoeffB 5 1 ≠
          (2 : ℚ) ^ (2 * 5 - 9) / 3 * (5 + 1) * (2 * 5 - 7) * (5 - 3) * 5 * (2 * 5 - 5) *
            (5 - 2)) ∧
      (oddCoeffB 5 0 = 1 ∧
        oddCoeffB 5 0 ≠
          (2 : ℚ) ^ (2 * (5 : ℤ) - 12) / 45 * (5 + 1) * (2 * 5 - 9) * (5 - 4) * (2 * 5 - 7) *
            (5 - 3) * 5 * (2 * 5 - 5)) ∧
      (oddCoeffC 5 7 = 60162048 ∧
        oddCoeffC 5 7 ≠
          (2 : ℚ) ^ (4 * 5 - 9) / 15 * (5 + 1) * (4 * 5 - 5) * (5 - 1) * (4 * 5 - 3) *
            (2 * 5 - 1)) := by
  have ha0 : oddCoeffA 5 0 = 12 := by rw [oddCoeffA_zero]; norm_num
  have hb1 : oddCoeffB 5 1 = 72 := by rw [oddCoeffB_one]; norm_num
  have hb0 : oddCoeffB 5 0 = 1 := oddCoeffB_zero 5
  obtain ⟨_, _, _, hc, _, _⟩ := oddCoeff_sub_five (by decide : 5 ≤ 5)
  norm_num at hc
  refine ⟨⟨ha0, ?_⟩, ⟨hb1, ?_⟩, ⟨hb0, ?_⟩, ⟨hc, ?_⟩⟩
  · rw [ha0]; norm_num
  · rw [hb1]; norm_num
  · rw [hb0]; norm_num
  · rw [hc]; norm_num

/-! ### Sections 6 & 8.6: `i = 3` derivation typos and `m = 4, 5, 6` discriminant formulas -/

/-- Counterexample at `(a₀, a₁) = (4, 8)` refuting the printed `i = 3` derivation typos
`2 a₁ (a₀ - 1) = a₀^2 / 4 - a₀^2` and `a₁^2 = a₀^2 - 2 a₀`, paired with the repaired equations
`2 a₁ (a₀ - 1) = a₀^4 / 4 - a₀^2` and `a₁ = a₀^2 - 2 a₀`. -/
theorem i3_coeff_derivation_paper_counterexample :
    (2 * (8 : ℚ) * (4 - 1) ≠ (4 : ℚ) ^ 2 / 4 - 4 ^ 2 ∧
        (8 : ℚ) ^ 2 ≠ (4 : ℚ) ^ 2 - 2 * 4) ∧
      (2 * (8 : ℚ) * (4 - 1) = (4 : ℚ) ^ 4 / 4 - 4 ^ 2 ∧
        (8 : ℚ) = 4 ^ 2 - 2 * 4) := by
  norm_num

/-- Exact integer formulas for `discriminant 0 m k` at `m = 4, 5, 6`. -/
theorem discriminant_zero_four_five_six (k : ℤ) :
    discriminant 0 4 k = (2 * k * (k + 5)) ^ 2 - 200 ∧
      discriminant 0 5 k = (2 * k * (k + 6)) ^ 2 - 420 ∧
      discriminant 0 6 k = (2 * k * (k + 7)) ^ 2 - 784 := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [discriminant_zero_left]; norm_num; ring

/-- Counterexamples at `k = 1` refuting both the `(k + 4)` copy-paste typo in `m = 4, 5, 6` and
the swapped argument order `discriminant m 0 1` vs `discriminant 0 m 1` for `1 ≤ m ≤ 6`. -/
theorem discriminant_zero_four_five_six_paper_counterexamples :
    (discriminant 0 4 1 ≠ (2 * 1 * (1 + 4)) ^ 2 - 200 ∧
        discriminant 0 5 1 ≠ (2 * 1 * (1 + 4)) ^ 2 - 420 ∧
        discriminant 0 6 1 ≠ (2 * 1 * (1 + 4)) ^ 2 - 784) ∧
      (discriminant 1 0 1 ≠ discriminant 0 1 1 ∧
        discriminant 1 0 1 ≠ (2 * 1 * (1 + 2)) ^ 2 - 4 ∧
        discriminant 2 0 1 ≠ discriminant 0 2 1 ∧
        discriminant 2 0 1 ≠ (2 * 1 * (1 + 3)) ^ 2 - 24 ∧
        discriminant 3 0 1 ≠ discriminant 0 3 1 ∧
        discriminant 3 0 1 ≠ (2 * 1 * (1 + 4)) ^ 2 - 80 ∧
        discriminant 4 0 1 ≠ discriminant 0 4 1 ∧
        discriminant 4 0 1 ≠ (2 * 1 * (1 + 4)) ^ 2 - 200 ∧
        discriminant 5 0 1 ≠ discriminant 0 5 1 ∧
        discriminant 5 0 1 ≠ (2 * 1 * (1 + 4)) ^ 2 - 420 ∧
        discriminant 6 0 1 ≠ discriminant 0 6 1 ∧
        discriminant 6 0 1 ≠ (2 * 1 * (1 + 4)) ^ 2 - 784) := by
  rw [discriminant_zero_middle, discriminant_zero_middle, discriminant_zero_middle,
    discriminant_zero_middle, discriminant_zero_middle, discriminant_zero_middle,
    quadraticNumberInt_def, quadraticNumberInt_def, quadraticNumberInt_def,
    quadraticNumberInt_def, quadraticNumberInt_def, quadraticNumberInt_def]
  rw [discriminant_zero_left, discriminant_zero_left, discriminant_zero_left,
    discriminant_zero_left, discriminant_zero_left, discriminant_zero_left]
  norm_num

end Papers.arxiv_2508_06598
