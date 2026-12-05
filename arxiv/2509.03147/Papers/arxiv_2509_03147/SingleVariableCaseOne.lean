module

/- Source paper attribution (adapted work):
   Title: Colored base-3 partitions, sequences of polynomials, and perfect numbers
   Authors: Karl Dilcher, Larry Ericksen
   Source: https://arxiv.org/abs/2509.03147 (arXiv:2509.03147, 2025-09-03)
   Copyright © 2025 Karl Dilcher, Larry Ericksen.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the authors or licensor is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2509_03147.ChebyshevSubsequences

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Single-Variable Polynomials: The Case $Z_1 = (1, 1, z, 1)$

Formalization of Section 4, Section 6.2 (for $Q_n^{(1)}$ and $R_n^{(1)}$), and Section 6.3 of
Karl Dilcher and Larry Ericksen, *Colored base-3 partitions, sequences of polynomials, and perfect
numbers* (`arXiv:2509.03147`, `perfect7.tex`).

We specialize the four-variable subsequences `base3Q` and `base3R` to `(1, 1, Polynomial.X, 1)`
over any commutative ring `R`, obtaining the univariate polynomials `polyQ1 R n` and `polyR1 R n`.
We compute the specialized recurrence parameters `base3W1` and `base3W2` (recording and repairing a
factor typo in the printed paper), prove Table 2 (`0 ≤ n ≤ 5`), establish the combinatorial
interpretation via `restrictedBase3Partitions` and `singleUnmarkedCount` (Proposition 4.1), derive
the Chebyshev `U` and `T` representations (`\eqref{4.4}`–`\eqref{4.5}`), prove the algebraic
sum/difference/square identities (Proposition 4.2), explicit binomial sums (Corollary 4.3), leading
and constant coefficients (`\eqref{4.3}`), combinatorial binomial formulas (Corollary 4.4 and
Example 4), shifted expansions at `X - 2` and `X - 1` (Corollary 4.5), full zero-distribution and
explicit root characterizations on `Re(z) = -2` (Proposition 4.6 and Section 6.2), and divisibility
and non-divisibility properties (Section 6.3).

## Main declarations

- Specialization & recurrences: `base3W1_caseOne_eval`, `base3W2_caseOne_eval`, `base3W1_caseOne`,
  `base3W2_caseOne`, `base3W2_caseOne_zero_ne_printed`, `base3W2_caseOne_ne_printed`, `polyQ1`,
  `polyR1`, `polyQ1_def`, `polyR1_def`, `map_polyQ1`, `map_polyR1`, `eval_polyQ1`, `eval_polyR1`,
  `polyQ1_eq_base3Seq_of_pos`, `polyR1_eq_base3Seq`, `polyQ1_zero`, `polyQ1_one`, `polyR1_zero`,
  `polyR1_one`, `polyQ1_succ`, `polyR1_succ`, `polyQ1_add_two`, `polyQ1_recurrence`,
  `polyR1_add_two`, `polyR1_recurrence`.
- Table 2 & Proposition 4.1: `polyQ1_two`..`polyQ1_five`, `polyR1_two`..`polyR1_five`,
  `natDegree_polyQ1_le`, `natDegree_polyR1_le`, `coeff_polyQ1_eq_card`, `coeff_polyR1_eq_card`,
  `polyQ1_eq_sum_card`, `polyR1_eq_sum_card`.
- Chebyshev & Proposition 4.2: `eval_polyQ1_succ_eq_mul_chebyshevU`,
  `eval_polyR1_eq_mul_chebyshevT`, `eval_polyQ1_succ_complex`, `eval_polyR1_complex`,
  `eval_polyQ1_succ_real`, `eval_polyR1_real`, `polyR1_sub_polyQ1`, `polyR1_add_polyQ1`,
  `polyR1_sq_sub_polyQ1_sq`.
- Corollaries 4.3–4.5, `\eqref{4.3}`, & Example 4: `two_mul_polyQ1`, `two_mul_polyR1`,
  `polyQ1_eq_div`, `polyR1_eq_div`, `eval_polyQ1_eq_div`, `eval_polyR1_eq_div`,
  `two_dvd_three_pow_sub_one`, `two_dvd_three_pow_add_one`, `polyQ1_eq_sum`, `polyR1_eq_sum`,
  `coeff_polyQ1_eq_choose`, `coeff_polyR1_eq_choose`, `coeff_polyQ1_zero`, `coeff_polyQ1_sub_one`,
  `coeff_polyR1_zero`, `coeff_polyR1_self`, `polyR1_monic`, `natDegree_polyR1`,
  `card_restrictedBase3Partitions_singleUnmarkedCount_Q1`,
  `card_restrictedBase3Partitions_singleUnmarkedCount_R1`, `example4_Q1`, `example4_R1`,
  `polyQ1_comp_X_sub_two`, `polyR1_comp_X_sub_two`,
  `polyR1_comp_X_sub_one_sub_polyQ1_comp_X_sub_one`.
- Zeros & Divisibility: `eval_neg_two_polyQ1_zero`, `isRoot_zero_polyQ1_zero`,
  `isRoot_polyQ1_iff_pow_eq`, `isRoot_polyR1_iff_pow_eq`, `re_eq_neg_two_of_isRoot_polyQ1`,
  `isRoot_neg_two_polyQ1_two_mul`, `not_isRoot_neg_two_polyQ1_two_mul_add_one`,
  `re_eq_neg_two_of_isRoot_polyR1`, `isRoot_neg_two_polyR1_two_mul_add_one`,
  `not_isRoot_neg_two_polyR1_two_mul`, `roots_U_complex`, `roots_T_complex`, `roots_polyQ1_complex`,
  `roots_polyR1_complex`, `isRoot_polyQ1_iff_exists_cos`, `isRoot_polyR1_iff_exists_cos`,
  `polyQ1_dvd_of_dvd`, `polyR1_six`, `polyR1_two_dvd_polyR1_six`, `not_polyR1_one_dvd_polyR1_six`,
  `not_polyR1_three_dvd_polyR1_six`.

## Source correspondence

Anchored to `perfect7.tex` (Sections 4, 6.2, and 6.3):
- `\eqref{4.1}`: `base3W1_caseOne`, `base3W2_caseOne`, `base3W2_caseOne_zero_ne_printed`,
  `base3W2_caseOne_ne_printed`.
- Proposition 4.1 (`\label{prop:4.1}`, `\eqref{4.2}`): `natDegree_polyQ1_le`, `natDegree_polyR1_le`,
  `coeff_polyQ1_eq_card`, `coeff_polyR1_eq_card`, `polyQ1_eq_sum_card`, `polyR1_eq_sum_card`.
- Table 2 & `\eqref{4.3}`: `polyQ1_zero`..`polyQ1_five`, `polyR1_zero`..`polyR1_five`,
  `coeff_polyQ1_zero`, `coeff_polyQ1_sub_one`, `coeff_polyR1_zero`, `coeff_polyR1_self`.
- `\eqref{4.4}`–`\eqref{4.5}`: `eval_polyQ1_succ_complex`, `eval_polyR1_complex`,
  `eval_polyQ1_succ_eq_mul_chebyshevU`, `eval_polyR1_eq_mul_chebyshevT`.
- Proposition 4.2 (`\label{prop:4.2}`, `\eqref{4.6}`–`\eqref{4.8}`): `polyR1_sub_polyQ1`,
  `polyR1_sq_sub_polyQ1_sq`, `polyR1_add_polyQ1`.
- Corollary 4.3 (`\label{cor:4.3}`, `\eqref{4.12}`–`\eqref{4.13}`): `two_mul_polyQ1`,
  `two_mul_polyR1`, `polyQ1_eq_div`, `polyR1_eq_div`, `polyQ1_eq_sum`, `polyR1_eq_sum`.
- Corollary 4.4 & Example 4:
  `card_restrictedBase3Partitions_singleUnmarkedCount_Q1`,
  `card_restrictedBase3Partitions_singleUnmarkedCount_R1`, `example4_Q1`, `example4_R1`.
- Corollary 4.5 (`\label{cor:4.5}`, `\eqref{4.14}`) & shifted difference (`lines 671–673`):
  `polyQ1_comp_X_sub_two`, `polyR1_comp_X_sub_two`,
  `polyR1_comp_X_sub_one_sub_polyQ1_comp_X_sub_one`.
- Proposition 4.6 & Section 6.2 (`\eqref{4.15}` + `\eqref{6.5}`):
  `eval_neg_two_polyQ1_zero`, `re_eq_neg_two_of_isRoot_polyQ1`, `isRoot_neg_two_polyQ1_two_mul`,
  `not_isRoot_neg_two_polyQ1_two_mul_add_one`, `re_eq_neg_two_of_isRoot_polyR1`,
  `isRoot_neg_two_polyR1_two_mul_add_one`, `not_isRoot_neg_two_polyR1_two_mul`,
  `roots_polyQ1_complex`, `roots_polyR1_complex`, `isRoot_polyQ1_iff_exists_cos`,
  `isRoot_polyR1_iff_exists_cos`.
- Section 6.3 (`\label{cor:6.3}` for `j = 1` & `R_6^{(1)}`): `polyQ1_dvd_of_dvd`, `polyR1_six`,
  `polyR1_two_dvd_polyR1_six`, `not_polyR1_one_dvd_polyR1_six`, `not_polyR1_three_dvd_polyR1_six`.

## Formalization notes

- Proposition 4.1 assumes `1 ≤ n`; for `Q_n^{(1)}` this guard is used (`polyQ1 ℤ 0 = 0` whereas
  `restrictedBase3Count 0 = 1`), while for `R_n^{(1)}` the formulas hold for all `n : ℕ`.
- Proposition 4.6 for `Q_n^{(1)}` carries `1 ≤ n` since `Q_0^{(1)} = 0` (`isRoot_zero_polyQ1_zero`).
- `\eqref{4.4}`–`\eqref{4.5}` and `\eqref{4.15}` carry `(z + 1) * (z + 3) ≠ 0`, and in
  `\eqref{6.5}` the zeros of `Q_n^{(1)}(z)` (`1 ≤ n`) arise from `U_{n-1}(v)` at
  `v_k = cos ((k + 1) * π / n)` for `0 ≤ k < n - 1`.

## Formalization Notes

In `perfect7.tex` (`\eqref{4.1}`, Section 4, line 481):
- The printed formula states $W_2^{(1)}(z) = (z+1)(z+2)$, whereas expanding `\eqref{3.3}` at
  $Z_1 = (1, 1, z, 1)$ yields $(z+1)(z+3)$ (used downstream in `\eqref{4.4}`, `\eqref{4.5}`, and
  `\eqref{4.7}`). `base3W2_caseOne` proves the exact identity and
  `base3W2_caseOne_zero_ne_printed` / `base3W2_caseOne_ne_printed` witness the discrepancy (see
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2509_03147

open Combinatorics Polynomial
open scoped BigOperators Finset

/-! ### Specialization `Z₁ = (1, 1, z, 1)`, `\eqref{4.1}`, and recurrences -/

/-- Value of `base3W1` at `(1, 1, z, 1)` over any commutative semiring `R`: `2 * (z + 2)`. -/
theorem base3W1_caseOne_eval {R : Type*} [CommSemiring R] (z : R) :
    base3W1 1 1 z 1 = 2 * (z + 2) := by rw [base3W1_def]; ring

/-- Value of `base3W2` at `(1, 1, z, 1)` over any commutative semiring `R`: `(z + 1) * (z + 3)`. -/
theorem base3W2_caseOne_eval {R : Type*} [CommSemiring R] (z : R) :
    base3W2 1 1 z 1 = (z + 1) * (z + 3) := by rw [base3W2_def]; ring

/-- Polynomial specialization `W₁^{(1)}(X) = 2 * (X + 2)` in `R[X]`. -/
@[simp] theorem base3W1_caseOne {R : Type*} [CommSemiring R] :
    base3W1 (1 : R[X]) 1 Polynomial.X 1 = 2 * (Polynomial.X + 2) :=
  base3W1_caseOne_eval Polynomial.X

/-- Polynomial specialization `W₂^{(1)}(X) = (X + 1) * (X + 3)` in `R[X]`. -/
@[simp] theorem base3W2_caseOne {R : Type*} [CommSemiring R] :
    base3W2 (1 : R[X]) 1 Polynomial.X 1 = (Polynomial.X + 1) * (Polynomial.X + 3) :=
  base3W2_caseOne_eval Polynomial.X

/-- Scalar witness at `z = 0` showing `base3W2 (1 : ℤ) 1 0 1 ≠ (0 + 1) * (0 + 2)`. -/
theorem base3W2_caseOne_zero_ne_printed : base3W2 (1 : ℤ) 1 0 1 ≠ (0 + 1) * (0 + 2) := by
  rw [base3W2_caseOne_eval]; norm_num

/-- Polynomial witness showing `base3W2 (1 : ℤ[X]) 1 X 1 ≠ (X + 1) * (X + 2)`. -/
theorem base3W2_caseOne_ne_printed :
    base3W2 (1 : ℤ[X]) 1 Polynomial.X 1 ≠ (Polynomial.X + 1) * (Polynomial.X + 2) := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  simp only [base3W2_caseOne, eval_mul, eval_add, eval_X, eval_ofNat, eval_one] at hev
  norm_num at hev

/-- Single-variable polynomial `Q_n^{(1)}(X) ∈ R[X]` obtained by specializing `base3Q` to
`(1, 1, Polynomial.X, 1)`. -/
noncomputable def polyQ1 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (1 : R[X]) 1 Polynomial.X 1 n

/-- Definitional unfolding of `polyQ1`. -/
theorem polyQ1_def (R : Type*) [CommRing R] (n : ℕ) :
    polyQ1 R n = base3Q (1 : R[X]) 1 Polynomial.X 1 n := rfl

/-- Single-variable polynomial `R_n^{(1)}(X) ∈ R[X]` obtained by specializing `base3R` to
`(1, 1, Polynomial.X, 1)`. -/
noncomputable def polyR1 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3R (1 : R[X]) 1 Polynomial.X 1 n

/-- Definitional unfolding of `polyR1`. -/
theorem polyR1_def (R : Type*) [CommRing R] (n : ℕ) :
    polyR1 R n = base3R (1 : R[X]) 1 Polynomial.X 1 n := rfl

/-- Ring-homomorphism functoriality for `polyQ1`. -/
@[simp] theorem map_polyQ1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyQ1 R n).map φ = polyQ1 S n := by
  rw [polyQ1_def, polyQ1_def, ← Polynomial.coe_mapRingHom, map_base3Q]; simp

/-- Ring-homomorphism functoriality for `polyR1`. -/
@[simp] theorem map_polyR1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyR1 R n).map φ = polyR1 S n := by
  rw [polyR1_def, polyR1_def, ← Polynomial.coe_mapRingHom, map_base3R]; simp

/-- Evaluating `polyQ1 R n` at `z : R` equals `base3Q 1 1 z 1 n`. -/
@[simp] theorem eval_polyQ1 {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (polyQ1 R n).eval z = base3Q 1 1 z 1 n := by
  rw [polyQ1_def, ← Polynomial.coe_evalRingHom, map_base3Q]; simp

/-- Evaluating `polyR1 R n` at `z : R` equals `base3R 1 1 z 1 n`. -/
@[simp] theorem eval_polyR1 {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (polyR1 R n).eval z = base3R 1 1 z 1 n := by
  rw [polyR1_def, ← Polynomial.coe_evalRingHom, map_base3R]; simp

/-- For `1 ≤ n`, `polyQ1 R n` equals `base3Seq 1 1 Polynomial.X 1 ((3 ^ n - 3) / 2)`. -/
theorem polyQ1_eq_base3Seq_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    polyQ1 R n = base3Seq (1 : R[X]) 1 Polynomial.X 1 ((3 ^ n - 3) / 2) :=
  base3Q_eq_base3Seq_of_pos (1 : R[X]) 1 Polynomial.X 1 hn

/-- For all `n : ℕ`, `polyR1 R n` equals `base3Seq 1 1 Polynomial.X 1 ((3 ^ n - 1) / 2)`. -/
theorem polyR1_eq_base3Seq (R : Type*) [CommRing R] (n : ℕ) :
    polyR1 R n = base3Seq (1 : R[X]) 1 Polynomial.X 1 ((3 ^ n - 1) / 2) :=
  base3R_def (1 : R[X]) 1 Polynomial.X 1 n

/-- Initial value `Q₀^{(1)}(X) = 0`. -/
@[simp] theorem polyQ1_zero (R : Type*) [CommRing R] : polyQ1 R 0 = 0 :=
  base3Q_zero (1 : R[X]) 1 Polynomial.X 1

/-- Initial value `Q₁^{(1)}(X) = 1`. -/
@[simp] theorem polyQ1_one (R : Type*) [CommRing R] : polyQ1 R 1 = 1 :=
  base3Q_one (1 : R[X]) 1 Polynomial.X 1

/-- Initial value `R₀^{(1)}(X) = 1`. -/
@[simp] theorem polyR1_zero (R : Type*) [CommRing R] : polyR1 R 0 = 1 :=
  base3R_zero (1 : R[X]) 1 Polynomial.X 1

/-- Initial value `R₁^{(1)}(X) = X + 2`. -/
@[simp] theorem polyR1_one (R : Type*) [CommRing R] : polyR1 R 1 = Polynomial.X + 2 := by
  rw [polyR1_def, base3R_one]; ring

/-- Coupled one-step identity `Q_{n + 1}^{(1)}(X) = R_n^{(1)}(X) + (X + 2) * Q_n^{(1)}(X)`. -/
theorem polyQ1_succ (R : Type*) [CommRing R] (n : ℕ) :
    polyQ1 R (n + 1) = polyR1 R n + (Polynomial.X + 2) * polyQ1 R n := by
  rw [polyQ1_def, polyQ1_def, polyR1_def, base3Q_succ]; ring

/-- Coupled one-step identity `R_{n + 1}^{(1)}(X) = (X + 2) * R_n^{(1)}(X) + Q_n^{(1)}(X)`. -/
theorem polyR1_succ (R : Type*) [CommRing R] (n : ℕ) :
    polyR1 R (n + 1) = (Polynomial.X + 2) * polyR1 R n + polyQ1 R n := by
  rw [polyR1_def, polyR1_def, polyQ1_def, base3R_succ]; ring

/-- Second-order linear recurrence for `polyQ1` in shifted form. -/
theorem polyQ1_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyQ1 R (n + 2) = 2 * (Polynomial.X + 2) * polyQ1 R (n + 1) -
      (Polynomial.X + 1) * (Polynomial.X + 3) * polyQ1 R n := by
  rw [polyQ1_def, polyQ1_def, polyQ1_def, base3Q_add_two, base3W1_caseOne, base3W2_caseOne]

/-- Second-order linear recurrence for `polyQ1` indexed at `n ≥ 2`. -/
theorem polyQ1_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyQ1 R n = 2 * (Polynomial.X + 2) * polyQ1 R (n - 1) -
      (Polynomial.X + 1) * (Polynomial.X + 3) * polyQ1 R (n - 2) := by
  rw [polyQ1_def, polyQ1_def, polyQ1_def, base3Q_recurrence _ _ _ _ hn,
    base3W1_caseOne, base3W2_caseOne]

/-- Second-order linear recurrence for `polyR1` in shifted form. -/
theorem polyR1_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyR1 R (n + 2) = 2 * (Polynomial.X + 2) * polyR1 R (n + 1) -
      (Polynomial.X + 1) * (Polynomial.X + 3) * polyR1 R n := by
  rw [polyR1_def, polyR1_def, polyR1_def, base3R_add_two, base3W1_caseOne, base3W2_caseOne]

/-- Second-order linear recurrence for `polyR1` indexed at `n ≥ 2`. -/
theorem polyR1_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyR1 R n = 2 * (Polynomial.X + 2) * polyR1 R (n - 1) -
      (Polynomial.X + 1) * (Polynomial.X + 3) * polyR1 R (n - 2) := by
  rw [polyR1_def, polyR1_def, polyR1_def, base3R_recurrence _ _ _ _ hn,
    base3W1_caseOne, base3W2_caseOne]

/-! ### Explicit small-index polynomials (`0 ≤ n ≤ 5`) and combinatorial interpretation -/

/-- Explicit polynomial `Q₂^{(1)}(X) = 2X + 4`. -/
theorem polyQ1_two (R : Type*) [CommRing R] : polyQ1 R 2 = 2 * Polynomial.X + 4 := by
  rw [polyQ1_add_two R 0, polyQ1_one, polyQ1_zero]; ring

/-- Explicit polynomial `Q₃^{(1)}(X) = 3X² + 12X + 13`. -/
theorem polyQ1_three (R : Type*) [CommRing R] :
    polyQ1 R 3 = 3 * Polynomial.X ^ 2 + 12 * Polynomial.X + 13 := by
  rw [polyQ1_add_two R 1, polyQ1_two, polyQ1_one]; ring

/-- Explicit polynomial `Q₄^{(1)}(X) = 4X³ + 24X² + 52X + 40`. -/
theorem polyQ1_four (R : Type*) [CommRing R] :
    polyQ1 R 4 = 4 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 + 52 * Polynomial.X + 40 := by
  rw [polyQ1_add_two R 2, polyQ1_three, polyQ1_two]; ring

/-- Explicit polynomial `Q₅^{(1)}(X) = 5X⁴ + 40X³ + 130X² + 200X + 121`. -/
theorem polyQ1_five (R : Type*) [CommRing R] :
    polyQ1 R 5 = 5 * Polynomial.X ^ 4 + 40 * Polynomial.X ^ 3 + 130 * Polynomial.X ^ 2 +
      200 * Polynomial.X + 121 := by
  rw [polyQ1_add_two R 3, polyQ1_four, polyQ1_three]; ring

/-- Explicit polynomial `R₂^{(1)}(X) = X² + 4X + 5`. -/
theorem polyR1_two (R : Type*) [CommRing R] :
    polyR1 R 2 = Polynomial.X ^ 2 + 4 * Polynomial.X + 5 := by
  rw [polyR1_add_two R 0, polyR1_one, polyR1_zero]; ring

/-- Explicit polynomial `R₃^{(1)}(X) = X³ + 6X² + 15X + 14`. -/
theorem polyR1_three (R : Type*) [CommRing R] :
    polyR1 R 3 = Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + 15 * Polynomial.X + 14 := by
  rw [polyR1_add_two R 1, polyR1_two, polyR1_one]; ring

/-- Explicit polynomial `R₄^{(1)}(X) = X⁴ + 8X³ + 30X² + 56X + 41`. -/
theorem polyR1_four (R : Type*) [CommRing R] :
    polyR1 R 4 = Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 +
      56 * Polynomial.X + 41 := by
  rw [polyR1_add_two R 2, polyR1_three, polyR1_two]; ring

/-- Explicit polynomial `R₅^{(1)}(X) = X⁵ + 10X⁴ + 50X³ + 140X² + 205X + 122`. -/
theorem polyR1_five (R : Type*) [CommRing R] :
    polyR1 R 5 = Polynomial.X ^ 5 + 10 * Polynomial.X ^ 4 + 50 * Polynomial.X ^ 3 +
      140 * Polynomial.X ^ 2 + 205 * Polynomial.X + 122 := by
  rw [polyR1_add_two R 3, polyR1_four, polyR1_three]; ring

private lemma natDegree_polyQ1_and_polyR1_le (R : Type*) [CommRing R] (n : ℕ) :
    (polyQ1 R n).natDegree ≤ n - 1 ∧ (polyR1 R n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq_mul : ((Polynomial.X + 2 : R[X]) * polyQ1 R n).natDegree ≤ n := by
      cases n with
      | zero => simp
      | succ m =>
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (Polynomial.X + 2 : R[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_X_le])
        omega
    have hq : (polyQ1 R (n + 1)).natDegree ≤ n := by
      rw [polyQ1_succ]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le ih.2 hq_mul)
    have hr_mul : ((Polynomial.X + 2 : R[X]) * polyR1 R n).natDegree ≤ n + 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.X + 2 : R[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_X_le])
      omega
    have hr : (polyR1 R (n + 1)).natDegree ≤ n + 1 := by
      rw [polyR1_succ]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le hr_mul (by omega))
    exact ⟨by simpa using hq, hr⟩

/-- Degree upper bound `(polyQ1 R n).natDegree ≤ n - 1` over any commutative ring `R`. -/
theorem natDegree_polyQ1_le (R : Type*) [CommRing R] (n : ℕ) :
    (polyQ1 R n).natDegree ≤ n - 1 :=
  (natDegree_polyQ1_and_polyR1_le R n).1

/-- Degree upper bound `(polyR1 R n).natDegree ≤ n` over any commutative ring `R`. -/
theorem natDegree_polyR1_le (R : Type*) [CommRing R] (n : ℕ) :
    (polyR1 R n).natDegree ≤ n :=
  (natDegree_polyQ1_and_polyR1_le R n).2

/-- For `1 ≤ n`, the `k`-th coefficient of `polyQ1 ℤ n` counts the restricted colored base-3
partitions of `(3 ^ n - 3) / 2` having `k` single unmarked parts. -/
theorem coeff_polyQ1_eq_card {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyQ1 ℤ n).coeff k =
      #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | singleUnmarkedCount Λ = k} := by
  classical
  rw [polyQ1_eq_base3Seq_of_pos ℤ hn, base3Seq_eq_sum_restrictedBase3Partitions,
    Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  simp only [one_pow, one_mul, mul_one, Polynomial.coeff_X_pow, eq_comm (a := k)]
  split_ifs <;> simp

/-- For all `n : ℕ`, the `k`-th coefficient of `polyR1 ℤ n` counts the restricted colored base-3
partitions of `(3 ^ n - 1) / 2` having `k` single unmarked parts. -/
theorem coeff_polyR1_eq_card (n k : ℕ) :
    (polyR1 ℤ n).coeff k =
      #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 1) / 2) | singleUnmarkedCount Λ = k} := by
  classical
  rw [polyR1_eq_base3Seq ℤ n, base3Seq_eq_sum_restrictedBase3Partitions,
    Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  simp only [one_pow, one_mul, mul_one, Polynomial.coeff_X_pow, eq_comm (a := k)]
  split_ifs <;> simp

/-- Combinatorial polynomial expansion of `polyQ1 ℤ n` over `Finset.range n` for `1 ≤ n`. -/
theorem polyQ1_eq_sum_card {n : ℕ} (hn : 1 ≤ n) :
    polyQ1 ℤ n = ∑ k ∈ Finset.range n,
      Polynomial.C (#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
        singleUnmarkedCount Λ = k} : ℤ) * Polynomial.X ^ k := by
  have hdeg : (polyQ1 ℤ n).natDegree < n := by
    have hle := natDegree_polyQ1_le ℤ n
    omega
  rw [Polynomial.as_sum_range' (polyQ1 ℤ n) n hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_polyQ1_eq_card hn k, Polynomial.C_mul_X_pow_eq_monomial]

/-- Combinatorial polynomial expansion of `polyR1 ℤ n` over `Finset.range (n + 1)`. -/
theorem polyR1_eq_sum_card (n : ℕ) :
    polyR1 ℤ n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 1) / 2) |
        singleUnmarkedCount Λ = k} : ℤ) * Polynomial.X ^ k := by
  have hdeg : (polyR1 ℤ n).natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_polyR1_le ℤ n)
  rw [Polynomial.as_sum_range' (polyR1 ℤ n) (n + 1) hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_polyR1_eq_card n k, Polynomial.C_mul_X_pow_eq_monomial]

/-! ### Chebyshev representations and sum/difference/square identities -/

/-- Algebraic Chebyshev `U_n` formula for `(polyQ1 K (n + 1)).eval z` over any field `K` of
characteristic `≠ 2` given `s ≠ 0` with `s ^ 2 = (z + 1) * (z + 3)`. -/
theorem eval_polyQ1_succ_eq_mul_chebyshevU {K : Type*} [Field K] [NeZero (2 : K)]
    {z s : K} (hs0 : s ≠ 0) (hs2 : s ^ 2 = (z + 1) * (z + 3)) (n : ℕ) :
    (polyQ1 K (n + 1)).eval z =
      s ^ n * (Polynomial.Chebyshev.U K n).eval ((z + 2) / s) := by
  have hs2' : s ^ 2 = base3W2 (1 : K) 1 z 1 := by
    rw [base3W2_caseOne_eval]
    exact hs2
  have h := base3Q_succ_eq_mul_chebyshevU (1 : K) 1 z 1 hs0 hs2' n
  rw [eval_polyQ1, h, base3W1_caseOne_eval]
  have hdiv : 2 * (z + 2) / (2 * s) = (z + 2) / s := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    field_simp [h2, hs0]
  rw [hdiv]

/-- Algebraic Chebyshev `T_n` formula for `(polyR1 K n).eval z` over any field `K` of
characteristic `≠ 2` given `s ≠ 0` with `s ^ 2 = (z + 1) * (z + 3)`. -/
theorem eval_polyR1_eq_mul_chebyshevT {K : Type*} [Field K] [NeZero (2 : K)]
    {z s : K} (hs0 : s ≠ 0) (hs2 : s ^ 2 = (z + 1) * (z + 3)) (n : ℕ) :
    (polyR1 K n).eval z =
      s ^ n * (Polynomial.Chebyshev.T K n).eval ((z + 2) / s) := by
  have hs2' : s ^ 2 = base3W2 (1 : K) 1 z 1 := by rw [base3W2_caseOne_eval]; exact hs2
  have h := base3R_eq_mul_chebyshevT_add (1 : K) 1 z 1 hs0 hs2' n
  rw [eval_polyR1, h, base3W1_caseOne_eval]
  have hzero : (1 + 1 + z - (1 * 1 * z + 1 * 1 + 1 * 1)) / 2 = 0 := by ring
  have hdiv : 2 * (z + 2) / (2 * s) = (z + 2) / s := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2; field_simp [h2, hs0]
  rw [hzero, zero_mul, add_zero, hdiv]

/-- Complex Chebyshev `U_n` representation of `(polyQ1 ℂ (n + 1)).eval z` when
`(z + 1) * (z + 3) ≠ 0`. -/
theorem eval_polyQ1_succ_complex {z : ℂ} (hz : (z + 1) * (z + 3) ≠ 0) (n : ℕ) :
    (polyQ1 ℂ (n + 1)).eval z = ((z + 1) * (z + 3)) ^ ((n : ℂ) / 2) *
      (Polynomial.Chebyshev.U ℂ n).eval ((z + 2) / ((z + 1) * (z + 3)) ^ (1 / 2 : ℂ)) := by
  have hw2 : base3W2 (1 : ℂ) 1 z 1 ≠ 0 := by rw [base3W2_caseOne_eval]; exact hz
  have h := base3Q_succ_complex hw2 n
  rw [eval_polyQ1, h, base3W1_caseOne_eval, base3W2_caseOne_eval]
  have hdiv : 2 * (z + 2) / (2 * ((z + 1) * (z + 3)) ^ (1 / 2 : ℂ)) =
      (z + 2) / ((z + 1) * (z + 3)) ^ (1 / 2 : ℂ) := by field_simp
  rw [hdiv]

/-- Complex Chebyshev `T_n` representation of `(polyR1 ℂ n).eval z` when `(z + 1) * (z + 3) ≠ 0`. -/
theorem eval_polyR1_complex {z : ℂ} (hz : (z + 1) * (z + 3) ≠ 0) (n : ℕ) :
    (polyR1 ℂ n).eval z = ((z + 1) * (z + 3)) ^ ((n : ℂ) / 2) *
      (Polynomial.Chebyshev.T ℂ n).eval ((z + 2) / ((z + 1) * (z + 3)) ^ (1 / 2 : ℂ)) := by
  have hw2 : base3W2 (1 : ℂ) 1 z 1 ≠ 0 := by rw [base3W2_caseOne_eval]; exact hz
  have h := base3R_complex hw2 n
  rw [eval_polyR1, h, base3W1_caseOne_eval, base3W2_caseOne_eval]
  have hzero : (1 + 1 + z - (1 * 1 * z + 1 * 1 + 1 * 1)) / 2 = 0 := by ring
  have hdiv : 2 * (z + 2) / (2 * ((z + 1) * (z + 3)) ^ (1 / 2 : ℂ)) =
      (z + 2) / ((z + 1) * (z + 3)) ^ (1 / 2 : ℂ) := by field_simp
  rw [hzero, zero_mul, add_zero, hdiv]

/-- Real Chebyshev `U_n` representation of `(polyQ1 ℝ (n + 1)).eval z` when
`0 < (z + 1) * (z + 3)`. -/
theorem eval_polyQ1_succ_real {z : ℝ} (hz : 0 < (z + 1) * (z + 3)) (n : ℕ) :
    (polyQ1 ℝ (n + 1)).eval z =
      Real.sqrt ((z + 1) * (z + 3)) ^ n *
        (Polynomial.Chebyshev.U ℝ n).eval
          ((z + 2) / Real.sqrt ((z + 1) * (z + 3))) :=
  eval_polyQ1_succ_eq_mul_chebyshevU (Real.sqrt_pos.mpr hz).ne' (Real.sq_sqrt hz.le) n

/-- Real Chebyshev `T_n` representation of `(polyR1 ℝ n).eval z` when `0 < (z + 1) * (z + 3)`. -/
theorem eval_polyR1_real {z : ℝ} (hz : 0 < (z + 1) * (z + 3)) (n : ℕ) :
    (polyR1 ℝ n).eval z =
      Real.sqrt ((z + 1) * (z + 3)) ^ n *
        (Polynomial.Chebyshev.T ℝ n).eval
          ((z + 2) / Real.sqrt ((z + 1) * (z + 3))) :=
  eval_polyR1_eq_mul_chebyshevT (Real.sqrt_pos.mpr hz).ne' (Real.sq_sqrt hz.le) n

/-- Difference identity `polyR1 R n - polyQ1 R n = (X + 1) ^ n` over any commutative ring `R`. -/
theorem polyR1_sub_polyQ1 (R : Type*) [CommRing R] (n : ℕ) :
    polyR1 R n - polyQ1 R n = (Polynomial.X + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyR1_succ, polyQ1_succ, pow_succ']
    calc
      (Polynomial.X + 2) * polyR1 R n + polyQ1 R n -
          (polyR1 R n + (Polynomial.X + 2) * polyQ1 R n)
        = (Polynomial.X + 1) * (polyR1 R n - polyQ1 R n) := by ring
      _ = (Polynomial.X + 1) * (Polynomial.X + 1) ^ n := by rw [ih]

/-- Sum identity `polyR1 R n + polyQ1 R n = (X + 3) ^ n` over any commutative ring `R`. -/
theorem polyR1_add_polyQ1 (R : Type*) [CommRing R] (n : ℕ) :
    polyR1 R n + polyQ1 R n = (Polynomial.X + 3) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyR1_succ, polyQ1_succ, pow_succ']
    calc
      (Polynomial.X + 2) * polyR1 R n + polyQ1 R n +
          (polyR1 R n + (Polynomial.X + 2) * polyQ1 R n)
        = (Polynomial.X + 3) * (polyR1 R n + polyQ1 R n) := by ring
      _ = (Polynomial.X + 3) * (Polynomial.X + 3) ^ n := by rw [ih]

/-- Pell-type difference-of-squares identity
`polyR1 R n ^ 2 - polyQ1 R n ^ 2 = ((X + 1) * (X + 3)) ^ n` over any commutative ring `R`. -/
theorem polyR1_sq_sub_polyQ1_sq (R : Type*) [CommRing R] (n : ℕ) :
    polyR1 R n ^ 2 - polyQ1 R n ^ 2 = ((Polynomial.X + 1) * (Polynomial.X + 3)) ^ n := by
  rw [sq_sub_sq, polyR1_add_polyQ1, polyR1_sub_polyQ1, mul_comm, ← mul_pow]

/-! ### Closed forms, binomial expansions, and shifted representations -/

/-- Division-free closed form `2 * polyQ1 R n = (X + 3) ^ n - (X + 1) ^ n` over any commutative
ring `R`. -/
theorem two_mul_polyQ1 (R : Type*) [CommRing R] (n : ℕ) :
    2 * polyQ1 R n = (Polynomial.X + 3) ^ n - (Polynomial.X + 1) ^ n := by
  rw [← polyR1_add_polyQ1 R n, ← polyR1_sub_polyQ1 R n]
  ring

/-- Division-free closed form `2 * polyR1 R n = (X + 3) ^ n + (X + 1) ^ n` over any commutative
ring `R`. -/
theorem two_mul_polyR1 (R : Type*) [CommRing R] (n : ℕ) :
    2 * polyR1 R n = (Polynomial.X + 3) ^ n + (Polynomial.X + 1) ^ n := by
  rw [← polyR1_add_polyQ1 R n, ← polyR1_sub_polyQ1 R n]
  ring

/-- Closed form `polyQ1 K n = ((X + 3) ^ n - (X + 1) ^ n) / 2` over any field `K` of
characteristic `≠ 2`. -/
theorem polyQ1_eq_div (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    polyQ1 K n = ((Polynomial.X + 3) ^ n - (Polynomial.X + 1) ^ n) / 2 := by
  have h2 : (2 : K[X]) ≠ 0 := by
    rw [← Polynomial.C_ofNat, Ne, Polynomial.C_eq_zero]
    exact NeZero.ne 2
  rw [← two_mul_polyQ1 K n, mul_comm, mul_div_cancel_right₀ _ h2]

/-- Closed form `polyR1 K n = ((X + 3) ^ n + (X + 1) ^ n) / 2` over any field `K` of
characteristic `≠ 2`. -/
theorem polyR1_eq_div (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    polyR1 K n = ((Polynomial.X + 3) ^ n + (Polynomial.X + 1) ^ n) / 2 := by
  have h2 : (2 : K[X]) ≠ 0 := by
    rw [← Polynomial.C_ofNat, Ne, Polynomial.C_eq_zero]
    exact NeZero.ne 2
  rw [← two_mul_polyR1 K n, mul_comm, mul_div_cancel_right₀ _ h2]

/-- Pointwise evaluation `(polyQ1 K n).eval z = ((z + 3) ^ n - (z + 1) ^ n) / 2` over any field
`K` of characteristic `≠ 2`. -/
theorem eval_polyQ1_eq_div {K : Type*} [Field K] [NeZero (2 : K)] (z : K) (n : ℕ) :
    (polyQ1 K n).eval z = ((z + 3) ^ n - (z + 1) ^ n) / 2 := by
  have h := congrArg (Polynomial.eval z) (two_mul_polyQ1 K n)
  simp only [eval_mul, eval_ofNat, eval_sub, eval_pow, eval_add, eval_X, eval_one] at h
  exact eq_div_of_mul_eq (NeZero.ne 2) (by rw [mul_comm, h])

/-- Pointwise evaluation `(polyR1 K n).eval z = ((z + 3) ^ n + (z + 1) ^ n) / 2` over any field
`K` of characteristic `≠ 2`. -/
theorem eval_polyR1_eq_div {K : Type*} [Field K] [NeZero (2 : K)] (z : K) (n : ℕ) :
    (polyR1 K n).eval z = ((z + 3) ^ n + (z + 1) ^ n) / 2 := by
  have h := congrArg (Polynomial.eval z) (two_mul_polyR1 K n)
  simp only [eval_mul, eval_ofNat, eval_add, eval_pow, eval_X, eval_one] at h
  exact eq_div_of_mul_eq (NeZero.ne 2) (by rw [mul_comm, h])

/-- Parity divisibility `2 ∣ 3 ^ k - 1` for all `k : ℕ`. -/
theorem two_dvd_three_pow_sub_one (k : ℕ) : 2 ∣ 3 ^ k - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    exact ⟨3 * m + 1, by rw [pow_succ']; omega⟩

/-- Parity divisibility `2 ∣ 3 ^ k + 1` for all `k : ℕ`. -/
theorem two_dvd_three_pow_add_one (k : ℕ) : 2 ∣ 3 ^ k + 1 := by
  obtain ⟨m, hm⟩ := two_dvd_three_pow_sub_one k
  have hp : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  exact ⟨m + 1, by omega⟩

private lemma polyQ1_int_eq_sum (n : ℕ) :
    polyQ1 ℤ n = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose j * ((3 ^ (n - j) - 1) / 2) : ℕ) : ℤ) * Polynomial.X ^ j := by
  refine mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) ?_
  rw [two_mul_polyQ1, add_pow Polynomial.X (3 : ℤ[X]) n,
    add_pow Polynomial.X (1 : ℤ[X]) n, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : 2 ∣ 3 ^ (n - j) - 1 := two_dvd_three_pow_sub_one (n - j)
  have hsub : ((3 ^ (n - j) - 1 : ℕ) : ℤ) = (3 : ℤ) ^ (n - j) - 1 := by
    exact_mod_cast Nat.cast_sub (Nat.one_le_pow (n - j) 3 (by decide))
  have hm : 2 * ((3 ^ (n - j) - 1) / 2) = 3 ^ (n - j) - 1 := Nat.mul_div_cancel' hd
  have hmul : (2 : ℤ) * ((n.choose j * ((3 ^ (n - j) - 1) / 2) : ℕ) : ℤ) =
      (n.choose j : ℤ) * ((3 : ℤ) ^ (n - j) - 1) := by
    rw [← hsub]
    push_cast
    exact_mod_cast (show 2 * (n.choose j * ((3 ^ (n - j) - 1) / 2)) =
      n.choose j * (3 ^ (n - j) - 1) by rw [mul_left_comm, hm])
  rw [one_pow, mul_one, ← Polynomial.C_ofNat (R := ℤ) 3, ← Polynomial.C_pow,
    ← Polynomial.C_eq_natCast, ← mul_assoc (2 : ℤ[X]), ← Polynomial.C_ofNat (R := ℤ) 2,
    ← Polynomial.C_mul, hmul, Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_1]
  ring

private lemma polyR1_int_eq_sum (n : ℕ) :
    polyR1 ℤ n = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose j * ((3 ^ (n - j) + 1) / 2) : ℕ) : ℤ) * Polynomial.X ^ j := by
  refine mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) ?_
  rw [two_mul_polyR1, add_pow Polynomial.X (3 : ℤ[X]) n,
    add_pow Polynomial.X (1 : ℤ[X]) n, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : 2 ∣ 3 ^ (n - j) + 1 := two_dvd_three_pow_add_one (n - j)
  have hm : 2 * ((3 ^ (n - j) + 1) / 2) = 3 ^ (n - j) + 1 := Nat.mul_div_cancel' hd
  have hmul : (2 : ℤ) * ((n.choose j * ((3 ^ (n - j) + 1) / 2) : ℕ) : ℤ) =
      (n.choose j : ℤ) * ((3 : ℤ) ^ (n - j) + 1) := by
    push_cast
    exact_mod_cast (show 2 * (n.choose j * ((3 ^ (n - j) + 1) / 2)) =
      n.choose j * (3 ^ (n - j) + 1) by rw [mul_left_comm, hm])
  rw [one_pow, mul_one, ← Polynomial.C_ofNat (R := ℤ) 3, ← Polynomial.C_pow,
    ← Polynomial.C_eq_natCast, ← mul_assoc (2 : ℤ[X]), ← Polynomial.C_ofNat (R := ℤ) 2,
    ← Polynomial.C_mul, hmul, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1]
  ring

private lemma map_intCast_sum_C_nat_mul_X_pow (R : Type*) [CommRing R]
    (m : ℕ) (c d : ℕ → ℕ) :
    Polynomial.map (Int.castRingHom R)
        (∑ j ∈ Finset.range m, Polynomial.C (c j : ℤ) * Polynomial.X ^ d j) =
      ∑ j ∈ Finset.range m, Polynomial.C (c j : R) * Polynomial.X ^ d j := by
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  simp only [eq_intCast, Int.cast_natCast]

/-- Binomial expansion of `polyQ1 R n` over any commutative ring `R`:
`polyQ1 R n = ∑ j ∈ range (n + 1), C ((n.choose j * ((3 ^ (n - j) - 1) / 2) : ℕ) : R) * X ^ j`. -/
theorem polyQ1_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    polyQ1 R n = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose j * ((3 ^ (n - j) - 1) / 2) : ℕ) : R) * Polynomial.X ^ j := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (polyQ1_int_eq_sum n)
  rwa [map_polyQ1, map_intCast_sum_C_nat_mul_X_pow] at h

/-- Binomial expansion of `polyR1 R n` over any commutative ring `R`:
`polyR1 R n = ∑ j ∈ range (n + 1), C ((n.choose j * ((3 ^ (n - j) + 1) / 2) : ℕ) : R) * X ^ j`. -/
theorem polyR1_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    polyR1 R n = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose j * ((3 ^ (n - j) + 1) / 2) : ℕ) : R) * Polynomial.X ^ j := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (polyR1_int_eq_sum n)
  rwa [map_polyR1, map_intCast_sum_C_nat_mul_X_pow] at h

private lemma coeff_sum_range_succ_C_mul_X_pow {R : Type*} [CommRing R] (f : ℕ → ℕ)
    (n j : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Polynomial.C (f k : R) * Polynomial.X ^ k).coeff j =
      if j ≤ n then (f j : R) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ n
  · have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj; simp [hkj.symm]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ite_eq_right (by omega)]

/-- Exact `j`-th coefficient of `polyQ1 R n` over any commutative ring `R`. -/
theorem coeff_polyQ1_eq_choose (R : Type*) [CommRing R] (n j : ℕ) :
    (polyQ1 R n).coeff j = ((n.choose j * ((3 ^ (n - j) - 1) / 2) : ℕ) : R) := by
  rw [polyQ1_eq_sum, coeff_sum_range_succ_C_mul_X_pow]
  split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]

/-- Exact `j`-th coefficient of `polyR1 R n` over any commutative ring `R`. -/
theorem coeff_polyR1_eq_choose (R : Type*) [CommRing R] (n j : ℕ) :
    (polyR1 R n).coeff j = ((n.choose j * ((3 ^ (n - j) + 1) / 2) : ℕ) : R) := by
  rw [polyR1_eq_sum, coeff_sum_range_succ_C_mul_X_pow]
  split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]

/-- Constant coefficient `(polyQ1 R n).coeff 0 = (3 ^ n - 1) / 2` over any commutative ring `R`. -/
theorem coeff_polyQ1_zero (R : Type*) [CommRing R] (n : ℕ) :
    (polyQ1 R n).coeff 0 = (((3 ^ n - 1) / 2 : ℕ) : R) := by
  simp [coeff_polyQ1_eq_choose]

/-- For `1 ≤ n`, the `(n - 1)`-st coefficient of `polyQ1 R n` equals `n` over any commutative
ring `R`. -/
theorem coeff_polyQ1_sub_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyQ1 R n).coeff (n - 1) = (n : R) := by
  have hcho : n.choose (n - 1) = n := by
    rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
      Nat.choose_one_right]
  rw [coeff_polyQ1_eq_choose, Nat.sub_sub_self hn, hcho]
  simp

/-- Constant coefficient `(polyR1 R n).coeff 0 = (3 ^ n + 1) / 2` over any commutative ring `R`. -/
theorem coeff_polyR1_zero (R : Type*) [CommRing R] (n : ℕ) :
    (polyR1 R n).coeff 0 = (((3 ^ n + 1) / 2 : ℕ) : R) := by
  simp [coeff_polyR1_eq_choose]

/-- Top coefficient `(polyR1 R n).coeff n = 1` over any commutative ring `R`. -/
theorem coeff_polyR1_self (R : Type*) [CommRing R] (n : ℕ) : (polyR1 R n).coeff n = 1 := by
  simp [coeff_polyR1_eq_choose]

/-- Exact degree `(polyR1 R n).natDegree = n` over any nontrivial commutative ring `R`. -/
theorem natDegree_polyR1 {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (polyR1 R n).natDegree = n :=
  le_antisymm (natDegree_polyR1_le R n)
    (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_polyR1_self]; exact one_ne_zero))

/-- `polyR1 R n` is monic over any commutative ring `R`. -/
theorem polyR1_monic (R : Type*) [CommRing R] (n : ℕ) : (polyR1 R n).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_polyR1, coeff_polyR1_self]

/-- For `1 ≤ n` and any `j : ℕ`, the number of restricted colored base-3 partitions of
`(3 ^ n - 3) / 2` with `j` single unmarked parts equals `n.choose j * (3 ^ (n - j) - 1) / 2`. -/
theorem card_restrictedBase3Partitions_singleUnmarkedCount_Q1 {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | singleUnmarkedCount Λ = j} =
      n.choose j * (3 ^ (n - j) - 1) / 2 := by
  have h := (coeff_polyQ1_eq_card hn j).symm.trans (coeff_polyQ1_eq_choose ℤ n j)
  have hnat : #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | singleUnmarkedCount Λ = j} =
      n.choose j * ((3 ^ (n - j) - 1) / 2) := Int.ofNat.inj h
  rw [hnat, Nat.mul_div_assoc _ (two_dvd_three_pow_sub_one (n - j))]

/-- For all `n j : ℕ`, the number of restricted colored base-3 partitions of `(3 ^ n - 1) / 2`
with `j` single unmarked parts equals `n.choose j * (3 ^ (n - j) + 1) / 2`. -/
theorem card_restrictedBase3Partitions_singleUnmarkedCount_R1 (n j : ℕ) :
    #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 1) / 2) | singleUnmarkedCount Λ = j} =
      n.choose j * (3 ^ (n - j) + 1) / 2 := by
  have h := (coeff_polyR1_eq_card n j).symm.trans (coeff_polyR1_eq_choose ℤ n j)
  have hnat : #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 1) / 2) | singleUnmarkedCount Λ = j} =
      n.choose j * ((3 ^ (n - j) + 1) / 2) := Int.ofNat.inj h
  rw [hnat, Nat.mul_div_assoc _ (two_dvd_three_pow_add_one (n - j))]

/-- Exact counts of restricted colored base-3 partitions of `3` having `0`, `1`, and `2` single
unmarked parts: `4`, `2`, and `0`. -/
theorem example4_Q1 :
    #{Λ ∈ restrictedBase3Partitions 3 | singleUnmarkedCount Λ = 0} = 4 ∧
      #{Λ ∈ restrictedBase3Partitions 3 | singleUnmarkedCount Λ = 1} = 2 ∧
      #{Λ ∈ restrictedBase3Partitions 3 | singleUnmarkedCount Λ = 2} = 0 := by
  have h0 := card_restrictedBase3Partitions_singleUnmarkedCount_Q1 (n := 2) (by decide) 0
  have h1 := card_restrictedBase3Partitions_singleUnmarkedCount_Q1 (n := 2) (by decide) 1
  have h2 := card_restrictedBase3Partitions_singleUnmarkedCount_Q1 (n := 2) (by decide) 2
  rw [show (3 ^ 2 - 3) / 2 = 3 by decide] at h0 h1 h2
  rw [show (2 : ℕ).choose 0 * (3 ^ (2 - 0) - 1) / 2 = 4 by decide] at h0
  rw [show (2 : ℕ).choose 1 * (3 ^ (2 - 1) - 1) / 2 = 2 by decide] at h1
  rw [show (2 : ℕ).choose 2 * (3 ^ (2 - 2) - 1) / 2 = 0 by decide] at h2
  exact ⟨h0, h1, h2⟩

/-- Exact counts of restricted colored base-3 partitions of `4` having `0`, `1`, and `2` single
unmarked parts: `5`, `4`, and `1`. -/
theorem example4_R1 :
    #{Λ ∈ restrictedBase3Partitions 4 | singleUnmarkedCount Λ = 0} = 5 ∧
      #{Λ ∈ restrictedBase3Partitions 4 | singleUnmarkedCount Λ = 1} = 4 ∧
      #{Λ ∈ restrictedBase3Partitions 4 | singleUnmarkedCount Λ = 2} = 1 := by
  have h0 := card_restrictedBase3Partitions_singleUnmarkedCount_R1 2 0
  have h1 := card_restrictedBase3Partitions_singleUnmarkedCount_R1 2 1
  have h2 := card_restrictedBase3Partitions_singleUnmarkedCount_R1 2 2
  rw [show (3 ^ 2 - 1) / 2 = 4 by decide] at h0 h1 h2
  rw [show (2 : ℕ).choose 0 * (3 ^ (2 - 0) + 1) / 2 = 5 by decide] at h0
  rw [show (2 : ℕ).choose 1 * (3 ^ (2 - 1) + 1) / 2 = 4 by decide] at h1
  rw [show (2 : ℕ).choose 2 * (3 ^ (2 - 2) + 1) / 2 = 1 by decide] at h2
  exact ⟨h0, h1, h2⟩

private lemma sum_range_add_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k =
      (∑ j ∈ Finset.range (n / 2 + 1), f (2 * j)) +
        ∑ j ∈ Finset.range ((n + 1) / 2), f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : (n + 1) / 2 = m := by omega
      have h2 : n / 2 = m - 1 := by omega
      have h3 : (n + 2) / 2 = m := by omega
      have hm1 : 1 ≤ m := by omega
      rw [h1, h2, h3, Nat.sub_add_cancel hm1, Finset.sum_range_succ,
        show n + 1 = 2 * m by omega]
      abel
    · have h1 : (n + 1) / 2 = m := by omega
      have h2 : n / 2 = m := by omega
      have h3 : (n + 2) / 2 = m + 1 := by omega
      rw [h1, h2, h3, Finset.sum_range_succ (fun j ↦ f (2 * j + 1)) m,
        show n + 1 = 2 * m + 1 by omega]
      abel

private lemma sum_X_add_one_pow_int (n : ℕ) :
    (Polynomial.X + 1 : ℤ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (n.choose k : ℤ) * Polynomial.X ^ (n - k) := by
  rw [add_comm Polynomial.X 1, add_pow 1 Polynomial.X n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, one_mul, ← Polynomial.C_eq_natCast]; ring

private lemma sum_X_sub_one_pow_int (n : ℕ) :
    (Polynomial.X - 1 : ℤ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℤ) ^ k * n.choose k) * Polynomial.X ^ (n - k) := by
  rw [show (Polynomial.X - 1 : ℤ[X]) = (-1) + Polynomial.X by ring, add_pow (-1) Polynomial.X n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.C_eq_natCast, show (-1 : ℤ[X]) = Polynomial.C (-1) by simp,
    ← Polynomial.C_pow, Polynomial.C_mul]; ring

private lemma polyQ1_int_comp_X_sub_two (n : ℕ) :
    (polyQ1 ℤ n).comp (Polynomial.X - 2) =
      ∑ j ∈ Finset.range ((n + 1) / 2),
        Polynomial.C (n.choose (2 * j + 1) : ℤ) * Polynomial.X ^ (n - 2 * j - 1) := by
  refine mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) ?_
  have hcomp : 2 * (polyQ1 ℤ n).comp (Polynomial.X - 2) =
      (Polynomial.X + 1) ^ n - (Polynomial.X - 1) ^ n := by
    have h := congrArg (fun p : ℤ[X] ↦ p.comp (Polynomial.X - 2)) (two_mul_polyQ1 ℤ n)
    simp only [mul_comp, ofNat_comp, sub_comp, pow_comp, add_comp, X_comp, one_comp] at h
    convert h using 2 <;> ring
  rw [hcomp, sum_X_add_one_pow_int, sum_X_sub_one_pow_int, ← Finset.sum_sub_distrib]
  have hterm : ∑ k ∈ Finset.range (n + 1),
      (Polynomial.C (n.choose k : ℤ) * Polynomial.X ^ (n - k) -
        Polynomial.C ((-1 : ℤ) ^ k * n.choose k) * Polynomial.X ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((1 - (-1 : ℤ) ^ k) * (n.choose k : ℤ)) * Polynomial.X ^ (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.C_sub, Polynomial.C_1, Polynomial.C_mul]; ring
  rw [hterm, sum_range_add_even_odd]
  have heven : ∑ j ∈ Finset.range (n / 2 + 1),
      Polynomial.C ((1 - (-1 : ℤ) ^ (2 * j)) * (n.choose (2 * j) : ℤ)) *
        Polynomial.X ^ (n - 2 * j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [pow_mul]
  rw [heven, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hodd : (1 - (-1 : ℤ) ^ (2 * j + 1)) = 2 := by rw [pow_add, pow_mul]; norm_num
  rw [hodd, show n - (2 * j + 1) = n - 2 * j - 1 by omega, ← mul_assoc,
    ← Polynomial.C_ofNat (R := ℤ) 2, ← Polynomial.C_mul, mul_comm (2 : ℤ)]

private lemma polyR1_int_comp_X_sub_two (n : ℕ) :
    (polyR1 ℤ n).comp (Polynomial.X - 2) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C (n.choose (2 * j) : ℤ) * Polynomial.X ^ (n - 2 * j) := by
  refine mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) ?_
  have hcomp : 2 * (polyR1 ℤ n).comp (Polynomial.X - 2) =
      (Polynomial.X + 1) ^ n + (Polynomial.X - 1) ^ n := by
    have h := congrArg (fun p : ℤ[X] ↦ p.comp (Polynomial.X - 2)) (two_mul_polyR1 ℤ n)
    simp only [mul_comp, ofNat_comp, add_comp, pow_comp, X_comp, one_comp] at h
    convert h using 2 <;> ring
  rw [hcomp, sum_X_add_one_pow_int, sum_X_sub_one_pow_int, ← Finset.sum_add_distrib]
  have hterm : ∑ k ∈ Finset.range (n + 1),
      (Polynomial.C (n.choose k : ℤ) * Polynomial.X ^ (n - k) +
        Polynomial.C ((-1 : ℤ) ^ k * n.choose k) * Polynomial.X ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((1 + (-1 : ℤ) ^ k) * (n.choose k : ℤ)) * Polynomial.X ^ (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.C_add, Polynomial.C_1, Polynomial.C_mul]; ring
  rw [hterm, sum_range_add_even_odd]
  have hodd : ∑ j ∈ Finset.range ((n + 1) / 2),
      Polynomial.C ((1 + (-1 : ℤ) ^ (2 * j + 1)) * (n.choose (2 * j + 1) : ℤ)) *
        Polynomial.X ^ (n - (2 * j + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [pow_add, pow_mul]; norm_num
  rw [hodd, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heven : (1 + (-1 : ℤ) ^ (2 * j)) = 2 := by rw [pow_mul]; norm_num
  rw [heven, ← mul_assoc, ← Polynomial.C_ofNat (R := ℤ) 2, ← Polynomial.C_mul, mul_comm (2 : ℤ)]

/-- Odd-index binomial expansion of `(polyQ1 R n).comp (X - 2)` over any commutative ring `R`:
`∑ j ∈ range ((n + 1) / 2), C (n.choose (2 * j + 1) : R) * X ^ (n - 2 * j - 1)`. -/
theorem polyQ1_comp_X_sub_two (R : Type*) [CommRing R] (n : ℕ) :
    (polyQ1 R n).comp (Polynomial.X - 2) =
      ∑ j ∈ Finset.range ((n + 1) / 2),
        Polynomial.C (n.choose (2 * j + 1) : R) * Polynomial.X ^ (n - 2 * j - 1) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (polyQ1_int_comp_X_sub_two n)
  rwa [Polynomial.map_comp, map_polyQ1, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_ofNat, map_intCast_sum_C_nat_mul_X_pow] at h

/-- Even-index binomial expansion of `(polyR1 R n).comp (X - 2)` over any commutative ring `R`:
`∑ j ∈ range (n / 2 + 1), C (n.choose (2 * j) : R) * X ^ (n - 2 * j)`. -/
theorem polyR1_comp_X_sub_two (R : Type*) [CommRing R] (n : ℕ) :
    (polyR1 R n).comp (Polynomial.X - 2) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C (n.choose (2 * j) : R) * Polynomial.X ^ (n - 2 * j) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (polyR1_int_comp_X_sub_two n)
  rwa [Polynomial.map_comp, map_polyR1, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_ofNat, map_intCast_sum_C_nat_mul_X_pow] at h

/-- Shifted difference identity `(polyR1 R n).comp (X - 1) - (polyQ1 R n).comp (X - 1) = X ^ n`
over any commutative ring `R`. -/
theorem polyR1_comp_X_sub_one_sub_polyQ1_comp_X_sub_one (R : Type*) [CommRing R] (n : ℕ) :
    (polyR1 R n).comp (Polynomial.X - 1) - (polyQ1 R n).comp (Polynomial.X - 1) =
      Polynomial.X ^ n := by
  rw [← Polynomial.sub_comp, polyR1_sub_polyQ1, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel]

/-! ### Zero distribution and explicit cosine root formulas -/

/-- Value `(polyQ1 ℂ 0).eval (-2) = 0`. -/
theorem eval_neg_two_polyQ1_zero : (polyQ1 ℂ 0).eval (-2) = 0 := by simp

/-- Sharpness witness for `1 ≤ n` in `re_eq_neg_two_of_isRoot_polyQ1`: `0` is a root of
`polyQ1 ℂ 0 = 0`, yet `0.re ≠ -2`. -/
theorem isRoot_zero_polyQ1_zero : (polyQ1 ℂ 0).IsRoot 0 := by simp

/-- Complex root equivalence for `polyQ1 ℂ n`: `z` is a root iff `(z + 3) ^ n = (z + 1) ^ n`. -/
theorem isRoot_polyQ1_iff_pow_eq {n : ℕ} {z : ℂ} :
    (polyQ1 ℂ n).IsRoot z ↔ (z + 3) ^ n = (z + 1) ^ n := by
  rw [Polynomial.IsRoot.def]
  have h := eval_polyQ1_eq_div z n
  rw [h, div_eq_zero_iff]
  simp [sub_eq_zero]

/-- Complex root equivalence for `polyR1 ℂ n`: `z` is a root iff
`(z + 3) ^ n = -((z + 1) ^ n)`. -/
theorem isRoot_polyR1_iff_pow_eq {n : ℕ} {z : ℂ} :
    (polyR1 ℂ n).IsRoot z ↔ (z + 3) ^ n = -((z + 1) ^ n) := by
  rw [Polynomial.IsRoot.def]
  have h := eval_polyR1_eq_div z n
  rw [h, div_eq_zero_iff]
  simp [add_eq_zero_iff_eq_neg]

private lemma re_eq_neg_two_of_norm_pow_eq {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hnorm : ‖z + 3‖ ^ n = ‖z + 1‖ ^ n) : z.re = -2 := by
  have heq : ‖z + 3‖ = ‖z + 1‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).mp hnorm
  have hsq : Complex.normSq (z + 3) = Complex.normSq (z + 1) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, heq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.one_re, Complex.one_im, add_zero] at hsq
  linarith

private lemma re_eq_neg_two_iff {z : ℂ} (hre : z.re = -2) :
    z.re = -2 ∧ (z.im = 0 ↔ z = -2) := by
  refine ⟨hre, ⟨fun him ↦ ?_, fun heq ↦ by simp [heq]⟩⟩
  apply Complex.ext
  · simpa using hre
  · simpa using him

/-- For `1 ≤ n`, every complex root `z` of `polyQ1 ℂ n` satisfies `z.re = -2` and is real if and
only if `z = -2`. -/
theorem re_eq_neg_two_of_isRoot_polyQ1 {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (polyQ1 ℂ n).IsRoot z) : z.re = -2 ∧ (z.im = 0 ↔ z = -2) := by
  have hpow := isRoot_polyQ1_iff_pow_eq.mp hz
  have hnorm : ‖z + 3‖ ^ n = ‖z + 1‖ ^ n := by
    simpa [Complex.norm_pow] using congrArg norm hpow
  exact re_eq_neg_two_iff (re_eq_neg_two_of_norm_pow_eq hn hnorm)

/-- `-2` is a root of `polyQ1 ℂ (2 * n)` for every `n : ℕ`. -/
theorem isRoot_neg_two_polyQ1_two_mul (n : ℕ) : (polyQ1 ℂ (2 * n)).IsRoot (-2) := by
  rw [isRoot_polyQ1_iff_pow_eq]; norm_num [pow_mul]

/-- `-2` is not a root of `polyQ1 ℂ (2 * n + 1)` for any `n : ℕ`. -/
theorem not_isRoot_neg_two_polyQ1_two_mul_add_one (n : ℕ) :
    ¬ (polyQ1 ℂ (2 * n + 1)).IsRoot (-2) := by
  rw [isRoot_polyQ1_iff_pow_eq]; norm_num [pow_succ, pow_mul]

/-- For all `n : ℕ`, every complex root `z` of `polyR1 ℂ n` satisfies `z.re = -2` and is real if
and only if `z = -2`. -/
theorem re_eq_neg_two_of_isRoot_polyR1 (n : ℕ) {z : ℂ} (hz : (polyR1 ℂ n).IsRoot z) :
    z.re = -2 ∧ (z.im = 0 ↔ z = -2) := by
  cases n with
  | zero =>
    exfalso; have hpow := isRoot_polyR1_iff_pow_eq.mp hz; norm_num at hpow
  | succ m =>
    have hpow := isRoot_polyR1_iff_pow_eq.mp hz
    have hnorm : ‖z + 3‖ ^ (m + 1) = ‖z + 1‖ ^ (m + 1) := by
      simpa [Complex.norm_pow, norm_neg] using congrArg norm hpow
    exact re_eq_neg_two_iff (re_eq_neg_two_of_norm_pow_eq (Nat.succ_pos m) hnorm)

/-- `-2` is a root of `polyR1 ℂ (2 * n + 1)` for every `n : ℕ`. -/
theorem isRoot_neg_two_polyR1_two_mul_add_one (n : ℕ) : (polyR1 ℂ (2 * n + 1)).IsRoot (-2) := by
  rw [isRoot_polyR1_iff_pow_eq]; norm_num [pow_succ, pow_mul]

/-- `-2` is not a root of `polyR1 ℂ (2 * n)` for any `n : ℕ`. -/
theorem not_isRoot_neg_two_polyR1_two_mul (n : ℕ) : ¬ (polyR1 ℂ (2 * n)).IsRoot (-2) := by
  rw [isRoot_polyR1_iff_pow_eq]; norm_num [pow_mul]

private lemma image_val_map_ofReal {s : Finset ℝ} :
    Multiset.map (⇑Complex.ofRealHom) s.val = (s.image (fun x : ℝ ↦ (x : ℂ))).val := by
  have hnodup : (Multiset.map (⇑Complex.ofRealHom) s.val).Nodup :=
    s.nodup.map Complex.ofReal_injective
  rw [← hnodup.dedup, ← Finset.image_val]; rfl

/-- Complex roots of the Chebyshev polynomial `U ℂ n` lifted from
`Polynomial.Chebyshev.roots_U_real`. -/
theorem roots_U_complex (n : ℕ) :
    (Polynomial.Chebyshev.U ℂ n).roots =
      ((Finset.range n).image
        (fun k : ℕ ↦ (Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1)) : ℂ))).val := by
  have hsplits : (Polynomial.Chebyshev.U ℝ n).Splits := by
    rw [Polynomial.splits_iff_card_roots, Polynomial.Chebyshev.roots_U_real, Finset.card_val,
      Finset.card_image_of_injOn, Finset.card_range, Polynomial.Chebyshev.natDegree_U_natCast]
    exact (Finset.range n).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_U_real_nodup n)
  have hmap := hsplits.roots_map_of_injective (show Function.Injective Complex.ofRealHom from
    Complex.ofReal_injective)
  rw [Polynomial.Chebyshev.map_U Complex.ofRealHom (n : ℤ), Polynomial.Chebyshev.roots_U_real,
    image_val_map_ofReal, Finset.image_image] at hmap
  exact hmap

/-- Complex roots of the Chebyshev polynomial `T ℂ n` lifted from
`Polynomial.Chebyshev.roots_T_real`. -/
theorem roots_T_complex (n : ℕ) :
    (Polynomial.Chebyshev.T ℂ n).roots =
      ((Finset.range n).image
        (fun k : ℕ ↦ (Real.cos ((2 * k + 1 : ℝ) * Real.pi / (2 * n)) : ℂ))).val := by
  have hsplits : (Polynomial.Chebyshev.T ℝ n).Splits := by
    rw [Polynomial.splits_iff_card_roots, Polynomial.Chebyshev.roots_T_real, Finset.card_val,
      Finset.card_image_of_injOn, Finset.card_range, Polynomial.Chebyshev.natDegree_T,
      Int.natAbs_natCast]
    exact (Finset.range n).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_T_real_nodup n)
  have hmap := hsplits.roots_map_of_injective (show Function.Injective Complex.ofRealHom from
    Complex.ofReal_injective)
  rw [Polynomial.Chebyshev.map_T Complex.ofRealHom (n : ℤ), Polynomial.Chebyshev.roots_T_real,
    image_val_map_ofReal, Finset.image_image] at hmap
  exact hmap

private lemma abs_cos_lt_one_of_pos_lt_pi {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    |Real.cos θ| < 1 := by
  rw [abs_lt]
  exact ⟨(Real.cos_pi ▸ Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ),
    (Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0)⟩

private lemma one_sub_sq_pos_of_abs_lt_one {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 := by
  rcases abs_lt.mp hv with ⟨_, _⟩; nlinarith

private lemma abs_cos_Q_root_lt_one {n k : ℕ} (hk : k < n - 1) :
    |Real.cos ((k + 1 : ℝ) * Real.pi / n)| < 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine abs_cos_lt_one_of_pos_lt_pi (by positivity) ?_
  have hklt : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
  calc (k + 1 : ℝ) * Real.pi / n < n * Real.pi / n := by gcongr
    _ = Real.pi := mul_div_cancel_left₀ _ hn.ne'

private lemma abs_cos_R_root_lt_one {n k : ℕ} (hk : k < n) :
    |Real.cos ((2 * k + 1 : ℝ) * Real.pi / (2 * n))| < 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine abs_cos_lt_one_of_pos_lt_pi (by positivity) ?_
  have hklt : 2 * (k : ℝ) + 1 < 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 < 2 * n)
  calc (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) <
      (2 * (n : ℝ)) * Real.pi / (2 * (n : ℝ)) := by gcongr
    _ = Real.pi := mul_div_cancel_left₀ _ (by positivity)

private lemma div_sqrt_one_sub_sq_injOn :
    Set.InjOn (fun v : ℝ ↦ v / Real.sqrt (1 - v ^ 2)) (Set.Ioo (-1) 1) := by
  intro v₁ hv₁ v₂ hv₂ h
  dsimp only at h
  have h1 : 0 < 1 - v₁ ^ 2 := one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr hv₁)
  have h2 : 0 < 1 - v₂ ^ 2 := one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr hv₂)
  set y : ℝ := v₁ / Real.sqrt (1 - v₁ ^ 2)
  have hy1 : y ^ 2 + 1 = 1 / (1 - v₁ ^ 2) := by
    dsimp [y]; rw [div_pow, Real.sq_sqrt h1.le]; field_simp [h1.ne']; ring
  have hy2 : y ^ 2 + 1 = 1 / (1 - v₂ ^ 2) := by
    rw [show y = v₂ / Real.sqrt (1 - v₂ ^ 2) from h, div_pow, Real.sq_sqrt h2.le]
    field_simp [h2.ne']; ring
  have hsqrt : Real.sqrt (y ^ 2 + 1) = 1 / Real.sqrt (1 - v₁ ^ 2) := by
    rw [hy1, one_div, Real.sqrt_inv, ← one_div]
  have hsqrt2 : Real.sqrt (y ^ 2 + 1) = 1 / Real.sqrt (1 - v₂ ^ 2) := by
    rw [hy2, one_div, Real.sqrt_inv, ← one_div]
  calc v₁ = y / Real.sqrt (y ^ 2 + 1) := by
        rw [hsqrt]; dsimp [y]; field_simp [(Real.sqrt_pos.mpr h1).ne']
    _ = (v₂ / Real.sqrt (1 - v₂ ^ 2)) / Real.sqrt (y ^ 2 + 1) := by rw [show y = _ from h]
    _ = v₂ := by rw [hsqrt2]; field_simp [(Real.sqrt_pos.mpr h2).ne']

private lemma injOn_neg_two_add_I_mul_div_sqrt {n : ℕ} (θ : ℕ → ℝ)
    (hθ : ∀ k < n, 0 < θ k ∧ θ k < Real.pi)
    (hinj : ∀ k₁ k₂, k₁ < n → k₂ < n → θ k₁ = θ k₂ → k₁ = k₂) :
    Set.InjOn (fun k : ℕ ↦
      let v := Real.cos (θ k)
      (-2 : ℂ) + Complex.I * (v / Real.sqrt (1 - v ^ 2))) (Finset.range n) := by
  intro k₁ hk₁ k₂ hk₂ heq
  have hk₁' := Finset.mem_range.mp hk₁
  have hk₂' := Finset.mem_range.mp hk₂
  have him : Real.cos (θ k₁) / Real.sqrt (1 - Real.cos (θ k₁) ^ 2) =
      Real.cos (θ k₂) / Real.sqrt (1 - Real.cos (θ k₂) ^ 2) := by
    have him' := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.neg_im, Complex.im_ofNat, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, neg_zero, zero_add] at him'
    rwa [← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re,
      Complex.ofReal_re] at him'
  have hv1 : Real.cos (θ k₁) ∈ Set.Ioo (-1) 1 :=
    abs_lt.mp (abs_cos_lt_one_of_pos_lt_pi (hθ k₁ hk₁').1 (hθ k₁ hk₁').2)
  have hv2 : Real.cos (θ k₂) ∈ Set.Ioo (-1) 1 :=
    abs_lt.mp (abs_cos_lt_one_of_pos_lt_pi (hθ k₂ hk₂').1 (hθ k₂ hk₂').2)
  have hcos := div_sqrt_one_sub_sq_injOn hv1 hv2 him
  exact hinj k₁ k₂ hk₁' hk₂' (Real.injOn_cos ⟨(hθ k₁ hk₁').1.le, (hθ k₁ hk₁').2.le⟩
    ⟨(hθ k₂ hk₂').1.le, (hθ k₂ hk₂').2.le⟩ hcos)

private lemma complex_s_sq_neg_two_add_I_mul (y : ℝ) :
    (Complex.I * Real.sqrt (y ^ 2 + 1)) ^ 2 =
      ((-2 + Complex.I * (y : ℂ)) + 1) * ((-2 + Complex.I * (y : ℂ)) + 3) ∧
      ((-2 + Complex.I * (y : ℂ)) + 2) / (Complex.I * Real.sqrt (y ^ 2 + 1)) =
        ((y / Real.sqrt (y ^ 2 + 1) : ℝ) : ℂ) := by
  have hsq0 : (Real.sqrt (y ^ 2 + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨?_, ?_⟩
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · push_cast; field_simp [Complex.I_ne_zero, hsq0]; ring

private lemma div_sqrt_sq_eq_of_sq_eq {v y : ℝ} (hv : |v| < 1)
    (hy : y ^ 2 = v ^ 2 / (1 - v ^ 2)) : (y / Real.sqrt (y ^ 2 + 1)) ^ 2 = v ^ 2 := by
  have h1v : 0 < 1 - v ^ 2 := one_sub_sq_pos_of_abs_lt_one hv
  have hy1 : y ^ 2 + 1 = 1 / (1 - v ^ 2) := by rw [hy]; field_simp [h1v.ne']; ring
  rw [div_pow, Real.sq_sqrt (by positivity), hy1, hy]; field_simp [h1v.ne']

private lemma isRoot_polyQ1_of_cos_root {n k : ℕ} (hn : 1 ≤ n) (hk : k < n - 1)
    {y : ℝ} (hy : y ^ 2 = Real.cos ((k + 1 : ℝ) * Real.pi / n) ^ 2 /
      (1 - Real.cos ((k + 1 : ℝ) * Real.pi / n) ^ 2)) :
    (polyQ1 ℂ n).IsRoot (-2 + Complex.I * (y : ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk' : k < m := by omega
  set v : ℝ := Real.cos ((k + 1 : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))
  have hdiv_sq := div_sqrt_sq_eq_of_sq_eq (abs_cos_Q_root_lt_one hk) hy
  have hv_root : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval v = 0 := by
    have hmem : v ∈ (Polynomial.Chebyshev.U ℝ m).roots := by
      rw [Polynomial.Chebyshev.roots_U_real, Finset.mem_val, Finset.mem_image]
      refine ⟨k, Finset.mem_range.mpr hk', ?_⟩; dsimp [v]; push_cast; rfl
    exact (Polynomial.mem_roots (Polynomial.Chebyshev.U_ne_zero ℝ m (by omega))).mp hmem
  have huv : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (y / Real.sqrt (y ^ 2 + 1)) = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiv_sq with heq | heq
    · rwa [heq]
    · rw [heq, Polynomial.Chebyshev.U_eval_neg, hv_root, mul_zero]
  set s : ℂ := Complex.I * Real.sqrt (y ^ 2 + 1)
  have hs0 : s ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  obtain ⟨hs2, harg⟩ := complex_s_sq_neg_two_add_I_mul y
  have hev := Polynomial.Chebyshev.algebraMap_eval_U (R := ℝ) (R' := ℂ)
    (y / Real.sqrt (y ^ 2 + 1)) (m : ℤ)
  rw [huv, map_zero] at hev
  rw [Polynomial.IsRoot.def, eval_polyQ1_succ_eq_mul_chebyshevU hs0 hs2 m, harg]
  change s ^ m * (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval
    (algebraMap ℝ ℂ (y / Real.sqrt (y ^ 2 + 1))) = 0
  rw [← hev, mul_zero]

private lemma isRoot_polyR1_of_cos_root {n k : ℕ} (hk : k < n)
    {y : ℝ} (hy : y ^ 2 = Real.cos ((2 * k + 1 : ℝ) * Real.pi / (2 * n)) ^ 2 /
      (1 - Real.cos ((2 * k + 1 : ℝ) * Real.pi / (2 * n)) ^ 2)) :
    (polyR1 ℂ n).IsRoot (-2 + Complex.I * (y : ℂ)) := by
  set v : ℝ := Real.cos ((2 * k + 1 : ℝ) * Real.pi / (2 * n))
  have hdiv_sq := div_sqrt_sq_eq_of_sq_eq (abs_cos_R_root_lt_one hk) hy
  have hv_root : (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval v = 0 := by
    have hmem : v ∈ (Polynomial.Chebyshev.T ℝ n).roots := by
      rw [Polynomial.Chebyshev.roots_T_real, Finset.mem_val, Finset.mem_image]
      exact ⟨k, Finset.mem_range.mpr hk, rfl⟩
    exact (Polynomial.mem_roots (Polynomial.Chebyshev.T_ne_zero ℝ n)).mp hmem
  have htv : (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (y / Real.sqrt (y ^ 2 + 1)) = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiv_sq with heq | heq
    · rwa [heq]
    · rw [heq, Polynomial.Chebyshev.T_eval_neg, hv_root, mul_zero]
  set s : ℂ := Complex.I * Real.sqrt (y ^ 2 + 1)
  have hs0 : s ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  obtain ⟨hs2, harg⟩ := complex_s_sq_neg_two_add_I_mul y
  have hev := Polynomial.Chebyshev.algebraMap_eval_T (R := ℝ) (R' := ℂ)
    (y / Real.sqrt (y ^ 2 + 1)) (n : ℤ)
  rw [htv, map_zero] at hev
  rw [Polynomial.IsRoot.def, eval_polyR1_eq_mul_chebyshevT hs0 hs2 n, harg]
  change s ^ n * (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval
    (algebraMap ℝ ℂ (y / Real.sqrt (y ^ 2 + 1))) = 0
  rw [← hev, mul_zero]

/-- For `1 ≤ n`, the multiset of complex roots of `polyQ1 ℂ n` is the `(n - 1)`-element set of
values `-2 + I * v_k / √(1 - v_k^2)` for `v_k = cos ((k + 1) * π / n)` (`0 ≤ k < n - 1`). -/
theorem roots_polyQ1_complex {n : ℕ} (hn : 1 ≤ n) :
    (polyQ1 ℂ n).roots =
      ((Finset.range (n - 1)).image (fun k : ℕ ↦
        let v := Real.cos ((k + 1 : ℝ) * Real.pi / n)
        (-2 : ℂ) + Complex.I * (v / Real.sqrt (1 - v ^ 2)))).val := by
  have hdeg : (polyQ1 ℂ n).natDegree = n - 1 := by
    refine le_antisymm (natDegree_polyQ1_le ℂ n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_polyQ1_sub_one ℂ hn]; exact Nat.cast_ne_zero.mpr (by omega)
  have hne : polyQ1 ℂ n ≠ 0 := by
    intro h0; have hc := coeff_polyQ1_sub_one ℂ hn
    rw [h0, Polynomial.coeff_zero] at hc; exact Nat.cast_ne_zero.mpr (by omega) hc.symm
  refine Polynomial.roots_eq_of_degree_eq_card (fun z hz ↦ ?_) ?_
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hk' : k < n - 1 := Finset.mem_range.mp hk
    have h1v := one_sub_sq_pos_of_abs_lt_one (abs_cos_Q_root_lt_one hk')
    dsimp only; rw [← Complex.ofReal_div]
    exact isRoot_polyQ1_of_cos_root hn hk' (by rw [div_pow, Real.sq_sqrt h1v.le])
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Polynomial.degree_eq_natDegree hne, hdeg, Finset.card_image_of_injOn, Finset.card_range]
    refine injOn_neg_two_add_I_mul_div_sqrt (fun k ↦ (k + 1 : ℝ) * Real.pi / n) (fun k hk ↦ ?_)
      (fun k₁ k₂ _ _ harg ↦ ?_)
    · refine ⟨by positivity, ?_⟩
      have hklt : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
      calc (k + 1 : ℝ) * Real.pi / n < n * Real.pi / n := by gcongr
        _ = Real.pi := mul_div_cancel_left₀ _ hn0
    · have h12 : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := by
        have hmul := congrArg (· * (n : ℝ) / Real.pi) harg
        field_simp [hn0, Real.pi_ne_zero] at hmul; exact hmul
      exact_mod_cast add_right_cancel h12

/-- For all `n : ℕ`, the multiset of complex roots of `polyR1 ℂ n` is the `n`-element set of
values `-2 + I * v_k / √(1 - v_k^2)` for `v_k = cos ((2 * k + 1) * π / (2 * n))` (`0 ≤ k < n`). -/
theorem roots_polyR1_complex (n : ℕ) :
    (polyR1 ℂ n).roots =
      ((Finset.range n).image (fun k : ℕ ↦
        let v := Real.cos ((2 * k + 1 : ℝ) * Real.pi / (2 * n))
        (-2 : ℂ) + Complex.I * (v / Real.sqrt (1 - v ^ 2)))).val := by
  cases n with
  | zero => simp
  | succ m =>
    have hne : polyR1 ℂ (m + 1) ≠ 0 := (polyR1_monic ℂ (m + 1)).ne_zero
    refine Polynomial.roots_eq_of_degree_eq_card (fun z hz ↦ ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      have hk' : k < m + 1 := Finset.mem_range.mp hk
      have h1v := one_sub_sq_pos_of_abs_lt_one (abs_cos_R_root_lt_one hk')
      dsimp only; rw [← Complex.ofReal_div]
      exact isRoot_polyR1_of_cos_root hk' (by rw [div_pow, Real.sq_sqrt h1v.le])
    · have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Polynomial.degree_eq_natDegree hne, natDegree_polyR1, Finset.card_image_of_injOn,
        Finset.card_range]
      refine injOn_neg_two_add_I_mul_div_sqrt
        (fun k ↦ (2 * k + 1 : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) (fun k hk ↦ ?_)
        (fun k₁ k₂ _ _ harg ↦ ?_)
      · refine ⟨by positivity, ?_⟩
        have hklt : 2 * (k : ℝ) + 1 < 2 * ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * k + 1 < 2 * (m + 1))
        calc (2 * (k : ℝ) + 1) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) <
            (2 * ((m + 1 : ℕ) : ℝ)) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) := by gcongr
          _ = Real.pi := mul_div_cancel_left₀ _ (by positivity)
      · have h12 : 2 * (k₁ : ℝ) + 1 = 2 * (k₂ : ℝ) + 1 := by
          have hmul := congrArg (· * (2 * ((m + 1 : ℕ) : ℝ)) / Real.pi) harg
          field_simp [hm0, Real.pi_ne_zero] at hmul; exact hmul
        exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))

private lemma neg_two_add_I_mul_div_sqrt_eq_pm (v : ℝ) (z : ℂ)
    (hz : z = -2 + Complex.I * (v / Real.sqrt (1 - v ^ 2))) :
    z = -2 + Complex.I * Real.sqrt (v ^ 2 / (1 - v ^ 2)) ∨
      z = -2 - Complex.I * Real.sqrt (v ^ 2 / (1 - v ^ 2)) := by
  have hsq : Real.sqrt (v ^ 2 / (1 - v ^ 2)) = |v| / Real.sqrt (1 - v ^ 2) := by
    rw [Real.sqrt_div (sq_nonneg v), Real.sqrt_sq_eq_abs]
  rw [hz, hsq]
  rcases le_or_gt 0 v with hv0 | hv0
  · left; rw [abs_of_nonneg hv0]; push_cast; rfl
  · right; rw [abs_of_neg hv0]; push_cast; ring

private lemma isRoot_iff_exists_cos_aux {p : ℂ[X]} {m : ℕ} (θ : ℕ → ℝ) (hp : p ≠ 0)
    (hroots : p.roots = ((Finset.range m).image (fun k : ℕ ↦
      let v := Real.cos (θ k); (-2 : ℂ) + Complex.I * (v / Real.sqrt (1 - v ^ 2)))).val)
    (habs : ∀ k < m, |Real.cos (θ k)| < 1)
    (hback : ∀ k < m, ∀ y : ℝ, y ^ 2 = Real.cos (θ k) ^ 2 / (1 - Real.cos (θ k) ^ 2) →
      p.IsRoot (-2 + Complex.I * (y : ℂ))) (z : ℂ) :
    p.IsRoot z ↔ ∃ k < m,
      let v := Real.cos (θ k)
      z = -2 + Complex.I * Real.sqrt (v ^ 2 / (1 - v ^ 2)) ∨
        z = -2 - Complex.I * Real.sqrt (v ^ 2 / (1 - v ^ 2)) := by
  constructor
  · intro hz
    have hmem : z ∈ p.roots := (Polynomial.mem_roots hp).mpr hz
    rw [hroots, Finset.mem_val, Finset.mem_image] at hmem
    obtain ⟨k, hk, hzk⟩ := hmem
    have hk' := Finset.mem_range.mp hk
    exact ⟨k, hk', neg_two_add_I_mul_div_sqrt_eq_pm (Real.cos (θ k)) z hzk.symm⟩
  · rintro ⟨k, hk, hpm⟩
    have h1v := one_sub_sq_pos_of_abs_lt_one (habs k hk)
    rcases hpm with rfl | rfl
    · exact hback k hk _ (Real.sq_sqrt (div_nonneg (sq_nonneg _) h1v.le))
    · rw [sub_eq_add_neg, ← mul_neg, ← Complex.ofReal_neg]
      exact hback k hk _ (by rw [neg_sq, Real.sq_sqrt (div_nonneg (sq_nonneg _) h1v.le)])

/-- For `1 ≤ n`, `z : ℂ` is a root of `polyQ1 ℂ n` if and only if
`z = -2 ± I * √(v_k^2 / (1 - v_k^2))` for some `k < n - 1` with `v_k = cos ((k + 1) * π / n)`. -/
theorem isRoot_polyQ1_iff_exists_cos {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (polyQ1 ℂ n).IsRoot z ↔
      ∃ k < n - 1,
        let v := Real.cos ((k + 1 : ℝ) * Real.pi / n)
        z = -2 + Complex.I * Real.sqrt (v ^ 2 / (1 - v ^ 2)) ∨
          z = -2 - Complex.I * Real.sqrt (v ^ 2 / (1 - v ^ 2)) := by
  have hne : polyQ1 ℂ n ≠ 0 := by
    intro h0; have hc := coeff_polyQ1_sub_one ℂ hn
    rw [h0, Polynomial.coeff_zero] at hc; exact Nat.cast_ne_zero.mpr (by omega) hc.symm
  exact isRoot_iff_exists_cos_aux (fun k ↦ (k + 1 : ℝ) * Real.pi / n) hne
    (roots_polyQ1_complex hn) (fun _ hk ↦ abs_cos_Q_root_lt_one hk)
    (fun _ hk _ hy ↦ isRoot_polyQ1_of_cos_root hn hk hy) z

/-- For all `n : ℕ`, `z : ℂ` is a root of `polyR1 ℂ n` if and only if
`z = -2 ± I * √(v_k^2 / (1 - v_k^2))` for some `k < n` with
`v_k = cos ((2 * k + 1) * π / (2 * n))`. -/
theorem isRoot_polyR1_iff_exists_cos (n : ℕ) (z : ℂ) :
    (polyR1 ℂ n).IsRoot z ↔
      ∃ k < n,
        let v := Real.cos ((2 * k + 1 : ℝ) * Real.pi / (2 * n))
        z = -2 + Complex.I * Real.sqrt (v ^ 2 / (1 - v ^ 2)) ∨
          z = -2 - Complex.I * Real.sqrt (v ^ 2 / (1 - v ^ 2)) :=
  isRoot_iff_exists_cos_aux (fun k ↦ (2 * k + 1 : ℝ) * Real.pi / (2 * n))
    (polyR1_monic ℂ n).ne_zero (roots_polyR1_complex n) (fun _ hk ↦ abs_cos_R_root_lt_one hk)
    (fun _ hk _ hy ↦ isRoot_polyR1_of_cos_root hk hy) z

/-! ### Divisibility results -/

/-- `(polyQ1 R n)_{n ≥ 0}` is a divisibility sequence over any commutative ring `R`:
if `m ∣ n`, then `polyQ1 R m ∣ polyQ1 R n`. -/
theorem polyQ1_dvd_of_dvd {R : Type*} [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyQ1 R m ∣ polyQ1 R n := by
  rw [polyQ1_def, polyQ1_def]
  exact base3Q_dvd_of_dvd _ _ _ _ h

/-- Factorization of `R₆^{(1)}(X)` over any commutative ring `R`:
`R₆^{(1)}(X) = (X^2 + 4X + 5)(X^4 + 8X^3 + 38X^2 + 88X + 73)`. -/
theorem polyR1_six (R : Type*) [CommRing R] :
    polyR1 R 6 =
      (Polynomial.X ^ 2 + 4 * Polynomial.X + 5) *
        (Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 + 38 * Polynomial.X ^ 2 +
          88 * Polynomial.X + 73) := by
  rw [polyR1_add_two R 4, polyR1_five, polyR1_four]
  ring

/-- `R₂^{(1)}` divides `R₆^{(1)}` over any commutative ring `R`. -/
theorem polyR1_two_dvd_polyR1_six (R : Type*) [CommRing R] :
    polyR1 R 2 ∣ polyR1 R 6 := by
  rw [polyR1_two, polyR1_six]
  exact dvd_mul_right _ _

/-- Over any nontrivial commutative ring `R` (including `ℚ`, `ℝ`, `ℂ`, and `ℤ`), `R₁^{(1)}` does
not divide `R₆^{(1)}` in `R[X]`. -/
theorem not_polyR1_one_dvd_polyR1_six (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ polyR1 R 1 ∣ polyR1 R 6 := by
  intro hdvd
  have hev := Polynomial.eval_dvd (x := (-2 : R)) hdvd
  have h1 : (polyR1 R 1).eval (-2) = 0 := by rw [polyR1_one]; norm_num
  have h6 : (polyR1 R 6).eval (-2) = 1 := by rw [polyR1_six]; norm_num
  rw [h1, h6, zero_dvd_iff] at hev
  exact one_ne_zero hev

/-- Over any nontrivial commutative ring `R` (including `ℚ`, `ℝ`, `ℂ`, and `ℤ`), `R₃^{(1)}` does
not divide `R₆^{(1)}` in `R[X]`. -/
theorem not_polyR1_three_dvd_polyR1_six (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ polyR1 R 3 ∣ polyR1 R 6 := by
  intro hdvd
  have hev := Polynomial.eval_dvd (x := (-2 : R)) hdvd
  have h3 : (polyR1 R 3).eval (-2) = 0 := by rw [polyR1_three]; norm_num
  have h6 : (polyR1 R 6).eval (-2) = 1 := by rw [polyR1_six]; norm_num
  rw [h3, h6, zero_dvd_iff] at hev
  exact one_ne_zero hev

end Papers.arxiv_2509_03147
