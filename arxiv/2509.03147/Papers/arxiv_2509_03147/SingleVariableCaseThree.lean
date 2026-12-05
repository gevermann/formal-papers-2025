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

public import Papers.arxiv_2509_03147.ChebyshevSubsequences

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Single-Variable Polynomials: The Case $Z_3 = (1, 1, z, z)$

Formalization of Section 5.2, the `Z_3` explicit-zero characterization of Section 6.2, and
Section 6.3 (`cor:6.3` for `j = 3` and Example 7) of Karl Dilcher and Larry Ericksen, *Colored
base-3 partitions, sequences of polynomials, and perfect numbers* (`arXiv:2509.03147`,
`perfect7.tex`).

We define the single-variable polynomial sequence `polyQ3 R n` corresponding to `Z_3 = (1, 1, z, z)`
over any commutative ring `R`, prove functoriality under ring homomorphisms and evaluation,
specialize the recurrence coefficients `W_1^(3)(z) = 4z + 2` and `W_2^(3)(z) = 3z^2 + 5z` and the
second-order recurrence `\eqref{5.2a}`, verify Table 4 for `1 ≤ n ≤ 7`, establish degree, leading
coefficient, and constant coefficient formulas (Proposition 5.4), prove the combinatorial
coefficient expansion and unmarked-part extrema (Proposition 5.5 and Example 6), characterize all
complex zeros explicitly via Chebyshev roots (Section 6.2) to prove they lie on the arc
`‖z - 3/8‖ = 7/8` with `Re(z) < 1/2` (Proposition 5.6), and establish the polynomial divisibility
sequence property (`cor:6.3` for `j = 3`) and the explicit factorization of `Q_6^(3)(z)`
(Example 7).

## Main declarations

- Definition, recurrence & Table 4: `polyQ3`, `polyQ3_def`, `map_polyQ3`, `eval_polyQ3`,
  `aeval_polyQ3`, `polyQ3_succ_eq_base3Seq`, `polyQ3_eq_base3Seq_of_pos`, `base3W1_caseThree`,
  `base3W2_caseThree`, `polyQ3_zero`, `polyQ3_one`, `polyQ3_add_two`, `polyQ3_recurrence`,
  `polyQ3_two`, `polyQ3_three`, `polyQ3_four`, `polyQ3_five`, `polyQ3_six`, `polyQ3_seven`.
- Degree & extremal coefficients (Proposition 5.4): `coeff_polyQ3_eq_zero_of_lt`,
  `coeff_polyQ3_sub_one`, `natDegree_polyQ3`, `leadingCoeff_polyQ3`, `eval_zero_polyQ3`,
  `coeff_zero_polyQ3`.
- Combinatorial interpretation (Proposition 5.5 & Example 6): `coeff_polyQ3_eq_card`,
  `card_restrictedBase3Partitions_unmarked_eq_zero`,
  `card_restrictedBase3Partitions_unmarkedParts_eq_zero`,
  `singleUnmarkedCount_add_pairUnmarkedCount_le`,
  `exists_singleUnmarkedCount_add_pairUnmarkedCount_eq`,
  `card_restrictedBase3Partitions_unmarked_eq_sub_one`, `example6_card_unmarked_eq_zero`,
  `example6_card_unmarked_eq_one`.
- Complex zeros & circle localization (Proposition 5.6 & Section 6.2): `eval_zero_polyQ3_ne_zero`,
  `eval_neg_five_thirds_polyQ3`, `eval_neg_five_thirds_polyQ3_ne_zero`,
  `three_mul_sq_add_five_mul_ne_zero_of_isRoot`, `isRoot_polyQ3_succ_iff`,
  `norm_sub_eq_and_re_lt_of_isRoot_polyQ3`.
- Divisibility & factorization (Section 6.3 & Example 7): `polyQ3_dvd_of_dvd`,
  `polyQ3_six_factorization`, `polyQ3_two_dvd_six`, `polyQ3_three_dvd_six`.

## Source correspondence

Anchored to `perfect7.tex` (Sections 5.2, 6.2, and 6.3):
- `\eqref{5.1a}`–`\eqref{5.2a}`: `polyQ3`, `base3W1_caseThree`, `base3W2_caseThree`, `polyQ3_zero`,
  `polyQ3_one`, `polyQ3_add_two`, `polyQ3_recurrence`.
- Table 4 (`1 ≤ n ≤ 7`): `polyQ3_one`..`polyQ3_seven`.
- Proposition 5.4: `natDegree_polyQ3`, `leadingCoeff_polyQ3`,
  `coeff_zero_polyQ3`.
- Proposition 5.5: `coeff_polyQ3_eq_card`,
  `card_restrictedBase3Partitions_unmarked_eq_zero`,
  `card_restrictedBase3Partitions_unmarkedParts_eq_zero`,
  `singleUnmarkedCount_add_pairUnmarkedCount_le`,
  `exists_singleUnmarkedCount_add_pairUnmarkedCount_eq`,
  `card_restrictedBase3Partitions_unmarked_eq_sub_one`.
- Example 6 (`n = 2`): `polyQ3_two`, `example6_card_unmarked_eq_zero`,
  `example6_card_unmarked_eq_one`.
- Proposition 5.6 (`\label{prop:5.6}`, `\eqref{5.3a}`–`\eqref{5.4a}`):
  `eval_zero_polyQ3_ne_zero`, `eval_neg_five_thirds_polyQ3_ne_zero`,
  `three_mul_sq_add_five_mul_ne_zero_of_isRoot`, `norm_sub_eq_and_re_lt_of_isRoot_polyQ3`.
- Section 6.2 explicit zeros (`\eqref{5.4a}` + `\eqref{6.5}`): `isRoot_polyQ3_succ_iff`.
- Corollary 6.3 (`\label{cor:6.3}`, `j = 3`) & Example 7: `polyQ3_dvd_of_dvd`,
  `polyQ3_six_factorization`, `polyQ3_two_dvd_six`, `polyQ3_three_dvd_six`.

## Formalization notes

- In the proof of Proposition 5.6, the radicand `(28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2` equals
  `0` at `u = 0` (which arises for even `n` via `v = cos (π / 2) = 0`, yielding the real zero
  `z = -1 / 2`), and the closing parenthesis of `U_n(...)` is unmatched in `\eqref{5.3a}`. All
  formalized statements hold using nonnegativity `0 ≤ ...`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_03147

open Combinatorics
open scoped BigOperators Finset Polynomial

/-! ### Definition, specialization `Z_3 = (1, 1, z, z)`, and Table 4 -/

/-- Single-variable polynomial `Q_n^{(3)}(z) := Q_n(1, 1, z, z)` in `R[X]` over a commutative
ring `R`. -/
noncomputable def polyQ3 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (1 : R[X]) 1 Polynomial.X Polynomial.X n

/-- Definitional unfolding of `polyQ3`. -/
theorem polyQ3_def (R : Type*) [CommRing R] (n : ℕ) :
    polyQ3 R n = base3Q (1 : R[X]) 1 Polynomial.X Polynomial.X n := rfl

/-- Ring-homomorphism functoriality of `polyQ3`. -/
@[simp] theorem map_polyQ3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyQ3 R n).map φ = polyQ3 S n := by
  rw [polyQ3_def, polyQ3_def, ← Polynomial.coe_mapRingHom, map_base3Q,
    Polynomial.coe_mapRingHom, Polynomial.map_one, Polynomial.map_X]

/-- Evaluation of `polyQ3 R n` at `z : R` recovers `base3Q 1 1 z z n`. -/
@[simp] theorem eval_polyQ3 {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (polyQ3 R n).eval z = base3Q 1 1 z z n := by
  rw [polyQ3_def, ← Polynomial.coe_evalRingHom, map_base3Q, Polynomial.coe_evalRingHom,
    Polynomial.eval_one, Polynomial.eval_X]

/-- Algebra evaluation of `polyQ3 R n` at `z : S` recovers `base3Q 1 1 z z n`. -/
@[simp] theorem aeval_polyQ3 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (z : S)
    (n : ℕ) : Polynomial.aeval z (polyQ3 R n) = base3Q 1 1 z z n := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_polyQ3, eval_polyQ3]

/-- Expression of `polyQ3 R (n + 1)` directly via `base3Seq`. -/
theorem polyQ3_succ_eq_base3Seq (R : Type*) [CommRing R] (n : ℕ) :
    polyQ3 R (n + 1) =
      base3Seq (1 : R[X]) 1 Polynomial.X Polynomial.X ((3 ^ (n + 1) - 3) / 2) := by
  rw [polyQ3_def, base3Q_succ_eq_base3Seq]

/-- For `1 ≤ n`, `polyQ3 R n` equals `base3Seq 1 1 X X ((3^n - 3)/2)`. -/
theorem polyQ3_eq_base3Seq_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    polyQ3 R n = base3Seq (1 : R[X]) 1 Polynomial.X Polynomial.X ((3 ^ n - 3) / 2) := by
  rw [polyQ3_def, base3Q_eq_base3Seq_of_pos _ _ _ _ hn]

/-- Value `W_1^{(3)}(z) = 4z + 2` over any commutative semiring `R`. -/
theorem base3W1_caseThree {R : Type*} [CommSemiring R] (z : R) :
    base3W1 1 1 z z = 4 * z + 2 := by
  rw [base3W1_def]
  ring

/-- Value `W_2^{(3)}(z) = 3z^2 + 5z` over any commutative semiring `R`. -/
theorem base3W2_caseThree {R : Type*} [CommSemiring R] (z : R) :
    base3W2 1 1 z z = 3 * z ^ 2 + 5 * z := by
  rw [base3W2_def]
  ring

/-- Initial value `Q_0^{(3)}(z) = 0`. -/
@[simp] theorem polyQ3_zero (R : Type*) [CommRing R] : polyQ3 R 0 = 0 := by
  rw [polyQ3_def, base3Q_zero]

/-- Initial value `Q_1^{(3)}(z) = 1`. -/
@[simp] theorem polyQ3_one (R : Type*) [CommRing R] : polyQ3 R 1 = 1 := by
  rw [polyQ3_def, base3Q_one]

/-- Second-order linear recurrence for `polyQ3` in shifted form. -/
theorem polyQ3_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyQ3 R (n + 2) =
      (4 * Polynomial.X + 2) * polyQ3 R (n + 1) -
        (3 * Polynomial.X ^ 2 + 5 * Polynomial.X) * polyQ3 R n := by
  rw [polyQ3_def, polyQ3_def, polyQ3_def, base3Q_add_two, base3W1_caseThree, base3W2_caseThree]

/-- Second-order linear recurrence for `polyQ3` indexed at `2 ≤ n`. -/
theorem polyQ3_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyQ3 R n =
      (4 * Polynomial.X + 2) * polyQ3 R (n - 1) -
        (3 * Polynomial.X ^ 2 + 5 * Polynomial.X) * polyQ3 R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using polyQ3_add_two R k

/-- Explicit polynomial `Q_2^{(3)}(X) = 4X + 2`. -/
theorem polyQ3_two (R : Type*) [CommRing R] : polyQ3 R 2 = 4 * Polynomial.X + 2 := by
  rw [polyQ3_add_two R 0, polyQ3_one, polyQ3_zero]
  ring

/-- Explicit polynomial `Q_3^{(3)}(X) = 13X^2 + 11X + 4`. -/
theorem polyQ3_three (R : Type*) [CommRing R] :
    polyQ3 R 3 = 13 * Polynomial.X ^ 2 + 11 * Polynomial.X + 4 := by
  rw [polyQ3_add_two R 1, polyQ3_two, polyQ3_one]
  ring

/-- Explicit polynomial `Q_4^{(3)}(X) = 40X^3 + 44X^2 + 28X + 8`. -/
theorem polyQ3_four (R : Type*) [CommRing R] :
    polyQ3 R 4 =
      40 * Polynomial.X ^ 3 + 44 * Polynomial.X ^ 2 + 28 * Polynomial.X + 8 := by
  rw [polyQ3_add_two R 2, polyQ3_three, polyQ3_two]
  ring

/-- Explicit polynomial `Q_5^{(3)}(X) = 121X^4 + 158X^3 + 133X^2 + 68X + 16`. -/
theorem polyQ3_five (R : Type*) [CommRing R] :
    polyQ3 R 5 =
      121 * Polynomial.X ^ 4 + 158 * Polynomial.X ^ 3 + 133 * Polynomial.X ^ 2 +
        68 * Polynomial.X + 16 := by
  rw [polyQ3_add_two R 3, polyQ3_four, polyQ3_three]
  ring

/-- Explicit polynomial `Q_6^{(3)}(X) = 364X^5 + 542X^4 + 544X^3 + 374X^2 + 160X + 32`. -/
theorem polyQ3_six (R : Type*) [CommRing R] :
    polyQ3 R 6 =
      364 * Polynomial.X ^ 5 + 542 * Polynomial.X ^ 4 + 544 * Polynomial.X ^ 3 +
        374 * Polynomial.X ^ 2 + 160 * Polynomial.X + 32 := by
  rw [polyQ3_add_two R 4, polyQ3_five, polyQ3_four]
  ring

/-- Explicit polynomial
`Q_7^{(3)}(X) = 1093X^6 + 1817X^5 + 2071X^4 + 1715X^3 + 1000X^2 + 368X + 64`. -/
theorem polyQ3_seven (R : Type*) [CommRing R] :
    polyQ3 R 7 =
      1093 * Polynomial.X ^ 6 + 1817 * Polynomial.X ^ 5 + 2071 * Polynomial.X ^ 4 +
        1715 * Polynomial.X ^ 3 + 1000 * Polynomial.X ^ 2 + 368 * Polynomial.X + 64 := by
  rw [polyQ3_add_two R 5, polyQ3_six, polyQ3_five]
  ring

/-! ### Degree, leading coefficient, and constant term -/

private lemma two_dvd_three_pow_sub_one (n : ℕ) : 2 ∣ 3 ^ n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have hp : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    exact ⟨3 * k + 1, by rw [pow_succ']; omega⟩

private lemma three_pow_sub_one_div_two_rec (n : ℕ) :
    3 * ((3 ^ (n + 1) - 1) / 2) + (3 ^ (n + 3) - 1) / 2 = 4 * ((3 ^ (n + 2) - 1) / 2) := by
  have h1 := Nat.mul_div_cancel' (two_dvd_three_pow_sub_one (n + 1))
  have h2 := Nat.mul_div_cancel' (two_dvd_three_pow_sub_one (n + 2))
  have h3 := Nat.mul_div_cancel' (two_dvd_three_pow_sub_one (n + 3))
  have hp : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow (n + 1) 3 (by decide)
  have hpow2 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by rw [pow_succ']
  have hpow3 : 3 ^ (n + 3) = 9 * 3 ^ (n + 1) := by rw [pow_succ', pow_succ']; ring
  rw [hpow2] at h2 ⊢
  rw [hpow3] at h3 ⊢
  omega

private lemma coeff_step_polyQ3 (R : Type*) [CommRing R] (n k : ℕ) :
    (polyQ3 R (n + 2)).coeff k =
      4 * (if 1 ≤ k then (polyQ3 R (n + 1)).coeff (k - 1) else 0) +
        2 * (polyQ3 R (n + 1)).coeff k -
      (3 * (if 2 ≤ k then (polyQ3 R n).coeff (k - 2) else 0) +
        5 * (if 1 ≤ k then (polyQ3 R n).coeff (k - 1) else 0)) := by
  have h4 : (4 : R[X]) * Polynomial.X * polyQ3 R (n + 1) =
      Polynomial.C 4 * (Polynomial.X * polyQ3 R (n + 1)) := by
    rw [← Polynomial.C_ofNat, mul_assoc]
  have h2 : (2 : R[X]) * polyQ3 R (n + 1) = Polynomial.C 2 * polyQ3 R (n + 1) := by
    rw [← Polynomial.C_ofNat]
  have h3 : (3 : R[X]) * Polynomial.X ^ 2 * polyQ3 R n =
      Polynomial.C 3 * (Polynomial.X ^ 2 * polyQ3 R n) := by
    rw [← Polynomial.C_ofNat, mul_assoc]
  have h5 : (5 : R[X]) * Polynomial.X * polyQ3 R n =
      Polynomial.C 5 * (Polynomial.X * polyQ3 R n) := by
    rw [← Polynomial.C_ofNat, mul_assoc]
  rw [polyQ3_add_two, add_mul, add_mul, h4, h2, h3, h5, Polynomial.coeff_sub,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    show Polynomial.X * polyQ3 R (n + 1) = Polynomial.X ^ 1 * polyQ3 R (n + 1) by rw [pow_one],
    show Polynomial.X * polyQ3 R n = Polynomial.X ^ 1 * polyQ3 R n by rw [pow_one],
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']

private lemma polyQ3_succ_coeff_spec (R : Type*) [CommRing R] (n : ℕ) :
    (∀ k, n < k → (polyQ3 R (n + 1)).coeff k = 0) ∧
      (polyQ3 R (n + 1)).coeff n = (((3 ^ (n + 1) - 1) / 2 : ℕ) : R) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [polyQ3_one, Polynomial.coeff_one, ite_eq_right hk.ne']
    · simp
  | one =>
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have h4 : ((4 : R[X]) * Polynomial.X).coeff k = 0 := by
        rw [← Polynomial.C_ofNat, Polynomial.coeff_C_mul_X, ite_eq_right (by omega)]
      have h2 : (2 : R[X]).coeff k = 0 := by
        rw [← Polynomial.C_ofNat, Polynomial.coeff_C, ite_eq_right (by omega)]
      rw [polyQ3_two, Polynomial.coeff_add, h4, h2, add_zero]
    · have h4 : ((4 : R[X]) * Polynomial.X).coeff 1 = 4 := by
        rw [← Polynomial.C_ofNat, Polynomial.coeff_C_mul_X, ite_eq_left rfl]
      have h2 : (2 : R[X]).coeff 1 = 0 := by
        rw [← Polynomial.C_ofNat, Polynomial.coeff_C, ite_eq_right (by decide)]
      rw [polyQ3_two, Polynomial.coeff_add, h4, h2, add_zero]
      norm_num
  | more n ih0 ih1 =>
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [coeff_step_polyQ3]
      have hk1 : 1 ≤ k := by omega
      have hk2 : 2 ≤ k := by omega
      rw [ite_eq_left hk1, ite_eq_left hk2, ite_eq_left hk1,
        ih1.1 (k - 1) (by omega), ih1.1 k (by omega),
        ih0.1 (k - 2) (by omega), ih0.1 (k - 1) (by omega)]
      ring
    · rw [coeff_step_polyQ3]
      rw [ite_eq_left (by omega : 1 ≤ n + 2), ite_eq_left (by omega : 2 ≤ n + 2),
        ite_eq_left (by omega : 1 ≤ n + 2),
        show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
        ih1.2, ih1.1 (n + 2) (by omega), ih0.2, ih0.1 (n + 1) (by omega)]
      have hrec := congrArg (Nat.cast (R := R)) (three_pow_sub_one_div_two_rec n)
      push_cast at hrec
      linear_combination -hrec

/-- All coefficients of `polyQ3 R n` above degree `n - 1` vanish over any commutative ring `R`. -/
theorem coeff_polyQ3_eq_zero_of_lt (R : Type*) [CommRing R] {n k : ℕ} (hk : n - 1 < k) :
    (polyQ3 R n).coeff k = 0 := by
  cases n with
  | zero => simp
  | succ m => exact (polyQ3_succ_coeff_spec R m).1 k (by simpa using hk)

/-- For `1 ≤ n`, the `(n - 1)`-th coefficient of `polyQ3 R n` equals `((3^n - 1)/2 : ℕ)` over
any commutative ring `R`. -/
theorem coeff_polyQ3_sub_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyQ3 R n).coeff (n - 1) = (((3 ^ n - 1) / 2 : ℕ) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using (polyQ3_succ_coeff_spec R m).2

/-- For `1 ≤ n`, `polyQ3 R n` has degree `n - 1` over any characteristic-zero commutative
ring `R`. -/
theorem natDegree_polyQ3 (R : Type*) [CommRing R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    (polyQ3 R n).natDegree = n - 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_polyQ3_eq_zero_of_lt R hk) ?_
  rw [coeff_polyQ3_sub_one R hn, Nat.cast_ne_zero]
  have h1 : 3 ≤ 3 ^ n := by
    calc
      3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  omega

/-- For `1 ≤ n`, the leading coefficient of `polyQ3 R n` equals `(3^n - 1)/2` over any
characteristic-zero commutative ring `R`. -/
theorem leadingCoeff_polyQ3 (R : Type*) [CommRing R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    (polyQ3 R n).leadingCoeff = ((3 ^ n - 1) / 2 : ℕ) := by
  rw [← Polynomial.coeff_natDegree, natDegree_polyQ3 R hn, coeff_polyQ3_sub_one R hn]

/-- Evaluation at `0`: `(polyQ3 R n).eval 0 = 2 ^ (n - 1)` for `1 ≤ n` over any commutative
ring `R`. -/
theorem eval_zero_polyQ3 (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyQ3 R n).eval 0 = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := congrArg (Polynomial.eval (0 : R)) (polyQ3_add_two R m)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_pow, mul_zero, zero_add, zero_pow two_ne_zero, add_zero,
      zero_mul, sub_zero] at hrec
    rw [hrec, ih, pow_succ']

/-- For `1 ≤ n`, the constant coefficient of `polyQ3 R n` equals `2 ^ (n - 1)` over any
commutative ring `R`. -/
theorem coeff_zero_polyQ3 (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyQ3 R n).coeff 0 = 2 ^ (n - 1) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_polyQ3 R hn]

/-! ### Combinatorial unmarked-part enumerator -/

/-- For `1 ≤ n`, the `k`-th coefficient of `polyQ3 ℤ n` counts the restricted colored base-3
partitions of `(3^n - 3)/2` whose sum of single unmarked parts and pairs of unmarked parts
equals `k`. -/
theorem coeff_polyQ3_eq_card {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyQ3 ℤ n).coeff k =
      #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
        singleUnmarkedCount Λ + pairUnmarkedCount Λ = k} := by
  classical
  rw [polyQ3_eq_base3Seq_of_pos ℤ hn, base3Seq_eq_sum_restrictedBase3Partitions,
    Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  have hterm : (1 : ℤ[X]) ^ overlineCount Λ * (1 : ℤ[X]) ^ tildeCount Λ *
      Polynomial.X ^ singleUnmarkedCount Λ * Polynomial.X ^ pairUnmarkedCount Λ =
      Polynomial.X ^ (singleUnmarkedCount Λ + pairUnmarkedCount Λ) := by
    rw [one_pow, one_pow, one_mul, one_mul, ← pow_add]
  rw [hterm, Polynomial.coeff_X_pow]
  by_cases h : singleUnmarkedCount Λ + pairUnmarkedCount Λ = k
  · simp [h]
  · simp [h, Ne.symm h]

private lemma singleUnmarkedCount_add_pairUnmarkedCount_eq_zero_iff {m : ℕ}
    {Λ : ColoredPartition base3ColorMult m} (hΛ : Λ ∈ restrictedBase3Partitions m) :
    singleUnmarkedCount Λ + pairUnmarkedCount Λ = 0 ↔ unmarkedParts Λ = 0 := by
  rw [unmarkedParts_eq_of_isRestrictedBase3 (mem_restrictedBase3Partitions.mp hΛ)]
  omega

/-- For `1 ≤ n`, there are `2 ^ (n - 1)` restricted colored base-3 partitions of `(3^n - 3)/2`
with `singleUnmarkedCount Λ + pairUnmarkedCount Λ = 0`. -/
theorem card_restrictedBase3Partitions_unmarked_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
      singleUnmarkedCount Λ + pairUnmarkedCount Λ = 0} = 2 ^ (n - 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [← coeff_polyQ3_eq_card hn 0, coeff_zero_polyQ3 ℤ hn]
  norm_cast

/-- For `1 ≤ n`, there are `2 ^ (n - 1)` restricted colored base-3 partitions of `(3^n - 3)/2`
without unmarked parts. -/
theorem card_restrictedBase3Partitions_unmarkedParts_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | unmarkedParts Λ = 0} = 2 ^ (n - 1) := by
  classical
  rw [← card_restrictedBase3Partitions_unmarked_eq_zero hn]
  refine congrArg Finset.card (Finset.filter_congr fun Λ hΛ ↦ ?_)
  exact (singleUnmarkedCount_add_pairUnmarkedCount_eq_zero_iff hΛ).symm

/-- For `1 ≤ n`, every restricted colored base-3 partition `Λ` of `(3^n - 3)/2` satisfies
`singleUnmarkedCount Λ + pairUnmarkedCount Λ ≤ n - 1`. -/
theorem singleUnmarkedCount_add_pairUnmarkedCount_le {n : ℕ} (hn : 1 ≤ n)
    {Λ : ColoredPartition base3ColorMult ((3 ^ n - 3) / 2)}
    (hΛ : Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2)) :
    singleUnmarkedCount Λ + pairUnmarkedCount Λ ≤ n - 1 := by
  classical
  set k := singleUnmarkedCount Λ + pairUnmarkedCount Λ
  have hmem : Λ ∈ (restrictedBase3Partitions ((3 ^ n - 3) / 2)).filter
      (fun Λ' ↦ singleUnmarkedCount Λ' + pairUnmarkedCount Λ' = k) :=
    Finset.mem_filter.mpr ⟨hΛ, rfl⟩
  have hpos : 0 < #{Λ' ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
      singleUnmarkedCount Λ' + pairUnmarkedCount Λ' = k} :=
    Finset.card_pos.mpr ⟨Λ, hmem⟩
  have hcoeff : (polyQ3 ℤ n).coeff k ≠ 0 := by
    rw [coeff_polyQ3_eq_card hn k]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [← natDegree_polyQ3 ℤ hn]
  exact Polynomial.le_natDegree_of_ne_zero hcoeff

/-- For `1 ≤ n`, `(3^n - 1)/2` restricted colored base-3 partitions of `(3^n - 3)/2` achieve
`singleUnmarkedCount Λ + pairUnmarkedCount Λ = n - 1`. -/
theorem card_restrictedBase3Partitions_unmarked_eq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
      singleUnmarkedCount Λ + pairUnmarkedCount Λ = n - 1} = (3 ^ n - 1) / 2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [← coeff_polyQ3_eq_card hn (n - 1), coeff_polyQ3_sub_one ℤ hn]

/-- For `1 ≤ n`, there exists a restricted colored base-3 partition of `(3^n - 3)/2` with
`singleUnmarkedCount Λ + pairUnmarkedCount Λ = n - 1`. -/
theorem exists_singleUnmarkedCount_add_pairUnmarkedCount_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2),
      singleUnmarkedCount Λ + pairUnmarkedCount Λ = n - 1 := by
  classical
  have hpos : 0 < #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
      singleUnmarkedCount Λ + pairUnmarkedCount Λ = n - 1} := by
    rw [card_restrictedBase3Partitions_unmarked_eq_sub_one hn]
    have h1 : 3 ≤ 3 ^ n := by
      calc
        3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  obtain ⟨Λ, hΛ⟩ := Finset.card_pos.mp hpos
  exact ⟨Λ, (Finset.mem_filter.mp hΛ).1, (Finset.mem_filter.mp hΛ).2⟩

/-- Exactly `2` restricted colored base-3 partitions of `3` have no unmarked parts. -/
theorem example6_card_unmarked_eq_zero :
    #{Λ ∈ restrictedBase3Partitions 3 | unmarkedParts Λ = 0} = 2 := by
  simpa using card_restrictedBase3Partitions_unmarkedParts_eq_zero (n := 2) (by decide)

/-- Exactly `4` restricted colored base-3 partitions of `3` satisfy
`singleUnmarkedCount Λ + pairUnmarkedCount Λ = 1`. -/
theorem example6_card_unmarked_eq_one :
    #{Λ ∈ restrictedBase3Partitions 3 | singleUnmarkedCount Λ + pairUnmarkedCount Λ = 1} = 4 := by
  simpa using card_restrictedBase3Partitions_unmarked_eq_sub_one (n := 2) (by decide)

/-! ### Complex zeros and circle localization -/

/-- For `1 ≤ n`, `polyQ3 ℂ n` does not vanish at `0`. -/
theorem eval_zero_polyQ3_ne_zero {n : ℕ} (hn : 1 ≤ n) : (polyQ3 ℂ n).eval 0 ≠ 0 := by
  rw [eval_zero_polyQ3 ℂ hn]
  exact pow_ne_zero _ (by norm_num)

/-- Evaluation at `-5 / 3`: `(polyQ3 ℂ n).eval (-5 / 3) = (-14 / 3) ^ (n - 1)` for `1 ≤ n`. -/
theorem eval_neg_five_thirds_polyQ3 {n : ℕ} (hn : 1 ≤ n) :
    (polyQ3 ℂ n).eval (-5 / 3 : ℂ) = (-14 / 3 : ℂ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := congrArg (Polynomial.eval (-5 / 3 : ℂ)) (polyQ3_add_two ℂ m)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_pow] at hrec
    have hW2 : 3 * (-5 / 3 : ℂ) ^ 2 + 5 * (-5 / 3 : ℂ) = 0 := by norm_num
    have hW1 : 4 * (-5 / 3 : ℂ) + 2 = (-14 / 3 : ℂ) := by norm_num
    rw [hrec, hW2, hW1, ih, zero_mul, sub_zero, pow_succ']

/-- For `1 ≤ n`, `polyQ3 ℂ n` does not vanish at `-5 / 3`. -/
theorem eval_neg_five_thirds_polyQ3_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (polyQ3 ℂ n).eval (-5 / 3 : ℂ) ≠ 0 := by
  rw [eval_neg_five_thirds_polyQ3 hn]
  exact pow_ne_zero _ (by norm_num)

/-- For `1 ≤ n`, if `z : ℂ` is a root of `polyQ3 ℂ n`, then `3 * z ^ 2 + 5 * z ≠ 0`. -/
theorem three_mul_sq_add_five_mul_ne_zero_of_isRoot {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (polyQ3 ℂ n).IsRoot z) : 3 * z ^ 2 + 5 * z ≠ 0 := by
  intro hW2
  have hfac : z * (3 * z + 5) = 0 := by linear_combination hW2
  rcases mul_eq_zero.mp hfac with rfl | h35
  · exact eval_zero_polyQ3_ne_zero hn hz.eq_zero
  · have hz' : z = -5 / 3 := by linear_combination h35 / 3
    rw [hz'] at hz
    exact eval_neg_five_thirds_polyQ3_ne_zero hn hz.eq_zero

private lemma isRoot_chebyshevU_complex_iff (n : ℕ) (v : ℂ) :
    (Polynomial.Chebyshev.U ℂ n).IsRoot v ↔
      ∃ k < n, v = (Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ)) : ℂ) := by
  have hU_ne : Polynomial.Chebyshev.U ℂ n ≠ 0 :=
    Polynomial.Chebyshev.U_ne_zero ℂ n (by omega)
  have hcard : (Polynomial.Chebyshev.U ℝ n).roots.card =
      (Polynomial.Chebyshev.U ℝ n).natDegree := by
    rw [Polynomial.Chebyshev.roots_U_real n, Polynomial.Chebyshev.natDegree_U_natCast,
      Finset.card_val, Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range n).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_U_real_nodup n)
  have hsplits : (Polynomial.Chebyshev.U ℝ n).Splits :=
    Polynomial.splits_iff_card_roots.mpr hcard
  have hroots : (Polynomial.Chebyshev.U ℂ n).roots =
      (Polynomial.Chebyshev.U ℝ n).roots.map Complex.ofRealHom := by
    rw [← Polynomial.Chebyshev.map_U Complex.ofRealHom (n : ℤ)]
    exact hsplits.roots_map Complex.ofRealHom
  rw [← Polynomial.mem_roots hU_ne, hroots, Multiset.mem_map,
    Polynomial.Chebyshev.roots_U_real n]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, Finset.mem_range.mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ)), ?_, rfl⟩
    rw [Finset.mem_val, Finset.mem_image]
    exact ⟨k, Finset.mem_range.mpr hk, rfl⟩

private lemma cos_sq_lt_one_of_lt {n k : ℕ} (hk : k < n) :
    (Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))) ^ 2 < 1 := by
  set θ : ℝ := (k + 1 : ℝ) * Real.pi / (n + 1 : ℝ)
  have hpos : 0 < θ := by positivity
  have hlt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hkn : (k : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin]

private lemma radicand_nonneg_of_mem_Ico {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ (28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2 := by
  have hnum : 0 ≤ 28 * u - 25 * u ^ 2 := by nlinarith
  exact div_nonneg hnum (sq_nonneg _)

private lemma quad_factor_of_mem_Ico {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (z : ℂ) :
    (4 - 3 * (u : ℂ)) * z ^ 2 + (4 - 5 * (u : ℂ)) * z + 1 =
      (4 - 3 * (u : ℂ)) *
        (z - (((-(4 - 5 * u) / (8 - 6 * u) : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt ((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2) : ℝ) : ℂ))) *
        (z - (((-(4 - 5 * u) / (8 - 6 * u) : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt ((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2) : ℝ) : ℂ))) := by
  set x₀ : ℝ := -(4 - 5 * u) / (8 - 6 * u)
  set y₀ : ℝ := Real.sqrt ((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2)
  have h86 : (8 - 6 * u : ℝ) ≠ 0 := by linarith
  have h43 : (4 - 3 * u : ℝ) ≠ 0 := by linarith
  have hysq : y₀ ^ 2 = (28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2 :=
    Real.sq_sqrt (radicand_nonneg_of_mem_Ico hu0 hu1)
  have hsum : (2 : ℝ) * x₀ * (4 - 3 * u) = -(4 - 5 * u) := by
    dsimp [x₀]
    rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff h86]
    ring
  have hprod : (x₀ ^ 2 + y₀ ^ 2) * (4 - 3 * u) = 1 := by
    dsimp [x₀]
    rw [hysq, div_pow, ← add_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h86)]
    ring
  have hsumC : (2 : ℂ) * (x₀ : ℂ) * (4 - 3 * (u : ℂ)) = -(4 - 5 * (u : ℂ)) := by
    exact_mod_cast hsum
  have hprodC : ((x₀ : ℂ) ^ 2 + (y₀ : ℂ) ^ 2) * (4 - 3 * (u : ℂ)) = 1 := by
    exact_mod_cast hprod
  calc
    (4 - 3 * (u : ℂ)) * z ^ 2 + (4 - 5 * (u : ℂ)) * z + 1
      = (4 - 3 * (u : ℂ)) * z ^ 2 - (2 * (x₀ : ℂ) * (4 - 3 * (u : ℂ))) * z +
          ((x₀ : ℂ) ^ 2 + (y₀ : ℂ) ^ 2) * (4 - 3 * (u : ℂ)) := by
        rw [hsumC, hprodC]; ring
    _ = (4 - 3 * (u : ℂ)) * (z - ((x₀ : ℂ) + Complex.I * (y₀ : ℂ))) *
          (z - ((x₀ : ℂ) - Complex.I * (y₀ : ℂ))) := by
        ring_nf
        rw [Complex.I_sq]
        ring

private lemma three_mul_sq_add_five_mul_ne_zero_of_quad {u : ℝ} {z : ℂ}
    (hq : (4 - 3 * (u : ℂ)) * z ^ 2 + (4 - 5 * (u : ℂ)) * z + 1 = 0) :
    3 * z ^ 2 + 5 * z ≠ 0 := by
  intro hW2
  have h2z : (2 * z + 1) ^ 2 = (u : ℂ) * (3 * z ^ 2 + 5 * z) := by
    linear_combination hq
  rw [hW2, mul_zero, sq_eq_zero_iff] at h2z
  have hz : z = -1 / 2 := by linear_combination h2z / 2
  rw [hz] at hW2
  norm_num at hW2

/-- A complex number `z` is a root of `polyQ3 ℂ (n + 1)` if and only if
`z = (-(4 - 5 * u) / (8 - 6 * u)) ± I * √((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2)` for
`u = (cos ((k + 1) * π / (n + 1))) ^ 2` with `0 ≤ k < n`. -/
theorem isRoot_polyQ3_succ_iff (n : ℕ) (z : ℂ) :
    (polyQ3 ℂ (n + 1)).IsRoot z ↔
      ∃ k < n,
        let u := (Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))) ^ 2
        z = ((-(4 - 5 * u) / (8 - 6 * u) : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt ((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2) : ℝ) : ℂ) ∨
          z = ((-(4 - 5 * u) / (8 - 6 * u) : ℝ) : ℂ) -
            Complex.I * ((Real.sqrt ((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2) : ℝ) : ℂ) := by
  constructor
  · intro hz
    have hW2 : 3 * z ^ 2 + 5 * z ≠ 0 :=
      three_mul_sq_add_five_mul_ne_zero_of_isRoot (Nat.succ_pos n) hz
    have hW2' : base3W2 (1 : ℂ) 1 z z ≠ 0 := by rwa [base3W2_caseThree]
    set s : ℂ := base3W2 (1 : ℂ) 1 z z ^ (1 / 2 : ℂ)
    have hs2 : s ^ 2 = 3 * z ^ 2 + 5 * z := by
      dsimp [s]
      simp [base3W2_caseThree]
    have hs0 : s ≠ 0 := by
      intro hs
      rw [hs, zero_pow two_ne_zero] at hs2
      exact hW2 hs2.symm
    have hev : (polyQ3 ℂ (n + 1)).eval z =
        s ^ n * (Polynomial.Chebyshev.U ℂ n).eval ((2 * z + 1) / s) := by
      rw [eval_polyQ3, base3Q_succ_complex hW2' n, base3W1_caseThree]
      have hcpow : base3W2 (1 : ℂ) 1 z z ^ ((n : ℂ) / 2) = s ^ n := by
        dsimp [s]
        rw [← Complex.cpow_mul_nat]
        ring_nf
      have hdiv : (4 * z + 2) / (2 * (base3W2 (1 : ℂ) 1 z z ^ (1 / 2 : ℂ))) = (2 * z + 1) / s := by
        change (4 * z + 2) / (2 * s) = (2 * z + 1) / s
        rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs0) hs0]
        ring
      rw [hcpow, hdiv]
    have hU : (Polynomial.Chebyshev.U ℂ n).IsRoot ((2 * z + 1) / s) := by
      rw [Polynomial.IsRoot]
      have hmul : s ^ n * (Polynomial.Chebyshev.U ℂ n).eval ((2 * z + 1) / s) = 0 :=
        hev.symm.trans hz.eq_zero
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hs0)
    obtain ⟨k, hk, hv⟩ := (isRoot_chebyshevU_complex_iff n ((2 * z + 1) / s)).mp hU
    refine ⟨k, hk, ?_⟩
    set v : ℝ := Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))
    set u : ℝ := v ^ 2
    have hu0 : 0 ≤ u := sq_nonneg v
    have hu1 : u < 1 := cos_sq_lt_one_of_lt hk
    have hsq : ((2 * z + 1) / s) ^ 2 = (u : ℂ) := by
      rw [hv]
      push_cast [u]
      rfl
    have hquad : (4 - 3 * (u : ℂ)) * z ^ 2 + (4 - 5 * (u : ℂ)) * z + 1 = 0 := by
      have h2z : (2 * z + 1) ^ 2 = (u : ℂ) * (3 * z ^ 2 + 5 * z) := by
        rw [div_pow, hs2, div_eq_iff hW2] at hsq
        exact hsq
      linear_combination h2z
    rw [quad_factor_of_mem_Ico hu0 hu1 z] at hquad
    have h43 : (4 - 3 * (u : ℂ)) ≠ 0 := by
      have h43r : (4 - 3 * u : ℝ) ≠ 0 := by linarith
      exact_mod_cast h43r
    rcases mul_eq_zero.mp hquad with hleft | hright
    · left
      have hzsub := (mul_eq_zero.mp hleft).resolve_left h43
      exact sub_eq_zero.mp hzsub
    · right
      exact sub_eq_zero.mp hright
  · rintro ⟨k, hk, hzs⟩
    set v : ℝ := Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))
    set u : ℝ := v ^ 2
    have hu0 : 0 ≤ u := sq_nonneg v
    have hu1 : u < 1 := cos_sq_lt_one_of_lt hk
    have hquad : (4 - 3 * (u : ℂ)) * z ^ 2 + (4 - 5 * (u : ℂ)) * z + 1 = 0 := by
      rw [quad_factor_of_mem_Ico hu0 hu1 z]
      rcases hzs with hz | hz <;> rw [hz, sub_self] <;> ring
    have hW2 : 3 * z ^ 2 + 5 * z ≠ 0 := three_mul_sq_add_five_mul_ne_zero_of_quad hquad
    have hW2' : base3W2 (1 : ℂ) 1 z z ≠ 0 := by rwa [base3W2_caseThree]
    set s : ℂ := base3W2 (1 : ℂ) 1 z z ^ (1 / 2 : ℂ)
    have hs2 : s ^ 2 = 3 * z ^ 2 + 5 * z := by
      dsimp [s]
      simp [base3W2_caseThree]
    have hs0 : s ≠ 0 := by
      intro hs
      rw [hs, zero_pow two_ne_zero] at hs2
      exact hW2 hs2.symm
    have hsq : ((2 * z + 1) / s) ^ 2 = (v : ℂ) ^ 2 := by
      rw [div_pow, hs2, div_eq_iff hW2]
      have huC : (u : ℂ) = (v : ℂ) ^ 2 := by push_cast [u]; rfl
      rw [← huC]
      linear_combination hquad
    have hv_root : (Polynomial.Chebyshev.U ℂ n).IsRoot (v : ℂ) :=
      (isRoot_chebyshevU_complex_iff n (v : ℂ)).mpr ⟨k, hk, rfl⟩
    have hU_eval : (Polynomial.Chebyshev.U ℂ n).eval ((2 * z + 1) / s) = 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hv1 | hv2
      · rw [hv1]
        exact hv_root.eq_zero
      · rw [hv2, Polynomial.Chebyshev.U_eval_neg, hv_root.eq_zero, mul_zero]
    rw [Polynomial.IsRoot, eval_polyQ3, base3Q_succ_complex hW2' n, base3W1_caseThree]
    have hdiv : (4 * z + 2) / (2 * (base3W2 (1 : ℂ) 1 z z ^ (1 / 2 : ℂ))) = (2 * z + 1) / s := by
      change (4 * z + 2) / (2 * s) = (2 * z + 1) / s
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs0) hs0]
      ring
    rw [hdiv, hU_eval, mul_zero]

private lemma norm_sub_eq_and_re_lt_of_quad_formula {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {z : ℂ}
    (hz :
      z = ((-(4 - 5 * u) / (8 - 6 * u) : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt ((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2) : ℝ) : ℂ) ∨
        z = ((-(4 - 5 * u) / (8 - 6 * u) : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt ((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2) : ℝ) : ℂ)) :
    ‖z - (3 / 8 : ℂ)‖ = 7 / 8 ∧ z.re < 1 / 2 := by
  set x₀ : ℝ := -(4 - 5 * u) / (8 - 6 * u)
  set y₀ : ℝ := Real.sqrt ((28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2)
  have h86 : 0 < 8 - 6 * u := by linarith
  have hysq : y₀ ^ 2 = (28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2 :=
    Real.sq_sqrt (radicand_nonneg_of_mem_Ico hu0 hu1)
  have hx38 : x₀ - 3 / 8 = (29 * u - 28) / (4 * (8 - 6 * u)) := by
    dsimp [x₀]
    rw [div_sub_div _ _ h86.ne' (by norm_num), div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hnorm_sq : (x₀ - 3 / 8) ^ 2 + y₀ ^ 2 = (7 / 8) ^ 2 := by
    rw [hx38, hysq, div_pow, div_pow, mul_pow,
      show ((29 * u - 28) ^ 2 / (4 ^ 2 * (8 - 6 * u) ^ 2)) +
          (28 * u - 25 * u ^ 2) / (8 - 6 * u) ^ 2 =
        ((29 * u - 28) ^ 2 + 16 * (28 * u - 25 * u ^ 2)) / (16 * (8 - 6 * u) ^ 2) by
          rw [div_add_div _ _ (by positivity) (by positivity),
            div_eq_div_iff (by positivity) (by positivity)]; ring,
      div_eq_iff (by positivity)]
    ring
  have hre : x₀ < 1 / 2 := by
    dsimp [x₀]
    rw [div_lt_iff₀ h86]
    linarith
  have hre_add : (((x₀ : ℂ) + Complex.I * (y₀ : ℂ)).re) = x₀ := by
    simp
  have hre_sub : (((x₀ : ℂ) - Complex.I * (y₀ : ℂ)).re) = x₀ := by
    simp
  have h38 : (3 / 8 : ℂ) = ((3 / 8 : ℝ) : ℂ) := by push_cast; rfl
  rcases hz with rfl | rfl
  · refine ⟨?_, by rwa [hre_add]⟩
    have hsq : ‖((x₀ : ℂ) + Complex.I * (y₀ : ℂ)) - (3 / 8 : ℂ)‖ ^ 2 = (7 / 8 : ℝ) ^ 2 := by
      rw [h38, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.sub_im,
        Complex.add_im, Complex.mul_im, one_mul, zero_add, sub_zero]
      linarith [hnorm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  · refine ⟨?_, by rwa [hre_sub]⟩
    have hsq : ‖((x₀ : ℂ) - Complex.I * (y₀ : ℂ)) - (3 / 8 : ℂ)‖ ^ 2 = (7 / 8 : ℝ) ^ 2 := by
      rw [h38, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
        Complex.mul_im, one_mul, zero_add, zero_sub]
      linarith [hnorm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- For `2 ≤ n`, every complex zero `z` of `polyQ3 ℂ n` lies on the circle of radius `7 / 8`
centered at `3 / 8` and satisfies `z.re < 1 / 2`. -/
theorem norm_sub_eq_and_re_lt_of_isRoot_polyQ3 {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (polyQ3 ℂ n).IsRoot z) :
    ‖z - (3 / 8 : ℂ)‖ = 7 / 8 ∧ z.re < 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by ring] at hz
  obtain ⟨k, hk, hzs⟩ := (isRoot_polyQ3_succ_iff (m + 1) z).mp hz
  exact norm_sub_eq_and_re_lt_of_quad_formula (sq_nonneg _) (cos_sq_lt_one_of_lt hk) hzs

/-! ### Divisibility and explicit factorization -/

/-- `(polyQ3 R n)_{n ≥ 0}` is a divisibility sequence over any commutative ring `R`: if `m ∣ n`,
then `polyQ3 R m ∣ polyQ3 R n`. -/
theorem polyQ3_dvd_of_dvd (R : Type*) [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyQ3 R m ∣ polyQ3 R n := by
  rw [polyQ3_def, polyQ3_def]
  exact base3Q_dvd_of_dvd (1 : R[X]) 1 Polynomial.X Polynomial.X h

/-- Explicit factorization `Q_6^{(3)}(X) = 2(2X + 1)(7X^2 + X + 4)(13X^2 + 11X + 4)` over any
commutative ring `R`. -/
theorem polyQ3_six_factorization (R : Type*) [CommRing R] :
    polyQ3 R 6 =
      Polynomial.C 2 * (2 * Polynomial.X + 1) * (7 * Polynomial.X ^ 2 + Polynomial.X + 4) *
        (13 * Polynomial.X ^ 2 + 11 * Polynomial.X + 4) := by
  rw [polyQ3_six, Polynomial.C_ofNat]
  ring

/-- `polyQ3 R 2` divides `polyQ3 R 6` over any commutative ring `R`. -/
theorem polyQ3_two_dvd_six (R : Type*) [CommRing R] : polyQ3 R 2 ∣ polyQ3 R 6 :=
  polyQ3_dvd_of_dvd R (by decide)

/-- `polyQ3 R 3` divides `polyQ3 R 6` over any commutative ring `R`. -/
theorem polyQ3_three_dvd_six (R : Type*) [CommRing R] : polyQ3 R 3 ∣ polyQ3 R 6 :=
  polyQ3_dvd_of_dvd R (by decide)

end Papers.arxiv_2509_03147
