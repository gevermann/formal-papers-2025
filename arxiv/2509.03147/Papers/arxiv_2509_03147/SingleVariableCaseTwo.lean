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

public import PaperLib.Algebra.Polynomial.ReciprocalSeries
public import Papers.arxiv_2509_03147.ChebyshevSubsequences

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Single-Variable Case `Z₂ = (z, z, z, z²)`

Formalization of Section 5.1, Section 6.2 (explicit zeros for `Q_n^{(2)}`), and Section 6.3
(`cor:6.3` for `j = 2`) of Karl Dilcher and Larry Ericksen, *Colored base-3 partitions, sequences
of polynomials, and perfect numbers* (`arXiv:2509.03147`,
`perfect7.tex`).

We specialize `base3Q` to `Z₂ = (X, X, X, X²)` to define `polyQ2 R n : R[X]` and its stripped
palindromic partner `tildeQ2 R n : R[X] := LinearRecurrence.lucasU (3 * (X² + 1)) (8 * X²) n`,
prove the specialization `\eqref{5.1}`, the second-order recurrences `\eqref{5.3}` and
`\eqref{5.5}`, the shift relation `polyQ2 R (n + 1) = X^n * tildeQ2 R (n + 1)` (`\eqref{5.4}`),
ring-homomorphism and evaluation compatibility (`map_polyQ2`, `eval_polyQ2`), Table 3 for
`1 ≤ n ≤ 7`, the Chebyshev
representations `\eqref{5.2}` and `\eqref{5.6}`, Proposition 5.1 (degree, trailing degree, leading
coefficient, palindromicity, and parity), Proposition 5.2 and Example 5 (total-part counts of
restricted colored base-3 partitions of `(3^n - 3)/2`), the explicit zeros `\eqref{5.8}` +
`\eqref{6.5}` together with the counterexample and sharp repaired Proposition 5.3, and the
divisibility sequence property (`cor:6.3` for `j = 2`).

## Main declarations

- Polynomials, recurrences & maps: `polyQ2`, `polyQ2_def`, `tildeQ2`, `tildeQ2_def`,
  `base3W1_caseTwo`, `base3W2_caseTwo`, `base3W1_X_caseTwo`, `base3W2_X_caseTwo`, `polyQ2_zero`,
  `polyQ2_one`, `polyQ2_add_two`, `polyQ2_recurrence`, `tildeQ2_zero`, `tildeQ2_one`,
  `tildeQ2_add_two`, `tildeQ2_recurrence`, `polyQ2_succ_eq_X_pow_mul_tildeQ2`, `map_polyQ2`,
  `map_tildeQ2`, `eval_polyQ2`, `eval_tildeQ2`, `eval_polyQ2_succ_eq_pow_mul_eval_tildeQ2`.
- Table 3 (`1 ≤ n ≤ 7`): `polyQ2_one` .. `polyQ2_seven`.
- Chebyshev identities: `eval_polyQ2_succ_complex`, `eval_polyQ2_succ_eq_chebyshevU`,
  `eval_tildeQ2_succ_eq_chebyshevU`.
- Degree, palindromicity & parity (Proposition 5.1): `isReciprocalAt_tildeQ2_succ`,
  `isReciprocalAt_polyQ2_succ`, `coeff_zero_tildeQ2_succ`, `coeff_two_mul_tildeQ2_succ`,
  `coeff_polyQ2_succ_self`, `coeff_polyQ2_succ_of_lt`, `coeff_polyQ2_succ_three_mul`,
  `natDegree_polyQ2_succ_le`, `coeff_tildeQ2_succ_eq_zero_of_odd`,
  `mod_two_eq_of_coeff_polyQ2_succ_ne_zero`, `tildeQ2_succ_ne_zero`, `polyQ2_succ_ne_zero`,
  `natDegree_tildeQ2_succ`, `leadingCoeff_tildeQ2_succ`, `isSelfReciprocal_tildeQ2_succ`,
  `natDegree_polyQ2_succ`, `natTrailingDegree_polyQ2_succ`, `leadingCoeff_polyQ2_succ`.
- Combinatorial interpretation & Example 5 (Proposition 5.2): `coeff_polyQ2_eq_card`,
  `polyQ2_eq_sum_Icc`, `totalParts_bounds_of_mem_restrictedBase3Partitions`,
  `totalParts_mod_two_ne_of_mem_restrictedBase3Partitions`,
  `card_restrictedBase3Partitions_totalParts_symm`,
  `card_restrictedBase3Partitions_totalParts_symm_half`,
  `card_restrictedBase3Partitions_totalParts_min`, `example5_n2`, `example5_n3`.
- Explicit zeros & zero distribution (Proposition 5.3 & Section 6.2):
  `isRoot_chebyshevU_complex_iff`, `isRoot_polyQ2_succ_iff_of_ne_zero`, `isRoot_tildeQ2_succ_iff`,
  `isRoot_polyQ2_zero_of_two_le`, `isRoot_polyQ2_two_zero`, `not_literal_prop_5_3`,
  `norm_eq_one_and_im_gt_of_isRoot_polyQ2`, `norm_eq_one_and_im_gt_of_isRoot_tildeQ2`,
  `isRoot_polyQ2_two_I`, `exists_ne_zero_isRoot_polyQ2`.
- Divisibility (Section 6.3): `polyQ2_dvd_of_dvd`, `tildeQ2_dvd_of_dvd`, `not_polyQ2_two_dvd_three`.

## Source correspondence

Anchored to `perfect7.tex` (Sections 5.1, 6.2, and 6.3):
- `\eqref{5.1}`: `base3W1_caseTwo`, `base3W2_caseTwo`, `base3W1_X_caseTwo`, `base3W2_X_caseTwo`.
- Table 3 (`1 ≤ n ≤ 7`): `polyQ2_one`..`polyQ2_seven`.
- `\eqref{5.2}` & `\eqref{5.6}`: `eval_polyQ2_succ_complex`, `eval_polyQ2_succ_eq_chebyshevU`,
  `eval_tildeQ2_succ_eq_chebyshevU`.
- `\eqref{5.3}`–`\eqref{5.5}`: `polyQ2_add_two`, `polyQ2_recurrence`,
  `polyQ2_succ_eq_X_pow_mul_tildeQ2`, `tildeQ2_add_two`, `tildeQ2_recurrence`.
- Proposition 5.1: `natDegree_polyQ2_succ`, `natTrailingDegree_polyQ2_succ`,
  `coeff_polyQ2_succ_self`, `coeff_polyQ2_succ_of_lt`, `leadingCoeff_polyQ2_succ`,
  `isSelfReciprocal_tildeQ2_succ`, `isReciprocalAt_polyQ2_succ`,
  `mod_two_eq_of_coeff_polyQ2_succ_ne_zero`.
- Proposition 5.2 & Example 5: `coeff_polyQ2_eq_card`, `polyQ2_eq_sum_Icc`,
  `totalParts_bounds_of_mem_restrictedBase3Partitions`,
  `totalParts_mod_two_ne_of_mem_restrictedBase3Partitions`,
  `card_restrictedBase3Partitions_totalParts_symm`,
  `card_restrictedBase3Partitions_totalParts_symm_half`,
  `card_restrictedBase3Partitions_totalParts_min`, `example5_n2`, `example5_n3`.
- Proposition 5.3 (`\label{prop:5.3}`, repaired + counterexample): `isRoot_polyQ2_zero_of_two_le`,
  `isRoot_polyQ2_two_zero`, `not_literal_prop_5_3`,
  `norm_eq_one_and_im_gt_of_isRoot_polyQ2`, `norm_eq_one_and_im_gt_of_isRoot_tildeQ2`,
  `isRoot_polyQ2_two_I`, `exists_ne_zero_isRoot_polyQ2`.
- Explicit zeros (`\eqref{5.8}` + `\eqref{6.5}`, Section 6.2): `isRoot_chebyshevU_complex_iff`,
  `isRoot_polyQ2_succ_iff_of_ne_zero`, `isRoot_tildeQ2_succ_iff`.
- Corollary 6.3 (`\label{cor:6.3}`, `j = 2`, Section 6.3): `polyQ2_dvd_of_dvd`,
  `tildeQ2_dvd_of_dvd`, `not_polyQ2_two_dvd_three`.

## Formalization notes

- The explicit zero characterization (`\eqref{5.8}` + `\eqref{6.5}`) for `Q_{n+1}^{(2)}` holds
  for all `n ≥ 0` (vacuously at `n = 0`, where `Q_1^{(2)} = 1`).

## Formalization Notes

- In Proposition 5.3, the literal statement asserts that all zeros of
  `Q_n^{(2)}(z)` for `n ≥ 2` lie on `{z ∈ ℂ : |z| = 1 ∧ |Im(z)| > 1/3}`. However, by
  Proposition 5.1, `Q_n^{(2)}(z)` has lowest-degree term of degree `n - 1 ≥ 1` for every `n ≥ 2`,
  so `z = 0` is a root of `Q_n^{(2)}` (`isRoot_polyQ2_zero_of_two_le`, `not_literal_prop_5_3`).
  The proof omits the `z = 0` factor `(2√2 z^2)^n` when passing from `\eqref{5.2}` to `\eqref{5.7}`,
  and its norm-squared verification prints `1 - (8/9)√2 v²` in place of `1 - (8/9) v²`. The
  statement holds for all nonzero roots of `Q_n^{(2)}` (`norm_eq_one_and_im_gt_of_isRoot_polyQ2`)
  and unconditionally for all roots of `\widetilde{Q}_{n+1}^{(2)}`
  (`norm_eq_one_and_im_gt_of_isRoot_tildeQ2`); see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2509_03147

open Combinatorics
open scoped BigOperators Finset Polynomial

/-! ### Specialization `Z₂ = (z, z, z, z²)` and recurrences -/

/-- Univariate polynomial `Q_n^{(2)} := Q_n(X, X, X, X²)` in `R[X]` over a commutative ring `R`. -/
noncomputable def polyQ2 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (Polynomial.X : R[X]) Polynomial.X Polynomial.X (Polynomial.X ^ 2) n

/-- Definitional unfolding of `polyQ2`. -/
theorem polyQ2_def (R : Type*) [CommRing R] (n : ℕ) :
    polyQ2 R n = base3Q (Polynomial.X : R[X]) Polynomial.X Polynomial.X (Polynomial.X ^ 2) n := rfl

/-- Modified reciprocal polynomial `\widetilde{Q}_n^{(2)} ∈ R[X]` defined by
`\widetilde{Q}_0^{(2)} = 0`, `\widetilde{Q}_1^{(2)} = 1`, and
`\widetilde{Q}_{n+2}^{(2)} = 3(X² + 1)\widetilde{Q}_{n+1}^{(2)} - 8X²\widetilde{Q}_n^{(2)}`. -/
noncomputable def tildeQ2 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  LinearRecurrence.lucasU (3 * ((Polynomial.X : R[X]) ^ 2 + 1))
    (8 * (Polynomial.X : R[X]) ^ 2) n

/-- Definitional unfolding of `tildeQ2`. -/
theorem tildeQ2_def (R : Type*) [CommRing R] (n : ℕ) :
    tildeQ2 R n =
      LinearRecurrence.lucasU (3 * ((Polynomial.X : R[X]) ^ 2 + 1))
        (8 * (Polynomial.X : R[X]) ^ 2) n :=
  rfl

/-- Value `W₁(z, z, z, z²) = 3z(z² + 1)` over any commutative semiring `R`. -/
theorem base3W1_caseTwo {R : Type*} [CommSemiring R] (z : R) :
    base3W1 z z z (z ^ 2) = 3 * z * (z ^ 2 + 1) := by
  rw [base3W1_def]
  ring

/-- Value `W₂(z, z, z, z²) = 8z⁴` over any commutative semiring `R`. -/
theorem base3W2_caseTwo {R : Type*} [CommSemiring R] (z : R) :
    base3W2 z z z (z ^ 2) = 8 * z ^ 4 := by
  rw [base3W2_def]
  ring

/-- Polynomial specialization `W₁(X, X, X, X²) = 3X(X² + 1)` in `R[X]`. -/
theorem base3W1_X_caseTwo (R : Type*) [CommSemiring R] :
    base3W1 (Polynomial.X : R[X]) Polynomial.X Polynomial.X (Polynomial.X ^ 2) =
      3 * Polynomial.X * (Polynomial.X ^ 2 + 1) :=
  base3W1_caseTwo Polynomial.X

/-- Polynomial specialization `W₂(X, X, X, X²) = 8X⁴` in `R[X]`. -/
theorem base3W2_X_caseTwo (R : Type*) [CommSemiring R] :
    base3W2 (Polynomial.X : R[X]) Polynomial.X Polynomial.X (Polynomial.X ^ 2) =
      8 * Polynomial.X ^ 4 :=
  base3W2_caseTwo Polynomial.X

/-- Base case `Q₀^{(2)} = 0`. -/
@[simp] theorem polyQ2_zero (R : Type*) [CommRing R] : polyQ2 R 0 = 0 := by
  rw [polyQ2_def, base3Q_zero]

/-- Base case `Q₁^{(2)} = 1`. -/
@[simp] theorem polyQ2_one (R : Type*) [CommRing R] : polyQ2 R 1 = 1 := by
  rw [polyQ2_def, base3Q_one]

/-- Second-order linear recurrence for `polyQ2` in shifted form:
`Q_{n+2}^{(2)} = 3X(X² + 1)Q_{n+1}^{(2)} - 8X⁴Q_n^{(2)}`. -/
theorem polyQ2_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyQ2 R (n + 2) =
      3 * Polynomial.X * (Polynomial.X ^ 2 + 1) * polyQ2 R (n + 1) -
        8 * Polynomial.X ^ 4 * polyQ2 R n := by
  rw [polyQ2_def, polyQ2_def, polyQ2_def, base3Q_add_two, base3W1_X_caseTwo, base3W2_X_caseTwo]

/-- Second-order linear recurrence for `polyQ2` indexed at `n ≥ 2`. -/
theorem polyQ2_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyQ2 R n =
      3 * Polynomial.X * (Polynomial.X ^ 2 + 1) * polyQ2 R (n - 1) -
        8 * Polynomial.X ^ 4 * polyQ2 R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using polyQ2_add_two R k

/-- Base case `\widetilde{Q}₀^{(2)} = 0`. -/
@[simp] theorem tildeQ2_zero (R : Type*) [CommRing R] : tildeQ2 R 0 = 0 := by
  rw [tildeQ2_def, LinearRecurrence.lucasU_zero]

/-- Base case `\widetilde{Q}₁^{(2)} = 1`. -/
@[simp] theorem tildeQ2_one (R : Type*) [CommRing R] : tildeQ2 R 1 = 1 := by
  rw [tildeQ2_def, LinearRecurrence.lucasU_one]

/-- Second-order linear recurrence for `tildeQ2` in shifted form:
`\widetilde{Q}_{n+2}^{(2)} = 3(X² + 1)\widetilde{Q}_{n+1}^{(2)} - 8X²\widetilde{Q}_n^{(2)}`. -/
theorem tildeQ2_add_two (R : Type*) [CommRing R] (n : ℕ) :
    tildeQ2 R (n + 2) =
      3 * (Polynomial.X ^ 2 + 1) * tildeQ2 R (n + 1) - 8 * Polynomial.X ^ 2 * tildeQ2 R n := by
  rw [tildeQ2_def, tildeQ2_def, tildeQ2_def, LinearRecurrence.lucasU_add_two]

/-- Second-order linear recurrence for `tildeQ2` indexed at `n ≥ 2`. -/
theorem tildeQ2_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    tildeQ2 R n =
      3 * (Polynomial.X ^ 2 + 1) * tildeQ2 R (n - 1) -
        8 * Polynomial.X ^ 2 * tildeQ2 R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using tildeQ2_add_two R k

/-- Factorized shift identity `Q_{n+1}^{(2)} = X^n \widetilde{Q}_{n+1}^{(2)}`. -/
theorem polyQ2_succ_eq_X_pow_mul_tildeQ2 (R : Type*) [CommRing R] (n : ℕ) :
    polyQ2 R (n + 1) = Polynomial.X ^ n * tildeQ2 R (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [polyQ2_add_two, polyQ2_one, polyQ2_zero, tildeQ2_add_two, tildeQ2_one, tildeQ2_zero]
    ring
  | more n ih0 ih1 =>
    rw [polyQ2_add_two, tildeQ2_add_two, ih0, ih1]
    ring

/-- Coefficient-map functoriality for `polyQ2`. -/
@[simp] theorem map_polyQ2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyQ2 R n).map φ = polyQ2 S n := by
  rw [polyQ2_def, polyQ2_def, ← Polynomial.coe_mapRingHom, map_base3Q]
  simp

/-- Coefficient-map functoriality for `tildeQ2`. -/
@[simp] theorem map_tildeQ2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (tildeQ2 R n).map φ = tildeQ2 S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [tildeQ2_add_two, tildeQ2_add_two]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X, ih0, ih1]

/-- Evaluation of `polyQ2 R n` at `z : R` equals `base3Q z z z (z ^ 2) n`. -/
theorem eval_polyQ2 {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (polyQ2 R n).eval z = base3Q z z z (z ^ 2) n := by
  rw [polyQ2_def, ← Polynomial.coe_evalRingHom, map_base3Q]
  simp

/-- Evaluation of `tildeQ2 R n` at `z : R` equals `lucasU (3 * (z ^ 2 + 1)) (8 * z ^ 2) n`. -/
theorem eval_tildeQ2 {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (tildeQ2 R n).eval z = LinearRecurrence.lucasU (3 * (z ^ 2 + 1)) (8 * z ^ 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [tildeQ2_add_two, LinearRecurrence.lucasU_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X, ih0, ih1]

/-- Pointwise shift relation `(polyQ2 R (n + 1)).eval z = z ^ n * (tildeQ2 R (n + 1)).eval z`. -/
theorem eval_polyQ2_succ_eq_pow_mul_eval_tildeQ2 {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (polyQ2 R (n + 1)).eval z = z ^ n * (tildeQ2 R (n + 1)).eval z := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

/-! ### Explicit small-index polynomials (`1 ≤ n ≤ 7`) -/

/-- Explicit polynomial `Q₂^{(2)} = 3X³ + 3X`. -/
theorem polyQ2_two (R : Type*) [CommRing R] :
    polyQ2 R 2 = 3 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
  rw [polyQ2_add_two, polyQ2_one, polyQ2_zero]
  ring

/-- Explicit polynomial `Q₃^{(2)} = 9X⁶ + 10X⁴ + 9X²`. -/
theorem polyQ2_three (R : Type*) [CommRing R] :
    polyQ2 R 3 = 9 * Polynomial.X ^ 6 + 10 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 2 := by
  rw [polyQ2_add_two, polyQ2_two, polyQ2_one]
  ring

/-- Explicit polynomial `Q₄^{(2)} = 27X⁹ + 33X⁷ + 33X⁵ + 27X³`. -/
theorem polyQ2_four (R : Type*) [CommRing R] :
    polyQ2 R 4 =
      27 * Polynomial.X ^ 9 + 33 * Polynomial.X ^ 7 + 33 * Polynomial.X ^ 5 +
        27 * Polynomial.X ^ 3 := by
  rw [polyQ2_add_two, polyQ2_three, polyQ2_two]
  ring

/-- Explicit polynomial `Q₅^{(2)} = 81X¹² + 108X¹⁰ + 118X⁸ + 108X⁶ + 81X⁴`. -/
theorem polyQ2_five (R : Type*) [CommRing R] :
    polyQ2 R 5 =
      81 * Polynomial.X ^ 12 + 108 * Polynomial.X ^ 10 + 118 * Polynomial.X ^ 8 +
        108 * Polynomial.X ^ 6 + 81 * Polynomial.X ^ 4 := by
  rw [polyQ2_add_two, polyQ2_four, polyQ2_three]
  ring

/-- Explicit polynomial `Q₆^{(2)} = 243X¹⁵ + 351X¹³ + 414X¹¹ + 414X⁹ + 351X⁷ + 243X⁵`. -/
theorem polyQ2_six (R : Type*) [CommRing R] :
    polyQ2 R 6 =
      243 * Polynomial.X ^ 15 + 351 * Polynomial.X ^ 13 + 414 * Polynomial.X ^ 11 +
        414 * Polynomial.X ^ 9 + 351 * Polynomial.X ^ 7 + 243 * Polynomial.X ^ 5 := by
  rw [polyQ2_add_two, polyQ2_five, polyQ2_four]
  ring

/-- Explicit polynomial
`Q₇^{(2)} = 729X¹⁸ + 1134X¹⁶ + 1431X¹⁴ + 1540X¹² + 1431X¹⁰ + 1134X⁸ + 729X⁶`. -/
theorem polyQ2_seven (R : Type*) [CommRing R] :
    polyQ2 R 7 =
      729 * Polynomial.X ^ 18 + 1134 * Polynomial.X ^ 16 + 1431 * Polynomial.X ^ 14 +
        1540 * Polynomial.X ^ 12 + 1431 * Polynomial.X ^ 10 + 1134 * Polynomial.X ^ 8 +
        729 * Polynomial.X ^ 6 := by
  rw [polyQ2_add_two, polyQ2_six, polyQ2_five]
  ring

/-! ### Chebyshev representations -/

/-- Complex `cpow` Chebyshev representation of `polyQ2 ℂ (n + 1)` via `base3Q_succ_complex` for
`z ≠ 0`. -/
theorem eval_polyQ2_succ_complex {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    (polyQ2 ℂ (n + 1)).eval z =
      (8 * z ^ 4) ^ ((n : ℂ) / 2) *
        (Polynomial.Chebyshev.U ℂ n).eval
          (3 * z * (z ^ 2 + 1) / (2 * (8 * z ^ 4) ^ (1 / 2 : ℂ))) := by
  have hw2 : base3W2 z z z (z ^ 2) ≠ 0 := by
    rw [base3W2_caseTwo]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)
  rw [eval_polyQ2, base3Q_succ_complex hw2 n, base3W1_caseTwo, base3W2_caseTwo]

/-- Explicit Chebyshev `U_n` formula for `polyQ2 ℂ (n + 1)` at `z ≠ 0`:
`Q_{n+1}^{(2)}(z) = (2√2 z²)ⁿ U_n((3/(4√2))(z + z⁻¹))`. -/
theorem eval_polyQ2_succ_eq_chebyshevU {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    (polyQ2 ℂ (n + 1)).eval z =
      ((2 * (Real.sqrt 2 : ℂ) * z ^ 2) ^ n) *
        (Polynomial.Chebyshev.U ℂ n).eval
          (((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (z + z⁻¹)) := by
  let s : ℂ := 2 * (Real.sqrt 2 : ℂ) * z ^ 2
  have hr2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs0 : s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hr2_pos.ne'))
      (pow_ne_zero 2 hz)
  have hr2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : s ^ 2 = base3W2 z z z (z ^ 2) := by
    rw [base3W2_caseTwo]
    dsimp [s]
    calc
      (2 * (Real.sqrt 2 : ℂ) * z ^ 2) ^ 2 = 4 * (Real.sqrt 2 : ℂ) ^ 2 * z ^ 4 := by ring
      _ = 8 * z ^ 4 := by rw [hr2_sq]; ring
  have harg : base3W1 z z z (z ^ 2) / (2 * s) =
      (((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (z + z⁻¹)) := by
    rw [base3W1_caseTwo]
    dsimp [s]
    push_cast
    field_simp [hz, hr2_pos.ne']
    ring
  rw [eval_polyQ2, base3Q_succ_eq_mul_chebyshevU z z z (z ^ 2) hs0 hs2 n, harg]

/-- Explicit Chebyshev `U_n` formula for `tildeQ2 ℂ (n + 1)` at `z ≠ 0`:
`\widetilde{Q}_{n+1}^{(2)}(z) = (2√2 z)ⁿ U_n((3/(4√2))(z + z⁻¹))`. -/
theorem eval_tildeQ2_succ_eq_chebyshevU {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    (tildeQ2 ℂ (n + 1)).eval z =
      ((2 * (Real.sqrt 2 : ℂ) * z) ^ n) *
        (Polynomial.Chebyshev.U ℂ n).eval
          (((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (z + z⁻¹)) := by
  apply mul_left_cancel₀ (pow_ne_zero n hz)
  rw [← eval_polyQ2_succ_eq_pow_mul_eval_tildeQ2, eval_polyQ2_succ_eq_chebyshevU hz n]
  ring

/-! ### Degree, trailing degree, palindromicity, and parity -/

/-- `tildeQ2 R (n + 1)` is reciprocal at formal degree `2 * n` over any commutative ring `R`. -/
theorem isReciprocalAt_tildeQ2_succ (R : Type*) [CommRing R] (n : ℕ) :
    (tildeQ2 R (n + 1)).IsReciprocalAt (2 * n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [tildeQ2_one, mul_zero]
    exact Polynomial.isReciprocalAt_one_zero
  | one =>
    rw [tildeQ2_add_two, tildeQ2_one, tildeQ2_zero, mul_one, mul_zero, sub_zero,
      ← Polynomial.C_ofNat]
    simpa using
      (Polynomial.isReciprocalAt_C_zero (3 : R)).mul Polynomial.isReciprocalAt_X_sq_add_one
  | more n ih0 ih1 =>
    rw [tildeQ2_add_two]
    have h1 : (3 * (Polynomial.X ^ 2 + 1 : R[X])).IsReciprocalAt 2 := by
      rw [← Polynomial.C_ofNat]
      simpa using (Polynomial.isReciprocalAt_C_zero (3 : R)).mul
        Polynomial.isReciprocalAt_X_sq_add_one
    have hterm1 :
        (3 * (Polynomial.X ^ 2 + 1) * tildeQ2 R (n + 2)).IsReciprocalAt (2 * (n + 2)) := by
      simpa [show 2 + 2 * (n + 1) = 2 * (n + 2) by omega] using h1.mul ih1
    have h2 : (8 * Polynomial.X ^ 2 : R[X]).IsReciprocalAt 4 := by
      rw [← Polynomial.C_ofNat]
      simpa using (Polynomial.isReciprocalAt_C_zero (8 : R)).mul
        (Polynomial.isReciprocalAt_X_pow_two_mul 2)
    have hterm2 : (8 * Polynomial.X ^ 2 * tildeQ2 R (n + 1)).IsReciprocalAt (2 * (n + 2)) := by
      simpa [show 4 + 2 * n = 2 * (n + 2) by omega] using h2.mul ih0
    exact hterm1.sub hterm2

/-- `polyQ2 R (n + 1)` is reciprocal at formal degree `4 * n` (palindromic with respect to its
lowest and highest degree `n` and `3 * n`) over any commutative ring `R`. -/
theorem isReciprocalAt_polyQ2_succ (R : Type*) [CommRing R] (n : ℕ) :
    (polyQ2 R (n + 1)).IsReciprocalAt (4 * n) := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2]
  simpa [show 2 * n + 2 * n = 4 * n by omega] using (isReciprocalAt_tildeQ2_succ R n).X_pow_mul n

/-- Constant coefficient `(tildeQ2 R (n + 1)).coeff 0 = 3 ^ n` over any commutative ring `R`. -/
theorem coeff_zero_tildeQ2_succ (R : Type*) [CommRing R] (n : ℕ) :
    (tildeQ2 R (n + 1)).coeff 0 = 3 ^ n := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [tildeQ2_add_two]
  | more n _ ih1 =>
    rw [tildeQ2_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, mul_one, mul_zero, zero_mul, sub_zero, ih1]
    ring

/-- Top formal coefficient `(tildeQ2 R (n + 1)).coeff (2 * n) = 3 ^ n`. -/
theorem coeff_two_mul_tildeQ2_succ (R : Type*) [CommRing R] (n : ℕ) :
    (tildeQ2 R (n + 1)).coeff (2 * n) = 3 ^ n := by
  rw [(isReciprocalAt_tildeQ2_succ R n).coeff_top_eq_coeff_zero, coeff_zero_tildeQ2_succ]

/-- Lowest nonzero coefficient `(polyQ2 R (n + 1)).coeff n = 3 ^ n`. -/
theorem coeff_polyQ2_succ_self (R : Type*) [CommRing R] (n : ℕ) :
    (polyQ2 R (n + 1)).coeff n = 3 ^ n := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, coeff_zero_tildeQ2_succ]

/-- Every coefficient of `polyQ2 R (n + 1)` below degree `n` vanishes. -/
theorem coeff_polyQ2_succ_of_lt (R : Type*) [CommRing R] (n : ℕ) {k : ℕ} (hk : k < n) :
    (polyQ2 R (n + 1)).coeff k = 0 := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hk)]

/-- Formal top coefficient `(polyQ2 R (n + 1)).coeff (3 * n) = 3 ^ n`. -/
theorem coeff_polyQ2_succ_three_mul (R : Type*) [CommRing R] (n : ℕ) :
    (polyQ2 R (n + 1)).coeff (3 * n) = 3 ^ n := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2, Polynomial.coeff_X_pow_mul',
    ite_eq_left (by omega : n ≤ 3 * n), show 3 * n - n = 2 * n by omega, coeff_two_mul_tildeQ2_succ]

/-- Degree upper bound `(polyQ2 R (n + 1)).natDegree ≤ 3 * n` over any commutative ring `R`. -/
theorem natDegree_polyQ2_succ_le (R : Type*) [CommRing R] (n : ℕ) :
    (polyQ2 R (n + 1)).natDegree ≤ 3 * n := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2]
  exact Polynomial.natDegree_mul_le.trans
    (add_le_add (Polynomial.natDegree_X_pow_le n) (isReciprocalAt_tildeQ2_succ R n).natDegree_le)
    |>.trans (by omega)

/-- Odd-degree coefficients of `tildeQ2 R (n + 1)` vanish over any commutative ring `R`. -/
theorem coeff_tildeQ2_succ_eq_zero_of_odd (R : Type*) [CommRing R] (n : ℕ) {k : ℕ}
    (hk : k % 2 = 1) : (tildeQ2 R (n + 1)).coeff k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [tildeQ2_one, Polynomial.coeff_one, ite_eq_right (by omega)]
  | one =>
    rw [tildeQ2_add_two, tildeQ2_one, tildeQ2_zero, mul_one, mul_zero, sub_zero,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
  | more n ih0 ih1 =>
    rw [tildeQ2_add_two, Polynomial.coeff_sub, mul_assoc, mul_assoc,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_ofNat_mul, add_mul, one_mul,
      Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    · split_ifs with h2
      · rw [ih1 (by omega), ih1 hk, ih0 (by omega), add_zero, mul_zero, mul_zero, sub_zero]
      · rw [ih1 hk, zero_add, mul_zero, mul_zero, sub_zero]

/-- Every nonzero term of `polyQ2 R (n + 1)` over any commutative ring `R` has degree congruent
to `n` modulo `2`. -/
theorem mod_two_eq_of_coeff_polyQ2_succ_ne_zero (R : Type*) [CommRing R] {n k : ℕ}
    (hk : (polyQ2 R (n + 1)).coeff k ≠ 0) : k % 2 = n % 2 := by
  by_cases hkn : k < n
  · exact absurd (coeff_polyQ2_succ_of_lt R n hkn) hk
  · rw [polyQ2_succ_eq_X_pow_mul_tildeQ2, Polynomial.coeff_X_pow_mul',
      ite_eq_left (not_lt.mp hkn)] at hk
    by_contra hmod
    have hodd : (k - n) % 2 = 1 := by omega
    exact hk (coeff_tildeQ2_succ_eq_zero_of_odd R n hodd)

section DomainCharZero

private lemma three_pow_ne_zero (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    (3 : R) ^ n ≠ 0 :=
  pow_ne_zero n (by norm_num)

/-- Over a characteristic-zero domain, `tildeQ2 R (n + 1)` is nonzero. -/
theorem tildeQ2_succ_ne_zero (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    tildeQ2 R (n + 1) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun p : R[X] ↦ p.coeff 0) h
  rw [coeff_zero_tildeQ2_succ, Polynomial.coeff_zero] at h0
  exact three_pow_ne_zero R n h0

/-- Over a characteristic-zero domain, `polyQ2 R (n + 1)` is nonzero. -/
theorem polyQ2_succ_ne_zero (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    polyQ2 R (n + 1) ≠ 0 := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2]
  exact mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero) (tildeQ2_succ_ne_zero R n)

/-- Over a characteristic-zero domain `R`, `tildeQ2 R (n + 1)` has degree `2 * n`. -/
theorem natDegree_tildeQ2_succ (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    (tildeQ2 R (n + 1)).natDegree = 2 * n :=
  le_antisymm (isReciprocalAt_tildeQ2_succ R n).natDegree_le
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [coeff_two_mul_tildeQ2_succ]; exact three_pow_ne_zero R n))

/-- Over a characteristic-zero domain `R`, `tildeQ2 R (n + 1)` has leading coefficient `3 ^ n`. -/
theorem leadingCoeff_tildeQ2_succ (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    (tildeQ2 R (n + 1)).leadingCoeff = 3 ^ n := by
  rw [Polynomial.leadingCoeff, natDegree_tildeQ2_succ, coeff_two_mul_tildeQ2_succ]

/-- Over a characteristic-zero domain `R`, `tildeQ2 R (n + 1)` is self-reciprocal
(`p.reverse = p`). -/
theorem isSelfReciprocal_tildeQ2_succ (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    (tildeQ2 R (n + 1)).IsSelfReciprocal :=
  (Polynomial.isReciprocalAt_iff_isSelfReciprocal (natDegree_tildeQ2_succ R n)).mp
    (isReciprocalAt_tildeQ2_succ R n)

/-- Over a characteristic-zero domain `R`, `polyQ2 R (n + 1)` has degree `3 * n`. -/
theorem natDegree_polyQ2_succ (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    (polyQ2 R (n + 1)).natDegree = 3 * n := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2,
    Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) (tildeQ2_succ_ne_zero R n),
    Polynomial.natDegree_X_pow, natDegree_tildeQ2_succ]
  omega

/-- Over a characteristic-zero domain `R`, `polyQ2 R (n + 1)` has trailing degree `n`. -/
theorem natTrailingDegree_polyQ2_succ (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    (n : ℕ) : (polyQ2 R (n + 1)).natTrailingDegree = n := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2,
    Polynomial.natTrailingDegree_mul (pow_ne_zero n Polynomial.X_ne_zero)
      (tildeQ2_succ_ne_zero R n),
    Polynomial.natTrailingDegree_X_pow,
    (isSelfReciprocal_tildeQ2_succ R n).natTrailingDegree_eq_zero, add_zero]

/-- Over a characteristic-zero domain `R`, `polyQ2 R (n + 1)` has leading coefficient `3 ^ n`. -/
theorem leadingCoeff_polyQ2_succ (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    (polyQ2 R (n + 1)).leadingCoeff = 3 ^ n := by
  rw [polyQ2_succ_eq_X_pow_mul_tildeQ2, Polynomial.leadingCoeff_mul,
    (Polynomial.monic_X_pow n).leadingCoeff, one_mul, leadingCoeff_tildeQ2_succ]

end DomainCharZero

/-! ### Combinatorial total-part enumerator -/

/-- For `1 ≤ n`, the `k`-th coefficient of `polyQ2 ℤ n` counts the restricted colored base-3
partitions of `(3^n - 3)/2` having `totalParts Λ = k`. -/
theorem coeff_polyQ2_eq_card {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyQ2 ℤ n).coeff k =
      #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | totalParts Λ = k} := by
  have hpoly : polyQ2 ℤ n =
      ∑ Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2), (Polynomial.X : ℤ[X]) ^ totalParts Λ := by
    rw [polyQ2_def, base3Q_eq_base3Seq_of_pos _ _ _ _ hn,
      base3Seq_eq_sum_restrictedBase3Partitions]
    refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
    have hres := mem_restrictedBase3Partitions.mp hΛ
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, totalParts_eq_of_isRestrictedBase3 hres]
  rw [hpoly, ← Polynomial.lcoeff_apply, map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

/-- Combinatorial polynomial expansion of `polyQ2 ℤ n` over `Finset.Icc (n - 1) (3 * n - 3)` for
`1 ≤ n`. -/
theorem polyQ2_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    polyQ2 ℤ n =
      ∑ k ∈ Finset.Icc (n - 1) (3 * n - 3),
        Polynomial.C
          (#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | totalParts Λ = k} : ℤ) *
          Polynomial.X ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, show 3 * (m + 1) - 3 = 3 * m by omega]
  ext k
  conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rw [coeff_polyQ2_eq_card (by omega) k]
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hlt | hgt
    · exact coeff_polyQ2_succ_of_lt ℤ m hlt
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_polyQ2_succ ℤ m).symm ▸ hgt)

/-- For `1 ≤ n`, every restricted colored base-3 partition of `(3^n - 3)/2` has total number of
parts between `n - 1` and `3 * n - 3`. -/
theorem totalParts_bounds_of_mem_restrictedBase3Partitions {n : ℕ} (hn : 1 ≤ n)
    {Λ : ColoredPartition base3ColorMult ((3 ^ n - 3) / 2)}
    (hΛ : Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2)) :
    n - 1 ≤ totalParts Λ ∧ totalParts Λ ≤ 3 * n - 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpos : 0 < #{Λ' ∈ restrictedBase3Partitions ((3 ^ (m + 1) - 3) / 2) |
      totalParts Λ' = totalParts Λ} :=
    Finset.card_pos.mpr ⟨Λ, Finset.mem_filter.mpr ⟨hΛ, rfl⟩⟩
  have hne : (polyQ2 ℤ (m + 1)).coeff (totalParts Λ) ≠ 0 := by
    rw [coeff_polyQ2_eq_card (by omega)]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hlo : m ≤ totalParts Λ := by
    by_contra hlt
    exact hne (coeff_polyQ2_succ_of_lt ℤ m (not_le.mp hlt))
  have hhi : totalParts Λ ≤ 3 * m := by
    by_contra hgt
    exact hne (Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_polyQ2_succ ℤ m).symm ▸ (not_le.mp hgt)))
  exact ⟨by omega, by omega⟩

/-- For `1 ≤ n`, the total number of parts of any restricted colored base-3 partition of
`(3^n - 3)/2` has opposite parity from `n`. -/
theorem totalParts_mod_two_ne_of_mem_restrictedBase3Partitions {n : ℕ} (hn : 1 ≤ n)
    {Λ : ColoredPartition base3ColorMult ((3 ^ n - 3) / 2)}
    (hΛ : Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2)) :
    totalParts Λ % 2 ≠ n % 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpos : 0 < #{Λ' ∈ restrictedBase3Partitions ((3 ^ (m + 1) - 3) / 2) |
      totalParts Λ' = totalParts Λ} :=
    Finset.card_pos.mpr ⟨Λ, Finset.mem_filter.mpr ⟨hΛ, rfl⟩⟩
  have hne : (polyQ2 ℤ (m + 1)).coeff (totalParts Λ) ≠ 0 := by
    rw [coeff_polyQ2_eq_card (by omega)]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hmod := mod_two_eq_of_coeff_polyQ2_succ_ne_zero ℤ hne
  omega

/-- Palindromic symmetry of total-part counts for `1 ≤ n` across the full range
`0 ≤ j ≤ 2 * (n - 1)`. -/
theorem card_restrictedBase3Partitions_totalParts_symm {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j ≤ 2 * (n - 1)) :
    #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | totalParts Λ = n - 1 + j} =
      #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | totalParts Λ = 3 * n - 3 - j} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrec := (isReciprocalAt_polyQ2_succ ℤ m).coeff_sub (k := m + j) (by omega)
  have h1 : m + 1 - 1 + j = m + j := by omega
  have h2 : 3 * (m + 1) - 3 - j = 4 * m - (m + j) := by omega
  rw [h1, h2]
  exact Nat.cast_injective (R := ℤ) (by
    rw [← coeff_polyQ2_eq_card (by omega), ← coeff_polyQ2_eq_card (by omega), hrec])

/-- For `1 ≤ n` and `0 ≤ j ≤ (n - 1) / 2`, there are as many restricted colored base-3 partitions
of `(3^n - 3)/2` with `n - 1 + j` parts as with `3 * n - 3 - j` parts. -/
theorem card_restrictedBase3Partitions_totalParts_symm_half {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j ≤ (n - 1) / 2) :
    #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | totalParts Λ = n - 1 + j} =
      #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | totalParts Λ = 3 * n - 3 - j} :=
  card_restrictedBase3Partitions_totalParts_symm hn (hj.trans (by omega))

/-- For `1 ≤ n`, there are `3 ^ (n - 1)` restricted colored base-3 partitions of `(3^n - 3)/2`
with `n - 1` parts. -/
theorem card_restrictedBase3Partitions_totalParts_min {n : ℕ} (hn : 1 ≤ n) :
    #{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | totalParts Λ = n - 1} = 3 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  exact Nat.cast_injective (R := ℤ) (by
    rw [← coeff_polyQ2_eq_card (by omega), coeff_polyQ2_succ_self]; norm_cast)

/-- There are `3` restricted colored base-3 partitions of `3` with `1` part and `3` with `3`
parts. -/
theorem example5_n2 :
    #{Λ ∈ restrictedBase3Partitions 3 | totalParts Λ = 1} = 3 ∧
      #{Λ ∈ restrictedBase3Partitions 3 | totalParts Λ = 3} = 3 := by
  have h1 := coeff_polyQ2_eq_card (n := 2) (by decide) 1
  have h3 := coeff_polyQ2_eq_card (n := 2) (by decide) 3
  rw [show (3 ^ 2 - 3) / 2 = 3 by decide, polyQ2_two] at h1 h3
  have hc1 : (3 * Polynomial.X ^ 3 + 3 * Polynomial.X : ℤ[X]).coeff 1 = 3 := by
    simp [Polynomial.coeff_X]
  have hc3 : (3 * Polynomial.X ^ 3 + 3 * Polynomial.X : ℤ[X]).coeff 3 = 3 := by
    simp [Polynomial.coeff_X]
  exact ⟨by exact_mod_cast h1.symm.trans hc1, by exact_mod_cast h3.symm.trans hc3⟩

/-- There are `9` restricted colored base-3 partitions of `12` with `2` parts, `10` with `4`
parts, and `9` with `6` parts. -/
theorem example5_n3 :
    #{Λ ∈ restrictedBase3Partitions 12 | totalParts Λ = 2} = 9 ∧
      #{Λ ∈ restrictedBase3Partitions 12 | totalParts Λ = 4} = 10 ∧
      #{Λ ∈ restrictedBase3Partitions 12 | totalParts Λ = 6} = 9 := by
  have h2 := coeff_polyQ2_eq_card (n := 3) (by decide) 2
  have h4 := coeff_polyQ2_eq_card (n := 3) (by decide) 4
  have h6 := coeff_polyQ2_eq_card (n := 3) (by decide) 6
  rw [show (3 ^ 3 - 3) / 2 = 12 by decide, polyQ2_three] at h2 h4 h6
  have hc2 : (9 * Polynomial.X ^ 6 + 10 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 2 : ℤ[X]).coeff 2 =
      9 := by
    simp [Polynomial.coeff_X_pow]
  have hc4 : (9 * Polynomial.X ^ 6 + 10 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 2 : ℤ[X]).coeff 4 =
      10 := by
    simp [Polynomial.coeff_X_pow]
  have hc6 : (9 * Polynomial.X ^ 6 + 10 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 2 : ℤ[X]).coeff 6 =
      9 := by
    simp [Polynomial.coeff_X_pow]
  exact ⟨by exact_mod_cast h2.symm.trans hc2, by exact_mod_cast h4.symm.trans hc4,
    by exact_mod_cast h6.symm.trans hc6⟩

/-! ### Explicit zeros and unit-circle arc localization -/

/-- Complex roots of the Chebyshev polynomial of the second kind:
`(U ℂ n).IsRoot w` if and only if `w = cos ((k + 1)π / (n + 1))` for some `k < n`. -/
theorem isRoot_chebyshevU_complex_iff (n : ℕ) (w : ℂ) :
    (Polynomial.Chebyshev.U ℂ n).IsRoot w ↔
      ∃ k < n, w = ((Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ)) : ℝ) : ℂ) := by
  have hne : Polynomial.Chebyshev.U ℂ (n : ℤ) ≠ 0 :=
    Polynomial.Chebyshev.U_ne_zero ℂ n (by omega)
  have hmap : (Polynomial.Chebyshev.U ℝ (n : ℤ)).map Complex.ofRealHom =
      Polynomial.Chebyshev.U ℂ (n : ℤ) :=
    Polynomial.Chebyshev.map_U Complex.ofRealHom n
  have hcard : (Polynomial.Chebyshev.U ℝ (n : ℤ)).roots.card =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).natDegree := by
    rw [Polynomial.Chebyshev.roots_U_real n]
    change ((Finset.range n).image _).card = _
    rw [Finset.card_image_of_injOn
        ((Finset.range n).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_U_real_nodup n)),
      Finset.card_range, Polynomial.Chebyshev.natDegree_U_natCast]
  have hroots : (Polynomial.Chebyshev.U ℂ (n : ℤ)).roots =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).roots.map Complex.ofRealHom := by
    rw [← hmap]
    exact (Polynomial.roots_map_of_injective_of_card_eq_natDegree
      Complex.ofReal_injective hcard).symm
  rw [← Polynomial.mem_roots hne, hroots, Multiset.mem_map, Polynomial.Chebyshev.roots_U_real n]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Finset.mem_val, Finset.mem_image] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    exact ⟨k, Finset.mem_range.mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ)), ?_, rfl⟩
    rw [Finset.mem_val, Finset.mem_image]
    exact ⟨k, Finset.mem_range.mpr hk, rfl⟩

private lemma abs_cos_succ_mul_pi_div_lt_one {n k : ℕ} (hk : k < n) :
    |Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))| < 1 := by
  have hpos : 0 < (k + 1 : ℝ) * Real.pi / (n + 1 : ℝ) := by positivity
  have hlt_pi : (k + 1 : ℝ) * Real.pi / (n + 1 : ℝ) < Real.pi := by
    have hkn : (k : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    nlinarith [Real.pi_pos]
  have h1 : Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ)) < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_nonneg⟩)
      (Set.mem_Icc.mpr ⟨hpos.le, hlt_pi.le⟩) hpos
    rwa [Real.cos_zero] at hlt
  have h2 : -1 < Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ)) := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hpos.le, hlt_pi.le⟩)
      (Set.mem_Icc.mpr ⟨Real.pi_nonneg, le_rfl⟩) hlt_pi
    rwa [Real.cos_pi] at hlt
  exact abs_lt.mpr ⟨h2, h1⟩

private lemma sq_lt_one_of_abs_lt_one {v : ℝ} (hv : |v| < 1) : v ^ 2 < 1 := by
  rcases abs_lt.mp hv with ⟨h1, h2⟩
  nlinarith

private lemma complex_inv_quad_iff {v : ℝ} (hv : v ^ 2 < 1) {z : ℂ} (hz : z ≠ 0) :
    (((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (z + z⁻¹) = (v : ℂ)) ↔
      z = ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ) ∨
        z = ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ) := by
  set x : ℝ := 2 * Real.sqrt 2 / 3 * v
  set y : ℝ := Real.sqrt (1 - 8 / 9 * v ^ 2)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hy2 : y ^ 2 = 1 - 8 / 9 * v ^ 2 := Real.sq_sqrt (by linarith)
  have hx2y2 : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x]
    rw [hy2]
    calc
      (2 * Real.sqrt 2 / 3 * v) ^ 2 + (1 - 8 / 9 * v ^ 2) =
          4 * (Real.sqrt 2 ^ 2) / 9 * v ^ 2 + (1 - 8 / 9 * v ^ 2) := by ring
      _ = 1 := by rw [hr2]; ring
  have hc_ne : ((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'))
  have hfac :
      ((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (z + z⁻¹) - (v : ℂ) =
        (((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * z⁻¹) *
          ((z - ((x : ℂ) + Complex.I * (y : ℂ))) * (z - ((x : ℂ) - Complex.I * (y : ℂ)))) := by
    have hx_id : 2 * ((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (x : ℂ) = (v : ℂ) := by
      norm_cast
      dsimp [x]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq]
      ring
    have hxy_c : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hx2y2
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have hzz' : z⁻¹ * z ^ 2 = z := by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    calc
      ((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (z + z⁻¹) - (v : ℂ) =
          ((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (z⁻¹ * z ^ 2 + z⁻¹) -
            2 * ((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (x : ℂ) * (z * z⁻¹) := by
        rw [hx_id, hzz, mul_one, hzz']
      _ = (((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * z⁻¹) *
            (z ^ 2 - 2 * (x : ℂ) * z + ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) := by
        rw [hxy_c]; ring
      _ = (((3 / (4 * Real.sqrt 2) : ℝ) : ℂ) * z⁻¹) *
            ((z - ((x : ℂ) + Complex.I * (y : ℂ))) * (z - ((x : ℂ) - Complex.I * (y : ℂ)))) := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        ring_nf; rw [hI]; ring
  rw [← sub_eq_zero, hfac, mul_eq_zero, or_iff_right (mul_ne_zero hc_ne (inv_ne_zero hz)),
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For `n : ℕ` and nonzero `z : ℂ`, `z` is a root of `polyQ2 ℂ (n + 1)` if and only if
`z = (2√2/3)v ± i√(1 - (8/9)v²)` for `v = cos ((k + 1)π / (n + 1))` with `k < n`. -/
theorem isRoot_polyQ2_succ_iff_of_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (polyQ2 ℂ (n + 1)).IsRoot z ↔
      ∃ k < n,
        let v := Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))
        z = ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ) ∨
          z = ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) -
            Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ) := by
  have hr2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpre : (2 * (Real.sqrt 2 : ℂ) * z ^ 2) ^ n ≠ 0 :=
    pow_ne_zero n
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hr2_pos.ne'))
        (pow_ne_zero 2 hz))
  rw [Polynomial.IsRoot.def, eval_polyQ2_succ_eq_chebyshevU hz n, mul_eq_zero,
    or_iff_right hpre, ← Polynomial.IsRoot.def, isRoot_chebyshevU_complex_iff]
  constructor
  · rintro ⟨k, hk, hcos⟩
    refine ⟨k, hk, ?_⟩
    have hv : (Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))) ^ 2 < 1 :=
      sq_lt_one_of_abs_lt_one (abs_cos_succ_mul_pi_div_lt_one hk)
    exact (complex_inv_quad_iff hv hz).mp hcos
  · rintro ⟨k, hk, hz_eq⟩
    refine ⟨k, hk, ?_⟩
    have hv : (Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))) ^ 2 < 1 :=
      sq_lt_one_of_abs_lt_one (abs_cos_succ_mul_pi_div_lt_one hk)
    exact (complex_inv_quad_iff hv hz).mpr hz_eq

/-- Explicit characterization of all complex roots of `tildeQ2 ℂ (n + 1)` without a `z ≠ 0`
guard (since `(tildeQ2 ℂ (n + 1)).eval 0 = 3^n ≠ 0`). -/
theorem isRoot_tildeQ2_succ_iff (n : ℕ) (z : ℂ) :
    (tildeQ2 ℂ (n + 1)).IsRoot z ↔
      ∃ k < n,
        let v := Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))
        z = ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ) ∨
          z = ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) -
            Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : ¬ (tildeQ2 ℂ (n + 1)).IsRoot 0 := by
      rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_tildeQ2_succ]
      exact pow_ne_zero n (by norm_num)
    refine ⟨fun h ↦ absurd h h0, fun ⟨k, hk, hk_eq⟩ ↦ ?_⟩
    set v := Real.cos ((k + 1 : ℝ) * Real.pi / (n + 1 : ℝ))
    have hv : v ^ 2 < 1 := sq_lt_one_of_abs_lt_one (abs_cos_succ_mul_pi_div_lt_one hk)
    have him : 0 < Real.sqrt (1 - 8 / 9 * v ^ 2) := Real.sqrt_pos.mpr (by linarith)
    rcases hk_eq with hpos | hneg
    · have hc := congr_arg Complex.im hpos
      simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at hc
      linarith
    · have hc := congr_arg Complex.im hneg
      simp only [Complex.zero_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_sub] at hc
      linarith
  · have hq : (tildeQ2 ℂ (n + 1)).IsRoot z ↔ (polyQ2 ℂ (n + 1)).IsRoot z := by
      rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, eval_polyQ2_succ_eq_pow_mul_eval_tildeQ2,
        mul_eq_zero, or_iff_right (pow_ne_zero n hz)]
    exact hq.trans (isRoot_polyQ2_succ_iff_of_ne_zero n hz)

/-- For every `n ≥ 2`, `0` is a complex root of `polyQ2 ℂ n` satisfying `‖(0 : ℂ)‖ ≠ 1` and
`¬ (1 / 3 < |(0 : ℂ).im|)`. -/
theorem isRoot_polyQ2_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (polyQ2 ℂ n).IsRoot 0 ∧ ‖(0 : ℂ)‖ ≠ 1 ∧ ¬ ((1 / 3 : ℝ) < |(0 : ℂ).im|) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [Polynomial.IsRoot.def, show m + 2 = (m + 1) + 1 by omega,
    eval_polyQ2_succ_eq_pow_mul_eval_tildeQ2, zero_pow (Nat.succ_ne_zero m), zero_mul]

/-- Concrete `n = 2` witness: `0` is a root of `polyQ2 ℂ 2` with `‖(0 : ℂ)‖ ≠ 1` and
`¬ (1 / 3 < |(0 : ℂ).im|)`. -/
theorem isRoot_polyQ2_two_zero :
    (polyQ2 ℂ 2).IsRoot 0 ∧ ‖(0 : ℂ)‖ ≠ 1 ∧ ¬ ((1 / 3 : ℝ) < |(0 : ℂ).im|) :=
  isRoot_polyQ2_zero_of_two_le le_rfl

/-- Not every root of `polyQ2 ℂ n` (`n ≥ 2`) lies on the unit circle with `|Im(z)| > 1 / 3`. -/
theorem not_literal_prop_5_3 :
    ¬ (∀ n ≥ 2, ∀ z : ℂ, (polyQ2 ℂ n).IsRoot z → ‖z‖ = 1 ∧ (1 / 3 : ℝ) < |z.im|) := by
  intro h
  obtain ⟨hr, hnorm, _⟩ := isRoot_polyQ2_two_zero
  exact hnorm (h 2 le_rfl 0 hr).1

private lemma norm_eq_one_and_im_gt_of_cos_root {v : ℝ} (hv : v ^ 2 < 1) {z : ℂ}
    (hz : z = ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ) ∨
      z = ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ)) :
    ‖z‖ = 1 ∧ (1 / 3 : ℝ) < |z.im| := by
  set x : ℝ := 2 * Real.sqrt 2 / 3 * v
  set y : ℝ := Real.sqrt (1 - 8 / 9 * v ^ 2)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hy2 : y ^ 2 = 1 - 8 / 9 * v ^ 2 := Real.sq_sqrt (by linarith)
  have hx2y2 : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x]
    rw [hy2]
    calc
      (2 * Real.sqrt 2 / 3 * v) ^ 2 + (1 - 8 / 9 * v ^ 2) =
          4 * (Real.sqrt 2 ^ 2) / 9 * v ^ 2 + (1 - 8 / 9 * v ^ 2) := by ring
      _ = 1 := by rw [hr2]; ring
  have hy_gt : (1 / 3 : ℝ) < y :=
    Real.lt_sqrt_of_sq_lt (by nlinarith : (1 / 3 : ℝ) ^ 2 < 1 - 8 / 9 * v ^ 2)
  rcases hz with rfl | rfl
  · have hre : ((x : ℂ) + Complex.I * (y : ℂ)).re = x := by simp
    have him : ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
    have hnsq : Complex.normSq ((x : ℂ) + Complex.I * (y : ℂ)) = 1 := by
      rw [Complex.normSq_apply, hre, him]
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_def, hnsq, Real.sqrt_one]
    · rw [him, abs_of_pos hy_pos]
      exact hy_gt
  · have hre : ((x : ℂ) - Complex.I * (y : ℂ)).re = x := by simp
    have him : ((x : ℂ) - Complex.I * (y : ℂ)).im = -y := by simp
    have hnsq : Complex.normSq ((x : ℂ) - Complex.I * (y : ℂ)) = 1 := by
      rw [Complex.normSq_apply, hre, him]
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_def, hnsq, Real.sqrt_one]
    · rw [him, abs_neg, abs_of_pos hy_pos]
      exact hy_gt

/-- For every `n ≥ 2`, every nonzero complex root `z` of `polyQ2 ℂ n` lies on the unit circle
with `|Im(z)| > 1 / 3`. -/
theorem norm_eq_one_and_im_gt_of_isRoot_polyQ2 {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz0 : z ≠ 0)
    (hz : (polyQ2 ℂ n).IsRoot z) : ‖z‖ = 1 ∧ (1 / 3 : ℝ) < |z.im| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by omega] at hz
  obtain ⟨k, hk, hz_eq⟩ := (isRoot_polyQ2_succ_iff_of_ne_zero (m + 1) hz0).mp hz
  exact norm_eq_one_and_im_gt_of_cos_root
    (sq_lt_one_of_abs_lt_one (abs_cos_succ_mul_pi_div_lt_one hk)) hz_eq

/-- Every complex root `z` of the stripped polynomial `tildeQ2 ℂ (n + 1)` lies on the unit circle
with `|Im(z)| > 1 / 3`. -/
theorem norm_eq_one_and_im_gt_of_isRoot_tildeQ2 (n : ℕ) {z : ℂ}
    (hz : (tildeQ2 ℂ (n + 1)).IsRoot z) : ‖z‖ = 1 ∧ (1 / 3 : ℝ) < |z.im| := by
  obtain ⟨k, hk, hz_eq⟩ := (isRoot_tildeQ2_succ_iff n z).mp hz
  exact norm_eq_one_and_im_gt_of_cos_root
    (sq_lt_one_of_abs_lt_one (abs_cos_succ_mul_pi_div_lt_one hk)) hz_eq

/-- Non-vacuity witness: `I` is a nonzero root of `polyQ2 ℂ 2` on the unit circle with
`|Im(I)| > 1 / 3`. -/
theorem isRoot_polyQ2_two_I :
    (polyQ2 ℂ 2).IsRoot Complex.I ∧ Complex.I ≠ 0 ∧ ‖Complex.I‖ = 1 ∧
      (1 / 3 : ℝ) < |Complex.I.im| := by
  refine ⟨?_, Complex.I_ne_zero, by simp, by norm_num⟩
  rw [Polynomial.IsRoot.def, polyQ2_two]
  simp

/-- Non-vacuity witness for every `n ≥ 2`: `polyQ2 ℂ n` possesses at least one nonzero root. -/
theorem exists_ne_zero_isRoot_polyQ2 {n : ℕ} (hn : 2 ≤ n) :
    ∃ z : ℂ, z ≠ 0 ∧ (polyQ2 ℂ n).IsRoot z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let v := Real.cos (((0 : ℕ) + 1 : ℝ) * Real.pi / ((m + 1 : ℕ) + 1 : ℝ))
  let z : ℂ := ((2 * Real.sqrt 2 / 3 * v : ℝ) : ℂ) +
    Complex.I * ((Real.sqrt (1 - 8 / 9 * v ^ 2) : ℝ) : ℂ)
  have hv : v ^ 2 < 1 :=
    sq_lt_one_of_abs_lt_one (abs_cos_succ_mul_pi_div_lt_one (Nat.zero_lt_succ m))
  have hnorm : ‖z‖ = 1 := (norm_eq_one_and_im_gt_of_cos_root hv (Or.inl rfl)).1
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨z, hz0, ?_⟩
  rw [show m + 2 = (m + 1) + 1 by omega, isRoot_polyQ2_succ_iff_of_ne_zero (m + 1) hz0]
  refine ⟨0, Nat.zero_lt_succ m, Or.inl ?_⟩
  norm_num [v, z]

/-! ### Divisibility sequence property -/

/-- `(polyQ2 R n)_{n ≥ 0}` is a divisibility sequence in `R[X]`: if `m ∣ n`, then
`polyQ2 R m ∣ polyQ2 R n`. -/
theorem polyQ2_dvd_of_dvd (R : Type*) [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyQ2 R m ∣ polyQ2 R n := by
  rw [polyQ2_def, polyQ2_def]
  exact base3Q_dvd_of_dvd Polynomial.X Polynomial.X Polynomial.X (Polynomial.X ^ 2) h

/-- Divisibility sequence property for `tildeQ2`: if `m ∣ n`, then `tildeQ2 R m ∣ tildeQ2 R n`. -/
theorem tildeQ2_dvd_of_dvd (R : Type*) [CommRing R] {m n : ℕ} (h : m ∣ n) :
    tildeQ2 R m ∣ tildeQ2 R n := by
  obtain ⟨k, rfl⟩ := h
  rw [tildeQ2_def, tildeQ2_def]
  exact LinearRecurrence.lucasU_dvd_lucasU_mul
    (3 * (Polynomial.X ^ 2 + 1)) (8 * Polynomial.X ^ 2) m k

/-- Non-tautology witness for `polyQ2_dvd_of_dvd`: `polyQ2 ℤ 2` does not divide `polyQ2 ℤ 3`. -/
theorem not_polyQ2_two_dvd_three : ¬ (polyQ2 ℤ 2 ∣ polyQ2 ℤ 3) := by
  intro ⟨q, hq⟩
  have hev := congr_arg (Polynomial.eval Complex.I ∘ Polynomial.map (Int.castRingHom ℂ)) hq
  simp only [Function.comp_apply, Polynomial.map_mul, map_polyQ2, Polynomial.eval_mul] at hev
  have h2 : (polyQ2 ℂ 2).eval Complex.I = 0 := by rw [polyQ2_two]; simp
  have h3 : (polyQ2 ℂ 3).eval Complex.I = -8 := by
    rw [polyQ2_three]
    simp [pow_succ]
    norm_num
  rw [h3, h2, zero_mul] at hev
  norm_num at hev

end Papers.arxiv_2509_03147
