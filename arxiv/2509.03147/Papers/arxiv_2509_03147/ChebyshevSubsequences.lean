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

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.NumberTheory.Prime.Mersenne.EuclidEuler
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2509_03147.ColoredBase3Partitions

/-!
# Chebyshev-Related Subsequences and Perfect Numbers

Formalization of Section 3 and Section 6.1 of Karl Dilcher and Larry Ericksen, *Colored base-3
partitions, sequences of polynomials, and perfect numbers* (`arXiv:2509.03147`,
`perfect7.tex`).

We define the subsequences `base3Q w x y z n` and `base3R w x y z n` (evaluating `base3Seq` at
`(3^n - 3)/2` for `n ≥ 1`, with `base3Q ... 0 = 0`, and at `(3^n - 1)/2`), together with the
recurrence parameters `base3W1`, `base3W2` and their integer multivariate polynomial forms
`base3QPoly`, `base3RPoly`, `base3W1Poly`, `base3W2Poly`. We establish the second-order linear
recurrences (Proposition 3.1), identify `base3Q` with `LinearRecurrence.lucasU` and `base3R` with
`LinearRecurrence.horadam`, deduce universal divisibility `m ∣ n → base3Q ... m ∣ base3Q ... n`,
specialize to `(1, 1, 1, 1)` to connect `restrictedBase3Count ((3^n - 3)/2)` to even perfect
numbers via Euclid–Euler (Corollaries 3.2 and 3.3), derive the rational generating functions
(Proposition 3.4), establish the Chebyshev polynomial identities of both kinds over fields and `ℂ`
(Proposition 3.5), and prove the coupled difference equations and telescoping sum expansions of
Section 6.1 (Proposition 6.1 and Corollary 6.2).

## Main declarations

- Subsequences & parameters: `base3W1`, `base3W2`, `base3W1Poly`, `base3W2Poly`, `map_base3W1`,
  `map_base3W2`, `base3W1_eq_eval_base3W1Poly`, `base3W2_eq_eval_base3W2Poly`, `base3Q`, `base3R`,
  `base3QPoly`, `base3RPoly`, `base3Q_eq_eval_base3QPoly`, `base3R_eq_eval_base3RPoly`,
  `map_base3Q`, `map_base3R`, `base3Q_succ_eq_base3Seq`, `base3Q_eq_base3Seq_of_pos`,
  `base3QPoly_succ_eq_base3Poly`, `base3RPoly_eq_base3Poly`.
- Recurrences, Lucas/Horadam bridges & divisibility: `base3Q_zero`, `base3Q_one`,
  `base3Q_add_two`, `base3Q_recurrence`, `base3R_zero`, `base3R_one`, `base3R_add_two`,
  `base3R_recurrence`, `base3Q_eq_lucasU`, `base3R_eq_horadam`, `base3Q_dvd_of_dvd`,
  `base3QPoly_dvd_of_dvd`.
- Specialization `(1, 1, 1, 1)` & perfect numbers: `base3W1_ones`, `base3W2_ones`,
  `base3Q_ones_add_two`, `base3Q_ones_recurrence`, `base3R_ones_add_two`, `base3R_ones_recurrence`,
  `two_mul_base3Q_ones`, `two_mul_base3R_ones`, `base3Q_ones_eq_nat`, `base3Q_ones_eq_two_pow_mul`,
  `base3Q_ones_eq_div`, `base3Q_ones_eq_zpow_mul`, `base3Q_ones_eq_pow_mul`, `base3R_ones_eq_nat`,
  `base3R_ones_eq_two_pow_mul`, `base3R_ones_eq_div`, `base3R_ones_eq_zpow_mul`,
  `base3R_ones_eq_pow_mul`, `restrictedBase3Count_three_pow_sub_three_div_two`,
  `perfect_restrictedBase3Count_of_prime`,
  `perfect_restrictedBase3Count_of_isMersennePrimeExponent`,
  `exists_restrictedBase3Count_eq_of_even_perfect`, `not_perfect_restrictedBase3Count_eleven`,
  `restrictedBase3Count_three_pow_sub_one_div_two`.
- Generating functions & Chebyshev bridges: `mul_mk_base3Q`, `mk_base3Q_eq_X_mul_inv`,
  `mul_mk_base3R`, `mk_base3R_eq_mul_inv`, `chebyshevU_genFun`, `chebyshevU_mk_eq_inv`,
  `chebyshevT_genFun`, `chebyshevT_mk_eq_mul_inv`, `chebyshev_numerator_identity`,
  `base3Q_succ_eq_mul_chebyshevU`, `base3R_eq_mul_chebyshevT_add`, `base3Q_succ_complex`,
  `base3R_complex`, `base3Q_succ_real`, `base3R_real`, `base3W2_one_zero_zero_zero`,
  `base3Q_one_zero_zero_zero_two`, `not_base3Q_one_zero_zero_zero_eq_chebyshevU`.
- Coupled identities & telescoping sums: `base3Q_succ`, `base3R_succ`,
  `mul_base3Q_eq_base3R_succ_sub`, `base3R_eq_base3Q_succ_sub`, `base3R_eq_sum_base3Q`,
  `base3Q_eq_sum_base3R`.

## Source correspondence

Anchored to `perfect7.tex` (Sections 3 and 6.1):
- `\eqref{3.1}`–`\eqref{3.3}`: `base3Q`, `base3R`, `base3W1`, `base3W2`.
- Proposition 3.1 (`\label{prop:3.1}`, `\eqref{3.4}`–`\eqref{3.6}`): `base3Q_zero`, `base3Q_one`,
  `base3Q_add_two`, `base3Q_recurrence`, `base3R_zero`, `base3R_one`, `base3R_add_two`,
  `base3R_recurrence`, `base3Q_eq_lucasU`, `base3R_eq_horadam`.
- Specialization `Z_0 = (1, 1, 1, 1)` (`\eqref{3.7}`–`\eqref{3.10}`): `base3Q_ones_recurrence`,
  `base3R_ones_recurrence`, `base3Q_ones_eq_nat`, `base3Q_ones_eq_two_pow_mul`,
  `base3Q_ones_eq_div`, `base3R_ones_eq_nat`, `base3R_ones_eq_two_pow_mul`, `base3R_ones_eq_div`.
- Corollary 3.2: `restrictedBase3Count_three_pow_sub_three_div_two`,
  `perfect_restrictedBase3Count_of_prime`, `exists_restrictedBase3Count_eq_of_even_perfect`.
- Corollary 3.3: `restrictedBase3Count_three_pow_sub_one_div_two`.
- Proposition 3.4 (`\label{prop:3.4}`, `\eqref{3.11}`–`\eqref{3.12}`): `mul_mk_base3Q`,
  `mk_base3Q_eq_X_mul_inv`, `mul_mk_base3R`, `mk_base3R_eq_mul_inv`.
- Proposition 3.5 (`\label{prop:3.5}`, `\eqref{3.13}`–`\eqref{3.16}`):
  `chebyshevU_genFun`, `chebyshevT_genFun`, `chebyshev_numerator_identity`,
  `base3Q_succ_eq_mul_chebyshevU`, `base3R_eq_mul_chebyshevT_add`, `base3Q_succ_complex`,
  `base3R_complex`.
- Proposition 6.1 (`\label{prop:6.1}`, `\eqref{6.1}`–`\eqref{6.2}`):
  `mul_base3Q_eq_base3R_succ_sub`, `base3R_eq_base3Q_succ_sub`.
- Corollary 6.2 (`\label{cor:6.2}`, `\eqref{6.3}`–`\eqref{6.4}`):
  `base3R_eq_sum_base3Q`, `base3Q_eq_sum_base3R`.
- Universal divisibility (`\label{cor:6.3}` generalized): `base3Q_dvd_of_dvd`,
  `base3QPoly_dvd_of_dvd`.

## Formalization notes

- In `\eqref{3.1}`, `Q_0(Z) = 0` corresponds to index `-1` while truncated subtraction in `ℕ`
  gives `(3^0 - 3) / 2 = 0`, so `base3Q` explicitly sets `n = 0` to `0`. Likewise, over `ℕ`,
  `base3R_ones_eq_two_pow_mul` carries `1 ≤ n` (while `base3R_ones_eq_nat` and
  `base3R_ones_eq_zpow_mul` hold for all `n : ℕ`).
- In Proposition 3.5 (`\eqref{3.14}`–`\eqref{3.15}`), dividing by `2 * W_2(Z)^(1/2)` requires
  `W_2(Z) ≠ 0` (`base3W2_one_zero_zero_zero`, `not_base3Q_one_zero_zero_zero_eq_chebyshevU`).
- In `\eqref{3.12}`, the printed left-hand side writes `R_n(z)` instead of `R_n(Z)`.
- Proposition 6.1 and Corollary 6.2 hold for `n = 0` and `N = 0` as well as `n, N ≥ 1`, so our
  statements are formulated for all `n, N : ℕ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_03147

open Combinatorics
open scoped BigOperators Finset PowerSeries

/-! ### Parameters `W₁`, `W₂` and subsequences `Qₙ`, `Rₙ` -/

/-- Recurrence coefficient `W₁(w, x, y, z) = wxy + wz + xz + w + x + y` over a commutative
semiring `R`. -/
def base3W1 {R : Type*} [CommSemiring R] (w x y z : R) : R :=
  w * x * y + w * z + x * z + w + x + y

/-- Definitional unfolding of `base3W1`. -/
theorem base3W1_def {R : Type*} [CommSemiring R] (w x y z : R) :
    base3W1 w x y z = w * x * y + w * z + x * z + w + x + y := rfl

/-- Semiring-homomorphism functoriality of `base3W1`. -/
@[simp] theorem map_base3W1 {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w x y z : R) :
    φ (base3W1 w x y z) = base3W1 (φ w) (φ x) (φ y) (φ z) := by
  simp only [base3W1_def, map_add, map_mul]

/-- Four-variable integer polynomial `W₁(Z) ∈ ℤ[w, x, y, z]`. -/
noncomputable def base3W1Poly : MvPolynomial (Fin 4) ℤ :=
  base3W1 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Definitional unfolding of `base3W1Poly`. -/
theorem base3W1Poly_def :
    base3W1Poly =
      base3W1 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) := rfl

/-- Evaluating `base3W1Poly` at `(w, x, y, z)` in any commutative ring `R` yields
`base3W1 w x y z`. -/
theorem base3W1_eq_eval_base3W1Poly {R : Type*} [CommRing R] (w x y z : R) :
    base3W1 w x y z = MvPolynomial.aeval ![w, x, y, z] base3W1Poly := by
  rw [base3W1Poly_def, ← AlgHom.coe_toRingHom, map_base3W1]; simp

/-- Recurrence coefficient `W₂(w, x, y, z) = w²xy + w²z + wx²y + wxy² + wxz + wyz + x²z + xyz`
over a commutative semiring `R`. -/
def base3W2 {R : Type*} [CommSemiring R] (w x y z : R) : R :=
  w ^ 2 * x * y + w ^ 2 * z + w * x ^ 2 * y + w * x * y ^ 2 + w * x * z + w * y * z +
    x ^ 2 * z + x * y * z

/-- Definitional unfolding of `base3W2`. -/
theorem base3W2_def {R : Type*} [CommSemiring R] (w x y z : R) :
    base3W2 w x y z =
      w ^ 2 * x * y + w ^ 2 * z + w * x ^ 2 * y + w * x * y ^ 2 + w * x * z + w * y * z +
        x ^ 2 * z + x * y * z := rfl

/-- Semiring-homomorphism functoriality of `base3W2`. -/
@[simp] theorem map_base3W2 {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w x y z : R) :
    φ (base3W2 w x y z) = base3W2 (φ w) (φ x) (φ y) (φ z) := by
  simp only [base3W2_def, map_add, map_mul, map_pow]

/-- Four-variable integer polynomial `W₂(Z) ∈ ℤ[w, x, y, z]`. -/
noncomputable def base3W2Poly : MvPolynomial (Fin 4) ℤ :=
  base3W2 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Definitional unfolding of `base3W2Poly`. -/
theorem base3W2Poly_def :
    base3W2Poly =
      base3W2 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) := rfl

/-- Evaluating `base3W2Poly` at `(w, x, y, z)` in any commutative ring `R` yields
`base3W2 w x y z`. -/
theorem base3W2_eq_eval_base3W2Poly {R : Type*} [CommRing R] (w x y z : R) :
    base3W2 w x y z = MvPolynomial.aeval ![w, x, y, z] base3W2Poly := by
  rw [base3W2Poly_def, ← AlgHom.coe_toRingHom, map_base3W2]; simp

/-- Subsequence `Q_n(w, x, y, z)` defined as `0` for `n = 0` and `base3Seq w x y z ((3^n - 3)/2)`
for `n ≥ 1`. -/
noncomputable def base3Q {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) : R :=
  if n = 0 then 0 else base3Seq w x y z ((3 ^ n - 3) / 2)

/-- Definitional unfolding of `base3Q`. -/
theorem base3Q_def {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3Q w x y z n = if n = 0 then 0 else base3Seq w x y z ((3 ^ n - 3) / 2) := rfl

/-- Semiring-homomorphism functoriality of `base3Q`. -/
@[simp] theorem map_base3Q {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w x y z : R) (n : ℕ) :
    φ (base3Q w x y z n) = base3Q (φ w) (φ x) (φ y) (φ z) n := by
  rw [base3Q_def, base3Q_def]
  split_ifs
  · exact map_zero φ
  · exact map_base3Seq φ w x y z ((3 ^ n - 3) / 2)

/-- Subsequence `Q_{n + 1}(w, x, y, z)` expressed directly via `base3Seq`. -/
theorem base3Q_succ_eq_base3Seq {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3Q w x y z (n + 1) = base3Seq w x y z ((3 ^ (n + 1) - 3) / 2) := by
  rw [base3Q_def, ite_eq_right (Nat.succ_ne_zero n)]

/-- For `1 ≤ n`, `base3Q w x y z n` equals `base3Seq w x y z ((3^n - 3)/2)`. -/
theorem base3Q_eq_base3Seq_of_pos {R : Type*} [CommSemiring R] (w x y z : R)
    {n : ℕ} (hn : 1 ≤ n) :
    base3Q w x y z n = base3Seq w x y z ((3 ^ n - 3) / 2) := by
  rw [base3Q_def, ite_eq_right (by omega)]

/-- Four-variable integer polynomial `Q_n(Z) ∈ ℤ[w, x, y, z]`. -/
noncomputable def base3QPoly (n : ℕ) : MvPolynomial (Fin 4) ℤ :=
  base3Q (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) n

/-- Definitional unfolding of `base3QPoly`. -/
theorem base3QPoly_def (n : ℕ) :
    base3QPoly n =
      base3Q (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) n := rfl

/-- Evaluating `base3QPoly n` at `(w, x, y, z)` in any commutative ring `R` yields
`base3Q w x y z n`. -/
theorem base3Q_eq_eval_base3QPoly {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3Q w x y z n = MvPolynomial.aeval ![w, x, y, z] (base3QPoly n) := by
  rw [base3QPoly_def, ← AlgHom.coe_toRingHom, map_base3Q]; simp

/-- Polynomial identity `base3QPoly (n + 1) = base3Poly ((3^(n + 1) - 3)/2)`. -/
theorem base3QPoly_succ_eq_base3Poly (n : ℕ) :
    base3QPoly (n + 1) = base3Poly ((3 ^ (n + 1) - 3) / 2) := by
  rw [base3QPoly_def, base3Q_succ_eq_base3Seq, base3Poly_def]

/-- Subsequence `R_n(w, x, y, z) = base3Seq w x y z ((3^n - 1)/2)` over a commutative semiring
`R`. -/
noncomputable def base3R {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) : R :=
  base3Seq w x y z ((3 ^ n - 1) / 2)

/-- Definitional unfolding of `base3R`. -/
theorem base3R_def {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3R w x y z n = base3Seq w x y z ((3 ^ n - 1) / 2) := rfl

/-- Semiring-homomorphism functoriality of `base3R`. -/
@[simp] theorem map_base3R {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w x y z : R) (n : ℕ) :
    φ (base3R w x y z n) = base3R (φ w) (φ x) (φ y) (φ z) n := by
  rw [base3R_def, base3R_def, map_base3Seq]

/-- Four-variable integer polynomial `R_n(Z) ∈ ℤ[w, x, y, z]`. -/
noncomputable def base3RPoly (n : ℕ) : MvPolynomial (Fin 4) ℤ :=
  base3R (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) n

/-- Definitional unfolding of `base3RPoly`. -/
theorem base3RPoly_def (n : ℕ) :
    base3RPoly n =
      base3R (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) n := rfl

/-- Evaluating `base3RPoly n` at `(w, x, y, z)` in any commutative ring `R` yields
`base3R w x y z n`. -/
theorem base3R_eq_eval_base3RPoly {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3R w x y z n = MvPolynomial.aeval ![w, x, y, z] (base3RPoly n) := by
  rw [base3RPoly_def, ← AlgHom.coe_toRingHom, map_base3R]; simp

/-- Polynomial identity `base3RPoly n = base3Poly ((3^n - 1)/2)`. -/
theorem base3RPoly_eq_base3Poly (n : ℕ) :
    base3RPoly n = base3Poly ((3 ^ n - 1) / 2) := by
  rw [base3RPoly_def, base3R_def, base3Poly_def]

/-! ### Index arithmetic, coupled one-step identities, and Proposition 3.1 -/

private lemma two_dvd_three_pow_sub_one (n : ℕ) : 2 ∣ 3 ^ n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have hp : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    exact ⟨3 * k + 1, by rw [pow_succ']; omega⟩

private lemma two_mul_three_pow_sub_one_div_two (n : ℕ) : 2 * ((3 ^ n - 1) / 2) = 3 ^ n - 1 :=
  Nat.mul_div_cancel' (two_dvd_three_pow_sub_one n)

private lemma three_pow_sub_one_div_two_succ (n : ℕ) :
    (3 ^ (n + 1) - 1) / 2 = 3 * ((3 ^ n - 1) / 2) + 1 := by
  have h1 := two_mul_three_pow_sub_one_div_two n
  have h2 := two_mul_three_pow_sub_one_div_two (n + 1)
  have hp : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  rw [pow_succ'] at h2; omega

private lemma three_pow_sub_three_div_two_succ (n : ℕ) :
    (3 ^ (n + 1) - 3) / 2 = 3 * ((3 ^ n - 1) / 2) := by
  have h1 := two_mul_three_pow_sub_one_div_two n
  have hp : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have h3 : 3 ^ (n + 1) - 3 = 2 * (3 * ((3 ^ n - 1) / 2)) := by rw [pow_succ']; omega
  rw [h3, Nat.mul_div_right _ (by decide)]

private lemma one_le_three_pow_sub_one_div_two {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (3 ^ n - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [three_pow_sub_one_div_two_succ]; omega

private lemma three_pow_sub_one_div_two_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (3 ^ n - 1) / 2 - 1 = (3 ^ n - 3) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [three_pow_sub_one_div_two_succ, three_pow_sub_three_div_two_succ]; omega

/-- Initial value `Q₀(w, x, y, z) = 0`. -/
@[simp] theorem base3Q_zero {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Q w x y z 0 = 0 := by
  rw [base3Q_def, ite_eq_left rfl]

/-- Initial value `Q₁(w, x, y, z) = 1`. -/
@[simp] theorem base3Q_one {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Q w x y z 1 = 1 := by
  rw [base3Q_succ_eq_base3Seq, show (3 ^ 1 - 3) / 2 = 0 by decide, base3Seq_zero]

/-- Initial value `R₀(w, x, y, z) = 1`. -/
@[simp] theorem base3R_zero {R : Type*} [CommSemiring R] (w x y z : R) :
    base3R w x y z 0 = 1 := by
  rw [base3R_def, show (3 ^ 0 - 1) / 2 = 0 by decide, base3Seq_zero]

/-- Initial value `R₁(w, x, y, z) = w + x + y`. -/
@[simp] theorem base3R_one {R : Type*} [CommSemiring R] (w x y z : R) :
    base3R w x y z 1 = w + x + y := by
  rw [base3R_def, show (3 ^ 1 - 1) / 2 = 1 by decide, base3Seq_one]

/-- One-step coupled identity `Q_{n + 1}(Z) = R_n(Z) + (wxy + wz + xz) * Q_n(Z)` over any
commutative semiring `R`. -/
theorem base3Q_succ {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3Q w x y z (n + 1) =
      base3R w x y z n + (w * x * y + w * z + x * z) * base3Q w x y z n := by
  cases n with
  | zero => rw [base3Q_one, base3R_zero, base3Q_zero, mul_zero, add_zero]
  | succ m =>
    rw [base3Q_succ_eq_base3Seq, three_pow_sub_three_div_two_succ,
      base3Seq_three_mul w x y z (one_le_three_pow_sub_one_div_two (Nat.succ_pos m)),
      ← base3R_def, three_pow_sub_one_div_two_sub_one (Nat.succ_pos m), ← base3Q_succ_eq_base3Seq]

/-- One-step coupled identity `R_{n + 1}(Z) = (w + x + y) * R_n(Z) + wxz * Q_n(Z)` over any
commutative semiring `R`. -/
theorem base3R_succ {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3R w x y z (n + 1) =
      (w + x + y) * base3R w x y z n + w * x * z * base3Q w x y z n := by
  cases n with
  | zero => rw [base3R_one, base3R_zero, base3Q_zero, mul_one, mul_zero, add_zero]
  | succ m =>
    rw [base3R_def, three_pow_sub_one_div_two_succ,
      base3Seq_three_mul_add_one w x y z (one_le_three_pow_sub_one_div_two (Nat.succ_pos m)),
      ← base3R_def, three_pow_sub_one_div_two_sub_one (Nat.succ_pos m), ← base3Q_succ_eq_base3Seq]

/-- Second-order linear recurrence `Q_{n + 2}(Z) = W₁(Z) * Q_{n + 1}(Z) - W₂(Z) * Q_n(Z)` over
any commutative ring `R`. -/
theorem base3Q_add_two {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3Q w x y z (n + 2) =
      base3W1 w x y z * base3Q w x y z (n + 1) - base3W2 w x y z * base3Q w x y z n := by
  rw [base3Q_succ w x y z (n + 1), base3R_succ, base3Q_succ w x y z n, base3W1_def, base3W2_def]
  ring

/-- Second-order linear recurrence for `base3Q` indexed at `n ≥ 2` over any commutative ring `R`. -/
theorem base3Q_recurrence {R : Type*} [CommRing R] (w x y z : R) {n : ℕ} (hn : 2 ≤ n) :
    base3Q w x y z n =
      base3W1 w x y z * base3Q w x y z (n - 1) - base3W2 w x y z * base3Q w x y z (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using base3Q_add_two w x y z k

/-- Second-order linear recurrence `R_{n + 2}(Z) = W₁(Z) * R_{n + 1}(Z) - W₂(Z) * R_n(Z)` over
any commutative ring `R`. -/
theorem base3R_add_two {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3R w x y z (n + 2) =
      base3W1 w x y z * base3R w x y z (n + 1) - base3W2 w x y z * base3R w x y z n := by
  rw [base3R_succ w x y z (n + 1), base3R_succ w x y z n, base3Q_succ w x y z n,
    base3W1_def, base3W2_def]
  ring

/-- Second-order linear recurrence for `base3R` indexed at `n ≥ 2` over any commutative ring `R`. -/
theorem base3R_recurrence {R : Type*} [CommRing R] (w x y z : R) {n : ℕ} (hn : 2 ≤ n) :
    base3R w x y z n =
      base3W1 w x y z * base3R w x y z (n - 1) - base3W2 w x y z * base3R w x y z (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using base3R_add_two w x y z k

/-- Identification of `base3Q` with the Lucas sequence of the first kind
`LinearRecurrence.lucasU (base3W1 w x y z) (base3W2 w x y z)` over any commutative ring `R`. -/
theorem base3Q_eq_lucasU {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3Q w x y z n = LinearRecurrence.lucasU (base3W1 w x y z) (base3W2 w x y z) n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [base3Q_zero, LinearRecurrence.lucasU_zero]
  | one => rw [base3Q_one, LinearRecurrence.lucasU_one]
  | more n ih0 ih1 =>
    rw [base3Q_add_two, LinearRecurrence.lucasU_add_two, ih0, ih1]

/-- Identification of `base3R` with the Horadam sequence
`LinearRecurrence.horadam 1 (w + x + y) (base3W1 w x y z) (-base3W2 w x y z)` over any
commutative ring `R`. -/
theorem base3R_eq_horadam {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3R w x y z n =
      LinearRecurrence.horadam 1 (w + x + y) (base3W1 w x y z) (-base3W2 w x y z) n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [base3R_zero, LinearRecurrence.horadam_zero]
  | one => rw [base3R_one, LinearRecurrence.horadam_one]
  | more n ih0 ih1 =>
    rw [base3R_add_two, LinearRecurrence.horadam_add_two, ih0, ih1]
    ring

/-- Universal divisibility property: if `m ∣ n`, then `base3Q w x y z m ∣ base3Q w x y z n` over
any commutative ring `R`. -/
theorem base3Q_dvd_of_dvd {R : Type*} [CommRing R] (w x y z : R) {m n : ℕ} (h : m ∣ n) :
    base3Q w x y z m ∣ base3Q w x y z n := by
  obtain ⟨k, rfl⟩ := h
  rw [base3Q_eq_lucasU, base3Q_eq_lucasU]
  exact LinearRecurrence.lucasU_dvd_lucasU_mul (base3W1 w x y z) (base3W2 w x y z) m k

/-- Divisibility sequence property in `ℤ[w, x, y, z]`: if `m ∣ n`, then
`base3QPoly m ∣ base3QPoly n`. -/
theorem base3QPoly_dvd_of_dvd {m n : ℕ} (h : m ∣ n) : base3QPoly m ∣ base3QPoly n := by
  rw [base3QPoly_def, base3QPoly_def]
  exact base3Q_dvd_of_dvd _ _ _ _ h

/-! ### Specialization `Z₀ = (1, 1, 1, 1)` and even perfect numbers -/

/-- Value `base3W1 1 1 1 1 = 6` in any commutative semiring `R`. -/
@[simp] theorem base3W1_ones {R : Type*} [CommSemiring R] : base3W1 (1 : R) 1 1 1 = 6 := by
  rw [base3W1_def]; norm_num

/-- Value `base3W2 1 1 1 1 = 8` in any commutative semiring `R`. -/
@[simp] theorem base3W2_ones {R : Type*} [CommSemiring R] : base3W2 (1 : R) 1 1 1 = 8 := by
  rw [base3W2_def]; norm_num

/-- Specialized recurrence `q_{n + 2} = 6 * q_{n + 1} - 8 * q_n` at `(1, 1, 1, 1)` over any
commutative ring `R`. -/
theorem base3Q_ones_add_two {R : Type*} [CommRing R] (n : ℕ) :
    base3Q (1 : R) 1 1 1 (n + 2) =
      6 * base3Q (1 : R) 1 1 1 (n + 1) - 8 * base3Q (1 : R) 1 1 1 n := by
  rw [base3Q_add_two, base3W1_ones, base3W2_ones]

/-- Specialized recurrence `q_n = 6 * q_{n - 1} - 8 * q_{n - 2}` for `2 ≤ n` at `(1, 1, 1, 1)`
over any commutative ring `R`. -/
theorem base3Q_ones_recurrence {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    base3Q (1 : R) 1 1 1 n =
      6 * base3Q (1 : R) 1 1 1 (n - 1) - 8 * base3Q (1 : R) 1 1 1 (n - 2) := by
  rw [base3Q_recurrence (1 : R) 1 1 1 hn, base3W1_ones, base3W2_ones]

/-- Specialized recurrence `r_{n + 2} = 6 * r_{n + 1} - 8 * r_n` at `(1, 1, 1, 1)` over any
commutative ring `R`. -/
theorem base3R_ones_add_two {R : Type*} [CommRing R] (n : ℕ) :
    base3R (1 : R) 1 1 1 (n + 2) =
      6 * base3R (1 : R) 1 1 1 (n + 1) - 8 * base3R (1 : R) 1 1 1 n := by
  rw [base3R_add_two, base3W1_ones, base3W2_ones]

/-- Specialized recurrence `r_n = 6 * r_{n - 1} - 8 * r_{n - 2}` for `2 ≤ n` at `(1, 1, 1, 1)`
over any commutative ring `R`. -/
theorem base3R_ones_recurrence {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    base3R (1 : R) 1 1 1 n =
      6 * base3R (1 : R) 1 1 1 (n - 1) - 8 * base3R (1 : R) 1 1 1 (n - 2) := by
  rw [base3R_recurrence (1 : R) 1 1 1 hn, base3W1_ones, base3W2_ones]

/-- Doubling formula `2 * q_n = 4 ^ n - 2 ^ n` over any commutative ring `R`. -/
theorem two_mul_base3Q_ones {R : Type*} [CommRing R] (n : ℕ) :
    2 * base3Q (1 : R) 1 1 1 n = 4 ^ n - 2 ^ n := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (4 : R) 2 n
  have h42 : (4 : R) - 2 = 2 := by norm_num
  have h4p2 : (4 : R) + 2 = base3W1 (1 : R) 1 1 1 := by simp; norm_num
  have h4m2 : (4 : R) * 2 = base3W2 (1 : R) 1 1 1 := by simp; norm_num
  rwa [h42, h4p2, h4m2, ← base3Q_eq_lucasU] at h

/-- Doubling formula `2 * r_n = 4 ^ n + 2 ^ n` over any commutative ring `R`. -/
theorem two_mul_base3R_ones {R : Type*} [CommRing R] (n : ℕ) :
    2 * base3R (1 : R) 1 1 1 n = 4 ^ n + 2 ^ n := by
  have h := LinearRecurrence.sub_mul_horadam_eq (1 : R) 3 4 2 n
  have h42 : (4 : R) - 2 = 2 := by norm_num
  have h4p2 : (4 : R) + 2 = base3W1 (1 : R) 1 1 1 := by simp; norm_num
  have h4m2 : -((4 : R) * 2) = -base3W2 (1 : R) 1 1 1 := by simp; norm_num
  have h111 : (1 : R) + 1 + 1 = 3 := by norm_num
  rw [h42, h4p2, h4m2, ← h111, ← base3R_eq_horadam] at h
  rw [h]
  ring

private lemma two_mul_base3Q_ones_nat (n : ℕ) :
    2 * base3Q (1 : ℕ) 1 1 1 n = 4 ^ n - 2 ^ n := by
  have hle : (2 : ℕ) ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
  have hcast : ((base3Q (1 : ℕ) 1 1 1 n : ℕ) : ℤ) = base3Q (1 : ℤ) 1 1 1 n := by
    simpa using map_base3Q (Nat.castRingHom ℤ) 1 1 1 1 n
  zify [hle]
  rw [hcast]
  exact two_mul_base3Q_ones n

private lemma two_mul_base3R_ones_nat (n : ℕ) :
    2 * base3R (1 : ℕ) 1 1 1 n = 4 ^ n + 2 ^ n := by
  have hcast : ((base3R (1 : ℕ) 1 1 1 n : ℕ) : ℤ) = base3R (1 : ℤ) 1 1 1 n := by
    simpa using map_base3R (Nat.castRingHom ℤ) 1 1 1 1 n
  zify
  rw [hcast]
  exact two_mul_base3R_ones n

/-- Closed form `base3Q (1 : ℕ) 1 1 1 n = (4 ^ n - 2 ^ n) / 2` over `ℕ`. -/
theorem base3Q_ones_eq_nat (n : ℕ) : base3Q (1 : ℕ) 1 1 1 n = (4 ^ n - 2 ^ n) / 2 := by
  rw [← two_mul_base3Q_ones_nat, Nat.mul_div_right _ (by decide)]

/-- Closed form `base3Q (1 : ℕ) 1 1 1 n = 2 ^ (n - 1) * (2 ^ n - 1)` for `1 ≤ n`. -/
theorem base3Q_ones_eq_two_pow_mul {n : ℕ} (hn : 1 ≤ n) :
    base3Q (1 : ℕ) 1 1 1 n = 2 ^ (n - 1) * (2 ^ n - 1) := by
  apply mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0)
  rw [two_mul_base3Q_ones_nat, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn,
    Nat.mul_sub_left_distrib, mul_one, ← mul_pow]
  norm_num

/-- Closed form `base3Q (1 : K) 1 1 1 n = (4 ^ n - 2 ^ n) / 2` over any field `K` of
characteristic `≠ 2`. -/
theorem base3Q_ones_eq_div {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    base3Q (1 : K) 1 1 1 n = (4 ^ n - 2 ^ n) / 2 := by
  rw [eq_div_iff (NeZero.ne 2), mul_comm, two_mul_base3Q_ones]

/-- Closed form `base3Q (1 : K) 1 1 1 n = 2 ^ ((n : ℤ) - 1) * (2 ^ n - 1)` over any field `K` of
characteristic `≠ 2`. -/
theorem base3Q_ones_eq_zpow_mul {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    base3Q (1 : K) 1 1 1 n = (2 : K) ^ ((n : ℤ) - 1) * (2 ^ n - 1) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [base3Q_ones_eq_div, show (4 : K) = 2 * 2 by norm_num, mul_pow]
  have hz : (2 : K) * (2 : K) ^ ((n : ℤ) - 1) = (2 : K) ^ (n : ℤ) := by
    rw [← zpow_one_add₀ h2]; congr 1; ring
  apply mul_left_cancel₀ h2
  rw [mul_div_cancel₀ _ h2, ← mul_assoc, hz, zpow_natCast]
  ring

/-- Closed form `base3Q (1 : K) 1 1 1 n = 2 ^ (n - 1) * (2 ^ n - 1)` for `1 ≤ n` over any
field `K` of characteristic `≠ 2`. -/
theorem base3Q_ones_eq_pow_mul {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (hn : 1 ≤ n) :
    base3Q (1 : K) 1 1 1 n = (2 : K) ^ (n - 1) * (2 ^ n - 1) := by
  rw [base3Q_ones_eq_zpow_mul, ← zpow_natCast (2 : K) (n - 1), Nat.cast_sub hn, Nat.cast_one]

/-- Closed form `base3R (1 : ℕ) 1 1 1 n = (4 ^ n + 2 ^ n) / 2` over `ℕ`. -/
theorem base3R_ones_eq_nat (n : ℕ) : base3R (1 : ℕ) 1 1 1 n = (4 ^ n + 2 ^ n) / 2 := by
  rw [← two_mul_base3R_ones_nat, Nat.mul_div_right _ (by decide)]

/-- Closed form `base3R (1 : ℕ) 1 1 1 n = 2 ^ (n - 1) * (2 ^ n + 1)` for `1 ≤ n`. -/
theorem base3R_ones_eq_two_pow_mul {n : ℕ} (hn : 1 ≤ n) :
    base3R (1 : ℕ) 1 1 1 n = 2 ^ (n - 1) * (2 ^ n + 1) := by
  apply mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0)
  rw [two_mul_base3R_ones_nat, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn,
    mul_add, mul_one, ← mul_pow]
  norm_num

/-- Closed form `base3R (1 : K) 1 1 1 n = (4 ^ n + 2 ^ n) / 2` over any field `K` of
characteristic `≠ 2`. -/
theorem base3R_ones_eq_div {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    base3R (1 : K) 1 1 1 n = (4 ^ n + 2 ^ n) / 2 := by
  rw [eq_div_iff (NeZero.ne 2), mul_comm, two_mul_base3R_ones]

/-- Closed form `base3R (1 : K) 1 1 1 n = 2 ^ ((n : ℤ) - 1) * (2 ^ n + 1)` over any field `K` of
characteristic `≠ 2`. -/
theorem base3R_ones_eq_zpow_mul {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    base3R (1 : K) 1 1 1 n = (2 : K) ^ ((n : ℤ) - 1) * (2 ^ n + 1) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [base3R_ones_eq_div, show (4 : K) = 2 * 2 by norm_num, mul_pow]
  have hz : (2 : K) * (2 : K) ^ ((n : ℤ) - 1) = (2 : K) ^ (n : ℤ) := by
    rw [← zpow_one_add₀ h2]; congr 1; ring
  apply mul_left_cancel₀ h2
  rw [mul_div_cancel₀ _ h2, ← mul_assoc, hz, zpow_natCast]
  ring

/-- Closed form `base3R (1 : K) 1 1 1 n = 2 ^ (n - 1) * (2 ^ n + 1)` for `1 ≤ n` over any
field `K` of characteristic `≠ 2`. -/
theorem base3R_ones_eq_pow_mul {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (hn : 1 ≤ n) :
    base3R (1 : K) 1 1 1 n = (2 : K) ^ (n - 1) * (2 ^ n + 1) := by
  rw [base3R_ones_eq_zpow_mul, ← zpow_natCast (2 : K) (n - 1), Nat.cast_sub hn, Nat.cast_one]

/-- For `1 ≤ n`, the number of restricted base-3 partitions of `(3^n - 3)/2` is
`2 ^ (n - 1) * (2 ^ n - 1)`. -/
theorem restrictedBase3Count_three_pow_sub_three_div_two {n : ℕ} (hn : 1 ≤ n) :
    restrictedBase3Count ((3 ^ n - 3) / 2) = 2 ^ (n - 1) * (2 ^ n - 1) := by
  rw [restrictedBase3Count_eq_base3Seq, ← base3Q_eq_base3Seq_of_pos 1 1 1 1 hn,
    base3Q_ones_eq_two_pow_mul hn]

/-- If `n` is a Mersenne prime exponent, then `restrictedBase3Count ((3^n - 3)/2)` is a perfect
number. -/
theorem perfect_restrictedBase3Count_of_isMersennePrimeExponent {n : ℕ}
    (hn : PaperLib.Nat.IsMersennePrimeExponent n) :
    Nat.Perfect (restrictedBase3Count ((3 ^ n - 3) / 2)) := by
  rw [restrictedBase3Count_three_pow_sub_three_div_two hn.prime.one_le]
  exact PaperLib.Nat.perfect_two_pow_sub_one_mul_mersenne hn

/-- If both `n` and `2^n - 1` are prime, then `restrictedBase3Count ((3^n - 3)/2)` is a perfect
number. -/
theorem perfect_restrictedBase3Count_of_prime {n : ℕ} (hn : n.Prime) (hM : (2 ^ n - 1).Prime) :
    Nat.Perfect (restrictedBase3Count ((3 ^ n - 3) / 2)) :=
  perfect_restrictedBase3Count_of_isMersennePrimeExponent
    ((PaperLib.Nat.isMersennePrimeExponent_iff n).mpr ⟨hn, hM⟩)

/-- Every even perfect number `m` equals `restrictedBase3Count ((3^n - 3)/2)` for some prime `n`
such that `2^n - 1` is prime. -/
theorem exists_restrictedBase3Count_eq_of_even_perfect {m : ℕ} (he : Even m) (hp : Nat.Perfect m) :
    ∃ n, 1 ≤ n ∧ n.Prime ∧ (2 ^ n - 1).Prime ∧ restrictedBase3Count ((3 ^ n - 3) / 2) = m := by
  obtain ⟨n, hn, rfl⟩ := PaperLib.Nat.exists_isMersennePrimeExponent_of_even_perfect he hp
  exact ⟨n, hn.prime.one_le, hn.prime, hn.mersenne_prime,
    restrictedBase3Count_three_pow_sub_three_div_two hn.prime.one_le⟩

/-- Sharpness witness: `11` is prime, yet `restrictedBase3Count ((3^11 - 3)/2)` is not perfect
because `2^11 - 1 = 2047` is composite. -/
theorem not_perfect_restrictedBase3Count_eleven :
    ¬ Nat.Perfect (restrictedBase3Count ((3 ^ 11 - 3) / 2)) := by
  rw [restrictedBase3Count_three_pow_sub_three_div_two (by decide)]
  exact PaperLib.Nat.not_perfect_two_pow_mul_mersenne_eleven

/-- For `1 ≤ n`, the number of restricted base-3 partitions of `(3^n - 1)/2` is
`2 ^ (n - 1) * (2 ^ n + 1)`. -/
theorem restrictedBase3Count_three_pow_sub_one_div_two {n : ℕ} (hn : 1 ≤ n) :
    restrictedBase3Count ((3 ^ n - 1) / 2) = 2 ^ (n - 1) * (2 ^ n + 1) := by
  rw [restrictedBase3Count_eq_base3Seq, ← base3R_def, base3R_ones_eq_two_pow_mul hn]

/-! ### Generating functions and Chebyshev polynomial identities -/

private lemma coeff_quad_mul_mk {R : Type*} [CommRing R] (p q : R) (u : ℕ → R) :
    ((1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
        PowerSeries.mk u).coeff 0 = u 0 ∧
      ((1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
          PowerSeries.mk u).coeff 1 = u 1 - p * u 0 ∧
        ∀ n : ℕ,
          ((1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
            PowerSeries.mk u).coeff (n + 2) = u (n + 2) - p * u (n + 1) + q * u n := by
  have hexp :
      (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
          PowerSeries.mk u =
        PowerSeries.mk u - PowerSeries.C p * (PowerSeries.X ^ 1 * PowerSeries.mk u) +
          PowerSeries.C q * (PowerSeries.X ^ 2 * PowerSeries.mk u) := by
    rw [pow_one]
    ring
  have hcoeff (m : ℕ) :
      ((1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
          PowerSeries.mk u).coeff m =
        u m - p * (if 1 ≤ m then u (m - 1) else 0) + q * (if 2 ≤ m then u (m - 2) else 0) := by
    rw [hexp, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · simp [hcoeff 0]
  · simpa using hcoeff 1
  · have h := hcoeff (n + 2)
    rw [ite_eq_left (by omega : 1 ≤ n + 2), ite_eq_left (by omega : 2 ≤ n + 2)] at h
    simpa using h

/-- Generating function identity for `base3Q` in `PowerSeries R` over any commutative ring `R`. -/
theorem mul_mk_base3Q {R : Type*} [CommRing R] (w x y z : R) :
    (1 - PowerSeries.C (base3W1 w x y z) * PowerSeries.X +
        PowerSeries.C (base3W2 w x y z) * PowerSeries.X ^ 2) *
      PowerSeries.mk (base3Q w x y z) = PowerSeries.X := by
  have hc := coeff_quad_mul_mk (base3W1 w x y z) (base3W2 w x y z) (base3Q w x y z)
  ext n
  cases n with
  | zero =>
    rw [hc.1, base3Q_zero, PowerSeries.coeff_X, ite_eq_right (by decide)]
  | succ m =>
    cases m with
    | zero =>
      rw [hc.2.1, base3Q_one, base3Q_zero, mul_zero, sub_zero, PowerSeries.coeff_X,
        ite_eq_left rfl]
    | succ k =>
      rw [hc.2.2 k, base3Q_add_two, PowerSeries.coeff_X, ite_eq_right (by omega)]
      ring

/-- Rational generating function for `base3Q` in `PowerSeries K` over any field `K`. -/
theorem mk_base3Q_eq_X_mul_inv {K : Type*} [Field K] (w x y z : K) :
    PowerSeries.mk (base3Q w x y z) =
      PowerSeries.X *
        (1 - PowerSeries.C (base3W1 w x y z) * PowerSeries.X +
          PowerSeries.C (base3W2 w x y z) * PowerSeries.X ^ 2)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr ?_
  · simp
  · rw [mul_comm]
    exact mul_mk_base3Q w x y z

/-- Generating function identity for `base3R` in `PowerSeries R` over any commutative ring `R`. -/
theorem mul_mk_base3R {R : Type*} [CommRing R] (w x y z : R) :
    (1 - PowerSeries.C (base3W1 w x y z) * PowerSeries.X +
        PowerSeries.C (base3W2 w x y z) * PowerSeries.X ^ 2) *
      PowerSeries.mk (base3R w x y z) =
        1 - PowerSeries.C (w * x * y + w * z + x * z) * PowerSeries.X := by
  have hc := coeff_quad_mul_mk (base3W1 w x y z) (base3W2 w x y z) (base3R w x y z)
  ext n
  cases n with
  | zero =>
    rw [hc.1, base3R_zero, map_sub, PowerSeries.coeff_one, ite_eq_left rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by decide), mul_zero, sub_zero]
  | succ m =>
    cases m with
    | zero =>
      rw [hc.2.1, base3R_one, base3R_zero, base3W1_def, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero 0), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_left rfl]
      ring
    | succ k =>
      rw [hc.2.2 k, base3R_add_two, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero (k + 1)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_right (by omega)]
      ring

/-- Rational generating function for `base3R` in `PowerSeries K` over any field `K`. -/
theorem mk_base3R_eq_mul_inv {K : Type*} [Field K] (w x y z : K) :
    PowerSeries.mk (base3R w x y z) =
      (1 - PowerSeries.C (w * x * y + w * z + x * z) * PowerSeries.X) *
        (1 - PowerSeries.C (base3W1 w x y z) * PowerSeries.X +
          PowerSeries.C (base3W2 w x y z) * PowerSeries.X ^ 2)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr ?_
  · simp
  · rw [mul_comm]
    exact mul_mk_base3R w x y z

/-- Generating function identity for Chebyshev polynomials of the second kind evaluated at `v`. -/
theorem chebyshevU_genFun {R : Type*} [CommRing R] (v : R) :
    (1 - PowerSeries.C (2 * v) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ (Polynomial.Chebyshev.U R n).eval v) = 1 := by
  have hc := coeff_quad_mul_mk (2 * v) 1 (fun n : ℕ ↦ (Polynomial.Chebyshev.U R n).eval v)
  simp only [map_one, one_mul] at hc
  ext n
  cases n with
  | zero =>
    rw [hc.1, Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one,
      PowerSeries.coeff_one, ite_eq_left rfl]
  | succ m =>
    cases m with
    | zero =>
      rw [hc.2.1, Nat.cast_one, Nat.cast_zero, Polynomial.Chebyshev.U_one,
        Polynomial.Chebyshev.U_zero, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one, mul_one, sub_self, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero 0)]
    | succ k =>
      rw [hc.2.2 k, show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero (k + 1))]
      ring

/-- Rational generating function for Chebyshev polynomials of the second kind evaluated at `v`
over a field `K`. -/
theorem chebyshevU_mk_eq_inv {K : Type*} [Field K] (v : K) :
    PowerSeries.mk (fun n : ℕ ↦ (Polynomial.Chebyshev.U K n).eval v) =
      (1 - PowerSeries.C (2 * v) * PowerSeries.X + PowerSeries.X ^ 2)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
  · simp
  · rw [mul_comm]
    exact chebyshevU_genFun v

/-- Generating function identity for Chebyshev polynomials of the first kind evaluated at `v`. -/
theorem chebyshevT_genFun {R : Type*} [CommRing R] (v : R) :
    (1 - PowerSeries.C (2 * v) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ (Polynomial.Chebyshev.T R n).eval v) =
      1 - PowerSeries.C v * PowerSeries.X := by
  have hc := coeff_quad_mul_mk (2 * v) 1 (fun n : ℕ ↦ (Polynomial.Chebyshev.T R n).eval v)
  simp only [map_one, one_mul] at hc
  ext n
  cases n with
  | zero =>
    rw [hc.1, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, map_sub,
      PowerSeries.coeff_one, ite_eq_left rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right (by decide), mul_zero, sub_zero]
  | succ m =>
    cases m with
    | zero =>
      rw [hc.2.1, Nat.cast_one, Nat.cast_zero, Polynomial.Chebyshev.T_one,
        Polynomial.Chebyshev.T_zero, Polynomial.eval_X, Polynomial.eval_one, mul_one,
        map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero 0),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl]
      ring
    | succ k =>
      rw [hc.2.2 k, show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.T_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero (k + 1)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_right (by omega)]
      ring

/-- Rational generating function for Chebyshev polynomials of the first kind evaluated at `v` over
a field `K`. -/
theorem chebyshevT_mk_eq_mul_inv {K : Type*} [Field K] (v : K) :
    PowerSeries.mk (fun n : ℕ ↦ (Polynomial.Chebyshev.T K n).eval v) =
      (1 - PowerSeries.C v * PowerSeries.X) *
        (1 - PowerSeries.C (2 * v) * PowerSeries.X + PowerSeries.X ^ 2)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr ?_
  · simp
  · rw [mul_comm]
    exact chebyshevT_genFun v

/-- Numerator substitution identity `1 - (wxy + wz + xz)(t / s) = 1 - v t + ...` under
`2 * s * v = base3W1 w x y z`. -/
theorem chebyshev_numerator_identity {K : Type*} [Field K] [NeZero (2 : K)]
    (w x y z s t : K) (hs : s ≠ 0) :
    1 - (w * x * y + w * z + x * z) * (t / s) =
      1 - (base3W1 w x y z / (2 * s)) * t +
        ((w + x + y - (w * x * y + w * z + x * z)) / (2 * s)) * t := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [base3W1_def]
  field_simp [hs, h2]
  ring

/-- Algebraic Chebyshev `U_n` formula for `base3Q w x y z (n + 1)` over any field `K` of
characteristic `≠ 2` given `s ≠ 0` with `s ^ 2 = base3W2 w x y z`. -/
theorem base3Q_succ_eq_mul_chebyshevU {K : Type*} [Field K] [NeZero (2 : K)]
    (w x y z : K) {s : K} (hs0 : s ≠ 0) (hs2 : s ^ 2 = base3W2 w x y z) (n : ℕ) :
    base3Q w x y z (n + 1) =
      s ^ n * (Polynomial.Chebyshev.U K n).eval (base3W1 w x y z / (2 * s)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  set v : K := base3W1 w x y z / (2 * s)
  have h2sv : 2 * s * v = base3W1 w x y z := by
    dsimp [v]
    field_simp [hs0, h2]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [base3Q_add_two, base3Q_one, base3Q_zero, mul_one, mul_zero, sub_zero, pow_one,
      Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, ← h2sv]
    ring
  | more n ih0 ih1 =>
    rw [base3Q_add_two, ih0, ih1, show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
      Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, ← hs2, ← h2sv]
    ring

/-- Algebraic Chebyshev `T_n` formula for `base3R w x y z n` over any field `K` of
characteristic `≠ 2` given `s ≠ 0` with `s ^ 2 = base3W2 w x y z`. -/
theorem base3R_eq_mul_chebyshevT_add {K : Type*} [Field K] [NeZero (2 : K)]
    (w x y z : K) {s : K} (hs0 : s ≠ 0) (hs2 : s ^ 2 = base3W2 w x y z) (n : ℕ) :
    base3R w x y z n =
      s ^ n * (Polynomial.Chebyshev.T K n).eval (base3W1 w x y z / (2 * s)) +
        ((w + x + y - (w * x * y + w * z + x * z)) / 2) * base3Q w x y z n := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  set v : K := base3W1 w x y z / (2 * s)
  have h2sv : 2 * s * v = base3W1 w x y z := by
    dsimp [v]
    field_simp [hs0, h2]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [base3R_one, base3Q_one, pow_one, Nat.cast_one, Polynomial.Chebyshev.T_one,
      Polynomial.eval_X, mul_one, show s * v = base3W1 w x y z / 2 from by
        rw [← h2sv]; field_simp [h2], base3W1_def]
    field_simp [h2]
    ring
  | more n ih0 ih1 =>
    rw [base3R_add_two, base3Q_add_two, ih0, ih1,
      show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
      Polynomial.Chebyshev.T_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, ← hs2, ← h2sv]
    ring

private lemma cpow_half_pow_two (a : ℂ) : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
  simp

private lemma cpow_half_pow_nat (a : ℂ) (n : ℕ) : (a ^ (1 / 2 : ℂ)) ^ n = a ^ ((n : ℂ) / 2) := by
  rw [← Complex.cpow_mul_nat, show (1 / 2 : ℂ) * (n : ℂ) = (n : ℂ) / 2 by ring]

/-- Complex Chebyshev `U_n` representation of `base3Q w x y z (n + 1)` under
`base3W2 w x y z ≠ 0`. -/
theorem base3Q_succ_complex {w x y z : ℂ} (hw2 : base3W2 w x y z ≠ 0) (n : ℕ) :
    base3Q w x y z (n + 1) =
      base3W2 w x y z ^ ((n : ℂ) / 2) *
        (Polynomial.Chebyshev.U ℂ n).eval
          (base3W1 w x y z / (2 * base3W2 w x y z ^ (1 / 2 : ℂ))) := by
  have hs2 : (base3W2 w x y z ^ (1 / 2 : ℂ)) ^ 2 = base3W2 w x y z :=
    cpow_half_pow_two (base3W2 w x y z)
  have hs0 : base3W2 w x y z ^ (1 / 2 : ℂ) ≠ 0 := by
    intro hs
    rw [hs] at hs2
    exact hw2 (by simpa using hs2.symm)
  rw [base3Q_succ_eq_mul_chebyshevU w x y z hs0 hs2 n, cpow_half_pow_nat]

/-- Complex Chebyshev `T_n` representation of `base3R w x y z n` under
`base3W2 w x y z ≠ 0`. -/
theorem base3R_complex {w x y z : ℂ} (hw2 : base3W2 w x y z ≠ 0) (n : ℕ) :
    base3R w x y z n =
      base3W2 w x y z ^ ((n : ℂ) / 2) *
          (Polynomial.Chebyshev.T ℂ n).eval
            (base3W1 w x y z / (2 * base3W2 w x y z ^ (1 / 2 : ℂ))) +
        ((w + x + y - (w * x * y + w * z + x * z)) / 2) * base3Q w x y z n := by
  have hs2 : (base3W2 w x y z ^ (1 / 2 : ℂ)) ^ 2 = base3W2 w x y z :=
    cpow_half_pow_two (base3W2 w x y z)
  have hs0 : base3W2 w x y z ^ (1 / 2 : ℂ) ≠ 0 := by
    intro hs
    rw [hs] at hs2
    exact hw2 (by simpa using hs2.symm)
  rw [base3R_eq_mul_chebyshevT_add w x y z hs0 hs2 n, cpow_half_pow_nat]

/-- Real Chebyshev `U_n` representation of `base3Q w x y z (n + 1)` when
`0 < base3W2 w x y z`. -/
theorem base3Q_succ_real {w x y z : ℝ} (hw2 : 0 < base3W2 w x y z) (n : ℕ) :
    base3Q w x y z (n + 1) =
      Real.sqrt (base3W2 w x y z) ^ n *
        (Polynomial.Chebyshev.U ℝ n).eval
          (base3W1 w x y z / (2 * Real.sqrt (base3W2 w x y z))) :=
  base3Q_succ_eq_mul_chebyshevU w x y z (Real.sqrt_pos.mpr hw2).ne'
    (Real.sq_sqrt hw2.le) n

/-- Real Chebyshev `T_n` representation of `base3R w x y z n` when `0 < base3W2 w x y z`. -/
theorem base3R_real {w x y z : ℝ} (hw2 : 0 < base3W2 w x y z) (n : ℕ) :
    base3R w x y z n =
      Real.sqrt (base3W2 w x y z) ^ n *
          (Polynomial.Chebyshev.T ℝ n).eval
            (base3W1 w x y z / (2 * Real.sqrt (base3W2 w x y z))) +
        ((w + x + y - (w * x * y + w * z + x * z)) / 2) * base3Q w x y z n :=
  base3R_eq_mul_chebyshevT_add w x y z (Real.sqrt_pos.mpr hw2).ne'
    (Real.sq_sqrt hw2.le) n

/-- Sharpness witness for the `base3W2 ≠ 0` guard: at `(1, 0, 0, 0)`, `base3W2 = 0`. -/
theorem base3W2_one_zero_zero_zero : base3W2 (1 : ℂ) 0 0 0 = 0 := by
  rw [base3W2_def]; norm_num

/-- Sharpness witness for the `base3W2 ≠ 0` guard: at `(1, 0, 0, 0)`, `base3Q ... 2 = 1`
whereas the `W_2^(1/2)` factor in the Chebyshev representation vanishes. -/
theorem base3Q_one_zero_zero_zero_two : base3Q (1 : ℂ) 0 0 0 2 = 1 := by
  rw [base3Q_add_two, base3Q_one, base3Q_zero, base3W1_def, base3W2_def]; norm_num

/-- Explicit failure of the unguarded Chebyshev formula when `base3W2 = 0` (`Z = (1, 0, 0, 0)`,
`n = 1`). -/
theorem not_base3Q_one_zero_zero_zero_eq_chebyshevU :
    base3Q (1 : ℂ) 0 0 0 2 ≠
      base3W2 (1 : ℂ) 0 0 0 ^ ((1 : ℂ) / 2) *
        (Polynomial.Chebyshev.U ℂ 1).eval
          (base3W1 (1 : ℂ) 0 0 0 / (2 * base3W2 (1 : ℂ) 0 0 0 ^ (1 / 2 : ℂ))) := by
  rw [base3Q_one_zero_zero_zero_two, base3W2_one_zero_zero_zero]; simp

/-! ### Coupled difference identities and telescoping sums (Section 6.1) -/

/-- Coupled difference identity `w * x * z * Q_n(Z) = R_{n + 1}(Z) - (w + x + y) * R_n(Z)` over
any commutative ring `R`. -/
theorem mul_base3Q_eq_base3R_succ_sub {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    w * x * z * base3Q w x y z n =
      base3R w x y z (n + 1) - (w + x + y) * base3R w x y z n := by
  rw [base3R_succ]; ring

/-- Coupled difference identity `R_n(Z) = Q_{n + 1}(Z) - (wxy + wz + xz) * Q_n(Z)` over any
commutative ring `R`. -/
theorem base3R_eq_base3Q_succ_sub {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3R w x y z n =
      base3Q w x y z (n + 1) - (w * x * y + w * z + x * z) * base3Q w x y z n := by
  rw [base3Q_succ]; ring

private lemma sum_range_succ_mul_sub {R : Type*} [CommSemiring R] (a : R) (f : ℕ → R) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 2), a ^ (M + 1 - k) * f k =
      a * (∑ k ∈ Finset.range (M + 1), a ^ (M - k) * f k) + f (M + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show M + 1 - k = (M - k) + 1 by omega, pow_succ', mul_assoc]

private lemma base3R_eq_sum_range_base3Q {R : Type*} [CommSemiring R] (w x y z : R) (N : ℕ) :
    base3R w x y z N =
      (w + x + y) ^ N +
        w * x * z * ∑ k ∈ Finset.range N, (w + x + y) ^ (N - 1 - k) * base3Q w x y z k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [base3R_succ, ih]
    cases N with
    | zero => simp
    | succ M =>
      simp only [Nat.add_sub_cancel]
      rw [sum_range_succ_mul_sub]
      ring

private lemma base3Q_eq_sum_range_base3R {R : Type*} [CommSemiring R] (w x y z : R) (N : ℕ) :
    base3Q w x y z N =
      ∑ k ∈ Finset.range N, (w * x * y + w * z + x * z) ^ (N - 1 - k) * base3R w x y z k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [base3Q_succ, ih]
    cases N with
    | zero => simp
    | succ M =>
      simp only [Nat.add_sub_cancel]
      rw [sum_range_succ_mul_sub, add_comm]

/-- Telescoping sum formula for `base3R` in terms of `base3Q` over any commutative semiring `R`. -/
theorem base3R_eq_sum_base3Q {R : Type*} [CommSemiring R] (w x y z : R) (N : ℕ) :
    base3R w x y z N =
      (w + x + y) ^ N +
        w * x * z * ∑ n ∈ Finset.Icc 1 N, (w + x + y) ^ (N - n) * base3Q w x y z (n - 1) := by
  rw [base3R_eq_sum_range_base3Q, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Order.succ_eq_add_one]
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_sub]

/-- Telescoping sum formula for `base3Q` in terms of `base3R` over any commutative semiring `R`. -/
theorem base3Q_eq_sum_base3R {R : Type*} [CommSemiring R] (w x y z : R) (N : ℕ) :
    base3Q w x y z N =
      ∑ n ∈ Finset.Icc 1 N, (w * x * y + w * z + x * z) ^ (N - n) * base3R w x y z (n - 1) := by
  rw [base3Q_eq_sum_range_base3R, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Order.succ_eq_add_one]
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_sub]

end Papers.arxiv_2509_03147
