module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2505_16718.HankelTransforms

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Inverse Generating Series and Hankel Transform for the `3`-Banded Cubic Example

This module formalizes the inverse generating-series formulas, initial integer sequence, and exact
`3`-periodic Hankel transform `1, 0, -1, 2, 0, -2, 3, 0, -3, ...` for the `3`-banded production
matrix example in Section 9 of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan matrices and
lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- **Inverse generating series and `posSqrt` characterizations**:
  `Papers.arxiv_2505_16718.ex16Disc`, `Papers.arxiv_2505_16718.ex16InvGSeries`,
  `Papers.arxiv_2505_16718.ex16InvFSeries`, `Papers.arxiv_2505_16718.ex16InvGInt`,
  `Papers.arxiv_2505_16718.ex16InvGSeries_eq_posSqrt`,
  `Papers.arxiv_2505_16718.ex16InvFSeries_eq_posSqrt`,
  `Papers.arxiv_2505_16718.ex16InvFSeries_mul_radical_sub`,
  `Papers.arxiv_2505_16718.erratum_line_1237_rat`.
- **Initial sequence expansion and exact Hankel transform**:
  `Papers.arxiv_2505_16718.ex16InvGInt_initial_coeffs`,
  `Papers.arxiv_2505_16718.hankelTransform_ex16InvGInt`,
  `Papers.arxiv_2505_16718.hankelTransform_ex16InvGInt_initial_coeffs`.

## Source correspondence

- Section 9, Example 19 (lines 1237–1244): `ex16InvGSeries`, `ex16InvFSeries`, `ex16InvGInt`,
  `ex16InvGSeries_eq_posSqrt`, `ex16InvFSeries_eq_posSqrt`, `ex16InvFSeries_mul_radical_sub`,
  `erratum_line_1237_rat`, `ex16InvGInt_initial_coeffs`, `hankelTransform_ex16InvGInt`,
  `hankelTransform_ex16InvGInt_initial_coeffs`.

## Formalization Notes

- In Section 9, line 1237, the denominator of the second component writes $\sqrt{1 + 2x + 3x^2}$
  whereas the quadratic discriminant of the example (also displayed on line 1240) is
  $1 + 2x - 3x^2$. Both `ex16InvFSeries_eq_posSqrt` and `ex16InvFSeries_mul_radical_sub` establish
  the repaired radical identity, and the concrete discrepancy at $+3x^2$ over `ℚ` is witnessed in
  `erratum_line_1237_rat`.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-- The quadratic discriminant polynomial `1 + 2X - 3X² ∈ R⟦X⟧` of `(t(X³), X(1 + X t(X³)))⁻¹`. -/
noncomputable def ex16Disc (R : Type*) [Ring R] : R⟦X⟧ :=
  1 + 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2

/-- Constant coefficient of `ex16Disc R` is `1`. -/
@[simp]
theorem constantCoeff_ex16Disc (R : Type*) [Ring R] :
    PowerSeries.constantCoeff (ex16Disc R) = 1 := by
  simp [ex16Disc]

/-- Column-`0` series of `(t(X³), X(1 + X t(X³)))⁻¹` over any commutative ring `R`:
`(1 + 3X)⁻¹ * (1 + 3X + X² * (1 - (1 + 2X) M(-X)))`, equal to
`(1 + 3X + (1 + 2X) √(1 + 2X - 3X²)) / (2(1 + 3X))` whenever `2` is invertible. -/
noncomputable def ex16InvGSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (1 + 3 * PowerSeries.X) 1 *
    (1 + 3 * PowerSeries.X +
      PowerSeries.X ^ 2 *
        (1 - (1 + 2 * PowerSeries.X) * PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R)))

/-- Unfolding formula for `ex16InvGSeries`. -/
theorem ex16InvGSeries_def (R : Type*) [CommRing R] :
    ex16InvGSeries R =
      PowerSeries.invOfUnit (1 + 3 * PowerSeries.X) 1 *
        (1 + 3 * PowerSeries.X +
          PowerSeries.X ^ 2 *
            (1 - (1 + 2 * PowerSeries.X) *
              PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R))) :=
  rfl

/-- Integer specialization `ex16InvGInt m := [Xᵐ] ex16InvGSeries ℤ`, whose initial values are
`[1, 0, 0, -1, 3, -9, 26, -75, 216, -623, 1800]`. -/
noncomputable def ex16InvGInt (m : ℕ) : ℤ :=
  PowerSeries.coeff m (ex16InvGSeries ℤ)

/-- Unfolding formula for `ex16InvGInt`. -/
theorem ex16InvGInt_def (m : ℕ) : ex16InvGInt m = PowerSeries.coeff m (ex16InvGSeries ℤ) :=
  rfl

/-- Multiplier series of `(t(X³), X(1 + X t(X³)))⁻¹` over any commutative ring `R`, matching
`X * (1 + 3X + √(1 + 2X - 3X²)) / (2(1 + 3X))` whenever `2` is invertible. -/
noncomputable def ex16InvFSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * PowerSeries.invOfUnit (1 + 3 * PowerSeries.X) 1 *
    (1 + 2 * PowerSeries.X -
      PowerSeries.X ^ 2 * PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R))

/-- Unfolding formula for `ex16InvFSeries`. -/
theorem ex16InvFSeries_def (R : Type*) [CommRing R] :
    ex16InvFSeries R =
      PowerSeries.X * PowerSeries.invOfUnit (1 + 3 * PowerSeries.X) 1 *
        (1 + 2 * PowerSeries.X -
          PowerSeries.X ^ 2 * PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R)) :=
  rfl

private theorem map_invOfUnit_one_add_three_X {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    (PowerSeries.invOfUnit (1 + 3 * (PowerSeries.X : R⟦X⟧)) 1).map φ =
      PowerSeries.invOfUnit (1 + 3 * PowerSeries.X) 1 := by
  let A : R⟦X⟧ := 1 + 3 * PowerSeries.X
  let B : S⟦X⟧ := 1 + 3 * PowerSeries.X
  have hAB : A.map φ = B := by simp [A, B, map_ofNat]
  have hA : PowerSeries.invOfUnit A 1 * A = 1 := PowerSeries.invOfUnit_mul A 1 (by simp [A])
  have hB : B * PowerSeries.invOfUnit B 1 = 1 := PowerSeries.mul_invOfUnit B 1 (by simp [B])
  calc
    (PowerSeries.invOfUnit A 1).map φ
        = (PowerSeries.invOfUnit A 1).map φ * (B * PowerSeries.invOfUnit B 1) := by
          rw [hB, mul_one]
    _ = ((PowerSeries.invOfUnit A 1 * A).map φ) * PowerSeries.invOfUnit B 1 := by
          rw [map_mul, hAB, mul_assoc]
    _ = PowerSeries.invOfUnit B 1 := by rw [hA, map_one, one_mul]

/-- Naturality of `ex16InvGSeries` under ring homomorphisms. -/
@[simp]
theorem map_ex16InvGSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ex16InvGSeries R).map φ = ex16InvGSeries S := by
  rw [ex16InvGSeries_def, ex16InvGSeries_def, map_mul, map_invOfUnit_one_add_three_X φ]
  congr 1
  simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat,
    ← PowerSeries.rescale_map, PowerSeries.map_motzkinSeries, map_neg]

/-- Naturality of `ex16InvFSeries` under ring homomorphisms. -/
@[simp]
theorem map_ex16InvFSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ex16InvFSeries R).map φ = ex16InvFSeries S := by
  rw [ex16InvFSeries_def, ex16InvFSeries_def, map_mul, map_mul, PowerSeries.map_X,
    map_invOfUnit_one_add_three_X φ]
  congr 1
  simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat,
    ← PowerSeries.rescale_map, PowerSeries.map_motzkinSeries, map_neg]

private theorem ex16Disc_eq_rescale_motzkinDiscriminant (R : Type*) [CommRing R] :
    ex16Disc R = PowerSeries.rescale (-1 : R) (PowerSeries.motzkinDiscriminant R) := by
  rw [ex16Disc, PowerSeries.motzkinDiscriminant_def, map_sub, map_sub, map_one,
    map_mul, map_mul, map_ofNat, map_ofNat, map_pow, PowerSeries.rescale_X, map_neg, map_one]
  ring

private theorem posSqrt_ex16Disc {R : Type*} [CommRing R] [Invertible (2 : R)] :
    PowerSeries.posSqrt (ex16Disc R) =
      1 + PowerSeries.X -
        2 * PowerSeries.X ^ 2 * PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R) := by
  rw [ex16Disc_eq_rescale_motzkinDiscriminant, ← PowerSeries.rescale_posSqrt,
    ← PowerSeries.one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt,
    map_sub, map_sub, map_one, map_mul, map_mul, map_ofNat, map_pow,
    PowerSeries.rescale_X, map_neg, map_one]
  ring

private theorem ex16InvG_rel (R : Type*) [CommRing R] :
    (1 + 3 * PowerSeries.X) * ex16InvGSeries R =
      1 + 3 * PowerSeries.X +
        PowerSeries.X ^ 2 *
          (1 - (1 + 2 * PowerSeries.X) *
            PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R)) := by
  rw [ex16InvGSeries_def, ← mul_assoc,
    PowerSeries.mul_invOfUnit (1 + 3 * PowerSeries.X) 1 (by simp), one_mul]

private theorem ex16InvF_rel (R : Type*) [CommRing R] :
    (1 + 3 * PowerSeries.X) * ex16InvFSeries R =
      PowerSeries.X *
        (1 + 2 * PowerSeries.X -
          PowerSeries.X ^ 2 * PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R)) := by
  rw [ex16InvFSeries_def]
  calc
    (1 + 3 * PowerSeries.X) *
        (PowerSeries.X * PowerSeries.invOfUnit (1 + 3 * PowerSeries.X) 1 *
          (1 + 2 * PowerSeries.X -
            PowerSeries.X ^ 2 * PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R)))
        = PowerSeries.X * ((1 + 3 * PowerSeries.X) *
            PowerSeries.invOfUnit (1 + 3 * PowerSeries.X) 1) *
            (1 + 2 * PowerSeries.X -
              PowerSeries.X ^ 2 * PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R)) := by
          ring
    _ = PowerSeries.X *
          (1 + 2 * PowerSeries.X -
            PowerSeries.X ^ 2 * PowerSeries.rescale (-1 : R) (PowerSeries.motzkinSeries R)) := by
          rw [PowerSeries.mul_invOfUnit (1 + 3 * PowerSeries.X) 1 (by simp), mul_one]

/-- Exact `posSqrt` formula for `ex16InvGSeries`:
`2 * (1 + 3 * X) * ex16InvGSeries R = 1 + 3 * X + (1 + 2 * X) * posSqrt (1 + 2 * X - 3 * X ^ 2)`. -/
theorem ex16InvGSeries_eq_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * (1 + 3 * PowerSeries.X) * ex16InvGSeries R =
      1 + 3 * PowerSeries.X + (1 + 2 * PowerSeries.X) * PowerSeries.posSqrt (ex16Disc R) := by
  rw [posSqrt_ex16Disc, mul_assoc, ex16InvG_rel]
  ring

/-- Exact `posSqrt` formula for `ex16InvFSeries`:
`2 * (1 + 3 * X) * ex16InvFSeries R = X * (1 + 3 * X + posSqrt (1 + 2 * X - 3 * X ^ 2))`. -/
theorem ex16InvFSeries_eq_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * (1 + 3 * PowerSeries.X) * ex16InvFSeries R =
      PowerSeries.X * (1 + 3 * PowerSeries.X + PowerSeries.posSqrt (ex16Disc R)) := by
  rw [posSqrt_ex16Disc, mul_assoc, ex16InvF_rel]
  ring

/-- Rationalized `posSqrt` formula for `ex16InvFSeries`:
`(1 + 3 * X - posSqrt (1 + 2 * X - 3 * X ^ 2)) * ex16InvFSeries R = 2 * X ^ 2`. -/
theorem ex16InvFSeries_mul_radical_sub (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (1 + 3 * PowerSeries.X - PowerSeries.posSqrt (ex16Disc R)) * ex16InvFSeries R =
      2 * PowerSeries.X ^ 2 := by
  have hsq : PowerSeries.posSqrt (ex16Disc R) ^ 2 = ex16Disc R :=
    PowerSeries.posSqrt_sq (constantCoeff_ex16Disc R)
  have h1 := congrArg ((1 + 3 * PowerSeries.X - PowerSeries.posSqrt (ex16Disc R)) * ·)
    (ex16InvFSeries_eq_posSqrt R)
  have h2 :
      2 * (1 + 3 * PowerSeries.X) *
          ((1 + 3 * PowerSeries.X - PowerSeries.posSqrt (ex16Disc R)) * ex16InvFSeries R) =
        2 * (1 + 3 * PowerSeries.X) * (2 * PowerSeries.X ^ 2) := by
    calc
      2 * (1 + 3 * PowerSeries.X) *
          ((1 + 3 * PowerSeries.X - PowerSeries.posSqrt (ex16Disc R)) * ex16InvFSeries R)
          = (1 + 3 * PowerSeries.X - PowerSeries.posSqrt (ex16Disc R)) *
              (2 * (1 + 3 * PowerSeries.X) * ex16InvFSeries R) := by ring
      _ = (1 + 3 * PowerSeries.X - PowerSeries.posSqrt (ex16Disc R)) *
            (PowerSeries.X * (1 + 3 * PowerSeries.X + PowerSeries.posSqrt (ex16Disc R))) := h1
      _ = PowerSeries.X * ((1 + 3 * PowerSeries.X) ^ 2 - PowerSeries.posSqrt (ex16Disc R) ^ 2) := by
            ring
      _ = PowerSeries.X *
            ((1 + 3 * PowerSeries.X) ^ 2 - (1 + 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2)) := by
            rw [hsq, ex16Disc]
      _ = 2 * (1 + 3 * PowerSeries.X) * (2 * PowerSeries.X ^ 2) := by ring
  have hu : IsUnit (2 * (1 + 3 * (PowerSeries.X : R⟦X⟧))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using isUnit_of_invertible (2 : R)
  exact hu.mul_left_cancel h2

/-- Counterexample over `ℚ` to the `+3X²` discriminant sign slip in
`2X² / (1 + 3X - √(1 + 2X + 3X²))`:
`(1 + 3X - posSqrt (1 + 2X + 3X²)) * ex16InvFSeries ℚ ≠ 2X²`. -/
theorem erratum_line_1237_rat :
    (1 + 3 * PowerSeries.X -
        PowerSeries.posSqrt (1 + 2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 : ℚ⟦X⟧)) *
      ex16InvFSeries ℚ ≠ 2 * PowerSeries.X ^ 2 := by
  intro h
  have htrue := ex16InvFSeries_mul_radical_sub ℚ
  let P : ℚ⟦X⟧ := 1 + 2 * PowerSeries.X + 3 * PowerSeries.X ^ 2
  let Δ : ℚ⟦X⟧ := PowerSeries.posSqrt (ex16Disc ℚ) - PowerSeries.posSqrt P
  have hmul : Δ * ex16InvFSeries ℚ = 0 := by
    dsimp [Δ, P]
    linear_combination h - htrue
  have hX2 : PowerSeries.X ^ 2 * (PowerSeries.C (2 : ℚ) * Δ) = 0 := by
    calc
      PowerSeries.X ^ 2 * (PowerSeries.C (2 : ℚ) * Δ)
          = Δ * (2 * PowerSeries.X ^ 2) := by simp [map_ofNat]; ring
      _ = Δ * ((1 + 3 * PowerSeries.X - PowerSeries.posSqrt (ex16Disc ℚ)) *
            ex16InvFSeries ℚ) := by rw [← htrue]
      _ = (1 + 3 * PowerSeries.X - PowerSeries.posSqrt (ex16Disc ℚ)) *
            (Δ * ex16InvFSeries ℚ) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  have hΔ : Δ = 0 := by
    ext n
    rw [map_zero]
    have hn := congrArg (PowerSeries.coeff (n + 2)) hX2
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul, map_zero] at hn
    linarith
  have hsq_eq : PowerSeries.posSqrt (ex16Disc ℚ) ^ 2 = PowerSeries.posSqrt P ^ 2 :=
    congrArg (· ^ 2) (sub_eq_zero.mp hΔ)
  rw [PowerSeries.posSqrt_sq (constantCoeff_ex16Disc ℚ),
    PowerSeries.posSqrt_sq (by simp [P])] at hsq_eq
  have hdiff : PowerSeries.C (-6 : ℚ) * PowerSeries.X ^ 2 = 0 := by
    have hd : PowerSeries.C (-6 : ℚ) * PowerSeries.X ^ 2 = ex16Disc ℚ - P := by
      dsimp [ex16Disc, P]
      simp [map_ofNat]
      ring
    rw [hd, hsq_eq, sub_self]
  have hc2 := congrArg (PowerSeries.coeff 2) hdiff
  rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl, map_zero] at hc2
  norm_num at hc2

/-- Constant coefficient of `ex16InvGSeries R` is `1`. -/
@[simp]
theorem constantCoeff_ex16InvGSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (ex16InvGSeries R) = 1 := by
  simp [ex16InvGSeries_def]

/-- Constant coefficient of `ex16InvFSeries R` is `0`. -/
@[simp]
theorem constantCoeff_ex16InvFSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (ex16InvFSeries R) = 0 := by
  simp [ex16InvFSeries_def]

/-- Linear coefficient `[X¹] ex16InvFSeries R = 1`. -/
@[simp]
theorem coeff_one_ex16InvFSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (ex16InvFSeries R) = 1 := by
  rw [ex16InvFSeries_def, mul_assoc, PowerSeries.coeff_succ_X_mul 0,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- Initial coefficients `[1, 0, 0, -1, 3, -9, 26, -75, 216, -623, 1800]` of `ex16InvGInt`. -/
theorem ex16InvGInt_initial_coeffs :
    List.map ex16InvGInt [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
      [1, 0, 0, -1, 3, -9, 26, -75, 216, -623, 1800] := by
  let S := PowerSeries.rescale (-1 : ℤ) (PowerSeries.motzkinSeries ℤ)
  have hS : ∀ n : ℕ, PowerSeries.coeff n S = (-1 : ℤ) ^ n * (Nat.motzkin n : ℤ) := fun n ↦ by
    simp [S, PowerSeries.coeff_rescale]
  have hc_mul_int : ∀ (c : ℤ) (φ : ℤ⟦X⟧) (m : ℕ),
      PowerSeries.coeff m (PowerSeries.C c * φ) = c * PowerSeries.coeff m φ :=
    fun c φ m ↦ PowerSeries.coeff_C_mul m φ c
  let P : ℕ → ℤ := fun n ↦
    PowerSeries.coeff n
      (1 + PowerSeries.C 3 * PowerSeries.X +
        PowerSeries.X ^ 2 * (1 - (1 + PowerSeries.C 2 * PowerSeries.X) * S))
  have hP_eq :
      (1 + 3 * (PowerSeries.X : ℤ⟦X⟧) +
          PowerSeries.X ^ 2 * (1 - (1 + 2 * PowerSeries.X) * S)) =
        (1 + PowerSeries.C 3 * PowerSeries.X +
          PowerSeries.X ^ 2 * (1 - (1 + PowerSeries.C 2 * PowerSeries.X) * S)) := by
    simp [map_ofNat]
  have hP1 : P 1 = 3 := by
    dsimp [P]
    rw [map_add, map_add, PowerSeries.coeff_one, hc_mul_int, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow_mul']
    norm_num
  have hP2 : P 2 = 0 := by
    dsimp [P]
    rw [map_add, map_add, PowerSeries.coeff_one, hc_mul_int, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow_mul']
    simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, le_rfl, ↓reduceIte,
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [mul_zero, add_zero, zero_add, map_sub, map_one, map_mul, map_add,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hS 0]
    norm_num
  have hPn : ∀ n : ℕ,
      P (n + 3) = -((-1 : ℤ) ^ (n + 1) * (Nat.motzkin (n + 1) : ℤ) +
        2 * ((-1 : ℤ) ^ n * (Nat.motzkin n : ℤ))) := by
    intro n
    dsimp [P]
    rw [map_add, map_add, PowerSeries.coeff_one, hc_mul_int, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow_mul']
    simp only [show n + 3 ≠ 0 by omega, show n + 3 ≠ 1 by omega, show 2 ≤ n + 3 by omega,
      ↓reduceIte, mul_zero, add_zero, zero_add, show n + 3 - 2 = n + 1 by omega, map_sub,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_sub, add_mul, one_mul,
      map_add, mul_assoc, hc_mul_int, PowerSeries.coeff_succ_X_mul, hS]
  have hrec : ∀ n : ℕ, ex16InvGInt (n + 1) = P (n + 1) - 3 * ex16InvGInt n := by
    intro n
    have hmul := congrArg (PowerSeries.coeff (n + 1)) (ex16InvG_rel ℤ)
    rw [show (1 + 3 * (PowerSeries.X : ℤ⟦X⟧)) * ex16InvGSeries ℤ =
        ex16InvGSeries ℤ + PowerSeries.C 3 * (PowerSeries.X * ex16InvGSeries ℤ) by
          simp [map_ofNat]; ring,
      hP_eq, map_add, hc_mul_int, PowerSeries.coeff_succ_X_mul, ← ex16InvGInt_def,
      ← ex16InvGInt_def] at hmul
    change ex16InvGInt (n + 1) + 3 * ex16InvGInt n = P (n + 1) at hmul
    linarith
  have hM7 : Nat.motzkin 7 = 127 := by
    rw [Nat.motzkin_add_two 5, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.motzkin_two, Nat.motzkin_three, Nat.motzkin_four, Nat.motzkin_five,
      Nat.motzkin_six]
  have hM8 : Nat.motzkin 8 = 323 := by
    rw [Nat.motzkin_add_two 6, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.motzkin_two, Nat.motzkin_three, Nat.motzkin_four, Nat.motzkin_five,
      Nat.motzkin_six, hM7]
  have hg0 : ex16InvGInt 0 = 1 := by
    rw [ex16InvGInt_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_ex16InvGSeries]
  have hg1 : ex16InvGInt 1 = 0 := by rw [hrec 0, hP1, hg0]; norm_num
  have hg2 : ex16InvGInt 2 = 0 := by rw [hrec 1, hP2, hg1]; norm_num
  have hg3 : ex16InvGInt 3 = -1 := by
    rw [hrec 2, hPn 0, Nat.motzkin_zero, Nat.motzkin_one, hg2]; norm_num
  have hg4 : ex16InvGInt 4 = 3 := by
    rw [hrec 3, hPn 1, Nat.motzkin_one, Nat.motzkin_two, hg3]; norm_num
  have hg5 : ex16InvGInt 5 = -9 := by
    rw [hrec 4, hPn 2, Nat.motzkin_two, Nat.motzkin_three, hg4]; norm_num
  have hg6 : ex16InvGInt 6 = 26 := by
    rw [hrec 5, hPn 3, Nat.motzkin_three, Nat.motzkin_four, hg5]; norm_num
  have hg7 : ex16InvGInt 7 = -75 := by
    rw [hrec 6, hPn 4, Nat.motzkin_four, Nat.motzkin_five, hg6]; norm_num
  have hg8 : ex16InvGInt 8 = 216 := by
    rw [hrec 7, hPn 5, Nat.motzkin_five, Nat.motzkin_six, hg7]; norm_num
  have hg9 : ex16InvGInt 9 = -623 := by
    rw [hrec 8, hPn 6, Nat.motzkin_six, hM7, hg8]; norm_num
  have hg10 : ex16InvGInt 10 = 1800 := by
    rw [hrec 9, hPn 7, hM7, hM8, hg9]; norm_num
  simp only [List.map, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]

/-- Substitution identity `(1 + X³) * (ex16InvGSeries ℚ)(X / (1 - X + X²)) = 1`. -/
theorem ex16InvGSeries_subst_rat :
    let q : ℚ⟦X⟧ := 1 - PowerSeries.X + PowerSeries.X ^ 2
    let u : ℚ⟦X⟧ := PowerSeries.X * PowerSeries.invOfUnit q 1
    (1 + PowerSeries.X ^ 3) * (ex16InvGSeries ℚ).subst u = 1 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let q : ℚ⟦X⟧ := 1 - PowerSeries.X + PowerSeries.X ^ 2
  have hq0 : PowerSeries.constantCoeff q = ((1 : ℚˣ) : ℚ) := by simp [q]
  let u : ℚ⟦X⟧ := PowerSeries.X * PowerSeries.invOfUnit q 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu0
  have hqu : q * u = PowerSeries.X := by
    dsimp [u]
    rw [← mul_assoc, mul_comm q PowerSeries.X, mul_assoc, PowerSeries.mul_invOfUnit q 1 hq0,
      mul_one]
  have hsubst_nat : ∀ (n : ℕ), ((n : ℚ⟦X⟧)).subst u = (n : ℚ⟦X⟧) := fun n ↦ by
    rw [← PowerSeries.coe_substAlgHom hu, map_natCast]
  have hdisc_u : (ex16Disc ℚ).subst u =
      ((1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1) ^ 2 := by
    have hex :
        ex16Disc ℚ =
          1 + ((2 : ℕ) : ℚ⟦X⟧) * PowerSeries.X - ((3 : ℕ) : ℚ⟦X⟧) * PowerSeries.X ^ 2 := by
      simp [ex16Disc]
    rw [hex, PowerSeries.subst_sub hu, PowerSeries.subst_add hu, PowerSeries.subst_one,
      PowerSeries.subst_mul hu, hsubst_nat 2, PowerSeries.subst_X hu,
      PowerSeries.subst_mul hu, hsubst_nat 3, PowerSeries.subst_pow hu, PowerSeries.subst_X hu]
    simp only [Nat.cast_ofNat]
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp [q] : IsUnit (PowerSeries.constantCoeff (q ^ 2)))).mul_left_cancel ?_
    have hq2u : q ^ 2 * (PowerSeries.invOfUnit q 1) ^ 2 = 1 := by
      rw [← mul_pow, PowerSeries.mul_invOfUnit q 1 hq0, one_pow]
    calc
      q ^ 2 * (1 + 2 * u - 3 * u ^ 2)
          = q ^ 2 + 2 * q * (q * u) - 3 * (q * u) ^ 2 := by ring
      _ = q ^ 2 + 2 * q * PowerSeries.X - 3 * PowerSeries.X ^ 2 := by rw [hqu]
      _ = (1 - PowerSeries.X ^ 2) ^ 2 := by dsimp [q]; ring
      _ = (1 - PowerSeries.X ^ 2) ^ 2 * (q ^ 2 * PowerSeries.invOfUnit q 1 ^ 2) := by
            rw [hq2u, mul_one]
      _ = q ^ 2 * ((1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1) ^ 2 := by ring
  have hsqrt_u : (PowerSeries.posSqrt (ex16Disc ℚ)).subst u =
      (1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1 := by
    rw [← PowerSeries.posSqrt_sq_self
      (S := (1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1) (by simp)]
    refine PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_subst_eq_sum_range _ hu0, Finset.sum_range_one]
      simp
    · rw [← PowerSeries.coe_substAlgHom hu, ← map_pow, PowerSeries.coe_substAlgHom,
        PowerSeries.posSqrt_sq (constantCoeff_ex16Disc ℚ), hdisc_u]
  have hrel0 :
      ((2 : ℕ) : ℚ⟦X⟧) * (1 + ((3 : ℕ) : ℚ⟦X⟧) * PowerSeries.X) * ex16InvGSeries ℚ =
        1 + ((3 : ℕ) : ℚ⟦X⟧) * PowerSeries.X +
          (1 + ((2 : ℕ) : ℚ⟦X⟧) * PowerSeries.X) * PowerSeries.posSqrt (ex16Disc ℚ) := by
    simpa using ex16InvGSeries_eq_posSqrt ℚ
  have hrel := congrArg (PowerSeries.subst u) hrel0
  rw [PowerSeries.subst_mul hu, PowerSeries.subst_mul hu, hsubst_nat 2,
    PowerSeries.subst_add hu, PowerSeries.subst_one, PowerSeries.subst_mul hu,
    hsubst_nat 3, PowerSeries.subst_X hu, PowerSeries.subst_add hu,
    PowerSeries.subst_add hu, PowerSeries.subst_one, PowerSeries.subst_mul hu,
    hsubst_nat 3, PowerSeries.subst_X hu, PowerSeries.subst_mul hu,
    PowerSeries.subst_add hu, PowerSeries.subst_one, PowerSeries.subst_mul hu,
    hsubst_nat 2, PowerSeries.subst_X hu, hsqrt_u] at hrel
  simp only [Nat.cast_ofNat] at hrel
  have hmulq := congrArg (q ^ 2 * ·) hrel
  have hqinv : q * PowerSeries.invOfUnit q 1 = 1 := PowerSeries.mul_invOfUnit q 1 hq0
  have hlhs :
      q ^ 2 * (2 * (1 + 3 * u) * (ex16InvGSeries ℚ).subst u) =
        2 * (1 + PowerSeries.X) * ((1 + PowerSeries.X ^ 3) * (ex16InvGSeries ℚ).subst u) := by
    calc
      q ^ 2 * (2 * (1 + 3 * u) * (ex16InvGSeries ℚ).subst u)
          = 2 * q * (q + 3 * (q * u)) * (ex16InvGSeries ℚ).subst u := by ring
      _ = 2 * q * (q + 3 * PowerSeries.X) * (ex16InvGSeries ℚ).subst u := by rw [hqu]
      _ = 2 * (1 + PowerSeries.X) * ((1 + PowerSeries.X ^ 3) * (ex16InvGSeries ℚ).subst u) := by
            dsimp [q]; ring
  have hrhs :
      q ^ 2 * (1 + 3 * u + (1 + 2 * u) * ((1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1)) =
        2 * (1 + PowerSeries.X) := by
    calc
      q ^ 2 * (1 + 3 * u + (1 + 2 * u) * ((1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1))
          = q * (q + 3 * (q * u)) +
              (q * PowerSeries.invOfUnit q 1) * (q + 2 * (q * u)) * (1 - PowerSeries.X ^ 2) := by
            ring
      _ = q * (q + 3 * PowerSeries.X) +
            1 * (q + 2 * PowerSeries.X) * (1 - PowerSeries.X ^ 2) := by rw [hqu, hqinv]
      _ = 2 * (1 + PowerSeries.X) := by dsimp [q]; ring
  rw [hlhs, hrhs] at hmulq
  have hu2 : IsUnit (2 * (1 + (PowerSeries.X : ℚ⟦X⟧))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_ofNat]
    norm_num
  refine hu2.mul_left_cancel ?_
  simpa only [mul_one] using hmulq

private def H16Mat : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∨ j = 0 then 0
    else if i = j then if i = 1 then 0 else 1
    else if i + 1 = j ∨ j + 1 = i then if i = 1 ∨ j = 1 then -1 else -2
    else if i + 2 = j ∨ j + 2 = i then 1
    else if i + 3 = j ∨ j + 3 = i then -1
    else 0

private def U16Mat : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i k ↦
    if i = k then 1
    else if i < 3 then 0
    else if i % 3 = 0 then
      if k + 2 = i then 1
      else if k + 1 = i then -1
      else if 6 ≤ i ∧ k + 3 = i then (((i / 3 : ℕ) : ℚ) - 1) / ((i / 3 : ℕ) : ℚ)
      else 0
    else if i % 3 = 1 then if k + 2 = i then 1 else 0
    else if k + 4 = i then 1 else 0

private def J16Mat : Matrix ℕ ℕ ℚ :=
  Matrix.of fun k l ↦
    if k = 0 ∧ l = 0 then 1
    else if k = 0 ∨ l = 0 then 0
    else if k % 3 = 1 ∧ l = k + 1 then -1
    else if k % 3 = 2 ∧ k = l + 1 then -1
    else if k % 3 = 2 ∧ k = l then 1
    else if k % 3 = 0 ∧ k = l then -(((k / 3 : ℕ) : ℚ) + 1) / ((k / 3 : ℕ) : ℚ)
    else 0

private theorem H16Mat_symm (i j : ℕ) : H16Mat i j = H16Mat j i := by
  dsimp [H16Mat]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem H16Mat_diagDiff_eq_zero_of_ge {i j : ℕ} (hi : 5 ≤ i) :
    diagDiff H16Mat i j = 0 := by
  rw [diagDiff_apply]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [H16Mat, show i ≠ 0 by omega]
  · rw [ite_eq_right (by omega)]
    rcases eq_or_ne j 1 with rfl | hj1
    · have h1 : H16Mat i 1 = 0 := by
        dsimp [H16Mat]; split_ifs <;> first | rfl | (exfalso; omega)
      have h2 : H16Mat (i - 1) 0 = 0 := by
        dsimp [H16Mat]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [h1, h2, sub_self]
    · dsimp [H16Mat]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)

private theorem H16Mat_eq_congr :
    let E16 : Combinatorics.RiordanArray ℚ :=
      { g := 1 + PowerSeries.X ^ 3
        f := PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X + PowerSeries.X ^ 2) 1
        isUnit_constantCoeff_g := by simp
        constantCoeff_f := by simp
        isUnit_coeff_one_f := by
          rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
          simp }
    riordanHankelCongr E16 (fun m ↦ PowerSeries.coeff m (ex16InvGSeries ℚ)) = H16Mat := by
  let q : ℚ⟦X⟧ := 1 - PowerSeries.X + PowerSeries.X ^ 2
  let E16 : Combinatorics.RiordanArray ℚ :=
    { g := 1 + PowerSeries.X ^ 3
      f := PowerSeries.X * PowerSeries.invOfUnit q 1
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp }
  have hmk :
      PowerSeries.mk (fun m ↦ PowerSeries.coeff m (ex16InvGSeries ℚ)) = ex16InvGSeries ℚ := by
    ext m; simp
  have hEf : E16.f = PowerSeries.X *
      PowerSeries.invOfUnit (1 + PowerSeries.C (-1 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) 1 := by
    dsimp [E16, q]
    simp [sub_eq_add_neg, add_assoc]
  have hP₁ : (1 + PowerSeries.C (-1 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) * E16.g =
      (1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 3) := by
    dsimp [E16]
    simp [sub_eq_add_neg, add_assoc]
  have hP₂ : (1 + PowerSeries.C (-1 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) *
      (E16.g * E16.f *
        (PowerSeries.mk fun m ↦ PowerSeries.coeff m (ex16InvGSeries ℚ)).subst E16.f) =
      PowerSeries.X := by
    have hq0 : PowerSeries.constantCoeff q = ((1 : ℚˣ) : ℚ) := by simp [q]
    have hqEf : q * E16.f = PowerSeries.X := by
      dsimp [E16]
      rw [← mul_assoc, mul_comm q PowerSeries.X, mul_assoc, PowerSeries.mul_invOfUnit q 1 hq0,
        mul_one]
    have hprod : E16.g * (ex16InvGSeries ℚ).subst E16.f = 1 := ex16InvGSeries_subst_rat
    have h1 : (1 + PowerSeries.C (-1 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) = q := by
      dsimp [q]; simp [sub_eq_add_neg, add_assoc]
    rw [h1, hmk]
    calc
      q * (E16.g * E16.f * (ex16InvGSeries ℚ).subst E16.f)
          = (q * E16.f) * (E16.g * (ex16InvGSeries ℚ).subst E16.f) := by ring
      _ = PowerSeries.X * 1 := by rw [hqEf, hprod]
      _ = PowerSeries.X := mul_one _
  refine riordanHankelCongr_eq_of_diagDiff_zero (-1) E16 hEf _
    ((1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 3)) PowerSeries.X
    hP₁ hP₂ H16Mat 5 ?_ ?_
  · intro i j hij
    rcases hij with hi | hj
    · exact H16Mat_diagDiff_eq_zero_of_ge hi
    · have hsym : diagDiff H16Mat i j = diagDiff H16Mat j i := by
        rw [diagDiff_apply, diagDiff_apply, H16Mat_symm i j]
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · omega
        · rw [H16Mat_symm (i - 1) (j - 1)]
      rw [hsym]
      exact H16Mat_diagDiff_eq_zero_of_ge hj
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, diagDiff_apply, H16Mat,
      Matrix.of_apply]
    norm_num
    ring

private theorem U16Mat_sub_eval {i d : ℕ} (hi : 6 ≤ i) :
    U16Mat i (i - d) =
      if d = 0 then 1
      else if i % 3 = 0 then
        if d = 1 then -1
        else if d = 2 then 1
        else if d = 3 then (((i / 3 : ℕ) : ℚ) - 1) / ((i / 3 : ℕ) : ℚ)
        else 0
      else if i % 3 = 1 then if d = 2 then 1 else 0
      else if d = 4 then 1 else 0 := by
  dsimp [U16Mat]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · simp only [show i ≠ i - d by omega, hd0, show ¬ i < 3 by omega, ↓reduceIte]
    by_cases hm0 : i % 3 = 0
    · simp only [hm0, ↓reduceIte]
      rcases eq_or_ne d 1 with rfl | hd1
      · simp [show ¬ i - 1 + 2 = i by omega, show i - 1 + 1 = i by omega]
      · rcases eq_or_ne d 2 with rfl | hd2
        · simp [show i - 2 + 2 = i by omega]
        · rcases eq_or_ne d 3 with rfl | hd3
          · simp [hi, show ¬ i - 3 + 2 = i by omega, show ¬ i - 3 + 1 = i by omega,
              show i - 3 + 3 = i by omega]
          · simp [hd1, hd2, hd3, show ¬ i - d + 2 = i by omega, show ¬ i - d + 1 = i by omega,
              show ¬ i - d + 3 = i by omega]
    · simp only [hm0, ↓reduceIte]
      by_cases hm1 : i % 3 = 1
      · simp only [hm1, ↓reduceIte]
        rcases eq_or_ne d 2 with rfl | hd2
        · simp [show i - 2 + 2 = i by omega]
        · simp [hd2, show ¬ i - d + 2 = i by omega]
      · simp only [hm1, ↓reduceIte]
        rcases eq_or_ne d 4 with rfl | hd4
        · simp [show i - 4 + 4 = i by omega]
        · simp [hd4, show ¬ i - d + 4 = i by omega]

private theorem J16Mat_eval_of_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    J16Mat a b =
      if a / 3 = b / 3 then
        if a % 3 = 0 ∧ b % 3 = 0 then -(((a / 3 : ℕ) : ℚ) + 1) / ((a / 3 : ℕ) : ℚ)
        else if a % 3 = 1 ∧ b % 3 = 2 then -1
        else if a % 3 = 2 ∧ b % 3 = 1 then -1
        else if a % 3 = 2 ∧ b % 3 = 2 then 1
        else 0
      else 0 := by
  dsimp [J16Mat]
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  simp only [ha0, hb0, and_false, or_self, ↓reduceIte]
  by_cases hdiv : a / 3 = b / 3
  · rw [ite_eq_left hdiv]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [ite_eq_right hdiv]
    split_ifs <;> first | rfl | (exfalso; omega)

private theorem H16Mat_eq_ltCongr_small_a {i j : ℕ} (hi : i < 6) (hj : j ≤ i) :
    (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1),
      if d₁ ≤ i ∧ d₂ ≤ j then U16Mat i (i - d₁) * J16Mat (i - d₁) (j - d₂) * U16Mat j (j - d₂)
      else 0) = H16Mat i j := by
  interval_cases i <;> interval_cases j <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      U16Mat, J16Mat, H16Mat, Matrix.of_apply]; norm_num)

private theorem H16Mat_eq_ltCongr_small_b {i j : ℕ} (hi6 : 6 ≤ i) (hi9 : i < 9) (hj : j ≤ i) :
    (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1),
      if d₁ ≤ i ∧ d₂ ≤ j then U16Mat i (i - d₁) * J16Mat (i - d₁) (j - d₂) * U16Mat j (j - d₂)
      else 0) = H16Mat i j := by
  interval_cases i <;> interval_cases j <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      U16Mat, J16Mat, H16Mat, Matrix.of_apply]; norm_num)

private theorem H16Mat_eq_ltCongr_small_c {i j : ℕ} (hi9 : 9 ≤ i) (hi11 : i < 11) (hj : j ≤ i) :
    (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1),
      if d₁ ≤ i ∧ d₂ ≤ j then U16Mat i (i - d₁) * J16Mat (i - d₁) (j - d₂) * U16Mat j (j - d₂)
      else 0) = H16Mat i j := by
  interval_cases i <;> interval_cases j <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      U16Mat, J16Mat, H16Mat, Matrix.of_apply]; norm_num)

private theorem H16Mat_eq_ltCongr : ltCongr U16Mat J16Mat = H16Mat := by
  have hU : ∀ i k, 4 < i - k → U16Mat i k = 0 := by
    intro i k hik; dsimp [U16Mat]; split_ifs <;> first | rfl | (exfalso; omega)
  have hJsym : ∀ k l, J16Mat k l = J16Mat l k := by
    intro k l
    by_cases hk0 : k = 0 <;> by_cases hl0 : l = 0
    · subst hk0 hl0; rfl
    · dsimp [J16Mat]; simp [hk0, hl0]
    · dsimp [J16Mat]; simp [hk0, hl0]
    · rw [J16Mat_eval_of_pos (by omega) (by omega), J16Mat_eval_of_pos (by omega) (by omega)]
      by_cases hq : k / 3 = l / 3
      · rw [ite_eq_left hq, ite_eq_left hq.symm, hq]
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [ite_eq_right hq, ite_eq_right (Ne.symm hq)]
  suffices hle : ∀ i j, j ≤ i → ltCongr U16Mat J16Mat i j = H16Mat i j by
    ext i j
    rcases le_or_gt j i with h | h
    · exact hle i j h
    · rw [ltCongr_symm hJsym i j, hle j i h.le, H16Mat_symm i j]
  intro i j hji
  rw [ltCongr_apply_of_bandwidth 4 hU i j]
  by_cases hi11 : i < 11
  · by_cases hi6 : i < 6
    · exact H16Mat_eq_ltCongr_small_a hi6 hji
    · by_cases hi9 : i < 9
      · exact H16Mat_eq_ltCongr_small_b (by omega) hi9 hji
      · exact H16Mat_eq_ltCongr_small_c (by omega) hi11 hji
  · by_cases hij6 : 6 ≤ i - j
    · have hj0 : ∀ d₁ ∈ Finset.range 5, ∀ d₂ ∈ Finset.range 5,
          (if d₁ ≤ i ∧ d₂ ≤ j then U16Mat i (i - d₁) * J16Mat (i - d₁) (j - d₂) * U16Mat j (j - d₂)
          else 0) = 0 := by
        intro d₁ hd₁ d₂ hd₂
        rw [Finset.mem_range] at hd₁ hd₂
        split_ifs with h
        · have hJ0 : J16Mat (i - d₁) (j - d₂) = 0 := by
            dsimp [J16Mat]; split_ifs <;> first | rfl | (exfalso; omega)
          rw [hJ0, mul_zero, zero_mul]
        · rfl
      have hH0 : H16Mat i j = 0 := by
        dsimp [H16Mat]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [hH0]
      exact Finset.sum_eq_zero fun d₁ hd₁ ↦ Finset.sum_eq_zero fun d₂ hd₂ ↦ hj0 d₁ hd₁ d₂ hd₂
    · let k := i / 3
      let r := i % 3
      let d := i - j
      have hk_def : i / 3 = k := rfl
      have hr_def : i % 3 = r := rfl
      have hd_def : i - j = d := rfl
      have hr3 : r < 3 := Nat.mod_lt i (by omega)
      have hk3 : 3 ≤ k := by omega
      have hk_ge : (3 : ℚ) ≤ k := by exact_mod_cast hk3
      have hk0 : (k : ℚ) ≠ 0 := by linarith
      have hkm1_0 : (k : ℚ) - 1 ≠ 0 := by linarith
      have hkm2_0 : (k : ℚ) - 2 ≠ 0 := by linarith
      have hd6 : d < 6 := by omega
      have hHval : H16Mat i j =
          if d = 0 then 1 else if d = 1 then -2 else if d = 2 then 1
          else if d = 3 then -1 else 0 := by
        dsimp [H16Mat]
        simp only [show i ≠ 0 by omega, show j ≠ 0 by omega, show i ≠ 1 by omega,
          show j ≠ 1 by omega, false_and, or_self, ↓reduceIte]
        interval_cases d <;> (split_ifs <;> first | rfl | (exfalso; omega))
      rw [hHval]
      have heval : ∀ d₁ d₂, d₁ ≤ 4 → d₂ ≤ 4 →
          (if d₁ ≤ i ∧ d₂ ≤ j then U16Mat i (i - d₁) * J16Mat (i - d₁) (j - d₂) * U16Mat j (j - d₂)
          else 0) =
            (if d₁ = 0 then 1
             else if r = 0 then
               if d₁ = 1 then -1 else if d₁ = 2 then 1
               else if d₁ = 3 then ((k : ℚ) - 1) / (k : ℚ) else 0
             else if r = 1 then if d₁ = 2 then 1 else 0
             else if d₁ = 4 then 1 else 0) *
            (if (9 + r - d₁) / 3 = (9 + r - (d + d₂)) / 3 then
               if (9 + r - d₁) % 3 = 0 ∧ (9 + r - (d + d₂)) % 3 = 0 then
                 -(((k : ℚ) - 3 + (((9 + r - d₁) / 3 : ℕ) : ℚ)) + 1) /
                   ((k : ℚ) - 3 + (((9 + r - d₁) / 3 : ℕ) : ℚ))
               else if (9 + r - d₁) % 3 = 1 ∧ (9 + r - (d + d₂)) % 3 = 2 then -1
               else if (9 + r - d₁) % 3 = 2 ∧ (9 + r - (d + d₂)) % 3 = 1 then -1
               else if (9 + r - d₁) % 3 = 2 ∧ (9 + r - (d + d₂)) % 3 = 2 then 1
               else 0
             else 0) *
            (if d₂ = 0 then 1
             else if (9 + r - d) % 3 = 0 then
               if d₂ = 1 then -1 else if d₂ = 2 then 1
               else if d₂ = 3 then
                 (((k : ℚ) - 3 + (((9 + r - d) / 3 : ℕ) : ℚ)) - 1) /
                   ((k : ℚ) - 3 + (((9 + r - d) / 3 : ℕ) : ℚ))
               else 0
             else if (9 + r - d) % 3 = 1 then if d₂ = 2 then 1 else 0
             else if d₂ = 4 then 1 else 0) := by
        intro d₁ d₂ hd₁ hd₂
        rw [ite_eq_left (by omega), U16Mat_sub_eval (by omega), U16Mat_sub_eval (by omega),
          J16Mat_eval_of_pos (by omega) (by omega)]
        have hid₁ : i - d₁ = 3 * k + r - d₁ := by omega
        have hj_eq : j = 3 * k + r - d := by omega
        have hjd₂ : j - d₂ = 3 * k + r - (d + d₂) := by omega
        have hmod : ∀ s ≤ 9, (3 * k + r - s) % 3 = (9 + r - s) % 3 := fun _ _ ↦ by omega
        have hdiv_eq : ((i - d₁) / 3 = (j - d₂) / 3) ↔
            ((9 + r - d₁) / 3 = (9 + r - (d + d₂)) / 3) := by omega
        have hdiv_cast : ∀ s ≤ 9,
            (((3 * k + r - s) / 3 : ℕ) : ℚ) = (k : ℚ) - 3 + (((9 + r - s) / 3 : ℕ) : ℚ) := by
          intro s hs
          rw [show (3 * k + r - s) / 3 = k - 3 + (9 + r - s) / 3 by omega,
            Nat.cast_add, Nat.cast_sub hk3]
          norm_num
        simp only [hdiv_eq]
        rw [hr_def, hk_def, hid₁, hjd₂, hj_eq,
          hmod d₁ (by omega), hmod (d + d₂) (by omega), hmod d (by omega),
          hdiv_cast d₁ (by omega), hdiv_cast d (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [heval 0 0 (by omega) (by omega), heval 0 1 (by omega) (by omega),
        heval 0 2 (by omega) (by omega), heval 0 3 (by omega) (by omega),
        heval 0 4 (by omega) (by omega), heval 1 0 (by omega) (by omega),
        heval 1 1 (by omega) (by omega), heval 1 2 (by omega) (by omega),
        heval 1 3 (by omega) (by omega), heval 1 4 (by omega) (by omega),
        heval 2 0 (by omega) (by omega), heval 2 1 (by omega) (by omega),
        heval 2 2 (by omega) (by omega), heval 2 3 (by omega) (by omega),
        heval 2 4 (by omega) (by omega), heval 3 0 (by omega) (by omega),
        heval 3 1 (by omega) (by omega), heval 3 2 (by omega) (by omega),
        heval 3 3 (by omega) (by omega), heval 3 4 (by omega) (by omega),
        heval 4 0 (by omega) (by omega), heval 4 1 (by omega) (by omega),
        heval 4 2 (by omega) (by omega), heval 4 3 (by omega) (by omega),
        heval 4 4 (by omega) (by omega)]
      have hd1 : (k : ℚ) - 3 + 1 ≠ 0 := by linarith
      have hd2 : (k : ℚ) - 3 + 2 ≠ 0 := by linarith
      have hd3 : (k : ℚ) - 3 + 3 ≠ 0 := by linarith
      interval_cases r <;> interval_cases d <;>
        first | (norm_num; done) | (norm_num; field_simp; ring)

private theorem det_J16Mat_leadPrincipal (n : ℕ) :
    (J16Mat.leadPrincipal n).det =
      match n % 3 with
      | 0 => ((n / 3 : ℕ) : ℚ) + 1
      | 1 => 0
      | _ => -(((n / 3 : ℕ) : ℚ) + 1) := by
  let S : ℕ → ℚ := fun m ↦
    match m % 3 with
    | 0 => ((m / 3 : ℕ) : ℚ) + 1
    | 1 => 0
    | _ => -(((m / 3 : ℕ) : ℚ) + 1)
  change (J16Mat.leadPrincipal n).det = S n
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · simp [J16Mat, S]
    · simp only [S]; rw [Matrix.det_fin_two]; simp [J16Mat]
    · have h2 : (J16Mat.leadPrincipal 2).det = -1 := by
        rw [Matrix.det_fin_three]
        simp [J16Mat]
      simpa [S] using h2
  · let k := n / 3
    let r := n % 3
    have hnr : n = 3 * k + r := (Nat.div_add_mod n 3).symm
    have hr3 : r < 3 := Nat.mod_lt n (by omega)
    have hk1 : 1 ≤ k := by omega
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hprefix : ∀ (m b : ℕ) (p : Fin (m + 1) → Prop) [DecidablePred p],
        (∀ i : Fin (m + 1), p i ↔ i.1 < b + 1) → b ≤ m →
        (Matrix.toSquareBlockProp (J16Mat.leadPrincipal m) p).det =
          (J16Mat.leadPrincipal b).det := by
      intro m b p _ hp hbm
      let e : {i : Fin (m + 1) // p i} ≃ Fin (b + 1) :=
        { toFun := fun i ↦ ⟨i.1.1, (hp i.1).mp i.2⟩
          invFun := fun j ↦ ⟨⟨j.1, by omega⟩, (hp ⟨j.1, by omega⟩).mpr j.2⟩
          left_inv := fun ⟨i, _⟩ ↦ by ext; rfl
          right_inv := fun j ↦ by ext; rfl }
      rw [← Matrix.det_reindex_self e]
      congr 1
    interval_cases r
    · have hne : n = 3 * k := by omega
      have hsplit : (J16Mat.leadPrincipal n).det =
          (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n)
            fun i : Fin (n + 1) ↦ i.1 < 3 * k).det *
            (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n)
              fun i : Fin (n + 1) ↦ ¬ i.1 < 3 * k).det := by
        refine Matrix.twoBlockTriangular_det' _ (fun i : Fin (n + 1) ↦ i.1 < 3 * k) ?_
        intro i hi j hj
        rw [Matrix.leadPrincipal_apply]
        dsimp [J16Mat]
        split_ifs <;> first | rfl | (exfalso; omega)
      have htop := hprefix n (3 * k - 1) (fun i : Fin (n + 1) ↦ i.1 < 3 * k)
        (fun i ↦ by rw [show 3 * k - 1 + 1 = 3 * k by omega]) (by omega)
      have hbot : (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n)
          fun i : Fin (n + 1) ↦ ¬ i.1 < 3 * k).det = J16Mat (3 * k) (3 * k) := by
        let e : {i : Fin (n + 1) // ¬ i.1 < 3 * k} ≃ Fin 1 :=
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ ⟨⟨3 * k, by omega⟩, by dsimp; omega⟩
            left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
            right_inv := fun x ↦ (Fin.eq_zero x).symm }
        rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
        rfl
      have hih := ih (3 * k - 1) (by omega)
      have hS_prev : S (3 * k - 1) = -(k : ℚ) := by
        have hmod : (3 * k - 1) % 3 = 2 := by omega
        have hdiv : (3 * k - 1) / 3 = k - 1 := by omega
        dsimp [S]
        rw [hmod, hdiv]
        change -(((k - 1 : ℕ) : ℚ) + 1) = -(k : ℚ)
        rw [hkm1]
        ring
      have hJkk : J16Mat (3 * k) (3 * k) = -(((k : ℚ) + 1) / (k : ℚ)) := by
        rw [J16Mat_eval_of_pos (by omega) (by omega)]
        simp [show (3 * k) / 3 = k by omega, show (3 * k) % 3 = 0 by omega]
        ring
      rw [hsplit, htop, hbot, hih, hS_prev, hJkk]
      have hSn : S n = (k : ℚ) + 1 := by
        dsimp [S]
        rw [hne, show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by omega]
        rfl
      rw [hSn]
      field_simp
    · have hne : n = 3 * k + 1 := by omega
      have hsplit : (J16Mat.leadPrincipal n).det =
          (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n) fun i : Fin (n + 1) ↦ i.1 < n).det *
            (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n)
              fun i : Fin (n + 1) ↦ ¬ i.1 < n).det := by
        refine Matrix.twoBlockTriangular_det' _ (fun i : Fin (n + 1) ↦ i.1 < n) ?_
        intro i hi j hj
        rw [Matrix.leadPrincipal_apply]
        dsimp [J16Mat]
        split_ifs <;> first | rfl | (exfalso; omega)
      have hbot : (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n)
          fun i : Fin (n + 1) ↦ ¬ i.1 < n).det = J16Mat n n := by
        let e : {i : Fin (n + 1) // ¬ i.1 < n} ≃ Fin 1 :=
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ ⟨⟨n, by omega⟩, by dsimp; omega⟩
            left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
            right_inv := fun x ↦ (Fin.eq_zero x).symm }
        rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
        rfl
      have hJnn : J16Mat n n = 0 := by
        rw [hne, J16Mat_eval_of_pos (by omega) (by omega)]
        simp [show (3 * k + 1) % 3 = 1 by omega]
      have hSn : S n = 0 := by
        dsimp [S]
        rw [hne, show (3 * k + 1) % 3 = 1 by omega]
        rfl
      rw [hsplit, hbot, hJnn, mul_zero, hSn]
    · have hne : n = 3 * k + 2 := by omega
      have hsplit : (J16Mat.leadPrincipal n).det =
          (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n)
            fun i : Fin (n + 1) ↦ i.1 < 3 * k + 1).det *
          (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n)
            fun i : Fin (n + 1) ↦ ¬ i.1 < 3 * k + 1).det := by
        refine Matrix.twoBlockTriangular_det' _ (fun i : Fin (n + 1) ↦ i.1 < 3 * k + 1) ?_
        intro i hi j hj
        rw [Matrix.leadPrincipal_apply]
        dsimp [J16Mat]
        split_ifs <;> first | rfl | (exfalso; omega)
      have htop := hprefix n (3 * k) (fun i : Fin (n + 1) ↦ i.1 < 3 * k + 1)
        (fun _ ↦ Iff.rfl) (by omega)
      have hbot : (Matrix.toSquareBlockProp (J16Mat.leadPrincipal n)
          fun i : Fin (n + 1) ↦ ¬ i.1 < 3 * k + 1).det =
            J16Mat (3 * k + 1) (3 * k + 1) * J16Mat (3 * k + 2) (3 * k + 2) -
              J16Mat (3 * k + 1) (3 * k + 2) * J16Mat (3 * k + 2) (3 * k + 1) := by
        let e : {i : Fin (n + 1) // ¬ i.1 < 3 * k + 1} ≃ Fin 2 :=
          { toFun := fun i ↦ ⟨i.1.1 - (3 * k + 1), by omega⟩
            invFun := fun x ↦ ⟨⟨3 * k + 1 + x.1, by omega⟩, by dsimp; omega⟩
            left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
            right_inv := fun x ↦ by ext; simp }
        rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
        rfl
      have hih := ih (3 * k) (by omega)
      have hS_prev : S (3 * k) = (k : ℚ) + 1 := by
        dsimp [S]
        rw [show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by omega]
        rfl
      have h11 : J16Mat (3 * k + 1) (3 * k + 1) = 0 := by
        rw [J16Mat_eval_of_pos (by omega) (by omega)]
        simp [show (3 * k + 1) % 3 = 1 by omega]
      have h22 : J16Mat (3 * k + 2) (3 * k + 2) = 1 := by
        rw [J16Mat_eval_of_pos (by omega) (by omega)]
        simp [show (3 * k + 2) % 3 = 2 by omega]
      have h12 : J16Mat (3 * k + 1) (3 * k + 2) = -1 := by
        rw [J16Mat_eval_of_pos (by omega) (by omega)]
        simp [show (3 * k + 1) / 3 = k by omega, show (3 * k + 2) / 3 = k by omega,
          show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 2) % 3 = 2 by omega]
      have h21 : J16Mat (3 * k + 2) (3 * k + 1) = -1 := by
        rw [J16Mat_eval_of_pos (by omega) (by omega)]
        simp [show (3 * k + 1) / 3 = k by omega, show (3 * k + 2) / 3 = k by omega,
          show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 2) % 3 = 2 by omega]
      have hSn : S n = -((k : ℚ) + 1) := by
        dsimp [S]
        rw [hne, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega]
        rfl
      rw [hsplit, htop, hbot, hih, hS_prev, h11, h22, h12, h21, hSn]
      ring

/-- **Hankel Transform of the `3`-Banded Cubic Sequence**:
for every `n : ℕ`, the `n`-th Hankel determinant of `ex16InvGInt` (`[1, 0, 0, -1, 3, -9, ...]`)
equals `match n % 3 with | 0 => (n / 3 : ℤ) + 1 | 1 => 0 | _ => -((n / 3 : ℤ) + 1)`, i.e.
`1, 0, -1, 2, 0, -2, 3, 0, -3, 4, 0, -4, ...`. -/
theorem hankelTransform_ex16InvGInt (n : ℕ) :
    hankelTransform ex16InvGInt n =
      match n % 3 with
      | 0 => ((n / 3 : ℕ) : ℤ) + 1
      | 1 => 0
      | _ => -(((n / 3 : ℕ) : ℤ) + 1) := by
  apply Int.cast_injective (α := ℚ)
  have hmap := map_hankelTransform (Int.castRingHom ℚ) ex16InvGInt n
  simp only [Int.coe_castRingHom] at hmap
  rw [hmap]
  have hcast : ∀ m : ℕ, (ex16InvGInt m : ℚ) = PowerSeries.coeff m (ex16InvGSeries ℚ) := by
    intro m
    rw [ex16InvGInt_def, ← map_ex16InvGSeries (Int.castRingHom ℚ), PowerSeries.coeff_map]
    rfl
  simp_rw [hcast]
  let E16 : Combinatorics.RiordanArray ℚ :=
    { g := 1 + PowerSeries.X ^ 3
      f := PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X + PowerSeries.X ^ 2) 1
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp }
  have hE16₀ : E16.IsNormalized := by simp [E16, Combinatorics.RiordanArray.isNormalized_iff]
  have hE16₁ : PowerSeries.coeff 1 E16.f = 1 := by
    dsimp [E16]
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  rw [hankelTransform_eq_det_riordanHankelCongr E16 hE16₀ hE16₁, H16Mat_eq_congr,
    ← H16Mat_eq_ltCongr, det_leadPrincipal_ltCongr _ _ n, det_J16Mat_leadPrincipal n]
  · rcases Nat.mod_lt n (by omega : 0 < 3) with hn3
    interval_cases hmod : n % 3 <;> push_cast <;> rfl
  · intro i k hik
    dsimp [U16Mat]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro i
    dsimp [U16Mat]
    simp

/-- First `17` terms of `hankelTransform ex16InvGInt`:
`[1, 0, -1, 2, 0, -2, 3, 0, -3, 4, 0, -4, 5, 0, -5, 6, 0]`. -/
theorem hankelTransform_ex16InvGInt_initial_coeffs :
    List.map (hankelTransform ex16InvGInt)
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] =
      [1, 0, -1, 2, 0, -2, 3, 0, -3, 4, 0, -4, 5, 0, -5, 6, 0] := by
  simp only [List.map, hankelTransform_ex16InvGInt]
  decide

end Papers.arxiv_2505_16718
