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

public import Mathlib.RingTheory.PowerSeries.Catalan
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2505_16718.HankelTransforms

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Alternating Central-Binomial Series and Hankel Transforms (`4`-Banded `1`-Entry Case)

This module formalizes the inverse generating-series formulas, central-binomial identities, and the
first four exact Hankel determinant transforms for the `4`-banded `1`-entry production matrix
example in Section 9 of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan matrices and lattice
paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- **Inverse generating series and binomial characterizations**:
  `Papers.arxiv_2505_16718.ex17ASeq`, `Papers.arxiv_2505_16718.ex17ASeries`,
  `Papers.arxiv_2505_16718.ex17InvGSeries`, `Papers.arxiv_2505_16718.ex17InvFSeries`,
  `Papers.arxiv_2505_16718.ex17GSeq`, `Papers.arxiv_2505_16718.ex17ASeries_eq_posSqrt`,
  `Papers.arxiv_2505_16718.ex17InvGSeries_eq_posSqrt`,
  `Papers.arxiv_2505_16718.ex17InvFSeries_eq_posSqrt`,
  `Papers.arxiv_2505_16718.ex17ASeq_initial_coeffs`,
  `Papers.arxiv_2505_16718.ex17GSeq_initial_coeffs`,
  `Papers.arxiv_2505_16718.ex17GSeq_add_two`,
  `Papers.arxiv_2505_16718.abs_ex17GSeq_add_two`.
- **Exact Hankel transforms of `a_n`, `a_{n+1}`, `a_{n+2}`, and `0, a_0, a_1, ...`**:
  `Papers.arxiv_2505_16718.hankelTransform_ex17ASeq`,
  `Papers.arxiv_2505_16718.hankelTransform_ex17ASeq_add_one`,
  `Papers.arxiv_2505_16718.hankelTransform_ex17ASeq_add_two`,
  `Papers.arxiv_2505_16718.hankelTransform_ex17ASeq_prepend_zero`.

## Source correspondence

- Section 9, Example 20 (lines 1258–1265): `ex17ASeq`, `ex17ASeries`, `ex17InvGSeries`,
  `ex17InvFSeries`, `ex17GSeq`, `ex17ASeries_eq_posSqrt`, `ex17InvGSeries_eq_posSqrt`,
  `ex17InvFSeries_eq_posSqrt`, `ex17ASeq_initial_coeffs`, `ex17GSeq_initial_coeffs`,
  `ex17GSeq_add_two`, `abs_ex17GSeq_add_two`, `hankelTransform_ex17ASeq`,
  `hankelTransform_ex17ASeq_add_one`, `hankelTransform_ex17ASeq_add_two`,
  `hankelTransform_ex17ASeq_prepend_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-- Alternating central-binomial sequence `ex17ASeq 0 = 1`,
`ex17ASeq (m + 1) = (-1)^(m + 1) * choose m (m / 2)` (`1, -1, 1, -2, 3, -6, 10, -20, ...`). -/
def ex17ASeq : ℕ → ℤ
  | 0 => 1
  | m + 1 => (-1 : ℤ) ^ (m + 1) * (m.choose (m / 2) : ℤ)

/-- Pattern-matching characterization of `ex17ASeq`. -/
theorem ex17ASeq_def (m : ℕ) :
    ex17ASeq m =
      match m with
      | 0 => 1
      | k + 1 => (-1 : ℤ) ^ (k + 1) * (k.choose (k / 2) : ℤ) := by
  cases m <;> rfl

/-- Generating series `ex17ASeries R = ∑ m, (ex17ASeq m : R) * Xᵐ`. -/
def ex17ASeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (ex17ASeq m : R)

/-- Unfolding formula for `ex17ASeries`. -/
theorem ex17ASeries_def (R : Type*) [CommRing R] :
    ex17ASeries R = PowerSeries.mk fun m ↦ (ex17ASeq m : R) :=
  rfl

/-- Coefficient evaluation for `ex17ASeries`. -/
@[simp, grind =]
theorem coeff_ex17ASeries (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m (ex17ASeries R) = (ex17ASeq m : R) :=
  PowerSeries.coeff_mk m _

/-- Constant coefficient of `ex17ASeries R` is `1`. -/
@[simp]
theorem constantCoeff_ex17ASeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (ex17ASeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ex17ASeries, ex17ASeq_def]
  simp

/-- Naturality of `ex17ASeries` under ring homomorphisms. -/
@[simp]
theorem map_ex17ASeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ex17ASeries R).map φ = ex17ASeries S := by
  ext m
  simp

private theorem two_mul_choose_odd (k : ℕ) :
    (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]
    congr 1
    omega
  have hpas : (2 * k + 2).choose (k + 1) =
      (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
    Nat.choose_succ_succ (2 * k + 1) k
  rw [hpas, hsym]
  omega

private theorem ex17ASeries_sq_int :
    (2 * (1 + 2 * PowerSeries.X) * ex17ASeries ℤ - (1 + 2 * PowerSeries.X)) ^ 2 =
      1 - 4 * PowerSeries.X ^ 2 := by
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_ex17ASeries]
  let C2 : ℚ⟦X⟧ :=
    ((PowerSeries.catalanSeries).map (Nat.castRingHom ℚ)).subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)
  have hC2_sq : PowerSeries.X ^ 2 * C2 ^ 2 + 1 = C2 := by
    have hmap :
        ((PowerSeries.catalanSeries).map (Nat.castRingHom ℚ)) ^ 2 * PowerSeries.X + 1 =
          (PowerSeries.catalanSeries).map (Nat.castRingHom ℚ) := by
      have hm := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
        PowerSeries.catalanSeries_sq_mul_X_add_one
      simpa only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] using hm
    have hs : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℚ⟦X⟧) :=
      .of_constantCoeff_zero' (by simp)
    have h := congrArg (fun f : ℚ⟦X⟧ ↦ f.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)) hmap
    rw [PowerSeries.subst_add hs, PowerSeries.subst_one, PowerSeries.subst_mul hs,
      PowerSeries.subst_pow hs, PowerSeries.subst_X hs] at h
    dsimp [C2]
    linear_combination h
  have hC2_coeff : ∀ m : ℕ, PowerSeries.coeff m C2 =
      if m % 2 = 0 then (catalan (m / 2) : ℚ) else 0 := by
    intro m
    dsimp only [C2]
    have hx2 : PowerSeries.constantCoeff (PowerSeries.X ^ 2 : ℚ⟦X⟧) = 0 := by simp
    rw [PowerSeries.coeff_subst_eq_sum_range _ hx2 m]
    have hterm : ∀ k : ℕ,
        PowerSeries.coeff k ((PowerSeries.catalanSeries).map (Nat.castRingHom ℚ)) •
          PowerSeries.coeff m ((PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ k) =
        if m = 2 * k then (catalan k : ℚ) else 0 := by
      intro k
      rw [← pow_mul, mul_comm 2 k, PowerSeries.coeff_X_pow, PowerSeries.coeff_map,
        PowerSeries.catalanSeries_coeff, Nat.coe_castRingHom, smul_eq_mul]
      split_ifs with h1 <;> simp
    simp_rw [hterm]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [ite_eq_right (by omega)]
      · intro hk
        exact False.elim (hk (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right (by omega)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right (by omega)]
  have hA_eq : (1 + 2 * PowerSeries.X) * ex17ASeries ℚ =
      1 + PowerSeries.X - PowerSeries.X ^ 2 * C2 := by
    ext m
    rw [show (1 + 2 * (PowerSeries.X : ℚ⟦X⟧)) * ex17ASeries ℚ =
        ex17ASeries ℚ + PowerSeries.C 2 * (PowerSeries.X * ex17ASeries ℚ) by
          simp [map_ofNat]; ring,
      map_add, PowerSeries.coeff_C_mul]
    rcases m with _ | m
    · simp [ex17ASeq_def]
    · rw [PowerSeries.coeff_succ_X_mul, coeff_ex17ASeries, coeff_ex17ASeries]
      rw [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow_mul']
      rcases m with _ | m
      · simp [ex17ASeq_def]; norm_num
      · simp only [show m + 1 + 1 ≠ 0 by omega, show m + 1 + 1 ≠ 1 by omega, ↓reduceIte,
          add_zero, show 2 ≤ m + 1 + 1 by omega, show m + 1 + 1 - 2 = m by omega, hC2_coeff]
        rw [ex17ASeq_def, ex17ASeq_def]
        dsimp only
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · have hmod : (2 * k) % 2 = 0 := by omega
          have hdiv : (2 * k) / 2 = k := by omega
          have hdiv1 : (2 * k + 1) / 2 = k := by omega
          have hcat := succ_mul_catalan_eq_centralBinom k
          have hdiv2 : ((2 * k).choose k : ℚ) = ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) := by
            exact_mod_cast (by simpa [Nat.centralBinom_eq_two_mul_choose, mul_comm] using hcat.symm)
          have hid : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
            have h := Nat.add_one_mul_choose_eq (2 * k) k
            have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
              rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]
              congr 1; omega
            rw [hsym] at h
            nlinarith
          have hidQ : ((2 * k + 1).choose k : ℚ) =
              (2 * (k : ℚ) + 1) * (catalan k : ℚ) := by
            have : (((k + 1) * (2 * k + 1).choose k : ℕ) : ℚ) =
                (((2 * k + 1) * ((k + 1) * catalan k) : ℕ) : ℚ) := by
              congr 1
              rw [hid, ← Nat.centralBinom_eq_two_mul_choose, succ_mul_catalan_eq_centralBinom]
            push_cast at this
            have hk1 : (k : ℚ) + 1 ≠ 0 := by linarith
            exact mul_left_cancel₀ hk1 (by linear_combination this)
          simp only [hmod, ↓reduceIte, hdiv, hdiv1, zero_sub, Int.cast_mul, Int.cast_pow,
            Int.cast_neg, Int.cast_one, Int.cast_natCast]
          rw [Even.neg_one_pow ⟨k + 1, by omega⟩, Odd.neg_one_pow ⟨k, by omega⟩, hidQ, hdiv2]
          push_cast
          ring
        · have hmod : (2 * k + 1) % 2 = 1 := by omega
          have hdiv1 : (2 * k + 1) / 2 = k := by omega
          have hdiv2 : (2 * k + 2) / 2 = k + 1 := by omega
          have hcb : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k :=
            two_mul_choose_odd k
          simp only [hmod, one_ne_zero, ↓reduceIte, sub_zero, hdiv1, hdiv2, Int.cast_mul,
            Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
          rw [Odd.neg_one_pow ⟨k + 1, by omega⟩, Even.neg_one_pow ⟨k + 1, by omega⟩, hcb]
          push_cast
          ring
  calc
    (2 * (1 + 2 * PowerSeries.X) * ex17ASeries ℚ - (1 + 2 * PowerSeries.X)) ^ 2
        = (2 * ((1 + 2 * PowerSeries.X) * ex17ASeries ℚ) - (1 + 2 * PowerSeries.X)) ^ 2 := by ring
    _ = (2 * (1 + PowerSeries.X - PowerSeries.X ^ 2 * C2) - (1 + 2 * PowerSeries.X)) ^ 2 := by
          rw [hA_eq]
    _ = 1 - 4 * PowerSeries.X ^ 2 * C2 +
          4 * PowerSeries.X ^ 2 * (PowerSeries.X ^ 2 * C2 ^ 2 + 1) - 4 * PowerSeries.X ^ 2 := by
          ring
    _ = 1 - 4 * PowerSeries.X ^ 2 := by rw [hC2_sq]; ring

/-- Exact `posSqrt` formula for `ex17ASeries`:
`2 * (1 + 2 * X) * ex17ASeries R = 1 + 2 * X + posSqrt (1 - 4 * X ^ 2)`. -/
theorem ex17ASeries_eq_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * (1 + 2 * PowerSeries.X) * ex17ASeries R =
      1 + 2 * PowerSeries.X + PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
  have hsqrt :
      2 * (1 + 2 * PowerSeries.X) * ex17ASeries R - (1 + 2 * PowerSeries.X) =
        PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2 : R⟦X⟧) := by
    refine PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_
    · simp [map_ofNat]
      ring
    · have hm := congrArg (PowerSeries.map (Int.castRingHom R)) ex17ASeries_sq_int
      simpa [map_ofNat] using hm
  linear_combination hsqrt

/-- Exact `posSqrt` formula for `X * ex17ASeries R`:
`2 * (1 + 2 * X) * (X * ex17ASeries R) = X * (1 + 2 * X + posSqrt (1 - 4 * X ^ 2))`. -/
theorem ex17InvFSeries_eq_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * (1 + 2 * PowerSeries.X) * (PowerSeries.X * ex17ASeries R) =
      PowerSeries.X *
        (1 + 2 * PowerSeries.X + PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2)) := by
  calc
    2 * (1 + 2 * PowerSeries.X) * (PowerSeries.X * ex17ASeries R)
        = PowerSeries.X * (2 * (1 + 2 * PowerSeries.X) * ex17ASeries R) := by ring
    _ = PowerSeries.X *
          (1 + 2 * PowerSeries.X + PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2)) := by
          rw [ex17ASeries_eq_posSqrt]

/-- Initial terms `1, -1, 1, -2, 3, -6, 10, -20, 35, -70, 126` of `ex17ASeq`. -/
theorem ex17ASeq_initial_coeffs :
    List.map ex17ASeq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
      [1, -1, 1, -2, 3, -6, 10, -20, 35, -70, 126] := by
  simp only [List.map, ex17ASeq_def]
  decide

/-- Column-`0` generating series of `(f(X)/X, X(1 + f(X)))⁻¹`:
over any commutative ring `R`, defined integrally as `(1 + X) * ex17ASeries R - X`. -/
noncomputable def ex17InvGSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  (1 + PowerSeries.X) * ex17ASeries R - PowerSeries.X

/-- Unfolding formula for `ex17InvGSeries`. -/
theorem ex17InvGSeries_def (R : Type*) [CommRing R] :
    ex17InvGSeries R = (1 + PowerSeries.X) * ex17ASeries R - PowerSeries.X :=
  rfl

/-- Multiplier generating series `X * ex17ASeries R` of `(f(X)/X, X(1 + f(X)))⁻¹`. -/
noncomputable def ex17InvFSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * ex17ASeries R

/-- Unfolding formula for `ex17InvFSeries`. -/
theorem ex17InvFSeries_def (R : Type*) [CommRing R] :
    ex17InvFSeries R = PowerSeries.X * ex17ASeries R :=
  rfl

/-- Constant coefficient of `ex17InvGSeries R` is `1`. -/
@[simp]
theorem constantCoeff_ex17InvGSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (ex17InvGSeries R) = 1 := by
  simp [ex17InvGSeries_def]

/-- Constant coefficient of `ex17InvFSeries R` is `0`. -/
@[simp]
theorem constantCoeff_ex17InvFSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (ex17InvFSeries R) = 0 := by
  simp [ex17InvFSeries_def]

/-- Linear coefficient `[X¹] ex17InvFSeries R = 1`. -/
@[simp]
theorem coeff_one_ex17InvFSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (ex17InvFSeries R) = 1 := by
  rw [ex17InvFSeries_def, PowerSeries.coeff_succ_X_mul 0,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_ex17ASeries]

/-- Naturality of `ex17InvGSeries` under ring homomorphisms. -/
@[simp]
theorem map_ex17InvGSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ex17InvGSeries R).map φ = ex17InvGSeries S := by
  simp [ex17InvGSeries_def]

/-- Naturality of `ex17InvFSeries` under ring homomorphisms. -/
@[simp]
theorem map_ex17InvFSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ex17InvFSeries R).map φ = ex17InvFSeries S := by
  simp [ex17InvFSeries_def]

/-- Exact `posSqrt` formula for `ex17InvGSeries`:
`2 * (1 + 2 * X) * ex17InvGSeries R = 1 + X - 2 * X ^ 2 + (1 + X) * posSqrt (1 - 4 * X ^ 2)`. -/
theorem ex17InvGSeries_eq_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * (1 + 2 * PowerSeries.X) * ex17InvGSeries R =
      1 + PowerSeries.X - 2 * PowerSeries.X ^ 2 +
        (1 + PowerSeries.X) * PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
  calc
    2 * (1 + 2 * PowerSeries.X) * ex17InvGSeries R
        = (1 + PowerSeries.X) * (2 * (1 + 2 * PowerSeries.X) * ex17ASeries R) -
            2 * (1 + 2 * PowerSeries.X) * PowerSeries.X := by
          rw [ex17InvGSeries_def]; ring
    _ = (1 + PowerSeries.X) *
          (1 + 2 * PowerSeries.X + PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2)) -
            2 * (1 + 2 * PowerSeries.X) * PowerSeries.X := by
          rw [ex17ASeries_eq_posSqrt]
    _ = 1 + PowerSeries.X - 2 * PowerSeries.X ^ 2 +
          (1 + PowerSeries.X) * PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
          ring

/-- Integer coefficient sequence `ex17GSeq m := [Xᵐ] ex17InvGSeries ℤ`. -/
noncomputable def ex17GSeq (m : ℕ) : ℤ :=
  PowerSeries.coeff m (ex17InvGSeries ℤ)

/-- Unfolding formula for `ex17GSeq`. -/
theorem ex17GSeq_def (m : ℕ) : ex17GSeq m = PowerSeries.coeff m (ex17InvGSeries ℤ) := rfl

/-- Explicit recurrence `ex17GSeq 0 = 1`, `ex17GSeq 1 = -1`,
`ex17GSeq (m + 2) = ex17ASeq (m + 2) + ex17ASeq (m + 1)`. -/
theorem ex17GSeq_eq (m : ℕ) :
    ex17GSeq m =
      match m with
      | 0 => 1
      | 1 => -1
      | k + 2 => ex17ASeq (k + 2) + ex17ASeq (k + 1) := by
  rw [ex17GSeq_def, ex17InvGSeries_def]
  rcases m with _ | _ | k
  · simp
  · simp [ex17ASeq_def, add_mul, PowerSeries.coeff_X]
  · rw [map_sub, PowerSeries.coeff_X, ite_eq_right (by omega), sub_zero, add_mul, one_mul,
      map_add, PowerSeries.coeff_succ_X_mul, coeff_ex17ASeries, coeff_ex17ASeries]
    rfl

/-- Initial terms `1, -1, 0, -1, 1, -3, 4, -10, 15, -35, 56` of `ex17GSeq`. -/
theorem ex17GSeq_initial_coeffs :
    List.map ex17GSeq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
      [1, -1, 0, -1, 1, -3, 4, -10, 15, -35, 56] := by
  simp only [List.map, ex17GSeq_eq, ex17ASeq_def]
  decide

/-- Exact binomial formula for `ex17GSeq (m + 2)` (`m ≥ 1`):
`ex17GSeq (m + 2) = (-1)^m * choose m ((m - 1) / 2)`. -/
theorem ex17GSeq_add_two {m : ℕ} (hm : 1 ≤ m) :
    ex17GSeq (m + 2) = (-1 : ℤ) ^ m * (m.choose ((m - 1) / 2) : ℤ) := by
  rw [ex17GSeq_eq]
  change ex17ASeq (m + 2) + ex17ASeq (m + 1) = _
  rw [ex17ASeq_def, ex17ASeq_def]
  rcases Nat.even_or_odd' (m - 1) with ⟨k, hk | hk⟩
  · have hm_eq : m = 2 * k + 1 := by omega
    subst hm_eq
    have h1 : (2 * k + 2) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have hsub : (2 * k + 1 - 1) / 2 = k := by omega
    have hp1 : (-1 : ℤ) ^ (2 * k + 3) = -1 := Odd.neg_one_pow ⟨k + 1, by omega⟩
    have hp2 : (-1 : ℤ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
    have hp3 : (-1 : ℤ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, by omega⟩
    dsimp only
    rw [h1, h2, hsub, hp1, hp2, hp3, two_mul_choose_odd k]
    push_cast
    ring
  · have hm_eq : m = 2 * k + 2 := by omega
    subst hm_eq
    have h1 : (2 * k + 3) / 2 = k + 1 := by omega
    have h2 : (2 * k + 2) / 2 = k + 1 := by omega
    have hsub : (2 * k + 2 - 1) / 2 = k := by omega
    have hp1 : (-1 : ℤ) ^ (2 * k + 4) = 1 := Even.neg_one_pow ⟨k + 2, by omega⟩
    have hp2 : (-1 : ℤ) ^ (2 * k + 3) = -1 := Odd.neg_one_pow ⟨k + 1, by omega⟩
    have hp3 : (-1 : ℤ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
    have hpas : (2 * k + 3).choose (k + 1) = (2 * k + 2).choose k + (2 * k + 2).choose (k + 1) :=
      Nat.choose_succ_succ (2 * k + 2) k
    dsimp only
    rw [h1, h2, hsub, hp1, hp2, hp3, hpas]
    push_cast
    ring

/-- Unsigned binomial formula (`OEIS A037952`):
`|ex17GSeq (m + 2)| = choose m ((m - 1) / 2)` for every `m ≥ 1`. -/
theorem abs_ex17GSeq_add_two {m : ℕ} (hm : 1 ≤ m) :
    Int.natAbs (ex17GSeq (m + 2)) = m.choose ((m - 1) / 2) := by
  rw [ex17GSeq_add_two hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_natCast]

/-- Auxiliary Riordan array `(1 + X, X / (1 + X²))` over `ℚ`. -/
noncomputable def ex17RiordanBase : Combinatorics.RiordanArray ℚ where
  g := 1 + PowerSeries.X
  f := PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp

/-- Auxiliary Riordan array `((1 + X) / (1 + X²), X / (1 + X²))` over `ℚ`. -/
noncomputable def ex17RiordanDiv : Combinatorics.RiordanArray ℚ where
  g := (1 + PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1
  f := PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp

/-- Auxiliary Riordan array `((1 + X)(1 + X²), X / (1 + X²))` over `ℚ`. -/
noncomputable def ex17RiordanProd : Combinatorics.RiordanArray ℚ where
  g := (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)
  f := PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp

/-- Substitution identity `(1 + X) * ex17ASeries(X / (1 + X²)) = 1` over `ℚ`. -/
theorem ex17ASeries_subst_fE :
    (1 + PowerSeries.X) * (ex17ASeries ℚ).subst ex17RiordanBase.f = 1 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let q : ℚ⟦X⟧ := 1 + PowerSeries.X ^ 2
  have hq0 : PowerSeries.constantCoeff q = ((1 : ℚˣ) : ℚ) := by simp [q]
  let fE : ℚ⟦X⟧ := ex17RiordanBase.f
  have hf0 : PowerSeries.constantCoeff fE = 0 := ex17RiordanBase.constantCoeff_f
  have hf : PowerSeries.HasSubst fE := .of_constantCoeff_zero' hf0
  have hqf : q * fE = PowerSeries.X := by
    dsimp [fE, ex17RiordanBase, q]
    rw [← mul_assoc, mul_comm (1 + PowerSeries.X ^ 2) PowerSeries.X, mul_assoc,
      PowerSeries.mul_invOfUnit (1 + PowerSeries.X ^ 2) 1 hq0, mul_one]
  have hsubst_nat : ∀ (n : ℕ), ((n : ℚ⟦X⟧)).subst fE = (n : ℚ⟦X⟧) := fun n ↦ by
    rw [← PowerSeries.coe_substAlgHom hf, map_natCast]
  have hdisc : (1 - 4 * PowerSeries.X ^ 2 : ℚ⟦X⟧).subst fE =
      ((1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1) ^ 2 := by
    have hd : (1 - 4 * PowerSeries.X ^ 2 : ℚ⟦X⟧) = 1 - ((4 : ℕ) : ℚ⟦X⟧) * PowerSeries.X ^ 2 := by
      norm_num
    rw [hd, PowerSeries.subst_sub hf, PowerSeries.subst_one, PowerSeries.subst_mul hf,
      hsubst_nat 4, PowerSeries.subst_pow hf, PowerSeries.subst_X hf]
    simp only [Nat.cast_ofNat]
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp [q] : IsUnit (PowerSeries.constantCoeff (q ^ 2)))).mul_left_cancel ?_
    have hq2 : q ^ 2 * (PowerSeries.invOfUnit q 1) ^ 2 = 1 := by
      rw [← mul_pow, PowerSeries.mul_invOfUnit q 1 hq0, one_pow]
    calc
      q ^ 2 * (1 - 4 * fE ^ 2) = q ^ 2 - 4 * (q * fE) ^ 2 := by ring
      _ = (1 + PowerSeries.X ^ 2) ^ 2 - 4 * PowerSeries.X ^ 2 := by rw [hqf]
      _ = (1 - PowerSeries.X ^ 2) ^ 2 * (q ^ 2 * PowerSeries.invOfUnit q 1 ^ 2) := by
            rw [hq2, mul_one]; ring
      _ = q ^ 2 * ((1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1) ^ 2 := by ring
  have hsqrt : (PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2 : ℚ⟦X⟧)).subst fE =
      (1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1 := by
    rw [← PowerSeries.posSqrt_sq_self
      (S := (1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1) (by simp)]
    refine PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_subst_eq_sum_range _ hf0, Finset.sum_range_one]
      simp
    · rw [← PowerSeries.coe_substAlgHom hf, ← map_pow, PowerSeries.coe_substAlgHom,
        PowerSeries.posSqrt_sq (by simp), hdisc]
  have hrel0 :
      ((2 : ℕ) : ℚ⟦X⟧) * (1 + ((2 : ℕ) : ℚ⟦X⟧) * PowerSeries.X) * ex17ASeries ℚ =
        1 + ((2 : ℕ) : ℚ⟦X⟧) * PowerSeries.X +
          PowerSeries.posSqrt (1 - 4 * PowerSeries.X ^ 2 : ℚ⟦X⟧) := by
    simpa using ex17ASeries_eq_posSqrt ℚ
  have h1 := congrArg (PowerSeries.subst fE) hrel0
  rw [PowerSeries.subst_mul hf, PowerSeries.subst_mul hf, hsubst_nat 2,
    PowerSeries.subst_add hf, PowerSeries.subst_one, PowerSeries.subst_mul hf,
    hsubst_nat 2, PowerSeries.subst_X hf, PowerSeries.subst_add hf,
    PowerSeries.subst_add hf, PowerSeries.subst_one, PowerSeries.subst_mul hf,
    hsubst_nat 2, PowerSeries.subst_X hf, hsqrt] at h1
  simp only [Nat.cast_ofNat] at h1
  have hq1 := congrArg (q * ·) h1
  have hqinv : q * PowerSeries.invOfUnit q 1 = 1 := PowerSeries.mul_invOfUnit q 1 hq0
  have hlhs : q * (2 * (1 + 2 * fE) * (ex17ASeries ℚ).subst fE) =
      2 * (1 + PowerSeries.X) ^ 2 * (ex17ASeries ℚ).subst fE := by
    calc
      q * (2 * (1 + 2 * fE) * (ex17ASeries ℚ).subst fE)
          = 2 * (q + 2 * (q * fE)) * (ex17ASeries ℚ).subst fE := by ring
      _ = 2 * (q + 2 * PowerSeries.X) * (ex17ASeries ℚ).subst fE := by rw [hqf]
      _ = 2 * (1 + PowerSeries.X) ^ 2 * (ex17ASeries ℚ).subst fE := by dsimp [q]; ring
  have hrhs : q * (1 + 2 * fE + (1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1) =
      2 * (1 + PowerSeries.X) := by
    calc
      q * (1 + 2 * fE + (1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit q 1)
          = q + 2 * (q * fE) + (q * PowerSeries.invOfUnit q 1) * (1 - PowerSeries.X ^ 2) := by
            ring
      _ = (1 + PowerSeries.X ^ 2) + 2 * PowerSeries.X + 1 * (1 - PowerSeries.X ^ 2) := by
            rw [hqf, hqinv]
      _ = 2 * (1 + PowerSeries.X) := by ring
  rw [hlhs, hrhs] at hq1
  have h2 : IsUnit (2 * (1 + (PowerSeries.X : ℚ⟦X⟧))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_ofNat]
    norm_num
  refine h2.mul_left_cancel ?_
  calc
    2 * (1 + PowerSeries.X) * ((1 + PowerSeries.X) * (ex17ASeries ℚ).subst fE)
        = 2 * (1 + PowerSeries.X) ^ 2 * (ex17ASeries ℚ).subst fE := by ring
    _ = 2 * (1 + PowerSeries.X) := hq1
    _ = 2 * (1 + PowerSeries.X) * 1 := (mul_one _).symm

/-- Unit relation `(1 + X²) * ex17RiordanBase.f = X`. -/
theorem ex17RiordanBase_qf :
    (1 + PowerSeries.X ^ 2 : ℚ⟦X⟧) * ex17RiordanBase.f = PowerSeries.X := by
  have hq0 : PowerSeries.constantCoeff (1 + PowerSeries.X ^ 2 : ℚ⟦X⟧) = ((1 : ℚˣ) : ℚ) := by simp
  dsimp [ex17RiordanBase]
  rw [← mul_assoc, mul_comm (1 + PowerSeries.X ^ 2) PowerSeries.X, mul_assoc,
    PowerSeries.mul_invOfUnit (1 + PowerSeries.X ^ 2) 1 hq0, mul_one]

private theorem ex17RiordanDiv_qg :
    (1 + PowerSeries.X ^ 2 : ℚ⟦X⟧) * ex17RiordanDiv.g = 1 + PowerSeries.X := by
  have hq0 : PowerSeries.constantCoeff (1 + PowerSeries.X ^ 2 : ℚ⟦X⟧) = ((1 : ℚˣ) : ℚ) := by simp
  dsimp [ex17RiordanDiv]
  rw [← mul_assoc, mul_comm (1 + PowerSeries.X ^ 2), mul_assoc,
    PowerSeries.mul_invOfUnit (1 + PowerSeries.X ^ 2) 1 hq0, mul_one]

private theorem ex17Base_f_mul_subst_shift :
    ex17RiordanBase.f * (PowerSeries.shift (ex17ASeries ℚ)).subst ex17RiordanBase.f =
      (ex17ASeries ℚ).subst ex17RiordanBase.f - 1 := by
  have hf0 : PowerSeries.constantCoeff ex17RiordanBase.f = 0 := ex17RiordanBase.constantCoeff_f
  have hf : PowerSeries.HasSubst ex17RiordanBase.f := .of_constantCoeff_zero' hf0
  have hsplit : PowerSeries.X * PowerSeries.shift (ex17ASeries ℚ) + 1 = ex17ASeries ℚ := by
    simpa [constantCoeff_ex17ASeries] using PowerSeries.X_mul_shift_add_C (ex17ASeries ℚ)
  have hsub1 := congrArg (PowerSeries.subst ex17RiordanBase.f) hsplit
  rw [PowerSeries.subst_add hf, PowerSeries.subst_one, PowerSeries.subst_mul hf,
    PowerSeries.subst_X hf] at hsub1
  linear_combination hsub1

private theorem ex17Base_f_sq_mul_subst_shift2 :
    ex17RiordanBase.f ^ 2 *
        (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst ex17RiordanBase.f =
      (ex17ASeries ℚ).subst ex17RiordanBase.f - 1 + ex17RiordanBase.f := by
  have hf0 : PowerSeries.constantCoeff ex17RiordanBase.f = 0 := ex17RiordanBase.constantCoeff_f
  have hf : PowerSeries.HasSubst ex17RiordanBase.f := .of_constantCoeff_zero' hf0
  have hc1 : PowerSeries.constantCoeff (PowerSeries.shift (ex17ASeries ℚ)) = -1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_shift,
      coeff_ex17ASeries, ex17ASeq_def]
    simp
  have hsplit :
      PowerSeries.X * PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ)) - 1 =
        PowerSeries.shift (ex17ASeries ℚ) := by
    have h := PowerSeries.X_mul_shift_add_C (PowerSeries.shift (ex17ASeries ℚ))
    rw [hc1, map_neg, map_one] at h
    linear_combination h
  have hsub1 := congrArg (PowerSeries.subst ex17RiordanBase.f) hsplit
  rw [PowerSeries.subst_sub hf, PowerSeries.subst_one, PowerSeries.subst_mul hf,
    PowerSeries.subst_X hf] at hsub1
  have h1 :
      ex17RiordanBase.f *
          (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst ex17RiordanBase.f =
        (PowerSeries.shift (ex17ASeries ℚ)).subst ex17RiordanBase.f + 1 := by
    linear_combination hsub1
  calc
    ex17RiordanBase.f ^ 2 *
        (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst ex17RiordanBase.f
        = ex17RiordanBase.f *
            (ex17RiordanBase.f *
              (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst ex17RiordanBase.f) := by
          ring
    _ = ex17RiordanBase.f *
          ((PowerSeries.shift (ex17ASeries ℚ)).subst ex17RiordanBase.f + 1) := by rw [h1]
    _ = ex17RiordanBase.f *
          (PowerSeries.shift (ex17ASeries ℚ)).subst ex17RiordanBase.f + ex17RiordanBase.f := by ring
    _ = (ex17ASeries ℚ).subst ex17RiordanBase.f - 1 + ex17RiordanBase.f := by
          rw [ex17Base_f_mul_subst_shift]

private def M17_1 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∨ j = 0 then 0
    else if i + 1 = j ∨ j + 1 = i then -1
    else 0

private def M17_2 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if i = j then -1 else 0

private def M17_3 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i + 1 = j ∨ j + 1 = i then -1
    else 0

private def M17_4 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then -1
    else if 3 ≤ i ∧ i = j then -2
    else if 2 ≤ i ∧ 2 ≤ j ∧ (i + 2 = j ∨ j + 2 = i) then -1
    else 0

private theorem M17_1_eq_congr :
    riordanHankelCongr ex17RiordanBase (fun m ↦ (ex17ASeq m : ℚ)) = M17_1 := by
  have hmk : PowerSeries.mk (fun m ↦ (ex17ASeq m : ℚ)) = ex17ASeries ℚ := by ext m; simp
  have hEf : ex17RiordanBase.f = PowerSeries.X *
      PowerSeries.invOfUnit (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) 1 := by
    simp [ex17RiordanBase]
  have hP₁ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) * ex17RiordanBase.g =
        (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) := by
    simp [ex17RiordanBase]; ring
  have hP₂ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) *
        (ex17RiordanBase.g * ex17RiordanBase.f *
          (PowerSeries.mk fun m ↦ (ex17ASeq m : ℚ)).subst ex17RiordanBase.f) =
        PowerSeries.X := by
    have h1 : (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) =
        1 + PowerSeries.X ^ 2 := by simp
    have hge : ex17RiordanBase.g * (ex17ASeries ℚ).subst ex17RiordanBase.f = 1 :=
      ex17ASeries_subst_fE
    rw [h1, hmk]
    calc
      (1 + PowerSeries.X ^ 2) *
          (ex17RiordanBase.g * ex17RiordanBase.f * (ex17ASeries ℚ).subst ex17RiordanBase.f)
          = ((1 + PowerSeries.X ^ 2) * ex17RiordanBase.f) *
              (ex17RiordanBase.g * (ex17ASeries ℚ).subst ex17RiordanBase.f) := by ring
      _ = PowerSeries.X := by rw [ex17RiordanBase_qf, hge, mul_one]
  refine riordanHankelCongr_eq_of_diagDiff_zero 0 ex17RiordanBase hEf _
    ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) PowerSeries.X hP₁ hP₂ M17_1 3 ?_ ?_
  · intro i j hij
    rw [diagDiff_apply]
    dsimp [M17_1]
    rcases hij with hi | hj
    · split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, diagDiff_apply, M17_1,
      Matrix.of_apply]
    norm_num
    ring

private theorem M17_2_eq_congr :
    riordanHankelCongr ex17RiordanDiv (fun m ↦ (ex17ASeq (m + 1) : ℚ)) = M17_2 := by
  have hmk : PowerSeries.mk (fun m ↦ (ex17ASeq (m + 1) : ℚ)) =
      PowerSeries.shift (ex17ASeries ℚ) := by
    ext m; simp
  have hEf : ex17RiordanDiv.f = PowerSeries.X *
      PowerSeries.invOfUnit (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) 1 := by
    simp [ex17RiordanDiv]
  have hP₁ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) * ex17RiordanDiv.g =
        1 + PowerSeries.X := by
    simpa using ex17RiordanDiv_qg
  have hP₂ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) *
        (ex17RiordanDiv.g * ex17RiordanDiv.f *
          (PowerSeries.mk fun m ↦ (ex17ASeq (m + 1) : ℚ)).subst ex17RiordanDiv.f) =
        -PowerSeries.X := by
    have h1 : (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) =
        1 + PowerSeries.X ^ 2 := by simp
    have hf : ex17RiordanDiv.f = ex17RiordanBase.f := rfl
    rw [h1, hmk, hf]
    calc
      (1 + PowerSeries.X ^ 2) *
          (ex17RiordanDiv.g * ex17RiordanBase.f *
            (PowerSeries.shift (ex17ASeries ℚ)).subst ex17RiordanBase.f)
          = ((1 + PowerSeries.X ^ 2) * ex17RiordanDiv.g) *
              (ex17RiordanBase.f *
                (PowerSeries.shift (ex17ASeries ℚ)).subst ex17RiordanBase.f) := by ring
      _ = (1 + PowerSeries.X) * ((ex17ASeries ℚ).subst ex17RiordanBase.f - 1) := by
            rw [ex17RiordanDiv_qg, ex17Base_f_mul_subst_shift]
      _ = (1 + PowerSeries.X) * (ex17ASeries ℚ).subst ex17RiordanBase.f - (1 + PowerSeries.X) := by
            ring
      _ = 1 - (1 + PowerSeries.X) := by rw [ex17ASeries_subst_fE]
      _ = -PowerSeries.X := by ring
  refine riordanHankelCongr_eq_of_diagDiff_zero 0 ex17RiordanDiv hEf _
    (1 + PowerSeries.X) (-PowerSeries.X) hP₁ hP₂ M17_2 1 ?_ ?_
  · intro i j hij
    rw [diagDiff_apply]
    dsimp [M17_2]
    rcases hij with hi | hj
    · split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · simp only [Finset.sum_range_one, diagDiff_apply, M17_2, Matrix.of_apply]
    norm_num
    ring

private theorem M17_3_eq_congr :
    riordanHankelCongr ex17RiordanDiv (fun m ↦ (ex17ASeq (m + 2) : ℚ)) = M17_3 := by
  have hmk : PowerSeries.mk (fun m ↦ (ex17ASeq (m + 2) : ℚ)) =
      PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ)) := by
    ext m; simp [Nat.add_assoc]
  have hEf : ex17RiordanDiv.f = PowerSeries.X *
      PowerSeries.invOfUnit (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) 1 := by
    simp [ex17RiordanDiv]
  have hP₁ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) * ex17RiordanDiv.g =
        1 + PowerSeries.X := by
    simpa using ex17RiordanDiv_qg
  have hP₂ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) *
        (ex17RiordanDiv.g * ex17RiordanDiv.f *
          (PowerSeries.mk fun m ↦ (ex17ASeq (m + 2) : ℚ)).subst ex17RiordanDiv.f) =
        PowerSeries.X - PowerSeries.X ^ 2 := by
    have h1 : (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) =
        1 + PowerSeries.X ^ 2 := by simp
    have hf : ex17RiordanDiv.f = ex17RiordanBase.f := rfl
    rw [h1, hmk, hf]
    have hcalc : PowerSeries.X *
        ((1 + PowerSeries.X ^ 2) *
          (ex17RiordanDiv.g * ex17RiordanBase.f *
            (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst ex17RiordanBase.f)) =
        PowerSeries.X * (PowerSeries.X - PowerSeries.X ^ 2) := by
      calc
        PowerSeries.X *
            ((1 + PowerSeries.X ^ 2) *
              (ex17RiordanDiv.g * ex17RiordanBase.f *
                (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst ex17RiordanBase.f))
            = ((1 + PowerSeries.X ^ 2) * ex17RiordanDiv.g) * PowerSeries.X *
                (ex17RiordanBase.f *
                  (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst
                    ex17RiordanBase.f) := by ring
        _ = (1 + PowerSeries.X) * ((1 + PowerSeries.X ^ 2) * ex17RiordanBase.f) *
              (ex17RiordanBase.f *
                (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst
                  ex17RiordanBase.f) := by
              rw [ex17RiordanDiv_qg, ex17RiordanBase_qf]
        _ = (1 + PowerSeries.X ^ 2) *
              ((1 + PowerSeries.X) *
                (ex17RiordanBase.f ^ 2 *
                  (PowerSeries.shift (PowerSeries.shift (ex17ASeries ℚ))).subst
                    ex17RiordanBase.f)) := by ring
        _ = (1 + PowerSeries.X ^ 2) *
              ((1 + PowerSeries.X) *
                ((ex17ASeries ℚ).subst ex17RiordanBase.f - 1 + ex17RiordanBase.f)) := by
              rw [ex17Base_f_sq_mul_subst_shift2]
        _ = (1 + PowerSeries.X ^ 2) *
              ((1 + PowerSeries.X) * (ex17ASeries ℚ).subst ex17RiordanBase.f -
                (1 + PowerSeries.X)) +
              (1 + PowerSeries.X) * ((1 + PowerSeries.X ^ 2) * ex17RiordanBase.f) := by ring
        _ = (1 + PowerSeries.X ^ 2) * (1 - (1 + PowerSeries.X)) +
              (1 + PowerSeries.X) * PowerSeries.X := by
              rw [ex17ASeries_subst_fE, ex17RiordanBase_qf]
        _ = PowerSeries.X * (PowerSeries.X - PowerSeries.X ^ 2) := by ring
    ext m
    have hm := congrArg (PowerSeries.coeff (m + 1)) hcalc
    simpa [PowerSeries.coeff_succ_X_mul] using hm
  refine riordanHankelCongr_eq_of_diagDiff_zero 0 ex17RiordanDiv hEf _
    (1 + PowerSeries.X) (PowerSeries.X - PowerSeries.X ^ 2) hP₁ hP₂ M17_3 2 ?_ ?_
  · intro i j hij
    rw [diagDiff_apply]
    dsimp [M17_3]
    rcases hij with hi | hj
    · split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, diagDiff_apply, M17_3,
      Matrix.of_apply]
    norm_num
    ring

private theorem M17_4_symm (i j : ℕ) : M17_4 i j = M17_4 j i := by
  dsimp [M17_4]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem M17_4_diagDiff_zero_of_ge {i j : ℕ} (hi : 5 ≤ i) :
    diagDiff M17_4 i j = 0 := by
  rw [diagDiff_apply]
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · interval_cases j
    · rw [ite_eq_left (.inr rfl)]
      simp [M17_4, show i ≠ 1 by omega, show i ≠ 0 by omega]
    · rw [ite_eq_right (by omega)]
      have h1 : M17_4 i 1 = 0 := by dsimp [M17_4]; split_ifs <;> first | rfl | (exfalso; omega)
      have h2 : M17_4 (i - 1) 0 = 0 := by
        dsimp [M17_4]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [h1, h2, sub_self]
    · rw [ite_eq_right (by omega)]
      have h1 : M17_4 i 2 = 0 := by dsimp [M17_4]; split_ifs <;> first | rfl | (exfalso; omega)
      have h2 : M17_4 (i - 1) 1 = 0 := by
        dsimp [M17_4]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [h1, h2, sub_self]
  · rw [ite_eq_right (by omega)]
    have hev : ∀ a b : ℕ, 4 ≤ a → 2 ≤ b →
        M17_4 a b = if a = b then -2 else if a + 2 = b ∨ b + 2 = a then -1 else 0 := by
      intro a b ha hb
      dsimp [M17_4]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [hev i j (by omega) (by omega), hev (i - 1) (j - 1) (by omega) (by omega)]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)

private theorem M17_4_eq_congr :
    riordanHankelCongr ex17RiordanProd
        (fun m ↦ match m with | 0 => 0 | k + 1 => (ex17ASeq k : ℚ)) =
      M17_4 := by
  have hmk : PowerSeries.mk (fun m ↦ match m with | 0 => (0 : ℚ) | k + 1 => (ex17ASeq k : ℚ)) =
      PowerSeries.X * ex17ASeries ℚ := by
    ext m
    cases m <;> simp
  have hEf : ex17RiordanProd.f = PowerSeries.X *
      PowerSeries.invOfUnit (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) 1 := by
    simp [ex17RiordanProd]
  have hP₁ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) * ex17RiordanProd.g =
        (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) ^ 2 := by
    dsimp [ex17RiordanProd]
    simp only [map_zero, zero_mul, add_zero]
    ring
  have hP₂ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) *
        (ex17RiordanProd.g * ex17RiordanProd.f *
          (PowerSeries.mk fun m ↦ match m with | 0 => (0 : ℚ) | k + 1 => (ex17ASeq k : ℚ)).subst
            ex17RiordanProd.f) =
        PowerSeries.X ^ 2 := by
    have h1 : (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) =
        1 + PowerSeries.X ^ 2 := by simp
    have hf : ex17RiordanProd.f = ex17RiordanBase.f := rfl
    have hf0 : PowerSeries.constantCoeff ex17RiordanBase.f = 0 := ex17RiordanBase.constantCoeff_f
    have hfs : PowerSeries.HasSubst ex17RiordanBase.f := .of_constantCoeff_zero' hf0
    rw [h1, hmk, hf, PowerSeries.subst_mul hfs, PowerSeries.subst_X hfs]
    calc
      (1 + PowerSeries.X ^ 2) *
          (((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) * ex17RiordanBase.f *
            (ex17RiordanBase.f * (ex17ASeries ℚ).subst ex17RiordanBase.f))
          = ((1 + PowerSeries.X ^ 2) * ex17RiordanBase.f) ^ 2 *
              ((1 + PowerSeries.X) * (ex17ASeries ℚ).subst ex17RiordanBase.f) := by ring
      _ = PowerSeries.X ^ 2 * 1 := by rw [ex17RiordanBase_qf, ex17ASeries_subst_fE]
      _ = PowerSeries.X ^ 2 := mul_one _
  refine riordanHankelCongr_eq_of_diagDiff_zero 0 ex17RiordanProd hEf _
    ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) ^ 2) (PowerSeries.X ^ 2) hP₁ hP₂ M17_4 5 ?_ ?_
  · intro i j hij
    rcases hij with hi | hj
    · exact M17_4_diagDiff_zero_of_ge hi
    · have hsym : diagDiff M17_4 i j = diagDiff M17_4 j i := by
        rw [diagDiff_apply, diagDiff_apply, M17_4_symm i j]
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · omega
        · rw [M17_4_symm (i - 1) (j - 1)]
      rw [hsym]
      exact M17_4_diagDiff_zero_of_ge hj
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, diagDiff_apply, M17_4,
      Matrix.of_apply]
    norm_num
    simp only [map_ofNat]
    ring

private theorem det_M17_1_leadPrincipal (n : ℕ) :
    (M17_1.leadPrincipal n).det =
      if n % 2 = 1 then 0 else if n % 4 = 0 then 1 else -1 := by
  have hdecouple : ∀ m : ℕ, (M17_1.leadPrincipal (m + 1)).det =
      (Matrix.of (fun i j : Fin (m + 1) ↦
        if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (-1 : ℚ) else 0)).det := by
    intro m
    have hsplit : (M17_1.leadPrincipal (m + 1)).det =
        (Matrix.toSquareBlockProp (M17_1.leadPrincipal (m + 1)) fun i : Fin (m + 2) ↦ i.1 = 0).det *
          (Matrix.toSquareBlockProp (M17_1.leadPrincipal (m + 1))
            fun i : Fin (m + 2) ↦ i.1 ≠ 0).det := by
      refine Matrix.twoBlockTriangular_det' _ (fun i : Fin (m + 2) ↦ i.1 = 0) ?_
      intro i hi j hj
      rw [Matrix.leadPrincipal_apply]
      have hi0 : i.1 = 0 := hi
      have hj0 : j.1 ≠ 0 := hj
      dsimp [M17_1]
      rw [ite_eq_right (by omega), ite_eq_left (.inl hi0)]
    have htop : (Matrix.toSquareBlockProp (M17_1.leadPrincipal (m + 1))
        fun i : Fin (m + 2) ↦ i.1 = 0).det = 1 := by
      let e : {i : Fin (m + 2) // i.1 = 0} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨0, rfl⟩
          left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; exact hi.symm
          right_inv := fun x ↦ (Fin.eq_zero x).symm }
      rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
      rfl
    have hbot : (Matrix.toSquareBlockProp (M17_1.leadPrincipal (m + 1))
        fun i : Fin (m + 2) ↦ i.1 ≠ 0).det =
        (Matrix.of (fun i j : Fin (m + 1) ↦
          if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (-1 : ℚ) else 0)).det := by
      let e : {i : Fin (m + 2) // i.1 ≠ 0} ≃ Fin (m + 1) :=
        { toFun := fun i ↦ ⟨i.1.1 - 1, by have := i.2; omega⟩
          invFun := fun j ↦ ⟨⟨j.1 + 1, by omega⟩, by simp⟩
          left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
          right_inv := fun j ↦ by ext; simp }
      rw [← Matrix.det_reindex_self e]
      congr 1
      ext a b
      dsimp [Matrix.toSquareBlockProp, Matrix.reindex, e, M17_1]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [hsplit, htop, one_mul, hbot]
  let T : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℚ := fun k ↦
    Matrix.of fun i j ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (-1 : ℚ) else 0
  have hT_rec : ∀ k : ℕ, (T (k + 2)).det = -(T k).det := by
    intro k
    let p : Fin (k + 2) := (0 : Fin (k + 1)).succ
    rw [Matrix.det_succ_row_zero (T (k + 2))]
    have hsum1 :
        ∑ j : Fin (k + 2),
            (-1) ^ (j : ℕ) * T (k + 2) 0 j *
              ((T (k + 2)).submatrix Fin.succ j.succAbove).det =
          ((T (k + 2)).submatrix Fin.succ p.succAbove).det := by
      rw [Finset.sum_eq_single p]
      · simp [T, p]
      · intro j _ hj
        have h0 : T (k + 2) 0 j = 0 := by
          change (if (0 : Fin (k + 2)).1 + 1 = j.1 ∨ j.1 + 1 = (0 : Fin (k + 2)).1
            then (-1 : ℚ) else 0) = 0
          rw [ite_eq_right]
          intro h
          apply hj
          ext
          simp only [Fin.val_zero, p, Fin.val_succ] at h ⊢
          omega
        rw [h0, mul_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum1, ← Matrix.det_transpose, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · have h00 :
          ((T (k + 2)).submatrix Fin.succ p.succAbove).transpose 0 0 = -1 := by
        simp [T, p]
      have hsub :
          ((T (k + 2)).submatrix Fin.succ p.succAbove).transpose.submatrix
              Fin.succ (0 : Fin (k + 1)).succAbove =
            (T k).transpose := by
        ext a b
        simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.succAbove_zero,
          p, Fin.succ_succAbove_succ, T, Matrix.of_apply]
        split_ifs with ha hb hb
        · rfl
        · exfalso; dsimp at ha hb; omega
        · exfalso; dsimp at ha hb; omega
        · rfl
      rw [h00, hsub, Matrix.det_transpose]
      simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      have h0j :
          ((T (k + 2)).submatrix Fin.succ p.succAbove).transpose 0 j = 0 := by
        simp only [Matrix.transpose_apply, Matrix.submatrix_apply, p, Fin.succ_succAbove_zero]
        change (if j.succ.1 + 1 = (0 : Fin (k + 2)).1 ∨ (0 : Fin (k + 2)).1 + 1 = j.succ.1
          then (-1 : ℚ) else 0) = 0
        rw [ite_eq_right]
        intro h
        simp only [Fin.val_succ, Fin.val_zero] at h
        omega
      rw [h0j, mul_zero, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hT : ∀ k : ℕ, (T k).det = if k % 2 = 1 then 0 else if k % 4 = 0 then 1 else -1 := by
    intro k
    induction k using Nat.strong_induction_on with | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · simp
      · simp [T]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [hT_rec m, ih m (by omega)]
      have hm4 : m % 4 < 4 := Nat.mod_lt m (by omega)
      have h1 : (m + 2) % 2 = (m % 4) % 2 := by omega
      have h2 : (m + 2) % 4 = (m % 4 + 2) % 4 := by omega
      have h3 : m % 2 = (m % 4) % 2 := by omega
      rw [h1, h2, h3]
      interval_cases (m % 4) <;> norm_num
  rcases n with _ | m
  · simp [M17_1]
  · rw [hdecouple m]
    exact hT (m + 1)

/-- **Hankel transform of `ex17ASeq`**:
the Hankel transform of `ex17ASeq` (`1, -1, 1, -2, 3, -6, 10, -20, ...`) is the periodic sequence
`1, 0, -1, 0, 1, 0, -1, 0, ...`. -/
theorem hankelTransform_ex17ASeq (n : ℕ) :
    hankelTransform ex17ASeq n =
      if n % 2 = 1 then 0 else if n % 4 = 0 then 1 else -1 := by
  apply Int.cast_injective (α := ℚ)
  have hmap := map_hankelTransform (Int.castRingHom ℚ) ex17ASeq n
  simp only [Int.coe_castRingHom] at hmap
  rw [hmap]
  have hE₀ : ex17RiordanBase.IsNormalized := by
    simp [ex17RiordanBase, Combinatorics.RiordanArray.isNormalized_iff]
  have hE₁ : PowerSeries.coeff 1 ex17RiordanBase.f = 1 := by
    dsimp [ex17RiordanBase]
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  rw [hankelTransform_eq_det_riordanHankelCongr ex17RiordanBase hE₀ hE₁, M17_1_eq_congr,
    det_M17_1_leadPrincipal]
  split_ifs <;> norm_num

/-- **Hankel transform of `n ↦ ex17ASeq (n + 1)`**:
the Hankel transform of `n ↦ ex17ASeq (n + 1)` is `-(-1)^n`. -/
theorem hankelTransform_ex17ASeq_add_one (n : ℕ) :
    hankelTransform (fun m ↦ ex17ASeq (m + 1)) n = -(-1 : ℤ) ^ n := by
  apply Int.cast_injective (α := ℚ)
  have hmap := map_hankelTransform (Int.castRingHom ℚ) (fun m ↦ ex17ASeq (m + 1)) n
  simp only [Int.coe_castRingHom] at hmap
  rw [hmap]
  have hE₀ : ex17RiordanDiv.IsNormalized := by
    simp [ex17RiordanDiv, Combinatorics.RiordanArray.isNormalized_iff]
  have hE₁ : PowerSeries.coeff 1 ex17RiordanDiv.f = 1 := by
    dsimp [ex17RiordanDiv]
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  rw [hankelTransform_eq_det_riordanHankelCongr ex17RiordanDiv hE₀ hE₁, M17_2_eq_congr]
  have hdiag : (M17_2.leadPrincipal n).det = (-1 : ℚ) ^ (n + 1) := by
    have heq : M17_2.leadPrincipal n = Matrix.diagonal fun _ : Fin (n + 1) ↦ (-1 : ℚ) := by
      ext i j
      dsimp [M17_2, Matrix.diagonal]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (Fin.ext h1)
      · subst h2; exact False.elim (h1 rfl)
      · rfl
    rw [heq, Matrix.det_diagonal]
    simp
  rw [hdiag, pow_succ]
  push_cast
  ring

/-- **Hankel transform of `n ↦ ex17ASeq (n + 2)`**:
the Hankel transform of `n ↦ ex17ASeq (n + 2)` is `(-1)^(choose (n + 1) 2)`. -/
theorem hankelTransform_ex17ASeq_add_two (n : ℕ) :
    hankelTransform (fun m ↦ ex17ASeq (m + 2)) n = (-1 : ℤ) ^ (Nat.choose (n + 1) 2) := by
  apply Int.cast_injective (α := ℚ)
  have hmap := map_hankelTransform (Int.castRingHom ℚ) (fun m ↦ ex17ASeq (m + 2)) n
  simp only [Int.coe_castRingHom] at hmap
  rw [hmap]
  have hE₀ : ex17RiordanDiv.IsNormalized := by
    simp [ex17RiordanDiv, Combinatorics.RiordanArray.isNormalized_iff]
  have hE₁ : PowerSeries.coeff 1 ex17RiordanDiv.f = 1 := by
    dsimp [ex17RiordanDiv]
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  rw [hankelTransform_eq_det_riordanHankelCongr ex17RiordanDiv hE₀ hE₁, M17_3_eq_congr]
  let U3 : Matrix ℕ ℕ ℚ := Matrix.of fun i k ↦
    if i = k then 1 else if k + 1 = i then (-1 : ℚ) ^ i else 0
  let J3 : Matrix ℕ ℕ ℚ := Matrix.of fun k l ↦
    if k = l then (-1 : ℚ) ^ k else 0
  have hM3 : ltCongr U3 J3 = M17_3 := by
    have hU : ∀ i k, 1 < i - k → U3 i k = 0 := by
      intro i k hik; dsimp [U3]; split_ifs <;> first | rfl | (exfalso; omega)
    have hJsym : ∀ k l, J3 k l = J3 l k := fun k l ↦ by
      dsimp [J3]; split_ifs <;> simp_all
    suffices hle : ∀ i j, j ≤ i → ltCongr U3 J3 i j = M17_3 i j by
      ext i j
      rcases le_or_gt j i with h | h
      · exact hle i j h
      · rw [ltCongr_symm hJsym i j, hle j i h.le]
        dsimp [M17_3]; split_ifs <;> first | rfl | (exfalso; omega)
    intro i j hji
    rw [ltCongr_apply_of_bandwidth 1 hU i j, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i 0 with rfl | hi0
      · simp [U3, J3, M17_3]
      · have hi1 : 1 ≤ i := hi0.bot_lt
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          ite_eq_left (by omega)]
        simp only [Nat.sub_zero]
        have hJoff1 : J3 i (i - 1) = 0 := by dsimp [J3]; simp [show i ≠ i - 1 by omega]
        have hJoff2 : J3 (i - 1) i = 0 := by dsimp [J3]; simp [show i - 1 ≠ i by omega]
        have hU0 : U3 i i = 1 := by dsimp [U3]; simp
        have hU1 : U3 i (i - 1) = (-1 : ℚ) ^ i := by
          dsimp [U3]; simp [show i ≠ i - 1 by omega, show i - 1 + 1 = i by omega]
        have hJii : J3 i i = (-1 : ℚ) ^ i := by dsimp [J3]; simp
        have hJ11 : J3 (i - 1) (i - 1) = (-1 : ℚ) ^ (i - 1) := by dsimp [J3]; simp
        have hM : M17_3 i i = 0 := by dsimp [M17_3]; simp [hi0]
        rw [hJoff1, hJoff2, hU0, hU1, hJii, hJ11, hM]
        have hsq : ((-1 : ℚ) ^ i) * ((-1 : ℚ) ^ i) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hneg : (-1 : ℚ) ^ (i - 1) + (-1 : ℚ) ^ i = 0 := by
          obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          simp [pow_succ]
        linear_combination (-1 : ℚ) ^ (i - 1) * hsq + hneg
    · rcases eq_or_ne (j + 1) i with rfl | hj1
      · rcases eq_or_ne j 0 with rfl | hj0
        · simp [U3, J3, M17_3]
        · have hj_pos : 1 ≤ j := hj0.bot_lt
          rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
            ite_eq_left (by omega)]
          simp only [Nat.sub_zero, add_tsub_cancel_right]
          have hU_0 : U3 (j + 1) (j + 1) = 1 := by dsimp [U3]; simp
          have hU_1 : U3 (j + 1) j = (-1 : ℚ) ^ (j + 1) := by dsimp [U3]; simp
          have hUj_0 : U3 j j = 1 := by dsimp [U3]; simp
          have hJ01 : J3 (j + 1) j = 0 := by dsimp [J3]; simp
          have hJ11 : J3 j j = (-1 : ℚ) ^ j := by dsimp [J3]; simp
          have hJjm : J3 j (j - 1) = 0 := by dsimp [J3]; simp [show j ≠ j - 1 by omega]
          have hJ1m : J3 (j + 1) (j - 1) = 0 := by
            dsimp [J3]; simp [show j + 1 ≠ j - 1 by omega]
          have hM : M17_3 (j + 1) j = -1 := by dsimp [M17_3]; simp
          have hsq : ((-1 : ℚ) ^ j) * ((-1 : ℚ) ^ j) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rw [hJ01, hJ11, hJjm, hJ1m, hU_0, hU_1, hUj_0, hM, pow_succ]
          linear_combination -hsq
      · have hJ0 : ∀ d₁ d₂, d₁ ≤ 1 → d₂ ≤ 1 →
            (if d₁ ≤ i ∧ d₂ ≤ j then U3 i (i - d₁) * J3 (i - d₁) (j - d₂) * U3 j (j - d₂) else 0) =
              0 := by
          intro d₁ d₂ hd₁ hd₂
          split_ifs with h
          · have hJ : J3 (i - d₁) (j - d₂) = 0 := by
              dsimp [J3]; rw [ite_eq_right]; omega
            rw [hJ, mul_zero, zero_mul]
          · rfl
        have hM0 : M17_3 i j = 0 := by
          dsimp [M17_3]
          simp [show ¬ (i = 0 ∧ j = 0) by omega, show ¬ (i + 1 = j ∨ j + 1 = i) by omega]
        rw [hM0, hJ0 0 0 (by omega) (by omega), hJ0 0 1 (by omega) (by omega),
          hJ0 1 0 (by omega) (by omega), hJ0 1 1 (by omega) (by omega)]
        ring
  rw [← hM3, det_leadPrincipal_ltCongr _ _ n]
  · have hJdiag : (J3.leadPrincipal n).det = ∏ k : Fin (n + 1), (-1 : ℚ) ^ (id k.1) := by
      have heq : J3.leadPrincipal n = Matrix.diagonal fun k : Fin (n + 1) ↦ (-1 : ℚ) ^ k.1 := by
        ext a b
        dsimp [J3, Matrix.diagonal]
        split_ifs with h1 h2 h2
        · subst h2; rfl
        · exfalso; exact h2 (Fin.ext h1)
        · subst h2; exact False.elim (h1 rfl)
        · rfl
      rw [heq, Matrix.det_diagonal]
      rfl
    rw [hJdiag, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range id (n + 1)]
    dsimp only [id]
    rw [Finset.sum_range_id, ← Nat.choose_two_right]
    push_cast
    rfl
  · intro i k hik
    dsimp [U3]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro i
    dsimp [U3]
    simp

private def U17_4 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i k ↦
    if i = k then 1
    else if i < 2 then 0
    else if i % 2 = 0 then if k + 2 = i then 1 else 0
    else if 5 ≤ i ∧ k + 2 = i then (((i / 2 : ℕ) : ℚ) - 1) / ((i / 2 : ℕ) : ℚ)
    else 0

private def J17_4 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun k l ↦
    if k = 0 ∧ l = 1 ∨ k = 1 ∧ l = 0 ∨ k = 1 ∧ l = 1 then 1
    else if k < 2 ∨ l < 2 then 0
    else if k ≠ l then 0
    else if k % 2 = 0 then -1
    else -(((k / 2 : ℕ) : ℚ) + 1) / ((k / 2 : ℕ) : ℚ)

private theorem U17_4_sub_eval {i d : ℕ} (hi : 5 ≤ i) :
    U17_4 i (i - d) =
      if d = 0 then 1
      else if i % 2 = 0 then if d = 2 then 1 else 0
      else if d = 2 then (((i / 2 : ℕ) : ℚ) - 1) / ((i / 2 : ℕ) : ℚ)
      else 0 := by
  dsimp [U17_4]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · simp only [show i ≠ i - d by omega, hd0, show ¬ i < 2 by omega, ↓reduceIte]
    by_cases hm : i % 2 = 0
    · simp only [hm, ↓reduceIte]
      rcases eq_or_ne d 2 with rfl | hd2
      · simp [show i - 2 + 2 = i by omega]
      · simp [hd2, show ¬ i - d + 2 = i by omega]
    · simp only [hm, ↓reduceIte]
      rcases eq_or_ne d 2 with rfl | hd2
      · simp [hi, show i - 2 + 2 = i by omega]
      · simp [hd2, show ¬ i - d + 2 = i by omega]

private theorem J17_4_eval_of_ge {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    J17_4 a b =
      if a = b then
        if a % 2 = 0 then -1 else -(((a / 2 : ℕ) : ℚ) + 1) / ((a / 2 : ℕ) : ℚ)
      else 0 := by
  dsimp [J17_4]
  have h1 : ¬ (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 ∨ a = 1 ∧ b = 1) := by omega
  have h2 : ¬ (a < 2 ∨ b < 2) := by omega
  simp only [h1, h2, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

private theorem J17_4_diag_even {k : ℕ} (hk : 1 ≤ k) :
    J17_4 (2 * k) (2 * k) = -1 := by
  rw [J17_4_eval_of_ge (by omega) (by omega)]
  simp [show (2 * k) % 2 = 0 by omega]

private theorem J17_4_diag_odd {k : ℕ} (hk : 1 ≤ k) :
    J17_4 (2 * k + 1) (2 * k + 1) = -(((k : ℚ) + 1) / (k : ℚ)) := by
  rw [J17_4_eval_of_ge (by omega) (by omega)]
  simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  ring

private theorem M17_4_eq_ltCongr_small {i j : ℕ} (hi : i < 8) (hj : j ≤ i) :
    (∑ d₁ ∈ Finset.range (2 + 1), ∑ d₂ ∈ Finset.range (2 + 1),
      if d₁ ≤ i ∧ d₂ ≤ j then U17_4 i (i - d₁) * J17_4 (i - d₁) (j - d₂) * U17_4 j (j - d₂)
      else 0) = M17_4 i j := by
  interval_cases i <;> interval_cases j <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      U17_4, J17_4, M17_4, Matrix.of_apply]; norm_num)

private theorem M17_4_eq_ltCongr : ltCongr U17_4 J17_4 = M17_4 := by
  have hU : ∀ i k, 2 < i - k → U17_4 i k = 0 := by
    intro i k hik; dsimp [U17_4]; split_ifs <;> first | rfl | (exfalso; omega)
  have hJsym : ∀ k l, J17_4 k l = J17_4 l k := by
    intro k l
    by_cases hkl : k = l
    · subst hkl; rfl
    · dsimp [J17_4]; split_ifs <;> first | rfl | (exfalso; omega)
  suffices hle : ∀ i j, j ≤ i → ltCongr U17_4 J17_4 i j = M17_4 i j by
    ext i j
    rcases le_or_gt j i with h | h
    · exact hle i j h
    · rw [ltCongr_symm hJsym i j, hle j i h.le, M17_4_symm i j]
  intro i j hji
  rw [ltCongr_apply_of_bandwidth 2 hU i j]
  by_cases hi8 : i < 8
  · exact M17_4_eq_ltCongr_small hi8 hji
  · by_cases hij3 : 3 ≤ i - j
    · have h0 : ∀ d₁ ∈ Finset.range 3, ∀ d₂ ∈ Finset.range 3,
          (if d₁ ≤ i ∧ d₂ ≤ j then U17_4 i (i - d₁) * J17_4 (i - d₁) (j - d₂) * U17_4 j (j - d₂)
          else 0) = 0 := by
        intro d₁ hd₁ d₂ hd₂
        rw [Finset.mem_range] at hd₁ hd₂
        split_ifs with h
        · have hJ0 : J17_4 (i - d₁) (j - d₂) = 0 := by
            dsimp [J17_4]; split_ifs <;> first | rfl | (exfalso; omega)
          rw [hJ0, mul_zero, zero_mul]
        · rfl
      have hM0 : M17_4 i j = 0 := by
        dsimp [M17_4]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [hM0]
      exact Finset.sum_eq_zero fun d₁ hd₁ ↦ Finset.sum_eq_zero fun d₂ hd₂ ↦ h0 d₁ hd₁ d₂ hd₂
    · let k := i / 2
      let r := i % 2
      let d := i - j
      have hk_def : i / 2 = k := rfl
      have hr_def : i % 2 = r := rfl
      have hd_def : i - j = d := rfl
      have hr2 : r < 2 := Nat.mod_lt i (by omega)
      have hk4 : 4 ≤ k := by omega
      have hk_ge : (4 : ℚ) ≤ k := by exact_mod_cast hk4
      have hk0 : (k : ℚ) ≠ 0 := by linarith
      have hd1 : (k : ℚ) - 3 + 1 ≠ 0 := by linarith
      have hd2 : (k : ℚ) - 3 + 2 ≠ 0 := by linarith
      have hd3_ne : (k : ℚ) - 3 + 3 ≠ 0 := by linarith
      have hd3 : d < 3 := by omega
      have hMval : M17_4 i j = if d = 0 then -2 else if d = 2 then -1 else 0 := by
        dsimp [M17_4]
        simp only [show i ≠ 0 by omega, show j ≠ 0 by omega, show i ≠ 1 by omega,
          show j ≠ 1 by omega, show i ≠ 2 by omega, show j ≠ 2 by omega,
          false_and, or_self, ↓reduceIte]
        interval_cases d <;> (split_ifs <;> first | rfl | (exfalso; omega))
      rw [hMval]
      have heval : ∀ d₁ d₂, d₁ ≤ 2 → d₂ ≤ 2 →
          (if d₁ ≤ i ∧ d₂ ≤ j then U17_4 i (i - d₁) * J17_4 (i - d₁) (j - d₂) * U17_4 j (j - d₂)
          else 0) =
            (if d₁ = 0 then 1
             else if r = 0 then if d₁ = 2 then 1 else 0
             else if d₁ = 2 then ((k : ℚ) - 1) / (k : ℚ)
             else 0) *
            (if 6 + r - d₁ = 6 + r - (d + d₂) then
               if (6 + r - d₁) % 2 = 0 then -1
               else -(((k : ℚ) - 3 + (((6 + r - d₁) / 2 : ℕ) : ℚ)) + 1) /
                 ((k : ℚ) - 3 + (((6 + r - d₁) / 2 : ℕ) : ℚ))
             else 0) *
            (if d₂ = 0 then 1
             else if (6 + r - d) % 2 = 0 then if d₂ = 2 then 1 else 0
             else if d₂ = 2 then
               (((k : ℚ) - 3 + (((6 + r - d) / 2 : ℕ) : ℚ)) - 1) /
                 ((k : ℚ) - 3 + (((6 + r - d) / 2 : ℕ) : ℚ))
             else 0) := by
        intro d₁ d₂ hd₁ hd₂
        rw [ite_eq_left (by omega), U17_4_sub_eval (by omega), U17_4_sub_eval (by omega),
          J17_4_eval_of_ge (by omega) (by omega)]
        have hid₁ : i - d₁ = 2 * k + r - d₁ := by omega
        have hj_eq : j = 2 * k + r - d := by omega
        have hmod : ∀ s ≤ 6, (2 * k + r - s) % 2 = (6 + r - s) % 2 := fun _ _ ↦ by omega
        have heq_iff : (i - d₁ = j - d₂) ↔ (6 + r - d₁ = 6 + r - (d + d₂)) := by omega
        have hdiv_cast : ∀ s ≤ 6,
            (((2 * k + r - s) / 2 : ℕ) : ℚ) = (k : ℚ) - 3 + (((6 + r - s) / 2 : ℕ) : ℚ) := by
          intro s hs
          rw [show (2 * k + r - s) / 2 = k - 3 + (6 + r - s) / 2 by omega,
            Nat.cast_add, Nat.cast_sub (by omega)]
          norm_num
        simp only [heq_iff]
        rw [hr_def, hk_def, hid₁, hj_eq,
          hmod d₁ (by omega), hmod d (by omega),
          hdiv_cast d₁ (by omega), hdiv_cast d (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [heval 0 0 (by omega) (by omega), heval 0 1 (by omega) (by omega),
        heval 0 2 (by omega) (by omega), heval 1 0 (by omega) (by omega),
        heval 1 1 (by omega) (by omega), heval 1 2 (by omega) (by omega),
        heval 2 0 (by omega) (by omega), heval 2 1 (by omega) (by omega),
        heval 2 2 (by omega) (by omega)]
      interval_cases r <;> interval_cases d <;>
        first | (norm_num; done) | (norm_num; field_simp; ring)

private theorem det_J17_4_leadPrincipal (n : ℕ) :
    (J17_4.leadPrincipal n).det =
      if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) else -(((n / 2 : ℕ) : ℚ) + 1) := by
  let S : ℕ → ℚ := fun m ↦
    if m % 2 = 0 then ((m / 2 : ℕ) : ℚ) else -(((m / 2 : ℕ) : ℚ) + 1)
  change (J17_4.leadPrincipal n).det = S n
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp [J17_4, S]
    · simp only [S]; rw [Matrix.det_fin_two]; simp [J17_4]
  · have hsplit : (J17_4.leadPrincipal n).det =
        (Matrix.toSquareBlockProp (J17_4.leadPrincipal n) fun i : Fin (n + 1) ↦ i.1 < n).det *
          (Matrix.toSquareBlockProp (J17_4.leadPrincipal n)
            fun i : Fin (n + 1) ↦ ¬ i.1 < n).det := by
      refine Matrix.twoBlockTriangular_det' _ (fun i : Fin (n + 1) ↦ i.1 < n) ?_
      intro i hi j hj
      rw [Matrix.leadPrincipal_apply]
      dsimp [J17_4]
      split_ifs <;> first | rfl | (exfalso; omega)
    have htop : (Matrix.toSquareBlockProp (J17_4.leadPrincipal n)
        fun i : Fin (n + 1) ↦ i.1 < n).det = (J17_4.leadPrincipal (n - 1)).det := by
      let e : {i : Fin (n + 1) // i.1 < n} ≃ Fin (n - 1 + 1) :=
        { toFun := fun i ↦ ⟨i.1.1, by have := i.2; omega⟩
          invFun := fun j ↦ ⟨⟨j.1, by have := j.2; omega⟩, by dsimp; have := j.2; omega⟩
          left_inv := fun ⟨i, _⟩ ↦ by ext; rfl
          right_inv := fun j ↦ by ext; rfl }
      rw [← Matrix.det_reindex_self e]
      congr 1
    have hbot : (Matrix.toSquareBlockProp (J17_4.leadPrincipal n)
        fun i : Fin (n + 1) ↦ ¬ i.1 < n).det = J17_4 n n := by
      let e : {i : Fin (n + 1) // ¬ i.1 < n} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨⟨n, by omega⟩, by dsimp; omega⟩
          left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
          right_inv := fun x ↦ (Fin.eq_zero x).symm }
      rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
      rfl
    have hih := ih (n - 1) (by omega)
    let k := n / 2
    let r := n % 2
    have hnr : n = 2 * k + r := (Nat.div_add_mod n 2).symm
    have hr2 : r < 2 := Nat.mod_lt n (by omega)
    have hk1 : 1 ≤ k := by omega
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsplit, htop, hbot, hih]
    interval_cases r
    · have hne : n = 2 * k := by omega
      have hJ : J17_4 (2 * k) (2 * k) = -1 := J17_4_diag_even hk1
      have hSp : S (2 * k - 1) = -(k : ℚ) := by
        dsimp [S]
        rw [ite_eq_right (by omega), show (2 * k - 1) / 2 = k - 1 by omega, hkm1]
        ring
      have hSn : S (2 * k) = k := by
        dsimp [S]
        rw [ite_eq_left (by omega), show (2 * k) / 2 = k by omega]
      rw [hne, hJ, hSp, hSn]
      ring
    · have hne : n = 2 * k + 1 := by omega
      have hJ : J17_4 (2 * k + 1) (2 * k + 1) = -(((k : ℚ) + 1) / (k : ℚ)) := J17_4_diag_odd hk1
      have hSp : S (2 * k) = k := by
        dsimp [S]
        rw [ite_eq_left (by omega), show (2 * k) / 2 = k by omega]
      have hSn : S (2 * k + 1) = -((k : ℚ) + 1) := by
        dsimp [S]
        rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]
      rw [hne, show 2 * k + 1 - 1 = 2 * k by omega, hJ, hSp, hSn]
      field_simp

/-- **Hankel transform of `0` followed by `ex17ASeq`**:
the Hankel transform of `0, 1, -1, 1, -2, 3, -6, 10, -20, ...` (i.e. `ex17ASeq` prepended with
`0`) is `0, -1, 1, -2, 2, -3, 3, -4, 4, -5, 5, ...`, given by
`if n % 2 = 0 then (n / 2 : ℤ) else -((n / 2 : ℤ) + 1)`. -/
theorem hankelTransform_ex17ASeq_prepend_zero (n : ℕ) :
    hankelTransform (fun m ↦ match m with | 0 => 0 | k + 1 => ex17ASeq k) n =
      if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ) + 1) := by
  apply Int.cast_injective (α := ℚ)
  have hmap := map_hankelTransform (Int.castRingHom ℚ)
    (fun m ↦ match m with | 0 => (0 : ℤ) | k + 1 => ex17ASeq k) n
  simp only [Int.coe_castRingHom] at hmap
  rw [hmap]
  have hcast : ∀ m : ℕ,
      ((match m with | 0 => (0 : ℤ) | k + 1 => ex17ASeq k : ℤ) : ℚ) =
        match m with | 0 => 0 | k + 1 => (ex17ASeq k : ℚ) := fun m ↦ by
    cases m <;> simp
  simp_rw [hcast]
  have hE₀ : ex17RiordanProd.IsNormalized := by
    simp [ex17RiordanProd, Combinatorics.RiordanArray.isNormalized_iff]
  have hE₁ : PowerSeries.coeff 1 ex17RiordanProd.f = 1 := by
    dsimp [ex17RiordanProd]
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  rw [hankelTransform_eq_det_riordanHankelCongr ex17RiordanProd hE₀ hE₁, M17_4_eq_congr,
    ← M17_4_eq_ltCongr, det_leadPrincipal_ltCongr _ _ n, det_J17_4_leadPrincipal n]
  · split_ifs <;> push_cast <;> rfl
  · intro i k hik
    dsimp [U17_4]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro i
    dsimp [U17_4]
    simp

end Papers.arxiv_2505_16718
