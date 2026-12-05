module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Two-color partitions with evens in one color", arXiv:2512.23391,
   https://arxiv.org/abs/2512.23391, DOI: https://doi.org/10.1142/S1793042126500995. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23391.OverpartitionIdentities
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

/-!
# Mod-16 Generating Series, Repaired Theorems 1 & 2, and Literal Disproofs for `F0` and `F1`

Section 3 generating-function derivation, repaired Theorems 1 and 2, and disproofs of the
literal unsigned product formulas for
`arXiv:2512.23391` by George E. Andrews and Mohamed El Bachraoui. (The combinatorial bridge and
Corollary 1–2 refutations and repairs live in `ModSixteenCorollaries`.)

## Main declarations

- Section 3 identities (`\eqref{F0-F1}`, `\eqref{F0pF1}`, `\eqref{F0-hlp-1}`, `\eqref{F0-hlp-2}`):
  `f0Series_sub_f1Series_mul_tprod_pentagonal`,
  `f0Series_sub_f1Series_eq_tprod_pentagonal_ringInverse`,
  `f0Series_add_f1Series_mul_tprod_pentagonal`,
  `f0Series_add_f1Series_eq_tprod_pentagonal_ringInverse`,
  `f0Series_sub_f1Series_eq_tprod_pentagonal_inv`,
  `f0Series_add_f1Series_eq_tprod_pentagonal_inv`, `ramanujanPsi_eq_tsum_int`,
  `tprod_mod4_one_three_add_eq_tsum`, `tprod_mod4_one_three_sub_eq_tsum`,
  `tsum_one_add_negOnePow_smul_eq`, `tsum_one_sub_negOnePow_smul_eq`,
  `tprod_mod16_six_ten_eq_tsum`, `tprod_mod16_two_fourteen_eq_tsum`.
- Repaired Theorems 1 & 2: `f0Series_mul_tprod_eq`, `f0Series_eq_tprod_ringInverse`,
  `f0Series_eq_tprod_inv`, `f1Series_mul_tprod_eq`, `f1Series_eq_tprod_ringInverse`,
  `f1Series_eq_tprod_inv`.
- Literal disproofs: `literal_thm_mainF0_false`, `literal_thm_mainF0_field_false`,
  `literal_thm_mainF1_false`, `literal_thm_mainF1_field_false`.
- Denominator and truncation helpers: `eq_ringInverse_mul_of_mul_eq`,
  `tprod_mod_denom_constantCoeff`, `isUnit_tprod_mod_denom`, `coeff_eq_of_X_pow_dvd_sub`,
  `X_pow_7_dvd_repaired_rhs1`, `X_pow_7_dvd_literal_rhs1`, `X_pow_4_dvd_repaired_rhs2`,
  `X_pow_4_dvd_literal_rhs2`.

## Source correspondence (`GEA-MEL_2-color_even1colr.tex`)

- §1: repaired Theorems 1–2 and literal disproofs.
- §3 (`\eqref{F0-F1}`–`\eqref{F0-hlp-2}`): exact Jacobi triple product derivation.

## Formalization Notes

1. In Theorem 1 (`\label{thm mainF0}`, `GEA-MEL_2-color_even1colr.tex:121-126`) and
   `\eqref{F0-hlp-2}` (`line 366`), `(q^{16}, q^6, q^{10}; q^{16})_\infty` has wrong signs on
   `q^6, q^{10}`; the true numerator is `(q^{16}, -q^6, -q^{10}; q^{16})_\infty` (disproved at
   `q^6`: `24 ≠ 22`).
2. In Theorem 2 (`\label{thm mainF1}`, `GEA-MEL_2-color_even1colr.tex:134-139`, `line 379`),
   `q (q^{16}, q^2, q^{14}; q^{16})_\infty` has wrong signs on `q^2, q^{14}`; the true numerator
   is `q (q^{16}, -q^2, -q^{14}; q^{16})_\infty` (disproved at `q^3`: `4 ≠ 2`).
3. The resulting refutations and repaired overlined interpretations for Corollaries 1 and 2
   (`lines 128-145`) are formalized in `ModSixteenCorollaries`.
-/

public section

namespace Papers.arxiv_2512_23391

open PowerSeries (X expand rescale pentagonalSeries ramanujanPsi signedTriangularSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

attribute [local grind →] TwoColorPartition.parts_pos
/-! ### Algebraic Denominator and `PowerSeries.map` Helpers -/

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : a = Ring.inverse b := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  rw [← mul_one a, ← Ring.mul_inverse_cancel b hb, ← mul_assoc, h, one_mul]

/-- Solve `f * d = n` as `f = n * Ring.inverse d` when `d` is a unit in `R⟦X⟧`. -/
theorem eq_ringInverse_mul_of_mul_eq {R : Type*} [CommRing R] {f d n : R⟦X⟧}
    (hd : IsUnit d) (h : f * d = n) : f = n * Ring.inverse d := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel d hd, mul_one]

private theorem eq_mul_inv_of_mul_eq {K : Type*} [Field K] {f d n : K⟦X⟧}
    (hd : d.constantCoeff ≠ 0) (h : f * d = n) : f = n * d⁻¹ := by
  rw [← h, mul_assoc, PowerSeries.mul_inv_cancel d hd, mul_one]

private theorem map_tprod_one_add_mul_pow {A R : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] [CommRing R] [TopologicalSpace R] [T2Space R] (φ : A →+* R)
    (c : A⟦X⟧) {q : A⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    PowerSeries.map φ (∏' n : ℕ, (1 + c * q ^ n)) =
      ∏' n : ℕ, (1 + PowerSeries.map φ c * PowerSeries.map φ q ^ n) := by
  have hq' : PowerSeries.constantCoeff (PowerSeries.map φ q) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hq, map_zero]
  ext d
  rw [PowerSeries.coeff_map, (PowerSeries.hasProd_one_add_mul_pow c hq).tprod_eq,
    PowerSeries.coeff_mk,
    (PowerSeries.hasProd_one_add_mul_pow (PowerSeries.map φ c) hq').tprod_eq,
    PowerSeries.coeff_mk, ← PowerSeries.coeff_map]
  simp only [map_prod, map_add, map_one, map_mul, map_pow]

private theorem map_tprod_one_sub_mul_pow {A R : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] [CommRing R] [TopologicalSpace R] [T2Space R] (φ : A →+* R)
    (c : A⟦X⟧) {q : A⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    PowerSeries.map φ (∏' n : ℕ, (1 - c * q ^ n)) =
      ∏' n : ℕ, (1 - PowerSeries.map φ c * PowerSeries.map φ q ^ n) := by
  simpa only [neg_mul, map_neg, ← sub_eq_add_neg] using map_tprod_one_add_mul_pow φ (-c) hq

private theorem map_tprod_one_add_X_pow_lin {A R : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] [CommRing R] [TopologicalSpace R] [T2Space R] (φ : A →+* R)
    {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    PowerSeries.map φ (∏' n : ℕ, (1 + (X : A⟦X⟧) ^ (a * n + b))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (a * n + b)) := by
  have h1 : (fun n : ℕ ↦ 1 + (X : A⟦X⟧) ^ (a * n + b)) =
      fun n : ℕ ↦ 1 + (X : A⟦X⟧) ^ b * ((X : A⟦X⟧) ^ a) ^ n := by
    funext n; rw [add_comm (a * n) b, pow_add, pow_mul]
  have h2 : (fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (a * n + b)) =
      fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ b * ((X : R⟦X⟧) ^ a) ^ n := by
    funext n; rw [add_comm (a * n) b, pow_add, pow_mul]
  rw [h1, h2, map_tprod_one_add_mul_pow φ ((X : A⟦X⟧) ^ b) (by simp [ha]), map_pow, map_pow,
    PowerSeries.map_X]

private theorem map_tprod_one_sub_X_pow_lin {A R : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] [CommRing R] [TopologicalSpace R] [T2Space R] (φ : A →+* R)
    {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    PowerSeries.map φ (∏' n : ℕ, (1 - (X : A⟦X⟧) ^ (a * n + b))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (a * n + b)) := by
  have h1 : (fun n : ℕ ↦ 1 - (X : A⟦X⟧) ^ (a * n + b)) =
      fun n : ℕ ↦ 1 - (X : A⟦X⟧) ^ b * ((X : A⟦X⟧) ^ a) ^ n := by
    funext n; rw [add_comm (a * n) b, pow_add, pow_mul]
  have h2 : (fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (a * n + b)) =
      fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ b * ((X : R⟦X⟧) ^ a) ^ n := by
    funext n; rw [add_comm (a * n) b, pow_add, pow_mul]
  rw [h1, h2, map_tprod_one_sub_mul_pow φ ((X : A⟦X⟧) ^ b) (by simp [ha]), map_pow, map_pow,
    PowerSeries.map_X]

/-- The common `q`-product denominator `(X; X^2)_\infty (X^2; X^2)_\infty^2` has constant
coefficient `1`. -/
theorem tprod_mod_denom_constantCoeff {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.constantCoeff
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2) = 1 := by
  have h1 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ n) := by
    congr 1; funext n; rw [add_comm, pow_add, pow_one, pow_mul]
  have h2 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 2) ^ n) := by
    congr 1; funext n; rw [mul_add, mul_one, add_comm, pow_add, pow_mul]
  rw [map_mul, map_pow, h1, h2,
    PowerSeries.constantCoeff_tprod_one_sub_mul_pow (X : R⟦X⟧) (by simp),
    PowerSeries.constantCoeff_tprod_one_sub_mul_pow ((X : R⟦X⟧) ^ 2) (by simp)]
  simp

/-- The common `q`-product denominator `(X; X^2)_\infty (X^2; X^2)_\infty^2` is a unit in
`R⟦X⟧`. -/
theorem isUnit_tprod_mod_denom {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    IsUnit
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, tprod_mod_denom_constantCoeff]
  exact isUnit_one

/-- Equal coefficients at degree `n` from divisibility `X ^ (n + 1) ∣ f - g`. -/
theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : f.coeff n = g.coeff n := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

/-! ### Section 3 Generating-Function Identities and JTP Specializations -/

section SectionThree

section CommRingEqs
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Cleared-denominator generating-series form of `\eqref{F0-F1}`:
`(f0Series R - f1Series R) * (-X; X^2)_\infty * (X; X)_\infty = 1`. -/
theorem f0Series_sub_f1Series_mul_tprod_pentagonal :
    (f0Series R - f1Series R) * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        pentagonalSeries R = 1 := by
  have h := f0Series_sub_f1Series_mul_tprod_eq_one R
  rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2)] at h
  rw [show (f0Series R - f1Series R) * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        pentagonalSeries R =
      (f0Series R - f1Series R) * ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R))) by
    rw [PowerSeries.tprod_one_sub_odd_mul_expand_two]; ring]
  simpa only [mul_assoc] using h

/-- `Ring.inverse` form of `\eqref{F0-F1}`. -/
theorem f0Series_sub_f1Series_eq_tprod_pentagonal_ringInverse :
    f0Series R - f1Series R =
      Ring.inverse ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * pentagonalSeries R) :=
  eq_ringInverse_of_mul_eq_one (by simpa only [mul_assoc] using
    f0Series_sub_f1Series_mul_tprod_pentagonal R)

/-- Cleared-denominator generating-series form of `\eqref{F0pF1}`:
`(f0Series R + f1Series R) * (X; X^2)_\infty * (X; X)_\infty = 1`. -/
theorem f0Series_add_f1Series_mul_tprod_pentagonal :
    (f0Series R + f1Series R) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        pentagonalSeries R = 1 := by
  have h := fSeries_mul_tprod_eq_one R
  rw [← f0Series_add_f1Series,
    ← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2)] at h
  rw [show (f0Series R + f1Series R) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        pentagonalSeries R =
      (f0Series R + f1Series R) * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)) by
    nth_rw 1 [← PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)]; ring]
  exact h

/-- `Ring.inverse` form of `\eqref{F0pF1}`. -/
theorem f0Series_add_f1Series_eq_tprod_pentagonal_ringInverse :
    f0Series R + f1Series R =
      Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * pentagonalSeries R) :=
  eq_ringInverse_of_mul_eq_one (by simpa only [mul_assoc] using
    f0Series_add_f1Series_mul_tprod_pentagonal R)

end CommRingEqs

section FieldEqs
variable (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]

/-- Quotient form of `\eqref{F0-F1}` over a topological field `K`. -/
theorem f0Series_sub_f1Series_eq_tprod_pentagonal_inv :
    f0Series K - f1Series K =
      ((∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (2 * n + 1))) * pentagonalSeries K)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one fun hc ↦ ?_).mpr
    (by simpa only [mul_assoc] using f0Series_sub_f1Series_mul_tprod_pentagonal K)
  have h0 := congrArg PowerSeries.constantCoeff (f0Series_sub_f1Series_mul_tprod_pentagonal K)
  rw [mul_assoc, map_mul, hc, mul_zero] at h0
  exact zero_ne_one h0

/-- Quotient form of `\eqref{F0pF1}` over a topological field `K`. -/
theorem f0Series_add_f1Series_eq_tprod_pentagonal_inv :
    f0Series K + f1Series K =
      ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) * pentagonalSeries K)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one fun hc ↦ ?_).mpr
    (by simpa only [mul_assoc] using f0Series_add_f1Series_mul_tprod_pentagonal K)
  have h0 := congrArg PowerSeries.constantCoeff (f0Series_add_f1Series_mul_tprod_pentagonal K)
  rw [mul_assoc, map_mul, hc, mul_zero] at h0
  exact zero_ne_one h0

end FieldEqs

private def intToTri : ℤ → ℕ
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

private def intEquivTri : ℤ ≃ ℕ where
  toFun := intToTri
  invFun n := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
  left_inv k := by
    cases k with
    | ofNat n => simp [intToTri]
    | negSucc n =>
      simp [intToTri, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  right_inv n := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [intToTri]
    · simp [intToTri, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

private theorem tri_intToTri (k : ℤ) :
    intToTri k * (intToTri k + 1) / 2 = (2 * k ^ 2 + k).toNat := by
  have ht := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (intToTri k)))
  cases k with
  | ofNat n =>
    simp only [intToTri, Int.ofNat_eq_natCast] at ht ⊢
    rw [show (2 * (n : ℤ) ^ 2 + n) = ((2 * n ^ 2 + n : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
    linarith
  | negSucc n =>
    simp only [intToTri] at ht ⊢
    rw [show 2 * (Int.negSucc n) ^ 2 + Int.negSucc n = (((2 * n + 1) * (n + 1) : ℕ) : ℤ) by
      rw [Int.negSucc_eq]; push_cast; ring, Int.toNat_natCast]
    linarith

private theorem two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private theorem two_mul_tri_pred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri_nat m

private theorem jacobiTerm_two_mul_pow {R : Type*} [CommRing R] (u v : ℕ) (m : ℤ) :
    QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ (2 * u)) ((X : R⟦X⟧) ^ (2 * v)) m =
      (X : R⟦X⟧) ^ ((u + v) * m ^ 2 + (u - v : ℤ) * m).toNat := by
  have ht1 : ∀ k : ℕ, 2 * u * (k * (k + 1) / 2) = u * (k * (k + 1)) := fun k ↦ by
    rw [mul_assoc, mul_left_comm 2 u,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))]
  have ht2 : ∀ k : ℕ, 2 * v * (k * (k - 1) / 2) = v * (k * (k - 1)) := fun k ↦ by
    rcases k with _ | j
    · simp
    · rw [Nat.add_sub_cancel, Nat.mul_comm (j + 1) j, mul_assoc, mul_left_comm 2 v,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))]
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1; rw [ht1, ht2]
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have hexp : ((u : ℤ) + v) * ((k + 1 : ℕ) : ℤ) ^ 2 + ((u : ℤ) - v) * (k + 1 : ℕ) =
          ((u * ((k + 1) * (k + 1 + 1)) + v * ((k + 1) * k) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp, Int.toNat_natCast]
  | negSucc n =>
    simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    rw [ht1 n, mul_assoc 2 v, mul_left_comm 2 v,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self _))]
    have hexp : ((u : ℤ) + v) * (Int.negSucc n) ^ 2 + ((u : ℤ) - v) * Int.negSucc n =
        ((u * (n * (n + 1)) + v * ((n + 1) * (n + 1 + 1)) : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hexp, Int.toNat_natCast]

private theorem jacobiTerm_ten_six {R : Type*} [CommRing R] (m : ℤ) :
    QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 10) ((X : R⟦X⟧) ^ 6) m =
      (X : R⟦X⟧) ^ (8 * m ^ 2 + 2 * m).toNat := by
  simpa using jacobiTerm_two_mul_pow (R := R) 5 3 m

private theorem jacobiTerm_fourteen_two {R : Type*} [CommRing R] (m : ℤ) :
    QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 14) ((X : R⟦X⟧) ^ 2) m =
      (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat := by
  simpa using jacobiTerm_two_mul_pow (R := R) 7 1 m

private theorem hasSum_ramanujanPsi_int (R : Type*) [Semiring R] [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat) (PowerSeries.ramanujanPsi R) := by
  refine (intEquivTri.hasSum_iff.mpr (PowerSeries.hasSum_ramanujanPsi (R := R))).congr_fun ?_
  intro k
  change _ = (X : R⟦X⟧) ^ (intToTri k * (intToTri k + 1) / 2)
  rw [tri_intToTri]

/-- Bilateral `tsum` expansion of `ramanujanPsi R` over `ℤ` with exponents `2 * k ^ 2 + k`. -/
theorem ramanujanPsi_eq_tsum_int (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.ramanujanPsi R = ∑' k : ℤ, (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat :=
  (hasSum_ramanujanPsi_int R).tsum_eq.symm

/-- Jacobi triple product specialization (`q ↦ q^4, x = q^{-1}`) with positive signs:
`(-X; X^4)_\infty (-X^3; X^4)_\infty (X^4; X^4)_\infty = ∑' k : ℤ, X ^ (2k^2 + k)`. -/
theorem tprod_mod4_one_three_add_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 1))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 3))) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      ∑' k : ℤ, (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat := by
  rw [← PowerSeries.ramanujanPsi_eq_tprod, ramanujanPsi_eq_tsum_int]

/-- Jacobi triple product specialization (`q ↦ q^4, x = q^{-1}`) with negative signs:
`(X; X^4)_\infty (X^3; X^4)_\infty (X^4; X^4)_\infty = ∑' k : ℤ, (-1)^k X ^ (2k^2 + k)`. -/
theorem tprod_mod4_one_three_sub_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 3))) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      ∑' k : ℤ, k.negOnePow • (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat := by
  rw [← PowerSeries.signedTriangularSeries_eq_tprod,
    (PowerSeries.hasSum_signedTriangularSeries_int (R := R)).tsum_eq]

private theorem hasSum_eight_two (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℤ ↦ (X : R⟦X⟧) ^ (8 * m ^ 2 + 2 * m).toNat)
      (PowerSeries.mk fun d ↦ PowerSeries.coeff d
        (∑ m ∈ Finset.Icc (-(d : ℤ)) d, (X : R⟦X⟧) ^ (8 * m ^ 2 + 2 * m).toNat)) := by
  have h := PowerSeries.hasSum_jacobiTerm (a := (X : R⟦X⟧) ^ 10) (b := (X : R⟦X⟧) ^ 6)
    (by simp) (by simp)
  rw [show QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 10) ((X : R⟦X⟧) ^ 6) =
      fun m : ℤ ↦ (X : R⟦X⟧) ^ (8 * m ^ 2 + 2 * m).toNat from funext jacobiTerm_ten_six] at h
  exact h

private theorem hasSum_eight_six (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℤ ↦ (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat)
      (PowerSeries.mk fun d ↦ PowerSeries.coeff d
        (∑ m ∈ Finset.Icc (-(d : ℤ)) d, (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat)) := by
  have h := PowerSeries.hasSum_jacobiTerm (a := (X : R⟦X⟧) ^ 14) (b := (X : R⟦X⟧) ^ 2)
    (by simp) (by simp)
  rw [show QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 14) ((X : R⟦X⟧) ^ 2) =
      fun m : ℤ ↦ (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat from
    funext jacobiTerm_fourteen_two] at h
  exact h

private theorem abs_le_eight_sq_add_two (m : ℤ) : |m| ≤ 8 * m ^ 2 + 2 * m := by
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

private theorem abs_le_eight_sq_add_six (m : ℤ) : |m| ≤ 8 * m ^ 2 + 6 * m := by
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]
    have h1 : (0 : ℤ) ≤ -m := by omega
    have h2 : (0 : ℤ) ≤ -8 * m - 7 := by omega
    linarith [mul_nonneg h1 h2, show (-m) * (-8 * m - 7) = 8 * m ^ 2 + 7 * m by ring]

private theorem hasSum_two_nsmul_of_coeff_zero {R ι : Type*} [CommRing R] [TopologicalSpace R]
    {f : ι → R⟦X⟧} {s : R⟦X⟧} (F : ℕ → Finset ι)
    (hF : ∀ d i, i ∉ F d → PowerSeries.coeff d (f i) = 0)
    (hs : ∀ d, PowerSeries.coeff d s = ∑ i ∈ F d, PowerSeries.coeff d (f i)) :
    HasSum (fun i ↦ (2 : ℕ) • f i) ((2 : ℕ) • s) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [map_nsmul, hs d, Finset.smul_sum]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by rw [map_nsmul, hF d i hi, smul_zero]

/-- Even-index selection in `\eqref{F0-hlp-1}`:
`∑' k : ℤ, (1 + (-1)^k) X^{2k^2+k} = 2 • ∑' m : ℤ, X^{8m^2+2m}`. -/
theorem tsum_one_add_negOnePow_smul_eq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∑' k : ℤ, (1 + (k.negOnePow : ℤ)) • (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat =
      (2 : ℕ) • ∑' m : ℤ, (X : R⟦X⟧) ^ (8 * m ^ 2 + 2 * m).toNat := by
  have hbase := hasSum_eight_two R
  set L : R⟦X⟧ := PowerSeries.mk fun d ↦ PowerSeries.coeff d
    (∑ m ∈ Finset.Icc (-(d : ℤ)) d, (X : R⟦X⟧) ^ (8 * m ^ 2 + 2 * m).toNat)
  have h2L : HasSum (fun m : ℤ ↦ (2 : ℕ) • (X : R⟦X⟧) ^ (8 * m ^ 2 + 2 * m).toNat)
      ((2 : ℕ) • L) := by
    refine hasSum_two_nsmul_of_coeff_zero (fun d ↦ Finset.Icc (-(d : ℤ)) d) ?_ ?_
    · intro d m hm
      rw [PowerSeries.coeff_X_pow]; split_ifs with h
      · exfalso; apply hm
        have hnonneg : (0 : ℤ) ≤ 8 * m ^ 2 + 2 * m :=
          (abs_nonneg m).trans (abs_le_eight_sq_add_two m)
        have hdm : |m| ≤ (d : ℤ) := by
          have := abs_le_eight_sq_add_two m
          have hcast : ((8 * m ^ 2 + 2 * m).toNat : ℤ) = 8 * m ^ 2 + 2 * m :=
            Int.toNat_of_nonneg hnonneg
          omega
        exact Finset.mem_Icc.mpr (abs_le.mp hdm)
      · rfl
    · intro d; rw [PowerSeries.coeff_mk, map_sum]
  have hinj : Function.Injective (fun m : ℤ ↦ 2 * m) := fun a b h ↦ by dsimp only at h; omega
  have hsum : HasSum (fun k : ℤ ↦ (1 + (k.negOnePow : ℤ)) • (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat)
      ((2 : ℕ) • L) := by
    refine (hinj.hasSum_iff fun k hk ↦ ?_).mp (h2L.congr_fun fun m ↦ ?_)
    · obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
      · exact absurd ⟨j, rfl⟩ hk
      · rw [Int.negOnePow_odd (2 * j + 1) ⟨j, rfl⟩]; simp
    · dsimp only [Function.comp_def]
      rw [Int.negOnePow_even (2 * m) (even_two_mul m), Units.val_one,
        show (1 + (1 : ℤ)) = (2 : ℤ) by rfl,
        show 2 * (2 * m) ^ 2 + 2 * m = 8 * m ^ 2 + 2 * m by ring, two_zsmul, two_nsmul]
  rw [hsum.tsum_eq, hbase.tsum_eq]

/-- Odd-index selection for `F_1`:
`∑' k : ℤ, (1 - (-1)^k) X^{2k^2+k} = 2 • (X * ∑' m : ℤ, X^{8m^2+6m})`. -/
theorem tsum_one_sub_negOnePow_smul_eq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∑' k : ℤ, (1 - (k.negOnePow : ℤ)) • (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat =
      (2 : ℕ) • ((X : R⟦X⟧) * ∑' m : ℤ, (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat) := by
  have hbase := hasSum_eight_six R
  set L : R⟦X⟧ := PowerSeries.mk fun d ↦ PowerSeries.coeff d
    (∑ m ∈ Finset.Icc (-(d : ℤ)) d, (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat)
  have hzero : ∀ d : ℕ, ∀ m : ℤ, m ∉ Finset.Icc (-(d : ℤ)) d →
      PowerSeries.coeff d ((X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat) = 0 := by
    intro d m hm
    rw [PowerSeries.coeff_X_pow]; split_ifs with h
    · exfalso; apply hm
      have hnonneg : (0 : ℤ) ≤ 8 * m ^ 2 + 6 * m :=
        (abs_nonneg m).trans (abs_le_eight_sq_add_six m)
      have hdm : |m| ≤ (d : ℤ) := by
        have := abs_le_eight_sq_add_six m
        have hcast : ((8 * m ^ 2 + 6 * m).toNat : ℤ) = 8 * m ^ 2 + 6 * m :=
          Int.toNat_of_nonneg hnonneg
        omega
      exact Finset.mem_Icc.mpr (abs_le.mp hdm)
    · rfl
  have h2L : HasSum
      (fun m : ℤ ↦ (2 : ℕ) • ((X : R⟦X⟧) * (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat))
      ((2 : ℕ) • ((X : R⟦X⟧) * L)) := by
    refine hasSum_two_nsmul_of_coeff_zero (fun d ↦ Finset.Icc (-(d : ℤ)) d) ?_ ?_
    · intro d m hm
      rw [← pow_succ', PowerSeries.coeff_X_pow]; split_ifs with h
      · exfalso; apply hm
        have hnonneg : (0 : ℤ) ≤ 8 * m ^ 2 + 6 * m :=
          (abs_nonneg m).trans (abs_le_eight_sq_add_six m)
        have hdm : |m| ≤ (d : ℤ) := by
          have := abs_le_eight_sq_add_six m
          have hcast : ((8 * m ^ 2 + 6 * m).toNat : ℤ) = 8 * m ^ 2 + 6 * m :=
            Int.toNat_of_nonneg hnonneg
          omega
        exact Finset.mem_Icc.mpr (abs_le.mp hdm)
      · rfl
    · intro d
      cases d with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.constantCoeff_X, zero_mul]
        refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
        rw [← pow_succ', PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _).symm]
      | succ k =>
        have hk : PowerSeries.coeff (k + 1) ((X : R⟦X⟧) * L) = PowerSeries.coeff k L := by
          rw [← pow_one (X : R⟦X⟧), PowerSeries.coeff_X_pow_mul']
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        have hLk : PowerSeries.coeff k L =
            PowerSeries.coeff k (∑ m ∈ Finset.Icc (-(k : ℤ)) k,
              (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat) :=
          PowerSeries.coeff_mk _ _
        rw [hk, hLk, map_sum]
        have hsub : Finset.Icc (-(k : ℤ)) k ⊆ Finset.Icc (-(k + 1 : ℤ)) (k + 1) := by
          intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
        rw [Finset.sum_subset hsub (fun m _ hm ↦ hzero k m hm)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← pow_one (X : R⟦X⟧), PowerSeries.coeff_X_pow_mul']
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
  have hinj : Function.Injective (fun m : ℤ ↦ -(2 * m + 1)) := fun a b h ↦ by
    dsimp only at h; omega
  have hsum : HasSum (fun k : ℤ ↦ (1 - (k.negOnePow : ℤ)) • (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat)
      ((2 : ℕ) • ((X : R⟦X⟧) * L)) := by
    refine (hinj.hasSum_iff fun k hk ↦ ?_).mp (h2L.congr_fun fun m ↦ ?_)
    · obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
      · rw [Int.negOnePow_even (2 * j) (even_two_mul j)]; simp
      · exact absurd ⟨-(j + 1), by ring⟩ hk
    · dsimp only [Function.comp_def]
      have hodd : (-(2 * m + 1)).negOnePow = -1 := by
        rw [Int.negOnePow_neg]; exact Int.negOnePow_odd (2 * m + 1) ⟨m, rfl⟩
      have hnonneg : (0 : ℤ) ≤ 8 * m ^ 2 + 6 * m :=
        (abs_nonneg m).trans (abs_le_eight_sq_add_six m)
      have heq : 2 * (-(2 * m + 1)) ^ 2 + -(2 * m + 1) = 8 * m ^ 2 + 6 * m + 1 := by ring
      rw [hodd, Units.val_neg, Units.val_one, show (1 - (-1 : ℤ)) = (2 : ℤ) by rfl, heq,
        Int.toNat_add hnonneg (by decide), Int.toNat_one, pow_succ', two_zsmul, two_nsmul]
  rw [hsum.tsum_eq, hbase.tsum_eq]

private theorem tprod_mod16_jacobi_aux {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b = 16) :
    expand 16 (NeZero.ne 16) (pentagonalSeries R) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + b))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + a))) =
      ∑' m : ℤ, QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ a) ((X : R⟦X⟧) ^ b) m := by
  have h := PowerSeries.jacobi_triple_product (a := (X : R⟦X⟧) ^ a) (b := (X : R⟦X⟧) ^ b)
    (by simp [ha]) (by simp [hb])
  have hX : (X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ b = (X : R⟦X⟧) ^ 16 := by rw [← pow_add, hab]
  rw [PowerSeries.expand_pentagonalSeries_eq_tprod,
    congrArg tprod (funext fun n ↦ by rw [hX, ← pow_mul] :
      (fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (16 * (n + 1))) =
        fun n ↦ 1 - ((X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ b) ^ (n + 1)),
    congrArg tprod (funext fun n ↦ by rw [hX, ← pow_mul, ← pow_add, add_comm b] :
      (fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (16 * n + b)) =
        fun n ↦ 1 + (X : R⟦X⟧) ^ b * ((X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ b) ^ n),
    congrArg tprod (funext fun n ↦ by rw [hX, ← pow_mul, ← pow_add, add_comm a] :
      (fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (16 * n + a)) =
        fun n ↦ 1 + (X : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ b) ^ n)]
  rw [← h]; ring

/-- Jacobi triple product specialization (`q ↦ q^{16}, x = q^{-6}`) for `\eqref{F0-hlp-2}`:
`∑' m : ℤ, X ^ (8m^2 + 2m) =
  (X^{16}; X^{16})_\infty (-X^6; X^{16})_\infty (-X^{10}; X^{16})_\infty`. -/
theorem tprod_mod16_six_ten_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    expand 16 (NeZero.ne 16) (pentagonalSeries R) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10))) =
      ∑' m : ℤ, (X : R⟦X⟧) ^ (8 * m ^ 2 + 2 * m).toNat := by
  rw [tprod_mod16_jacobi_aux (R := R) (by decide) (by decide) rfl]
  exact congrArg tsum (funext jacobiTerm_ten_six)

/-- Jacobi triple product specialization (`q ↦ q^{16}, x = q^{-2}`) for `F_1`:
`∑' m : ℤ, X ^ (8m^2 + 6m) =
  (X^{16}; X^{16})_\infty (-X^2; X^{16})_\infty (-X^{14}; X^{16})_\infty`. -/
theorem tprod_mod16_two_fourteen_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    expand 16 (NeZero.ne 16) (pentagonalSeries R) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) =
      ∑' m : ℤ, (X : R⟦X⟧) ^ (8 * m ^ 2 + 6 * m).toNat := by
  rw [tprod_mod16_jacobi_aux (R := R) (by decide) (by decide) rfl]
  exact congrArg tsum (funext jacobiTerm_fourteen_two)

end SectionThree

/-! ### Repaired Theorems 1 & 2 and Disproofs -/

section RepairedMainTheorems

private theorem tprod_odd_pm_mul_expand_four {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  rw [PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd,
    PowerSeries.tprod_one_sub_four_add_two_mul_expand_four]

private theorem f0_sub_f1_mul_denom_eq_signedTriangular {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (f0Series R - f1Series R) *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2) =
      signedTriangularSeries R := by
  have h1 := f0Series_sub_f1Series_mul_tprod_pentagonal R
  have h2 := tprod_odd_pm_mul_expand_four (R := R)
  have hE2 := PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2)
  have hP := (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)).symm
  rw [PowerSeries.signedTriangularSeries_eq_tprod_odd_mul_expand_four]
  calc (f0Series R - f1Series R) *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2)
      = (f0Series R - f1Series R) * pentagonalSeries R *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) := by rw [← hE2]; nth_rw 2 [hP]; ring
    _ = ((f0Series R - f1Series R) * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          pentagonalSeries R) * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by rw [← h2]; ring
    _ = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) := by rw [h1, one_mul]

private theorem f0_add_f1_mul_denom_eq_ramanujanPsi {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (f0Series R + f1Series R) *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2) =
      ramanujanPsi R := by
  have h1 := f0Series_add_f1Series_mul_tprod_pentagonal R
  have h2 := tprod_odd_pm_mul_expand_four (R := R)
  have hE2 := PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2)
  have hP := (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have hpsi : ramanujanPsi R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
    rw [PowerSeries.ramanujanPsi_eq_tprod, PowerSeries.tprod_one_add_four_add_one_mul_three]
  rw [hpsi]
  calc (f0Series R + f1Series R) *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2)
      = (f0Series R + f1Series R) * pentagonalSeries R *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) := by rw [← hE2]; nth_rw 2 [hP]; ring
    _ = ((f0Series R + f1Series R) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          pentagonalSeries R) * ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by rw [← h2]; ring
    _ = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) := by rw [h1, one_mul]

private theorem two_nsmul_f0Series_mul_denom_int :
    (2 : ℕ) • (f0Series ℤ *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2)) =
      (2 : ℕ) • ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 10)))) := by
  have hcomb : (2 : ℕ) • (f0Series ℤ *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2)) =
      ramanujanPsi ℤ + signedTriangularSeries ℤ := by
    rw [two_nsmul, ← f0_add_f1_mul_denom_eq_ramanujanPsi (R := ℤ),
      ← f0_sub_f1_mul_denom_eq_signedTriangular (R := ℤ)]; ring
  have hsum : ramanujanPsi ℤ + signedTriangularSeries ℤ =
      ∑' k : ℤ, (1 + (k.negOnePow : ℤ)) • (X : ℤ⟦X⟧) ^ (2 * k ^ 2 + k).toNat := by
    rw [ramanujanPsi_eq_tsum_int ℤ,
      (PowerSeries.hasSum_signedTriangularSeries_int (R := ℤ)).tsum_eq.symm,
      ← (hasSum_ramanujanPsi_int ℤ).summable.tsum_add
        (PowerSeries.hasSum_signedTriangularSeries_int (R := ℤ)).summable]
    exact congrArg tsum (funext fun k ↦ by rw [add_zsmul, one_zsmul, Units.smul_def])
  rw [hcomb, hsum, tsum_one_add_negOnePow_smul_eq, ← tprod_mod16_six_ten_eq_tsum,
    PowerSeries.expand_pentagonalSeries_eq_tprod]

private theorem two_nsmul_f1Series_mul_denom_int :
    (2 : ℕ) • (f1Series ℤ *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2)) =
      (2 : ℕ) • ((X : ℤ⟦X⟧) * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (16 * n + 14)))) := by
  have hcomb : (2 : ℕ) • (f1Series ℤ *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2)) =
      ramanujanPsi ℤ - signedTriangularSeries ℤ := by
    rw [two_nsmul, ← f0_add_f1_mul_denom_eq_ramanujanPsi (R := ℤ),
      ← f0_sub_f1_mul_denom_eq_signedTriangular (R := ℤ)]; ring
  have hsum : ramanujanPsi ℤ - signedTriangularSeries ℤ =
      ∑' k : ℤ, (1 - (k.negOnePow : ℤ)) • (X : ℤ⟦X⟧) ^ (2 * k ^ 2 + k).toNat := by
    rw [ramanujanPsi_eq_tsum_int ℤ,
      (PowerSeries.hasSum_signedTriangularSeries_int (R := ℤ)).tsum_eq.symm,
      ← (hasSum_ramanujanPsi_int ℤ).summable.tsum_sub
        (PowerSeries.hasSum_signedTriangularSeries_int (R := ℤ)).summable]
    exact congrArg tsum
      (funext fun k ↦ by rw [sub_zsmul, one_zsmul, Units.smul_def, sub_eq_add_neg])
  rw [hcomb, hsum, tsum_one_sub_negOnePow_smul_eq, ← tprod_mod16_two_fourteen_eq_tsum,
    PowerSeries.expand_pentagonalSeries_eq_tprod]
  simp only [mul_assoc]

private theorem two_nsmul_cancel_int {f g : ℤ⟦X⟧} (h : (2 : ℕ) • f = (2 : ℕ) • g) : f = g := by
  ext d
  have hd := congrArg (PowerSeries.coeff d) h
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hd
  omega

private theorem map_tprod_one_sub_X_pow_mul_succ {A R : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] [CommRing R] [TopologicalSpace R] [T2Space R] (φ : A →+* R)
    {a : ℕ} (ha : a ≠ 0) :
    PowerSeries.map φ (∏' n : ℕ, (1 - (X : A⟦X⟧) ^ (a * (n + 1)))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (a * (n + 1))) := by
  have hs1 : (fun n : ℕ ↦ 1 - (X : A⟦X⟧) ^ (a * (n + 1))) =
      fun n : ℕ ↦ 1 - (X : A⟦X⟧) ^ (a * n + a) := by funext n; rw [mul_add, mul_one]
  have hs2 : (fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (a * (n + 1))) =
      fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (a * n + a) := by funext n; rw [mul_add, mul_one]
  rw [hs1, hs2, map_tprod_one_sub_X_pow_lin _ ha a]

/-- **Repaired Theorem 1** (`\label{thm mainF0}`, cleared-denominator form over any Hausdorff
commutative ring `R`): `f0Series R * ((X; X^2)_\infty (X^2; X^2)_\infty^2) =
(X^{16}; X^{16})_\infty (-X^6; X^{16})_\infty (-X^{10}; X^{16})_\infty`. -/
theorem f0Series_mul_tprod_eq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    f0Series R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10))) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (two_nsmul_cancel_int two_nsmul_f0Series_mul_denom_int)
  simp only [map_mul, map_pow, map_f0Series,
    map_tprod_one_sub_X_pow_lin _ (NeZero.ne 2) 1,
    map_tprod_one_sub_X_pow_mul_succ _ (NeZero.ne 2),
    map_tprod_one_sub_X_pow_mul_succ _ (NeZero.ne 16),
    map_tprod_one_add_X_pow_lin _ (NeZero.ne 16) 6,
    map_tprod_one_add_X_pow_lin _ (NeZero.ne 16) 10] at h
  exact h

/-- **Repaired Theorem 1** (`\label{thm mainF0}`, `Ring.inverse` form over any Hausdorff
commutative ring `R`). -/
theorem f0Series_eq_tprod_ringInverse (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    f0Series R =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10)))) *
      Ring.inverse
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2) :=
  eq_ringInverse_mul_of_mul_eq isUnit_tprod_mod_denom (f0Series_mul_tprod_eq R)

/-- **Repaired Theorem 1** (`\label{thm mainF0}`, quotient form over any topological field
`K`). -/
theorem f0Series_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    f0Series K =
      ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (16 * n + 10)))) *
      ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) ^ 2)⁻¹ :=
  eq_mul_inv_of_mul_eq (by rw [tprod_mod_denom_constantCoeff]; exact one_ne_zero)
    (f0Series_mul_tprod_eq K)

/-- **Repaired Theorem 2** (`\label{thm mainF1}`, cleared-denominator form over any Hausdorff
commutative ring `R`): `f1Series R * ((X; X^2)_\infty (X^2; X^2)_\infty^2) =
X (X^{16}; X^{16})_\infty (-X^2; X^{16})_\infty (-X^{14}; X^{16})_\infty`. -/
theorem f1Series_mul_tprod_eq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    f1Series R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2) =
      (X : R⟦X⟧) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (two_nsmul_cancel_int two_nsmul_f1Series_mul_denom_int)
  simp only [map_mul, map_pow, map_f1Series, PowerSeries.map_X,
    map_tprod_one_sub_X_pow_lin _ (NeZero.ne 2) 1,
    map_tprod_one_sub_X_pow_mul_succ _ (NeZero.ne 2),
    map_tprod_one_sub_X_pow_mul_succ _ (NeZero.ne 16),
    map_tprod_one_add_X_pow_lin _ (NeZero.ne 16) 2,
    map_tprod_one_add_X_pow_lin _ (NeZero.ne 16) 14] at h
  exact h

/-- **Repaired Theorem 2** (`\label{thm mainF1}`, `Ring.inverse` form over any Hausdorff
commutative ring `R`). -/
theorem f1Series_eq_tprod_ringInverse (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    f1Series R =
      ((X : R⟦X⟧) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14)))) *
      Ring.inverse
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) ^ 2) :=
  eq_ringInverse_mul_of_mul_eq isUnit_tprod_mod_denom (f1Series_mul_tprod_eq R)

/-- **Repaired Theorem 2** (`\label{thm mainF1}`, quotient form over any topological field
`K`). -/
theorem f1Series_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    f1Series K =
      ((X : K⟦X⟧) * (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (16 * n + 14)))) *
      ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) ^ 2)⁻¹ :=
  eq_mul_inv_of_mul_eq (by rw [tprod_mod_denom_constantCoeff]; exact one_ne_zero)
    (f1Series_mul_tprod_eq K)

private theorem dvd_mul_sub_mul {R : Type*} [CommRing R] {u a₁ a₂ b₁ b₂ : R}
    (ha : u ∣ a₁ - a₂) (hb : u ∣ b₁ - b₂) : u ∣ a₁ * b₁ - a₂ * b₂ := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private theorem X_pow_dvd_prod_range_one_add_sub_one {R : Type*} [CommRing R] {d : ℕ}
    {a : ℕ → R⟦X⟧} (ha : ∀ i, X ^ (d + 1) ∣ a i) (k : ℕ) :
    X ^ (d + 1) ∣ (∏ i ∈ Finset.range k, (1 + a i)) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,
      show (∏ i ∈ Finset.range k, (1 + a i)) * (1 + a k) - 1 =
        ((∏ i ∈ Finset.range k, (1 + a i)) - 1) * (1 + a k) + a k by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (ha k)

private theorem X_pow_dvd_tprod_one_add_mul_pow_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {d a : ℕ} (ha : d + 1 ≤ a) (c : R⟦X⟧) :
    X ^ (d + 1) ∣ (∏' n : ℕ, (1 + c * ((X : R⟦X⟧) ^ a) ^ n)) - (1 + c) := by
  have hq : PowerSeries.constantCoeff ((X : R⟦X⟧) ^ a) = 0 := by simp [show a ≠ 0 by omega]
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, (PowerSeries.hasProd_one_add_mul_pow c hq).tprod_eq, PowerSeries.coeff_mk,
    Finset.prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [← map_sub]
  have hdvd : X ^ (d + 1) ∣
      (∏ i ∈ Finset.range k, (1 + c * ((X : R⟦X⟧) ^ a) ^ (i + 1))) * (1 + c) - (1 + c) := by
    rw [show (∏ i ∈ Finset.range k, (1 + c * ((X : R⟦X⟧) ^ a) ^ (i + 1))) * (1 + c) - (1 + c) =
        ((∏ i ∈ Finset.range k, (1 + c * ((X : R⟦X⟧) ^ a) ^ (i + 1))) - 1) * (1 + c) by ring]
    refine dvd_mul_of_dvd_left (X_pow_dvd_prod_range_one_add_sub_one (fun i ↦ ?_) k) _
    rw [← pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) c
  exact PowerSeries.X_pow_dvd_iff.mp hdvd k hk

private theorem X_pow_dvd_tprod_lin_sub_one_add {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {d a b : ℕ} (ha : d + 1 ≤ a) (s : R) :
    X ^ (d + 1) ∣ (∏' n : ℕ, (1 + s • (X : R⟦X⟧) ^ (a * n + b))) -
        (1 + s • (X : R⟦X⟧) ^ b) := by
  have hfn : (fun n : ℕ ↦ 1 + s • (X : R⟦X⟧) ^ (a * n + b)) =
      fun n : ℕ ↦ 1 + (s • (X : R⟦X⟧) ^ b) * ((X : R⟦X⟧) ^ a) ^ n := by
    funext n; rw [add_comm (a * n) b, pow_add, pow_mul, smul_mul_assoc]
  rw [hfn]
  exact X_pow_dvd_tprod_one_add_mul_pow_sub ha (s • (X : R⟦X⟧) ^ b)

private theorem X_pow_dvd_tprod_lin_one_sub_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {d a b : ℕ} (ha : d + 1 ≤ a) :
    X ^ (d + 1) ∣ (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (a * n + b))) - (1 - (X : R⟦X⟧) ^ b) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using
    X_pow_dvd_tprod_lin_sub_one_add (R := R) ha (b := b) (-1)

private theorem X_pow_dvd_tprod_mod16_head_sub_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {d : ℕ} (hd : d + 1 ≤ 16) :
    X ^ (d + 1) ∣ (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) - 1 := by
  have h1 : (fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (16 * (n + 1))) =
      fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (16 * n + 16) := by funext n; rw [mul_add, mul_one]
  rw [h1]
  have h2 := X_pow_dvd_tprod_lin_one_sub_sub (R := R) hd (b := 16)
  rw [show (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 16))) - 1 =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 16))) - (1 - (X : R⟦X⟧) ^ 16)) -
        (X : R⟦X⟧) ^ 16 by ring]
  exact dvd_sub h2 (pow_dvd_pow (X : R⟦X⟧) hd)

/-- Truncation mod `X ^ 7` of the repaired numerator for Theorem 1:
`(X^{16}; X^{16})_\infty (-X^6; X^{16})_\infty (-X^{10}; X^{16})_\infty ≡ 1 + X^6`. -/
theorem X_pow_7_dvd_repaired_rhs1 {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    X ^ 7 ∣ ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10)))) - (1 + (X : R⟦X⟧) ^ 6) := by
  have h1 := X_pow_dvd_tprod_mod16_head_sub_one (R := R) (d := 6) (by decide)
  have h2 : X ^ 7 ∣ (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 6))) - (1 + (X : R⟦X⟧) ^ 6) := by
    simpa using X_pow_dvd_tprod_lin_sub_one_add (R := R) (d := 6) (a := 16) (b := 6) (by decide) 1
  have h3 : X ^ 7 ∣ (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10))) - 1 := by
    have ht := X_pow_dvd_tprod_lin_sub_one_add (R := R) (d := 6) (a := 16) (b := 10)
      (by decide) 1
    simp only [one_smul] at ht
    rw [show (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10))) - 1 =
        ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10))) - (1 + (X : R⟦X⟧) ^ 10)) +
          (X : R⟦X⟧) ^ 10 by ring]
    exact dvd_add ht (pow_dvd_pow (X : R⟦X⟧) (by decide))
  simpa only [one_mul, mul_one] using dvd_mul_sub_mul (dvd_mul_sub_mul h1 h2) h3

/-- Truncation mod `X ^ 7` of the literal unsigned numerator in Theorem 1:
`(X^{16}; X^{16})_\infty (X^6; X^{16})_\infty (X^{10}; X^{16})_\infty ≡ 1 - X^6`. -/
theorem X_pow_7_dvd_literal_rhs1 {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    X ^ 7 ∣ ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10)))) - (1 - (X : R⟦X⟧) ^ 6) := by
  have h1 := X_pow_dvd_tprod_mod16_head_sub_one (R := R) (d := 6) (by decide)
  have h2 := X_pow_dvd_tprod_lin_one_sub_sub (R := R) (d := 6) (a := 16) (b := 6) (by decide)
  have h3 : X ^ 7 ∣ (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) - 1 := by
    have ht := X_pow_dvd_tprod_lin_one_sub_sub (R := R) (d := 6) (a := 16) (b := 10) (by decide)
    rw [show (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) - 1 =
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) - (1 - (X : R⟦X⟧) ^ 10)) -
          (X : R⟦X⟧) ^ 10 by ring]
    exact dvd_sub ht (pow_dvd_pow (X : R⟦X⟧) (by decide))
  simpa only [one_mul, mul_one] using dvd_mul_sub_mul (dvd_mul_sub_mul h1 h2) h3

/-- Truncation mod `X ^ 4` of the repaired numerator for Theorem 2:
`X (X^{16}; X^{16})_\infty (-X^2; X^{16})_\infty (-X^{14}; X^{16})_\infty ≡ X + X^3`. -/
theorem X_pow_4_dvd_repaired_rhs2 {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    X ^ 4 ∣ ((X : R⟦X⟧) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14)))) - ((X : R⟦X⟧) + (X : R⟦X⟧) ^ 3) := by
  have h1 := X_pow_dvd_tprod_mod16_head_sub_one (R := R) (d := 2) (by decide)
  have h2 : X ^ 3 ∣ (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) - (1 + (X : R⟦X⟧) ^ 2) := by
    simpa using X_pow_dvd_tprod_lin_sub_one_add (R := R) (d := 2) (a := 16) (b := 2) (by decide) 1
  have h3 : X ^ 3 ∣ (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) - 1 := by
    have ht := X_pow_dvd_tprod_lin_sub_one_add (R := R) (d := 2) (a := 16) (b := 14)
      (by decide) 1
    simp only [one_smul] at ht
    rw [show (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) - 1 =
        ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) - (1 + (X : R⟦X⟧) ^ 14)) +
          (X : R⟦X⟧) ^ 14 by ring]
    exact dvd_add ht (pow_dvd_pow (X : R⟦X⟧) (by decide))
  have hm : X ^ 3 ∣ (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) - (1 + (X : R⟦X⟧) ^ 2) := by
    simpa only [one_mul, mul_one] using dvd_mul_sub_mul (dvd_mul_sub_mul h1 h2) h3
  rw [show (X : R⟦X⟧) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) - ((X : R⟦X⟧) + (X : R⟦X⟧) ^ 3) =
      (X : R⟦X⟧) * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) - (1 + (X : R⟦X⟧) ^ 2)) by ring,
    show (X : R⟦X⟧) ^ 4 = X * X ^ 3 by ring]
  exact mul_dvd_mul_left X hm

/-- Truncation mod `X ^ 4` of the literal unsigned numerator in Theorem 2:
`X (X^{16}; X^{16})_\infty (X^2; X^{16})_\infty (X^{14}; X^{16})_\infty ≡ X - X^3`. -/
theorem X_pow_4_dvd_literal_rhs2 {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    X ^ 4 ∣ ((X : R⟦X⟧) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14)))) - ((X : R⟦X⟧) - (X : R⟦X⟧) ^ 3) := by
  have h1 := X_pow_dvd_tprod_mod16_head_sub_one (R := R) (d := 2) (by decide)
  have h2 := X_pow_dvd_tprod_lin_one_sub_sub (R := R) (d := 2) (a := 16) (b := 2) (by decide)
  have h3 : X ^ 3 ∣ (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) - 1 := by
    have ht := X_pow_dvd_tprod_lin_one_sub_sub (R := R) (d := 2) (a := 16) (b := 14) (by decide)
    rw [show (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) - 1 =
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) - (1 - (X : R⟦X⟧) ^ 14)) -
          (X : R⟦X⟧) ^ 14 by ring]
    exact dvd_sub ht (pow_dvd_pow (X : R⟦X⟧) (by decide))
  have hm : X ^ 3 ∣ (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) - (1 - (X : R⟦X⟧) ^ 2) := by
    simpa only [one_mul, mul_one] using dvd_mul_sub_mul (dvd_mul_sub_mul h1 h2) h3
  rw [show (X : R⟦X⟧) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) - ((X : R⟦X⟧) - (X : R⟦X⟧) ^ 3) =
      (X : R⟦X⟧) * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) - (1 - (X : R⟦X⟧) ^ 2)) by ring,
    show (X : R⟦X⟧) ^ 4 = X * X ^ 3 by ring]
  exact mul_dvd_mul_left X hm

/-- **Disproof of literal Theorem 1** (`\label{thm mainF0}`, cleared-denominator form over
`ℤ`): the unsigned numerator `(X^{16}, X^6, X^{10}; X^{16})_\infty` differs from the true
numerator at `X^6` (`-1 ≠ 1`, corresponding to `22 ≠ 24`). -/
theorem literal_thm_mainF0_false :
    f0Series ℤ *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2) ≠
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 10))) := by
  intro h
  rw [f0Series_mul_tprod_eq] at h
  have hc := congrArg (PowerSeries.coeff 6) h
  rw [coeff_eq_of_X_pow_dvd_sub X_pow_7_dvd_repaired_rhs1,
    coeff_eq_of_X_pow_dvd_sub X_pow_7_dvd_literal_rhs1] at hc
  simp at hc

/-- **Disproof of literal Theorem 1** in quotient form over any
topological field `K` of characteristic `≠ 2` (in particular `ℚ`). -/
theorem literal_thm_mainF0_field_false (K : Type*) [Field K] [CharZero K] [TopologicalSpace K]
    [T2Space K] :
    f0Series K ≠
      ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (16 * n + 10)))) *
      ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) ^ 2)⁻¹ := by
  intro h
  have hm := congrArg (· * ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) ^ 2)) h
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by
    rw [tprod_mod_denom_constantCoeff]; exact one_ne_zero), mul_one, f0Series_mul_tprod_eq] at hm
  have hc := congrArg (PowerSeries.coeff 6) hm
  rw [coeff_eq_of_X_pow_dvd_sub X_pow_7_dvd_repaired_rhs1,
    coeff_eq_of_X_pow_dvd_sub X_pow_7_dvd_literal_rhs1] at hc
  simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at hc
  norm_num at hc

/-- **Disproof of literal Theorem 2** (`\label{thm mainF1}`, cleared-denominator form over
`ℤ`): the unsigned numerator `X (X^{16}, X^2, X^{14}; X^{16})_\infty` differs from the true
numerator at `X^3` (`-1 ≠ 1`, corresponding to `2 ≠ 4`). -/
theorem literal_thm_mainF1_false :
    f1Series ℤ *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) ^ 2) ≠
      (X : ℤ⟦X⟧) * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (16 * n + 14))) := by
  intro h
  rw [f1Series_mul_tprod_eq] at h
  have hc := congrArg (PowerSeries.coeff 3) h
  rw [coeff_eq_of_X_pow_dvd_sub X_pow_4_dvd_repaired_rhs2,
    coeff_eq_of_X_pow_dvd_sub X_pow_4_dvd_literal_rhs2] at hc
  simp only [map_add, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hc
  norm_num at hc

/-- **Disproof of literal Theorem 2** in quotient form over any
topological field `K` of characteristic `≠ 2` (in particular `ℚ`). -/
theorem literal_thm_mainF1_field_false (K : Type*) [Field K] [CharZero K] [TopologicalSpace K]
    [T2Space K] :
    f1Series K ≠
      ((X : K⟦X⟧) * (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (16 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (16 * n + 14)))) *
      ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) ^ 2)⁻¹ := by
  intro h
  have hm := congrArg (· * ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) ^ 2)) h
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by
    rw [tprod_mod_denom_constantCoeff]; exact one_ne_zero), mul_one, f1Series_mul_tprod_eq] at hm
  have hc := congrArg (PowerSeries.coeff 3) hm
  rw [coeff_eq_of_X_pow_dvd_sub X_pow_4_dvd_repaired_rhs2,
    coeff_eq_of_X_pow_dvd_sub X_pow_4_dvd_literal_rhs2] at hc
  simp only [map_add, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hc
  norm_num at hc

end RepairedMainTheorems

end Papers.arxiv_2512_23391
