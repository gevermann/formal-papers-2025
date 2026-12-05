module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, "Rook decomposition of the
   Partition function", arXiv:2507.20260 (v1), https://arxiv.org/abs/2507.20260v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2507_20260.GeneratingThree
public import Papers.arxiv_2507_20260.GeneratingFour
public import Papers.arxiv_2507_20260.GeneratingFive
public import Papers.arxiv_2507_20260.ExactFormulas

/-!
# Parity, Congruences, Table 1 Low Values, and Sharpness Bounds

This module formalizes the generating-function congruence definition (Section 4), the parity
theorems and remarks for $R_3(n)$, $R_4(n)$, and $R_5(n)$ (Section 4.1, `\ref{SecPar}`), the
remaining Table 1 values (`6 ≤ n ≤ 9` for $R_3$, `10 ≤ n ≤ 16` for $R_4$, and decomposition checks),
sharpness witnesses for the parity thresholds `9 < n`, `16 < n`, and `25 < n`, and joint
non-vacuity witnesses for N. Guru Sharan, "Rook decomposition of the Partition function"
(`arXiv:2507.20260v1`), all proved under standard Lean axioms.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 2 (`Table \ref{table R}`, L171–193): `rookPartCount_three_six` through
  `rookPartCount_three_nine` and `rookPartCount_four_ten` through `rookPartCount_four_sixteen`.
- Section 4 (L995): `SeriesModEq` and `seriesModEq_iff_map_zmod` (coefficientwise congruence of
  generating functions modulo `p`).
- Section 4.1 (`Parity and Congruences`, `\ref{SecPar}`, L1112–1202):
  - Theorem `\ref{R3CTh}` (L1114–1134): `rookPartSeries_three_zmod2`, `rookPartCount_three_mod_two`,
    `rookPartCount_three_odd_of_even`, `rookPartCount_three_even_of_odd`.
  - Theorem `\ref{R4CTh}` and Remark (L1135–1167): `rookPartSeries_four_zmod2`,
    `rookPartCount_four_mod_two`, `rookPartCount_four_odd_of_odd`.
  - Theorem `\ref{R5CTh}` and Remark (L1168–1202): `rookPartSeries_five_zmod2`,
    `rookPartCount_five_mod_two`, `rookPartCount_five_odd_of_even`.

## Formalization notes

On L1183 of `rook_paper_int_seq.tex` (proof of Theorem `\ref{R5CTh}`), the intermediate factoring
prints `(1 - q^{15})` where `(1 - q^5)` is intended (yielding L1185 after dividing by `1 - q^5`),
and on L1198 the prose mentions `R_4(n)` where `R_5(n)` is intended. The stated identities L1185,
L1196, and Theorem `\ref{R5CTh}` hold unconditionally as written.
-/

public section

namespace Papers.arxiv_2507_20260

open scoped Finset PowerSeries

/-! ### Generating-function congruence modulo `p` (Section 4, L995) -/

/-- Coefficientwise congruence modulo `p` of two integer formal power series:
`f.coeff n ≡ g.coeff n [ZMOD p]` for all `n : ℕ`. -/
def SeriesModEq (p : ℕ) (f g : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, f.coeff n ≡ g.coeff n [ZMOD p]

/-- Definitional unfolding of `SeriesModEq`. -/
theorem seriesModEq_def (p : ℕ) (f g : PowerSeries ℤ) :
    SeriesModEq p f g ↔ ∀ n : ℕ, f.coeff n ≡ g.coeff n [ZMOD p] :=
  Iff.rfl

/-- `SeriesModEq p f g` is equivalent to equality after mapping coefficients into `ZMod p`. -/
theorem seriesModEq_iff_map_zmod (p : ℕ) (f g : PowerSeries ℤ) :
    SeriesModEq p f g ↔
      PowerSeries.map (Int.castRingHom (ZMod p)) f =
        PowerSeries.map (Int.castRingHom (ZMod p)) g := by
  rw [seriesModEq_def, PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom]
  exact (ZMod.intCast_eq_intCast_iff (f.coeff n) (g.coeff n) p).symm

/-! ### Formal inverse of `1 - X ^ m` over any commutative ring (`m ≥ 1`) -/

private noncomputable def invOneSubXpow (R : Type*) [CommRing R] (m : ℕ) : PowerSeries R :=
  PowerSeries.mk fun k ↦ if m ∣ k then 1 else 0

private lemma coeff_invOneSubXpow {R : Type*} [CommRing R] (m k : ℕ) :
    (invOneSubXpow R m).coeff k = if m ∣ k then 1 else 0 := by
  rw [invOneSubXpow, PowerSeries.coeff_mk]

private lemma one_sub_X_pow_mul_invOneSubXpow (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (1 - PowerSeries.X ^ m : PowerSeries R) * invOneSubXpow R m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  by_cases hn : m ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), coeff_invOneSubXpow, coeff_invOneSubXpow]
    have h0 : n ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    have hdvd : m ∣ n ↔ m ∣ n - m :=
      ⟨fun h ↦ Nat.dvd_sub h (dvd_refl m),
       fun h ↦ Nat.sub_add_cancel hn ▸ Nat.dvd_add h (dvd_refl m)⟩
    by_cases h1 : m ∣ n <;> by_cases h2 : m ∣ n - m
    · simp [h1, h2]
    · exact absurd (hdvd.mp h1) h2
    · exact absurd (hdvd.mpr h2) h1
    · simp [h1, h2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), sub_zero, coeff_invOneSubXpow]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hndvd : ¬ m ∣ n := Nat.not_dvd_of_pos_of_lt hpos (by omega)
      simp [hndvd, hpos.ne']

private lemma isUnit_one_sub_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (1 - PowerSeries.X ^ m : PowerSeries R) :=
  isUnit_iff_exists_inv.mpr ⟨invOneSubXpow R m, one_sub_X_pow_mul_invOneSubXpow R hm⟩

private lemma coeff_X_pow_mul_invOneSubXpow {R : Type*} [CommRing R] (m i n : ℕ) :
    (PowerSeries.X ^ i * invOneSubXpow R m).coeff n =
      if i ≤ n ∧ m ∣ n - i then 1 else 0 := by
  rw [PowerSeries.coeff_X_pow_mul', coeff_invOneSubXpow]
  split_ifs <;> simp_all

private lemma rookPartCount_mod_two_iff_coeff_zmod2 (k n : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    rookPartCount k n ≡ r [MOD 2] ↔
      (rookPartSeries (ZMod 2) k).coeff n = (r : ZMod 2) := by
  rw [coeff_rookPartSeries_of_one_le (ZMod 2) hk n, Nat.ModEq]
  have hcast : ((rookPartCount k n : ℕ) : ZMod 2) = (r : ZMod 2) ↔
      rookPartCount k n % 2 = r % 2 := ZMod.natCast_eq_natCast_iff' (rookPartCount k n) r 2
  exact hcast.symm

/-! ### Theorem `\ref{R3CTh}`: Parity of `R_3(n)` (`n > 9`) -/

/-- Cleared-denominator generating series of `rookPartCount 3` modulo `2`:
`rookPartSeries (ZMod 2) 3 * (1 - X ^ 2) = X ^ 6 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11`. -/
theorem rookPartSeries_three_zmod2 :
    rookPartSeries (ZMod 2) 3 * (1 - PowerSeries.X ^ 2) =
      PowerSeries.X ^ 6 + PowerSeries.X ^ 8 + PowerSeries.X ^ 9 +
        PowerSeries.X ^ 10 + PowerSeries.X ^ 11 := by
  have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) rookPartSeries_three_mul_denom
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_rookPartSeries] at hm
  have hL :
      ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) : (ZMod 2)⟦X⟧) =
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) := by
    have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
      rw [← map_ofNat PowerSeries.C 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
    have hstep :
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) -
          (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) : (ZMod 2)⟦X⟧) =
          (2 : (ZMod 2)⟦X⟧) * (-PowerSeries.X + PowerSeries.X ^ 2 +
            PowerSeries.X ^ 4 - PowerSeries.X ^ 5) := by ring
    exact sub_eq_zero.mp (hstep.trans (by rw [h2, zero_mul]))
  have hR :
      (PowerSeries.X ^ 6 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 +
          2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 6 -
          PowerSeries.X ^ 7 + PowerSeries.X ^ 8) : (ZMod 2)⟦X⟧) =
        (PowerSeries.X ^ 6 + PowerSeries.X ^ 8 + PowerSeries.X ^ 9 +
          PowerSeries.X ^ 10 + PowerSeries.X ^ 11) * (1 - PowerSeries.X ^ 3) := by
    have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
      rw [← map_ofNat PowerSeries.C 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
    have hstep :
        (PowerSeries.X ^ 6 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 +
            2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 6 -
            PowerSeries.X ^ 7 + PowerSeries.X ^ 8) -
          (PowerSeries.X ^ 6 + PowerSeries.X ^ 8 + PowerSeries.X ^ 9 +
            PowerSeries.X ^ 10 + PowerSeries.X ^ 11) * (1 - PowerSeries.X ^ 3) :
            (ZMod 2)⟦X⟧) =
          (2 : (ZMod 2)⟦X⟧) * (PowerSeries.X ^ 7 + PowerSeries.X ^ 9 -
            PowerSeries.X ^ 10 + PowerSeries.X ^ 14) := by ring
    exact sub_eq_zero.mp (hstep.trans (by rw [h2, zero_mul]))
  rw [hL, hR, ← mul_assoc] at hm
  exact (isUnit_one_sub_X_pow (R := ZMod 2) (by decide : 1 ≤ 3)).mul_right_cancel hm

private lemma coeff_rookPartSeries_three_zmod2 (n : ℕ) :
    (rookPartSeries (ZMod 2) 3).coeff n =
      (if 6 ≤ n ∧ 2 ∣ n - 6 then (1 : ZMod 2) else 0) +
      (if 8 ≤ n ∧ 2 ∣ n - 8 then 1 else 0) +
      (if 9 ≤ n ∧ 2 ∣ n - 9 then 1 else 0) +
      (if 10 ≤ n ∧ 2 ∣ n - 10 then 1 else 0) +
      (if 11 ≤ n ∧ 2 ∣ n - 11 then 1 else 0) := by
  have hm := congrArg (· * invOneSubXpow (ZMod 2) 2) rookPartSeries_three_zmod2
  rw [mul_assoc, one_sub_X_pow_mul_invOneSubXpow (ZMod 2) (by decide), mul_one] at hm
  have hc := congrArg (PowerSeries.coeff n) hm
  rw [add_mul, add_mul, add_mul, add_mul, map_add, map_add, map_add, map_add] at hc
  simp_rw [coeff_X_pow_mul_invOneSubXpow] at hc
  exact hc

/-- Parity of `rookPartCount 3 n`: for `9 < n`, `rookPartCount 3 n ≡ 1 [MOD 2]` if `Even n`
and `rookPartCount 3 n ≡ 0 [MOD 2]` if `Odd n`. -/
theorem rookPartCount_three_mod_two {n : ℕ} (hn : 9 < n) :
    rookPartCount 3 n ≡ (if Even n then 1 else 0) [MOD 2] := by
  split_ifs with hev
  · rw [rookPartCount_mod_two_iff_coeff_zmod2 3 n (by decide) 1,
      coeff_rookPartSeries_three_zmod2]
    obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hev
    have h6 : 6 ≤ 2 * m ∧ 2 ∣ 2 * m - 6 := ⟨by omega, ⟨m - 3, by omega⟩⟩
    have h8 : 8 ≤ 2 * m ∧ 2 ∣ 2 * m - 8 := ⟨by omega, ⟨m - 4, by omega⟩⟩
    have h9 : ¬ (9 ≤ 2 * m ∧ 2 ∣ 2 * m - 9) := fun ⟨_, hd⟩ ↦ by omega
    have h10 : 10 ≤ 2 * m ∧ 2 ∣ 2 * m - 10 := ⟨by omega, ⟨m - 5, by omega⟩⟩
    have h11 : ¬ (11 ≤ 2 * m ∧ 2 ∣ 2 * m - 11) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h6, h8, h9, h10, h11, ↓reduceIte]; decide
  · rw [rookPartCount_mod_two_iff_coeff_zmod2 3 n (by decide) 0,
      coeff_rookPartSeries_three_zmod2]
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have h6 : ¬ (6 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 6) := fun ⟨_, hd⟩ ↦ by omega
    have h8 : ¬ (8 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 8) := fun ⟨_, hd⟩ ↦ by omega
    have h9 : 9 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 9 := ⟨by omega, ⟨m - 4, by omega⟩⟩
    have h10 : ¬ (10 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 10) := fun ⟨_, hd⟩ ↦ by omega
    have h11 : 11 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 11 := ⟨by omega, ⟨m - 5, by omega⟩⟩
    simp only [h6, h8, h9, h10, h11, ↓reduceIte]; decide

/-- Parity of `R_3(n)` for even `n > 9`: `Odd (rookPartCount 3 n)`. -/
theorem rookPartCount_three_odd_of_even {n : ℕ} (hn : 9 < n) (hev : Even n) :
    Odd (rookPartCount 3 n) := by
  have h := rookPartCount_three_mod_two hn
  rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hev hc), Nat.ModEq] at h
  exact Nat.odd_iff.mpr (by simpa using h)

/-- Parity of `R_3(n)` for odd `n > 9`: `Even (rookPartCount 3 n)`. -/
theorem rookPartCount_three_even_of_odd {n : ℕ} (hn : 9 < n) (hodd : Odd n) :
    Even (rookPartCount 3 n) := by
  have h := rookPartCount_three_mod_two hn
  rw [ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hodd)), Nat.ModEq] at h
  exact Nat.even_iff.mpr (by simpa using h)

/-! ### Theorem `\ref{R4CTh}` and Remark: Parity of `R_4(n)` (`n > 16`) -/

/-- Cleared-denominator generating series of `rookPartCount 4` modulo `2`:
`rookPartSeries (ZMod 2) 4 * (1 - X ^ 8) = X ^ 10 + X ^ 11 + X ^ 17 + X ^ 21 + X ^ 23 + X ^ 24`. -/
theorem rookPartSeries_four_zmod2 :
    rookPartSeries (ZMod 2) 4 * (1 - PowerSeries.X ^ 8) =
      PowerSeries.X ^ 10 + PowerSeries.X ^ 11 + PowerSeries.X ^ 17 +
        PowerSeries.X ^ 21 + PowerSeries.X ^ 23 + PowerSeries.X ^ 24 := by
  have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) rookPartSeries_four_mul_denom
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_rookPartSeries] at hm
  have hm' := congrArg (· * (1 + PowerSeries.X)) hm
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
  have hL :
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4) * (1 + PowerSeries.X) : (ZMod 2)⟦X⟧) =
        (1 - PowerSeries.X ^ 8) * (1 - PowerSeries.X ^ 3) := by
    have hstep :
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
            (1 - PowerSeries.X ^ 4) * (1 + PowerSeries.X) -
          (1 - PowerSeries.X ^ 8) * (1 - PowerSeries.X ^ 3) : (ZMod 2)⟦X⟧) =
          (2 : (ZMod 2)⟦X⟧) * (-PowerSeries.X ^ 2 + PowerSeries.X ^ 5 +
            PowerSeries.X ^ 6 - PowerSeries.X ^ 9) := by ring
    exact sub_eq_zero.mp (hstep.trans (by rw [h2, zero_mul]))
  have hR :
      (PowerSeries.X ^ 10 * (1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
          7 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 -
          5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 9 +
          PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 12 + 2 * PowerSeries.X ^ 13 -
          PowerSeries.X ^ 16) * (1 + PowerSeries.X) : (ZMod 2)⟦X⟧) =
        (PowerSeries.X ^ 10 + PowerSeries.X ^ 11 + PowerSeries.X ^ 17 +
          PowerSeries.X ^ 21 + PowerSeries.X ^ 23 + PowerSeries.X ^ 24) *
          (1 - PowerSeries.X ^ 3) := by
    have hnum :
        (1 + (4 : (ZMod 2)⟦X⟧) * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
          7 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 -
          5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 9 +
          PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 12 + 2 * PowerSeries.X ^ 13 -
          PowerSeries.X ^ 16) =
          1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 +
            PowerSeries.X ^ 9 + PowerSeries.X ^ 11 + PowerSeries.X ^ 12 +
            PowerSeries.X ^ 16 := by
      have hstep :
          (1 + (4 : (ZMod 2)⟦X⟧) * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
              7 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 -
              5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 9 +
              PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 12 + 2 * PowerSeries.X ^ 13 -
              PowerSeries.X ^ 16) -
            (1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 +
              PowerSeries.X ^ 9 + PowerSeries.X ^ 11 + PowerSeries.X ^ 12 +
              PowerSeries.X ^ 16) =
            (2 : (ZMod 2)⟦X⟧) * (2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 +
              3 * PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 -
              3 * PowerSeries.X ^ 7 - 3 * PowerSeries.X ^ 8 - 3 * PowerSeries.X ^ 9 +
              PowerSeries.X ^ 12 + PowerSeries.X ^ 13 - PowerSeries.X ^ 16) := by ring
      exact sub_eq_zero.mp (hstep.trans (by rw [h2, zero_mul]))
    rw [hnum]
    have hstep :
        (PowerSeries.X ^ 10 * (1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 +
            PowerSeries.X ^ 9 + PowerSeries.X ^ 11 + PowerSeries.X ^ 12 +
            PowerSeries.X ^ 16) * (1 + PowerSeries.X) -
          (PowerSeries.X ^ 10 + PowerSeries.X ^ 11 + PowerSeries.X ^ 17 +
            PowerSeries.X ^ 21 + PowerSeries.X ^ 23 + PowerSeries.X ^ 24) *
            (1 - PowerSeries.X ^ 3) : (ZMod 2)⟦X⟧) =
          (2 : (ZMod 2)⟦X⟧) * (PowerSeries.X ^ 13 + PowerSeries.X ^ 14 + PowerSeries.X ^ 18 +
            PowerSeries.X ^ 19 + PowerSeries.X ^ 20 + PowerSeries.X ^ 22 +
            PowerSeries.X ^ 26 + PowerSeries.X ^ 27) := by ring
    exact sub_eq_zero.mp (hstep.trans (by rw [h2, zero_mul]))
  rw [mul_assoc, hL, hR, ← mul_assoc] at hm'
  exact (isUnit_one_sub_X_pow (R := ZMod 2) (m := 3) (by decide)).mul_right_cancel hm'

private lemma coeff_rookPartSeries_four_zmod2 (n : ℕ) :
    (rookPartSeries (ZMod 2) 4).coeff n =
      (if 10 ≤ n ∧ 8 ∣ n - 10 then (1 : ZMod 2) else 0) +
      (if 11 ≤ n ∧ 8 ∣ n - 11 then 1 else 0) +
      (if 17 ≤ n ∧ 8 ∣ n - 17 then 1 else 0) +
      (if 21 ≤ n ∧ 8 ∣ n - 21 then 1 else 0) +
      (if 23 ≤ n ∧ 8 ∣ n - 23 then 1 else 0) +
      (if 24 ≤ n ∧ 8 ∣ n - 24 then 1 else 0) := by
  have hm := congrArg (· * invOneSubXpow (ZMod 2) 8) rookPartSeries_four_zmod2
  rw [mul_assoc, one_sub_X_pow_mul_invOneSubXpow (ZMod 2) (by decide), mul_one] at hm
  have hc := congrArg (PowerSeries.coeff n) hm
  rw [add_mul, add_mul, add_mul, add_mul, add_mul,
    map_add, map_add, map_add, map_add, map_add] at hc
  simp_rw [coeff_X_pow_mul_invOneSubXpow] at hc
  exact hc

/-- Parity classification of `rookPartCount 4 n` for `16 < n`: `rookPartCount 4 n ≡ 0 [MOD 2]`
when `n % 8 = 4` or `6`, and `rookPartCount 4 n ≡ 1 [MOD 2]` otherwise. -/
theorem rookPartCount_four_mod_two {n : ℕ} (hn : 16 < n) :
    rookPartCount 4 n ≡ (if n % 8 = 4 ∨ n % 8 = 6 then 0 else 1) [MOD 2] := by
  have hmod : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hmod with hr | hr | hr | hr | hr | hr | hr | hr
  · have hno : ¬ (n % 8 = 4 ∨ n % 8 = 6) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 4 n (by decide) 1,
      coeff_rookPartSeries_four_zmod2]
    have h24 : 24 ≤ n ∧ 8 ∣ n - 24 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h10 : ¬ (10 ≤ n ∧ 8 ∣ n - 10) := fun ⟨_, hd⟩ ↦ by omega
    have h11 : ¬ (11 ≤ n ∧ 8 ∣ n - 11) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h10, h11, h17, h21, h23, h24, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 4 ∨ n % 8 = 6) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 4 n (by decide) 1,
      coeff_rookPartSeries_four_zmod2]
    have h17 : 17 ≤ n ∧ 8 ∣ n - 17 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h10 : ¬ (10 ≤ n ∧ 8 ∣ n - 10) := fun ⟨_, hd⟩ ↦ by omega
    have h11 : ¬ (11 ≤ n ∧ 8 ∣ n - 11) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h24 : ¬ (24 ≤ n ∧ 8 ∣ n - 24) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h10, h11, h17, h21, h23, h24, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 4 ∨ n % 8 = 6) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 4 n (by decide) 1,
      coeff_rookPartSeries_four_zmod2]
    have h10 : 10 ≤ n ∧ 8 ∣ n - 10 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h11 : ¬ (11 ≤ n ∧ 8 ∣ n - 11) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h24 : ¬ (24 ≤ n ∧ 8 ∣ n - 24) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h10, h11, h17, h21, h23, h24, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 4 ∨ n % 8 = 6) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 4 n (by decide) 1,
      coeff_rookPartSeries_four_zmod2]
    have h11 : 11 ≤ n ∧ 8 ∣ n - 11 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h10 : ¬ (10 ≤ n ∧ 8 ∣ n - 10) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h24 : ¬ (24 ≤ n ∧ 8 ∣ n - 24) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h10, h11, h17, h21, h23, h24, ↓reduceIte]; decide
  · have hyes : n % 8 = 4 ∨ n % 8 = 6 := Or.inl hr
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyes h),
      rookPartCount_mod_two_iff_coeff_zmod2 4 n (by decide) 0,
      coeff_rookPartSeries_four_zmod2]
    have h10 : ¬ (10 ≤ n ∧ 8 ∣ n - 10) := fun ⟨_, hd⟩ ↦ by omega
    have h11 : ¬ (11 ≤ n ∧ 8 ∣ n - 11) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h24 : ¬ (24 ≤ n ∧ 8 ∣ n - 24) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h10, h11, h17, h21, h23, h24, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 4 ∨ n % 8 = 6) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 4 n (by decide) 1,
      coeff_rookPartSeries_four_zmod2]
    have h21 : 21 ≤ n ∧ 8 ∣ n - 21 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h10 : ¬ (10 ≤ n ∧ 8 ∣ n - 10) := fun ⟨_, hd⟩ ↦ by omega
    have h11 : ¬ (11 ≤ n ∧ 8 ∣ n - 11) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h24 : ¬ (24 ≤ n ∧ 8 ∣ n - 24) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h10, h11, h17, h21, h23, h24, ↓reduceIte]; decide
  · have hyes : n % 8 = 4 ∨ n % 8 = 6 := Or.inr hr
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyes h),
      rookPartCount_mod_two_iff_coeff_zmod2 4 n (by decide) 0,
      coeff_rookPartSeries_four_zmod2]
    have h10 : ¬ (10 ≤ n ∧ 8 ∣ n - 10) := fun ⟨_, hd⟩ ↦ by omega
    have h11 : ¬ (11 ≤ n ∧ 8 ∣ n - 11) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h24 : ¬ (24 ≤ n ∧ 8 ∣ n - 24) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h10, h11, h17, h21, h23, h24, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 4 ∨ n % 8 = 6) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 4 n (by decide) 1,
      coeff_rookPartSeries_four_zmod2]
    have h23 : 23 ≤ n ∧ 8 ∣ n - 23 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h10 : ¬ (10 ≤ n ∧ 8 ∣ n - 10) := fun ⟨_, hd⟩ ↦ by omega
    have h11 : ¬ (11 ≤ n ∧ 8 ∣ n - 11) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h24 : ¬ (24 ≤ n ∧ 8 ∣ n - 24) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h10, h11, h17, h21, h23, h24, ↓reduceIte]; decide

/-- Oddness of `rookPartCount 4 n` for odd `n > 16`. -/
theorem rookPartCount_four_odd_of_odd {n : ℕ} (hn : 16 < n) (hodd : Odd n) :
    Odd (rookPartCount 4 n) := by
  have h := rookPartCount_four_mod_two hn
  obtain ⟨m, rfl⟩ := hodd
  have hno : ¬ ((2 * m + 1) % 8 = 4 ∨ (2 * m + 1) % 8 = 6) := by omega
  rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hno), Nat.ModEq] at h
  exact Nat.odd_iff.mpr (by simpa using h)

/-! ### Theorem `\ref{R5CTh}` and Remark: Parity of `R_5(n)` (`n > 25`) -/

/-- Cleared-denominator generating series of `rookPartCount 5 n` over `ZMod 2`:
`rookPartSeries (ZMod 2) 5 * (1 - X ^ 8) = X^15 + X^17 + ... + X^33`. -/
theorem rookPartSeries_five_zmod2 :
    rookPartSeries (ZMod 2) 5 * (1 - PowerSeries.X ^ 8) =
      PowerSeries.X ^ 15 + PowerSeries.X ^ 17 + PowerSeries.X ^ 18 + PowerSeries.X ^ 21 +
        PowerSeries.X ^ 23 + PowerSeries.X ^ 25 + PowerSeries.X ^ 27 + PowerSeries.X ^ 28 +
        PowerSeries.X ^ 29 + PowerSeries.X ^ 30 + PowerSeries.X ^ 32 + PowerSeries.X ^ 33 := by
  have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) rookPartSeries_five_mul_denom
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_rookPartSeries] at hm
  have hm' := congrArg (· * (1 + PowerSeries.X ^ 2)) hm
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
  have hL :
      ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
          (1 - PowerSeries.X ^ 5) * (1 + PowerSeries.X ^ 2) : (ZMod 2)⟦X⟧) =
        (1 - PowerSeries.X ^ 8) * ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) := by
    have hstep :
        ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 4) * (1 + PowerSeries.X ^ 2) -
          (1 - PowerSeries.X ^ 8) : (ZMod 2)⟦X⟧) =
          (2 : (ZMod 2)⟦X⟧) * (-PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 +
            PowerSeries.X ^ 5 - PowerSeries.X ^ 6 + PowerSeries.X ^ 7) := by ring
    have hfac := sub_eq_zero.mp (hstep.trans (by rw [h2, zero_mul]))
    calc
      ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
          (1 - PowerSeries.X ^ 5) * (1 + PowerSeries.X ^ 2) : (ZMod 2)⟦X⟧)
        = ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 4) * (1 + PowerSeries.X ^ 2)) *
            ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) := by ring
      _ = (1 - PowerSeries.X ^ 8) * ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) := by
            rw [hfac]
  have hnum :
      (1 + (4 : (ZMod 2)⟦X⟧) * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
        8 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 5 +
        4 * PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 -
        10 * PowerSeries.X ^ 9 - 7 * PowerSeries.X ^ 10 - 5 * PowerSeries.X ^ 11 +
        4 * PowerSeries.X ^ 13 + 6 * PowerSeries.X ^ 14 + 7 * PowerSeries.X ^ 15 +
        2 * PowerSeries.X ^ 17 - 4 * PowerSeries.X ^ 18 - PowerSeries.X ^ 19 -
        PowerSeries.X ^ 20 - PowerSeries.X ^ 21 + PowerSeries.X ^ 22 -
        PowerSeries.X ^ 23 + PowerSeries.X ^ 24) =
        1 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 + PowerSeries.X ^ 10 +
          PowerSeries.X ^ 11 + PowerSeries.X ^ 15 + PowerSeries.X ^ 19 +
          PowerSeries.X ^ 20 + PowerSeries.X ^ 21 + PowerSeries.X ^ 22 +
          PowerSeries.X ^ 23 + PowerSeries.X ^ 24 := by
    have hstep :
        (1 + (4 : (ZMod 2)⟦X⟧) * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
            8 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 5 +
            4 * PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 -
            10 * PowerSeries.X ^ 9 - 7 * PowerSeries.X ^ 10 - 5 * PowerSeries.X ^ 11 +
            4 * PowerSeries.X ^ 13 + 6 * PowerSeries.X ^ 14 + 7 * PowerSeries.X ^ 15 +
            2 * PowerSeries.X ^ 17 - 4 * PowerSeries.X ^ 18 - PowerSeries.X ^ 19 -
            PowerSeries.X ^ 20 - PowerSeries.X ^ 21 + PowerSeries.X ^ 22 -
            PowerSeries.X ^ 23 + PowerSeries.X ^ 24) -
          (1 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 + PowerSeries.X ^ 10 +
            PowerSeries.X ^ 11 + PowerSeries.X ^ 15 + PowerSeries.X ^ 19 +
            PowerSeries.X ^ 20 + PowerSeries.X ^ 21 + PowerSeries.X ^ 22 +
            PowerSeries.X ^ 23 + PowerSeries.X ^ 24) =
          (2 : (ZMod 2)⟦X⟧) * (2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 +
            4 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 +
            2 * PowerSeries.X ^ 6 - 3 * PowerSeries.X ^ 7 - 3 * PowerSeries.X ^ 8 -
            5 * PowerSeries.X ^ 9 - 4 * PowerSeries.X ^ 10 - 3 * PowerSeries.X ^ 11 +
            2 * PowerSeries.X ^ 13 + 3 * PowerSeries.X ^ 14 + 3 * PowerSeries.X ^ 15 +
            PowerSeries.X ^ 17 - 2 * PowerSeries.X ^ 18 - PowerSeries.X ^ 19 -
            PowerSeries.X ^ 20 - PowerSeries.X ^ 21 - PowerSeries.X ^ 23) := by ring
    exact sub_eq_zero.mp (hstep.trans (by rw [h2, zero_mul]))
  have hR :
      (PowerSeries.X ^ 15 * (1 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 + PowerSeries.X ^ 10 +
          PowerSeries.X ^ 11 + PowerSeries.X ^ 15 + PowerSeries.X ^ 19 +
          PowerSeries.X ^ 20 + PowerSeries.X ^ 21 + PowerSeries.X ^ 22 +
          PowerSeries.X ^ 23 + PowerSeries.X ^ 24) * (1 + PowerSeries.X ^ 2) : (ZMod 2)⟦X⟧) =
        (PowerSeries.X ^ 15 + PowerSeries.X ^ 17 + PowerSeries.X ^ 18 + PowerSeries.X ^ 21 +
          PowerSeries.X ^ 23 + PowerSeries.X ^ 25 + PowerSeries.X ^ 27 + PowerSeries.X ^ 28 +
          PowerSeries.X ^ 29 + PowerSeries.X ^ 30 + PowerSeries.X ^ 32 + PowerSeries.X ^ 33) *
          ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) := by
    have hstep :
        (PowerSeries.X ^ 15 * (1 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 + PowerSeries.X ^ 10 +
            PowerSeries.X ^ 11 + PowerSeries.X ^ 15 + PowerSeries.X ^ 19 +
            PowerSeries.X ^ 20 + PowerSeries.X ^ 21 + PowerSeries.X ^ 22 +
            PowerSeries.X ^ 23 + PowerSeries.X ^ 24) * (1 + PowerSeries.X ^ 2) -
          (PowerSeries.X ^ 15 + PowerSeries.X ^ 17 + PowerSeries.X ^ 18 + PowerSeries.X ^ 21 +
            PowerSeries.X ^ 23 + PowerSeries.X ^ 25 + PowerSeries.X ^ 27 + PowerSeries.X ^ 28 +
            PowerSeries.X ^ 29 + PowerSeries.X ^ 30 + PowerSeries.X ^ 32 +
            PowerSeries.X ^ 33) * ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) :
            (ZMod 2)⟦X⟧) =
          (2 : (ZMod 2)⟦X⟧) * (PowerSeries.X ^ 20 + PowerSeries.X ^ 22 + PowerSeries.X ^ 24 +
            PowerSeries.X ^ 26 + PowerSeries.X ^ 28 - PowerSeries.X ^ 29 +
            PowerSeries.X ^ 30 + PowerSeries.X ^ 32 + PowerSeries.X ^ 34 +
            PowerSeries.X ^ 35 + PowerSeries.X ^ 36 + PowerSeries.X ^ 37 +
            PowerSeries.X ^ 38 + PowerSeries.X ^ 39) := by ring
    exact sub_eq_zero.mp (hstep.trans (by rw [h2, zero_mul]))
  rw [hnum] at hm'
  rw [mul_assoc, hL, hR, ← mul_assoc] at hm'
  have hu3 : IsUnit (1 - PowerSeries.X ^ 3 : (ZMod 2)⟦X⟧) :=
    isUnit_one_sub_X_pow (R := ZMod 2) (m := 3) (by decide)
  have hu5 : IsUnit (1 - PowerSeries.X ^ 5 : (ZMod 2)⟦X⟧) :=
    isUnit_one_sub_X_pow (R := ZMod 2) (m := 5) (by decide)
  exact (hu3.mul hu5).mul_right_cancel hm'

private lemma coeff_rookPartSeries_five_zmod2 (n : ℕ) :
    (rookPartSeries (ZMod 2) 5).coeff n =
      (if 15 ≤ n ∧ 8 ∣ n - 15 then (1 : ZMod 2) else 0) +
      (if 17 ≤ n ∧ 8 ∣ n - 17 then 1 else 0) +
      (if 18 ≤ n ∧ 8 ∣ n - 18 then 1 else 0) +
      (if 21 ≤ n ∧ 8 ∣ n - 21 then 1 else 0) +
      (if 23 ≤ n ∧ 8 ∣ n - 23 then 1 else 0) +
      (if 25 ≤ n ∧ 8 ∣ n - 25 then 1 else 0) +
      (if 27 ≤ n ∧ 8 ∣ n - 27 then 1 else 0) +
      (if 28 ≤ n ∧ 8 ∣ n - 28 then 1 else 0) +
      (if 29 ≤ n ∧ 8 ∣ n - 29 then 1 else 0) +
      (if 30 ≤ n ∧ 8 ∣ n - 30 then 1 else 0) +
      (if 32 ≤ n ∧ 8 ∣ n - 32 then 1 else 0) +
      (if 33 ≤ n ∧ 8 ∣ n - 33 then 1 else 0) := by
  have hm := congrArg (· * invOneSubXpow (ZMod 2) 8) rookPartSeries_five_zmod2
  rw [mul_assoc, one_sub_X_pow_mul_invOneSubXpow (ZMod 2) (by decide), mul_one] at hm
  have hc := congrArg (PowerSeries.coeff n) hm
  rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
    add_mul, add_mul, add_mul, add_mul, add_mul,
    map_add, map_add, map_add, map_add, map_add, map_add,
    map_add, map_add, map_add, map_add, map_add] at hc
  simp_rw [coeff_X_pow_mul_invOneSubXpow] at hc
  exact hc

/-- Parity classification of `rookPartCount 5 n` for `25 < n`: `rookPartCount 5 n ≡ 0 [MOD 2]`
when `n % 8 = 5` or `7`, and `rookPartCount 5 n ≡ 1 [MOD 2]` otherwise. -/
theorem rookPartCount_five_mod_two {n : ℕ} (hn : 25 < n) :
    rookPartCount 5 n ≡ (if n % 8 = 5 ∨ n % 8 = 7 then 0 else 1) [MOD 2] := by
  have hmod : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hmod with hr | hr | hr | hr | hr | hr | hr | hr
  · have hno : ¬ (n % 8 = 5 ∨ n % 8 = 7) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 5 n (by decide) 1,
      coeff_rookPartSeries_five_zmod2]
    have h32 : 32 ≤ n ∧ 8 ∣ n - 32 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h15 : ¬ (15 ≤ n ∧ 8 ∣ n - 15) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h18 : ¬ (18 ≤ n ∧ 8 ∣ n - 18) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h25 : ¬ (25 ≤ n ∧ 8 ∣ n - 25) := fun ⟨_, hd⟩ ↦ by omega
    have h27 : ¬ (27 ≤ n ∧ 8 ∣ n - 27) := fun ⟨_, hd⟩ ↦ by omega
    have h28 : ¬ (28 ≤ n ∧ 8 ∣ n - 28) := fun ⟨_, hd⟩ ↦ by omega
    have h29 : ¬ (29 ≤ n ∧ 8 ∣ n - 29) := fun ⟨_, hd⟩ ↦ by omega
    have h30 : ¬ (30 ≤ n ∧ 8 ∣ n - 30) := fun ⟨_, hd⟩ ↦ by omega
    have h33 : ¬ (33 ≤ n ∧ 8 ∣ n - 33) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h15, h17, h18, h21, h23, h25, h27, h28, h29, h30, h32, h33, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 5 ∨ n % 8 = 7) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 5 n (by decide) 1,
      coeff_rookPartSeries_five_zmod2]
    have h17 : 17 ≤ n ∧ 8 ∣ n - 17 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h25 : 25 ≤ n ∧ 8 ∣ n - 25 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h33 : 33 ≤ n ∧ 8 ∣ n - 33 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h15 : ¬ (15 ≤ n ∧ 8 ∣ n - 15) := fun ⟨_, hd⟩ ↦ by omega
    have h18 : ¬ (18 ≤ n ∧ 8 ∣ n - 18) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h27 : ¬ (27 ≤ n ∧ 8 ∣ n - 27) := fun ⟨_, hd⟩ ↦ by omega
    have h28 : ¬ (28 ≤ n ∧ 8 ∣ n - 28) := fun ⟨_, hd⟩ ↦ by omega
    have h29 : ¬ (29 ≤ n ∧ 8 ∣ n - 29) := fun ⟨_, hd⟩ ↦ by omega
    have h30 : ¬ (30 ≤ n ∧ 8 ∣ n - 30) := fun ⟨_, hd⟩ ↦ by omega
    have h32 : ¬ (32 ≤ n ∧ 8 ∣ n - 32) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h15, h17, h18, h21, h23, h25, h27, h28, h29, h30, h32, h33, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 5 ∨ n % 8 = 7) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 5 n (by decide) 1,
      coeff_rookPartSeries_five_zmod2]
    have h18 : 18 ≤ n ∧ 8 ∣ n - 18 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h15 : ¬ (15 ≤ n ∧ 8 ∣ n - 15) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h25 : ¬ (25 ≤ n ∧ 8 ∣ n - 25) := fun ⟨_, hd⟩ ↦ by omega
    have h27 : ¬ (27 ≤ n ∧ 8 ∣ n - 27) := fun ⟨_, hd⟩ ↦ by omega
    have h28 : ¬ (28 ≤ n ∧ 8 ∣ n - 28) := fun ⟨_, hd⟩ ↦ by omega
    have h29 : ¬ (29 ≤ n ∧ 8 ∣ n - 29) := fun ⟨_, hd⟩ ↦ by omega
    have h30 : ¬ (30 ≤ n ∧ 8 ∣ n - 30) := fun ⟨_, hd⟩ ↦ by omega
    have h32 : ¬ (32 ≤ n ∧ 8 ∣ n - 32) := fun ⟨_, hd⟩ ↦ by omega
    have h33 : ¬ (33 ≤ n ∧ 8 ∣ n - 33) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h15, h17, h18, h21, h23, h25, h27, h28, h29, h30, h32, h33, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 5 ∨ n % 8 = 7) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 5 n (by decide) 1,
      coeff_rookPartSeries_five_zmod2]
    have h27 : 27 ≤ n ∧ 8 ∣ n - 27 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h15 : ¬ (15 ≤ n ∧ 8 ∣ n - 15) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h18 : ¬ (18 ≤ n ∧ 8 ∣ n - 18) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h25 : ¬ (25 ≤ n ∧ 8 ∣ n - 25) := fun ⟨_, hd⟩ ↦ by omega
    have h28 : ¬ (28 ≤ n ∧ 8 ∣ n - 28) := fun ⟨_, hd⟩ ↦ by omega
    have h29 : ¬ (29 ≤ n ∧ 8 ∣ n - 29) := fun ⟨_, hd⟩ ↦ by omega
    have h30 : ¬ (30 ≤ n ∧ 8 ∣ n - 30) := fun ⟨_, hd⟩ ↦ by omega
    have h32 : ¬ (32 ≤ n ∧ 8 ∣ n - 32) := fun ⟨_, hd⟩ ↦ by omega
    have h33 : ¬ (33 ≤ n ∧ 8 ∣ n - 33) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h15, h17, h18, h21, h23, h25, h27, h28, h29, h30, h32, h33, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 5 ∨ n % 8 = 7) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 5 n (by decide) 1,
      coeff_rookPartSeries_five_zmod2]
    have h28 : 28 ≤ n ∧ 8 ∣ n - 28 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h15 : ¬ (15 ≤ n ∧ 8 ∣ n - 15) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h18 : ¬ (18 ≤ n ∧ 8 ∣ n - 18) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h25 : ¬ (25 ≤ n ∧ 8 ∣ n - 25) := fun ⟨_, hd⟩ ↦ by omega
    have h27 : ¬ (27 ≤ n ∧ 8 ∣ n - 27) := fun ⟨_, hd⟩ ↦ by omega
    have h29 : ¬ (29 ≤ n ∧ 8 ∣ n - 29) := fun ⟨_, hd⟩ ↦ by omega
    have h30 : ¬ (30 ≤ n ∧ 8 ∣ n - 30) := fun ⟨_, hd⟩ ↦ by omega
    have h32 : ¬ (32 ≤ n ∧ 8 ∣ n - 32) := fun ⟨_, hd⟩ ↦ by omega
    have h33 : ¬ (33 ≤ n ∧ 8 ∣ n - 33) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h15, h17, h18, h21, h23, h25, h27, h28, h29, h30, h32, h33, ↓reduceIte]; decide
  · have hyes : n % 8 = 5 ∨ n % 8 = 7 := Or.inl hr
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyes h),
      rookPartCount_mod_two_iff_coeff_zmod2 5 n (by decide) 0,
      coeff_rookPartSeries_five_zmod2]
    have h21 : 21 ≤ n ∧ 8 ∣ n - 21 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h29 : 29 ≤ n ∧ 8 ∣ n - 29 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h15 : ¬ (15 ≤ n ∧ 8 ∣ n - 15) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h18 : ¬ (18 ≤ n ∧ 8 ∣ n - 18) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h25 : ¬ (25 ≤ n ∧ 8 ∣ n - 25) := fun ⟨_, hd⟩ ↦ by omega
    have h27 : ¬ (27 ≤ n ∧ 8 ∣ n - 27) := fun ⟨_, hd⟩ ↦ by omega
    have h28 : ¬ (28 ≤ n ∧ 8 ∣ n - 28) := fun ⟨_, hd⟩ ↦ by omega
    have h30 : ¬ (30 ≤ n ∧ 8 ∣ n - 30) := fun ⟨_, hd⟩ ↦ by omega
    have h32 : ¬ (32 ≤ n ∧ 8 ∣ n - 32) := fun ⟨_, hd⟩ ↦ by omega
    have h33 : ¬ (33 ≤ n ∧ 8 ∣ n - 33) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h15, h17, h18, h21, h23, h25, h27, h28, h29, h30, h32, h33, ↓reduceIte]; decide
  · have hno : ¬ (n % 8 = 5 ∨ n % 8 = 7) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
      rookPartCount_mod_two_iff_coeff_zmod2 5 n (by decide) 1,
      coeff_rookPartSeries_five_zmod2]
    have h30 : 30 ≤ n ∧ 8 ∣ n - 30 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h15 : ¬ (15 ≤ n ∧ 8 ∣ n - 15) := fun ⟨_, hd⟩ ↦ by omega
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h18 : ¬ (18 ≤ n ∧ 8 ∣ n - 18) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h23 : ¬ (23 ≤ n ∧ 8 ∣ n - 23) := fun ⟨_, hd⟩ ↦ by omega
    have h25 : ¬ (25 ≤ n ∧ 8 ∣ n - 25) := fun ⟨_, hd⟩ ↦ by omega
    have h27 : ¬ (27 ≤ n ∧ 8 ∣ n - 27) := fun ⟨_, hd⟩ ↦ by omega
    have h28 : ¬ (28 ≤ n ∧ 8 ∣ n - 28) := fun ⟨_, hd⟩ ↦ by omega
    have h29 : ¬ (29 ≤ n ∧ 8 ∣ n - 29) := fun ⟨_, hd⟩ ↦ by omega
    have h32 : ¬ (32 ≤ n ∧ 8 ∣ n - 32) := fun ⟨_, hd⟩ ↦ by omega
    have h33 : ¬ (33 ≤ n ∧ 8 ∣ n - 33) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h15, h17, h18, h21, h23, h25, h27, h28, h29, h30, h32, h33, ↓reduceIte]; decide
  · have hyes : n % 8 = 5 ∨ n % 8 = 7 := Or.inr hr
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyes h),
      rookPartCount_mod_two_iff_coeff_zmod2 5 n (by decide) 0,
      coeff_rookPartSeries_five_zmod2]
    have h15 : 15 ≤ n ∧ 8 ∣ n - 15 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h23 : 23 ≤ n ∧ 8 ∣ n - 23 := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h17 : ¬ (17 ≤ n ∧ 8 ∣ n - 17) := fun ⟨_, hd⟩ ↦ by omega
    have h18 : ¬ (18 ≤ n ∧ 8 ∣ n - 18) := fun ⟨_, hd⟩ ↦ by omega
    have h21 : ¬ (21 ≤ n ∧ 8 ∣ n - 21) := fun ⟨_, hd⟩ ↦ by omega
    have h25 : ¬ (25 ≤ n ∧ 8 ∣ n - 25) := fun ⟨_, hd⟩ ↦ by omega
    have h27 : ¬ (27 ≤ n ∧ 8 ∣ n - 27) := fun ⟨_, hd⟩ ↦ by omega
    have h28 : ¬ (28 ≤ n ∧ 8 ∣ n - 28) := fun ⟨_, hd⟩ ↦ by omega
    have h29 : ¬ (29 ≤ n ∧ 8 ∣ n - 29) := fun ⟨_, hd⟩ ↦ by omega
    have h30 : ¬ (30 ≤ n ∧ 8 ∣ n - 30) := fun ⟨_, hd⟩ ↦ by omega
    have h32 : ¬ (32 ≤ n ∧ 8 ∣ n - 32) := fun ⟨_, hd⟩ ↦ by omega
    have h33 : ¬ (33 ≤ n ∧ 8 ∣ n - 33) := fun ⟨_, hd⟩ ↦ by omega
    simp only [h15, h17, h18, h21, h23, h25, h27, h28, h29, h30, h32, h33, ↓reduceIte]; decide

/-- Oddness of `rookPartCount 5 n` for even `n > 25`. -/
theorem rookPartCount_five_odd_of_even {n : ℕ} (hn : 25 < n) (hev : Even n) :
    Odd (rookPartCount 5 n) := by
  have h := rookPartCount_five_mod_two hn
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hev
  have hno : ¬ ((2 * m) % 8 = 5 ∨ (2 * m) % 8 = 7) := by omega
  rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hno), Nat.ModEq] at h
  exact Nat.odd_iff.mpr (by simpa using h)

/-! ### Table 1 low values (`R_3` for `6..9`, `R_4` for `10..16`) and threshold sharpness -/

private lemma rookPartCount_three_coeff_rec {n : ℕ} (hn6 : 6 ≤ n) (hn9 : n ≤ 9) :
    (rookPartCount 3 n : ℤ) - 2 * (rookPartCount 3 (n - 1) : ℤ) +
        (rookPartCount 3 (n - 2) : ℤ) - (rookPartCount 3 (n - 3) : ℤ) =
      if n = 6 then 1 else if n = 7 then 2 else if n = 8 then 1 else 2 := by
  let f : PowerSeries ℤ := rookPartSeries ℤ 3
  have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C 2 := rfl
  have hlhs :
      f * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
        f - PowerSeries.C 2 * (PowerSeries.X ^ 1 * f) + PowerSeries.X ^ 2 * f -
          PowerSeries.X ^ 3 * f +
          PowerSeries.X ^ 4 * (f * (PowerSeries.C 2 - PowerSeries.X)) := by
    rw [← h2]; ring
  set Q : PowerSeries ℤ :=
    1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 -
      PowerSeries.X ^ 4 - PowerSeries.X ^ 6 - PowerSeries.X ^ 7 + PowerSeries.X ^ 8
  set R : PowerSeries ℤ := f * (PowerSeries.C 2 - PowerSeries.X)
  have hR0 : R.coeff (n - 4) = 0 := by
    dsimp only [R]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hf0 : f.coeff x.1 = 0 := by
      dsimp only [f]
      rw [coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 3),
        rookPartCount_three_lt_six (by omega), Nat.cast_zero]
    rw [hf0, zero_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) rookPartSeries_three_mul_denom
  change (f * _).coeff n = (PowerSeries.X ^ 6 * Q).coeff n at hcoeff
  rw [hlhs] at hcoeff
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, show 6 ≤ n by omega, ↓reduceIte, hR0, add_zero] at hcoeff
  simp only [f, coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 3)] at hcoeff
  have hQ : Q.coeff (n - 6) =
      if n = 6 then 1 else if n = 7 then 2 else if n = 8 then 1 else 2 := by
    have hcases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [Q, PowerSeries.coeff_X]
  rw [← hQ]
  exact hcoeff

@[simp] theorem rookPartCount_three_six : rookPartCount 3 6 = 1 := by
  have h := rookPartCount_three_coeff_rec (n := 6) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_three_lt_six (by decide : 5 < 6),
    rookPartCount_three_lt_six (by decide : 4 < 6),
    rookPartCount_three_lt_six (by decide : 3 < 6)] at h
  omega

@[simp] theorem rookPartCount_three_seven : rookPartCount 3 7 = 4 := by
  have h := rookPartCount_three_coeff_rec (n := 7) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_three_lt_six (by decide : 5 < 6),
    rookPartCount_three_lt_six (by decide : 4 < 6)] at h
  omega

@[simp] theorem rookPartCount_three_eight : rookPartCount 3 8 = 8 := by
  have h := rookPartCount_three_coeff_rec (n := 8) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_three_lt_six (by decide : 5 < 6)] at h
  omega

@[simp] theorem rookPartCount_three_nine : rookPartCount 3 9 = 15 := by
  have h := rookPartCount_three_coeff_rec (n := 9) (by decide) (by decide)
  norm_num at h
  omega

private lemma rookPartCount_four_coeff_rec {n : ℕ} (hn10 : 10 ≤ n) (hn16 : n ≤ 16) :
    (rookPartCount 4 n : ℤ) - (rookPartCount 4 (n - 1) : ℤ) -
        (rookPartCount 4 (n - 2) : ℤ) + 2 * (rookPartCount 4 (n - 5) : ℤ) =
      if n = 10 then 1 else if n = 11 then 4 else if n = 12 then 6 else
        if n = 13 then 7 else if n = 14 then 6 else if n = 15 then 2 else 0 := by
  let f : PowerSeries ℤ := rookPartSeries ℤ 4
  have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C 2 := rfl
  have hlhs :
      f * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
          (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4)) =
        f - PowerSeries.X ^ 1 * f - PowerSeries.X ^ 2 * f +
          PowerSeries.C 2 * (PowerSeries.X ^ 5 * f) +
          PowerSeries.X ^ 8 * (f * (-1 - PowerSeries.X + PowerSeries.X ^ 2)) := by
    rw [← h2]; ring
  set Q : PowerSeries ℤ :=
    1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 +
      6 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 - 5 * PowerSeries.X ^ 7 -
      5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 9 + PowerSeries.X ^ 11 +
      3 * PowerSeries.X ^ 12 + 2 * PowerSeries.X ^ 13 - PowerSeries.X ^ 16
  set R : PowerSeries ℤ := f * (-1 - PowerSeries.X + PowerSeries.X ^ 2)
  have hR0 : R.coeff (n - 8) = 0 := by
    dsimp only [R]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hf0 : f.coeff x.1 = 0 := by
      dsimp only [f]
      rw [coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 4),
        rookPartCount_four_lt_ten (by omega), Nat.cast_zero]
    rw [hf0, zero_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) rookPartSeries_four_mul_denom
  change (f * _).coeff n = (PowerSeries.X ^ 10 * Q).coeff n at hcoeff
  rw [hlhs] at hcoeff
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    show 1 ≤ n by omega, show 2 ≤ n by omega, show 5 ≤ n by omega,
    show 8 ≤ n by omega, show 10 ≤ n by omega,
    ↓reduceIte, hR0, add_zero] at hcoeff
  simp only [f, coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 4)] at hcoeff
  have hQ : Q.coeff (n - 10) =
      if n = 10 then 1 else if n = 11 then 4 else if n = 12 then 6 else
        if n = 13 then 7 else if n = 14 then 6 else if n = 15 then 2 else 0 := by
    have hcases : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Q, PowerSeries.coeff_X]
  rw [← hQ]
  exact hcoeff

@[simp] theorem rookPartCount_four_ten : rookPartCount 4 10 = 1 := by
  have h := rookPartCount_four_coeff_rec (n := 10) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_four_lt_ten (by decide : 9 < 10),
    rookPartCount_four_lt_ten (by decide : 8 < 10),
    rookPartCount_four_lt_ten (by decide : 5 < 10)] at h
  omega

@[simp] theorem rookPartCount_four_eleven : rookPartCount 4 11 = 5 := by
  have h := rookPartCount_four_coeff_rec (n := 11) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_four_lt_ten (by decide : 9 < 10),
    rookPartCount_four_lt_ten (by decide : 6 < 10)] at h
  omega

@[simp] theorem rookPartCount_four_twelve : rookPartCount 4 12 = 12 := by
  have h := rookPartCount_four_coeff_rec (n := 12) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_four_lt_ten (by decide : 7 < 10)] at h
  omega

@[simp] theorem rookPartCount_four_thirteen : rookPartCount 4 13 = 24 := by
  have h := rookPartCount_four_coeff_rec (n := 13) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_four_lt_ten (by decide : 8 < 10)] at h
  omega

@[simp] theorem rookPartCount_four_fourteen : rookPartCount 4 14 = 42 := by
  have h := rookPartCount_four_coeff_rec (n := 14) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_four_lt_ten (by decide : 9 < 10)] at h
  omega

@[simp] theorem rookPartCount_four_fifteen : rookPartCount 4 15 = 66 := by
  have h := rookPartCount_four_coeff_rec (n := 15) (by decide) (by decide)
  norm_num at h
  omega

@[simp] theorem rookPartCount_four_sixteen : rookPartCount 4 16 = 98 := by
  have h := rookPartCount_four_coeff_rec (n := 16) (by decide) (by decide)
  norm_num at h
  omega

/-- Sharpness witnesses for the parity thresholds (`n = 8, 9` for `rookPartCount 3`, `n = 16`
for `rookPartCount 4`, and `n = 25` for `rookPartCount 5`), together with the partition count
`Fintype.card (Nat.Partition 11) = 56` and analytic non-vacuity at `q = 1 / 2 : ℝ`. -/
theorem parity_thresholds_sharp_and_nonvacuous :
    Even (rookPartCount 3 8) ∧ Odd (rookPartCount 3 9) ∧ Even (rookPartCount 4 16) ∧
      Even (rookPartCount 5 25) ∧ Fintype.card (Nat.Partition 11) = 56 ∧
      ‖(1 / 2 : ℝ)‖ < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rookPartCount_three_eight]; decide
  · rw [rookPartCount_three_nine]; decide
  · rw [rookPartCount_four_sixteen]; decide
  · rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff (rookPartCount 5 25) 2,
      ← coeff_rookPartSeries_of_one_le (ZMod 2) (by decide : 1 ≤ 5) 25,
      coeff_rookPartSeries_five_zmod2]
    decide
  · rw [card_partition_eq_sum_rookPartCount (by decide : 1 ≤ 11)]
    have h1 : rookPartCount 1 11 = 2 := rookPartCount_one_of_two_le (by decide)
    have h2 : rookPartCount 2 11 = 17 := by rw [rookPartCount_two_eq (by decide)]; decide
    have h3 : rookPartCount 3 11 = 32 := by
      have h := rookPartCount_three_eq_of_nine_lt (n := 11) (by decide)
      omega
    have h4 : rookPartCount 4 11 = 5 := rookPartCount_four_eleven
    have hge5 : ∀ k ∈ Finset.Icc 5 11, rookPartCount k 11 = 0 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact rookPartCount_eq_zero_of_lt_triNum
        (by have := triNum_mono hk.1; simp only [triNum_def] at this ⊢; omega)
    rw [show Finset.Icc 1 11 = insert 1 (insert 2 (insert 3 (insert 4 (Finset.Icc 5 11))))
        by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_eq_zero hge5, h1, h2, h3, h4]
    decide
  · norm_num

end Papers.arxiv_2507_20260
