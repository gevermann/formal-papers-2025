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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2507_20260.TriangularGenerating
public import Papers.arxiv_2507_20260.GeneratingThree
public import Papers.arxiv_2507_20260.GeneratingFour

/-!
# Exact Formulas, Periodicity, and Asymptotics for $R_3(n)$ and $R_4(n)$

This module formalizes the exact polynomial-quasipolynomial formulas, periodic congruences,
asymptotic growth rates, and concluding asymptotic conjecture for the rook partition counts
$R_k(n)$ (`rookPartCount k n`) in N. Guru Sharan, "Rook decomposition of the Partition function"
(`arXiv:2507.20260v1`), proved under standard Lean axioms:

- **Theorem `\ref{R3thmexk}` (`\eqref{R3formula}`)**: closed-form expressions for $R_3(n)$ for
  `9 < n` modulo `3` (`rookPartCount_three_eq_of_nine_lt`, `rookPartCount_three_eq`) and
  periodicity modulo `p` with period `3 * p` (`rookPartCount_three_modEq_add_three_mul`).
- **Corollary `\ref{CorR3G}`**: asymptotic growth $R_3(n) \sim \frac{2}{3} n^2$
  (`rookPartCount_three_tendsto_div`, `rookPartCount_three_isEquivalent`).
- **Theorem `\ref{R4thmexk}` (`\eqref{R4formula}`)**: closed-form expressions for $R_4(n)$ for
  `16 < n` modulo `12` (`exactR4Formula`, `rookPartCount_four_eq_of_sixteen_lt`,
  `rookPartCount_four_eq`) and periodicity modulo `p` with period `12 * p`
  (`rookPartCount_four_modEq_add_twelve_mul`).
- **Corollary `\ref{CorR4G}`**: asymptotic growth $R_4(n) \sim \frac{1}{9} n^3$
  (`rookPartCount_four_tendsto_div`, `rookPartCount_four_isEquivalent`).
- **Concluding conjecture (Section 5, item 6)**: `rookPartCountAsymptoticConjecture` and proved
  asymptotic witnesses for `k ∈ {1, 2, 3, 4}`.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 4 (`Exact formulas and Periodicity`, `\ref{SecExa}`, L987–1111): Theorem
  `\ref{R3thmexk}` (`\eqref{R3formula}`), Corollary `\ref{CorR3G}`, Theorem `\ref{R4thmexk}`
  (`\eqref{R4formula}`), and Corollary `\ref{CorR4G}`.
- Section 5 (`Concluding remarks`, item 6, L1212–1218): `rookPartCountAsymptoticConjecture` and
  witnesses for `k ∈ {1, 2, 3, 4}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_20260

open scoped PowerSeries Asymptotics

/-! ### Formal partial-fraction inverse series in `ℚ⟦X⟧` -/

private noncomputable def invOneSub (r : ℕ) : ℚ⟦X⟧ :=
  (PowerSeries.invOneSubPow ℚ r).val

private lemma one_sub_X_pow_mul_invOneSub (r : ℕ) :
    (1 - PowerSeries.X) ^ r * invOneSub r = 1 := by
  rw [invOneSub, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ r]
  exact (PowerSeries.invOneSubPow ℚ r).inv_val

private lemma coeff_invOneSub_one (n : ℕ) :
    (invOneSub 1).coeff n = 1 := by
  rw [invOneSub, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  simp

private lemma coeff_invOneSub_two (n : ℕ) :
    (invOneSub 2).coeff n = (n : ℚ) + 1 := by
  rw [invOneSub, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  simp [Nat.choose_one_right]; ring

private lemma coeff_invOneSub_three (n : ℕ) :
    (invOneSub 3).coeff n = ((n : ℚ) + 1) * ((n : ℚ) + 2) / 2 := by
  rw [invOneSub, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 + (n + 1) = (2 + n) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add, ih,
      show 2 + n = 1 + (n + 1) by omega, Nat.choose_one_right]
    push_cast; ring

private lemma coeff_invOneSub_four (n : ℕ) :
    (invOneSub 4).coeff n = ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) / 6 := by
  rw [invOneSub, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 3 + (n + 1) = (3 + n) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add, ih]
    have h3 : (Nat.choose (3 + n) 2 : ℚ) =
        (((n + 1 : ℕ) : ℚ) + 1) * (((n + 1 : ℕ) : ℚ) + 2) / 2 := by
      have h := coeff_invOneSub_three (n + 1)
      rwa [invOneSub, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        show 2 + (n + 1) = 3 + n by omega] at h
    rw [h3]; push_cast; ring

private noncomputable def altSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (-1 : ℚ) ^ n

private lemma coeff_altSeries (n : ℕ) :
    altSeries.coeff n = (-1 : ℚ) ^ n := by
  rw [altSeries, PowerSeries.coeff_mk]

private lemma one_add_X_mul_altSeries :
    (1 + PowerSeries.X) * altSeries = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp [coeff_altSeries]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_altSeries, coeff_altSeries]
    simp [pow_succ]

private noncomputable def altSeries2 : ℚ⟦X⟧ :=
  altSeries * altSeries

private lemma one_add_X_sq_mul_altSeries2 :
    (1 + PowerSeries.X) ^ 2 * altSeries2 = 1 := by
  dsimp only [altSeries2]
  calc (1 + PowerSeries.X) ^ 2 * (altSeries * altSeries)
      = ((1 + PowerSeries.X) * altSeries) * ((1 + PowerSeries.X) * altSeries) := by ring
    _ = 1 := by rw [one_add_X_mul_altSeries, mul_one]

private lemma coeff_altSeries2 (n : ℕ) :
    altSeries2.coeff n = (-1 : ℚ) ^ n * ((n : ℚ) + 1) := by
  rw [altSeries2, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      altSeries.coeff i * altSeries.coeff (n - i) = (-1 : ℚ) ^ n := fun i hi ↦ by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_altSeries, coeff_altSeries, ← pow_add, show i + (n - i) = n by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

private noncomputable def altEvenSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then (-1 : ℚ) ^ (n / 2) else 0

private lemma coeff_altEvenSeries (n : ℕ) :
    altEvenSeries.coeff n = if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) else 0 := by
  simp only [altEvenSeries, PowerSeries.coeff_mk, Nat.even_iff]

private lemma one_add_X_sq_mul_altEvenSeries :
    (1 + PowerSeries.X ^ 2) * altEvenSeries = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  by_cases hn2 : 2 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 2 ≠ 0 by omega,
      coeff_altEvenSeries, Nat.add_sub_cancel]
    rw [Nat.add_mod_right, Nat.add_div_right _ (by decide)]
    split_ifs <;> simp [pow_succ]
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [coeff_altEvenSeries]

private noncomputable def mod3Series : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n % 3 = 0 then (1 : ℚ) else 0

private lemma coeff_mod3Series (n : ℕ) :
    mod3Series.coeff n = if n % 3 = 0 then (1 : ℚ) else 0 := by
  rw [mod3Series, PowerSeries.coeff_mk]

private lemma one_sub_X_cube_mul_mod3Series :
    (1 - PowerSeries.X ^ 3) * mod3Series = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  by_cases hn3 : 3 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    simp only [show 3 ≤ k + 3 by omega, ↓reduceIte, show k + 3 ≠ 0 by omega,
      coeff_mod3Series, Nat.add_sub_cancel, Nat.add_mod_right, sub_self]
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp [coeff_mod3Series]

/-! ### Section 4: Exact formula and periodicity for $R_3(n)$ (`Theorem \ref{R3thmexk}`) -/

private noncomputable def polyPart3 : ℚ⟦X⟧ :=
  -7 - 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 4 +
    2 * PowerSeries.X ^ 5 - PowerSeries.X ^ 8 - PowerSeries.X ^ 9

private noncomputable def ratPart3 : ℚ⟦X⟧ :=
  PowerSeries.C (4 / 3 : ℚ) * invOneSub 3 - 7 * invOneSub 2 +
    PowerSeries.C (110 / 9 : ℚ) * invOneSub 1 +
    PowerSeries.C (2 / 9 : ℚ) * ((2 + PowerSeries.X) * (1 - PowerSeries.X) * mod3Series)

private noncomputable def denom3 : ℚ⟦X⟧ :=
  (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2)

private noncomputable def num3 : ℚ⟦X⟧ :=
  PowerSeries.X ^ 6 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 -
    PowerSeries.X ^ 4 - PowerSeries.X ^ 6 - PowerSeries.X ^ 7 + PowerSeries.X ^ 8)

private lemma coeff_polyPart3_eq_zero_of_nine_lt {n : ℕ} (hn : 9 < n) :
    polyPart3.coeff n = 0 := by
  dsimp only [polyPart3]
  have h2 : (2 : ℚ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  have h3 : (3 : ℚ⟦X⟧) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
  have h7 : (7 : ℚ⟦X⟧) = PowerSeries.C 7 := (map_ofNat PowerSeries.C 7).symm
  rw [h2, h3, h7]
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
    show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega]

private lemma poly_id3 {R : Type*} [CommRing R] (x : R) :
    ((-7 - 2 * x + x ^ 2 + 2 * x ^ 3 + 3 * x ^ 4 + 2 * x ^ 5 - x ^ 8 - x ^ 9) *
        ((1 - x) ^ 3 * (1 + x + x ^ 2)) - 7 * (1 - x ^ 3) -
      x ^ 6 * (1 + 2 * x + x ^ 2 + 2 * x ^ 3 - x ^ 4 - x ^ 6 - x ^ 7 + x ^ 8)) * 9 +
    (12 * (1 + x + x ^ 2) + 110 * ((1 - x) ^ 2 * (1 + x + x ^ 2)) +
      2 * ((2 + x) * (1 - x) ^ 3)) = 0 := by
  ring

private lemma rookPartSeries_three_rat_eq :
    rookPartSeries ℚ 3 = polyPart3 + ratPart3 := by
  have hS : rookPartSeries ℚ 3 * denom3 = num3 := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) rookPartSeries_three_mul_denom
    dsimp only [denom3, num3]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_rookPartSeries] at hm
    exact hm
  let invD3 : ℚ⟦X⟧ := invOneSub 3 * (1 - PowerSeries.X) * mod3Series
  have hD3_inv : denom3 * invD3 = 1 := by
    calc denom3 * invD3
        = ((1 - PowerSeries.X) ^ 3 * invOneSub 3) *
            ((1 - PowerSeries.X ^ 3) * mod3Series) := by
          dsimp only [denom3, invD3]; ring
      _ = 1 := by rw [one_sub_X_pow_mul_invOneSub 3, one_sub_X_cube_mul_mod3Series, mul_one]
  let c9 : ℚ⟦X⟧ := PowerSeries.C (1 / 9 : ℚ)
  have hc9 : (9 : ℚ⟦X⟧) * c9 = 1 := by
    rw [← map_ofNat PowerSeries.C 9]; simp only [c9, ← map_mul]; norm_num
  have h43 : PowerSeries.C (4 / 3 : ℚ) = 12 * c9 := by
    rw [← map_ofNat PowerSeries.C 12]; simp only [c9, ← map_mul]; norm_num
  have h110 : PowerSeries.C (110 / 9 : ℚ) = 110 * c9 := by
    rw [← map_ofNat PowerSeries.C 110]; simp only [c9, ← map_mul]; norm_num
  have h29 : PowerSeries.C (2 / 9 : ℚ) = 2 * c9 := by
    rw [← map_ofNat PowerSeries.C 2]; simp only [c9, ← map_mul]; norm_num
  have hinv3 : invOneSub 3 * denom3 = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    calc invOneSub 3 * denom3
        = (1 + PowerSeries.X + PowerSeries.X ^ 2) *
            ((1 - PowerSeries.X) ^ 3 * invOneSub 3) := by dsimp only [denom3]; ring
      _ = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
          rw [one_sub_X_pow_mul_invOneSub 3, mul_one]
  have hinv2 : invOneSub 2 * denom3 = 1 - PowerSeries.X ^ 3 := by
    calc invOneSub 2 * denom3
        = (1 - PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
            ((1 - PowerSeries.X) ^ 2 * invOneSub 2) := by dsimp only [denom3]; ring
      _ = 1 - PowerSeries.X ^ 3 := by
          rw [one_sub_X_pow_mul_invOneSub 2, mul_one]; ring
  have hinv1 : invOneSub 1 * denom3 =
      (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    calc invOneSub 1 * denom3
        = (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
            ((1 - PowerSeries.X) * invOneSub 1) := by dsimp only [denom3]; ring
      _ = (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
          rw [← pow_one (1 - PowerSeries.X), one_sub_X_pow_mul_invOneSub 1, mul_one]
  have hmod3 : ((2 + PowerSeries.X) * (1 - PowerSeries.X) * mod3Series) * denom3 =
      (2 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 := by
    calc ((2 + PowerSeries.X) * (1 - PowerSeries.X) * mod3Series) * denom3
        = (2 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 *
            ((1 - PowerSeries.X ^ 3) * mod3Series) := by dsimp only [denom3]; ring
      _ = (2 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 := by
          rw [one_sub_X_cube_mul_mod3Series, mul_one]
  have hR3 : ratPart3 * denom3 =
      12 * c9 * (1 + PowerSeries.X + PowerSeries.X ^ 2) - 7 * (1 - PowerSeries.X ^ 3) +
        110 * c9 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
        2 * c9 * ((2 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3) := by
    dsimp only [ratPart3]
    rw [h43, h110, h29]
    calc (12 * c9 * invOneSub 3 - 7 * invOneSub 2 + 110 * c9 * invOneSub 1 +
            2 * c9 * ((2 + PowerSeries.X) * (1 - PowerSeries.X) * mod3Series)) * denom3
        = 12 * c9 * (invOneSub 3 * denom3) - 7 * (invOneSub 2 * denom3) +
            110 * c9 * (invOneSub 1 * denom3) +
            2 * c9 * (((2 + PowerSeries.X) * (1 - PowerSeries.X) * mod3Series) * denom3) := by
          ring
      _ = _ := by rw [hinv3, hinv2, hinv1, hmod3]
  have hAB : (polyPart3 * denom3 - 7 * (1 - PowerSeries.X ^ 3) - num3) * 9 +
      (12 * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
        110 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
        2 * ((2 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3)) = 0 :=
    poly_id3 PowerSeries.X
  have hRHS : (polyPart3 + ratPart3) * denom3 = num3 := by
    calc (polyPart3 + ratPart3) * denom3
        = (polyPart3 * denom3 - 7 * (1 - PowerSeries.X ^ 3) - num3) +
            (12 * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
              110 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
              2 * ((2 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3)) * c9 + num3 := by
          rw [add_mul, hR3]; ring
      _ = (polyPart3 * denom3 - 7 * (1 - PowerSeries.X ^ 3) - num3) * (9 * c9) +
            (12 * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
              110 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
              2 * ((2 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3)) * c9 + num3 := by
          rw [hc9, mul_one]
      _ = ((polyPart3 * denom3 - 7 * (1 - PowerSeries.X ^ 3) - num3) * 9 +
            (12 * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
              110 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
              2 * ((2 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3))) * c9 + num3 := by
          ring
      _ = num3 := by rw [hAB, zero_mul, zero_add]
  calc rookPartSeries ℚ 3
      = (rookPartSeries ℚ 3 * denom3) * invD3 := by rw [mul_assoc, hD3_inv, mul_one]
    _ = ((polyPart3 + ratPart3) * denom3) * invD3 := by rw [hS, hRHS]
    _ = polyPart3 + ratPart3 := by rw [mul_assoc, hD3_inv, mul_one]

/-- Exact quadratic quasipolynomial formula for `rookPartCount 3 n` when `9 < n`:
`(rookPartCount 3 n : ℤ)` equals `6 * m ^ 2 - 15 * m + 7` when `n % 3 = 0`,
`6 * m ^ 2 - 11 * m + 2` when `n % 3 = 1`, and `6 * m ^ 2 - 7 * m - 1` when `n % 3 = 2`,
where `m = n / 3`. -/
theorem rookPartCount_three_eq_of_nine_lt {n : ℕ} (hn : 9 < n) :
    (rookPartCount 3 n : ℤ) =
      if n % 3 = 0 then (6 : ℤ) * ↑(n / 3) ^ 2 - 15 * ↑(n / 3) + 7
      else if n % 3 = 1 then (6 : ℤ) * ↑(n / 3) ^ 2 - 11 * ↑(n / 3) + 2
      else (6 : ℤ) * ↑(n / 3) ^ 2 - 7 * ↑(n / 3) - 1 := by
  have hc := congrArg (PowerSeries.coeff n) rookPartSeries_three_rat_eq
  rw [coeff_rookPartSeries_of_one_le ℚ (by decide) n, map_add,
    coeff_polyPart3_eq_zero_of_nine_lt hn, zero_add] at hc
  have hmod_poly : ((2 + PowerSeries.X) * (1 - PowerSeries.X) : ℚ⟦X⟧) =
      PowerSeries.C 2 - PowerSeries.X - PowerSeries.X ^ 2 := by
    have h : ((2 + PowerSeries.X) * (1 - PowerSeries.X) : ℚ⟦X⟧) =
        2 - PowerSeries.X - PowerSeries.X ^ 2 := by ring
    rwa [← map_ofNat PowerSeries.C 2]
  have hmod_coeff :
      (((2 + PowerSeries.X) * (1 - PowerSeries.X) * mod3Series : ℚ⟦X⟧).coeff n) =
        if n % 3 = 0 then (2 : ℚ) else if n % 3 = 1 then -1 else -1 := by
    have hX : (PowerSeries.X * mod3Series).coeff n = mod3Series.coeff (n - 1) := by
      rw [← pow_one (PowerSeries.X : ℚ⟦X⟧), PowerSeries.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ by omega)]
    have hX2 : (PowerSeries.X ^ 2 * mod3Series).coeff n = mod3Series.coeff (n - 2) := by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ by omega)]
    rw [hmod_poly, sub_mul, sub_mul, map_sub, map_sub, PowerSeries.coeff_C_mul, hX, hX2,
      coeff_mod3Series, coeff_mod3Series, coeff_mod3Series]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr
    · have hr1 : (n - 1) % 3 = 2 := by omega
      have hr2 : (n - 2) % 3 = 1 := by omega
      simp [hr, hr1, hr2]
    · have hr1 : (n - 1) % 3 = 0 := by omega
      have hr2 : (n - 2) % 3 = 2 := by omega
      simp [hr, hr1, hr2]
    · have hr1 : (n - 1) % 3 = 1 := by omega
      have hr2 : (n - 2) % 3 = 0 := by omega
      simp [hr, hr1, hr2]
  have hrat : ratPart3.coeff n =
      (4 / 3 : ℚ) * (((n : ℚ) + 1) * ((n : ℚ) + 2) / 2) - 7 * ((n : ℚ) + 1) + 110 / 9 +
        (2 / 9 : ℚ) * (if n % 3 = 0 then (2 : ℚ) else if n % 3 = 1 then -1 else -1) := by
    dsimp only [ratPart3]
    rw [show (7 : ℚ⟦X⟧) = PowerSeries.C 7 from (map_ofNat PowerSeries.C 7).symm]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_invOneSub_three,
      coeff_invOneSub_two, coeff_invOneSub_one, mul_one, hmod_coeff]
  rw [hrat] at hc
  obtain ⟨m, r, hdiv, hr3⟩ : ∃ m r, n = 3 * m + r ∧ r < 3 :=
    ⟨n / 3, n % 3, (Nat.div_add_mod n 3).symm, Nat.mod_lt n (by decide)⟩
  have hm : n / 3 = m := by omega
  have hr : n % 3 = r := by omega
  have hn_eq : (n : ℚ) = 3 * (m : ℚ) + (r : ℚ) := by exact_mod_cast hdiv
  rw [hm, hr]
  have hq : ((rookPartCount 3 n : ℤ) : ℚ) =
      ((if r = 0 then (6 : ℤ) * (m : ℤ) ^ 2 - 15 * (m : ℤ) + 7
        else if r = 1 then (6 : ℤ) * (m : ℤ) ^ 2 - 11 * (m : ℤ) + 2
        else (6 : ℤ) * (m : ℤ) ^ 2 - 7 * (m : ℤ) - 1 : ℤ) : ℚ) := by
    rw [Int.cast_natCast, hc, hr, hn_eq]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    · simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide]
      norm_num; ring
  exact Int.cast_injective hq

/-- Exact quadratic quasipolynomial formula for `rookPartCount 3 n` when `9 < n`, `a ≤ 2`, and
`n = 3 * m + a`: `(rookPartCount 3 n : ℤ)` equals `6 * m ^ 2 - 15 * m + 7` (`a = 0`),
`6 * m ^ 2 - 11 * m + 2` (`a = 1`), or `6 * m ^ 2 - 7 * m - 1` (`a = 2`). -/
theorem rookPartCount_three_eq {n m a : ℕ} (hn : 9 < n) (ha : a ≤ 2) (hdiv : n = 3 * m + a) :
    (rookPartCount 3 n : ℤ) =
      if a = 0 then (6 : ℤ) * (m : ℤ) ^ 2 - 15 * (m : ℤ) + 7
      else if a = 1 then (6 : ℤ) * (m : ℤ) ^ 2 - 11 * (m : ℤ) + 2
      else (6 : ℤ) * (m : ℤ) ^ 2 - 7 * (m : ℤ) - 1 := by
  have hm : n / 3 = m := by omega
  have hr : n % 3 = a := by omega
  rw [rookPartCount_three_eq_of_nine_lt hn, hm, hr]

/-- Periodicity of `rookPartCount 3 n` modulo `p`: for `9 < n` and `2 ≤ p`,
`rookPartCount 3 (n + 3 * p) ≡ rookPartCount 3 n [MOD p]`. -/
theorem rookPartCount_three_modEq_add_three_mul {n p : ℕ} (hn : 9 < n) (_hp : 2 ≤ p) :
    rookPartCount 3 (n + 3 * p) ≡ rookPartCount 3 n [MOD p] := by
  obtain ⟨m, r, hdiv, hr3⟩ : ∃ m r, n = 3 * m + r ∧ r < 3 :=
    ⟨n / 3, n % 3, (Nat.div_add_mod n 3).symm, Nat.mod_lt n (by decide)⟩
  have hm : n / 3 = m := by omega
  have hr : n % 3 = r := by omega
  have hm' : (n + 3 * p) / 3 = m + p := by omega
  have hr' : (n + 3 * p) % 3 = r := by omega
  rw [← Int.natCast_modEq_iff, rookPartCount_three_eq_of_nine_lt (by omega : 9 < n + 3 * p),
    rookPartCount_three_eq_of_nine_lt hn, hm, hr, hm', hr', Nat.cast_add, Int.modEq_iff_dvd]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · simp only [↓reduceIte]; refine ⟨-(12 * (m : ℤ) + 6 * (p : ℤ) - 15), ?_⟩; ring
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    refine ⟨-(12 * (m : ℤ) + 6 * (p : ℤ) - 11), ?_⟩; ring
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    refine ⟨-(12 * (m : ℤ) + 6 * (p : ℤ) - 7), ?_⟩; ring

/-! ### Section 4: Asymptotic growth of $R_3(n)$ (`Corollary \ref{CorR3G}`) -/

private lemma abs_rookPartCount_three_sub_le {n : ℕ} (hn : 9 < n) :
    |(rookPartCount 3 n : ℝ) - (2 / 3 : ℝ) * (n : ℝ) ^ 2| ≤ 6 * (n : ℝ) := by
  have h3 := rookPartCount_three_eq_of_nine_lt hn
  have hcast : (rookPartCount 3 n : ℝ) = ((rookPartCount 3 n : ℤ) : ℝ) := by norm_cast
  obtain ⟨m, r, hdiv, hr3⟩ : ∃ m r, n = 3 * m + r ∧ r < 3 :=
    ⟨n / 3, n % 3, (Nat.div_add_mod n 3).symm, Nat.mod_lt n (by decide)⟩
  have hm : n / 3 = m := by omega
  have hr : n % 3 = r := by omega
  have hn_eq : (n : ℝ) = 3 * (m : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
  rw [hcast, h3, hm, hr]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
  · simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide]
    rw [hn_eq]; push_cast; rw [abs_le]; constructor <;> nlinarith

/-- Asymptotic ratio limit for `rookPartCount 3 n`:
`R_3(n) / ((2 / 3) * n ^ 2) → 1` as `n → ∞`. -/
theorem rookPartCount_three_tendsto_div :
    Filter.Tendsto
      (fun n : ℕ ↦ (rookPartCount 3 n : ℝ) / ((2 / 3 : ℝ) * (n : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨10, fun n hn ↦ ?_⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (9 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden : (0 : ℝ) < (2 / 3 : ℝ) * (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, show (rookPartCount 3 n : ℝ) / ((2 / 3 : ℝ) * (n : ℝ) ^ 2) - 1 =
      ((rookPartCount 3 n : ℝ) - (2 / 3 : ℝ) * (n : ℝ) ^ 2) / ((2 / 3 : ℝ) * (n : ℝ) ^ 2)
      from by field_simp,
    abs_div, abs_of_pos hden, div_le_div_iff₀ hden hn0]
  have herr := abs_rookPartCount_three_sub_le (by omega : 9 < n)
  nlinarith

/-- Asymptotic equivalence for `rookPartCount 3 n`:
`R_3(n) ~ (2 / 3) * n ^ 2` as `n → ∞`. -/
theorem rookPartCount_three_isEquivalent :
    (fun n : ℕ ↦ (rookPartCount 3 n : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ (2 / 3 : ℝ) * (n : ℝ) ^ 2 :=
  Asymptotics.isEquivalent_of_tendsto_one rookPartCount_three_tendsto_div

/-! ### Section 4: Exact formula and periodicity for $R_4(n)$ (`Theorem \ref{R4thmexk}`) -/

/-- Exact cubic quasipolynomial branch formula for `rookPartCount 4 (12 * m + a)`
with `0 ≤ a ≤ 11`. -/
def exactR4Formula (m : ℤ) (a : ℕ) : ℤ :=
  match a with
  | 0 => 192 * m ^ 3 - 264 * m ^ 2 + 87 * m - 3
  | 1 => 192 * m ^ 3 - 216 * m ^ 2 + 44 * m + 5
  | 2 => 192 * m ^ 3 - 168 * m ^ 2 + 15 * m + 5
  | 3 => 192 * m ^ 3 - 120 * m ^ 2 - 12 * m + 7
  | 4 => 192 * m ^ 3 - 72 * m ^ 2 - 25 * m + 4
  | 5 => 192 * m ^ 3 - 24 * m ^ 2 - 36 * m + 3
  | 6 => 192 * m ^ 3 + 24 * m ^ 2 - 33 * m - 2
  | 7 => 192 * m ^ 3 + 72 * m ^ 2 - 28 * m - 3
  | 8 => 192 * m ^ 3 + 120 * m ^ 2 - 9 * m - 5
  | 9 => 192 * m ^ 3 + 168 * m ^ 2 + 12 * m - 5
  | 10 => 192 * m ^ 3 + 216 * m ^ 2 + 47 * m - 3
  | 11 => 192 * m ^ 3 + 264 * m ^ 2 + 84 * m + 3
  | _ => 0

/-- Definitional unfolding of `exactR4Formula`. -/
theorem exactR4Formula_def :
    exactR4Formula = fun m a ↦
      match a with
      | 0 => 192 * m ^ 3 - 264 * m ^ 2 + 87 * m - 3
      | 1 => 192 * m ^ 3 - 216 * m ^ 2 + 44 * m + 5
      | 2 => 192 * m ^ 3 - 168 * m ^ 2 + 15 * m + 5
      | 3 => 192 * m ^ 3 - 120 * m ^ 2 - 12 * m + 7
      | 4 => 192 * m ^ 3 - 72 * m ^ 2 - 25 * m + 4
      | 5 => 192 * m ^ 3 - 24 * m ^ 2 - 36 * m + 3
      | 6 => 192 * m ^ 3 + 24 * m ^ 2 - 33 * m - 2
      | 7 => 192 * m ^ 3 + 72 * m ^ 2 - 28 * m - 3
      | 8 => 192 * m ^ 3 + 120 * m ^ 2 - 9 * m - 5
      | 9 => 192 * m ^ 3 + 168 * m ^ 2 + 12 * m - 5
      | 10 => 192 * m ^ 3 + 216 * m ^ 2 + 47 * m - 3
      | 11 => 192 * m ^ 3 + 264 * m ^ 2 + 84 * m + 3
      | _ => 0 := by
  rfl

@[simp] theorem exactR4Formula_zero (m : ℤ) :
    exactR4Formula m 0 = 192 * m ^ 3 - 264 * m ^ 2 + 87 * m - 3 := by rfl

@[simp] theorem exactR4Formula_one (m : ℤ) :
    exactR4Formula m 1 = 192 * m ^ 3 - 216 * m ^ 2 + 44 * m + 5 := by rfl

@[simp] theorem exactR4Formula_two (m : ℤ) :
    exactR4Formula m 2 = 192 * m ^ 3 - 168 * m ^ 2 + 15 * m + 5 := by rfl

@[simp] theorem exactR4Formula_three (m : ℤ) :
    exactR4Formula m 3 = 192 * m ^ 3 - 120 * m ^ 2 - 12 * m + 7 := by rfl

@[simp] theorem exactR4Formula_four (m : ℤ) :
    exactR4Formula m 4 = 192 * m ^ 3 - 72 * m ^ 2 - 25 * m + 4 := by rfl

@[simp] theorem exactR4Formula_five (m : ℤ) :
    exactR4Formula m 5 = 192 * m ^ 3 - 24 * m ^ 2 - 36 * m + 3 := by rfl

@[simp] theorem exactR4Formula_six (m : ℤ) :
    exactR4Formula m 6 = 192 * m ^ 3 + 24 * m ^ 2 - 33 * m - 2 := by rfl

@[simp] theorem exactR4Formula_seven (m : ℤ) :
    exactR4Formula m 7 = 192 * m ^ 3 + 72 * m ^ 2 - 28 * m - 3 := by rfl

@[simp] theorem exactR4Formula_eight (m : ℤ) :
    exactR4Formula m 8 = 192 * m ^ 3 + 120 * m ^ 2 - 9 * m - 5 := by rfl

@[simp] theorem exactR4Formula_nine (m : ℤ) :
    exactR4Formula m 9 = 192 * m ^ 3 + 168 * m ^ 2 + 12 * m - 5 := by rfl

@[simp] theorem exactR4Formula_ten (m : ℤ) :
    exactR4Formula m 10 = 192 * m ^ 3 + 216 * m ^ 2 + 47 * m - 3 := by rfl

@[simp] theorem exactR4Formula_eleven (m : ℤ) :
    exactR4Formula m 11 = 192 * m ^ 3 + 264 * m ^ 2 + 84 * m + 3 := by rfl

private lemma cubic_modEq_add (c3 c2 c1 c0 m p : ℤ) :
    c3 * (m + p) ^ 3 + c2 * (m + p) ^ 2 + c1 * (m + p) + c0 ≡
      c3 * m ^ 3 + c2 * m ^ 2 + c1 * m + c0 [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(c3 * (3 * m ^ 2 + 3 * m * p + p ^ 2) + c2 * (2 * m + p) + c1), ?_⟩
  ring

/-- Polynomial shift congruence for `exactR4Formula` modulo `p`. -/
theorem exactR4Formula_modEq_add (m p : ℤ) (a : ℕ) :
    exactR4Formula (m + p) a ≡ exactR4Formula m a [ZMOD p] := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
      a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ 12 ≤ a) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ha12
  · simp only [exactR4Formula_zero]
    convert cubic_modEq_add 192 (-264) 87 (-3) m p using 2 <;> ring
  · simp only [exactR4Formula_one]
    convert cubic_modEq_add 192 (-216) 44 5 m p using 2 <;> ring
  · simp only [exactR4Formula_two]
    convert cubic_modEq_add 192 (-168) 15 5 m p using 2 <;> ring
  · simp only [exactR4Formula_three]
    convert cubic_modEq_add 192 (-120) (-12) 7 m p using 2 <;> ring
  · simp only [exactR4Formula_four]
    convert cubic_modEq_add 192 (-72) (-25) 4 m p using 2 <;> ring
  · simp only [exactR4Formula_five]
    convert cubic_modEq_add 192 (-24) (-36) 3 m p using 2 <;> ring
  · simp only [exactR4Formula_six]
    convert cubic_modEq_add 192 24 (-33) (-2) m p using 2 <;> ring
  · simp only [exactR4Formula_seven]
    convert cubic_modEq_add 192 72 (-28) (-3) m p using 2 <;> ring
  · simp only [exactR4Formula_eight]
    convert cubic_modEq_add 192 120 (-9) (-5) m p using 2 <;> ring
  · simp only [exactR4Formula_nine]
    convert cubic_modEq_add 192 168 12 (-5) m p using 2 <;> ring
  · simp only [exactR4Formula_ten]
    convert cubic_modEq_add 192 216 47 (-3) m p using 2 <;> ring
  · simp only [exactR4Formula_eleven]
    convert cubic_modEq_add 192 264 84 3 m p using 2
  · rw [exactR4Formula_def]
    rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> try omega
    rfl

private noncomputable def polyPart4 : ℚ⟦X⟧ :=
  3 - 5 * PowerSeries.X - 5 * PowerSeries.X ^ 2 - 7 * PowerSeries.X ^ 3 -
    4 * PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 6 +
    3 * PowerSeries.X ^ 7 + 5 * PowerSeries.X ^ 8 + 5 * PowerSeries.X ^ 9 +
    4 * PowerSeries.X ^ 10 + 2 * PowerSeries.X ^ 11 - PowerSeries.X ^ 13 -
    2 * PowerSeries.X ^ 14 - PowerSeries.X ^ 15 - PowerSeries.X ^ 16

private noncomputable def ratPart4 : ℚ⟦X⟧ :=
  PowerSeries.C (-193 / 18 : ℚ) * invOneSub 1 +
    PowerSeries.C (965 / 72 : ℚ) * invOneSub 2 - 5 * invOneSub 3 +
    PowerSeries.C (2 / 3 : ℚ) * invOneSub 4 -
    PowerSeries.C (3 / 2 : ℚ) * altSeries +
    PowerSeries.C (1 / 8 : ℚ) * altSeries2 +
    PowerSeries.C (1 / 4 : ℚ) * altEvenSeries -
    PowerSeries.C (2 / 9 : ℚ) * ((1 - PowerSeries.X ^ 2) * mod3Series)

private noncomputable def denom4 : ℚ⟦X⟧ :=
  (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
    (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4)

private noncomputable def num4 : ℚ⟦X⟧ :=
  PowerSeries.X ^ 10 * (1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
    7 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 -
    5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 9 +
    PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 12 + 2 * PowerSeries.X ^ 13 -
    PowerSeries.X ^ 16)

private noncomputable def ratNum4 : ℚ⟦X⟧ :=
  -772 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
    965 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
    48 * ((1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
      (1 + PowerSeries.X + PowerSeries.X ^ 2)) -
    108 * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
    9 * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X ^ 2) *
      (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
    18 * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X + PowerSeries.X ^ 2)) -
    16 * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ 2 *
      (1 - PowerSeries.X ^ 4))

private lemma coeff_polyPart4_eq_zero_of_sixteen_lt {n : ℕ} (hn : 16 < n) :
    polyPart4.coeff n = 0 := by
  dsimp only [polyPart4]
  have h2 : (2 : ℚ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  have h3 : (3 : ℚ⟦X⟧) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
  have h4 : (4 : ℚ⟦X⟧) = PowerSeries.C 4 := (map_ofNat PowerSeries.C 4).symm
  have h5 : (5 : ℚ⟦X⟧) = PowerSeries.C 5 := (map_ofNat PowerSeries.C 5).symm
  have h7 : (7 : ℚ⟦X⟧) = PowerSeries.C 7 := (map_ofNat PowerSeries.C 7).symm
  rw [h2, h3, h4, h5, h7]
  simp only [map_add, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
    show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
    show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega,
    show n ≠ 13 by omega, show n ≠ 14 by omega, show n ≠ 15 by omega, show n ≠ 16 by omega]

private lemma poly_id4 {R : Type*} [CommRing R] (x : R) :
    ((3 - 5 * x - 5 * x ^ 2 - 7 * x ^ 3 - 4 * x ^ 4 - 3 * x ^ 5 + 2 * x ^ 6 +
        3 * x ^ 7 + 5 * x ^ 8 + 5 * x ^ 9 + 4 * x ^ 10 + 2 * x ^ 11 - x ^ 13 -
        2 * x ^ 14 - x ^ 15 - x ^ 16) *
        ((1 - x) * (1 - x ^ 2) * (1 - x ^ 3) * (1 - x ^ 4)) -
      5 * ((1 - x) * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2)) -
      x ^ 10 * (1 + 4 * x + 6 * x ^ 2 + 7 * x ^ 3 + 6 * x ^ 4 + 2 * x ^ 5 -
        5 * x ^ 7 - 5 * x ^ 8 - 5 * x ^ 9 + x ^ 11 + 3 * x ^ 12 + 2 * x ^ 13 - x ^ 16)) * 72 +
    (-772 * ((1 - x) ^ 3 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2)) +
      965 * ((1 - x) ^ 2 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2)) +
      48 * ((1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2)) -
      108 * ((1 - x) ^ 4 * (1 + x) * (1 + x ^ 2) * (1 + x + x ^ 2)) +
      9 * ((1 - x) ^ 4 * (1 + x ^ 2) * (1 + x + x ^ 2)) +
      18 * ((1 - x) ^ 4 * (1 + x) ^ 2 * (1 + x + x ^ 2)) -
      16 * ((1 - x) * (1 - x ^ 2) ^ 2 * (1 - x ^ 4))) = 0 := by
  ring

private lemma rookPartSeries_four_rat_eq :
    rookPartSeries ℚ 4 = polyPart4 + ratPart4 := by
  have hS : rookPartSeries ℚ 4 * denom4 = num4 := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) rookPartSeries_four_mul_denom
    dsimp only [denom4, num4]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_rookPartSeries] at hm
    exact hm
  let invD4 : ℚ⟦X⟧ := invOneSub 3 * altSeries2 * altEvenSeries * mod3Series
  have hD4_fac : denom4 = (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) := by
    dsimp only [denom4]; ring
  have hD4_inv : denom4 * invD4 = 1 := by
    calc denom4 * invD4
        = ((1 - PowerSeries.X) ^ 3 * invOneSub 3) * ((1 + PowerSeries.X) ^ 2 * altSeries2) *
            ((1 + PowerSeries.X ^ 2) * altEvenSeries) *
            ((1 - PowerSeries.X ^ 3) * mod3Series) := by
          rw [hD4_fac]; dsimp only [invD4]; ring
      _ = 1 := by
          rw [one_sub_X_pow_mul_invOneSub 3, one_add_X_sq_mul_altSeries2,
            one_add_X_sq_mul_altEvenSeries, one_sub_X_cube_mul_mod3Series, mul_one, mul_one,
            mul_one]
  let c72 : ℚ⟦X⟧ := PowerSeries.C (1 / 72 : ℚ)
  have hc72 : (72 : ℚ⟦X⟧) * c72 = 1 := by
    rw [← map_ofNat PowerSeries.C 72]; simp only [c72, ← map_mul]; norm_num
  have h193 : PowerSeries.C (-193 / 18 : ℚ) = -772 * c72 := by
    rw [← map_ofNat PowerSeries.C 772]; simp only [c72, ← map_neg, ← map_mul]; norm_num
  have h965 : PowerSeries.C (965 / 72 : ℚ) = 965 * c72 := by
    rw [← map_ofNat PowerSeries.C 965]; simp only [c72, ← map_mul]; norm_num
  have h23 : PowerSeries.C (2 / 3 : ℚ) = 48 * c72 := by
    rw [← map_ofNat PowerSeries.C 48]; simp only [c72, ← map_mul]; norm_num
  have h32 : PowerSeries.C (3 / 2 : ℚ) = 108 * c72 := by
    rw [← map_ofNat PowerSeries.C 108]; simp only [c72, ← map_mul]; norm_num
  have h18 : PowerSeries.C (1 / 8 : ℚ) = 9 * c72 := by
    rw [← map_ofNat PowerSeries.C 9]; simp only [c72, ← map_mul]; norm_num
  have h14 : PowerSeries.C (1 / 4 : ℚ) = 18 * c72 := by
    rw [← map_ofNat PowerSeries.C 18]; simp only [c72, ← map_mul]; norm_num
  have h29 : PowerSeries.C (2 / 9 : ℚ) = 16 * c72 := by
    rw [← map_ofNat PowerSeries.C 16]; simp only [c72, ← map_mul]; norm_num
  have hD4_alt : denom4 = (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    dsimp only [denom4]; ring
  have hinv1 : invOneSub 1 * denom4 = (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    calc invOneSub 1 * denom4
        = ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
            ((1 - PowerSeries.X) * invOneSub 1) := by rw [hD4_alt]; ring
      _ = _ := by
          rw [← pow_one (1 - PowerSeries.X), one_sub_X_pow_mul_invOneSub 1, mul_one]
  have hinv2 : invOneSub 2 * denom4 = (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    calc invOneSub 2 * denom4
        = ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
            ((1 - PowerSeries.X) ^ 2 * invOneSub 2) := by rw [hD4_alt]; ring
      _ = _ := by rw [one_sub_X_pow_mul_invOneSub 2, mul_one]
  have hinv3 : invOneSub 3 * denom4 = (1 - PowerSeries.X) * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    calc invOneSub 3 * denom4
        = ((1 - PowerSeries.X) * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
            ((1 - PowerSeries.X) ^ 3 * invOneSub 3) := by rw [hD4_alt]; ring
      _ = _ := by rw [one_sub_X_pow_mul_invOneSub 3, mul_one]
  have hinv4 : invOneSub 4 * denom4 = (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    calc invOneSub 4 * denom4
        = ((1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
            ((1 - PowerSeries.X) ^ 4 * invOneSub 4) := by rw [hD4_alt]; ring
      _ = _ := by rw [one_sub_X_pow_mul_invOneSub 4, mul_one]
  have halt1 : altSeries * denom4 = (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    calc altSeries * denom4
        = ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
            ((1 + PowerSeries.X) * altSeries) := by rw [hD4_alt]; ring
      _ = _ := by rw [one_add_X_mul_altSeries, mul_one]
  have halt2 : altSeries2 * denom4 = (1 - PowerSeries.X) ^ 4 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    calc altSeries2 * denom4
        = ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X ^ 2) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
            ((1 + PowerSeries.X) ^ 2 * altSeries2) := by rw [hD4_alt]; ring
      _ = _ := by rw [one_add_X_sq_mul_altSeries2, mul_one]
  have halte : altEvenSeries * denom4 = (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    calc altEvenSeries * denom4
        = ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
            ((1 + PowerSeries.X ^ 2) * altEvenSeries) := by rw [hD4_alt]; ring
      _ = _ := by rw [one_add_X_sq_mul_altEvenSeries, mul_one]
  have hmod3 : ((1 - PowerSeries.X ^ 2) * mod3Series) * denom4 =
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ 2 * (1 - PowerSeries.X ^ 4) := by
    calc ((1 - PowerSeries.X ^ 2) * mod3Series) * denom4
        = ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ 2 * (1 - PowerSeries.X ^ 4)) *
            ((1 - PowerSeries.X ^ 3) * mod3Series) := by dsimp only [denom4]; ring
      _ = _ := by rw [one_sub_X_cube_mul_mod3Series, mul_one]
  let rem5 : ℚ⟦X⟧ := 5 * ((1 - PowerSeries.X) * (1 + PowerSeries.X) ^ 2 *
    (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2))
  have hR4 : ratPart4 * denom4 = ratNum4 * c72 - rem5 := by
    dsimp only [ratPart4]
    rw [h193, h965, h23, h32, h18, h14, h29]
    calc (-772 * c72 * invOneSub 1 + 965 * c72 * invOneSub 2 - 5 * invOneSub 3 +
            48 * c72 * invOneSub 4 - 108 * c72 * altSeries + 9 * c72 * altSeries2 +
            18 * c72 * altEvenSeries -
            16 * c72 * ((1 - PowerSeries.X ^ 2) * mod3Series)) * denom4
        = -772 * c72 * (invOneSub 1 * denom4) + 965 * c72 * (invOneSub 2 * denom4) -
            5 * (invOneSub 3 * denom4) + 48 * c72 * (invOneSub 4 * denom4) -
            108 * c72 * (altSeries * denom4) + 9 * c72 * (altSeries2 * denom4) +
            18 * c72 * (altEvenSeries * denom4) -
            16 * c72 * (((1 - PowerSeries.X ^ 2) * mod3Series) * denom4) := by ring
      _ = ratNum4 * c72 - rem5 := by
          rw [hinv1, hinv2, hinv3, hinv4, halt1, halt2, halte, hmod3]
          dsimp only [ratNum4, rem5]; ring
  have hAB : (polyPart4 * denom4 - rem5 - num4) * 72 + ratNum4 = 0 :=
    poly_id4 PowerSeries.X
  have hRHS : (polyPart4 + ratPart4) * denom4 = num4 := by
    calc (polyPart4 + ratPart4) * denom4
        = (polyPart4 * denom4 - rem5 - num4) + ratNum4 * c72 + num4 := by
          rw [add_mul, hR4]; ring
      _ = (polyPart4 * denom4 - rem5 - num4) * (72 * c72) + ratNum4 * c72 + num4 := by
          rw [hc72, mul_one]
      _ = ((polyPart4 * denom4 - rem5 - num4) * 72 + ratNum4) * c72 + num4 := by ring
      _ = num4 := by rw [hAB, zero_mul, zero_add]
  calc rookPartSeries ℚ 4
      = (rookPartSeries ℚ 4 * denom4) * invD4 := by rw [mul_assoc, hD4_inv, mul_one]
    _ = ((polyPart4 + ratPart4) * denom4) * invD4 := by rw [hS, hRHS]
    _ = polyPart4 + ratPart4 := by rw [mul_assoc, hD4_inv, mul_one]

/-- Exact cubic quasipolynomial formula for `rookPartCount 4 n` when `16 < n`:
`(rookPartCount 4 n : ℤ) = exactR4Formula (↑(n / 12) : ℤ) (n % 12)`. -/
theorem rookPartCount_four_eq_of_sixteen_lt {n : ℕ} (hn : 16 < n) :
    (rookPartCount 4 n : ℤ) = exactR4Formula (↑(n / 12) : ℤ) (n % 12) := by
  have hc := congrArg (PowerSeries.coeff n) rookPartSeries_four_rat_eq
  rw [coeff_rookPartSeries_of_one_le ℚ (by decide) n, map_add,
    coeff_polyPart4_eq_zero_of_sixteen_lt hn, zero_add] at hc
  have hmod_coeff :
      (((1 - PowerSeries.X ^ 2) * mod3Series : ℚ⟦X⟧).coeff n) =
        if n % 3 = 0 then 1 else if n % 3 = 2 then -1 else 0 := by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h ↦ by omega), coeff_mod3Series, coeff_mod3Series]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr
    · have hr2 : (n - 2) % 3 = 1 := by omega
      simp [hr, hr2]
    · have hr2 : (n - 2) % 3 = 2 := by omega
      simp [hr, hr2]
    · have hr2 : (n - 2) % 3 = 0 := by omega
      simp [hr, hr2]
  have hrat : ratPart4.coeff n =
      (-193 / 18 : ℚ) + (965 / 72 : ℚ) * ((n : ℚ) + 1) -
        5 * (((n : ℚ) + 1) * ((n : ℚ) + 2) / 2) +
        (2 / 3 : ℚ) * (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) / 6) -
        (3 / 2 : ℚ) * (-1 : ℚ) ^ n +
        (1 / 8 : ℚ) * ((-1 : ℚ) ^ n * ((n : ℚ) + 1)) +
        (1 / 4 : ℚ) * (if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) else 0) -
        (2 / 9 : ℚ) * (if n % 3 = 0 then 1 else if n % 3 = 2 then -1 else 0) := by
    dsimp only [ratPart4]
    rw [show (5 : ℚ⟦X⟧) = PowerSeries.C 5 from (map_ofNat PowerSeries.C 5).symm]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_invOneSub_one,
      coeff_invOneSub_two, coeff_invOneSub_three, coeff_invOneSub_four, coeff_altSeries,
      coeff_altSeries2, coeff_altEvenSeries, hmod_coeff, mul_one]
  rw [hrat] at hc
  obtain ⟨m, r, hdiv, hr12⟩ : ∃ m r, n = 12 * m + r ∧ r < 12 :=
    ⟨n / 12, n % 12, (Nat.div_add_mod n 12).symm, Nat.mod_lt n (by decide)⟩
  have hm : n / 12 = m := by omega
  have hr : n % 12 = r := by omega
  have h2 : n % 2 = r % 2 := by omega
  have h3 : n % 3 = r % 3 := by omega
  have hhalf : n / 2 = 6 * m + r / 2 := by omega
  have hneg1 : (-1 : ℚ) ^ n = (-1 : ℚ) ^ r := by
    conv_lhs => rw [hdiv]
    rw [pow_add, show 12 * m = 2 * (6 * m) by omega, pow_mul]
    norm_num
  have hneg1_half : (-1 : ℚ) ^ (n / 2) = (-1 : ℚ) ^ (r / 2) := by
    rw [hhalf, pow_add, show 6 * m = 2 * (3 * m) by omega, pow_mul]
    norm_num
  have hn_eq : (n : ℚ) = 12 * (m : ℚ) + (r : ℚ) := by exact_mod_cast hdiv
  rw [hm, hr]
  have hq : ((rookPartCount 4 n : ℤ) : ℚ) = ((exactR4Formula (m : ℤ) r : ℤ) : ℚ) := by
    rw [Int.cast_natCast, hc, hneg1, hneg1_half, h2, h3, hn_eq]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [exactR4Formula_zero, exactR4Formula_one, exactR4Formula_two,
        exactR4Formula_three, exactR4Formula_four, exactR4Formula_five, exactR4Formula_six,
        exactR4Formula_seven, exactR4Formula_eight, exactR4Formula_nine, exactR4Formula_ten,
        exactR4Formula_eleven]
      push_cast; norm_num; ring
  exact Int.cast_injective hq

/-- Exact cubic quasipolynomial formula for `rookPartCount 4 n` when `16 < n`, `a ≤ 11`, and
`n = 12 * m + a`: `(rookPartCount 4 n : ℤ) = exactR4Formula (m : ℤ) a`. -/
theorem rookPartCount_four_eq {n m a : ℕ} (hn : 16 < n) (ha : a ≤ 11) (hdiv : n = 12 * m + a) :
    (rookPartCount 4 n : ℤ) = exactR4Formula (m : ℤ) a := by
  have hm : n / 12 = m := by omega
  have hr : n % 12 = a := by omega
  rw [rookPartCount_four_eq_of_sixteen_lt hn, hm, hr]

/-- Periodicity of `rookPartCount 4 n` modulo `p`: for `16 < n` and `2 ≤ p`,
`rookPartCount 4 (n + 12 * p) ≡ rookPartCount 4 n [MOD p]`. -/
theorem rookPartCount_four_modEq_add_twelve_mul {n p : ℕ} (hn : 16 < n) (_hp : 2 ≤ p) :
    rookPartCount 4 (n + 12 * p) ≡ rookPartCount 4 n [MOD p] := by
  obtain ⟨m, r, hdiv, hr12⟩ : ∃ m r, n = 12 * m + r ∧ r < 12 :=
    ⟨n / 12, n % 12, (Nat.div_add_mod n 12).symm, Nat.mod_lt n (by decide)⟩
  have hm : n / 12 = m := by omega
  have hr : n % 12 = r := by omega
  have hm' : (n + 12 * p) / 12 = m + p := by omega
  have hr' : (n + 12 * p) % 12 = r := by omega
  rw [← Int.natCast_modEq_iff,
    rookPartCount_four_eq_of_sixteen_lt (by omega : 16 < n + 12 * p),
    rookPartCount_four_eq_of_sixteen_lt hn, hm, hr, hm', hr', Nat.cast_add]
  exact exactR4Formula_modEq_add (m : ℤ) (p : ℤ) r

/-! ### Section 4: Asymptotic growth of $R_4(n)$ (`Corollary \ref{CorR4G}`) -/

private lemma abs_exactR4Formula_sub_192_le {m a : ℕ} (ha : a ≤ 11) :
    |(exactR4Formula (m : ℤ) a : ℝ) - 192 * (m : ℝ) ^ 3| ≤
      300 * (m : ℝ) ^ 2 + 100 * (m : ℝ) + 10 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
      a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [exactR4Formula_zero, exactR4Formula_one, exactR4Formula_two, exactR4Formula_three,
      exactR4Formula_four, exactR4Formula_five, exactR4Formula_six, exactR4Formula_seven,
      exactR4Formula_eight, exactR4Formula_nine, exactR4Formula_ten, exactR4Formula_eleven]
    push_cast
    rw [abs_le]
    constructor <;> nlinarith

private lemma abs_rookPartCount_four_sub_le {n : ℕ} (hn : 16 < n) :
    |(rookPartCount 4 n : ℝ) - (1 / 9 : ℝ) * (n : ℝ) ^ 3| ≤ 12 * (n : ℝ) ^ 2 := by
  have h4 := rookPartCount_four_eq_of_sixteen_lt hn
  have hcast : (rookPartCount 4 n : ℝ) = ((rookPartCount 4 n : ℤ) : ℝ) := by norm_cast
  obtain ⟨m, a, hdiv, ha12⟩ : ∃ m a, n = 12 * m + a ∧ a < 12 :=
    ⟨n / 12, n % 12, (Nat.div_add_mod n 12).symm, Nat.mod_lt n (by decide)⟩
  have hm : n / 12 = m := by omega
  have ha : n % 12 = a := by omega
  rw [hcast, h4, hm, ha]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have ha_le : (a : ℝ) ≤ 11 := by exact_mod_cast (by omega : a ≤ 11)
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have ha2 : (a : ℝ) ^ 2 ≤ 121 := by nlinarith
  have ha3 : (a : ℝ) ^ 3 ≤ 1331 := by nlinarith
  have hdivR : (n : ℝ) = 12 * (m : ℝ) + (a : ℝ) := by exact_mod_cast hdiv
  have h1 := abs_exactR4Formula_sub_192_le (m := m) (a := a) (by omega)
  have h2 : |192 * (m : ℝ) ^ 3 - (1 / 9 : ℝ) * (n : ℝ) ^ 3| ≤
      600 * (m : ℝ) ^ 2 + 500 * (m : ℝ) + 200 := by
    rw [hdivR, abs_le]
    have hpow : (12 * (m : ℝ) + (a : ℝ)) ^ 3 =
        1728 * (m : ℝ) ^ 3 + 432 * (a : ℝ) * (m : ℝ) ^ 2 +
          36 * (a : ℝ) ^ 2 * (m : ℝ) + (a : ℝ) ^ 3 := by ring
    rw [hpow]
    have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have h432 : 432 * (a : ℝ) * (m : ℝ) ^ 2 ≤ 432 * 11 * (m : ℝ) ^ 2 := by nlinarith
    have h36 : 36 * (a : ℝ) ^ 2 * (m : ℝ) ≤ 36 * 121 * (m : ℝ) := by nlinarith
    constructor <;> nlinarith
  have htri : |(exactR4Formula (m : ℤ) a : ℝ) - (1 / 9 : ℝ) * (n : ℝ) ^ 3| ≤
      |(exactR4Formula (m : ℤ) a : ℝ) - 192 * (m : ℝ) ^ 3| +
        |192 * (m : ℝ) ^ 3 - (1 / 9 : ℝ) * (n : ℝ) ^ 3| :=
    abs_sub_le _ _ _
  have hm_le_m2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h1_le_m2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hmn2 : 144 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [hdivR]; nlinarith
  linarith

/-- Asymptotic ratio limit for `rookPartCount 4`:
`(rookPartCount 4 n : ℝ) / ((1 / 9 : ℝ) * (n : ℝ) ^ 3) → 1` as `n → ∞`. -/
theorem rookPartCount_four_tendsto_div :
    Filter.Tendsto
      (fun n : ℕ ↦ (rookPartCount 4 n : ℝ) / ((1 / 9 : ℝ) * (n : ℝ) ^ 3))
      Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨17, fun n hn ↦ ?_⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (108 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden : (0 : ℝ) < (1 / 9 : ℝ) * (n : ℝ) ^ 3 := by positivity
  rw [Real.norm_eq_abs, show (rookPartCount 4 n : ℝ) / ((1 / 9 : ℝ) * (n : ℝ) ^ 3) - 1 =
      ((rookPartCount 4 n : ℝ) - (1 / 9 : ℝ) * (n : ℝ) ^ 3) / ((1 / 9 : ℝ) * (n : ℝ) ^ 3)
      from by field_simp,
    abs_div, abs_of_pos hden, div_le_div_iff₀ hden hn0]
  have herr := abs_rookPartCount_four_sub_le (by omega : 16 < n)
  nlinarith

/-- Asymptotic equivalence for `rookPartCount 4`:
`(fun n ↦ (rookPartCount 4 n : ℝ)) ~[Filter.atTop] fun n ↦ (1 / 9 : ℝ) * (n : ℝ) ^ 3`. -/
theorem rookPartCount_four_isEquivalent :
    (fun n : ℕ ↦ (rookPartCount 4 n : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ (1 / 9 : ℝ) * (n : ℝ) ^ 3 :=
  Asymptotics.isEquivalent_of_tendsto_one rookPartCount_four_tendsto_div

/-! ### Section 5 (Item 6): Asymptotic conjecture and witnesses for `k ∈ {1, 2, 3, 4}` -/

/-- Asymptotic growth conjecture for fixed `k ≥ 1`: there exists `c > 0` such that
`(fun n ↦ (rookPartCount k n : ℝ)) ~[Filter.atTop] fun n ↦ c * (n : ℝ) ^ (k - 1)`. -/
def rookPartCountAsymptoticConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ c : ℝ, 0 < c ∧
      (fun n : ℕ ↦ (rookPartCount k n : ℝ)) ~[Filter.atTop]
        fun n : ℕ ↦ c * (n : ℝ) ^ (k - 1)

/-- Definitional characterization of `rookPartCountAsymptoticConjecture`. -/
theorem rookPartCountAsymptoticConjecture_def :
    rookPartCountAsymptoticConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∃ c : ℝ, 0 < c ∧
          (fun n : ℕ ↦ (rookPartCount k n : ℝ)) ~[Filter.atTop]
            fun n : ℕ ↦ c * (n : ℝ) ^ (k - 1) :=
  Iff.rfl

/-- Equivalence between `rookPartCountAsymptoticConjecture` and the limit-of-ratio formulation
`lim_{n → ∞} R_k(n) / (c * n ^ (k - 1)) = 1`. -/
theorem rookPartCountAsymptoticConjecture_iff_tendsto :
    rookPartCountAsymptoticConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∃ c : ℝ, 0 < c ∧
          Filter.Tendsto
            (fun n : ℕ ↦ (rookPartCount k n : ℝ) / (c * (n : ℝ) ^ (k - 1)))
            Filter.atTop (nhds 1) := by
  rw [rookPartCountAsymptoticConjecture_def]
  refine forall₂_congr fun k _ ↦ exists_congr fun c ↦ and_congr_right fun hc ↦ ?_
  have hnz : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ (k - 1) ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact Asymptotics.isEquivalent_iff_tendsto_one hnz

/-- Asymptotic ratio limit for `R_1(n)`: `R_1(n) / 2 → 1` as `n → ∞`. -/
theorem rookPartCount_one_tendsto_div :
    Filter.Tendsto (fun n : ℕ ↦ (rookPartCount 1 n : ℝ) / (2 : ℝ)) Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  dsimp only
  rw [rookPartCount_one_of_two_le hn]; norm_num

/-- Asymptotic witness for `k = 1` (`c = 2`): `R_1(n) ~ 2 * n ^ 0` as `n → ∞`. -/
theorem rookPartCount_one_isEquivalent :
    (fun n : ℕ ↦ (rookPartCount 1 n : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) ^ (1 - 1) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (rookPartCount_one_tendsto_div.congr fun _ ↦ by simp)

/-- Asymptotic ratio limit for `R_2(n)`: `R_2(n) / (2 * n) → 1` as `n → ∞`. -/
theorem rookPartCount_two_tendsto_div :
    Filter.Tendsto
      (fun n : ℕ ↦ (rookPartCount 2 n : ℝ) / ((2 : ℝ) * (n : ℝ)))
      Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨5, fun n hn ↦ ?_⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden : (0 : ℝ) < (2 : ℝ) * (n : ℝ) := by positivity
  have h2 := rookPartCount_two_eq (by omega : 4 < n)
  have herr : |(rookPartCount 2 n : ℝ) - (2 : ℝ) * (n : ℝ)| ≤ 5 := by
    rw [h2]; split_ifs
    · have hle : 4 ≤ 2 * n := by omega
      rw [Nat.cast_sub hle]; push_cast; rw [abs_le]; constructor <;> linarith
    · have hle : 5 ≤ 2 * n := by omega
      rw [Nat.cast_sub hle]; push_cast; rw [abs_le]; constructor <;> linarith
  rw [Real.norm_eq_abs, show (rookPartCount 2 n : ℝ) / ((2 : ℝ) * (n : ℝ)) - 1 =
      ((rookPartCount 2 n : ℝ) - (2 : ℝ) * (n : ℝ)) / ((2 : ℝ) * (n : ℝ)) from by field_simp,
    abs_div, abs_of_pos hden, div_le_div_iff₀ hden hn0]
  nlinarith

/-- Asymptotic witness for `k = 2` (`c = 2`): `R_2(n) ~ 2 * n ^ 1` as `n → ∞`. -/
theorem rookPartCount_two_isEquivalent :
    (fun n : ℕ ↦ (rookPartCount 2 n : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) ^ (2 - 1) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (rookPartCount_two_tendsto_div.congr fun _ ↦ by simp)

/-- `rookPartCountAsymptoticConjecture` holds for `1 ≤ k ≤ 4` (`c = 2, 2, 2 / 3, 1 / 9`). -/
theorem rookPartCountAsymptotic_witness_of_le_four {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∃ c : ℝ, 0 < c ∧
      (fun n : ℕ ↦ (rookPartCount k n : ℝ)) ~[Filter.atTop]
        fun n : ℕ ↦ c * (n : ℝ) ^ (k - 1) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
  · exact ⟨2, by norm_num, rookPartCount_one_isEquivalent⟩
  · exact ⟨2, by norm_num, rookPartCount_two_isEquivalent⟩
  · exact ⟨2 / 3, by norm_num, by simpa using rookPartCount_three_isEquivalent⟩
  · exact ⟨1 / 9, by norm_num, by simpa using rookPartCount_four_isEquivalent⟩

end Papers.arxiv_2507_20260
