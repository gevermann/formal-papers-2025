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

public import Papers.arxiv_2507_20260.GeneratingFiveSeries
public import Papers.arxiv_2507_20260.GeneratingFiveOverlaps

/-!
# Generating Function of $R_5(n)$ (`Theorem F5T`, `\eqref{ScrF5GF}`)

This module combines the individual Durfee-triangle-5 family generating series from
`GeneratingFiveSeries` and self-conjugate overlap series from `GeneratingFiveOverlaps` to
establish the generating function of $R_5(n)$ in N. Guru Sharan, "Rook decomposition of the
Partition function" (`arXiv:2507.20260v1`):

1. **Cleared-denominator identity**: `rookPartSeries_five_mul_denom` in `ℤ⟦X⟧`.
2. **Vanishing and analytic evaluation**: `rookPartCount_five_lt_fifteen`, absolute summability
   (`summable_rookPartCount_five_mul_pow`, `summable_rookPartCount_five_succ_mul_pow`), and
   rational evaluation on `‖q‖ < 1` over any complete normed field `𝕜`
   (`tsum_rookPartCount_five_nat_eq`, `tsum_rookPartCount_five_eq`).
3. **Table 1 sanity values**: exact evaluations `rookPartCount 5 n` for `15 ≤ n ≤ 20`.

All declarations are proved from standard Lean axioms.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 2 (`Table \ref{table R}`, L188): `rookPartCount_five_fifteen` through
  `rookPartCount_five_twenty` (`R_5(15) = 1`, `R_5(16) = 6`, `R_5(17) = 17`, `R_5(18) = 37`,
  `R_5(19) = 70`, `R_5(20) = 118`).
- Section 3 (`Theorem \ref{F5T}`, `\eqref{ScrF5GF}`, L712–986): `rookPartSeries_five_mul_denom`,
  `rookPartCount_five_lt_fifteen`, `summable_rookPartCount_five_mul_pow`,
  `summable_rookPartCount_five_succ_mul_pow`, `tsum_rookPartCount_five_nat_eq`, and
  `tsum_rookPartCount_five_eq`.

## Formalization notes

On L721 of `rook_paper_int_seq.tex` (proof of Theorem `\ref{F5T}`), the prose prints `"size 4"`
where Durfee triangle size `5` is intended.
-/

public section

namespace Papers.arxiv_2507_20260

open scoped Finset

/-! ### Formal rational identity in `ℤ⟦X⟧` -/

/-- Cleared-denominator formal generating series identity for $R_5(n)$ in `ℤ⟦X⟧`. -/
theorem rookPartSeries_five_mul_denom :
    rookPartSeries ℤ 5 *
        ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 5)) =
      PowerSeries.X ^ 15 *
        (1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
          8 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4 +
          4 * PowerSeries.X ^ 5 + 4 * PowerSeries.X ^ 6 -
          5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 -
          10 * PowerSeries.X ^ 9 - 7 * PowerSeries.X ^ 10 -
          5 * PowerSeries.X ^ 11 + 4 * PowerSeries.X ^ 13 +
          6 * PowerSeries.X ^ 14 + 7 * PowerSeries.X ^ 15 +
          2 * PowerSeries.X ^ 17 - 4 * PowerSeries.X ^ 18 -
          PowerSeries.X ^ 19 - PowerSeries.X ^ 20 -
          PowerSeries.X ^ 21 + PowerSeries.X ^ 22 -
          PowerSeries.X ^ 23 + PowerSeries.X ^ 24) := by
  have hcongr :
      ydSeries (fun μ ↦ durfeeTriangle μ = 5) =
        ydSeries (fun μ ↦ (isTypeA5 μ ∨ isTypeA5 μ.transpose) ∨
          ((isTypeB5 μ ∨ isTypeB5 μ.transpose) ∨ (isTypeC5 μ ∨ isTypeC5 μ.transpose))) :=
    ydSeries_congr fun μ ↦ by rw [durfeeTriangle_eq_five_iff]; tauto
  have hor1 :
      ydSeries (fun μ ↦ (isTypeA5 μ ∨ isTypeA5 μ.transpose) ∨
          ((isTypeB5 μ ∨ isTypeB5 μ.transpose) ∨ (isTypeC5 μ ∨ isTypeC5 μ.transpose))) =
        ydSeries (fun μ ↦ isTypeA5 μ ∨ isTypeA5 μ.transpose) +
          ydSeries (fun μ ↦ (isTypeB5 μ ∨ isTypeB5 μ.transpose) ∨
            (isTypeC5 μ ∨ isTypeC5 μ.transpose)) :=
    ydSeries_or_of_disjoint disjoint_isTypeA5_or_transpose_isTypeB5_or_C5
  have hor2 :
      ydSeries (fun μ ↦ (isTypeB5 μ ∨ isTypeB5 μ.transpose) ∨
          (isTypeC5 μ ∨ isTypeC5 μ.transpose)) =
        ydSeries (fun μ ↦ isTypeB5 μ ∨ isTypeB5 μ.transpose) +
          ydSeries (fun μ ↦ isTypeC5 μ ∨ isTypeC5 μ.transpose) :=
    ydSeries_or_of_disjoint disjoint_isTypeB5_or_transpose_isTypeC5_or_transpose
  have hA :
      ydSeries (fun μ ↦ isTypeA5 μ ∨ isTypeA5 μ.transpose) =
        2 * ydSeries isTypeA5 - ydSeries (fun μ ↦ isTypeA5 μ ∧ isTypeA5 μ.transpose) := by
    rw [ydSeries_or, ydSeries_transpose isTypeA5]; ring
  have hB :
      ydSeries (fun μ ↦ isTypeB5 μ ∨ isTypeB5 μ.transpose) =
        2 * ydSeries isTypeB5 - ydSeries (fun μ ↦ isTypeB5 μ ∧ isTypeB5 μ.transpose) := by
    rw [ydSeries_or, ydSeries_transpose isTypeB5]; ring
  have hC :
      ydSeries (fun μ ↦ isTypeC5 μ ∨ isTypeC5 μ.transpose) =
        2 * ydSeries isTypeC5 - ydSeries (fun μ ↦ isTypeC5 μ ∧ isTypeC5 μ.transpose) := by
    rw [ydSeries_or, ydSeries_transpose isTypeC5]; ring
  have hsplit :
      rookPartSeries ℤ 5 =
        (2 * ydSeries isTypeA5 - ydSeries (fun μ ↦ isTypeA5 μ ∧ isTypeA5 μ.transpose)) +
          (2 * ydSeries isTypeB5 - ydSeries (fun μ ↦ isTypeB5 μ ∧ isTypeB5 μ.transpose)) +
          (2 * ydSeries isTypeC5 - ydSeries (fun μ ↦ isTypeC5 μ ∧ isTypeC5 μ.transpose)) := by
    rw [rookPartSeries_eq_ydSeries (by decide : 1 ≤ 5), hcongr, hor1, hor2, hA, hB, hC, add_assoc]
  set D5 : PowerSeries ℤ :=
    (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
      (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 5)
  set M : PowerSeries ℤ := 1 - PowerSeries.X ^ 2
  have hMunit : IsUnit M :=
    isUnit_iff_exists_inv.mpr
      ⟨stepSum 2 (fun _ ↦ 1), one_sub_X_pow_mul_stepSum_const (k := 2) (by decide) 1⟩
  have hDA :
      M * D5 =
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) *
          (1 - PowerSeries.X) := by
    dsimp only [M, D5]; ring
  have hDB :
      M * D5 =
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) *
          (1 - PowerSeries.X ^ 5) := by
    dsimp only [M, D5]; ring
  have hDC :
      M * D5 =
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3)) *
          ((1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 5)) := by
    dsimp only [M, D5]; ring
  have hDBb :
      M * D5 =
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X)) *
          ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
            (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) := by
    dsimp only [M, D5]; ring
  have hDCc :
      M * D5 =
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2) *
          ((1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) := by
    dsimp only [M, D5]; ring
  have hmA : ydSeries isTypeA5 * (M * D5) =
      PowerSeries.X ^ 15 *
        (1 + 4 * PowerSeries.X + 5 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 -
          PowerSeries.X ^ 4 - 8 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 6 -
          8 * PowerSeries.X ^ 7 - 2 * PowerSeries.X ^ 8 + 5 * PowerSeries.X ^ 9 +
          9 * PowerSeries.X ^ 10 + 7 * PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 12 -
          PowerSeries.X ^ 13 - 4 * PowerSeries.X ^ 14 - 2 * PowerSeries.X ^ 15 -
          2 * PowerSeries.X ^ 16 + PowerSeries.X ^ 20) * (1 - PowerSeries.X) := by
    rw [hDA, ← mul_assoc, ydSeries_isTypeA5_mul_denom]
  have hmB : ydSeries isTypeB5 * (M * D5) =
      PowerSeries.X ^ 16 *
        (PowerSeries.X + 3 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 +
          PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 - 5 * PowerSeries.X ^ 6 -
          4 * PowerSeries.X ^ 7 - PowerSeries.X ^ 8 + 2 * PowerSeries.X ^ 9 +
          3 * PowerSeries.X ^ 10 + PowerSeries.X ^ 11 + PowerSeries.X ^ 12 -
          PowerSeries.X ^ 16) * (1 - PowerSeries.X ^ 5) := by
    rw [hDB, ← mul_assoc, ydSeries_isTypeB5_mul_denom]
  have hmC : ydSeries isTypeC5 * (M * D5) =
      PowerSeries.X ^ 17 *
        (PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 -
          2 * PowerSeries.X ^ 5 - 4 * PowerSeries.X ^ 6 - 2 * PowerSeries.X ^ 7 +
          PowerSeries.X ^ 8 + 2 * PowerSeries.X ^ 9 + PowerSeries.X ^ 10 -
          PowerSeries.X ^ 11) * ((1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 5)) := by
    rw [hDC, ← mul_assoc, ydSeries_isTypeC5_mul_denom]
  have hmAA : ydSeries (fun μ ↦ isTypeA5 μ ∧ isTypeA5 μ.transpose) * (M * D5) =
      PowerSeries.X ^ 15 *
        (1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 +
          7 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 5 + 5 * PowerSeries.X ^ 6 +
          3 * PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 8 + PowerSeries.X ^ 9 +
          PowerSeries.X ^ 10) * (M * D5) := by
    rw [ydSeries_isTypeA5_and_transpose]
  have hmBB : ydSeries (fun μ ↦ isTypeB5 μ ∧ isTypeB5 μ.transpose) * (M * D5) =
      PowerSeries.X ^ 17 *
        (1 + PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 +
          PowerSeries.X ^ 6) *
        ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
          (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) := by
    rw [hDBb, ← mul_assoc, ydSeries_isTypeB5_and_transpose_mul_denom]
  have hmCC : ydSeries (fun μ ↦ isTypeC5 μ ∧ isTypeC5 μ.transpose) * (M * D5) =
      PowerSeries.X ^ 19 * (1 + PowerSeries.X - PowerSeries.X ^ 2) ^ 2 *
        ((1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) := by
    rw [hDCc, ← mul_assoc, ydSeries_isTypeC5_and_transpose_mul_denom]
  refine hMunit.mul_left_cancel ?_
  change M * (rookPartSeries ℤ 5 * D5) = _
  calc
    M * (rookPartSeries ℤ 5 * D5)
      = rookPartSeries ℤ 5 * (M * D5) := by ring
    _ = 2 * (ydSeries isTypeA5 * (M * D5)) -
          ydSeries (fun μ ↦ isTypeA5 μ ∧ isTypeA5 μ.transpose) * (M * D5) +
          (2 * (ydSeries isTypeB5 * (M * D5)) -
          ydSeries (fun μ ↦ isTypeB5 μ ∧ isTypeB5 μ.transpose) * (M * D5)) +
          (2 * (ydSeries isTypeC5 * (M * D5)) -
          ydSeries (fun μ ↦ isTypeC5 μ ∧ isTypeC5 μ.transpose) * (M * D5)) := by
        rw [hsplit]; ring
    _ = M * (PowerSeries.X ^ 15 *
          (1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
            8 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4 +
            4 * PowerSeries.X ^ 5 + 4 * PowerSeries.X ^ 6 -
            5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 -
            10 * PowerSeries.X ^ 9 - 7 * PowerSeries.X ^ 10 -
            5 * PowerSeries.X ^ 11 + 4 * PowerSeries.X ^ 13 +
            6 * PowerSeries.X ^ 14 + 7 * PowerSeries.X ^ 15 +
            2 * PowerSeries.X ^ 17 - 4 * PowerSeries.X ^ 18 -
            PowerSeries.X ^ 19 - PowerSeries.X ^ 20 -
            PowerSeries.X ^ 21 + PowerSeries.X ^ 22 -
            PowerSeries.X ^ 23 + PowerSeries.X ^ 24)) := by
        rw [hmA, hmB, hmC, hmAA, hmBB, hmCC]
        dsimp only [M, D5]
        ring

/-! ### Vanishing below `15` and analytic generating function on `‖q‖ < 1` -/

/-- Vanishing below `15`: `R_5(n) = 0` for all `n < 15`. -/
theorem rookPartCount_five_lt_fifteen {n : ℕ} (hn : n < 15) : rookPartCount 5 n = 0 :=
  rookPartCount_eq_zero_of_lt_triNum (by rw [triNum_def]; omega)

private noncomputable def denom5Poly : Polynomial ℤ :=
  (1 - Polynomial.X) ^ 2 * (1 - Polynomial.X ^ 3) *
    (1 - Polynomial.X ^ 4) * (1 - Polynomial.X ^ 5)

private noncomputable def num5Poly : Polynomial ℤ :=
  Polynomial.X ^ 15 *
    (1 + 4 * Polynomial.X + 6 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 +
      8 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 -
      5 * Polynomial.X ^ 7 - 5 * Polynomial.X ^ 8 - 10 * Polynomial.X ^ 9 -
      7 * Polynomial.X ^ 10 - 5 * Polynomial.X ^ 11 + 4 * Polynomial.X ^ 13 +
      6 * Polynomial.X ^ 14 + 7 * Polynomial.X ^ 15 + 2 * Polynomial.X ^ 17 -
      4 * Polynomial.X ^ 18 - Polynomial.X ^ 19 - Polynomial.X ^ 20 -
      Polynomial.X ^ 21 + Polynomial.X ^ 22 - Polynomial.X ^ 23 + Polynomial.X ^ 24)

private lemma rookPartSeries_five_mul_denom5Poly :
    rookPartSeries ℤ 5 * denom5Poly.toPowerSeries = num5Poly.toPowerSeries := by
  rw [denom5Poly, num5Poly]
  change rookPartSeries ℤ 5 * Polynomial.coeToPowerSeries.ringHom _ =
    Polynomial.coeToPowerSeries.ringHom _
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  exact rookPartSeries_five_mul_denom

private lemma denom5Poly_div :
    ∃ (ms : List ℕ) (R : Polynomial ℤ),
      (∀ m ∈ ms, 1 ≤ m) ∧ denom5Poly * R = (ms.map fun m ↦ 1 - Polynomial.X ^ m).prod := by
  refine ⟨[1, 1, 3, 4, 5], 1, fun m hm ↦ ?_, by simp [denom5Poly, mul_assoc, sq]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Absolute summability of `∑' n, R_5(n) q ^ n` for `‖q‖ < 1` in any complete normed field. -/
theorem summable_rookPartCount_five_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (rookPartCount 5 n : 𝕜) * q ^ n := by
  have h := summable_coeff_mul_pow_of_mul_poly
    rookPartSeries_five_mul_denom5Poly denom5Poly_div hq
  exact h.congr fun n ↦ by rw [coeff_rookPartSeries_of_one_le ℤ (by decide) n, Int.cast_natCast]

/-- Shifted summability of `∑' n, R_5(n + 1) q ^ (n + 1)` for `‖q‖ < 1`. -/
theorem summable_rookPartCount_five_succ_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (rookPartCount 5 (n + 1) : 𝕜) * q ^ (n + 1) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (rookPartCount 5 n : 𝕜) * q ^ n) 1).mpr
    (summable_rookPartCount_five_mul_pow hq)

/-- Rational generating function for $R_5(n)$ over any complete normed field `𝕜` at `‖q‖ < 1`
(`n ≥ 1`). -/
theorem tsum_rookPartCount_five_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rookPartCount 5 (n + 1) : 𝕜) * q ^ (n + 1)) =
      (q ^ 15 *
        (1 + 4 * q + 6 * q ^ 2 + 8 * q ^ 3 + 8 * q ^ 4 + 4 * q ^ 5 + 4 * q ^ 6 -
          5 * q ^ 7 - 5 * q ^ 8 - 10 * q ^ 9 - 7 * q ^ 10 - 5 * q ^ 11 +
          4 * q ^ 13 + 6 * q ^ 14 + 7 * q ^ 15 + 2 * q ^ 17 - 4 * q ^ 18 -
          q ^ 19 - q ^ 20 - q ^ 21 + q ^ 22 - q ^ 23 + q ^ 24)) /
        ((1 - q) ^ 2 * (1 - q ^ 3) * (1 - q ^ 4) * (1 - q ^ 5)) := by
  have hDq : denom5Poly.eval₂ (Int.castRingHom 𝕜) q ≠ 0 := by
    simp only [denom5Poly, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (by simpa using one_sub_pow_ne_zero_of_norm_lt_one hq (m := 1) (by decide)))
      (one_sub_pow_ne_zero_of_norm_lt_one hq (by decide)))
      (one_sub_pow_ne_zero_of_norm_lt_one hq (by decide)))
      (one_sub_pow_ne_zero_of_norm_lt_one hq (by decide))
  have htsum := tsum_coeff_succ_eq_div_of_mul_poly (coeff_rookPartSeries_zero ℤ 5)
    rookPartSeries_five_mul_denom5Poly denom5Poly_div hq hDq
  simp only [coeff_rookPartSeries_succ, Int.cast_natCast] at htsum
  rw [htsum, num5Poly, denom5Poly]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat]

/-- Zero-indexed variant of `tsum_rookPartCount_five_eq` (`n = 0..∞`). -/
theorem tsum_rookPartCount_five_nat_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rookPartCount 5 n : 𝕜) * q ^ n) =
      (q ^ 15 *
        (1 + 4 * q + 6 * q ^ 2 + 8 * q ^ 3 + 8 * q ^ 4 + 4 * q ^ 5 + 4 * q ^ 6 -
          5 * q ^ 7 - 5 * q ^ 8 - 10 * q ^ 9 - 7 * q ^ 10 - 5 * q ^ 11 +
          4 * q ^ 13 + 6 * q ^ 14 + 7 * q ^ 15 + 2 * q ^ 17 - 4 * q ^ 18 -
          q ^ 19 - q ^ 20 - q ^ 21 + q ^ 22 - q ^ 23 + q ^ 24)) /
        ((1 - q) ^ 2 * (1 - q ^ 3) * (1 - q ^ 4) * (1 - q ^ 5)) := by
  have hsplit := (summable_rookPartCount_five_mul_pow hq).tsum_eq_zero_add
  rw [rookPartCount_zero_of_pos (by decide), Nat.cast_zero, zero_mul, zero_add] at hsplit
  rw [hsplit]
  exact tsum_rookPartCount_five_eq hq

/-! ### Table 1 values (`15 ≤ n ≤ 20`) -/

private lemma rookPartCount_five_coeff_rec {n : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20) :
    (rookPartCount 5 n : ℤ) - 2 * (rookPartCount 5 (n - 1) : ℤ) +
        (rookPartCount 5 (n - 2) : ℤ) - (rookPartCount 5 (n - 3) : ℤ) +
        (rookPartCount 5 (n - 4) : ℤ) =
      if n = 15 then 1 else if n = 16 then 4 else if n = 17 then 6 else
        if n = 18 then 8 else if n = 19 then 8 else 4 := by
  let f : PowerSeries ℤ := rookPartSeries ℤ 5
  have h2 : (2 : PowerSeries ℤ) = PowerSeries.C 2 := rfl
  have hlhs :
      f * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 5)) =
        f - PowerSeries.C 2 * (PowerSeries.X ^ 1 * f) + PowerSeries.X ^ 2 * f -
          PowerSeries.X ^ 3 * f + PowerSeries.X ^ 4 * f +
          PowerSeries.X ^ 6 * (f * (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 4 +
            PowerSeries.X ^ 5 - PowerSeries.X ^ 6 + PowerSeries.C 2 * PowerSeries.X ^ 7 -
            PowerSeries.X ^ 8)) := by
    rw [← h2]; ring
  set Q : PowerSeries ℤ :=
    1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
      8 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4 +
      4 * PowerSeries.X ^ 5 + 4 * PowerSeries.X ^ 6 -
      5 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 8 -
      10 * PowerSeries.X ^ 9 - 7 * PowerSeries.X ^ 10 -
      5 * PowerSeries.X ^ 11 + 4 * PowerSeries.X ^ 13 +
      6 * PowerSeries.X ^ 14 + 7 * PowerSeries.X ^ 15 +
      2 * PowerSeries.X ^ 17 - 4 * PowerSeries.X ^ 18 -
      PowerSeries.X ^ 19 - PowerSeries.X ^ 20 -
      PowerSeries.X ^ 21 + PowerSeries.X ^ 22 -
      PowerSeries.X ^ 23 + PowerSeries.X ^ 24
  set R : PowerSeries ℤ :=
    f * (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + PowerSeries.X ^ 5 -
      PowerSeries.X ^ 6 + PowerSeries.C 2 * PowerSeries.X ^ 7 - PowerSeries.X ^ 8)
  have hR0 : R.coeff (n - 6) = 0 := by
    dsimp only [R]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hf0 : f.coeff x.1 = 0 := by
      dsimp only [f]
      rw [coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 5),
        rookPartCount_five_lt_fifteen (by omega), Nat.cast_zero]
    rw [hf0, zero_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) rookPartSeries_five_mul_denom
  change (f * _).coeff n = (PowerSeries.X ^ 15 * Q).coeff n at hcoeff
  rw [hlhs] at hcoeff
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, show 6 ≤ n by omega, show 15 ≤ n by omega, ↓reduceIte,
    hR0, add_zero] at hcoeff
  simp only [f, coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 5)] at hcoeff
  have hQ : Q.coeff (n - 15) =
      if n = 15 then 1 else if n = 16 then 4 else if n = 17 then 6 else
        if n = 18 then 8 else if n = 19 then 8 else 4 := by
    have hcases : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Q, PowerSeries.coeff_X]
  rw [← hQ]
  exact hcoeff

/-- Exact value `R_5(15) = 1`. -/
@[simp]
theorem rookPartCount_five_fifteen : rookPartCount 5 15 = 1 := by
  have h := rookPartCount_five_coeff_rec (n := 15) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_five_lt_fifteen (by decide : 14 < 15),
    rookPartCount_five_lt_fifteen (by decide : 13 < 15),
    rookPartCount_five_lt_fifteen (by decide : 12 < 15),
    rookPartCount_five_lt_fifteen (by decide : 11 < 15)] at h
  omega

/-- Exact value `R_5(16) = 6`. -/
@[simp]
theorem rookPartCount_five_sixteen : rookPartCount 5 16 = 6 := by
  have h := rookPartCount_five_coeff_rec (n := 16) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_five_lt_fifteen (by decide : 14 < 15),
    rookPartCount_five_lt_fifteen (by decide : 13 < 15),
    rookPartCount_five_lt_fifteen (by decide : 12 < 15)] at h
  omega

/-- Exact value `R_5(17) = 17`. -/
@[simp]
theorem rookPartCount_five_seventeen : rookPartCount 5 17 = 17 := by
  have h := rookPartCount_five_coeff_rec (n := 17) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_five_lt_fifteen (by decide : 14 < 15),
    rookPartCount_five_lt_fifteen (by decide : 13 < 15)] at h
  omega

/-- Exact value `R_5(18) = 37`. -/
@[simp]
theorem rookPartCount_five_eighteen : rookPartCount 5 18 = 37 := by
  have h := rookPartCount_five_coeff_rec (n := 18) (by decide) (by decide)
  norm_num at h
  simp only [rookPartCount_five_lt_fifteen (by decide : 14 < 15)] at h
  omega

/-- Exact value `R_5(19) = 70`. -/
@[simp]
theorem rookPartCount_five_nineteen : rookPartCount 5 19 = 70 := by
  have h := rookPartCount_five_coeff_rec (n := 19) (by decide) (by decide)
  norm_num at h
  omega

/-- Exact value `R_5(20) = 118`. -/
@[simp]
theorem rookPartCount_five_twenty : rookPartCount 5 20 = 118 := by
  have h := rookPartCount_five_coeff_rec (n := 20) (by decide) (by decide)
  norm_num at h
  omega

end Papers.arxiv_2507_20260
