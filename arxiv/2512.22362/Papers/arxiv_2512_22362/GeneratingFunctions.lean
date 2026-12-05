module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2512_22362.DecoupledRecurrences

import Mathlib.Tactic.IntervalCases

/-!
# Formal Power Series and Analytic Generating Functions

This module formalizes the Section 1 Corollary (lines 209–231 of
`SERRA-three_letters_alphabet.tex`) for the length-`3n` counts `C_A, C_B, C_C, C_D` from Pablo
Serra's paper *On the Number of Words of Length $N$ over a Three-Letter Alphabet*
(`arXiv:2512.22362v3`), both as exact rational formal power series identities in `ℚ⟦X⟧`
(cleared-denominator, single-fraction, and partial-fraction forms) and as convergent analytic
`HasSum` / `tsum` geometric series on `‖z‖ < 1 / 27` (over `ℂ`) and `|x| < 1 / 27` (over `ℝ`).

## Main declarations

* `Papers.arxiv_2512_22362.powerSeries_countA_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_countB_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_countC_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_countD_mul_denom`:
  formal power series generating-function identities in cleared-denominator form over `ℚ⟦X⟧`.
* `Papers.arxiv_2512_22362.powerSeries_countA_eq`,
  `Papers.arxiv_2512_22362.powerSeries_countB_eq`,
  `Papers.arxiv_2512_22362.powerSeries_countC_eq`,
  `Papers.arxiv_2512_22362.powerSeries_countD_eq`:
  explicit single-fraction rational power series formulas in `ℚ⟦X⟧`.
* `Papers.arxiv_2512_22362.powerSeries_countA_partialFraction`,
  `Papers.arxiv_2512_22362.powerSeries_countB_partialFraction`,
  `Papers.arxiv_2512_22362.powerSeries_countC_partialFraction`:
  exact partial-fraction decompositions in `ℚ⟦X⟧` (Section 1, Corollary, lines 219–221).
* `Papers.arxiv_2512_22362.hasSum_countA_generating_complex`–
  `Papers.arxiv_2512_22362.hasSum_countD_generating_complex`,
  `Papers.arxiv_2512_22362.hasSum_countA_generating`–
  `Papers.arxiv_2512_22362.hasSum_countD_generating`,
  `Papers.arxiv_2512_22362.tsum_countA_generating`–
  `Papers.arxiv_2512_22362.tsum_countD_generating`:
  analytic `HasSum` and `tsum` generating functions in single-fraction form on `‖z‖ < 1 / 27`
  and `|x| < 1 / 27`.
* `Papers.arxiv_2512_22362.hasSum_countA_generating_partialFraction_complex`–
  `Papers.arxiv_2512_22362.hasSum_countC_generating_partialFraction_complex`,
  `Papers.arxiv_2512_22362.hasSum_countA_generating_partialFraction`–
  `Papers.arxiv_2512_22362.hasSum_countC_generating_partialFraction`,
  `Papers.arxiv_2512_22362.tsum_countA_generating_partialFraction`–
  `Papers.arxiv_2512_22362.tsum_countC_generating_partialFraction`:
  analytic `HasSum` and `tsum` generating functions in the partial-fraction form of Section 1,
  Corollary (lines 219–221).

## Source correspondence

* Section 1, Corollary (lines 209–231):
  `Papers.arxiv_2512_22362.powerSeries_countA_mul_denom`–`powerSeries_countD_mul_denom`,
  `Papers.arxiv_2512_22362.powerSeries_countA_eq`–`powerSeries_countD_eq`,
  `Papers.arxiv_2512_22362.powerSeries_countA_partialFraction`–
  `powerSeries_countC_partialFraction`,
  `Papers.arxiv_2512_22362.hasSum_countA_generating_complex`–`hasSum_countD_generating_complex`,
  `Papers.arxiv_2512_22362.hasSum_countA_generating`–`hasSum_countD_generating`,
  `Papers.arxiv_2512_22362.tsum_countA_generating`–`tsum_countD_generating`,
  `Papers.arxiv_2512_22362.hasSum_countA_generating_partialFraction_complex`–
  `hasSum_countC_generating_partialFraction_complex`,
  `Papers.arxiv_2512_22362.hasSum_countA_generating_partialFraction`–
  `hasSum_countC_generating_partialFraction`,
  `Papers.arxiv_2512_22362.tsum_countA_generating_partialFraction`–
  `tsum_countC_generating_partialFraction`.
-/

namespace Papers.arxiv_2512_22362

open scoped PowerSeries

public section

/-! ### Formal power series generating functions (Section 1, Corollary, lines 209–231) -/

private lemma coeff_deg3_poly (c₀ c₁ c₂ c₃ : ℚ) (k : ℕ) :
    PowerSeries.coeff k
      (PowerSeries.C c₀ + PowerSeries.C c₁ * PowerSeries.X +
        PowerSeries.C c₂ * PowerSeries.X ^ 2 + PowerSeries.C c₃ * PowerSeries.X ^ 3) =
      if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂ else if k = 3 then c₃
      else 0 := by
  rw [map_add, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp
    · rcases eq_or_ne k 2 with rfl | hk2
      · simp
      · rcases eq_or_ne k 3 with rfl | hk3
        · simp
        · simp [hk0, hk1, hk2, hk3]

private lemma abc_powerSeries_mul_denom {u : ℕ → ℕ}
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (u (n + 3) : ℤ) = 27 * ((u (n + 2) : ℤ) - u (n + 1) + 27 * u n))
    (a₀ a₁ a₂ a₃ : ℚ) (h0 : (u 0 : ℚ) = a₀) (h1 : (u 1 : ℚ) = a₁)
    (h2 : (u 2 : ℚ) = a₂) (h3 : (u 3 : ℚ) = a₃) :
    (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (u n : ℚ)) =
      PowerSeries.C a₀ + PowerSeries.C (a₁ - 27 * a₀) * PowerSeries.X +
        PowerSeries.C (a₂ - 27 * a₁ + 27 * a₀) * PowerSeries.X ^ 2 +
        PowerSeries.C (a₃ - 27 * a₂ + 27 * a₁ - 729 * a₀) * PowerSeries.X ^ 3 := by
  let f : ℕ → ℚ := fun n ↦ (u n : ℚ)
  have hexpand :
      ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) : ℚ⟦X⟧) * PowerSeries.mk f =
        PowerSeries.mk f - 27 * (PowerSeries.X ^ 1 * PowerSeries.mk f) +
          27 * (PowerSeries.X ^ 2 * PowerSeries.mk f) -
          729 * (PowerSeries.X ^ 3 * PowerSeries.mk f) := by
    ring
  change ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) : ℚ⟦X⟧) * PowerSeries.mk f = _
  rw [hexpand]
  ext k
  rw [coeff_deg3_poly]
  simp only [map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk]
  by_cases hk : k < 4
  · interval_cases k <;> simp [f, h0, h1, h2, h3]
  · have hk4 : 4 ≤ k := Nat.le_of_not_lt hk
    split_ifs <;> try omega
    have hrec_q : (u ((k - 4 + 1) + 3) : ℚ) =
        27 * ((u ((k - 4 + 1) + 2) : ℚ) - u ((k - 4 + 1) + 1) + 27 * u (k - 4 + 1)) := by
      exact_mod_cast hrec (k - 4 + 1) (by omega)
    rw [show k - 4 + 1 + 3 = k by omega, show k - 4 + 1 + 2 = k - 1 by omega,
      show k - 4 + 1 + 1 = k - 2 by omega, show k - 4 + 1 = k - 3 by omega] at hrec_q
    dsimp only [f]
    rw [hrec_q]
    ring

private lemma constantCoeff_denom_neg_ne_zero :
    PowerSeries.constantCoeff
      ((27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) : ℚ⟦X⟧) ≠ 0 := by
  simp [pow_two]

private lemma constantCoeff_denom_pos_ne_zero :
    PowerSeries.constantCoeff
      ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) : ℚ⟦X⟧) ≠ 0 := by
  simp [pow_two]

private lemma partialFraction_eq_of_cleared {g num cleared : ℚ⟦X⟧}
    (hg : (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) * g = cleared)
    (hid : 9 * cleared = (1 + 27 * PowerSeries.X ^ 2) + num * (1 - 27 * PowerSeries.X)) :
    g = (9 * (1 - 27 * PowerSeries.X))⁻¹ +
      num * (9 * (1 + 27 * PowerSeries.X ^ 2))⁻¹ := by
  have hd1 : PowerSeries.constantCoeff (9 * (1 - 27 * PowerSeries.X) : ℚ⟦X⟧) ≠ 0 := by
    simp [map_ofNat]
  have hd2 : PowerSeries.constantCoeff (9 * (1 + 27 * PowerSeries.X ^ 2) : ℚ⟦X⟧) ≠ 0 := by
    simp [pow_two, map_ofNat]
  have hd12 :
      IsUnit ((9 * (1 - 27 * PowerSeries.X)) * (9 * (1 + 27 * PowerSeries.X ^ 2)) : ℚ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [pow_two, map_ofNat]
  have hinv1 : (9 * (1 - 27 * PowerSeries.X) : ℚ⟦X⟧) *
      (9 * (1 - 27 * PowerSeries.X))⁻¹ = 1 :=
    ((PowerSeries.eq_mul_inv_iff_mul_eq hd1).mpr (one_mul _)).symm
  have hinv2 : (9 * (1 + 27 * PowerSeries.X ^ 2) : ℚ⟦X⟧) *
      (9 * (1 + 27 * PowerSeries.X ^ 2))⁻¹ = 1 :=
    ((PowerSeries.eq_mul_inv_iff_mul_eq hd2).mpr (one_mul _)).symm
  refine hd12.mul_left_cancel ?_
  calc (9 * (1 - 27 * PowerSeries.X)) * (9 * (1 + 27 * PowerSeries.X ^ 2)) * g
      = 81 * ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) * g) := by ring
    _ = 9 * (9 * cleared) := by rw [hg]; ring
    _ = 9 * ((1 + 27 * PowerSeries.X ^ 2) + num * (1 - 27 * PowerSeries.X)) := by rw [hid]
    _ = (9 * (1 - 27 * PowerSeries.X) * (9 * (1 - 27 * PowerSeries.X))⁻¹) *
          (9 * (1 + 27 * PowerSeries.X ^ 2)) +
        num * (9 * (1 + 27 * PowerSeries.X ^ 2) * (9 * (1 + 27 * PowerSeries.X ^ 2))⁻¹) *
          (9 * (1 - 27 * PowerSeries.X)) := by
        rw [hinv1, hinv2]; ring
    _ = (9 * (1 - 27 * PowerSeries.X)) * (9 * (1 + 27 * PowerSeries.X ^ 2)) *
          ((9 * (1 - 27 * PowerSeries.X))⁻¹ +
            num * (9 * (1 + 27 * PowerSeries.X ^ 2))⁻¹) := by ring

/-- Formal power series identity for `g_{000}(x)` (Section 1, Corollary, line 219) in
cleared-denominator form over `ℚ⟦X⟧`:
`((27 X - 1)(27 X^2 + 1)) * g_A(X) = 162 X^3 - 9 X^2 + 24 X - 1`. -/
theorem powerSeries_countA_mul_denom :
    (27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) *
        PowerSeries.mk (fun n ↦ (countA n : ℚ)) =
      162 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 2 + 24 * PowerSeries.X - 1 := by
  have h := abc_powerSeries_mul_denom
    (fun _ hn ↦ countA_recurrence hn)
    1 3 63 2187
    (by exact_mod_cast countA_zero) (by exact_mod_cast countA_one)
    (by exact_mod_cast countA_two) (by exact_mod_cast countA_three)
  have hneg := congrArg Neg.neg h
  calc (27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) *
        PowerSeries.mk (fun n ↦ (countA n : ℚ))
      = -((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (countA n : ℚ))) := by ring
    _ = -(PowerSeries.C 1 + PowerSeries.C (3 - 27 * 1) * PowerSeries.X +
          PowerSeries.C (63 - 27 * 3 + 27 * 1) * PowerSeries.X ^ 2 +
          PowerSeries.C (2187 - 27 * 63 + 27 * 3 - 729 * 1) * PowerSeries.X ^ 3) := hneg
    _ = 162 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 2 + 24 * PowerSeries.X - 1 := by
        simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
        ring

/-- Explicit rational formal power series formula for `g_{000}(x)` (Section 1, Corollary,
line 219) in `ℚ⟦X⟧`. -/
theorem powerSeries_countA_eq :
    PowerSeries.mk (fun n ↦ (countA n : ℚ)) =
      (162 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 2 + 24 * PowerSeries.X - 1) *
        ((27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_denom_neg_ne_zero, mul_comm]
  exact powerSeries_countA_mul_denom

/-- Exact partial-fraction formal power series decomposition for `g_{000}(x)` (Section 1,
Corollary, line 219) in `ℚ⟦X⟧`. -/
theorem powerSeries_countA_partialFraction :
    PowerSeries.mk (fun n ↦ (countA n : ℚ)) =
      (9 * (1 - 27 * PowerSeries.X))⁻¹ +
        2 * (4 + 27 * PowerSeries.X ^ 2) * (9 * (1 + 27 * PowerSeries.X ^ 2))⁻¹ := by
  have hcleared :
      (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (countA n : ℚ)) =
        -(162 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 2 + 24 * PowerSeries.X - 1) := by
    calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (countA n : ℚ))
        = -((27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) *
            PowerSeries.mk (fun n ↦ (countA n : ℚ))) := by ring
      _ = -(162 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 2 + 24 * PowerSeries.X - 1) := by
          rw [powerSeries_countA_mul_denom]
  exact partialFraction_eq_of_cleared hcleared (by ring)

/-- Formal power series identity for `g_{111}(x)` (Section 1, Corollary, line 220) in
cleared-denominator form over `ℚ⟦X⟧`:
`((27 X - 1)(27 X^2 + 1)) * g_B(X) = 6 X (27 X^2 + 12 X - 1)`. -/
theorem powerSeries_countB_mul_denom :
    (27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) *
        PowerSeries.mk (fun n ↦ (countB n : ℚ)) =
      6 * PowerSeries.X * (27 * PowerSeries.X ^ 2 + 12 * PowerSeries.X - 1) := by
  have h := abc_powerSeries_mul_denom
    (fun _ hn ↦ countB_recurrence hn)
    0 6 90 2106
    (by exact_mod_cast countB_zero) (by exact_mod_cast countB_one)
    (by exact_mod_cast countB_two) (by exact_mod_cast countB_three)
  have hneg := congrArg Neg.neg h
  calc (27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) *
        PowerSeries.mk (fun n ↦ (countB n : ℚ))
      = -((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (countB n : ℚ))) := by ring
    _ = -(PowerSeries.C 0 + PowerSeries.C (6 - 27 * 0) * PowerSeries.X +
          PowerSeries.C (90 - 27 * 6 + 27 * 0) * PowerSeries.X ^ 2 +
          PowerSeries.C (2106 - 27 * 90 + 27 * 6 - 729 * 0) * PowerSeries.X ^ 3) := hneg
    _ = 6 * PowerSeries.X * (27 * PowerSeries.X ^ 2 + 12 * PowerSeries.X - 1) := by
        simp only [map_zero, map_sub, map_add, map_mul, map_ofNat]
        ring

/-- Explicit rational formal power series formula for `g_{111}(x)` (Section 1, Corollary,
line 220) in `ℚ⟦X⟧`. -/
theorem powerSeries_countB_eq :
    PowerSeries.mk (fun n ↦ (countB n : ℚ)) =
      6 * PowerSeries.X * (27 * PowerSeries.X ^ 2 + 12 * PowerSeries.X - 1) *
        ((27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_denom_neg_ne_zero, mul_comm]
  exact powerSeries_countB_mul_denom

/-- Exact partial-fraction formal power series decomposition for `g_{111}(x)` (Section 1,
Corollary, line 220) in `ℚ⟦X⟧`. -/
theorem powerSeries_countB_partialFraction :
    PowerSeries.mk (fun n ↦ (countB n : ℚ)) =
      (9 * (1 - 27 * PowerSeries.X))⁻¹ +
        (54 * PowerSeries.X ^ 2 + 27 * PowerSeries.X - 1) *
          (9 * (1 + 27 * PowerSeries.X ^ 2))⁻¹ := by
  have hcleared :
      (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (countB n : ℚ)) =
        -(6 * PowerSeries.X * (27 * PowerSeries.X ^ 2 + 12 * PowerSeries.X - 1)) := by
    calc (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n ↦ (countB n : ℚ))
        = -((27 * PowerSeries.X - 1) * (27 * PowerSeries.X ^ 2 + 1) *
            PowerSeries.mk (fun n ↦ (countB n : ℚ))) := by ring
      _ = -(6 * PowerSeries.X * (27 * PowerSeries.X ^ 2 + 12 * PowerSeries.X - 1)) := by
          rw [powerSeries_countB_mul_denom]
  exact partialFraction_eq_of_cleared hcleared (by ring)

/-- Formal power series identity for `g_{222}(x)` (Section 1, Corollary, line 221) in
cleared-denominator form over `ℚ⟦X⟧`: `(1 - 27 X)(1 + 27 X^2) * g_C(X) = 18 X^2 (5 - 9 X)`. -/
theorem powerSeries_countC_mul_denom :
    (1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (countC n : ℚ)) =
      18 * PowerSeries.X ^ 2 * (5 - 9 * PowerSeries.X) := by
  have h := abc_powerSeries_mul_denom
    (fun _ hn ↦ countC_recurrence hn)
    0 0 90 2268
    (by exact_mod_cast countC_zero) (by exact_mod_cast countC_one)
    (by exact_mod_cast countC_two) (by exact_mod_cast countC_three)
  rw [h]
  simp only [map_zero, map_sub, map_add, map_mul, map_ofNat]
  ring

/-- Explicit rational formal power series formula for `g_{222}(x)` (Section 1, Corollary,
line 221) in `ℚ⟦X⟧`. -/
theorem powerSeries_countC_eq :
    PowerSeries.mk (fun n ↦ (countC n : ℚ)) =
      18 * PowerSeries.X ^ 2 * (5 - 9 * PowerSeries.X) *
        ((1 - 27 * PowerSeries.X) * (1 + 27 * PowerSeries.X ^ 2))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_denom_pos_ne_zero, mul_comm]
  exact powerSeries_countC_mul_denom

/-- Exact partial-fraction formal power series decomposition for `g_{222}(x)` (Section 1,
Corollary, line 221) in `ℚ⟦X⟧`. -/
theorem powerSeries_countC_partialFraction :
    PowerSeries.mk (fun n ↦ (countC n : ℚ)) =
      (9 * (1 - 27 * PowerSeries.X))⁻¹ +
        (54 * PowerSeries.X ^ 2 - 27 * PowerSeries.X - 1) *
          (9 * (1 + 27 * PowerSeries.X ^ 2))⁻¹ := by
  exact partialFraction_eq_of_cleared powerSeries_countC_mul_denom (by ring)

/-- Formal power series identity for `g_{210}(x)` (Section 1, Corollary, line 222) in
cleared-denominator form over `ℚ⟦X⟧`: `(1 - 27 X) * g_D(X) = 18 X`. -/
theorem powerSeries_countD_mul_denom :
    (1 - 27 * PowerSeries.X) * PowerSeries.mk (fun n ↦ (countD n : ℚ)) = 18 * PowerSeries.X := by
  let f : ℕ → ℚ := fun n ↦ (countD n : ℚ)
  have hexpand : (1 - 27 * PowerSeries.X : ℚ⟦X⟧) * PowerSeries.mk f =
      PowerSeries.mk f - 27 * (PowerSeries.X ^ 1 * PowerSeries.mk f) := by
    ring
  change (1 - 27 * PowerSeries.X : ℚ⟦X⟧) * PowerSeries.mk f = _
  rw [hexpand]
  ext k
  simp only [map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X]
  by_cases hk : k < 2
  · interval_cases k
    · simp [f, countD_zero]
    · simp [f, countD_zero, countD_one]
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt hk
    split_ifs <;> try omega
    have hrec_q : (countD ((k - 2) + 2) : ℚ) = 27 * countD ((k - 2) + 1) := by
      exact_mod_cast countD_recurrence (k - 2)
    rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at hrec_q
    dsimp only [f]
    rw [hrec_q]
    ring

/-- Explicit rational formal power series formula for `g_{210}(x)` (Section 1, Corollary,
line 222) in `ℚ⟦X⟧`. -/
theorem powerSeries_countD_eq :
    PowerSeries.mk (fun n ↦ (countD n : ℚ)) =
      18 * PowerSeries.X * (1 - 27 * PowerSeries.X)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact powerSeries_countD_mul_denom

/-! ### Analytic generating functions (`HasSum` / `tsum`) for `|x| < 1 / 27` -/

private lemma norm_rootX₂_mul_lt_one {z : ℂ} (hz : ‖z‖ < 1 / 27) : ‖rootX₂ * z‖ < 1 := by
  have hnorm2 : ‖rootX₂‖ = 3 * Real.sqrt 3 := by
    rw [rootX₂_def, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hlt : 3 * Real.sqrt 3 < 27 := by
    have hs : Real.sqrt 3 < 9 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  rw [norm_mul, hnorm2]
  calc (3 * Real.sqrt 3) * ‖z‖
      ≤ 27 * ‖z‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg z)
    _ < 27 * (1 / 27) := by gcongr
    _ = 1 := by norm_num

private lemma norm_rootX₃_mul_lt_one {z : ℂ} (hz : ‖z‖ < 1 / 27) : ‖rootX₃ * z‖ < 1 := by
  rw [rootX₃_def, ← rootX₂_def, neg_mul, norm_neg]
  exact norm_rootX₂_mul_lt_one hz

private lemma norm_rootX₁_mul_lt_one {z : ℂ} (hz : ‖z‖ < 1 / 27) : ‖rootX₁ * z‖ < 1 := by
  rw [rootX₁_def, norm_mul, Complex.norm_ofNat]
  linarith

private lemma hasSum_binet_shift {z : ℂ} (hz : ‖z‖ < 1 / 27)
    {u : ℕ → ℕ} {c₀ c₁ c₂ : ℂ}
    (hbinet : ∀ n : ℕ, 1 ≤ n →
      (u n : ℂ) = c₀ * rootX₁ ^ n + c₁ * rootX₂ ^ n + c₂ * rootX₃ ^ n) :
    HasSum (fun n : ℕ ↦ (u n : ℂ) * z ^ n)
      ((u 0 : ℂ) +
        c₀ * (rootX₁ * z) / (1 - rootX₁ * z) +
        c₁ * (rootX₂ * z) / (1 - rootX₂ * z) +
        c₂ * (rootX₃ * z) / (1 - rootX₃ * z)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, mul_one]
  have hs1 : HasSum (fun n : ℕ ↦ (c₀ * (rootX₁ * z)) * (rootX₁ * z) ^ n)
      ((c₀ * (rootX₁ * z)) * (1 - rootX₁ * z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (norm_rootX₁_mul_lt_one hz)).mul_left _
  have hs2 : HasSum (fun n : ℕ ↦ (c₁ * (rootX₂ * z)) * (rootX₂ * z) ^ n)
      ((c₁ * (rootX₂ * z)) * (1 - rootX₂ * z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (norm_rootX₂_mul_lt_one hz)).mul_left _
  have hs3 : HasSum (fun n : ℕ ↦ (c₂ * (rootX₃ * z)) * (rootX₃ * z) ^ n)
      ((c₂ * (rootX₃ * z)) * (1 - rootX₃ * z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (norm_rootX₃_mul_lt_one hz)).mul_left _
  have hsum := (hs1.add hs2).add hs3
  have hfun :
      (fun n : ℕ ↦ (u (n + 1) : ℂ) * z ^ (n + 1)) =
        (fun n : ℕ ↦ (c₀ * (rootX₁ * z)) * (rootX₁ * z) ^ n +
          (c₁ * (rootX₂ * z)) * (rootX₂ * z) ^ n +
          (c₂ * (rootX₃ * z)) * (rootX₃ * z) ^ n) := by
    ext n
    rw [hbinet (n + 1) (by omega)]
    simp only [pow_succ, mul_pow]
    ring
  rw [hfun]
  convert hsum using 1
  ring

private lemma prod_one_sub_rootX₂_rootX₃ (z : ℂ) :
    (1 - rootX₂ * z) * (1 - rootX₃ * z) = 1 + 27 * z ^ 2 := by
  rw [rootX₂_def, rootX₃_def]
  calc (1 - 3 * (Real.sqrt 3 : ℂ) * Complex.I * z) *
        (1 - -(3 * (Real.sqrt 3 : ℂ) * Complex.I) * z)
      = 1 - (3 * (Real.sqrt 3 : ℂ) * Complex.I) ^ 2 * z ^ 2 := by ring
    _ = 1 - (-27) * z ^ 2 := by rw [← rootX₂_def, rootX₂_sq]
    _ = 1 + 27 * z ^ 2 := by ring

private lemma denom_abc_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    (1 - rootX₁ * z ≠ 0) ∧ (1 - rootX₂ * z ≠ 0) ∧ (1 - rootX₃ * z ≠ 0) ∧
    (27 * z - 1 ≠ 0) ∧ (27 * z ^ 2 + 1 ≠ 0) ∧ (1 - 27 * z ≠ 0) ∧ (1 + 27 * z ^ 2 ≠ 0) := by
  have h1 : 1 - rootX₁ * z ≠ 0 := fun heq ↦ absurd
    (by rw [show rootX₁ * z = 1 from by linear_combination -heq, norm_one])
    (ne_of_lt (norm_rootX₁_mul_lt_one hz))
  have h2 : 1 - rootX₂ * z ≠ 0 := fun heq ↦ absurd
    (by rw [show rootX₂ * z = 1 from by linear_combination -heq, norm_one])
    (ne_of_lt (norm_rootX₂_mul_lt_one hz))
  have h3 : 1 - rootX₃ * z ≠ 0 := fun heq ↦ absurd
    (by rw [show rootX₃ * z = 1 from by linear_combination -heq, norm_one])
    (ne_of_lt (norm_rootX₃_mul_lt_one hz))
  have h1' : 1 - 27 * z ≠ 0 := by simpa [rootX₁_def] using h1
  have h1'' : 27 * z - 1 ≠ 0 := fun h ↦ h1' (by linear_combination -h)
  have hq : 1 + 27 * z ^ 2 ≠ 0 := by
    rw [← prod_one_sub_rootX₂_rootX₃ z]; exact mul_ne_zero h2 h3
  have hq' : 27 * z ^ 2 + 1 ≠ 0 := fun h ↦ hq (by linear_combination h)
  exact ⟨h1, h2, h3, h1'', hq', h1', hq⟩

private lemma binet_pair_sum (c₁ c₂ z : ℂ) (h2 : 1 - rootX₂ * z ≠ 0)
    (h3 : 1 - rootX₃ * z ≠ 0) :
    c₁ * (rootX₂ * z) / (1 - rootX₂ * z) + c₂ * (rootX₃ * z) / (1 - rootX₃ * z) =
      ((c₁ - c₂) * (3 * (Real.sqrt 3 : ℂ) * Complex.I) * z - 27 * (c₁ + c₂) * z ^ 2) /
        (1 + 27 * z ^ 2) := by
  rw [div_add_div _ _ h2 h3, ← prod_one_sub_rootX₂_rootX₃ z]
  congr 1
  have hmul : rootX₂ * rootX₃ = 27 := by
    rw [rootX₃_def, ← rootX₂_def, mul_neg, ← sq, rootX₂_sq]
    norm_num
  calc c₁ * (rootX₂ * z) * (1 - rootX₃ * z) + (1 - rootX₂ * z) * (c₂ * (rootX₃ * z))
      = (c₁ * rootX₂ + c₂ * rootX₃) * z - (c₁ + c₂) * (rootX₂ * rootX₃) * z ^ 2 := by ring
    _ = ((c₁ - c₂) * (3 * (Real.sqrt 3 : ℂ) * Complex.I) * z - 27 * (c₁ + c₂) * z ^ 2) := by
        rw [hmul, rootX₂_def, rootX₃_def]; ring

private lemma sqrt3_sq_complex : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma hasSum_ofReal_generating {u : ℕ → ℕ} {x s : ℝ}
    (hc : HasSum (fun n : ℕ ↦ (u n : ℂ) * (x : ℂ) ^ n) (s : ℂ)) :
    HasSum (fun n : ℕ ↦ (u n : ℝ) * x ^ n) s := by
  refine Complex.hasSum_ofReal.mp ?_
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using hc

/-- Analytic generating function for `C_A` (`g_{000}`, Section 1, Corollary, line 219) over `ℂ`
for `‖z‖ < 1 / 27`. -/
theorem hasSum_countA_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countA n : ℂ) * z ^ n)
      ((162 * z ^ 3 - 9 * z ^ 2 + 24 * z - 1) / ((27 * z - 1) * (27 * z ^ 2 + 1))) := by
  have hs := hasSum_binet_shift hz (fun _ hn ↦ countA_binet hn)
  obtain ⟨_, h2, h3, h1'', hq', h1', hq⟩ := denom_abc_ne_zero hz
  have hval :
      ((countA 0 : ℂ) + (1 / 9 : ℂ) * (rootX₁ * z) / (1 - rootX₁ * z) +
        (1 / 3 : ℂ) * (rootX₂ * z) / (1 - rootX₂ * z) +
        (1 / 3 : ℂ) * (rootX₃ * z) / (1 - rootX₃ * z)) =
      (162 * z ^ 3 - 9 * z ^ 2 + 24 * z - 1) / ((27 * z - 1) * (27 * z ^ 2 + 1)) := by
    rw [add_assoc (_ + _), binet_pair_sum (1 / 3) (1 / 3) z h2 h3, countA_zero, Nat.cast_one,
      rootX₁_def]
    field_simp [h1', hq, h1'', hq']; ring
  rwa [hval] at hs

/-- Analytic generating function for `C_A` (`g_{000}`, Section 1, Corollary, line 219) over `ℝ`
for `|x| < 1 / 27`. -/
theorem hasSum_countA_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countA n : ℝ) * x ^ n)
      ((162 * x ^ 3 - 9 * x ^ 2 + 24 * x - 1) / ((27 * x - 1) * (27 * x ^ 2 + 1))) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_countA_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{000}(x)` (Section 1, Corollary, line 219) for `|x| < 1 / 27`. -/
theorem tsum_countA_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (countA n : ℝ) * x ^ n =
      (162 * x ^ 3 - 9 * x ^ 2 + 24 * x - 1) / ((27 * x - 1) * (27 * x ^ 2 + 1)) :=
  (hasSum_countA_generating hx).tsum_eq

/-- Partial-fraction analytic generating function for `C_A` (`g_{000}`, Section 1, Corollary,
line 219) over `ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_countA_generating_partialFraction_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countA n : ℂ) * z ^ n)
      (1 / (9 * (1 - 27 * z)) + 2 * (4 + 27 * z ^ 2) / (9 * (1 + 27 * z ^ 2))) := by
  have hs := hasSum_countA_generating_complex hz
  obtain ⟨_, _, _, h1'', hq', h1', hq⟩ := denom_abc_ne_zero hz
  have hval :
      (162 * z ^ 3 - 9 * z ^ 2 + 24 * z - 1) / ((27 * z - 1) * (27 * z ^ 2 + 1)) =
        1 / (9 * (1 - 27 * z)) + 2 * (4 + 27 * z ^ 2) / (9 * (1 + 27 * z ^ 2)) := by
    have hd1 : (27 * z - 1) * (27 * z ^ 2 + 1) ≠ 0 := mul_ne_zero h1'' hq'
    have hd2 : (9 : ℂ) * (1 - 27 * z) ≠ 0 := mul_ne_zero (by norm_num) h1'
    have hd3 : (9 : ℂ) * (1 + 27 * z ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hq
    rw [div_add_div _ _ hd2 hd3, div_eq_div_iff hd1 (mul_ne_zero hd2 hd3)]
    ring
  rwa [hval] at hs

/-- Partial-fraction analytic generating function for `C_A` (`g_{000}`, Section 1, Corollary,
line 219) over `ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_countA_generating_partialFraction {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countA n : ℝ) * x ^ n)
      (1 / (9 * (1 - 27 * x)) + 2 * (4 + 27 * x ^ 2) / (9 * (1 + 27 * x ^ 2))) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_countA_generating_partialFraction_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- Partial-fraction `tsum` form of `g_{000}(x)` (Section 1, Corollary, line 219) for
`|x| < 1 / 27`. -/
theorem tsum_countA_generating_partialFraction {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (countA n : ℝ) * x ^ n =
      1 / (9 * (1 - 27 * x)) + 2 * (4 + 27 * x ^ 2) / (9 * (1 + 27 * x ^ 2)) :=
  (hasSum_countA_generating_partialFraction hx).tsum_eq

/-- Analytic generating function for `C_B` (`g_{111}`, Section 1, Corollary, line 220) over `ℂ`
for `‖z‖ < 1 / 27`. -/
theorem hasSum_countB_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countB n : ℂ) * z ^ n)
      ((6 * z * (27 * z ^ 2 + 12 * z - 1)) / ((27 * z - 1) * (27 * z ^ 2 + 1))) := by
  have hs := hasSum_binet_shift hz (c₀ := 1 / 9)
    (c₁ := -((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    (c₂ := -((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    (fun _ hn ↦ by rw [countB_binet hn]; ring)
  obtain ⟨_, h2, h3, h1'', hq', h1', hq⟩ := denom_abc_ne_zero hz
  have hcoeff :
      (-((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6) -
          -((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6)) *
        (3 * (Real.sqrt 3 : ℂ) * Complex.I) = 3 := by
    calc (-((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6) -
            -((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6)) *
          (3 * (Real.sqrt 3 : ℂ) * Complex.I)
        = -(Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) := by ring
      _ = 3 := by rw [Complex.I_sq, sqrt3_sq_complex]; norm_num
  have hval :
      ((countB 0 : ℂ) + (1 / 9 : ℂ) * (rootX₁ * z) / (1 - rootX₁ * z) +
        (-((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6)) * (rootX₂ * z) / (1 - rootX₂ * z) +
        (-((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6)) * (rootX₃ * z) / (1 - rootX₃ * z)) =
      (6 * z * (27 * z ^ 2 + 12 * z - 1)) / ((27 * z - 1) * (27 * z ^ 2 + 1)) := by
    rw [add_assoc (_ + _), binet_pair_sum _ _ z h2 h3, hcoeff, countB_zero, Nat.cast_zero,
      rootX₁_def]
    field_simp [h1', hq, h1'', hq']; ring
  rwa [hval] at hs

/-- Analytic generating function for `C_B` (`g_{111}`, Section 1, Corollary, line 220) over `ℝ`
for `|x| < 1 / 27`. -/
theorem hasSum_countB_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countB n : ℝ) * x ^ n)
      ((6 * x * (27 * x ^ 2 + 12 * x - 1)) / ((27 * x - 1) * (27 * x ^ 2 + 1))) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_countB_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{111}(x)` (Section 1, Corollary, line 220) for `|x| < 1 / 27`. -/
theorem tsum_countB_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (countB n : ℝ) * x ^ n =
      (6 * x * (27 * x ^ 2 + 12 * x - 1)) / ((27 * x - 1) * (27 * x ^ 2 + 1)) :=
  (hasSum_countB_generating hx).tsum_eq

/-- Partial-fraction analytic generating function for `C_B` (`g_{111}`, Section 1, Corollary,
line 220) over `ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_countB_generating_partialFraction_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countB n : ℂ) * z ^ n)
      (1 / (9 * (1 - 27 * z)) + (54 * z ^ 2 + 27 * z - 1) / (9 * (1 + 27 * z ^ 2))) := by
  have hs := hasSum_countB_generating_complex hz
  obtain ⟨_, _, _, h1'', hq', h1', hq⟩ := denom_abc_ne_zero hz
  have hval :
      (6 * z * (27 * z ^ 2 + 12 * z - 1)) / ((27 * z - 1) * (27 * z ^ 2 + 1)) =
        1 / (9 * (1 - 27 * z)) + (54 * z ^ 2 + 27 * z - 1) / (9 * (1 + 27 * z ^ 2)) := by
    have hd1 : (27 * z - 1) * (27 * z ^ 2 + 1) ≠ 0 := mul_ne_zero h1'' hq'
    have hd2 : (9 : ℂ) * (1 - 27 * z) ≠ 0 := mul_ne_zero (by norm_num) h1'
    have hd3 : (9 : ℂ) * (1 + 27 * z ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hq
    rw [div_add_div _ _ hd2 hd3, div_eq_div_iff hd1 (mul_ne_zero hd2 hd3)]
    ring
  rwa [hval] at hs

/-- Partial-fraction analytic generating function for `C_B` (`g_{111}`, Section 1, Corollary,
line 220) over `ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_countB_generating_partialFraction {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countB n : ℝ) * x ^ n)
      (1 / (9 * (1 - 27 * x)) + (54 * x ^ 2 + 27 * x - 1) / (9 * (1 + 27 * x ^ 2))) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_countB_generating_partialFraction_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- Partial-fraction `tsum` form of `g_{111}(x)` (Section 1, Corollary, line 220) for
`|x| < 1 / 27`. -/
theorem tsum_countB_generating_partialFraction {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (countB n : ℝ) * x ^ n =
      1 / (9 * (1 - 27 * x)) + (54 * x ^ 2 + 27 * x - 1) / (9 * (1 + 27 * x ^ 2)) :=
  (hasSum_countB_generating_partialFraction hx).tsum_eq

/-- Analytic generating function for `C_C` (`g_{222}`, Section 1, Corollary, line 221) over `ℂ`
for `‖z‖ < 1 / 27`. -/
theorem hasSum_countC_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countC n : ℂ) * z ^ n)
      ((18 * z ^ 2 * (5 - 9 * z)) / ((1 - 27 * z) * (1 + 27 * z ^ 2))) := by
  have hs := hasSum_binet_shift hz (c₀ := 1 / 9)
    (c₁ := -((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    (c₂ := -((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    (fun _ hn ↦ by rw [countC_binet hn]; ring)
  obtain ⟨_, h2, h3, _, _, h1', hq⟩ := denom_abc_ne_zero hz
  have hcoeff :
      (-((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6) -
          -((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6)) *
        (3 * (Real.sqrt 3 : ℂ) * Complex.I) = -3 := by
    calc (-((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6) -
            -((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6)) *
          (3 * (Real.sqrt 3 : ℂ) * Complex.I)
        = Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 := by ring
      _ = -3 := by rw [Complex.I_sq, sqrt3_sq_complex]; norm_num
  have hval :
      ((countC 0 : ℂ) + (1 / 9 : ℂ) * (rootX₁ * z) / (1 - rootX₁ * z) +
        (-((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6)) * (rootX₂ * z) / (1 - rootX₂ * z) +
        (-((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6)) * (rootX₃ * z) / (1 - rootX₃ * z)) =
      (18 * z ^ 2 * (5 - 9 * z)) / ((1 - 27 * z) * (1 + 27 * z ^ 2)) := by
    rw [add_assoc (_ + _), binet_pair_sum _ _ z h2 h3, hcoeff, countC_zero, Nat.cast_zero,
      rootX₁_def]
    field_simp [h1', hq]; ring
  rwa [hval] at hs

/-- Analytic generating function for `C_C` (`g_{222}`, Section 1, Corollary, line 221) over `ℝ`
for `|x| < 1 / 27`. -/
theorem hasSum_countC_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countC n : ℝ) * x ^ n)
      ((18 * x ^ 2 * (5 - 9 * x)) / ((1 - 27 * x) * (1 + 27 * x ^ 2))) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_countC_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{222}(x)` (Section 1, Corollary, line 221) for `|x| < 1 / 27`. -/
theorem tsum_countC_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (countC n : ℝ) * x ^ n =
      (18 * x ^ 2 * (5 - 9 * x)) / ((1 - 27 * x) * (1 + 27 * x ^ 2)) :=
  (hasSum_countC_generating hx).tsum_eq

/-- Partial-fraction analytic generating function for `C_C` (`g_{222}`, Section 1, Corollary,
line 221) over `ℂ` for `‖z‖ < 1 / 27`. -/
theorem hasSum_countC_generating_partialFraction_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countC n : ℂ) * z ^ n)
      (1 / (9 * (1 - 27 * z)) + (54 * z ^ 2 - 27 * z - 1) / (9 * (1 + 27 * z ^ 2))) := by
  have hs := hasSum_countC_generating_complex hz
  obtain ⟨_, _, _, _, _, h1', hq⟩ := denom_abc_ne_zero hz
  have hval :
      (18 * z ^ 2 * (5 - 9 * z)) / ((1 - 27 * z) * (1 + 27 * z ^ 2)) =
        1 / (9 * (1 - 27 * z)) + (54 * z ^ 2 - 27 * z - 1) / (9 * (1 + 27 * z ^ 2)) := by
    have hd1 : (1 - 27 * z) * (1 + 27 * z ^ 2) ≠ 0 := mul_ne_zero h1' hq
    have hd2 : (9 : ℂ) * (1 - 27 * z) ≠ 0 := mul_ne_zero (by norm_num) h1'
    have hd3 : (9 : ℂ) * (1 + 27 * z ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hq
    rw [div_add_div _ _ hd2 hd3, div_eq_div_iff hd1 (mul_ne_zero hd2 hd3)]
    ring
  rwa [hval] at hs

/-- Partial-fraction analytic generating function for `C_C` (`g_{222}`, Section 1, Corollary,
line 221) over `ℝ` for `|x| < 1 / 27`. -/
theorem hasSum_countC_generating_partialFraction {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countC n : ℝ) * x ^ n)
      (1 / (9 * (1 - 27 * x)) + (54 * x ^ 2 - 27 * x - 1) / (9 * (1 + 27 * x ^ 2))) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_countC_generating_partialFraction_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- Partial-fraction `tsum` form of `g_{222}(x)` (Section 1, Corollary, line 221) for
`|x| < 1 / 27`. -/
theorem tsum_countC_generating_partialFraction {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (countC n : ℝ) * x ^ n =
      1 / (9 * (1 - 27 * x)) + (54 * x ^ 2 - 27 * x - 1) / (9 * (1 + 27 * x ^ 2)) :=
  (hasSum_countC_generating_partialFraction hx).tsum_eq

/-- Analytic generating function for `C_D` (`g_{210}`, Section 1, Corollary, line 222) over `ℂ`
for `‖z‖ < 1 / 27`. -/
theorem hasSum_countD_generating_complex {z : ℂ} (hz : ‖z‖ < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countD n : ℂ) * z ^ n) ((18 * z) / (1 - 27 * z)) := by
  have hs := hasSum_binet_shift hz (c₀ := 2 / 3) (c₁ := 0) (c₂ := 0)
    (fun _ hn ↦ by rw [countD_binet hn]; ring)
  obtain ⟨h1, _, _, _, _, h1', _⟩ := denom_abc_ne_zero hz
  have hval :
      ((countD 0 : ℂ) + (2 / 3 : ℂ) * (rootX₁ * z) / (1 - rootX₁ * z) +
        0 * (rootX₂ * z) / (1 - rootX₂ * z) + 0 * (rootX₃ * z) / (1 - rootX₃ * z)) =
      (18 * z) / (1 - 27 * z) := by
    rw [countD_zero, Nat.cast_zero, rootX₁_def]; field_simp [h1', h1]; ring
  rwa [hval] at hs

/-- Analytic generating function for `C_D` (`g_{210}`, Section 1, Corollary, line 222) over `ℝ`
for `|x| < 1 / 27`. -/
theorem hasSum_countD_generating {x : ℝ} (hx : |x| < 1 / 27) :
    HasSum (fun n : ℕ ↦ (countD n : ℝ) * x ^ n) ((18 * x) / (1 - 27 * x)) := by
  refine hasSum_ofReal_generating ?_
  simpa using hasSum_countD_generating_complex
    (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)

/-- `tsum` form of `g_{210}(x)` (Section 1, Corollary, line 222) for `|x| < 1 / 27`. -/
theorem tsum_countD_generating {x : ℝ} (hx : |x| < 1 / 27) :
    ∑' n : ℕ, (countD n : ℝ) * x ^ n = (18 * x) / (1 - 27 * x) :=
  (hasSum_countD_generating hx).tsum_eq

end

end Papers.arxiv_2512_22362
