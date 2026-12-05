module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18434.RadicalAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Comparison and Exponential Improvement of Relaxation Bounds

This module formalizes the positivity and adequacy of the structured dyadic eigenvector parameter
choice (`Proposition 13.1`), the asymptotic comparison between the previous multivariate bound and
the optimal degree-`3` univariate bound (`Section 9`), and the exponential divergence of the
structured even-degree multivariate bound above the univariate bound (`Lemma 13.2` and
`Corollary 14.1`). All declarations are proved from standard Lean axioms.

## Source correspondence

- Section 9: `isEquivalent_prevMultBound_sub_univariate`,
  `tendsto_prevMultBound_sub_univariate_zero`, and `eventually_univariate_lt_prevMultBound`.
- Section 13, Proposition 13.1: `newD_pos`, `newD_suboptY_pos`, `newN_pos`, `newN_suboptY_pos`,
  and `newMultBound_pos`.
- Section 13, Lemma 13.2: `isEquivalent_newMultBound_sub_univariate`.
- Section 14, Corollary 14.1: `one_lt_nine_div_eight`,
  `tendsto_newMultBound_sub_univariate_atTop`, and `eventually_univariate_lt_newMultBound`.
-/

namespace Papers.arxiv_2507_18434

open Asymptotics Filter

public section

noncomputable section

/-! ### Closed-form power rewrites and positivity for `newD` and `newN` -/

private theorem zpow_linear_eq {b : ℝ} (hb : b ≠ 0) (c k : ℤ) (m : ℕ) :
    b ^ (c + k * (m : ℤ)) = b ^ c * (b ^ m) ^ k := by
  rw [zpow_add₀ hb, mul_comm k (m : ℤ), zpow_mul, zpow_natCast]

private theorem zpow_shift_eq {b : ℝ} (hb : b ≠ 0) (c : ℤ) (m : ℕ) :
    b ^ (c + (m : ℤ)) = b ^ c * b ^ m := by
  rw [zpow_add₀ hb, zpow_natCast]

private theorem zpow_mul_natCast_eq (b : ℝ) (k : ℤ) (m : ℕ) :
    b ^ (k * (m : ℤ)) = (b ^ m) ^ k := by
  rw [mul_comm k (m : ℤ), zpow_mul, zpow_natCast]

private theorem newD0_eq_pow (m : ℕ) :
    newD m 0 =
      4 * ((2 : ℝ) ^ m) ^ 4 - ((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ 3 +
        ((1 / 16 : ℝ) * (m : ℝ) ^ 2 + (1 / 8 : ℝ) * (m : ℝ) - 149 / 48) * ((2 : ℝ) ^ m) ^ 2 +
        (14 / 3 : ℝ) * ((2 : ℝ) ^ m * (3 : ℝ) ^ m) + 4 * (2 : ℝ) ^ m - 6 * ((3 : ℝ) ^ m) ^ 2 -
        (8 / 3 : ℝ) * (3 : ℝ) ^ m + (m : ℝ) - 1 / 12 := by
  rw [newD_apply]
  simp only [zpow_linear_eq two_ne_zero, zpow_linear_eq three_ne_zero,
    zpow_shift_eq two_ne_zero, zpow_shift_eq three_ne_zero,
    zpow_shift_eq (by norm_num : (4 : ℝ) ≠ 0), zpow_mul_natCast_eq, zpow_natCast]
  have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
  rw [h4]
  set A := (2 : ℝ) ^ m
  set B := (3 : ℝ) ^ m
  norm_num
  ring

private theorem newD1_eq_pow (m : ℕ) :
    newD1 m =
      4 * ((2 : ℝ) ^ m) ^ 2 - (1 / 2 : ℝ) * ((m : ℝ) + 3) * (2 : ℝ) ^ m - 2 * (m : ℝ) - 3 := by
  rw [newD1_apply]
  simp only [zpow_linear_eq two_ne_zero, zpow_shift_eq two_ne_zero]
  set A := (2 : ℝ) ^ m
  norm_num
  ring

private theorem newN0_eq_pow (m : ℕ) :
    newN m 0 =
      8 * ((2 : ℝ) ^ m) ^ 6 - 2 * ((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ 5 +
        ((1 / 8 : ℝ) * (m : ℝ) ^ 2 + (1 / 4 : ℝ) * (m : ℝ) + 193 / 40) * ((2 : ℝ) ^ m) ^ 4 +
        (28 / 3 : ℝ) * (((2 : ℝ) ^ m) ^ 3 * (3 : ℝ) ^ m) +
        ((m : ℝ) + 79 / 8) * ((2 : ℝ) ^ m) ^ 3 -
        18 * (((2 : ℝ) ^ m) ^ 2 * ((3 : ℝ) ^ m) ^ 2) -
        ((7 / 12 : ℝ) * (m : ℝ) + 217 / 12) * (((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m) +
        (-(1 / 16 : ℝ) * (m : ℝ) ^ 2 - (1 / 8 : ℝ) * (m : ℝ) + 149 / 48) * ((2 : ℝ) ^ m) ^ 2 +
        ((3 / 2 : ℝ) * (m : ℝ) + 3) * ((2 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ 2) -
        (107 / 10 : ℝ) * ((2 : ℝ) ^ m * (3 : ℝ) ^ m) - 4 * (2 : ℝ) ^ m +
        12 * ((3 : ℝ) ^ m) ^ 2 + (8 / 3 : ℝ) * (3 : ℝ) ^ m - (m : ℝ) + 1 / 12 := by
  rw [newN_apply]
  simp only [zpow_linear_eq two_ne_zero, zpow_linear_eq three_ne_zero,
    zpow_linear_eq (by norm_num : (6 : ℝ) ≠ 0), zpow_shift_eq two_ne_zero,
    zpow_shift_eq three_ne_zero, zpow_shift_eq (by norm_num : (6 : ℝ) ≠ 0),
    zpow_mul_natCast_eq, zpow_natCast]
  have h6 : (6 : ℝ) ^ m = (2 : ℝ) ^ m * (3 : ℝ) ^ m := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
  rw [h6]
  set A := (2 : ℝ) ^ m
  set B := (3 : ℝ) ^ m
  norm_num
  ring

private theorem newN1_eq_pow (m : ℕ) :
    newN1 m =
      8 * ((2 : ℝ) ^ m) ^ 4 - ((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ 3 - 4 * ((2 : ℝ) ^ m) ^ 2 +
        (14 / 3 : ℝ) * ((2 : ℝ) ^ m * (3 : ℝ) ^ m) +
        (1 / 2 : ℝ) * ((m : ℝ) + 3) * (2 : ℝ) ^ m - 12 * ((3 : ℝ) ^ m) ^ 2 + 2 * (m : ℝ) + 3 := by
  rw [newN1_apply]
  simp only [zpow_linear_eq two_ne_zero, zpow_linear_eq three_ne_zero,
    zpow_shift_eq two_ne_zero, zpow_shift_eq three_ne_zero, zpow_mul_natCast_eq, zpow_natCast]
  set A := (2 : ℝ) ^ m
  set B := (3 : ℝ) ^ m
  norm_num
  ring

private theorem newN2_eq_pow (m : ℕ) :
    newN2 m = 2 * ((2 : ℝ) ^ m) ^ 2 - 2 * (m : ℝ) - 2 := by
  rw [newN2_apply]
  simp only [zpow_linear_eq two_ne_zero]
  set A := (2 : ℝ) ^ m
  norm_num
  ring

private theorem ten_mul_le_two_pow : ∀ {m : ℕ}, 6 ≤ m → 10 * (m : ℝ) ≤ (2 : ℝ) ^ m
  | 0, hm | 1, hm | 2, hm | 3, hm | 4, hm | 5, hm => by omega
  | 6, _ => by norm_num
  | m + 7, _ => by
    have ih := ten_mul_le_two_pow (m := m + 6) (by omega)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast at ih ⊢
    rw [pow_succ (2 : ℝ) (m + 6)]
    linarith

private theorem three_mul_nine_pow_le_sixteen_pow :
    ∀ {m : ℕ}, 6 ≤ m → 3 * ((3 : ℝ) ^ m) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 4
  | 0, hm | 1, hm | 2, hm | 3, hm | 4, hm | 5, hm => by omega
  | 6, _ => by norm_num
  | m + 7, _ => by
    have ih := three_mul_nine_pow_le_sixteen_pow (m := m + 6) (by omega)
    have h1 : ((3 : ℝ) ^ (m + 7)) ^ 2 = 9 * ((3 : ℝ) ^ (m + 6)) ^ 2 := by
      rw [pow_succ (3 : ℝ) (m + 6)]; ring
    have h2 : ((2 : ℝ) ^ (m + 7)) ^ 4 = 16 * ((2 : ℝ) ^ (m + 6)) ^ 4 := by
      rw [pow_succ (2 : ℝ) (m + 6)]; ring
    rw [h1, h2]
    linarith [sq_nonneg ((3 : ℝ) ^ (m + 6))]

private theorem eight_pow_le_nine_pow (m : ℕ) : ((2 : ℝ) ^ m) ^ 3 ≤ ((3 : ℝ) ^ m) ^ 2 := by
  have h1 : ((2 : ℝ) ^ m) ^ 3 = (8 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm m 3, pow_mul]; norm_num
  have h2 : ((3 : ℝ) ^ m) ^ 2 = (9 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
  rw [h1, h2]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

private theorem fifteen_mul_81_pow_le_144_pow :
    ∀ {m : ℕ}, 6 ≤ m → 15 * ((3 : ℝ) ^ m) ^ 4 ≤ ((2 : ℝ) ^ m) ^ 4 * ((3 : ℝ) ^ m) ^ 2
  | 0, hm | 1, hm | 2, hm | 3, hm | 4, hm | 5, hm => by omega
  | 6, _ => by norm_num
  | m + 7, _ => by
    have ih := fifteen_mul_81_pow_le_144_pow (m := m + 6) (by omega)
    have h1 : ((3 : ℝ) ^ (m + 7)) ^ 4 = 81 * ((3 : ℝ) ^ (m + 6)) ^ 4 := by
      rw [pow_succ (3 : ℝ) (m + 6)]; ring
    have h2 :
        ((2 : ℝ) ^ (m + 7)) ^ 4 * ((3 : ℝ) ^ (m + 7)) ^ 2 =
          144 * (((2 : ℝ) ^ (m + 6)) ^ 4 * ((3 : ℝ) ^ (m + 6)) ^ 2) := by
      rw [pow_succ (2 : ℝ) (m + 6), pow_succ (3 : ℝ) (m + 6)]; ring
    rw [h1, h2]
    have hnn : (0 : ℝ) ≤ ((3 : ℝ) ^ (m + 6)) ^ 4 := by positivity
    linarith

private theorem newDetD_pos_ge_six {m : ℕ} (hm6 : 6 ≤ m) :
    0 < 4 * newD m 0 * (2 * (m : ℝ)) - (newD1 m) ^ 2 := by
  rw [newD0_eq_pow, newD1_eq_pow]
  have hx6 : (6 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm6
  have h10x : 10 * (m : ℝ) ≤ (2 : ℝ) ^ m := ten_mul_le_two_pow hm6
  have h9_16 : 3 * ((3 : ℝ) ^ m) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 4 := three_mul_nine_pow_le_sixteen_pow hm6
  have hA64 : (64 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm6
  have hB729 : (729 : ℝ) ≤ (3 : ℝ) ^ m := by
    calc (729 : ℝ) = (3 : ℝ) ^ 6 := by norm_num
      _ ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm6
  set A := (2 : ℝ) ^ m
  set B := (3 : ℝ) ^ m
  set x := (m : ℝ)
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have hA3 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have hA4 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hB2 : 729 * B ≤ B ^ 2 := by nlinarith
  have hx2_A3 : (8 * x ^ 2 + 4 * x) * A ^ 3 ≤ 2 * x * A ^ 4 := by
    have hlin : 8 * x + 4 ≤ 2 * A := by linarith
    have hmul : (8 * x + 4) * (x * A ^ 3) ≤ (2 * A) * (x * A ^ 3) :=
      mul_le_mul_of_nonneg_right hlin (by positivity)
    linarith
  have hB2_term : 48 * x * B ^ 2 ≤ 16 * x * A ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left h9_16 (show 0 ≤ 16 * x by linarith)
    linarith
  have hB1_term : (64 / 3 : ℝ) * x * B ≤ x * A ^ 4 := by
    have h1 : (64 / 3 : ℝ) * B ≤ B ^ 2 := by linarith
    have h2 : B ^ 2 ≤ A ^ 4 := by linarith [sq_nonneg B]
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ x by linarith)
    linarith
  have hA2_term : (31 / 3 : ℝ) * x * A ^ 2 ≤ x * A ^ 4 := by
    have h1 : (31 / 3 : ℝ) * A ^ 2 ≤ A ^ 4 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x by linarith)
    linarith
  have hA1_term : (2 * x ^ 2 + 9) * A ≤ x * A ^ 4 := by
    have h1 : 2 * x ^ 2 + 9 ≤ x * A ^ 3 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h1 hA_pos.le
    linarith
  have h0_term : (38 / 3 : ℝ) * x + 9 ≤ x * A ^ 4 := by nlinarith
  have hid :
      4 * (4 * A ^ 4 - (x + 1) * A ^ 3 +
          ((1 / 16 : ℝ) * x ^ 2 + (1 / 8 : ℝ) * x - 149 / 48) * A ^ 2 +
          (14 / 3 : ℝ) * (A * B) + 4 * A - 6 * B ^ 2 - (8 / 3 : ℝ) * B + x - 1 / 12) *
        (2 * x) - (4 * A ^ 2 - (1 / 2 : ℝ) * (x + 3) * A - 2 * x - 3) ^ 2 =
        (32 * x - 16) * A ^ 4 - (8 * x ^ 2 + 4 * x) * A ^ 3 + 12 * A ^ 3 +
          ((1 / 2 : ℝ) * x ^ 3 + (3 / 4 : ℝ) * x ^ 2 + 87 / 4) * A ^ 2 -
          (31 / 3 : ℝ) * x * A ^ 2 + (112 / 3 : ℝ) * x * A * B + 23 * x * A -
          (2 * x ^ 2 + 9) * A - 48 * x * B ^ 2 - (64 / 3 : ℝ) * x * B +
          4 * x ^ 2 - ((38 / 3 : ℝ) * x + 9) := by
    ring
  rw [hid]
  have hmain : 24 * x * A ^ 4 ≤ (32 * x - 16) * A ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpos_extra :
      0 ≤ 12 * A ^ 3 + ((1 / 2 : ℝ) * x ^ 3 + (3 / 4 : ℝ) * x ^ 2 + 87 / 4) * A ^ 2 +
        (112 / 3 : ℝ) * x * A * B + 23 * x * A + 4 * x ^ 2 := by
    positivity
  linarith [pow_pos hA_pos 4]

private theorem newDetD_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < 4 * newD m 0 * (2 * (m : ℝ)) - (newD1 m) ^ 2 := by
  rcases m with _ | _ | _ | _ | _ | _ | m'
  · omega
  · rw [newD0_eq_pow, newD1_eq_pow]; norm_num
  · rw [newD0_eq_pow, newD1_eq_pow]; norm_num
  · rw [newD0_eq_pow, newD1_eq_pow]; norm_num
  · rw [newD0_eq_pow, newD1_eq_pow]; norm_num
  · rw [newD0_eq_pow, newD1_eq_pow]; norm_num
  · exact newDetD_pos_ge_six (by omega)

/-- Strict positivity of `newD m y` for `1 ≤ m` and every `y : ℝ`. -/
theorem newD_pos {m : ℕ} (hm : 1 ≤ m) (y : ℝ) : 0 < newD m y := by
  have hdet : 0 < 4 * newD m 0 * (2 * (m : ℝ)) - (newD1 m) ^ 2 := newDetD_pos hm
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hid :
      4 * (2 * (m : ℝ)) * newD m y =
        (2 * (2 * (m : ℝ)) * y + newD1 m) ^ 2 +
          (4 * newD m 0 * (2 * (m : ℝ)) - (newD1 m) ^ 2) := by
    rw [newD_eq_quad]
    ring
  have hpos : 0 < 4 * (2 * (m : ℝ)) * newD m y := by
    rw [hid]
    nlinarith [sq_nonneg (2 * (2 * (m : ℝ)) * y + newD1 m)]
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Proposition 13.1 (denominator part): strict positivity of `newD m (suboptY m)` for `1 ≤ m`. -/
theorem newD_suboptY_pos {m : ℕ} (hm : 1 ≤ m) : 0 < newD m (suboptY m) :=
  newD_pos hm (suboptY m)

private theorem newDetN_pos_ge_six {m : ℕ} (hm6 : 6 ≤ m) :
    0 < 4 * newN m 0 * newN2 m - (newN1 m) ^ 2 := by
  rw [newN0_eq_pow, newN1_eq_pow, newN2_eq_pow]
  have hx6 : (6 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm6
  have h10x : 10 * (m : ℝ) ≤ (2 : ℝ) ^ m := ten_mul_le_two_pow hm6
  have h89 : ((2 : ℝ) ^ m) ^ 3 ≤ ((3 : ℝ) ^ m) ^ 2 := eight_pow_le_nine_pow m
  have h81_144 : 15 * ((3 : ℝ) ^ m) ^ 4 ≤ ((2 : ℝ) ^ m) ^ 4 * ((3 : ℝ) ^ m) ^ 2 :=
    fifteen_mul_81_pow_le_144_pow hm6
  have hA64 : (64 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm6
  have hB729 : (729 : ℝ) ≤ (3 : ℝ) ^ m := by
    calc (729 : ℝ) = (3 : ℝ) ^ 6 := by norm_num
      _ ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm6
  set A := (2 : ℝ) ^ m
  set B := (3 : ℝ) ^ m
  set x := (m : ℝ)
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hx_pos : 0 < x := by linarith
  have hB4_nn : 0 ≤ B ^ 4 := by positivity
  have hx2_le : 100 * x ^ 2 ≤ A ^ 2 := by nlinarith only [hx_pos, h10x]
  have hx3_le : 1000 * x ^ 3 ≤ B ^ 2 := by
    have h1 : 1000 * x ^ 3 ≤ A ^ 3 := by
      have hmul := mul_le_mul h10x hx2_le (by positivity) (by positivity)
      linarith
    linarith
  have hA_le_A2 : 64 * A ≤ A ^ 2 := by nlinarith only [hA64]
  have hA2_le_A3 : 64 * A ^ 2 ≤ A ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hA64 (sq_nonneg A)
    linarith
  have hA3_le_A4 : 64 * A ^ 3 ≤ A ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hA64 (show 0 ≤ A ^ 3 by positivity)
    linarith
  have hB_le_B2 : 729 * B ≤ B ^ 2 := by nlinarith only [hB729]
  have hb1 : 144 * B ^ 4 ≤ 10 * (A ^ 4 * B ^ 2) := by linarith
  have hb2 : 64 * x * A ^ 6 ≤ 7 * (A ^ 4 * B ^ 2) := by
    have h1 : 64 * x * A ^ 3 ≤ 7 * A ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right (show 64 * x ≤ 7 * A by linarith)
        (show 0 ≤ A ^ 3 by positivity)
      linarith
    have hmul2 := mul_le_mul h1 h89 (by positivity) (by positivity)
    linarith
  have hb3 : 12 * x * (A ^ 3 * B ^ 2) ≤ 2 * (A ^ 4 * B ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right (show 12 * x ≤ 2 * A by linarith)
      (show 0 ≤ A ^ 3 * B ^ 2 by positivity)
    linarith
  have hb4 : (406 / 3 : ℝ) * (A ^ 4 * B) ≤ A ^ 4 * B ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (show (406 / 3 : ℝ) * B ≤ B ^ 2 by linarith)
      (show 0 ≤ A ^ 4 by positivity)
    linarith
  have hb5 :
      (x ^ 3 + (5 / 2 : ℝ) * x ^ 2 + (348 / 5 : ℝ) * x + 2243 / 30) * A ^ 4 ≤
        A ^ 4 * B ^ 2 := by
    have hpoly : x ^ 3 + (5 / 2 : ℝ) * x ^ 2 + (348 / 5 : ℝ) * x + 2243 / 30 ≤ 150 * x ^ 3 := by
      have hx2 : x ^ 2 ≤ x ^ 3 := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ x by linarith) (sq_nonneg x)
        linarith
      have hx1 : x ≤ x ^ 2 := by nlinarith only [hx6]
      linarith
    have hmul := mul_le_mul_of_nonneg_right (hpoly.trans (by linarith : 150 * x ^ 3 ≤ B ^ 2))
      (show 0 ≤ A ^ 4 by positivity)
    linarith
  have hb6 :
      ((224 / 3 : ℝ) * x + 1844 / 15) * (A ^ 3 * B) ≤ A ^ 4 * B ^ 2 := by
    have hlin : (224 / 3 : ℝ) * x + 1844 / 15 ≤ 10 * A := by linarith
    have h1 : ((224 / 3 : ℝ) * x + 1844 / 15) * A ^ 3 ≤ 10 * A ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hlin (show 0 ≤ A ^ 3 by positivity)
      linarith
    have hmul2 := mul_le_mul h1 (show B ≤ (1 / 10 : ℝ) * B ^ 2 by linarith)
      (by positivity) (by positivity)
    linarith
  have hb7 :
      (12 * x ^ 2 + 24 * x) * (A * B ^ 2) + (48 * x + 24) * B ^ 2 ≤ A ^ 4 * B ^ 2 := by
    have hlin : (12 * x ^ 2 + 24 * x) * A + (48 * x + 24) ≤ A ^ 4 := by
      have h1 : 12 * x ^ 2 + 24 * x ≤ A ^ 2 := by nlinarith only [hx6, hx2_le]
      have hmul := mul_le_mul_of_nonneg_right h1 hA_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_right hlin (sq_nonneg B)
    linarith
  have hb8 :
      (4 * x ^ 2 + 73 * x + 93) * A ^ 3 + ((52 / 3 : ℝ) * x + 29 / 12) * A ^ 2 +
        2 * x ^ 2 * A + ((64 / 3 : ℝ) * x + 64 / 3) * B + (14 / 3 : ℝ) * x + 29 / 3 ≤
        A ^ 4 * B ^ 2 := by
    have hx1 : x ≤ x ^ 2 := by nlinarith only [hx6]
    have hx2 : x ^ 2 ≤ x ^ 3 := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ x by linarith) (sq_nonneg x)
      linarith
    have h1 : 4 * x ^ 2 + 73 * x + 93 ≤ B ^ 2 := by linarith
    have hmul1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ A ^ 3 by positivity)
    have h2 : ((52 / 3 : ℝ) * x + 29 / 12) * A ^ 2 + 2 * x ^ 2 * A ≤ A ^ 4 := by
      have ha : (52 / 3 : ℝ) * x + 29 / 12 ≤ 2 * A := by linarith
      have hm_a := mul_le_mul_of_nonneg_right ha (sq_nonneg A)
      have hm_b := mul_le_mul_of_nonneg_right hx2_le hA_pos.le
      linarith
    have hA_le_B2 : A ≤ B ^ 2 := by
      have : 64 * A ≤ A ^ 3 := by linarith
      linarith
    have hmul2 : A ^ 4 ≤ A ^ 3 * B ^ 2 := by
      have hm_c := mul_le_mul_of_nonneg_left hA_le_B2 (show 0 ≤ A ^ 3 by positivity)
      linarith
    have h3 : ((64 / 3 : ℝ) * x + 64 / 3) * B + (14 / 3 : ℝ) * x + 29 / 3 ≤ A * B ^ 2 := by
      have hb : (64 / 3 : ℝ) * B ≤ B ^ 2 := by linarith
      have hm_d := mul_le_mul_of_nonneg_left hb (show 0 ≤ x + 1 by linarith)
      have hm_e : (x + 1) * B ^ 2 ≤ (1 / 5 : ℝ) * (A * B ^ 2) := by
        have hlin : x + 1 ≤ (1 / 5 : ℝ) * A := by linarith
        have := mul_le_mul_of_nonneg_right hlin (sq_nonneg B)
        linarith
      have hm_f : (14 / 3 : ℝ) * x + 29 / 3 ≤ (1 / 5 : ℝ) * (A * B ^ 2) := by
        have hlin : (14 / 3 : ℝ) * x + 29 / 3 ≤ 10 * x := by linarith
        have h729_b2 : (729 : ℝ) ≤ B ^ 2 := by linarith
        have hm_big : 10 * x * 729 ≤ A * B ^ 2 :=
          mul_le_mul h10x h729_b2 (by norm_num) hA_pos.le
        linarith
      linarith
    have hmul3 := mul_le_mul_of_nonneg_right hA3_le_A4 (sq_nonneg B)
    have hmul4 : A * B ^ 2 ≤ A ^ 3 * B ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
    linarith
  have hid :
      4 * (8 * A ^ 6 - 2 * (x + 1) * A ^ 5 +
            ((1 / 8 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x + 193 / 40) * A ^ 4 +
            (28 / 3 : ℝ) * (A ^ 3 * B) + (x + 79 / 8) * A ^ 3 - 18 * (A ^ 2 * B ^ 2) -
            ((7 / 12 : ℝ) * x + 217 / 12) * (A ^ 2 * B) +
            (-(1 / 16 : ℝ) * x ^ 2 - (1 / 8 : ℝ) * x + 149 / 48) * A ^ 2 +
            ((3 / 2 : ℝ) * x + 3) * (A * B ^ 2) - (107 / 10 : ℝ) * (A * B) - 4 * A +
            12 * B ^ 2 + (8 / 3 : ℝ) * B - x + 1 / 12) *
          (2 * A ^ 2 - 2 * x - 2) -
        (8 * A ^ 4 - (x + 1) * A ^ 3 - 4 * A ^ 2 + (14 / 3 : ℝ) * (A * B) +
          (1 / 2 : ℝ) * (x + 3) * A - 12 * B ^ 2 + 2 * x + 3) ^ 2 =
        48 * (A ^ 4 * B ^ 2) +
          ((188 / 5 : ℝ) * A ^ 6 + (16 * x ^ 2 + 24 * x + 63) * A ^ 5 +
            (14 / 3 : ℝ) * x * (A ^ 4 * B) + ((1296 / 9 : ℝ) * x + 1100 / 9) * (A ^ 2 * B ^ 2) +
            ((14 / 3 : ℝ) * x ^ 2 + (434 / 3 : ℝ) * x + 152) * (A ^ 2 * B) +
            ((1 / 2 : ℝ) * x ^ 3 + (5 / 4 : ℝ) * x ^ 2) * A ^ 2 + 112 * (A * B ^ 3) +
            12 * (A * B ^ 2) + ((1004 / 15 : ℝ) * x + 288 / 5) * (A * B) +
            (23 * x + 23) * A + 4 * x ^ 2) -
          144 * B ^ 4 - 64 * x * A ^ 6 - 12 * x * (A ^ 3 * B ^ 2) -
          (406 / 3 : ℝ) * (A ^ 4 * B) -
          (x ^ 3 + (5 / 2 : ℝ) * x ^ 2 + (348 / 5 : ℝ) * x + 2243 / 30) * A ^ 4 -
          ((224 / 3 : ℝ) * x + 1844 / 15) * (A ^ 3 * B) -
          ((12 * x ^ 2 + 24 * x) * (A * B ^ 2) + (48 * x + 24) * B ^ 2) -
          ((4 * x ^ 2 + 73 * x + 93) * A ^ 3 + ((52 / 3 : ℝ) * x + 29 / 12) * A ^ 2 +
            2 * x ^ 2 * A + ((64 / 3 : ℝ) * x + 64 / 3) * B + (14 / 3 : ℝ) * x + 29 / 3) := by
    ring
  rw [hid]
  have hpos_extra :
      0 ≤ (188 / 5 : ℝ) * A ^ 6 + (16 * x ^ 2 + 24 * x + 63) * A ^ 5 +
        (14 / 3 : ℝ) * x * (A ^ 4 * B) + ((1296 / 9 : ℝ) * x + 1100 / 9) * (A ^ 2 * B ^ 2) +
        ((14 / 3 : ℝ) * x ^ 2 + (434 / 3 : ℝ) * x + 152) * (A ^ 2 * B) +
        ((1 / 2 : ℝ) * x ^ 3 + (5 / 4 : ℝ) * x ^ 2) * A ^ 2 + 112 * (A * B ^ 3) +
        12 * (A * B ^ 2) + ((1004 / 15 : ℝ) * x + 288 / 5) * (A * B) +
        (23 * x + 23) * A + 4 * x ^ 2 := by
    positivity
  have h144_pos : 0 < A ^ 4 * B ^ 2 := by positivity
  linarith

private theorem newDetN_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < 4 * newN m 0 * newN2 m - (newN1 m) ^ 2 := by
  rcases m with _ | _ | _ | _ | _ | _ | m'
  · omega
  · rw [newN0_eq_pow, newN1_eq_pow, newN2_eq_pow]; norm_num
  · rw [newN0_eq_pow, newN1_eq_pow, newN2_eq_pow]; norm_num
  · rw [newN0_eq_pow, newN1_eq_pow, newN2_eq_pow]; norm_num
  · rw [newN0_eq_pow, newN1_eq_pow, newN2_eq_pow]; norm_num
  · rw [newN0_eq_pow, newN1_eq_pow, newN2_eq_pow]; norm_num
  · exact newDetN_pos_ge_six (by omega)

private theorem newN2_pos {m : ℕ} (hm : 1 ≤ m) : 0 < newN2 m := by
  rw [newN2_eq_pow]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num
  · have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
    nlinarith

/-- Strict positivity of `newN m y` for `1 ≤ m` and every `y : ℝ`. -/
theorem newN_pos {m : ℕ} (hm : 1 ≤ m) (y : ℝ) : 0 < newN m y := by
  have hdet : 0 < 4 * newN m 0 * newN2 m - (newN1 m) ^ 2 := newDetN_pos hm
  have hn2 : 0 < newN2 m := newN2_pos hm
  have hid :
      4 * newN2 m * newN m y =
        (2 * newN2 m * y + newN1 m) ^ 2 + (4 * newN m 0 * newN2 m - (newN1 m) ^ 2) := by
    rw [newN_eq_quad]
    ring
  have hpos : 0 < 4 * newN2 m * newN m y := by
    rw [hid]
    nlinarith [sq_nonneg (2 * newN2 m * y + newN1 m)]
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Proposition 13.1 (numerator part): strict positivity of `newN m (suboptY m)` for `1 ≤ m`. -/
theorem newN_suboptY_pos {m : ℕ} (hm : 1 ≤ m) : 0 < newN m (suboptY m) :=
  newN_pos hm (suboptY m)

/-- Strict positivity of `newMultBound m` for `1 ≤ m`. -/
theorem newMultBound_pos {m : ℕ} (hm : 1 ≤ m) : 0 < newMultBound m := by
  rw [newMultBound_apply]
  exact div_pos (newN_suboptY_pos hm) (newD_suboptY_pos hm)


private def stepC1R1Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(2187 / 512, 5, 3, 0), (-67797 / 2048, 4, 3, 0), (85293 / 1024, 3, 3, 0),
   (-137781 / 2048, 2, 3, 0), (-2187 / 256, 5, 2, 0), (21141 / 512, 4, 2, 0),
   (-21141 / 512, 3, 2, 0), (-15309 / 512, 2, 2, 0), (19683 / 512, 1, 2, 0),
   (-243 / 32, 6, 1, 1), (2187 / 128, 5, 1, 1), (14823 / 128, 4, 1, 1), (-57105 / 128, 3, 1, 1),
   (65853 / 128, 2, 1, 1), (-12393 / 64, 1, 1, 1), (2187 / 128, 5, 1, 0),
   (-12393 / 128, 4, 1, 0), (6561 / 32, 3, 1, 0), (-24057 / 128, 2, 1, 0),
   (8019 / 128, 1, 1, 0), (81 / 16, 6, 0, 1), (243 / 16, 5, 0, 1), (-1377 / 16, 4, 0, 1),
   (567 / 32, 3, 0, 1), (6561 / 32, 2, 0, 1), (-7209 / 32, 1, 0, 1), (2187 / 32, 0, 0, 1),
   (-81 / 4, 6, 0, 0), (3321 / 32, 5, 0, 0), (-1701 / 8, 4, 0, 0), (7695 / 32, 3, 0, 0),
   (-5751 / 32, 2, 0, 0), (729 / 8, 1, 0, 0), (-729 / 32, 0, 0, 0)]

private def stepC1R2Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(27 / 8, 7, 1, 1), (675 / 32, 6, 1, 1), (-2727 / 16, 5, 1, 1), (5157 / 16, 4, 1, 1),
   (-999 / 8, 3, 1, 1), (-7749 / 32, 2, 1, 1), (4347 / 16, 1, 1, 1), (-81, 0, 1, 1),
   (-81 / 8, 6, 1, 0), (567 / 8, 5, 1, 0), (-162, 4, 1, 0), (405 / 4, 3, 1, 0),
   (891 / 8, 2, 1, 0), (-1377 / 8, 1, 1, 0), (243 / 4, 0, 1, 0), (9 / 4, 7, 0, 1),
   (63 / 8, 6, 0, 1), (-999 / 8, 5, 0, 1), (675 / 2, 4, 0, 1), (-675 / 2, 3, 0, 1),
   (567 / 8, 2, 0, 1), (657 / 8, 1, 0, 1), (-153 / 4, 0, 0, 1), (18, 6, 0, 0),
   (-153 / 2, 5, 0, 0), (90, 4, 0, 0), (45, 3, 0, 0), (-180, 2, 0, 0), (279 / 2, 1, 0, 0),
   (-36, 0, 0, 0)]

private def stepC1R3Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-3, 7, 1, 1), (-12, 6, 1, 1), (135, 5, 1, 1), (-390, 4, 1, 1), (555, 3, 1, 1),
   (-432, 2, 1, 1), (177, 1, 1, 1), (-30, 0, 1, 1), (3 / 2, 7, 1, 0), (6, 6, 1, 0),
   (-255 / 2, 5, 1, 0), (495, 4, 1, 0), (-1755 / 2, 3, 1, 0), (816, 2, 1, 0),
   (-777 / 2, 1, 1, 0), (75, 0, 1, 0), (-4, 7, 0, 1), (-16, 6, 0, 1), (180, 5, 0, 1),
   (-520, 4, 0, 1), (740, 3, 0, 1), (-576, 2, 0, 1), (236, 1, 0, 1), (-40, 0, 0, 1),
   (-2, 7, 0, 0), (12, 6, 0, 0), (-30, 5, 0, 0), (40, 4, 0, 0), (-30, 3, 0, 0), (12, 2, 0, 0),
   (-2, 1, 0, 0)]

private def stepC2T1Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(729 / 16, 4, 6, 0), (-10935 / 64, 3, 6, 0), (6561 / 32, 2, 6, 0), (-19683 / 256, 1, 6, 0),
   (-729 / 8, 4, 4, 0), (3645 / 16, 3, 4, 0), (-5103 / 32, 2, 4, 0), (2187 / 64, 1, 4, 0),
   (-81, 5, 2, 2), (243 / 2, 4, 2, 2), (1215 / 8, 3, 2, 2), (-4941 / 16, 2, 2, 2),
   (4131 / 32, 1, 2, 2), (-729 / 64, 0, 2, 2), (-81 / 4, 5, 2, 1), (81 / 16, 4, 2, 1),
   (3969 / 32, 3, 2, 1), (-11907 / 64, 2, 2, 1), (12393 / 128, 1, 2, 1), (-2187 / 128, 0, 2, 1),
   (243 / 2, 4, 2, 0), (-1215 / 4, 3, 2, 0), (1215 / 4, 2, 2, 0), (-2187 / 16, 1, 2, 0),
   (729 / 32, 0, 2, 0), (54, 5, 0, 2), (54, 4, 0, 2), (-162, 3, 0, 2), (27 / 2, 2, 0, 2),
   (513 / 8, 1, 0, 2), (-81 / 4, 0, 0, 2), (27 / 2, 5, 0, 1), (81 / 4, 4, 0, 1),
   (-405 / 8, 3, 0, 1), (459 / 16, 2, 0, 1), (-81 / 16, 1, 0, 1), (-432, 5, 0, 0),
   (1026, 4, 0, 0), (-891, 3, 0, 0), (675 / 2, 2, 0, 0), (-189 / 4, 1, 0, 0)]

private def stepC2T2Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-192, 5, 2, 1), (528, 4, 2, 1), (-576, 3, 2, 1), (312, 2, 2, 1), (-84, 1, 2, 1),
   (9, 0, 2, 1), (336, 5, 2, 0), (-840, 4, 2, 0), (756, 3, 2, 0), (-294, 2, 2, 0),
   (42, 1, 2, 0), (72, 6, 1, 3), (-168, 5, 1, 3), (357 / 2, 4, 1, 3), (-189, 3, 1, 3),
   (633 / 4, 2, 1, 3), (-267 / 4, 1, 1, 3), (333 / 32, 0, 1, 3), (297, 5, 1, 2),
   (-792, 4, 1, 2), (810, 3, 1, 2), (-1593 / 4, 2, 1, 2), (1503 / 16, 1, 1, 2),
   (-135 / 16, 0, 1, 2), (9 / 2, 7, 1, 1), (-27 / 8, 6, 1, 1), (-363 / 4, 5, 1, 1),
   (6117 / 16, 4, 1, 1), (-21285 / 32, 3, 1, 1), (68853 / 128, 2, 1, 1), (-12909 / 64, 1, 1, 1),
   (3645 / 128, 0, 1, 1), (-72, 6, 1, 0), (144, 5, 1, 0), (36, 4, 1, 0), (-288, 3, 1, 0),
   (531 / 2, 2, 1, 0), (-99, 1, 1, 0), (27 / 2, 0, 1, 0), (-128, 5, 0, 1), (320, 4, 0, 1),
   (-320, 3, 0, 1), (160, 2, 0, 1), (-40, 1, 0, 1), (4, 0, 0, 1), (224, 5, 0, 0),
   (-672, 4, 0, 0), (784, 3, 0, 0), (-448, 2, 0, 0), (126, 1, 0, 0), (-14, 0, 0, 0)]

private def stepC2T3Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(48, 6, 2, 2), (-172, 5, 2, 2), (154, 4, 2, 2), (2, 3, 2, 2), (-64, 2, 2, 2),
   (121 / 4, 1, 2, 2), (-35 / 8, 0, 2, 2), (180, 5, 2, 1), (-492, 4, 2, 1), (534, 3, 2, 1),
   (-288, 2, 2, 1), (309 / 4, 1, 2, 1), (-33 / 4, 0, 2, 1), (3, 7, 2, 0), (-3 / 2, 6, 2, 0),
   (263 / 2, 5, 2, 0), (-1729 / 4, 4, 2, 0), (8527 / 16, 3, 2, 0), (-10111 / 32, 2, 2, 0),
   (365 / 4, 1, 2, 0), (-331 / 32, 0, 2, 0), (256 / 3, 5, 1, 2), (-640 / 3, 4, 1, 2),
   (640 / 3, 3, 1, 2), (-320 / 3, 2, 1, 2), (80 / 3, 1, 1, 2), (-8 / 3, 0, 1, 2),
   (-1712 / 5, 5, 1, 1), (856, 4, 1, 1), (-856, 3, 1, 1), (428, 2, 1, 1), (-107, 1, 1, 1),
   (107 / 10, 0, 1, 1), (-56 / 3, 6, 1, 0), (-1084 / 3, 5, 1, 0), (2920 / 3, 4, 1, 0),
   (-2990 / 3, 3, 1, 0), (3025 / 6, 2, 1, 0), (-1523 / 12, 1, 1, 0), (51 / 4, 0, 1, 0),
   (-32, 6, 0, 4), (248 / 3, 5, 0, 4), (-260 / 3, 4, 0, 4), (140 / 3, 3, 0, 4),
   (-40 / 3, 2, 0, 4), (11 / 6, 1, 0, 4), (-1 / 12, 0, 0, 4), (-128, 5, 0, 3), (320, 4, 0, 3),
   (-320, 3, 0, 3), (160, 2, 0, 3), (-40, 1, 0, 3), (4, 0, 0, 3), (-2, 7, 0, 2), (-63, 6, 0, 2),
   (809 / 3, 5, 0, 2), (-2575 / 6, 4, 0, 2), (8305 / 24, 3, 0, 2), (-7297 / 48, 2, 0, 2),
   (209 / 6, 1, 0, 2), (-157 / 48, 0, 0, 2), (32, 6, 0, 1), (-20, 5, 0, 1), (-70, 4, 0, 1),
   (110, 3, 0, 1), (-65, 2, 0, 1), (71 / 4, 1, 0, 1), (-15 / 8, 0, 0, 1), (5296 / 15, 5, 0, 0),
   (-2648 / 3, 4, 0, 0), (2648 / 3, 3, 0, 0), (-1324 / 3, 2, 0, 0), (331 / 3, 1, 0, 0),
   (-331 / 30, 0, 0, 0)]

private def newCP1Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(72, 0, 2, 0), (32, 0, 1, 2), (-84, 0, 1, 1), (19, 0, 0, 4), (3, 2, 0, 3), (27 / 2, 1, 0, 3),
   (-382 / 9, 0, 0, 3), (-135 / 4, 1, 0, 2), (-521 / 36, 0, 0, 2), (3, 1, 0, 1), (-21, 0, 0, 1),
   (-24, 0, 0, 0)]

private def newCP2Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-37 / 5, 1, 1, 4), (-832 / 45, 0, 1, 4), (-7 / 6, 2, 1, 3), (-614 / 15, 1, 1, 3),
   (-1339 / 30, 0, 1, 3), (12, 1, 1, 2), (1187 / 90, 0, 1, 2), (-7 / 3, 1, 1, 1),
   (167 / 3, 0, 1, 1), (56 / 3, 0, 1, 0), (-1, 2, 0, 4), (101 / 6, 1, 0, 4),
   (641 / 24, 0, 0, 4), (1 / 4, 3, 0, 3), (7 / 8, 2, 0, 3), (2147 / 80, 1, 0, 3),
   (8429 / 240, 0, 0, 3), (-31 / 8, 2, 0, 2), (-67 / 30, 1, 0, 2), (821 / 120, 0, 0, 2),
   (14, 1, 0, 1), (-572 / 15, 0, 0, 1), (8, 0, 0, 0)]

private def newB2Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-12, 1, 2, 2), (12, 0, 2, 2), (-3, 2, 2, 1), (-6, 1, 2, 1), (36, 1, 2, 0), (-12, 0, 2, 0),
   (16 / 3, 0, 1, 4), (181 / 15, 1, 1, 3), (-28 / 3, 0, 1, 3), (7 / 6, 2, 1, 2),
   (217 / 6, 1, 1, 2), (-16 / 3, 0, 1, 2), (-56 / 3, 1, 1, 1), (28 / 3, 0, 1, 1), (-2, 1, 0, 6),
   (1 / 6, 0, 0, 6), (-8, 0, 0, 5), (-1 / 8, 2, 0, 4), (7 / 4, 1, 0, 4), (145 / 24, 0, 0, 4),
   (-63 / 4, 1, 0, 3), (10, 0, 0, 3), (-1 / 4, 3, 0, 2), (-3 / 8, 2, 0, 2), (-87 / 5, 1, 0, 2),
   (-341 / 24, 0, 0, 2), (4, 2, 0, 1), (2, 1, 0, 1), (-2, 0, 0, 1), (-16, 1, 0, 0),
   (8, 0, 0, 0)]

private def newATerms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(24, 1, 2, 0), (-28 / 3, 1, 1, 1), (4, 1, 0, 4), (6, 0, 0, 4), (1, 1, 0, 3), (3, 0, 0, 3),
   (-4, 1, 0, 2), (-14, 0, 0, 2), (2, 2, 0, 1), (1, 1, 0, 1), (-3, 0, 0, 1), (-16, 1, 0, 0),
   (8, 0, 0, 0)]

private def newD0STerms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-6, 0, 1, 0), (-8 / 3, 0, 0, 2), (14 / 3, 0, 0, 1)]

private def newD0UTerms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(1, 1, 0, 3), (-1 / 12, 0, 0, 3), (4, 0, 0, 2), (1 / 16, 2, 0, 1), (1 / 8, 1, 0, 1),
   (-149 / 48, 0, 0, 1), (-1, 1, 0, 0), (-1, 0, 0, 0)]

private def newD1UTerms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-2, 1, 0, 1), (-3, 0, 0, 1), (-1 / 2, 1, 0, 0), (-3 / 2, 0, 0, 0)]

/-! ### Asymptotic comparison for `prevMultBound` (Section 9) -/

private theorem prevD0_mul_u2 (n : ℕ) :
    prevD n 0 * ((1 / 2 : ℝ) ^ n) ^ 2 =
      (n : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 - 6 * (3 / 4 : ℝ) ^ n +
        10 * ((1 / 2 : ℝ) ^ n) ^ 2 - 4 * (1 / 2 : ℝ) ^ n + 4 := by
  rw [prevD0_eq_pow, two_pow_eq_inv_half, three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem prevD1_mul_u (n : ℕ) :
    prevD1 n * (1 / 2 : ℝ) ^ n =
      2 * (n : ℝ) * (1 / 2 : ℝ) ^ n + 8 * (1 / 2 : ℝ) ^ n - 4 := by
  rw [prevD1_eq_pow, two_pow_eq_inv_half]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem prevN0_mul_u3 (n : ℕ) :
    prevN n 0 * ((1 / 2 : ℝ) ^ n) ^ 3 =
      -(n : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 3 + 8 * (3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n -
        18 * (3 / 4 : ℝ) ^ n - 10 * ((1 / 2 : ℝ) ^ n) ^ 3 + 8 * ((1 / 2 : ℝ) ^ n) ^ 2 +
        4 * (1 / 2 : ℝ) ^ n + 8 := by
  rw [prevN0_eq_pow, two_pow_eq_inv_half, three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem prevN1_mul_u2 (n : ℕ) :
    prevN1 n * ((1 / 2 : ℝ) ^ n) ^ 2 =
      -2 * (n : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 + 12 * (3 / 4 : ℝ) ^ n -
        8 * ((1 / 2 : ℝ) ^ n) ^ 2 + 4 * (1 / 2 : ℝ) ^ n - 8 := by
  rw [prevN1_eq_pow, two_pow_eq_inv_half, three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem prevN2_mul_u (n : ℕ) :
    prevN2 n * (1 / 2 : ℝ) ^ n =
      -(n : ℝ) * (1 / 2 : ℝ) ^ n - 2 * (1 / 2 : ℝ) ^ n + 2 := by
  rw [prevN2_eq_pow, two_pow_eq_inv_half]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem tendsto_prevD0_u2 :
    Tendsto (fun n : ℕ ↦ prevD n 0 * ((1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 4) := by
  simp_rw [prevD0_mul_u2]
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hu2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have h1 := tendsto_nat_mul_decay_zero 1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hlim := (((h1.sub (hs.const_mul 6)).add (hu2.const_mul 10)).sub (hu.const_mul 4)).add
    (tendsto_const_nhds (x := (4 : ℝ)))
  rw [show (0 : ℝ) - 6 * 0 + 10 * 0 - 4 * 0 + 4 = 4 by norm_num] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [pow_one, show ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n by
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]

private theorem tendsto_prevD1_u :
    Tendsto (fun n : ℕ ↦ prevD1 n * (1 / 2 : ℝ) ^ n) atTop (nhds (-4)) := by
  simp_rw [prevD1_mul_u]
  have h := (tendsto_linear_decay_zero 2 8 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).sub
    (tendsto_const_nhds (x := (4 : ℝ)))
  rw [zero_sub] at h
  exact h.congr fun n ↦ by ring

private theorem tendsto_prevD_of_mul_u {y : ℕ → ℝ}
    (hy : Tendsto (fun n : ℕ ↦ y n * (1 / 2 : ℝ) ^ n) atTop (nhds 0))
    (hy2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (y n * (1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ prevD n (y n) * ((1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 4) := by
  have hlim := (tendsto_prevD0_u2.add (tendsto_prevD1_u.mul hy)).add hy2
  rw [show (4 : ℝ) + (-4) * 0 + 0 = 4 by norm_num] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [prevD_eq_quad n (y n)]; ring

private theorem tendsto_prevOptY_mul_u :
    Tendsto (fun n : ℕ ↦ prevOptY n * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlim := (prevOptY_sub_approx_tendsto.mul hu).add tendsto_prevYApprox_mul_u
  rw [show (-1 : ℝ) * 0 + 0 = 0 by norm_num] at hlim
  exact hlim.congr fun n ↦ by ring

private theorem tendsto_n_mul_prevYApprox_u_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (prevYApprox n * (1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 0) := by
  have hs2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num)
  have hr1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1) ^ 2) atTop (nhds 0) := by
    have hid := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hq := ((tendsto_linear_div_linear 1 0 1 (-1) one_ne_zero).pow 2).mul hid
    rw [show ((1 : ℝ) / 1) ^ 2 * 0 = 0 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    rw [show (1 * (n : ℝ) + 0) = (n : ℝ) by ring,
      show (1 * (n : ℝ) + (-1 : ℝ)) = (n : ℝ) - 1 by ring]
    field_simp [hn0, hn1]
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hfac : Tendsto (fun n : ℕ ↦
      1 - (3 * ((n : ℝ) - 3)) / (4 * ((n : ℝ) - 1)) * (3 / 4 : ℝ) ^ n) atTop (nhds 1) := by
    have hl := tendsto_linear_div_linear 3 (-9) 4 (-4) (by norm_num)
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hl.mul hs)
    rw [show (1 : ℝ) - (3 / 4) * 0 = 1 by norm_num] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn; ring
  have htot := ((hr1.const_mul (9 / 4)).mul (hfac.pow 2)).mul hs2
  rw [show (9 / 4 : ℝ) * 0 * 1 ^ 2 * 0 = 0 by norm_num] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hu : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
  rw [prevYApprox_apply, three_halves_pow_eq, nine_eighths_pow_eq,
    show (9 / 16 : ℝ) ^ n = ((3 / 4 : ℝ) ^ n) ^ 2 by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]
  field_simp [hu, hn1]; ring

private theorem tendsto_n_mul_prevOptY_u_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (prevOptY n * (1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 0) := by
  have h1 := ((prevOptY_sub_approx_tendsto.pow 2).mul
    (tendsto_nat_mul_decay_zero 1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))).const_mul 2
  have h2 := tendsto_n_mul_prevYApprox_u_sq.const_mul 2
  have hsum := h1.add h2
  rw [show 2 * ((-1 : ℝ) ^ 2 * 0) + 2 * 0 = 0 by norm_num] at hsum
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hsum
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (prevOptY n * (1 / 2 : ℝ) ^ n) ^ 2 ≤
      2 * ((prevOptY n - prevYApprox n) * (1 / 2 : ℝ) ^ n) ^ 2 +
        2 * (prevYApprox n * (1 / 2 : ℝ) ^ n) ^ 2 := by
    have hadd : prevOptY n * (1 / 2 : ℝ) ^ n =
        (prevOptY n - prevYApprox n) * (1 / 2 : ℝ) ^ n + prevYApprox n * (1 / 2 : ℝ) ^ n := by ring
    rw [hadd]
    nlinarith [sq_nonneg ((prevOptY n - prevYApprox n) * (1 / 2 : ℝ) ^ n -
      prevYApprox n * (1 / 2 : ℝ) ^ n)]
  have h4 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hsq hn0
  rw [pow_one, ← h4]
  linarith

private theorem diffC1_identity (n : ℕ) (hn : 2 ≤ n) :
    let u := (1 / 2 : ℝ) ^ n
    let s := (3 / 4 : ℝ) ^ n
    (prevN n (prevYApprox n) - univAsympApprox n * prevD n (prevYApprox n)) *
        u ^ 3 * ((n : ℝ) - 1) ^ 6 =
      2 * ((n : ℝ) - 4) * ((n : ℝ) - 1) ^ 5 * s * u +
        s ^ 4 * polyEval (n : ℝ) s u stepC1R1Terms +
        s ^ 2 * u * polyEval (n : ℝ) s u stepC1R2Terms +
        u ^ 2 * polyEval (n : ℝ) s u stepC1R3Terms := by
  intro u s
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have hya :
      prevYApprox n * u * ((n : ℝ) - 1) ^ 2 =
        (3 / 2 : ℝ) * ((n : ℝ) - 1) * s - (9 / 8 : ℝ) * ((n : ℝ) - 3) * s ^ 2 := by
    rw [prevYApprox_apply, three_halves_pow_eq, nine_eighths_pow_eq]
    change ((3 / (2 * ((n : ℝ) - 1))) * (s * u⁻¹) -
      (9 * ((n : ℝ) - 3)) / (8 * ((n : ℝ) - 1) ^ 2) * (s ^ 2 * u⁻¹)) * u * ((n : ℝ) - 1) ^ 2 = _
    field_simp [hu, hn1]
  have hun :
      univAsympApprox n * u * ((n : ℝ) - 1) ^ 2 =
        2 * ((n : ℝ) - 1) ^ 2 - (3 / 2 : ℝ) * ((n : ℝ) - 1) ^ 2 * s -
          (9 / 8 : ℝ) * (2 * (n : ℝ) - 3) * ((n : ℝ) - 1) * s ^ 2 +
          3 * ((n : ℝ) - 1) ^ 2 * u -
          (27 / 32 : ℝ) * (n : ℝ) * (4 * (n : ℝ) - 7) * s ^ 3 +
          3 * ((n : ℝ) - 1) ^ 2 * s * u := by
    rw [univAsympApprox_apply, two_pow_eq_inv_half, three_halves_pow_eq, nine_eighths_pow_eq,
      twentyseven_thirtytwos_pow_eq]
    change (2 * u⁻¹ - (3 / 2 : ℝ) * (s * u⁻¹) -
      (9 * (2 * (n : ℝ) - 3)) / (8 * ((n : ℝ) - 1)) * (s ^ 2 * u⁻¹) + 3 -
      (27 * (n : ℝ) * (4 * (n : ℝ) - 7)) / (32 * ((n : ℝ) - 1) ^ 2) * (s ^ 3 * u⁻¹) +
      3 * s) * u * ((n : ℝ) - 1) ^ 2 = _
    field_simp [hu, hn1]
  have hsplit :
      (prevN n (prevYApprox n) - univAsympApprox n * prevD n (prevYApprox n)) *
          u ^ 3 * ((n : ℝ) - 1) ^ 6 =
        ((prevN n 0 * u ^ 3) * ((n : ℝ) - 1) ^ 4 +
          (prevN1 n * u ^ 2) * ((n : ℝ) - 1) ^ 2 * (prevYApprox n * u * ((n : ℝ) - 1) ^ 2) +
          (prevN2 n * u) * (prevYApprox n * u * ((n : ℝ) - 1) ^ 2) ^ 2) * ((n : ℝ) - 1) ^ 2 -
        (univAsympApprox n * u * ((n : ℝ) - 1) ^ 2) *
          ((prevD n 0 * u ^ 2) * ((n : ℝ) - 1) ^ 4 +
            (prevD1 n * u) * ((n : ℝ) - 1) ^ 2 * (prevYApprox n * u * ((n : ℝ) - 1) ^ 2) +
            (n : ℝ) * (prevYApprox n * u * ((n : ℝ) - 1) ^ 2) ^ 2) := by
    rw [prevN_eq_quad, prevD_eq_quad]; ring
  rw [hsplit, hya, hun, prevD0_mul_u2, prevD1_mul_u, prevN0_mul_u3, prevN1_mul_u2, prevN2_mul_u]
  dsimp only [stepC1R1Terms, stepC1R2Terms, stepC1R3Terms]
  simp only [polyEval_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Section 9 asymptotic gap: `prevMultBound n - univariateRelaxationBound n ~ (1/2) * (3/4)^n`.
-/
theorem isEquivalent_prevMultBound_sub_univariate :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ prevMultBound n - univariateRelaxationBound n)
      (fun n ↦ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n) := by
  rw [isEquivalent_atTop_iff_tendsto_div_one (Eventually.of_forall fun n ↦ by positivity)]
  have hd_ya := tendsto_prevD_of_mul_u tendsto_prevYApprox_mul_u tendsto_n_mul_prevYApprox_u_sq
  have hd_opt := tendsto_prevD_of_mul_u tendsto_prevOptY_mul_u tendsto_n_mul_prevOptY_u_sq
  have hd_ya_ne : ∀ᶠ n in atTop, prevD n (prevYApprox n) * ((1 / 2 : ℝ) ^ n) ^ 2 ≠ 0 :=
    (hd_ya.eventually (lt_mem_nhds (by norm_num))).mono fun n h ↦ h.ne'
  have hpert :
      Tendsto (fun n : ℕ ↦
        (prevMultBound n - prevN n (prevYApprox n) / prevD n (prevYApprox n)) /
          (3 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    have hnum := ((prevOptY_sub_approx_tendsto.pow 2).const_mul (1 / 2 : ℝ)).mul
      (tendsto_prevOptDisc_scaled_sqrt.mul
        (tendsto_nat_mul_decay_zero 1 (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)))
    have hq := hnum.div (hd_opt.mul hd_ya) (by norm_num)
    rw [show (1 / 2 * (-1 : ℝ) ^ 2 * (16 * 0)) / (4 * 4) = 0 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hd_ya_ne] with n hn hya_ne
    rw [Pi.div_apply, prevMultBound_apply]
    have hdy : prevD n (prevOptY n) ≠ 0 := (prevD_prevOptY_pos hn).ne'
    have h23 : (n : ℝ) ^ 1 * (2 / 3 : ℝ) ^ n = (n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n / (3 / 4 : ℝ) ^ n := by
      field_simp [show (3 / 4 : ℝ) ^ n ≠ 0 by positivity]; rw [← mul_pow]; norm_num
    have hdy_a : prevD n (prevYApprox n) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hya_ne; exact hya_ne rfl
    have hu : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
    have hs : (3 / 4 : ℝ) ^ n ≠ 0 := by positivity
    have hsub := prevN_prevOptY_mul_prevD_sub hn (prevYApprox n)
    rw [div_sub_div _ _ hdy hdy_a, show prevN n (prevOptY n) * prevD n (prevYApprox n) -
      prevD n (prevOptY n) * prevN n (prevYApprox n) =
      prevN n (prevOptY n) * prevD n (prevYApprox n) -
      prevN n (prevYApprox n) * prevD n (prevOptY n) by ring, hsub, h23]
    field_simp [hdy, hdy_a, hu, hs]
  have hmain :
      Tendsto (fun n : ℕ ↦
        (prevN n (prevYApprox n) / prevD n (prevYApprox n) - univAsympApprox n) /
          (3 / 4 : ℝ) ^ n) atTop (nhds (1 / 2)) := by
    have hlead : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) - 4) / ((n : ℝ) - 1)) atTop (nhds 2) := by
      have h := tendsto_linear_div_linear 2 (-8) 1 (-1) one_ne_zero
      rw [div_one] at h
      exact h.congr fun n ↦ by ring
    have hr1 := tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero stepC1R1Terms (by norm_num : (0 : ℝ) ≤ 27 / 32)
        (by norm_num)) 1 (-1) one_pos 6
    have hr2 := tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero stepC1R2Terms (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)) 1 (-1) one_pos 6
    have hr3 := tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero stepC1R3Terms (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num)) 1 (-1) one_pos 6
    have hnum := ((hlead.add hr1).add hr2).add hr3
    rw [show (2 : ℝ) + 0 + 0 + 0 = 2 by norm_num] at hnum
    have hq := hnum.div hd_ya (by norm_num)
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hd_ya_ne] with n hn hya_ne
    rw [Pi.div_apply]
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have hu : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
    have hs : (3 / 4 : ℝ) ^ n ≠ 0 := by positivity
    have hdy_a : prevD n (prevYApprox n) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hya_ne; exact hya_ne rfl
    have h27 : ((3 / 4 : ℝ) ^ n) ^ 4 / ((3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) =
        (27 / 32 : ℝ) ^ n := by
      rw [show ((3 / 4 : ℝ) ^ n) ^ 4 = ((3 / 4 : ℝ) ^ n) ^ 3 * (3 / 4 : ℝ) ^ n by ring,
        ← pow_mul, mul_comm n 3, pow_mul]
      field_simp [hs, hu]; rw [← mul_pow]; norm_num
    have h34 : ((3 / 4 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n /
        ((3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) = (3 / 4 : ℝ) ^ n := by
      field_simp [hs, hu]
    have h23 : ((1 / 2 : ℝ) ^ n) ^ 2 / ((3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) =
        (2 / 3 : ℝ) ^ n := by
      rw [sq]; field_simp [hs, hu]; rw [← mul_pow]; norm_num
    have hid := diffC1_identity n hn
    dsimp only at hid
    rw [show (1 * (n : ℝ) + (-1 : ℝ)) = (n : ℝ) - 1 by ring, ← h27, ← h23]
    have h34' : polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) stepC1R2Terms *
        (3 / 4 : ℝ) ^ n =
        polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) stepC1R2Terms *
          (((3 / 4 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n / ((3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)) := by
      rw [h34]
    rw [h34']
    calc (2 * ((n : ℝ) - 4) / ((n : ℝ) - 1) +
            polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) stepC1R1Terms *
              (((3 / 4 : ℝ) ^ n) ^ 4 / ((3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)) / ((n : ℝ) - 1) ^ 6 +
            polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) stepC1R2Terms *
              (((3 / 4 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n / ((3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)) /
              ((n : ℝ) - 1) ^ 6 +
            polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) stepC1R3Terms *
              (((1 / 2 : ℝ) ^ n) ^ 2 / ((3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)) /
              ((n : ℝ) - 1) ^ 6) /
            (prevD n (prevYApprox n) * ((1 / 2 : ℝ) ^ n) ^ 2)
        = (2 * ((n : ℝ) - 4) * ((n : ℝ) - 1) ^ 5 * (3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n +
              ((3 / 4 : ℝ) ^ n) ^ 4 *
                polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) stepC1R1Terms +
              ((3 / 4 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n *
                polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) stepC1R2Terms +
              ((1 / 2 : ℝ) ^ n) ^ 2 *
                polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) stepC1R3Terms) /
            (prevD n (prevYApprox n) * ((1 / 2 : ℝ) ^ n) ^ 2 * ((1 / 2 : ℝ) ^ n * (3 / 4 : ℝ) ^ n *
              ((n : ℝ) - 1) ^ 6)) := by
          field_simp [hn1, hu, hs, hdy_a]
      _ = ((prevN n (prevYApprox n) - univAsympApprox n * prevD n (prevYApprox n)) *
              ((1 / 2 : ℝ) ^ n) ^ 3 * ((n : ℝ) - 1) ^ 6) /
            (prevD n (prevYApprox n) * ((1 / 2 : ℝ) ^ n) ^ 2 * ((1 / 2 : ℝ) ^ n * (3 / 4 : ℝ) ^ n *
              ((n : ℝ) - 1) ^ 6)) := by rw [hid]
      _ = (prevN n (prevYApprox n) / prevD n (prevYApprox n) - univAsympApprox n) /
            (3 / 4 : ℝ) ^ n := by
          field_simp [hn1, hu, hs, hdy_a]
  have hu_lo :
      Tendsto (fun n : ℕ ↦ (univAsympApprox n - univariateRelaxationBound n) / (3 / 4 : ℝ) ^ n)
        atTop (nhds 0) := by
    have h := (isLittleO_atTop_iff_tendsto_div_zero (Eventually.of_forall fun n ↦ by positivity)).mp
      univariateRelaxationBound_sub_approx_isLittleO
    have hn := h.neg
    rw [neg_zero] at hn
    exact hn.congr fun n ↦ by ring
  have htot := ((hpert.add hmain).add hu_lo).const_mul 2
  rw [show 2 * ((0 : ℝ) + 1 / 2 + 0) = 1 by norm_num] at htot
  refine htot.congr fun n ↦ ?_
  have hs : (3 / 4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hs]
  ring

/-- The Section 9 gap `prevMultBound n - univariateRelaxationBound n` converges to `0`. -/
theorem tendsto_prevMultBound_sub_univariate_zero :
    Tendsto (fun n ↦ prevMultBound n - univariateRelaxationBound n) atTop (nhds 0) := by
  have hrat := (isEquivalent_atTop_iff_tendsto_div_one
    (Eventually.of_forall fun n ↦ by positivity)).mp isEquivalent_prevMultBound_sub_univariate
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hmul := hrat.mul (hs.const_mul (1 / 2 : ℝ))
  rw [show (1 : ℝ) * (1 / 2 * 0) = 0 by norm_num] at hmul
  exact hmul.congr fun n ↦ by
    have hs_ne : ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n) ≠ 0 := by positivity
    field_simp [hs_ne]

/-- Eventually for `n → ∞`, `univariateRelaxationBound n < prevMultBound n`. -/
theorem eventually_univariate_lt_prevMultBound :
    ∀ᶠ n in Filter.atTop, univariateRelaxationBound n < prevMultBound n := by
  have hrat := (isEquivalent_atTop_iff_tendsto_div_one
    (Eventually.of_forall fun n ↦ by positivity)).mp isEquivalent_prevMultBound_sub_univariate
  filter_upwards [hrat.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  have hs_pos : 0 < (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n := by positivity
  have hsub : 0 < prevMultBound n - univariateRelaxationBound n :=
    (div_pos_iff_of_pos_right hs_pos).mp hn
  linarith

/-! ### Exponential divergence for `newMultBound` (Section 13 Lemma 13.2 and Section 14) -/

private theorem newD0_mul_u4 (m : ℕ) :
    newD m 0 * ((1 / 2 : ℝ) ^ m) ^ 4 =
      4 + (3 / 4 : ℝ) ^ m * polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newD0STerms +
        (1 / 2 : ℝ) ^ m * polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newD0UTerms := by
  rw [newD0_eq_pow, two_pow_eq_inv_half, three_pow_eq_s_mul_inv_half_sq]
  dsimp only [newD0STerms, newD0UTerms]
  simp only [polyEval_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  set u := (1 / 2 : ℝ) ^ m; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem newD1_mul_u2 (m : ℕ) :
    newD1 m * ((1 / 2 : ℝ) ^ m) ^ 2 =
      4 + (1 / 2 : ℝ) ^ m * polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newD1UTerms := by
  rw [newD1_eq_pow, two_pow_eq_inv_half]
  dsimp only [newD1UTerms]
  simp only [polyEval_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  set u := (1 / 2 : ℝ) ^ m; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem newN0_mul_u6 (m : ℕ) :
    newN m 0 * ((1 / 2 : ℝ) ^ m) ^ 6 =
      8 - 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m +
        ((1 / 8 : ℝ) * (m : ℝ) ^ 2 + (1 / 4 : ℝ) * (m : ℝ) + 193 / 40) * ((1 / 2 : ℝ) ^ m) ^ 2 +
        (28 / 3 : ℝ) * (3 / 4 : ℝ) ^ m * (1 / 2 : ℝ) ^ m +
        ((m : ℝ) + 79 / 8) * ((1 / 2 : ℝ) ^ m) ^ 3 - 18 * ((3 / 4 : ℝ) ^ m) ^ 2 -
        ((7 / 12 : ℝ) * (m : ℝ) + 217 / 12) * (3 / 4 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 2 +
        (-(1 / 16 : ℝ) * (m : ℝ) ^ 2 - (1 / 8 : ℝ) * (m : ℝ) + 149 / 48) * ((1 / 2 : ℝ) ^ m) ^ 4 +
        ((3 / 2 : ℝ) * (m : ℝ) + 3) * ((3 / 4 : ℝ) ^ m) ^ 2 * (1 / 2 : ℝ) ^ m -
        (107 / 10 : ℝ) * (3 / 4 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 3 - 4 * ((1 / 2 : ℝ) ^ m) ^ 5 +
        12 * ((3 / 4 : ℝ) ^ m) ^ 2 * ((1 / 2 : ℝ) ^ m) ^ 2 +
        (8 / 3 : ℝ) * (3 / 4 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 4 -
        (m : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 6 + ((1 / 2 : ℝ) ^ m) ^ 6 / 12 := by
  rw [newN0_eq_pow, two_pow_eq_inv_half, three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ m; have hu : u ≠ 0 := by positivity
  field_simp [hu]

private theorem newN1_mul_u4 (m : ℕ) :
    newN1 m * ((1 / 2 : ℝ) ^ m) ^ 4 =
      8 - ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m - 4 * ((1 / 2 : ℝ) ^ m) ^ 2 +
        (14 / 3 : ℝ) * (3 / 4 : ℝ) ^ m * (1 / 2 : ℝ) ^ m +
        (1 / 2 : ℝ) * ((m : ℝ) + 3) * ((1 / 2 : ℝ) ^ m) ^ 3 - 12 * ((3 / 4 : ℝ) ^ m) ^ 2 +
        2 * (m : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 4 + 3 * ((1 / 2 : ℝ) ^ m) ^ 4 := by
  rw [newN1_eq_pow, two_pow_eq_inv_half, three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ m; have hu : u ≠ 0 := by positivity
  field_simp [hu]

private theorem newN2_mul_u2 (m : ℕ) :
    newN2 m * ((1 / 2 : ℝ) ^ m) ^ 2 =
      2 - 2 * (m : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 2 - 2 * ((1 / 2 : ℝ) ^ m) ^ 2 := by
  rw [newN2_eq_pow, two_pow_eq_inv_half]
  set u := (1 / 2 : ℝ) ^ m; have hu : u ≠ 0 := by positivity
  field_simp [hu]

private theorem tendsto_newD0_u4 :
    Tendsto (fun m : ℕ ↦ newD m 0 * ((1 / 2 : ℝ) ^ m) ^ 4) atTop (nhds 4) := by
  simp_rw [newD0_mul_u4]
  have hs := tendsto_polyEval_mul_pow_zero newD0STerms (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hu := tendsto_polyEval_mul_pow_zero newD0UTerms (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h := ((tendsto_const_nhds (x := (4 : ℝ))).add hs).add hu
  rw [add_zero, add_zero] at h
  exact h.congr fun m ↦ by ring

private theorem tendsto_newD1_u2 :
    Tendsto (fun m : ℕ ↦ newD1 m * ((1 / 2 : ℝ) ^ m) ^ 2) atTop (nhds 4) := by
  simp_rw [newD1_mul_u2]
  have hu := tendsto_polyEval_mul_pow_zero newD1UTerms (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h := (tendsto_const_nhds (x := (4 : ℝ))).add hu
  rw [add_zero] at h
  exact h.congr fun m ↦ by ring

private theorem tendsto_subYApprox_mul_u2 :
    Tendsto (fun m : ℕ ↦ subYApprox m * ((1 / 2 : ℝ) ^ m) ^ 2) atTop (nhds 0) := by
  have heven : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hlim := (tendsto_prevYApprox_mul_u.comp heven).neg
  rw [neg_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  dsimp [Function.comp_def]
  rw [subYApprox_apply, ← pow_mul, mul_comm m 2]; ring

private theorem tendsto_suboptY_mul_u2 :
    Tendsto (fun m : ℕ ↦ suboptY m * ((1 / 2 : ℝ) ^ m) ^ 2) atTop (nhds 0) := by
  have heven : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hlim := (tendsto_prevOptY_mul_u.comp heven).neg
  rw [neg_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  dsimp [Function.comp_def]
  rw [suboptY_eq_neg_prevOptY, ← pow_mul, mul_comm m 2]; ring

private theorem tendsto_m_mul_subYApprox_u2_sq :
    Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) * (subYApprox m * ((1 / 2 : ℝ) ^ m) ^ 2) ^ 2)
      atTop (nhds 0) := by
  have heven : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  refine (tendsto_n_mul_prevYApprox_u_sq.comp heven).congr fun m ↦ ?_
  dsimp [Function.comp_def]
  rw [subYApprox_apply, ← pow_mul, mul_comm m 2]; push_cast; ring

private theorem tendsto_m_mul_suboptY_u2_sq :
    Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) * (suboptY m * ((1 / 2 : ℝ) ^ m) ^ 2) ^ 2)
      atTop (nhds 0) := by
  have heven : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  refine (tendsto_n_mul_prevOptY_u_sq.comp heven).congr fun m ↦ ?_
  dsimp [Function.comp_def]
  rw [suboptY_eq_neg_prevOptY, ← pow_mul, mul_comm m 2]; push_cast; ring

private theorem tendsto_newD_of_mul_u2 {y : ℕ → ℝ}
    (hy : Tendsto (fun m : ℕ ↦ y m * ((1 / 2 : ℝ) ^ m) ^ 2) atTop (nhds 0))
    (hy2 : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) * (y m * ((1 / 2 : ℝ) ^ m) ^ 2) ^ 2)
      atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ newD m (y m) * ((1 / 2 : ℝ) ^ m) ^ 4) atTop (nhds 4) := by
  have hlim := (tendsto_newD0_u4.add (tendsto_newD1_u2.mul hy)).add hy2
  rw [show (4 : ℝ) + 4 * 0 + 0 = 4 by norm_num] at hlim
  refine hlim.congr fun m ↦ ?_
  rw [newD_eq_quad m (y m)]; ring

private theorem suboptY_sub_approx_tendsto :
    Tendsto (fun m : ℕ ↦ suboptY m - subYApprox m) atTop (nhds 1) := by
  have heven : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hcomp := (prevOptY_sub_approx_tendsto.comp heven).neg
  rw [neg_neg] at hcomp
  refine hcomp.congr fun m ↦ ?_
  dsimp [Function.comp_def]
  rw [suboptY_eq_neg_prevOptY, subYApprox_apply]
  ring

private theorem newN_sub_bilinear_factored (m : ℕ) (y ya : ℝ) :
    newN m y * newD m ya - newN m ya * newD m y =
      (y - ya) * ((newN1 m * newD m 0 - newN m 0 * newD1 m) +
        (newN2 m * newD m 0 - newN m 0 * (2 * (m : ℝ))) * (y + ya) +
        (newN2 m * newD1 m - newN1 m * (2 * (m : ℝ))) * (y * ya)) := by
  rw [newN_eq_quad m y, newN_eq_quad m ya, newD_eq_quad m y, newD_eq_quad m ya]
  ring

private theorem newC_mul_u8 (m : ℕ) :
    let u := (1 / 2 : ℝ) ^ m
    let s := (3 / 4 : ℝ) ^ m
    (newN1 m * newD m 0 - newN m 0 * newD1 m) * u ^ 8 =
      s ^ 2 * polyEval (m : ℝ) s u newCP1Terms +
        u * polyEval (m : ℝ) s u newCP2Terms := by
  intro u s
  have hsplit : (newN1 m * newD m 0 - newN m 0 * newD1 m) * u ^ 8 =
      (newN1 m * u ^ 4) * (newD m 0 * u ^ 4) -
        (newN m 0 * u ^ 6) * (newD1 m * u ^ 2) := by ring
  rw [hsplit, newN1_mul_u4, newD0_mul_u4, newN0_mul_u6, newD1_mul_u2]
  dsimp only [newCP1Terms, newCP2Terms, newD0STerms, newD0UTerms, newD1UTerms]
  simp only [polyEval_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem newB2_mul_u6 (m : ℕ) :
    let u := (1 / 2 : ℝ) ^ m
    let s := (3 / 4 : ℝ) ^ m
    (newN2 m * newD m 0 - newN m 0 * (2 * (m : ℝ))) * u ^ 6 =
      polyEval (m : ℝ) s u newB2Terms := by
  intro u s
  have hsplit : (newN2 m * newD m 0 - newN m 0 * (2 * (m : ℝ))) * u ^ 6 =
      (newN2 m * u ^ 2) * (newD m 0 * u ^ 4) -
        (newN m 0 * u ^ 6) * (2 * (m : ℝ)) := by ring
  rw [hsplit, newN2_mul_u2, newD0_mul_u4, newN0_mul_u6]
  dsimp only [newB2Terms, newD0STerms, newD0UTerms]
  simp only [polyEval_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem newA_mul_u4 (m : ℕ) :
    let u := (1 / 2 : ℝ) ^ m
    let s := (3 / 4 : ℝ) ^ m
    (newN2 m * newD1 m - newN1 m * (2 * (m : ℝ))) * u ^ 4 =
      polyEval (m : ℝ) s u newATerms := by
  intro u s
  have hsplit : (newN2 m * newD1 m - newN1 m * (2 * (m : ℝ))) * u ^ 4 =
      (newN2 m * u ^ 2) * (newD1 m * u ^ 2) -
        (newN1 m * u ^ 4) * (2 * (m : ℝ)) := by ring
  rw [hsplit, newN2_mul_u2, newD1_mul_u2, newN1_mul_u4]
  dsimp only [newATerms, newD1UTerms]
  simp only [polyEval_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem diffC2_identity (m : ℕ) (hm : 1 ≤ m) :
    let u := (1 / 2 : ℝ) ^ m
    let s := (3 / 4 : ℝ) ^ m
    (newN m (subYApprox m) - evenUnivApprox m * newD m (subYApprox m)) *
        u ^ 6 * (2 * (m : ℝ) - 1) ^ 5 =
      (3 / 2 : ℝ) * (2 * (m : ℝ) - 3) * (2 * (m : ℝ) - 1) ^ 4 * s ^ 2 * u +
        s ^ 6 * polyEval (m : ℝ) s u stepC2T1Terms +
        s ^ 3 * u * polyEval (m : ℝ) s u stepC2T2Terms +
        u ^ 2 * polyEval (m : ℝ) s u stepC2T3Terms := by
  intro u s
  have hm1 : (2 * (m : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have hya :
      subYApprox m * u ^ 2 * (2 * (m : ℝ) - 1) ^ 2 =
        -(3 / 2 : ℝ) * (2 * (m : ℝ) - 1) * s ^ 2 +
          (9 / 8 : ℝ) * (2 * (m : ℝ) - 3) * s ^ 4 := by
    have h94 : (9 / 4 : ℝ) ^ m = s ^ 2 * (u⁻¹) ^ 2 := by
      dsimp [s, u]; rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul, pow_mul,
        ← mul_pow]; norm_num
    have h81 : (81 / 64 : ℝ) ^ m = s ^ 4 * (u⁻¹) ^ 2 := by
      dsimp [s, u]; rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm m 4, mul_comm m 2,
        pow_mul, pow_mul, ← mul_pow]; norm_num
    rw [subYApprox_apply, prevYApprox_apply,
      show (3 / 2 : ℝ) ^ (2 * m) = (9 / 4 : ℝ) ^ m by rw [pow_mul]; norm_num,
      show (9 / 8 : ℝ) ^ (2 * m) = (81 / 64 : ℝ) ^ m by rw [pow_mul]; norm_num, h94, h81]
    push_cast
    field_simp [hu, hm1]; ring
  have hun :
      evenUnivApprox m * u ^ 2 * (2 * (m : ℝ) - 1) =
        2 * (2 * (m : ℝ) - 1) - (3 / 2 : ℝ) * (2 * (m : ℝ) - 1) * s ^ 2 -
          (9 / 8 : ℝ) * (4 * (m : ℝ) - 3) * s ^ 4 := by
    have h4 : (4 : ℝ) ^ m = (u⁻¹) ^ 2 := by
      dsimp [u]; rw [← inv_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
    have h94 : (9 / 4 : ℝ) ^ m = s ^ 2 * (u⁻¹) ^ 2 := by
      dsimp [s, u]; rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul, pow_mul,
        ← mul_pow]; norm_num
    have h81 : (81 / 64 : ℝ) ^ m = s ^ 4 * (u⁻¹) ^ 2 := by
      dsimp [s, u]; rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm m 4, mul_comm m 2,
        pow_mul, pow_mul, ← mul_pow]; norm_num
    rw [evenUnivApprox_apply, h4, h94, h81]
    field_simp [hu, hm1]
  have hsplit :
      (newN m (subYApprox m) - evenUnivApprox m * newD m (subYApprox m)) *
          u ^ 6 * (2 * (m : ℝ) - 1) ^ 5 =
        ((newN m 0 * u ^ 6) * (2 * (m : ℝ) - 1) ^ 4 +
          (newN1 m * u ^ 4) * (2 * (m : ℝ) - 1) ^ 2 *
            (subYApprox m * u ^ 2 * (2 * (m : ℝ) - 1) ^ 2) +
          (newN2 m * u ^ 2) * (subYApprox m * u ^ 2 * (2 * (m : ℝ) - 1) ^ 2) ^ 2) *
            (2 * (m : ℝ) - 1) -
        (evenUnivApprox m * u ^ 2 * (2 * (m : ℝ) - 1)) *
          ((newD m 0 * u ^ 4) * (2 * (m : ℝ) - 1) ^ 4 +
            (newD1 m * u ^ 2) * (2 * (m : ℝ) - 1) ^ 2 *
              (subYApprox m * u ^ 2 * (2 * (m : ℝ) - 1) ^ 2) +
            2 * (m : ℝ) * (subYApprox m * u ^ 2 * (2 * (m : ℝ) - 1) ^ 2) ^ 2) := by
    rw [newN_eq_quad, newD_eq_quad]; ring
  rw [hsplit, hya, hun, newD0_mul_u4, newD1_mul_u2, newN0_mul_u6, newN1_mul_u4, newN2_mul_u2]
  dsimp only [stepC2T1Terms, stepC2T2Terms, stepC2T3Terms, newD0STerms, newD0UTerms,
    newD1UTerms]
  simp only [polyEval_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Section 13 Lemma 13.2: the structured even-degree multivariate bound diverges exponentially
above the univariate bound, satisfying
`newMultBound m - univariateRelaxationBound (2 * m) ~ (3 / 8) * (9 / 8)^m`. -/
theorem isEquivalent_newMultBound_sub_univariate :
    Asymptotics.IsEquivalent Filter.atTop
      (fun m ↦ newMultBound m - univariateRelaxationBound (2 * m))
      (fun m ↦ (3 / 8 : ℝ) * (9 / 8 : ℝ) ^ m) := by
  rw [isEquivalent_atTop_iff_tendsto_div_one (Eventually.of_forall fun m ↦ by positivity)]
  have hd_ya := tendsto_newD_of_mul_u2 tendsto_subYApprox_mul_u2 tendsto_m_mul_subYApprox_u2_sq
  have hd_opt := tendsto_newD_of_mul_u2 tendsto_suboptY_mul_u2 tendsto_m_mul_suboptY_u2_sq
  have hd_ya_ne : ∀ᶠ m in atTop, newD m (subYApprox m) * ((1 / 2 : ℝ) ^ m) ^ 4 ≠ 0 :=
    (hd_ya.eventually (lt_mem_nhds (by norm_num))).mono fun m h ↦ h.ne'
  have hpert :
      Tendsto (fun m : ℕ ↦
        (newMultBound m - newN m (subYApprox m) / newD m (subYApprox m)) /
          (9 / 8 : ℝ) ^ m) atTop (nhds 0) := by
    have hC := (tendsto_polyEval_mul_pow_zero newCP1Terms (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).add (tendsto_polyEval_mul_pow_zero newCP2Terms
        (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num))
    rw [add_zero] at hC
    have hsum_y := tendsto_suboptY_mul_u2.add tendsto_subYApprox_mul_u2
    rw [add_zero] at hsum_y
    have hB := (tendsto_polyEval_mul_pow_zero newB2Terms (by norm_num : (0 : ℝ) ≤ 8 / 9)
      (by norm_num)).mul hsum_y
    rw [mul_zero] at hB
    have hA := (((tendsto_polyEval_mul_pow_zero newATerms (by norm_num : (0 : ℝ) ≤ 8 / 9)
      (by norm_num)).mul tendsto_suboptY_mul_u2).mul tendsto_subYApprox_mul_u2)
    rw [show (0 : ℝ) * 0 * 0 = 0 by norm_num] at hA
    have hnum := suboptY_sub_approx_tendsto.mul ((hC.add hB).add hA)
    rw [show (1 : ℝ) * (0 + 0 + 0) = 0 by norm_num] at hnum
    have hq := hnum.div (hd_opt.mul hd_ya) (by norm_num)
    rw [show (0 : ℝ) / (4 * 4) = 0 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hd_ya_ne] with m hm hya_ne
    rw [Pi.div_apply, newMultBound_apply]
    have hdy : newD m (suboptY m) ≠ 0 := (newD_suboptY_pos hm).ne'
    have hdy_a : newD m (subYApprox m) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hya_ne; exact hya_ne rfl
    have hu : (1 / 2 : ℝ) ^ m ≠ 0 := by positivity
    have hs : (3 / 4 : ℝ) ^ m ≠ 0 := by positivity
    have h98 : (9 / 8 : ℝ) ^ m = ((3 / 4 : ℝ) ^ m) ^ 2 / (1 / 2 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul, ← div_pow]; norm_num
    have h49 : (4 / 9 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m) ^ 2 / ((3 / 4 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm m 2, pow_mul, pow_mul, ← div_pow]; norm_num
    have h89 : (8 / 9 : ℝ) ^ m = (1 / 2 : ℝ) ^ m / ((3 / 4 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2, pow_mul, ← div_pow]; norm_num
    have hC_eq := newC_mul_u8 m
    have hB_eq := newB2_mul_u6 m
    have hA_eq := newA_mul_u4 m
    dsimp only at hC_eq hB_eq hA_eq
    have hnum_eq :
        (suboptY m - subYApprox m) *
          (polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newCP1Terms * (1 / 2 : ℝ) ^ m +
            polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newCP2Terms *
              (((1 / 2 : ℝ) ^ m) ^ 2 / ((3 / 4 : ℝ) ^ m) ^ 2) +
            polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newB2Terms *
              ((1 / 2 : ℝ) ^ m / ((3 / 4 : ℝ) ^ m) ^ 2) *
              (suboptY m * ((1 / 2 : ℝ) ^ m) ^ 2 + subYApprox m * ((1 / 2 : ℝ) ^ m) ^ 2) +
            polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newATerms *
              ((1 / 2 : ℝ) ^ m / ((3 / 4 : ℝ) ^ m) ^ 2) *
              (suboptY m * ((1 / 2 : ℝ) ^ m) ^ 2) * (subYApprox m * ((1 / 2 : ℝ) ^ m) ^ 2)) =
          (newN m (suboptY m) * newD m (subYApprox m) -
            newN m (subYApprox m) * newD m (suboptY m)) *
            ((1 / 2 : ℝ) ^ m) ^ 9 / ((3 / 4 : ℝ) ^ m) ^ 2 := by
      have hC_div :
          polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newCP1Terms * (1 / 2 : ℝ) ^ m +
              polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newCP2Terms *
                (((1 / 2 : ℝ) ^ m) ^ 2 / ((3 / 4 : ℝ) ^ m) ^ 2) =
            (newN1 m * newD m 0 - newN m 0 * newD1 m) * ((1 / 2 : ℝ) ^ m) ^ 9 /
              ((3 / 4 : ℝ) ^ m) ^ 2 := by
        calc polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newCP1Terms * (1 / 2 : ℝ) ^ m +
              polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newCP2Terms *
                (((1 / 2 : ℝ) ^ m) ^ 2 / ((3 / 4 : ℝ) ^ m) ^ 2)
            = (((3 / 4 : ℝ) ^ m) ^ 2 *
                  polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newCP1Terms +
                (1 / 2 : ℝ) ^ m *
                  polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) newCP2Terms) *
                (1 / 2 : ℝ) ^ m / ((3 / 4 : ℝ) ^ m) ^ 2 := by field_simp [hs]
          _ = (newN1 m * newD m 0 - newN m 0 * newD1 m) * ((1 / 2 : ℝ) ^ m) ^ 9 /
                ((3 / 4 : ℝ) ^ m) ^ 2 := by rw [← hC_eq]; ring
      rw [newN_sub_bilinear_factored, hC_div, ← hB_eq, ← hA_eq]
      field_simp [hs]
    rw [div_sub_div _ _ hdy hdy_a, h98, h49, h89]
    have hden_eq :
        newD m (suboptY m) * ((1 / 2 : ℝ) ^ m) ^ 4 *
          (newD m (subYApprox m) * ((1 / 2 : ℝ) ^ m) ^ 4) =
          newD m (suboptY m) * newD m (subYApprox m) * ((1 / 2 : ℝ) ^ m) ^ 8 := by ring
    rw [hnum_eq, hden_eq]
    field_simp [hdy, hdy_a, hu, hs]
  have hmain :
      Tendsto (fun m : ℕ ↦
        (newN m (subYApprox m) / newD m (subYApprox m) - evenUnivApprox m) /
          (9 / 8 : ℝ) ^ m) atTop (nhds (3 / 8)) := by
    have hlead :
        Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) * (2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1))
          atTop (nhds (3 / 2)) := by
      have h := tendsto_linear_div_linear 3 (-9 / 2) 2 (-1) two_ne_zero
      rw [show (3 : ℝ) / 2 = 3 / 2 by norm_num] at h
      exact h.congr fun m ↦ by ring
    have ht1 := tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero stepC2T1Terms (by norm_num : (0 : ℝ) ≤ 81 / 128)
        (by norm_num)) 2 (-1) (by norm_num) 5
    have ht2 := tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero stepC2T2Terms (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)) 2 (-1) (by norm_num) 5
    have ht3 := tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero stepC2T3Terms (by norm_num : (0 : ℝ) ≤ 8 / 9)
        (by norm_num)) 2 (-1) (by norm_num) 5
    have hnum := ((hlead.add ht1).add ht2).add ht3
    rw [show (3 / 2 : ℝ) + 0 + 0 + 0 = 3 / 2 by norm_num] at hnum
    have hq := hnum.div hd_ya (by norm_num)
    rw [show (3 / 2 : ℝ) / 4 = 3 / 8 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hd_ya_ne] with m hm hya_ne
    rw [Pi.div_apply]
    have hm1 : (2 * (m : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
    have hu : (1 / 2 : ℝ) ^ m ≠ 0 := by positivity
    have hs : (3 / 4 : ℝ) ^ m ≠ 0 := by positivity
    have hdy_a : newD m (subYApprox m) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hya_ne; exact hya_ne rfl
    have h98 : (9 / 8 : ℝ) ^ m = ((3 / 4 : ℝ) ^ m) ^ 2 / (1 / 2 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul, ← div_pow]; norm_num
    have h81 : ((3 / 4 : ℝ) ^ m) ^ 6 / (((3 / 4 : ℝ) ^ m) ^ 2 * (1 / 2 : ℝ) ^ m) =
        (81 / 128 : ℝ) ^ m := by
      rw [show ((3 / 4 : ℝ) ^ m) ^ 6 = ((3 / 4 : ℝ) ^ m) ^ 4 * ((3 / 4 : ℝ) ^ m) ^ 2 by ring,
        ← pow_mul, mul_comm m 4, pow_mul]
      field_simp [hs, hu]; rw [← mul_pow]; norm_num
    have h34 : ((3 / 4 : ℝ) ^ m) ^ 3 * (1 / 2 : ℝ) ^ m /
        (((3 / 4 : ℝ) ^ m) ^ 2 * (1 / 2 : ℝ) ^ m) = (3 / 4 : ℝ) ^ m := by
      rw [show ((3 / 4 : ℝ) ^ m) ^ 3 = ((3 / 4 : ℝ) ^ m) ^ 2 * (3 / 4 : ℝ) ^ m by ring]
      field_simp [hs, hu]
    have h89 : ((1 / 2 : ℝ) ^ m) ^ 2 / (((3 / 4 : ℝ) ^ m) ^ 2 * (1 / 2 : ℝ) ^ m) =
        (8 / 9 : ℝ) ^ m := by
      rw [sq, mul_div_mul_right _ _ hu, ← pow_mul, mul_comm m 2, pow_mul, ← div_pow]
      norm_num
    have hid := diffC2_identity m hm
    dsimp only at hid
    have h34' : polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) stepC2T2Terms *
        (3 / 4 : ℝ) ^ m =
        polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) stepC2T2Terms *
          (((3 / 4 : ℝ) ^ m) ^ 3 * (1 / 2 : ℝ) ^ m /
            (((3 / 4 : ℝ) ^ m) ^ 2 * (1 / 2 : ℝ) ^ m)) := by
      rw [h34]
    rw [show (2 * (m : ℝ) + (-1 : ℝ)) = 2 * (m : ℝ) - 1 by ring, h98, ← h81, h34', ← h89]
    calc ((3 / 2 : ℝ) * (2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1) +
            polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) stepC2T1Terms *
              (((3 / 4 : ℝ) ^ m) ^ 6 / (((3 / 4 : ℝ) ^ m) ^ 2 * (1 / 2 : ℝ) ^ m)) /
              (2 * (m : ℝ) - 1) ^ 5 +
            polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) stepC2T2Terms *
              (((3 / 4 : ℝ) ^ m) ^ 3 * (1 / 2 : ℝ) ^ m /
                (((3 / 4 : ℝ) ^ m) ^ 2 * (1 / 2 : ℝ) ^ m)) / (2 * (m : ℝ) - 1) ^ 5 +
            polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) stepC2T3Terms *
              (((1 / 2 : ℝ) ^ m) ^ 2 / (((3 / 4 : ℝ) ^ m) ^ 2 * (1 / 2 : ℝ) ^ m)) /
              (2 * (m : ℝ) - 1) ^ 5) /
            (newD m (subYApprox m) * ((1 / 2 : ℝ) ^ m) ^ 4)
        = ((3 / 2 : ℝ) * (2 * (m : ℝ) - 3) * (2 * (m : ℝ) - 1) ^ 4 * ((3 / 4 : ℝ) ^ m) ^ 2 *
              (1 / 2 : ℝ) ^ m +
            ((3 / 4 : ℝ) ^ m) ^ 6 *
              polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) stepC2T1Terms +
            ((3 / 4 : ℝ) ^ m) ^ 3 * (1 / 2 : ℝ) ^ m *
              polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) stepC2T2Terms +
            ((1 / 2 : ℝ) ^ m) ^ 2 *
              polyEval (m : ℝ) ((3 / 4 : ℝ) ^ m) ((1 / 2 : ℝ) ^ m) stepC2T3Terms) /
            (newD m (subYApprox m) * ((1 / 2 : ℝ) ^ m) ^ 4 *
              ((1 / 2 : ℝ) ^ m * ((3 / 4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) - 1) ^ 5)) := by
          field_simp [hm1, hu, hs, hdy_a]
      _ = ((newN m (subYApprox m) - evenUnivApprox m * newD m (subYApprox m)) *
              ((1 / 2 : ℝ) ^ m) ^ 6 * (2 * (m : ℝ) - 1) ^ 5) /
            (newD m (subYApprox m) * ((1 / 2 : ℝ) ^ m) ^ 4 *
              ((1 / 2 : ℝ) ^ m * ((3 / 4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) - 1) ^ 5)) := by rw [hid]
      _ = (newN m (subYApprox m) / newD m (subYApprox m) - evenUnivApprox m) /
            (((3 / 4 : ℝ) ^ m) ^ 2 / (1 / 2 : ℝ) ^ m) := by
          field_simp [hm1, hu, hs, hdy_a]
  have hu_lo :
      Tendsto (fun m : ℕ ↦ (evenUnivApprox m - univariateRelaxationBound (2 * m)) / (9 / 8 : ℝ) ^ m)
        atTop (nhds 0) := by
    have h := (isLittleO_atTop_iff_tendsto_div_zero (Eventually.of_forall fun m ↦ by positivity)).mp
      univariateRelaxationBound_even_sub_approx_isLittleO
    have hm := h.neg
    rw [neg_zero] at hm
    exact hm.congr fun m ↦ by ring
  have htot := ((hpert.add hmain).add hu_lo).const_mul (8 / 3)
  rw [show (8 / 3 : ℝ) * ((0 : ℝ) + 3 / 8 + 0) = 1 by norm_num] at htot
  refine htot.congr fun m ↦ ?_
  have h98 : (9 / 8 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h98]
  ring

/-- The exponential growth base `9 / 8` satisfies `1 < 9 / 8`. -/
theorem one_lt_nine_div_eight : (1 : ℝ) < 9 / 8 := by norm_num

/-- Section 14 Corollary 14.1: the gap `newMultBound m - univariateRelaxationBound (2 * m)`
diverges exponentially to `+∞` as `m → ∞`. -/
theorem tendsto_newMultBound_sub_univariate_atTop :
    Filter.Tendsto (fun m ↦ newMultBound m - univariateRelaxationBound (2 * m))
      Filter.atTop Filter.atTop := by
  have hrat := (isEquivalent_atTop_iff_tendsto_div_one
    (Eventually.of_forall fun m ↦ by positivity)).mp isEquivalent_newMultBound_sub_univariate
  have hpow : Tendsto (fun m : ℕ ↦ (3 / 8 : ℝ) * (9 / 8 : ℝ) ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_nine_div_eight).const_mul_atTop (by norm_num)
  have hmul := Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hrat hpow
  exact hmul.congr fun m ↦ by
    have h98 : ((3 / 8 : ℝ) * (9 / 8 : ℝ) ^ m) ≠ 0 := by positivity
    field_simp [h98]

/-- Section 14 Corollary 14.1: eventually for `m → ∞`,
`univariateRelaxationBound (2 * m) < newMultBound m`. -/
theorem eventually_univariate_lt_newMultBound :
    ∀ᶠ m in Filter.atTop, univariateRelaxationBound (2 * m) < newMultBound m := by
  filter_upwards [tendsto_newMultBound_sub_univariate_atTop.eventually_gt_atTop 0] with m hm
  linarith

end

end

end Papers.arxiv_2507_18434
