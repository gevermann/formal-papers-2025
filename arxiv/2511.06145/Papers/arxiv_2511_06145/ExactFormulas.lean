module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Extremal poker
   hand rankings: why the standard 52 card deck and a 3044 card deck are special",
   arXiv:2511.06145 (v1), https://arxiv.org/abs/2511.06145v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2511_06145.Defs
public import Papers.arxiv_2511_06145.FlushCounting
public import Papers.arxiv_2511_06145.ProfileCounting
public import Papers.arxiv_2511_06145.StraightCounting

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Data.Nat.Choose.Cast

/-!
# Table 2 Closed Forms, Scaled Polynomials, and Asymptotics

Table 2 closed-form expressions for seven-card poker hand frequencies (including the `NO`
inclusion-exclusion identity), `5040`-scaled integer polynomials, and `Filter.atTop` asymptotics.

## Main declarations

- `nothingHands`, `noPairCount`, `noPairCount_eq`, `nothingCount`,
  `nothingCount_eq_showdownFreq_highCard`, `nothingCount_table2_sets`, `nothingCount_table2`.
- `freq_straightFlush_table2` .. `freq_flush_table2`: verbatim Table 2 closed forms.
- `freq_highCard_poly` .. `nothingCount_poly`: `5040`-scaled integer polynomials.
- `freq_straightFlush_isEquivalent` .. `freq_highCard_isEquivalent`: `Filter.atTop` asymptotics.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Sec. 3, 3.1, Table 2.
-/

namespace Papers.arxiv_2511_06145

open scoped Asymptotics

public section

/-! ### Rational binomial polynomial expansions -/

private theorem choose_succ_rat (n k : ℕ) :
    (n.choose (k + 1) : ℚ) = (n.choose k : ℚ) * (n - k) / (k + 1) := by
  have h := Nat.cast_choose_mul_sub (R := ℚ) n k
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp; linarith

private theorem choose_two_rat (n : ℕ) : (n.choose 2 : ℚ) = (n : ℚ) * (n - 1) / 2 := by
  rw [choose_succ_rat n 1, Nat.choose_one_right]; push_cast; ring
private theorem choose_three_rat (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ) * (n - 1) * (n - 2) / 6 := by
  rw [choose_succ_rat n 2, choose_two_rat]; push_cast; ring
private theorem choose_four_rat (n : ℕ) :
    (n.choose 4 : ℚ) = (n : ℚ) * (n - 1) * (n - 2) * (n - 3) / 24 := by
  rw [choose_succ_rat n 3, choose_three_rat]; push_cast; ring
private theorem choose_five_rat (n : ℕ) :
    (n.choose 5 : ℚ) = (n : ℚ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 := by
  rw [choose_succ_rat n 4, choose_four_rat]; push_cast; ring
private theorem choose_six_rat (n : ℕ) :
    (n.choose 6 : ℚ) = (n : ℚ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720 := by
  rw [choose_succ_rat n 5, choose_five_rat]; push_cast; ring
private theorem choose_seven_rat (n : ℕ) : (n.choose 7 : ℚ) =
    (n : ℚ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) / 5040 := by
  rw [choose_succ_rat n 6, choose_six_rat]; push_cast; ring

private theorem choose_seven_mul_le (r : ℕ) : r.choose 7 * 4 ^ 7 ≤ (4 * r).choose 7 := by
  have h0 : ((SevenCardHands r).filter (HasShape 0 0 0 7)).card = r.choose 7 * 4 ^ 7 := by
    rw [card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 0) (c₂ := 0) (c₁ := 7) rfl]; simp
  rw [← h0, ← card_sevenCardHands]; exact Finset.card_filter_le _ _

/-! ### Exact scaled integer polynomial formulas (`5040 * freq r h`) -/

/-- Exact scaled polynomial for `highCard` (`HC`) valid for all `r : ℕ`. -/
theorem freq_highCard_poly (r : ℕ) :
    5040 * (freq r .highCard : ℤ) =
      16384 * (r : ℤ) ^ 7 - 86016 * (r : ℤ) ^ 6 + 179200 * (r : ℤ) ^ 5 -
        188160 * (r : ℤ) ^ 4 + 103936 * (r : ℤ) ^ 3 - 28224 * (r : ℤ) ^ 2 + 2880 * (r : ℤ) := by
  rw [freq_highCard]; refine Int.cast_injective (α := ℚ) ?_; push_cast
  rw [choose_seven_rat]; push_cast; ring

/-- Exact scaled polynomial for `flush` (`FL`) valid for all `r : ℕ`. -/
theorem freq_flush_poly (r : ℕ) :
    5040 * (freq r .flush : ℤ) =
      844 * (r : ℤ) ^ 7 - 9156 * (r : ℤ) ^ 6 + 36820 * (r : ℤ) ^ 5 - 68460 * (r : ℤ) ^ 4 +
        60256 * (r : ℤ) ^ 3 - 23184 * (r : ℤ) ^ 2 + 2880 * (r : ℤ) := by
  rw [freq_flush]; refine Int.cast_injective (α := ℚ) ?_; push_cast
  rw [choose_five_rat, choose_two_rat, choose_six_rat, Nat.choose_one_right, choose_seven_rat]
  push_cast; ring

/-- Exact scaled polynomial for `onePair` (`1P`) valid for all `r : ℕ`. -/
theorem freq_onePair_poly (r : ℕ) :
    5040 * (freq r .onePair : ℤ) =
      258048 * (r : ℤ) ^ 6 - 2688000 * (r : ℤ) ^ 5 + 11854080 * (r : ℤ) ^ 4 -
        26503680 * (r : ℤ) ^ 3 + 28873152 * (r : ℤ) ^ 2 - 11793600 * (r : ℤ) := by
  rw [freq_onePair]; zify [choose_seven_mul_le r]; refine Int.cast_injective (α := ℚ) ?_
  push_cast; simp only [choose_seven_rat]; push_cast; ring

/-- Exact scaled polynomial for `fourOfAKind` (`4X`) valid for all `r : ℕ`. -/
theorem freq_fourOfAKind_poly (r : ℕ) :
    5040 * (freq r .fourOfAKind : ℤ) =
      53760 * (r : ℤ) ^ 4 - 201600 * (r : ℤ) ^ 3 + 248640 * (r : ℤ) ^ 2 - 100800 * (r : ℤ) := by
  rw [freq_fourOfAKind]; rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num
  · zify [show 4 ≤ 4 * r by omega]; refine Int.cast_injective (α := ℚ) ?_; push_cast
    rw [choose_three_rat, Nat.cast_sub (by omega : 4 ≤ 4 * r)]; push_cast; ring

/-- Exact scaled polynomial for `fullHouse` (`FH`) valid for all `r : ℕ`. -/
theorem freq_fullHouse_poly (r : ℕ) :
    5040 * (freq r .fullHouse : ℤ) =
      967680 * (r : ℤ) ^ 4 - 5160960 * (r : ℤ) ^ 3 + 8729280 * (r : ℤ) ^ 2 -
        4536000 * (r : ℤ) := by
  rw [freq_fullHouse_shapes]; rcases lt_or_ge r 3 with hr | hr
  · interval_cases r <;> decide
  · zify [show 1 ≤ r by omega, show 2 ≤ r by omega]; refine Int.cast_injective (α := ℚ) ?_
    push_cast; simp only [choose_two_rat]; rw [Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_sub (by omega : 2 ≤ r)]; push_cast; ring

/-- Exact scaled polynomial for `threeOfAKind` (`3X`) valid for all `r : ℕ`. -/
theorem freq_threeOfAKind_poly (r : ℕ) :
    5040 * (freq r .threeOfAKind : ℤ) =
      215040 * (r : ℤ) ^ 5 - 1128960 * (r : ℤ) ^ 4 + 2042880 * (r : ℤ) ^ 3 -
        1431360 * (r : ℤ) ^ 2 + 302400 * (r : ℤ) := by
  rw [freq_threeOfAKind_shapes]; rcases lt_or_ge r 3 with hr | hr
  · interval_cases r <;> simp only [freq_fourOfAKind] <;> decide
  · have h4x := congrArg ((↑) : ℤ → ℚ) (freq_fourOfAKind_poly r)
    zify [show 1 ≤ r by omega, show 2 ≤ r by omega]; refine Int.cast_injective (α := ℚ) ?_
    push_cast at h4x ⊢; simp only [choose_two_rat, choose_four_rat]
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)]; push_cast; linarith

/-- Exact scaled polynomial for `twoPair` (`2P`) valid for all `r : ℕ`. -/
theorem freq_twoPair_poly (r : ℕ) :
    5040 * (freq r .twoPair : ℤ) =
      967680 * (r : ℤ) ^ 5 - 7929600 * (r : ℤ) ^ 4 + 24030720 * (r : ℤ) ^ 3 -
        31080000 * (r : ℤ) ^ 2 + 14011200 * (r : ℤ) := by
  rw [freq_twoPair_shapes]; rcases lt_or_ge r 3 with hr | hr
  · interval_cases r <;> simp only [freq_fourOfAKind] <;> decide
  · have h4x := congrArg ((↑) : ℤ → ℚ) (freq_fourOfAKind_poly r)
    zify [show 1 ≤ r by omega, show 2 ≤ r by omega, hr]; refine Int.cast_injective (α := ℚ) ?_
    push_cast at h4x ⊢; simp only [choose_two_rat, choose_three_rat]
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)]; push_cast; linarith

/-- Exact scaled polynomial for `straightFlush` (`SF`) valid for `r ≥ 6`. -/
theorem freq_straightFlush_poly {r : ℕ} (hr : 6 ≤ r) :
    5040 * (freq r .straightFlush : ℤ) =
      161280 * (r : ℤ) ^ 3 - 1008000 * (r : ℤ) ^ 2 + 2076480 * (r : ℤ) - 1391040 := by
  rw [freq_straightFlush, card_straightRankSubsets_five hr, card_straightRankSubsets_six hr,
    card_straightRankSubsets_seven hr]
  zify [show 3 ≤ r by omega, show 4 ≤ r by omega, show 5 ≤ r by omega, hr,
    show 9 * r ≤ r ^ 2 + 19 by nlinarith]; refine Int.cast_injective (α := ℚ) ?_
  push_cast; simp only [choose_two_rat, Nat.choose_one_right]
  rw [Nat.cast_sub (by omega : 5 ≤ r), Nat.cast_sub hr]; push_cast; ring

/-- Exact scaled polynomial for `straight` (`ST`) valid for `r ≥ 6`. -/
theorem freq_straight_poly {r : ℕ} (hr : 6 ≤ r) :
    5040 * (freq r .straight : ℤ) =
      41287680 * (r : ℤ) ^ 3 - 474808320 * (r : ℤ) ^ 2 + 1896652800 * (r : ℤ) -
        2593382400 := by
  rw [freq_straight_shapes, card_straightRankSubsets_five hr, card_straightRankSubsets_six hr,
    card_straightRankSubsets_seven hr]
  zify [show 3 ≤ r by omega, show 4 ≤ r by omega, show 5 ≤ r by omega, hr,
    show 9 * r ≤ r ^ 2 + 19 by nlinarith]; refine Int.cast_injective (α := ℚ) ?_
  push_cast; simp only [choose_two_rat]
  rw [Nat.cast_sub (by omega : 5 ≤ r), Nat.cast_sub hr]; push_cast; ring

/-! ### Table 2 closed-form identities (`SF`, `ST`, `4X`, `FH`, `3X`, `2P`, `1P`, `FL`) -/

private theorem rat_eq_of_poly {a b : ℕ} {g : ℤ} (hp : 5040 * (a : ℤ) = g)
    (hb : (g : ℚ) = 5040 * (b : ℚ)) : a = b :=
  Nat.cast_injective (mul_left_cancel₀ (by norm_num : (5040 : ℚ) ≠ 0)
    (by have h := congrArg ((↑) : ℤ → ℚ) hp; push_cast at h; linarith))

/-- Table 2 closed form for straight flush (`SF`) when `r ≥ 6`. -/
theorem freq_straightFlush_table2 {r : ℕ} (hr : 6 ≤ r) :
    freq r .straightFlush =
      (4 : ℕ).choose 1 * (2 : ℕ).choose 1 * (4 * r - 6).choose 2 +
        (4 : ℕ).choose 1 * (r - 5).choose 1 * (4 * r - 7).choose 2 +
        (4 : ℕ).choose 1 * (2 : ℕ).choose 1 * (4 * r - 7).choose 1 +
        (4 : ℕ).choose 1 * (r - 6).choose 1 * (4 * r - 8).choose 1 +
        (4 : ℕ).choose 1 * (r - 5).choose 1 := by
  refine rat_eq_of_poly (freq_straightFlush_poly hr) ?_; simp only [Nat.choose_one_right]
  push_cast; simp only [choose_two_rat]; rw [Nat.cast_sub (by omega : 5 ≤ r), Nat.cast_sub hr,
    Nat.cast_sub (by omega : 6 ≤ 4 * r), Nat.cast_sub (by omega : 7 ≤ 4 * r),
    Nat.cast_sub (by omega : 8 ≤ 4 * r)]; push_cast; ring

/-- Table 2 closed form for straight (`ST`) when `r ≥ 8`. -/
theorem freq_straight_table2 {r : ℕ} (hr : 8 ≤ r) :
    freq r .straight =
      (r - 5).choose 1 * 4 ^ 5 * (4 * r - 28).choose 2 +
        (2 : ℕ).choose 1 * 4 ^ 5 * (4 * r - 24).choose 2 +
        (r - 5).choose 1 * (5 : ℕ).choose 1 * (4 : ℕ).choose 2 * 4 ^ 4 * (4 * r - 28).choose 1 +
        (2 : ℕ).choose 1 * (5 : ℕ).choose 1 * (4 : ℕ).choose 2 * 4 ^ 4 * (4 * r - 24).choose 1 +
        (r - 5).choose 1 * (5 : ℕ).choose 2 * (4 : ℕ).choose 2 ^ 2 * 4 ^ 3 +
        (2 : ℕ).choose 1 * (5 : ℕ).choose 2 * (4 : ℕ).choose 2 ^ 2 * 4 ^ 3 +
        (r - 3).choose 1 * (5 : ℕ).choose 1 * (4 : ℕ).choose 3 * 4 ^ 4 +
        (r - 6).choose 1 * 4 ^ 6 * (4 * r - 32).choose 1 +
        (2 : ℕ).choose 1 * 4 ^ 6 * (4 * r - 28).choose 1 +
        (r - 6).choose 1 * (6 : ℕ).choose 1 * (4 : ℕ).choose 2 * 4 ^ 5 +
        (2 : ℕ).choose 1 * (6 : ℕ).choose 1 * (4 : ℕ).choose 2 * 4 ^ 5 +
        (r - 7).choose 1 * 4 ^ 7 + (2 : ℕ).choose 1 * 4 ^ 7 := by
  refine rat_eq_of_poly (freq_straight_poly (by omega : 6 ≤ r)) ?_
  rw [show (4 : ℕ).choose 2 = 6 from rfl, show (4 : ℕ).choose 3 = 4 from rfl,
    show (5 : ℕ).choose 2 = 10 from rfl]; simp only [Nat.choose_one_right]; push_cast
  simp only [choose_two_rat]; rw [Nat.cast_sub (by omega : 3 ≤ r),
    Nat.cast_sub (by omega : 5 ≤ r), Nat.cast_sub (by omega : 6 ≤ r),
    Nat.cast_sub (by omega : 7 ≤ r), Nat.cast_sub (by omega : 24 ≤ 4 * r),
    Nat.cast_sub (by omega : 28 ≤ 4 * r), Nat.cast_sub (by omega : 32 ≤ 4 * r)]; push_cast; ring

/-- Table 2 closed form for four-of-a-kind (`4X`) valid for all `r : ℕ`. -/
theorem freq_fourOfAKind_table2 (r : ℕ) :
    freq r .fourOfAKind = r.choose 1 * (4 * r - 4).choose 3 := by
  rw [freq_fourOfAKind, Nat.choose_one_right]

/-- Natural-number identity (`2 * freq r .fullHouse`) corresponding to Table 2's `FH` formula. -/
theorem freq_fullHouse_table2_nat (r : ℕ) :
    2 * freq r .fullHouse =
      2 * (r.choose 1 * (r - 1).choose 1 * (4 : ℕ).choose 2 * (r - 2).choose 1 *
          (4 : ℕ).choose 1) +
        r.choose 1 * (4 : ℕ).choose 3 * (r - 1).choose 1 * (4 : ℕ).choose 3 *
          (r - 2).choose 1 * (4 : ℕ).choose 1 +
        r.choose 1 * (4 : ℕ).choose 3 * (r - 1).choose 1 * (4 : ℕ).choose 2 *
          (r - 2).choose 1 * (4 : ℕ).choose 2 +
        r.choose 1 * (4 : ℕ).choose 3 * (r - 1).choose 1 * (4 : ℕ).choose 2 *
          (r - 2).choose 1 * (4 : ℕ).choose 1 * (r - 3).choose 1 * (4 : ℕ).choose 1 +
        2 * (r.choose 1 * (r - 1).choose 1 * (4 : ℕ).choose 3) := by
  rcases lt_or_ge r 3 with hr | hr
  · interval_cases r <;> simp only [freq_fullHouse_shapes] <;> decide
  · refine Nat.cast_injective (R := ℚ) (mul_left_cancel₀ (by norm_num : (5040 : ℚ) ≠ 0) ?_)
    have hpq := congrArg ((↑) : ℤ → ℚ) (freq_fullHouse_poly r); push_cast at hpq
    push_cast; rw [mul_left_comm, hpq, show (4 : ℕ).choose 2 = 6 from rfl,
      show (4 : ℕ).choose 3 = 4 from rfl]
    simp only [Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub hr]; push_cast; ring

/-- Table 2 closed form for full house (`FH`) in `ℝ` with `1 / 2` factors. -/
theorem freq_fullHouse_table2 (r : ℕ) :
    (freq r .fullHouse : ℝ) =
      (r.choose 1 * (r - 1).choose 1 * (4 : ℕ).choose 2 * (r - 2).choose 1 * (4 : ℕ).choose 1 :
          ℝ) +
        (1 / 2 : ℝ) * (r.choose 1 * (4 : ℕ).choose 3 * (r - 1).choose 1 * (4 : ℕ).choose 3 *
          (r - 2).choose 1 * (4 : ℕ).choose 1 : ℝ) +
        (1 / 2 : ℝ) * (r.choose 1 * (4 : ℕ).choose 3 * (r - 1).choose 1 * (4 : ℕ).choose 2 *
          (r - 2).choose 1 * (4 : ℕ).choose 2 : ℝ) +
        (1 / 2 : ℝ) * (r.choose 1 * (4 : ℕ).choose 3 * (r - 1).choose 1 * (4 : ℕ).choose 2 *
          (r - 2).choose 1 * (4 : ℕ).choose 1 * (r - 3).choose 1 * (4 : ℕ).choose 1 : ℝ) +
        (r.choose 1 * (r - 1).choose 1 * (4 : ℕ).choose 3 : ℝ) := by
  have h := congrArg ((↑) : ℕ → ℝ) (freq_fullHouse_table2_nat r); push_cast at h; linarith

/-- Table 2 closed form for three-of-a-kind (`3X`) valid for all `r : ℕ`. -/
theorem freq_threeOfAKind_table2 (r : ℕ) :
    freq r .threeOfAKind = 2 * r.choose 2 * (4 : ℕ).choose 3 +
      r.choose 3 * (3 : ℕ).choose 1 * (4 : ℕ).choose 3 * (4 : ℕ).choose 3 * (4 : ℕ).choose 1 +
      r.choose 4 * (4 : ℕ).choose 2 * (2 : ℕ).choose 1 * (4 : ℕ).choose 3 * (4 : ℕ).choose 2 *
        (4 : ℕ).choose 1 * (4 : ℕ).choose 1 +
      r.choose 3 * (3 : ℕ).choose 1 * (4 : ℕ).choose 3 * (4 : ℕ).choose 2 * (4 : ℕ).choose 2 +
      r.choose 5 * (5 : ℕ).choose 1 * 4 ^ 5 +
      6 * r.choose 3 * (4 : ℕ).choose 2 * (4 : ℕ).choose 1 +
      r.choose 4 * (4 : ℕ).choose 1 * 4 ^ 3 := by
  refine rat_eq_of_poly (freq_threeOfAKind_poly r) ?_; push_cast
  rw [show (4 : ℕ).choose 2 = 6 from rfl, show (4 : ℕ).choose 3 = 4 from rfl]
  simp only [Nat.choose_one_right]
  rw [choose_two_rat, choose_three_rat, choose_four_rat, choose_five_rat]; push_cast; ring

/-- Table 2 closed form for two-pair (`2P`) valid for all `r : ℕ`. -/
theorem freq_twoPair_table2 (r : ℕ) :
    freq r .twoPair = 2 * r.choose 2 * (4 : ℕ).choose 3 +
      r.choose 3 * (3 : ℕ).choose 1 * (4 : ℕ).choose 3 * (4 : ℕ).choose 3 * (4 : ℕ).choose 1 +
      r.choose 4 * (4 : ℕ).choose 2 * (2 : ℕ).choose 1 * (4 : ℕ).choose 3 * (4 : ℕ).choose 2 *
        (4 : ℕ).choose 1 * (4 : ℕ).choose 1 +
      r.choose 3 * (3 : ℕ).choose 1 * (4 : ℕ).choose 3 * (4 : ℕ).choose 2 * (4 : ℕ).choose 2 +
      6 * r.choose 3 * (4 : ℕ).choose 2 * (4 : ℕ).choose 1 +
      r.choose 4 * (4 : ℕ).choose 1 * 4 ^ 3 +
      r.choose 4 * (4 : ℕ).choose 1 * (4 : ℕ).choose 2 ^ 3 * (4 : ℕ).choose 1 +
      r.choose 5 * (5 : ℕ).choose 2 * (4 : ℕ).choose 2 ^ 2 * (4 : ℕ).choose 1 ^ 3 := by
  refine rat_eq_of_poly (freq_twoPair_poly r) ?_; push_cast
  rw [show (4 : ℕ).choose 2 = 6 from rfl, show (4 : ℕ).choose 3 = 4 from rfl,
    show (5 : ℕ).choose 2 = 10 from rfl]; simp only [Nat.choose_one_right]
  rw [choose_two_rat, choose_three_rat, choose_four_rat, choose_five_rat]; push_cast; ring

/-- Table 2 closed form for one-pair (`1P`) valid for all `r : ℕ`. -/
theorem freq_onePair_table2 (r : ℕ) :
    freq r .onePair = (4 * r).choose 7 - 4 ^ 7 * r.choose 7 := by
  rw [freq_onePair, mul_comm (r.choose 7)]

/-- Table 2 closed form for flush (`FL`) valid for all `r : ℕ`. -/
theorem freq_flush_table2 (r : ℕ) :
    freq r .flush = (4 : ℕ).choose 1 * r.choose 5 * (3 * r).choose 2 +
      (4 : ℕ).choose 1 * r.choose 6 * (3 * r).choose 1 + (4 : ℕ).choose 1 * r.choose 7 := by
  rw [freq_flush, show (4 : ℕ).choose 1 = 4 from rfl, Nat.choose_one_right]

/-! ### Nothing hands (`NO`), showdown equivalence, and inclusion-exclusion -/

/-- The `Finset` of 7-card "nothing" hands containing no pair, straight, or flush. -/
@[expose] def nothingHands (r : ℕ) : Finset (Finset (Card r)) := (SevenCardHands r).filter
  fun s ↦ ¬ ContainsHand r .onePair s ∧ ¬ ContainsHand r .straight s ∧ ¬ ContainsHand r .flush s
/-- Definitional unfolding of `nothingHands`. -/
theorem nothingHands_def (r : ℕ) : nothingHands r = (SevenCardHands r).filter (fun s ↦
    ¬ ContainsHand r .onePair s ∧ ¬ ContainsHand r .straight s ∧ ¬ ContainsHand r .flush s) := rfl
@[simp] theorem mem_nothingHands {r : ℕ} {s : Finset (Card r)} :
    s ∈ nothingHands r ↔ s.card = 7 ∧ ¬ ContainsHand r .onePair s ∧
      ¬ ContainsHand r .straight s ∧ ¬ ContainsHand r .flush s := by simp [nothingHands]

/-- Number of 7-card "nothing" hands `NO(r)` containing no pair, straight, or flush. -/
@[expose] def nothingCount (r : ℕ) : ℕ := (nothingHands r).card
/-- Definitional unfolding of `nothingCount`. -/
theorem nothingCount_def (r : ℕ) : nothingCount r = ((SevenCardHands r).filter (fun s ↦
    ¬ ContainsHand r .onePair s ∧ ¬ ContainsHand r .straight s ∧
      ¬ ContainsHand r .flush s)).card := rfl
@[simp] theorem card_nothingHands (r : ℕ) : (nothingHands r).card = nothingCount r := rfl

/-- Number of 7-card hands containing both a straight and a pair. -/
@[expose] def stAndOnePairCount (r : ℕ) : ℕ := ((SevenCardHands r).filter
  fun s ↦ ContainsHand r .straight s ∧ ContainsHand r .onePair s).card
/-- Definitional unfolding of `stAndOnePairCount`. -/
theorem stAndOnePairCount_def (r : ℕ) : stAndOnePairCount r = ((SevenCardHands r).filter
    fun s ↦ ContainsHand r .straight s ∧ ContainsHand r .onePair s).card := rfl

/-- Number of 7-card hands containing both a flush and a pair. -/
@[expose] def flAndOnePairCount (r : ℕ) : ℕ := ((SevenCardHands r).filter
  fun s ↦ ContainsHand r .flush s ∧ ContainsHand r .onePair s).card
/-- Definitional unfolding of `flAndOnePairCount`. -/
theorem flAndOnePairCount_def (r : ℕ) : flAndOnePairCount r = ((SevenCardHands r).filter
    fun s ↦ ContainsHand r .flush s ∧ ContainsHand r .onePair s).card := rfl

/-- Number of 7-card hands containing a flush and no pair. -/
@[expose] def flNotOnePairCount (r : ℕ) : ℕ := ((SevenCardHands r).filter
  fun s ↦ ContainsHand r .flush s ∧ ¬ ContainsHand r .onePair s).card
/-- Definitional unfolding of `flNotOnePairCount`. -/
theorem flNotOnePairCount_def (r : ℕ) : flNotOnePairCount r = ((SevenCardHands r).filter
    fun s ↦ ContainsHand r .flush s ∧ ¬ ContainsHand r .onePair s).card := rfl

/-- Number of 7-card hands containing a straight and no pair. -/
@[expose] def stNotOnePairCount (r : ℕ) : ℕ := ((SevenCardHands r).filter
  fun s ↦ ContainsHand r .straight s ∧ ¬ ContainsHand r .onePair s).card
/-- Definitional unfolding of `stNotOnePairCount`. -/
theorem stNotOnePairCount_def (r : ℕ) : stNotOnePairCount r = ((SevenCardHands r).filter
    fun s ↦ ContainsHand r .straight s ∧ ¬ ContainsHand r .onePair s).card := rfl

/-- Number of 7-card hands containing a straight and a flush, but no pair. -/
@[expose] def stAndFlNotOnePairCount (r : ℕ) : ℕ := ((SevenCardHands r).filter fun s ↦
  ContainsHand r .straight s ∧ ContainsHand r .flush s ∧ ¬ ContainsHand r .onePair s).card
/-- Definitional unfolding of `stAndFlNotOnePairCount`. -/
theorem stAndFlNotOnePairCount_def (r : ℕ) :
    stAndFlNotOnePairCount r = ((SevenCardHands r).filter fun s ↦ ContainsHand r .straight s ∧
      ContainsHand r .flush s ∧ ¬ ContainsHand r .onePair s).card := rfl

/-- Number of 7-card hands containing no pair. -/
@[expose] def noPairCount (r : ℕ) : ℕ :=
  ((SevenCardHands r).filter (fun s ↦ ¬ ContainsHand r .onePair s)).card
/-- Definitional unfolding of `noPairCount`. -/
theorem noPairCount_def (r : ℕ) :
    noPairCount r = ((SevenCardHands r).filter (fun s ↦ ¬ ContainsHand r .onePair s)).card :=
  rfl
/-- Exact count of 7-card hands containing no pair: `r.choose 7 * 4 ^ 7`. -/
theorem noPairCount_eq (r : ℕ) : noPairCount r = r.choose 7 * 4 ^ 7 := by
  rw [noPairCount_def, show (SevenCardHands r).filter (fun s ↦ ¬ ContainsHand r .onePair s) =
      (SevenCardHands r).filter (HasShape 0 0 0 7) from Finset.filter_congr
      (fun _ hs ↦ not_onePair_iff_shape (mem_sevenCardHands.mp hs)),
    card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 0) (c₂ := 0) (c₁ := 7) rfl]
  simp

private theorem nothing_pred_iff {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    (¬ ContainsHand r .onePair s ∧ ¬ ContainsHand r .straight s ∧ ¬ ContainsHand r .flush s) ↔
      (ContainsHand r .highCard s ∧ ∀ h' : HandType, h' ≠ .highCard → ¬ ContainsHand r h' s) := by
  rw [containsHand_highCard_iff hs]
  refine ⟨fun ⟨h1p, hst, hfl⟩ ↦ ⟨trivial, fun h' hne ↦ ?_⟩,
    fun ⟨_, hf⟩ ↦ ⟨hf .onePair (by decide), hf .straight (by decide), hf .flush (by decide)⟩⟩
  cases h' with
  | highCard => exact absurd rfl hne
  | onePair => exact h1p
  | straight => exact hst
  | flush => exact hfl
  | twoPair => exact fun h ↦ h1p (containsHand_twoPair_implies_onePair hs h)
  | threeOfAKind => exact fun h ↦ h1p (containsHand_threeOfAKind_implies_onePair hs h)
  | fullHouse =>
    exact fun h ↦
      h1p (containsHand_twoPair_implies_onePair hs (containsHand_fullHouse_implies_twoPair hs h))
  | fourOfAKind =>
    exact fun h ↦
      h1p (containsHand_twoPair_implies_onePair hs (containsHand_fourOfAKind_implies_twoPair hs h))
  | straightFlush => exact fun h ↦ hst (containsHand_straightFlush_implies_straight h)

private theorem canonicalFreqBeats_highCard_iff (r : ℕ) (h' : HandType) :
    canonicalFreqBeats r .highCard h' ↔ h' ≠ .highCard :=
  eq_iff_iff.mp (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)

/-- `nothingCount r` equals the high-card showdown frequency under `canonicalFreqBeats r`. -/
theorem nothingCount_eq_showdownFreq_highCard (r : ℕ) :
    nothingCount r = showdownFreq r .highCard (canonicalFreqBeats r) := by
  classical
  rw [nothingCount_def, showdownFreq_def]
  refine congrArg Finset.card (Finset.filter_congr fun s hs ↦ ?_)
  rw [nothing_pred_iff (mem_sevenCardHands.mp hs)]; simp only [canonicalFreqBeats_highCard_iff]

private theorem freq_lt_highCard_of_ge_seven {r : ℕ} (hr : 7 ≤ r) {h' : HandType}
    (hne : h' ≠ .highCard) : freq r h' < freq r .highCard := by
  have h1p : freq r .onePair < freq r .highCard := by
    have hp : 0 < r.choose 7 * 4 ^ 7 := Nat.mul_pos (Nat.choose_pos hr) (by positivity)
    have hle := choose_seven_mul_le r; rw [freq_onePair, freq_highCard]; omega
  let R₀ : Finset (Fin r) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hR₀ : R₀.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
  let B₀ : Finset (Card r) := (R₀ ×ˢ Finset.univ).image fun p ↦ ⟨p.1, p.2⟩
  let c₀ : Card r := ⟨⟨1, by omega⟩, .diamonds⟩
  have hc₀ : c₀ ∈ B₀ := Finset.mem_image.mpr ⟨(c₀.rank, c₀.suit),
    Finset.mem_product.mpr ⟨by simp [c₀, R₀], Finset.mem_univ _⟩, rfl⟩
  let s₀ : Finset (Card r) := B₀.erase c₀
  have hs₀ : s₀ ∈ SevenCardHands r := by
    rw [mem_sevenCardHands, Finset.card_erase_of_mem hc₀, Finset.card_image_of_injective _
      (fun _ _ h ↦ Prod.ext (congrArg Card.rank h) (congrArg Card.suit h)),
      Finset.card_product, hR₀, Finset.card_univ, card_suit]
  have hsub : ∀ c ∈ s₀, c.rank ∈ R₀ := fun c hc ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
    exact (Finset.mem_product.mp hp).1
  have hno_st : ¬ ContainsHand r .straight s₀ := fun hst ↦ by
    have h5 := card_image_rank_ge_five_of_straight hst
    have hi : s₀.image Card.rank ⊆ R₀ := fun k hk ↦ by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk; exact hsub c hc
    have := (Finset.card_le_card hi).trans hR₀.le; omega
  have hno_fl : ¬ ContainsHand r .flush s₀ := fun hfl ↦ by
    obtain ⟨σ, hσ⟩ := containsHand_flush_iff.mp hfl; rw [suitCount_def] at hσ
    have hi : s₀.filter (fun c ↦ c.suit = σ) ⊆ R₀.image (fun k ↦ ⟨k, σ⟩) := fun c hc ↦ by
      obtain ⟨hc1, rfl⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_image.mpr ⟨c.rank, hsub c hc1, rfl⟩
    have := ((Finset.card_le_card hi).trans Finset.card_image_le).trans hR₀.le; omega
  have hlt {P : Finset (Card r) → Prop} [DecidablePred P] (hnot : ¬ P s₀) :
      ((SevenCardHands r).filter P).card < freq r .highCard := by
    rw [freq_highCard, ← card_sevenCardHands]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ hnot (Finset.mem_filter.mp (heq ▸ hs₀)).2⟩)
  have hle1 {h₀ : HandType} (himp : ∀ {s : Finset (Card r)},
      s.card = 7 → ContainsHand r h₀ s → ContainsHand r .onePair s) :
      freq r h₀ < freq r .highCard :=
    (Finset.card_le_card fun s hs ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,
      himp (mem_sevenCardHands.mp (Finset.mem_filter.mp hs).1)
        (Finset.mem_filter.mp hs).2⟩).trans_lt h1p
  cases h' with
  | highCard => exact absurd rfl hne
  | onePair => exact h1p | straight => exact hlt hno_st | flush => exact hlt hno_fl
  | twoPair => exact hle1 containsHand_twoPair_implies_onePair
  | threeOfAKind => exact hle1 containsHand_threeOfAKind_implies_onePair
  | fullHouse => exact hle1 fun hs h ↦
      containsHand_twoPair_implies_onePair hs (containsHand_fullHouse_implies_twoPair hs h)
  | fourOfAKind => exact hle1 fun hs h ↦
      containsHand_twoPair_implies_onePair hs (containsHand_fourOfAKind_implies_twoPair hs h)
  | straightFlush => exact hlt fun h ↦ hno_st (containsHand_straightFlush_implies_straight h)

/-- For `r ≥ 7`, `nothingCount r` equals the high-card showdown frequency under `freqBeats r`. -/
theorem nothingCount_eq_showdownFreq_highCard_freqBeats {r : ℕ} (hr : 7 ≤ r) :
    nothingCount r = showdownFreq r .highCard (freqBeats r) := by
  classical
  rw [nothingCount_def, showdownFreq_def]
  refine congrArg Finset.card (Finset.filter_congr fun s hs ↦ ?_)
  rw [nothing_pred_iff (mem_sevenCardHands.mp hs)]
  refine and_congr_right fun _ ↦ ⟨fun hf h' hg ↦ hf h' (fun heq ↦ ?_),
    fun hf h' hn ↦ hf h' (freqBeats_iff _ _ _ |>.mpr (freq_lt_highCard_of_ge_seven hr hn))⟩
  subst heq; exact lt_irrefl _ (freqBeats_iff _ _ _ |>.mp hg)

private theorem card_noPair_flush_of_ranks {r : ℕ} (R : Finset (Fin r)) (hR : R.card = 7) :
    ((SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧
      ¬ ContainsHand r .onePair s ∧ s.image Card.rank = R)).card = 844 := by
  classical
  let toHand (f : ↥R → Suit) : Finset (Card r) := Finset.univ.image fun k : ↥R ↦ ⟨k.1, f k⟩
  have hinj {f : ↥R → Suit} : Function.Injective (fun k : ↥R ↦ (⟨k.1, f k⟩ : Card r)) :=
    fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg (fun c : Card r ↦ c.rank.val) h))
  have hcard (f : ↥R → Suit) : (toHand f).card = 7 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hR]
  have himg (f : ↥R → Suit) : (toHand f).image Card.rank = R := by
    ext x; simp only [toHand, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨_, ⟨k, rfl⟩, h⟩; exact h ▸ k.2, fun hx ↦ ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
  have hno (f : ↥R → Suit) : ¬ ContainsHand r .onePair (toHand f) := by
    rw [not_onePair_iff_shape (hcard f)]
    have h7 := sum_shape_of_card_seven (hcard f)
    have hi := card_image_rank_of_hasShape (s := toHand f) (hasShape_iff.mpr ⟨rfl, rfl, rfl, rfl⟩)
    rw [himg f, hR] at hi; rw [hasShape_iff]; omega
  have hsc (f : ↥R → Suit) (σ : Suit) :
      suitCount (toHand f) σ = (Finset.univ.filter fun k : ↥R ↦ f k = σ).card := by
    rw [suitCount_def]
    refine (Finset.card_bij (fun k _ ↦ (⟨k.1, f k⟩ : Card r)) (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ hinj h) (fun c hc ↦ ?_)).symm
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hc).2⟩, rfl⟩
  let Fσ (σ : Suit) : Finset (↥R → Suit) := (Finset.univ : Finset (↥R → Suit)).filter
    fun f ↦ 5 ≤ (Finset.univ.filter fun k : ↥R ↦ f k = σ).card
  have hbij : ((SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧
      ¬ ContainsHand r .onePair s ∧ s.image Card.rank = R)).card =
      (Finset.univ.biUnion Fσ).card := by
    symm; refine Finset.card_bij (fun f _ ↦ toHand f) (fun f hf ↦ ?_)
      (fun f₁ _ f₂ _ heq ↦ ?_) (fun s hs ↦ ?_)
    · simp only [Fσ, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hf
      obtain ⟨σ, hσ⟩ := hf; exact Finset.mem_filter.mpr ⟨mem_sevenCardHands.mpr (hcard f),
        containsHand_flush_iff.mpr ⟨σ, (hsc f σ).symm ▸ hσ⟩, hno f, himg f⟩
    · ext k; obtain ⟨k', _, hkeq⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image.mpr
        ⟨k, Finset.mem_univ k, rfl⟩ : (⟨k.1, f₁ k⟩ : Card r) ∈ toHand f₂)
      have hke : k' = k := Subtype.ext (congrArg Card.rank hkeq)
      subst hke; exact (congrArg Card.suit hkeq).symm
    · simp only [Finset.mem_filter, mem_sevenCardHands] at hs; rcases hs with ⟨hscard, hfl, _, him⟩
      choose g hg using (fun k : ↥R ↦ Finset.mem_image.mp (by rw [him]; exact k.2))
      have hseq : toHand (fun k ↦ (g k).suit) = s := Finset.eq_of_subset_of_card_le
        (fun c hc ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
                       exact (Card.ext (hg k).2.symm rfl :
                         (⟨k.1, (g k).suit⟩ : Card r) = g k) ▸ (hg k).1)
        (by rw [hcard, hscard])
      obtain ⟨σ, hσ⟩ := containsHand_flush_iff.mp (hseq ▸ hfl)
      exact ⟨fun k ↦ (g k).suit, Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsc _ σ) ▸ hσ⟩⟩, hseq⟩
  have hdisjσ : ((Finset.univ : Finset Suit) : Set Suit).PairwiseDisjoint Fσ :=
    fun σ₁ _ σ₂ _ hne ↦ Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
      simp only [Fσ, Finset.mem_filter] at hf₁ hf₂
      have hle := Finset.card_le_univ (Finset.univ.filter (fun k : ↥R ↦ f k = σ₁) ∪
        Finset.univ.filter (fun k : ↥R ↦ f k = σ₂))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
        Fintype.card_coe, hR] at hle; omega
  have hFσ_card (σ : Suit) : (Fσ σ).card = 211 := by
    let supp (f : ↥R → Suit) : Finset ↥R := Finset.univ.filter fun k : ↥R ↦ f k = σ
    let fib (A : Finset ↥R) : Finset (↥R → Suit) := Fintype.piFinset
      fun k : ↥R ↦ if k ∈ A then ({σ} : Finset Suit) else Finset.univ.erase σ
    have hmf {f : ↥R → Suit} {A : Finset ↥R} : f ∈ fib A ↔ supp f = A := by
      simp only [fib, supp, Fintype.mem_piFinset, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact forall_congr' fun k ↦ by by_cases hkA : k ∈ A <;> simp [hkA]
    let P := (Finset.univ : Finset ↥R).powersetCard
    have hFe : Fσ σ = (({5, 6, 7} : Finset ℕ).biUnion P).biUnion fib := by
      ext f; simp only [Fσ, P, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter,
        Finset.mem_univ, hmf]
      have hle : (Finset.univ.filter (fun k : ↥R ↦ f k = σ)).card ≤ 7 :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_coe, hR])
      dsimp only [supp]
      refine ⟨fun h ↦ ⟨_, ⟨_, by omega, rfl⟩, rfl⟩, fun ⟨_, ⟨_, hj, hAc⟩, heq⟩ ↦ ?_⟩
      rw [heq, hAc]; rcases hj with rfl | rfl | rfl <;> decide
    have hpw : ((({5, 6, 7} : Finset ℕ).biUnion P : Finset (Finset ↥R)) :
        Set (Finset ↥R)).PairwiseDisjoint fib := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne ((hmf.mp h1).symm.trans (hmf.mp h2))
    have hfc : ∀ A ∈ ({5, 6, 7} : Finset ℕ).biUnion P,
        (fib A).card = 3 ^ (7 - A.card) := fun A _ ↦ by
      rw [Fintype.card_piFinset]
      have hi (k : ↥R) : (if k ∈ A then ({σ} : Finset Suit) else Finset.univ.erase σ).card =
          if k ∈ A then 1 else 3 := by
        by_cases hk : k ∈ A <;> simp [hk, Finset.card_erase_of_mem, card_suit]
      simp_rw [hi, Finset.prod_ite, Finset.prod_const, one_pow, one_mul,
        ← Finset.sdiff_eq_filter, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_coe, hR]
    have hj (j : ℕ) : ∑ A ∈ P j, 3 ^ (7 - A.card) = (7 : ℕ).choose j * 3 ^ (7 - j) := by
      rw [Finset.sum_congr rfl (fun _ hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hR,
        Nat.nsmul_eq_mul]
    rw [hFe, Finset.card_biUnion hpw, Finset.sum_congr rfl hfc, Finset.sum_biUnion
      (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun A h1 h2 ↦
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)),
      Finset.sum_congr rfl (fun j _ ↦ hj j)]; decide
  rw [hbij, Finset.card_biUnion hdisjσ, Finset.sum_congr rfl (fun σ _ ↦ hFσ_card σ),
    Finset.sum_const, Finset.card_univ, card_suit]; decide

private theorem card_noPair_flush_of_rankFamily {r : ℕ}
    (U : Finset (Finset (Fin r))) (hU : ∀ R ∈ U, R.card = 7) :
    ((SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧
      ¬ ContainsHand r .onePair s ∧ s.image Card.rank ∈ U)).card = 844 * U.card := by
  let fib (R : Finset (Fin r)) : Finset (Finset (Card r)) := (SevenCardHands r).filter
    fun s ↦ ContainsHand r .flush s ∧ ¬ ContainsHand r .onePair s ∧ s.image Card.rank = R
  have hSeq : (SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧
      ¬ ContainsHand r .onePair s ∧ s.image Card.rank ∈ U) = U.biUnion fib := by
    ext s; simp only [fib, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨hs, hfl, h1p, hi⟩ ↦ ⟨s.image Card.rank, hi, hs, hfl, h1p, rfl⟩,
      fun ⟨_, hRU, hs, hfl, h1p, heq⟩ ↦ ⟨hs, hfl, h1p, heq ▸ hRU⟩⟩
  have hpw : (U : Set (Finset (Fin r))).PairwiseDisjoint fib := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      simp only [fib, Finset.mem_filter] at hs₁ hs₂; exact hne (hs₁.2.2.2.symm.trans hs₂.2.2.2)
  rw [hSeq, Finset.card_biUnion hpw,
    Finset.sum_congr rfl (fun R hR ↦ card_noPair_flush_of_ranks R (hU R hR)),
    Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]

private theorem card_image_rank_of_not_onePair {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) (h1p : ¬ ContainsHand r .onePair s) : (s.image Card.rank).card = 7 := by
  simpa using card_image_rank_of_hasShape ((not_onePair_iff_shape hs).mp h1p)

/-- Exact count of flush hands containing no pair: `844 * r.choose 7`. -/
theorem flNotOnePairCount_eq (r : ℕ) : flNotOnePairCount r = 844 * r.choose 7 := by
  let U := (Finset.univ : Finset (Fin r)).powersetCard 7
  have heq : (SevenCardHands r).filter
      (fun s ↦ ContainsHand r .flush s ∧ ¬ ContainsHand r .onePair s) =
      (SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧
        ¬ ContainsHand r .onePair s ∧ s.image Card.rank ∈ U) := Finset.filter_congr fun s hs ↦
    ⟨fun ⟨hf, h1p⟩ ↦ ⟨hf, h1p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        card_image_rank_of_not_onePair (mem_sevenCardHands.mp hs) h1p⟩⟩,
      fun ⟨hf, h1p, _⟩ ↦ ⟨hf, h1p⟩⟩
  rw [flNotOnePairCount_def, heq,
    card_noPair_flush_of_rankFamily U (fun _ hR ↦ (Finset.mem_powersetCard.mp hR).2),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact count of straight hands containing no pair: `16384 * (straightRankSubsets r 7).card`. -/
theorem stNotOnePairCount_eq (r : ℕ) :
    stNotOnePairCount r = 16384 * (straightRankSubsets r 7).card := by
  have heq : (SevenCardHands r).filter
      (fun s ↦ ContainsHand r .straight s ∧ ¬ ContainsHand r .onePair s) =
      (SevenCardHands r).filter (fun s ↦ HasShape 0 0 0 7 s ∧ ContainsHand r .straight s) :=
    Finset.filter_congr fun _ hs ↦ by
      rw [not_onePair_iff_shape (mem_sevenCardHands.mp hs)]; exact and_comm
  rw [stNotOnePairCount_def, heq,
    card_sevenCardHands_filter_hasShape_straight (c₃ := 0) (c₂ := 0) (c₁ := 7) rfl]
  simp only [Nat.zero_add, Nat.choose_zero_right]; ring

/-- Exact count of straight-and-flush hands with no pair:
`844 * (straightRankSubsets r 7).card`. -/
theorem stAndFlNotOnePairCount_eq (r : ℕ) :
    stAndFlNotOnePairCount r = 844 * (straightRankSubsets r 7).card := by
  have heq : (SevenCardHands r).filter (fun s ↦ ContainsHand r .straight s ∧
      ContainsHand r .flush s ∧ ¬ ContainsHand r .onePair s) =
      (SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧
        ¬ ContainsHand r .onePair s ∧ s.image Card.rank ∈ straightRankSubsets r 7) :=
    Finset.filter_congr fun s hs ↦
      ⟨fun ⟨hst, hfl, h1p⟩ ↦ ⟨hfl, h1p, mem_straightRankSubsets.mpr
          ⟨card_image_rank_of_not_onePair (mem_sevenCardHands.mp hs) h1p,
            containsHand_straight_iff_hasStraightSubset.mp hst⟩⟩,
        fun ⟨hfl, h1p, hm⟩ ↦ ⟨containsHand_straight_iff_hasStraightSubset.mpr
          (mem_straightRankSubsets.mp hm).2, hfl, h1p⟩⟩
  rw [stAndFlNotOnePairCount_def, heq,
    card_noPair_flush_of_rankFamily _ (fun _ hR ↦ (mem_straightRankSubsets.mp hR).1)]

private theorem filter_onePair_split (r : ℕ) (P : Finset (Card r) → Prop) [DecidablePred P] :
    ((SevenCardHands r).filter P).card =
      ((SevenCardHands r).filter (fun s ↦ P s ∧ ¬ ContainsHand r .onePair s)).card +
        ((SevenCardHands r).filter (fun s ↦ P s ∧ ContainsHand r .onePair s)).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (SevenCardHands r).filter P) (fun s ↦ ¬ ContainsHand r .onePair s)
  simp only [Finset.filter_filter, not_not] at h; exact h.symm

private theorem nothingCount_add_identities (r : ℕ) :
    nothingCount r + stNotOnePairCount r + flNotOnePairCount r =
      noPairCount r + stAndFlNotOnePairCount r ∧
    freq r .straight = stNotOnePairCount r + stAndOnePairCount r ∧
    freq r .flush = flNotOnePairCount r + flAndOnePairCount r := by
  let S₀ := (SevenCardHands r).filter (fun s ↦ ¬ ContainsHand r .onePair s)
  have hS₀ : S₀.card = noPairCount r := rfl
  have hsf {Q : Finset (Card r) → Prop} [DecidablePred Q] : S₀.filter Q =
      (SevenCardHands r).filter (fun s ↦ Q s ∧ ¬ ContainsHand r .onePair s) := by
    ext s; simp only [S₀, Finset.mem_filter]; tauto
  have hU := Finset.card_union_add_card_inter (S₀.filter (fun s ↦ ContainsHand r .straight s))
    (S₀.filter (fun s ↦ ContainsHand r .flush s))
  have hC := Finset.card_filter_add_card_filter_not (s := S₀)
    (fun s ↦ ContainsHand r .straight s ∨ ContainsHand r .flush s)
  rw [← Finset.filter_or, ← Finset.filter_and] at hU
  simp only [hsf, ← stNotOnePairCount_def, ← flNotOnePairCount_def] at hU hC
  rw [show (SevenCardHands r).filter (fun s ↦ (ContainsHand r .straight s ∧
      ContainsHand r .flush s) ∧ ¬ ContainsHand r .onePair s) = (SevenCardHands r).filter
      (fun s ↦ ContainsHand r .straight s ∧ ContainsHand r .flush s ∧ ¬ ContainsHand r .onePair s)
      by ext s; simp [and_assoc], ← stAndFlNotOnePairCount_def] at hU
  rw [show (SevenCardHands r).filter (fun s ↦ ¬ (ContainsHand r .straight s ∨
      ContainsHand r .flush s) ∧ ¬ ContainsHand r .onePair s) = nothingHands r by
      ext s; simp only [nothingHands, Finset.mem_filter]; tauto, card_nothingHands] at hC
  exact ⟨by omega, filter_onePair_split r (ContainsHand r .straight),
    filter_onePair_split r (ContainsHand r .flush)⟩

private theorem card_straightRankSubsets_seven_le (r : ℕ) :
    (straightRankSubsets r 7).card ≤ r.choose 7 := (Finset.card_filter_le _ _).trans
  (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

/-- Table 2 set-theoretic inclusion-exclusion formula for "nothing" hands (`NO`). -/
theorem nothingCount_table2_sets (r : ℕ) :
    (nothingCount r : ℤ) =
      (noPairCount r : ℤ) - (freq r .straight : ℤ) + stAndOnePairCount r -
        (freq r .flush : ℤ) + flAndOnePairCount r + stAndFlNotOnePairCount r := by
  obtain ⟨h1, h2, h3⟩ := nothingCount_add_identities r; zify at h1 h2 h3; linarith

/-- Table 2 inclusion-exclusion formula for "nothing" hands (`NO`). -/
theorem nothingCount_table2 (r : ℕ) :
    (nothingCount r : ℤ) =
      r.choose 7 * 4 ^ 7 - (freq r .straight : ℤ) + stAndOnePairCount r -
        (freq r .flush : ℤ) + flAndOnePairCount r + stAndFlNotOnePairCount r := by
  rw [nothingCount_table2_sets, noPairCount_eq]; push_cast; ring

/-- Closed form `nothingCount r = 15540 * (r.choose 7 - (straightRankSubsets r 7).card)`. -/
theorem nothingCount_eq_closed (r : ℕ) :
    nothingCount r = 15540 * (r.choose 7 - (straightRankSubsets r 7).card) := by
  have h1 := (nothingCount_add_identities r).1
  rw [noPairCount_eq, stNotOnePairCount_eq, flNotOnePairCount_eq,
    stAndFlNotOnePairCount_eq] at h1
  zify [card_straightRankSubsets_seven_le r] at h1 ⊢; linarith

/-- Exact scaled polynomial for `nothingCount` (`NO`) valid for `r ≥ 6`. -/
theorem nothingCount_poly {r : ℕ} (hr : 6 ≤ r) :
    5040 * (nothingCount r : ℤ) =
      15540 * (r : ℤ) ^ 7 - 326340 * (r : ℤ) ^ 6 + 2719500 * (r : ℤ) ^ 5 -
        11421900 * (r : ℤ) ^ 4 - 13923840 * (r : ℤ) ^ 3 + 599160240 * (r : ℤ) ^ 2 -
        3239157600 * (r : ℤ) + 5404190400 := by
  rw [nothingCount_eq_closed, Nat.mul_sub]
  zify [Nat.mul_le_mul_left 15540 (card_straightRankSubsets_seven_le r)]
  rw [card_straightRankSubsets_seven hr]; refine Int.cast_injective (α := ℚ) ?_; push_cast
  rw [choose_seven_rat, choose_two_rat, choose_two_rat, Nat.cast_sub (by omega : 4 ≤ r),
    Nat.cast_sub (by omega : 5 ≤ r), Nat.cast_sub hr]; push_cast; ring

/-! ### Asymptotic equivalences (`Asymptotics.IsEquivalent Filter.atTop`) -/

private theorem isEquivalent_of_poly_scaled {f : ℕ → ℕ} {g : ℕ → ℤ} {r₀ d : ℕ}
    {c : ℝ} (b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) (hg : ∀ r : ℕ, r₀ ≤ r → 5040 * (f r : ℤ) = g r)
    (heq : ∀ r : ℕ, r₀ ≤ r → (r : ℝ) ≠ 0 → (g r : ℝ) = 5040 * c * (r : ℝ) ^ d *
      (1 + b₁ * (r : ℝ)⁻¹ + b₂ * (r : ℝ)⁻¹ ^ 2 + b₃ * (r : ℝ)⁻¹ ^ 3 + b₄ * (r : ℝ)⁻¹ ^ 4 +
        b₅ * (r : ℝ)⁻¹ ^ 5 + b₆ * (r : ℝ)⁻¹ ^ 6 + b₇ * (r : ℝ)⁻¹ ^ 7))
    (hr₀ : 1 ≤ r₀ := by decide) (hc0 : c ≠ 0 := by norm_num) :
    (fun r : ℕ ↦ (f r : ℝ)) ~[Filter.atTop] fun r ↦ c * (r : ℝ) ^ d := by
  have hinv : Filter.Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have ht (a : ℝ) (k : ℕ) (hk : k ≠ 0 := by decide) :
      Filter.Tendsto (fun r : ℕ ↦ a * (r : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, zero_pow hk] using (tendsto_const_nhds (x := a)).mul (hinv.pow k)
  have hlim : Filter.Tendsto (fun r : ℕ ↦ 1 + b₁ * (r : ℝ)⁻¹ + b₂ * (r : ℝ)⁻¹ ^ 2 +
      b₃ * (r : ℝ)⁻¹ ^ 3 + b₄ * (r : ℝ)⁻¹ ^ 4 + b₅ * (r : ℝ)⁻¹ ^ 5 +
      b₆ * (r : ℝ)⁻¹ ^ 6 + b₇ * (r : ℝ)⁻¹ ^ 7) Filter.atTop (nhds 1) := by
    simpa only [pow_one, add_zero] using (((((((tendsto_const_nhds (x := (1 : ℝ))).add
      (ht b₁ 1)).add (ht b₂ 2)).add (ht b₃ 3)).add (ht b₄ 4)).add (ht b₅ 5)).add
      (ht b₆ 6)).add (ht b₇ 7)
  refine Asymptotics.isEquivalent_of_tendsto_one (Filter.Tendsto.congr'
    (Filter.eventually_atTop.mpr ⟨r₀, fun r hr ↦ ?_⟩) hlim)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := congrArg ((↑) : ℤ → ℝ) (hg r hr); push_cast at h
  dsimp only [Pi.div_apply]; symm; rw [div_eq_iff (mul_ne_zero hc0 (pow_ne_zero d hr0))]
  have h2 := heq r hr hr0; linarith

/-- Table 2 asymptotic equivalence for straight flush (`SF`): `freq_r(SF) ~ 32 r^3`. -/
theorem freq_straightFlush_isEquivalent :
    (fun r : ℕ ↦ (freq r .straightFlush : ℝ)) ~[Filter.atTop] fun r ↦ 32 * (r : ℝ) ^ 3 :=
  isEquivalent_of_poly_scaled (r₀ := 6) (d := 3) (-1008000 / 161280) (2076480 / 161280)
    (-1391040 / 161280) 0 0 0 0 (fun _ hr ↦ freq_straightFlush_poly hr)
    fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Table 2 asymptotic equivalence for straight (`ST`): `freq_r(ST) ~ 8192 r^3`. -/
theorem freq_straight_isEquivalent :
    (fun r : ℕ ↦ (freq r .straight : ℝ)) ~[Filter.atTop] fun r ↦ 8192 * (r : ℝ) ^ 3 :=
  isEquivalent_of_poly_scaled (r₀ := 6) (d := 3) (-474808320 / 41287680) (1896652800 / 41287680)
    (-2593382400 / 41287680) 0 0 0 0 (fun _ hr ↦ freq_straight_poly hr)
    fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Table 2 asymptotic equivalence for four-of-a-kind (`4X`): `freq_r(4X) ~ (32/3) r^4`. -/
theorem freq_fourOfAKind_isEquivalent :
    (fun r : ℕ ↦ (freq r .fourOfAKind : ℝ)) ~[Filter.atTop] fun r ↦ (32 / 3 : ℝ) * (r : ℝ) ^ 4 :=
  isEquivalent_of_poly_scaled (r₀ := 1) (d := 4) (-201600 / 53760) (248640 / 53760)
    (-100800 / 53760) 0 0 0 0 (fun r _ ↦ freq_fourOfAKind_poly r)
    fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Table 2 asymptotic equivalence for full house (`FH`): `freq_r(FH) ~ 192 r^4`. -/
theorem freq_fullHouse_isEquivalent :
    (fun r : ℕ ↦ (freq r .fullHouse : ℝ)) ~[Filter.atTop] fun r ↦ 192 * (r : ℝ) ^ 4 :=
  isEquivalent_of_poly_scaled (r₀ := 1) (d := 4) (-5160960 / 967680) (8729280 / 967680)
    (-4536000 / 967680) 0 0 0 0 (fun r _ ↦ freq_fullHouse_poly r)
    fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Table 2 asymptotic equivalence for three-of-a-kind (`3X`): `freq_r(3X) ~ (128/3) r^5`. -/
theorem freq_threeOfAKind_isEquivalent :
    (fun r : ℕ ↦ (freq r .threeOfAKind : ℝ)) ~[Filter.atTop]
      fun r ↦ (128 / 3 : ℝ) * (r : ℝ) ^ 5 :=
  isEquivalent_of_poly_scaled (r₀ := 1) (d := 5) (-1128960 / 215040) (2042880 / 215040)
    (-1431360 / 215040) (302400 / 215040) 0 0 0 (fun r _ ↦ freq_threeOfAKind_poly r)
    fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Table 2 asymptotic equivalence for two-pair (`2P`): `freq_r(2P) ~ 192 r^5`. -/
theorem freq_twoPair_isEquivalent :
    (fun r : ℕ ↦ (freq r .twoPair : ℝ)) ~[Filter.atTop] fun r ↦ 192 * (r : ℝ) ^ 5 :=
  isEquivalent_of_poly_scaled (r₀ := 1) (d := 5) (-7929600 / 967680) (24030720 / 967680)
    (-31080000 / 967680) (14011200 / 967680) 0 0 0 (fun r _ ↦ freq_twoPair_poly r)
    fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Table 2 asymptotic equivalence for one-pair (`1P`): `freq_r(1P) ~ (256/5) r^6`. -/
theorem freq_onePair_isEquivalent :
    (fun r : ℕ ↦ (freq r .onePair : ℝ)) ~[Filter.atTop] fun r ↦ (256 / 5 : ℝ) * (r : ℝ) ^ 6 :=
  isEquivalent_of_poly_scaled (r₀ := 1) (d := 6) (-2688000 / 258048) (11854080 / 258048)
    (-26503680 / 258048) (28873152 / 258048) (-11793600 / 258048) 0 0
    (fun r _ ↦ freq_onePair_poly r) fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Table 2 asymptotic equivalence for flush (`FL`): `freq_r(FL) ~ (211/1260) r^7`. -/
theorem freq_flush_isEquivalent :
    (fun r : ℕ ↦ (freq r .flush : ℝ)) ~[Filter.atTop] fun r ↦ (211 / 1260 : ℝ) * (r : ℝ) ^ 7 :=
  isEquivalent_of_poly_scaled (r₀ := 1) (d := 7) (-9156 / 844) (36820 / 844) (-68460 / 844)
    (60256 / 844) (-23184 / 844) (2880 / 844) 0 (fun r _ ↦ freq_flush_poly r)
    fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Table 2 asymptotic equivalence for "nothing" hands (`NO`): `NO(r) ~ (37/12) r^7`. -/
theorem nothingCount_isEquivalent :
    (fun r : ℕ ↦ (nothingCount r : ℝ)) ~[Filter.atTop] fun r ↦ (37 / 12 : ℝ) * (r : ℝ) ^ 7 :=
  isEquivalent_of_poly_scaled (r₀ := 6) (d := 7) (-326340 / 15540) (2719500 / 15540)
    (-11421900 / 15540) (-13923840 / 15540) (599160240 / 15540) (-3239157600 / 15540)
    (5404190400 / 15540) (fun _ hr ↦ nothingCount_poly hr)
    fun r _ hr0 ↦ by push_cast; field_simp; ring
/-- Asymptotic equivalence for high-card (`HC`): `freq_r(HC) ~ (1024/315) r^7`. -/
theorem freq_highCard_isEquivalent :
    (fun r : ℕ ↦ (freq r .highCard : ℝ)) ~[Filter.atTop] fun r ↦ (1024 / 315 : ℝ) * (r : ℝ) ^ 7 :=
  isEquivalent_of_poly_scaled (r₀ := 1) (d := 7) (-86016 / 16384) (179200 / 16384)
    (-188160 / 16384) (103936 / 16384) (-28224 / 16384) (2880 / 16384) 0
    (fun r _ ↦ freq_highCard_poly r) fun r _ hr0 ↦ by push_cast; field_simp; ring

end

end Papers.arxiv_2511_06145
