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
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2511_06145.Defs
public import Papers.arxiv_2511_06145.ShowdownAtoms

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2511_06145.ExactFormulas
import Papers.arxiv_2511_06145.FrequencyRankings
import Papers.arxiv_2511_06145.ShowdownTableAndParadox
import TauCeti.Data.Nat.Choose.Cast

/-!
# Iterated Showdown Dynamics, `r ≥ 761` Stabilization, and Table 2 Asymptotics

Complete formalization under standard Lean axioms of the iterated showdown ranking dynamics
(Section 3.1, Footnote 3) and their asymptotic stabilization via Table 2 (`r ≥ 761` and
`Filter.atTop`):

- `atomPolyScaled`, `five_thousand_forty_mul_atomCount`, `polyShowdownScaled`,
  `iterShowdownScaledB`, `iterShowdownBeats_iff_iterShowdownScaledB`: `5040`-scaled degree-`≤ 7`
  integer polynomials valid for all `r ≥ 8`, enabling sub-second exact evaluation.
- `shortDeck_iterShowdown_two_cycle` (`r = 9`), `standardDeck_iterShowdown_two_cycle` (`r = 13`),
  `ranks_35_iterShowdown_two_cycle` (`r = 35`): alternating 2-cycles under iterated showdown.
- `ranks_23_iterShowdown_fixed_point` (`r = 23`),
  `ranks_760_iterShowdown_converges_one_step` (`r = 760`): finite-step convergence.
- `showdownPoly761`, `showdownFreq_ge_761_poly`, `showdownFreq_ge_761_strict_chain`,
  `showdownBeats_eq_freqBeats_of_ge_761`, `iterShowdownBeats_eq_freqBeats_of_ge_761`,
  `eventually_iterShowdownBeats_eq_freqBeats`: global stabilization for all `r ≥ 761`.
- `showdownFreq_isEquivalent`, `showdownFreq_canonicalFreqBeats_isEquivalent`: Table 2
  `Asymptotics.IsEquivalent Filter.atTop` for all nine `HandType` showdown frequencies.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Section 3.1
  (Footnote 3) and Table 2.

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2511_06145

open scoped Asymptotics

public section

/-! ### Scaled integer atom polynomials (`r ≥ 8`) and fast iterated showdown -/

/-- Exact `5040`-scaled integer polynomial `5040 * atomCount r a` valid for all `r ≥ 8`. -/
def atomPolyScaled (r : ℕ) (a : HandAtom) : ℤ :=
  let z : ℤ := r
  match a with
  | .fhAndFourOfAKind => 120960 * z ^ 3 - 342720 * z ^ 2 + 221760 * z
  | .fourOfAKindOnly => 53760 * z ^ 4 - 322560 * z ^ 3 + 591360 * z ^ 2 - 322560 * z
  | .fhNotFourOfAKind =>
      967680 * z ^ 4 - 5281920 * z ^ 3 + 9072000 * z ^ 2 - 4757760 * z
  | .threePair => 725760 * z ^ 4 - 4354560 * z ^ 3 + 7983360 * z ^ 2 - 4354560 * z
  | .twoPairSF => 1814400 * z - 5443200
  | .twoPairFl => 15120 * z ^ 5 - 151200 * z ^ 4 + 529200 * z ^ 3 - 756000 * z ^ 2 -
      1451520 * z + 5443200
  | .twoPairSt => 114307200 * z - 342921600
  | .twoPairNone => 952560 * z ^ 5 - 9525600 * z ^ 4 + 33339600 * z ^ 3 - 47628000 * z ^ 2 -
      91445760 * z + 342921600
  | .threeOfAKindSF => 302400 * z - 907200
  | .threeOfAKindFl => 2520 * z ^ 5 - 25200 * z ^ 4 + 88200 * z ^ 3 - 126000 * z ^ 2 -
      241920 * z + 907200
  | .threeOfAKindSt => 25502400 * z - 76507200
  | .threeOfAKindNone => 212520 * z ^ 5 - 2125200 * z ^ 4 + 7438200 * z ^ 3 - 10626000 * z ^ 2 -
      20401920 * z + 76507200
  | .onePairSF => 1330560 * z ^ 2 - 11007360 * z + 21409920
  | .onePairFlSt => 4838400 * z ^ 2 - 44513280 * z + 95800320
  | .onePairFl => 8568 * z ^ 6 - 128520 * z ^ 5 + 728280 * z ^ 4 - 1927800 * z ^ 3 -
      3821328 * z ^ 2 + 54492480 * z - 117210240
  | .onePairSt => 179625600 * z ^ 2 - 1616630400 * z + 3412886400
  | .onePairNone => 249480 * z ^ 6 - 3742200 * z ^ 5 + 21205800 * z ^ 4 - 56133000 * z ^ 3 -
      111268080 * z ^ 2 + 1586692800 * z - 3412886400
  | .noPairSF => 161280 * z ^ 3 - 2338560 * z ^ 2 + 10967040 * z - 16450560
  | .noPairFlSt => 1965600 * z ^ 3 - 31691520 * z ^ 2 + 165564000 * z - 277058880
  | .noPairFl => 844 * z ^ 7 - 17724 * z ^ 6 + 147700 * z ^ 5 - 620340 * z ^ 4 -
      756224 * z ^ 3 + 32541264 * z ^ 2 - 175923360 * z + 293509440
  | .noPairSt => 39160800 * z ^ 3 - 626572800 * z ^ 2 + 3250346400 * z - 5404190400
  | .noPairNone => 15540 * z ^ 7 - 326340 * z ^ 6 + 2719500 * z ^ 5 - 11421900 * z ^ 4 -
      13923840 * z ^ 3 + 599160240 * z ^ 2 - 3239157600 * z + 5404190400

private theorem choose_two_int (n : ℕ) : 2 * (n.choose 2 : ℤ) = (n : ℤ) * (n - 1) := by
  have h := Nat.cast_choose_mul_sub (R := ℤ) n 1
  rw [Nat.choose_one_right] at h; push_cast at h; linarith

private theorem choose_three_int (n : ℕ) :
    6 * (n.choose 3 : ℤ) = (n : ℤ) * (n - 1) * (n - 2) := by
  have h := Nat.cast_choose_mul_sub (R := ℤ) n 2
  have h2 := choose_two_int n; push_cast at h
  linear_combination -2 * h + ((n : ℤ) - 2) * h2

private theorem choose_four_int (n : ℕ) :
    24 * (n.choose 4 : ℤ) = (n : ℤ) * (n - 1) * (n - 2) * (n - 3) := by
  have h := Nat.cast_choose_mul_sub (R := ℤ) n 3
  have h3 := choose_three_int n; push_cast at h
  linear_combination -6 * h + ((n : ℤ) - 3) * h3

private theorem choose_five_int (n : ℕ) :
    120 * (n.choose 5 : ℤ) = (n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  have h := Nat.cast_choose_mul_sub (R := ℤ) n 4
  have h4 := choose_four_int n; push_cast at h
  linear_combination -24 * h + ((n : ℤ) - 4) * h4

private theorem choose_six_int (n : ℕ) :
    720 * (n.choose 6 : ℤ) = (n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
  have h := Nat.cast_choose_mul_sub (R := ℤ) n 5
  have h5 := choose_five_int n; push_cast at h
  linear_combination -120 * h + ((n : ℤ) - 5) * h5

private theorem choose_seven_int (n : ℕ) : 5040 * (n.choose 7 : ℤ) =
    (n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) := by
  have h := Nat.cast_choose_mul_sub (R := ℤ) n 6
  have h6 := choose_six_int n; push_cast at h
  linear_combination -720 * h + ((n : ℤ) - 6) * h6

private theorem sr6_int {r : ℕ} (hr : 6 ≤ r) :
    ((r ^ 2 + 19 - 9 * r : ℕ) : ℤ) = (r : ℤ) ^ 2 - 9 * r + 19 := by
  zify [show 9 * r ≤ r ^ 2 + 19 by nlinarith]; ring

private theorem sr7_two_int {r : ℕ} (hr : 6 ≤ r) :
    2 * (((r - 5).choose 2 + (r - 4) * (r - 6).choose 2 : ℕ) : ℤ) =
      (r : ℤ) ^ 3 - 16 * (r : ℤ) ^ 2 + 83 * r - 138 := by
  push_cast; rw [mul_add, choose_two_int, mul_left_comm, choose_two_int]
  zify [show 4 ≤ r by omega, show 5 ≤ r by omega, hr]; ring

private theorem scaled_sub_eq {a b : ℕ} {A B C : ℤ}
    (ha : 5040 * (a : ℤ) = A) (hb : 5040 * (b : ℤ) = B) (hle : B ≤ A) (hC : A - B = C) :
    5040 * ((a - b : ℕ) : ℤ) = C := by
  zify [show b ≤ a by omega]; linarith

private theorem scaled_sub_sub_eq {a b c : ℕ} {A B C D : ℤ}
    (ha : 5040 * (a : ℤ) = A) (hb : 5040 * (b : ℤ) = B) (hc : 5040 * (c : ℤ) = C)
    (hle : B + C ≤ A) (hD : A - B - C = D) :
    5040 * ((a - b - c : ℕ) : ℤ) = D := by
  zify [show b ≤ a by omega, show c ≤ a - b by omega]; linarith

private theorem five_thousand_forty_mul_polyAtomCount {r : ℕ} (hr : 8 ≤ r) (a : HandAtom) :
    5040 * (polyAtomCount r a : ℤ) = atomPolyScaled r a := by
  set t : ℤ := (r : ℤ) - 8; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 8 := by omega
  have hc2 := choose_two_int r; have hc2m1 := choose_two_int (r - 1)
  have hc2m2 := choose_two_int (r - 2); have hc2m5 := choose_two_int (r - 5)
  have hc3 := choose_three_int r; have hc3m1 := choose_three_int (r - 1)
  have hc3m2 := choose_three_int (r - 2); have hc4m1 := choose_four_int (r - 1)
  have hc5 := choose_five_int r; have hc5m1 := choose_five_int (r - 1)
  have hc6 := choose_six_int r; have hc7 := choose_seven_int r
  have hsr6 := sr6_int (show 6 ≤ r by omega)
  have hsr7 := sr7_two_int (show 6 ≤ r by omega)
  have hch5 : 5040 * (r.choose 5 : ℤ) = 42 * (r : ℤ) ^ 5 - 420 * (r : ℤ) ^ 4 +
      1470 * (r : ℤ) ^ 3 - 2100 * (r : ℤ) ^ 2 + 1008 * r := by linear_combination 42 * hc5
  have hch7 : 5040 * (r.choose 7 : ℤ) = (r : ℤ) ^ 7 - 21 * (r : ℤ) ^ 6 + 175 * (r : ℤ) ^ 5 -
      735 * (r : ℤ) ^ 4 + 1624 * (r : ℤ) ^ 3 - 1764 * (r : ℤ) ^ 2 + 720 * r := by
    linear_combination hc7
  have hsr5_5040 : 5040 * ((r - 3 : ℕ) : ℤ) = 5040 * (r : ℤ) - 15120 := by
    zify [show 3 ≤ r by omega]; ring
  have hsr7_5040 : 5040 * (((r - 5).choose 2 + (r - 4) * (r - 6).choose 2 : ℕ) : ℤ) =
      2520 * (r : ℤ) ^ 3 - 40320 * (r : ℤ) ^ 2 + 209160 * r - 347760 := by
    linear_combination 2520 * hsr7
  have h360c5 : 5040 * ((360 * r.choose 5 : ℕ) : ℤ) =
      360 * (42 * (r : ℤ) ^ 5 - 420 * (r : ℤ) ^ 4 + 1470 * (r : ℤ) ^ 3 - 2100 * (r : ℤ) ^ 2 +
        1008 * r) := by
    push_cast; linear_combination 360 * hch5
  have h360s5 : 5040 * ((360 * (r - 3) : ℕ) : ℤ) = 360 * (5040 * (r : ℤ) - 15120) := by
    push_cast; linear_combination 360 * hsr5_5040
  have h60c5 : 5040 * ((60 * r.choose 5 : ℕ) : ℤ) = 60 * (42 * (r : ℤ) ^ 5 - 420 * (r : ℤ) ^ 4 +
      1470 * (r : ℤ) ^ 3 - 2100 * (r : ℤ) ^ 2 + 1008 * r) := by
    push_cast; linear_combination 60 * hch5
  have h60s5 : 5040 * ((60 * (r - 3) : ℕ) : ℤ) = 60 * (5040 * (r : ℤ) - 15120) := by
    push_cast; linear_combination 60 * hsr5_5040
  have h844c7 : 5040 * ((844 * r.choose 7 : ℕ) : ℤ) = 844 * ((r : ℤ) ^ 7 - 21 * (r : ℤ) ^ 6 +
      175 * (r : ℤ) ^ 5 - 735 * (r : ℤ) ^ 4 + 1624 * (r : ℤ) ^ 3 - 1764 * (r : ℤ) ^ 2 +
      720 * r) := by push_cast; linear_combination 844 * hch7
  have h844s7 : 5040 * ((844 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) : ℕ) : ℤ) =
      844 * (2520 * (r : ℤ) ^ 3 - 40320 * (r : ℤ) ^ 2 + 209160 * r - 347760) := by
    rw [Nat.cast_mul]; linear_combination 844 * hsr7_5040
  have hsr5_le_ch5 : 5040 * ((r - 3 : ℕ) : ℤ) ≤ 5040 * (r.choose 5 : ℤ) := by
    have hpos : 0 ≤ 42 * t ^ 5 + 1260 * t ^ 4 + 14910 * t ^ 3 + 86940 * t ^ 2 +
        244608 * t + 257040 := by positivity
    rw [hch5, hsr5_5040]; linear_combination hpos + (by rw [hr_eq]; ring :
      42 * (r : ℤ) ^ 5 - 420 * (r : ℤ) ^ 4 + 1470 * (r : ℤ) ^ 3 - 2100 * (r : ℤ) ^ 2 +
        1008 * r - (5040 * r - 15120) = 42 * t ^ 5 + 1260 * t ^ 4 + 14910 * t ^ 3 +
        86940 * t ^ 2 + 244608 * t + 257040)
  have hsr7_le_ch7 : 5040 * (((r - 5).choose 2 + (r - 4) * (r - 6).choose 2 : ℕ) : ℤ) ≤
      5040 * (r.choose 7 : ℤ) := by
    have hpos : 0 ≤ t ^ 7 + 35 * t ^ 6 + 511 * t ^ 5 + 4025 * t ^ 4 + 15904 * t ^ 3 +
        28700 * t ^ 2 + 21384 * t + 5040 := by positivity
    rw [hch7, hsr7_5040]; linear_combination hpos + (by rw [hr_eq]; ring :
      (r : ℤ) ^ 7 - 21 * (r : ℤ) ^ 6 + 175 * (r : ℤ) ^ 5 - 735 * (r : ℤ) ^ 4 +
        1624 * (r : ℤ) ^ 3 - 1764 * (r : ℤ) ^ 2 + 720 * r - (2520 * r ^ 3 - 40320 * r ^ 2 +
        209160 * r - 347760) = t ^ 7 + 35 * t ^ 6 + 511 * t ^ 5 + 4025 * t ^ 4 +
        15904 * t ^ 3 + 28700 * t ^ 2 + 21384 * t + 5040)
  have hflst_le : (r - 3) * (r - 5) ≤ 6 * (r ^ 2 + 19 - 9 * r) := by
    have hpos : 0 ≤ 5 * t ^ 2 + 34 * t + 51 := by positivity
    have hd : (6 * (r ^ 2 + 19 - 9 * r : ℕ) : ℤ) - ((r - 3) * (r - 5) : ℕ) =
        5 * t ^ 2 + 34 * t + 51 := by
      zify [show 3 ≤ r by omega, show 5 ≤ r by omega]; rw [hsr6, hr_eq]; ring
    omega
  have hc1sf : 5040 * ((4 * (18 * (r ^ 2 + 19 - 9 * r) + 48 * (r - 5) * (r - 3)) : ℕ) : ℤ) =
      1330560 * (r : ℤ) ^ 2 - 11007360 * r + 21409920 := by
    zify [show 3 ≤ r by omega, show 5 ≤ r by omega]; rw [hsr6]; ring
  have hc1flst : 5040 * ((192 * (6 * (r ^ 2 + 19 - 9 * r) - (r - 3) * (r - 5)) : ℕ) : ℤ) =
      4838400 * (r : ℤ) ^ 2 - 44513280 * r + 95800320 := by
    zify [hflst_le, show 3 ≤ r by omega, show 5 ≤ r by omega]; rw [hsr6]; ring
  have hc1all : 5040 * ((4 * (18 * r.choose 6 + 48 * (r - 5) * r.choose 5) : ℕ) : ℤ) =
      8568 * (r : ℤ) ^ 6 - 128520 * (r : ℤ) ^ 5 + 728280 * (r : ℤ) ^ 4 - 1927800 * (r : ℤ) ^ 3 +
        2347632 * (r : ℤ) ^ 2 - 1028160 * r := by
    zify [show 5 ≤ r by omega] at hc6 hc5 ⊢
    linear_combination 504 * hc6 + 8064 * ((r : ℤ) - 5) * hc5
  have hc0sf : 5040 * ((4 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2 +
      3 * (r - 6) * (r ^ 2 + 19 - 9 * r) + 9 * (r - 5).choose 2 * (r - 3)) : ℕ) : ℤ) =
      161280 * (r : ℤ) ^ 3 - 2338560 * (r : ℤ) ^ 2 + 10967040 * r - 16450560 := by
    zify [show 3 ≤ r by omega, show 4 ≤ r by omega, show 5 ≤ r by omega,
      show 6 ≤ r by omega] at hc2m5 hsr7 ⊢
    linear_combination 10080 * hsr7 + 60480 * ((r : ℤ) - 6) * hsr6 +
      90720 * ((r : ℤ) - 3) * hc2m5
  cases a
  · change 5040 * ((r * (r - 1) * 4 + r * (r - 1) * (r - 2) * 24 : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]; zify [show 1 ≤ r by omega, show 2 ≤ r by omega]; ring
  · change 5040 * ((r * (r - 1).choose 3 * 64 : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]; zify [show 1 ≤ r by omega] at hc3m1 ⊢
    linear_combination 53760 * (r : ℤ) * hc3m1
  · change 5040 * ((r.choose 2 * (r - 2) * 64 + r * (r - 1).choose 2 * 144 +
        r * (r - 1) * (r - 2).choose 2 * 384 : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    zify [show 1 ≤ r by omega, show 2 ≤ r by omega] at hc2m1 hc2m2 ⊢
    linear_combination 161280 * ((r : ℤ) - 2) * hc2 + 362880 * (r : ℤ) * hc2m1 +
      967680 * (r : ℤ) * ((r : ℤ) - 1) * hc2m2
  · change 5040 * ((r.choose 3 * (r - 3) * 864 : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]; zify [show 3 ≤ r by omega]
    linear_combination 725760 * ((r : ℤ) - 3) * hc3
  · change 5040 * ((360 * (r - 3) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]; push_cast; linear_combination 360 * hsr5_5040
  · change 5040 * ((360 * r.choose 5 - 360 * (r - 3) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    exact scaled_sub_eq h360c5 h360s5 (by linarith) (by ring)
  · change 5040 * ((23040 * (r - 3) - 360 * (r - 3) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have h23040 : 5040 * ((23040 * (r - 3) : ℕ) : ℤ) = 23040 * (5040 * (r : ℤ) - 15120) := by
      push_cast; linear_combination 23040 * hsr5_5040
    exact scaled_sub_eq h23040 h360s5 (by omega) (by ring)
  · change 5040 * ((r.choose 2 * (r - 2).choose 3 * 2304 - 23040 * (r - 3) -
        (360 * r.choose 5 - 360 * (r - 3)) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have ha : 5040 * ((r.choose 2 * (r - 2).choose 3 * 2304 : ℕ) : ℤ) =
        967680 * (r : ℤ) ^ 5 - 9676800 * (r : ℤ) ^ 4 + 33868800 * (r : ℤ) ^ 3 -
          48384000 * (r : ℤ) ^ 2 + 23224320 * r := by
      zify [show 2 ≤ r by omega] at hc3m2 ⊢
      linear_combination 967680 * (2 * (r.choose 2 : ℤ) * hc3m2 +
        ((r : ℤ) - 2) * ((r : ℤ) - 3) * ((r : ℤ) - 4) * hc2)
    have hb : 5040 * ((23040 * (r - 3) : ℕ) : ℤ) = 23040 * (5040 * (r : ℤ) - 15120) := by
      push_cast; linear_combination 23040 * hsr5_5040
    have hc := scaled_sub_eq h360c5 h360s5 (by linarith) rfl
    have hpos : 0 ≤ 952560 * t ^ 5 + 28576800 * t ^ 4 + 338158800 * t ^ 3 +
        1971799200 * t ^ 2 + 5547709440 * t + 5829667200 := by positivity
    exact scaled_sub_sub_eq ha hb hc (by rw [hr_eq]; linarith) (by ring)
  · change 5040 * ((60 * (r - 3) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]; push_cast; linear_combination 60 * hsr5_5040
  · change 5040 * ((60 * r.choose 5 - 60 * (r - 3) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    exact scaled_sub_eq h60c5 h60s5 (by linarith) (by ring)
  · change 5040 * ((5120 * (r - 3) - 60 * (r - 3) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have h5120 : 5040 * ((5120 * (r - 3) : ℕ) : ℤ) = 5120 * (5040 * (r : ℤ) - 15120) := by
      push_cast; linear_combination 5120 * hsr5_5040
    exact scaled_sub_eq h5120 h60s5 (by omega) (by ring)
  · change 5040 * ((r * (r - 1).choose 4 * 1024 - 5120 * (r - 3) -
        (60 * r.choose 5 - 60 * (r - 3)) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have ha : 5040 * ((r * (r - 1).choose 4 * 1024 : ℕ) : ℤ) =
        215040 * (r : ℤ) ^ 5 - 2150400 * (r : ℤ) ^ 4 + 7526400 * (r : ℤ) ^ 3 -
          10752000 * (r : ℤ) ^ 2 + 5160960 * r := by
      zify [show 1 ≤ r by omega] at hc4m1 ⊢; linear_combination 215040 * (r : ℤ) * hc4m1
    have hb : 5040 * ((5120 * (r - 3) : ℕ) : ℤ) = 5120 * (5040 * (r : ℤ) - 15120) := by
      push_cast; linear_combination 5120 * hsr5_5040
    have hc := scaled_sub_eq h60c5 h60s5 (by linarith) rfl
    have hpos : 0 ≤ 212520 * t ^ 5 + 6375600 * t ^ 4 + 75444600 * t ^ 3 + 439916400 * t ^ 2 +
        1237716480 * t + 1300622400 := by positivity
    exact scaled_sub_sub_eq ha hb hc (by rw [hr_eq]; linarith) (by ring)
  · change 5040 * ((4 * (18 * (r ^ 2 + 19 - 9 * r) + 48 * (r - 5) * (r - 3)) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]; exact hc1sf
  · change 5040 * ((192 * (6 * (r ^ 2 + 19 - 9 * r) - (r - 3) * (r - 5)) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]; exact hc1flst
  · change 5040 * ((4 * (18 * r.choose 6 + 48 * (r - 5) * r.choose 5) -
        (4 * (18 * (r ^ 2 + 19 - 9 * r) + 48 * (r - 5) * (r - 3)) +
          192 * (6 * (r ^ 2 + 19 - 9 * r) - (r - 3) * (r - 5))) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have hb : 5040 * ((4 * (18 * (r ^ 2 + 19 - 9 * r) + 48 * (r - 5) * (r - 3)) +
        192 * (6 * (r ^ 2 + 19 - 9 * r) - (r - 3) * (r - 5)) : ℕ) : ℤ) =
        6168960 * (r : ℤ) ^ 2 - 55520640 * r + 117210240 := by
      rw [Nat.cast_add, mul_add, hc1sf, hc1flst]; ring
    have hpos : 0 ≤ 8568 * t ^ 6 + 282744 * t ^ 5 + 3812760 * t ^ 4 + 26860680 * t ^ 3 +
        97966512 * t ^ 2 + 167178816 * t + 104872320 := by positivity
    exact scaled_sub_eq hc1all hb (by rw [hr_eq]; linarith) (by ring)
  · change 5040 * ((36864 * (r ^ 2 + 19 - 9 * r) -
        (4 * (18 * (r ^ 2 + 19 - 9 * r) + 48 * (r - 5) * (r - 3)) +
          192 * (6 * (r ^ 2 + 19 - 9 * r) - (r - 3) * (r - 5))) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have ha : 5040 * ((36864 * (r ^ 2 + 19 - 9 * r) : ℕ) : ℤ) =
        185794560 * (r : ℤ) ^ 2 - 1672151040 * r + 3530096640 := by
      push_cast; linear_combination 185794560 * hsr6
    have hb : 5040 * ((4 * (18 * (r ^ 2 + 19 - 9 * r) + 48 * (r - 5) * (r - 3)) +
        192 * (6 * (r ^ 2 + 19 - 9 * r) - (r - 3) * (r - 5)) : ℕ) : ℤ) =
        6168960 * (r : ℤ) ^ 2 - 55520640 * r + 117210240 := by
      rw [Nat.cast_add, mul_add, hc1sf, hc1flst]; ring
    have hpos : 0 ≤ 5040 * (35640 * t ^ 2 + 249480 * t + 392040) := by positivity
    exact scaled_sub_eq ha hb (by rw [hr_eq]; linarith) (by ring)
  · change 5040 * ((r * (r - 1).choose 5 * 6144 - 36864 * (r ^ 2 + 19 - 9 * r) -
        (4 * (18 * r.choose 6 + 48 * (r - 5) * r.choose 5) -
          (4 * (18 * (r ^ 2 + 19 - 9 * r) + 48 * (r - 5) * (r - 3)) +
            192 * (6 * (r ^ 2 + 19 - 9 * r) - (r - 3) * (r - 5)))) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have ha : 5040 * ((r * (r - 1).choose 5 * 6144 : ℕ) : ℤ) =
        258048 * (r : ℤ) ^ 6 - 3870720 * (r : ℤ) ^ 5 + 21934080 * (r : ℤ) ^ 4 -
          58060800 * (r : ℤ) ^ 3 + 70705152 * (r : ℤ) ^ 2 - 30965760 * r := by
      zify [show 1 ≤ r by omega] at hc5m1 ⊢; linear_combination 258048 * (r : ℤ) * hc5m1
    have hb : 5040 * ((36864 * (r ^ 2 + 19 - 9 * r) : ℕ) : ℤ) =
        185794560 * (r : ℤ) ^ 2 - 1672151040 * r + 3530096640 := by
      push_cast; linear_combination 185794560 * hsr6
    have hc_sub : 5040 * ((4 * (18 * (r ^ 2 + 19 - 9 * r) + 48 * (r - 5) * (r - 3)) +
        192 * (6 * (r ^ 2 + 19 - 9 * r) - (r - 3) * (r - 5)) : ℕ) : ℤ) =
        6168960 * (r : ℤ) ^ 2 - 55520640 * r + 117210240 := by
      rw [Nat.cast_add, mul_add, hc1sf, hc1flst]; ring
    have hpos1 : 0 ≤ 8568 * t ^ 6 + 282744 * t ^ 5 + 3812760 * t ^ 4 + 26860680 * t ^ 3 +
        97966512 * t ^ 2 + 167178816 * t + 104872320 := by positivity
    have hc := scaled_sub_eq hc1all hc_sub (by rw [hr_eq]; linarith) rfl
    have hpos2 : 0 ≤ 249480 * t ^ 6 + 8232840 * t ^ 5 + 111018600 * t ^ 4 + 782119800 * t ^ 3 +
        2852554320 * t ^ 2 + 4867853760 * t + 3053635200 := by positivity
    exact scaled_sub_sub_eq ha hb hc (by rw [hr_eq]; linarith) (by ring)
  · change 5040 * ((4 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2 +
        3 * (r - 6) * (r ^ 2 + 19 - 9 * r) + 9 * (r - 5).choose 2 * (r - 3)) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]; exact hc0sf
  · change 5040 * ((844 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) -
        4 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2 +
          3 * (r - 6) * (r ^ 2 + 19 - 9 * r) + 9 * (r - 5).choose 2 * (r - 3)) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have hpos : 0 ≤ 2520 * (780 * t ^ 3 + 6144 * t ^ 2 + 14244 * t + 10152) := by positivity
    exact scaled_sub_eq h844s7 hc0sf (by rw [hr_eq]; linarith) (by ring)
  · change 5040 * ((844 * r.choose 7 -
        844 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    exact scaled_sub_eq h844c7 h844s7 (by linarith) (by ring)
  · change 5040 * ((16384 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) -
        844 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have h16384s7 : 5040 * ((16384 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) : ℕ) : ℤ) =
        16384 * (2520 * (r : ℤ) ^ 3 - 40320 * (r : ℤ) ^ 2 + 209160 * r - 347760) := by
      rw [Nat.cast_mul]; linear_combination 16384 * hsr7_5040
    exact scaled_sub_eq h16384s7 h844s7 (by omega) (by ring)
  · change 5040 * ((r.choose 7 * 4 ^ 7 -
        16384 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) -
        (844 * r.choose 7 -
          844 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2)) : ℕ) : ℤ) = _
    dsimp only [atomPolyScaled]
    have ha : 5040 * ((r.choose 7 * 4 ^ 7 : ℕ) : ℤ) =
        16384 * ((r : ℤ) ^ 7 - 21 * (r : ℤ) ^ 6 + 175 * (r : ℤ) ^ 5 - 735 * (r : ℤ) ^ 4 +
          1624 * (r : ℤ) ^ 3 - 1764 * (r : ℤ) ^ 2 + 720 * r) := by
      push_cast; linear_combination 16384 * hch7
    have hb : 5040 * ((16384 * ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) : ℕ) : ℤ) =
        16384 * (2520 * (r : ℤ) ^ 3 - 40320 * (r : ℤ) ^ 2 + 209160 * r - 347760) := by
      rw [Nat.cast_mul]; linear_combination 16384 * hsr7_5040
    have hc := scaled_sub_eq h844c7 h844s7 (by linarith) rfl
    have hpos : 0 ≤ 15540 * t ^ 7 + 543900 * t ^ 6 + 7940940 * t ^ 5 + 62548500 * t ^ 4 +
        247148160 * t ^ 3 + 445998000 * t ^ 2 + 332307360 * t + 78321600 := by positivity
    exact scaled_sub_sub_eq ha hb hc (by rw [hr_eq]; linarith) (by ring)

/-- Exact `5040`-scaled polynomial identity for `atomCount r a` valid for all `r ≥ 8`. -/
theorem five_thousand_forty_mul_atomCount {r : ℕ} (hr : 8 ≤ r) (a : HandAtom) :
    5040 * (atomCount r a : ℤ) = atomPolyScaled r a := by
  rw [atomCount_eq_polyAtomCount (by omega : 6 ≤ r)]
  exact five_thousand_forty_mul_polyAtomCount hr a

private theorem mem_allHandAtoms (a : HandAtom) : a ∈ allHandAtoms := by
  cases a <;> decide

private theorem allHandAtoms_nodup : allHandAtoms.Nodup := by decide

private theorem mem_allHandTypes (h : HandType) : h ∈ allHandTypes := by
  cases h <;> decide

private theorem sum_handAtom {α : Type*} [AddCommMonoid α] (f : HandAtom → α) :
    (∑ a : HandAtom, f a) = (allHandAtoms.map f).sum := by
  have hu : (Finset.univ : Finset HandAtom) = allHandAtoms.toFinset := by
    ext a; simp [mem_allHandAtoms a]
  rw [hu, List.sum_toFinset _ allHandAtoms_nodup]

/-- Fast `5040`-scaled showdown frequency valid for `r ≥ 8` and Boolean ranking `gtb`. -/
def polyShowdownScaled (r : ℕ) (h : HandType) (gtb : HandType → HandType → Bool) : ℤ :=
  (allHandAtoms.map fun a ↦
    if atomHas a h && allHandTypes.all (fun h' ↦ !gtb h h' || !atomHas a h')
    then atomPolyScaled r a
    else 0).sum

/-- Exact `5040`-scaled showdown frequency identity valid for all `r ≥ 8`. -/
theorem five_thousand_forty_mul_showdownFreq {r : ℕ} (hr : 8 ≤ r) (h : HandType)
    {gt : HandType → HandType → Prop} {gtb : HandType → HandType → Bool}
    (hgt : ∀ x y, gt x y ↔ gtb x y = true) :
    5040 * (showdownFreq r h gt : ℤ) = polyShowdownScaled r h gtb := by
  classical
  rw [@showdownFreq_eq_sum_polyAtomCount r (by omega) h gt (Classical.decRel gt),
    Nat.cast_sum, Finset.mul_sum, sum_handAtom]
  refine congrArg List.sum (List.map_congr_left fun a _ ↦ ?_)
  have hcond : (atomHas a h = true ∧ ∀ h' : HandType, gt h h' → atomHas a h' = false) ↔
      (atomHas a h && allHandTypes.all (fun h' ↦ !gtb h h' || !atomHas a h')) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine and_congr_right fun _ ↦ ⟨fun hfor h' _ ↦ ?_, fun hfor h' hgh' ↦ ?_⟩
    · by_cases hb : gtb h h' = true
      · exact Or.inr (hfor h' ((hgt h h').mpr hb))
      · exact Or.inl (Bool.eq_false_iff.mpr hb)
    · rcases hfor h' (mem_allHandTypes h') with hfalse | hatom
      · exact absurd ((hgt h h').mp hgh') (by rw [hfalse]; decide)
      · exact hatom
  by_cases hc : atomHas a h = true ∧ ∀ h' : HandType, gt h h' → atomHas a h' = false
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond.mp hc) hn),
      five_thousand_forty_mul_polyAtomCount hr a]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc),
      ite_eq_right_iff.mpr (fun hp ↦ absurd (hcond.mpr hp) hc), Nat.cast_zero, mul_zero]

/-- Boolean showdown-step ranking computed via `polyShowdownScaled`. -/
def showdownStepScaledB (r : ℕ) (gtb : HandType → HandType → Bool) (h₁ h₀ : HandType) : Bool :=
  decide (polyShowdownScaled r h₀ gtb < polyShowdownScaled r h₁ gtb)

/-- `n`-step iterated Boolean showdown ranking using `polyShowdownScaled`. -/
def iterShowdownScaledB (r : ℕ) (gtb₀ : HandType → HandType → Bool) :
    ℕ → HandType → HandType → Bool
  | 0 => gtb₀
  | n + 1 => showdownStepScaledB r (iterShowdownScaledB r gtb₀ n)

/-- Equivalence between `iterShowdownBeats` and `iterShowdownScaledB` for all `r ≥ 8`. -/
theorem iterShowdownBeats_iff_iterShowdownScaledB {r : ℕ} (hr : 8 ≤ r)
    {gt₀ : HandType → HandType → Prop} {gtb₀ : HandType → HandType → Bool}
    (hgt : ∀ x y, gt₀ x y ↔ gtb₀ x y = true) (n : ℕ) (h₁ h₀ : HandType) :
    iterShowdownBeats r gt₀ n h₁ h₀ ↔ iterShowdownScaledB r gtb₀ n h₁ h₀ = true := by
  induction n generalizing h₁ h₀ with
  | zero => rw [iterShowdownBeats_zero]; exact hgt h₁ h₀
  | succ n ih =>
      rw [iterShowdownBeats_succ, showdownBeats_iff, iterShowdownScaledB, showdownStepScaledB,
        decide_eq_true_iff]
      have h0 :=
        five_thousand_forty_mul_showdownFreq hr h₀ (gtb := iterShowdownScaledB r gtb₀ n) ih
      have h1 :=
        five_thousand_forty_mul_showdownFreq hr h₁ (gtb := iterShowdownScaledB r gtb₀ n) ih
      omega

/-! ### Footnote 3: alternating 2-cycles (`r = 9, 13, 35`) and convergence (`r = 23, 760`) -/

private def orderListB (L : List HandType) (h₁ h₀ : HandType) : Bool :=
  decide (L.idxOf h₀ < L.idxOf h₁)

private def scoreBeatsB (s : HandType → ℕ) (h₁ h₀ : HandType) : Bool :=
  decide (s h₀ < s h₁)

private theorem polyShowdownScaled_congr (r : ℕ) (h : HandType)
    {g₁ g₂ : HandType → HandType → Bool} (hg : ∀ x y, g₁ x y = g₂ x y) :
    polyShowdownScaled r h g₁ = polyShowdownScaled r h g₂ := by
  have hf : g₁ = g₂ := funext fun x ↦ funext fun y ↦ hg x y
  rw [hf]

private theorem showdownStepScaledB_congr (r : ℕ) {g₁ g₂ : HandType → HandType → Bool}
    (hg : ∀ x y, g₁ x y = g₂ x y) (h₁ h₀ : HandType) :
    showdownStepScaledB r g₁ h₁ h₀ = showdownStepScaledB r g₂ h₁ h₀ := by
  rw [showdownStepScaledB, showdownStepScaledB,
    polyShowdownScaled_congr r h₀ hg, polyShowdownScaled_congr r h₁ hg]

private theorem iterShowdownBeats_periodic_of_eq {r : ℕ} {gt₀ : HandType → HandType → Prop}
    {k p : ℕ} (heq : iterShowdownBeats r gt₀ (k + p) = iterShowdownBeats r gt₀ k) :
    ∀ n : ℕ, k ≤ n → iterShowdownBeats r gt₀ (n + p) = iterShowdownBeats r gt₀ n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => simpa using heq
  | succ m ih =>
      rw [show k + (m + 1) + p = (k + m + p) + 1 by omega, iterShowdownBeats_succ, ih,
        ← iterShowdownBeats_succ, show k + m + 1 = k + (m + 1) by omega]

private theorem iterShowdownBeats_const_of_eq {r : ℕ} {gt₀ : HandType → HandType → Prop}
    {k : ℕ} (heq : iterShowdownBeats r gt₀ (k + 1) = iterShowdownBeats r gt₀ k) :
    ∀ n : ℕ, k ≤ n → iterShowdownBeats r gt₀ n = iterShowdownBeats r gt₀ k := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega, iterShowdownBeats_succ, ih,
        ← iterShowdownBeats_succ (n := k), heq]

private theorem iterShowdownBeats_eq_of_scaled {r : ℕ} (hr : 8 ≤ r) {m k : ℕ}
    (hm : ∀ h₁ h₀ : HandType, iterShowdownScaledB r (freqBeatsB r) m h₁ h₀ =
      iterShowdownScaledB r (freqBeatsB r) k h₁ h₀) :
    iterShowdownBeats r (freqBeats r) m = iterShowdownBeats r (freqBeats r) k := by
  funext h₁ h₀; apply propext
  rw [iterShowdownBeats_iff_iterShowdownScaledB hr (freqBeats_iff_freqBeatsB (by omega)) m,
    iterShowdownBeats_iff_iterShowdownScaledB hr (freqBeats_iff_freqBeatsB (by omega)) k,
    hm h₁ h₀]

private theorem iterShowdownBeats_ne_of_scaled {r : ℕ} (hr : 8 ≤ r) {m k : ℕ}
    {h₁ h₀ : HandType} (hne : iterShowdownScaledB r (freqBeatsB r) m h₁ h₀ ≠
      iterShowdownScaledB r (freqBeatsB r) k h₁ h₀) :
    iterShowdownBeats r (freqBeats r) m ≠ iterShowdownBeats r (freqBeats r) k := by
  intro heq
  have h1 := iterShowdownBeats_iff_iterShowdownScaledB hr
    (freqBeats_iff_freqBeatsB (r := r) (by omega)) m h₁ h₀
  have h2 := iterShowdownBeats_iff_iterShowdownScaledB hr
    (freqBeats_iff_freqBeatsB (r := r) (by omega)) k h₁ h₀
  rw [heq] at h1
  exact hne (Bool.eq_iff_iff.mpr (h1.symm.trans h2))

private theorem iterShowdownScaledB_step_tab {r : ℕ} {gtb₀ : HandType → HandType → Bool}
    {n : ℕ} {g₀ g₁ : HandType → HandType → Bool}
    (hn : ∀ x y, iterShowdownScaledB r gtb₀ n x y = g₀ x y)
    (hstep : ∀ x y, showdownStepScaledB r g₀ x y = g₁ x y) :
    ∀ x y, iterShowdownScaledB r gtb₀ (n + 1) x y = g₁ x y := fun x y ↦ by
  rw [iterShowdownScaledB, showdownStepScaledB_congr r hn x y, hstep x y]

/-- For `r ≥ 7`, iterated showdown dynamics starting from `canonicalFreqBeats r` agree
identically with those starting from `freqBeats r`. -/
theorem iterShowdownBeats_canonicalFreqBeats_eq {r : ℕ} (hr : 7 ≤ r) (n : ℕ) :
    iterShowdownBeats r (canonicalFreqBeats r) n = iterShowdownBeats r (freqBeats r) n := by
  rw [canonicalFreqBeats_eq_freqBeats hr]

/-- At `r = 35` (`140`-card deck), iterated showdown ranking immediately enters an alternating
2-cycle (`FL` and `2P` swap on each step). -/
theorem ranks_35_iterShowdown_two_cycle :
    iterShowdownBeats 35 (freqBeats 35) 1 ≠ freqBeats 35 ∧
      ∀ n : ℕ, iterShowdownBeats 35 (freqBeats 35) (n + 2) =
        iterShowdownBeats 35 (freqBeats 35) n := by
  let L0 : List HandType := [.straightFlush, .fourOfAKind, .fullHouse, .straight,
    .threeOfAKind, .flush, .twoPair, .onePair, .highCard]
  let L1 : List HandType := [.straightFlush, .fourOfAKind, .fullHouse, .straight,
    .threeOfAKind, .twoPair, .flush, .onePair, .highCard]
  have h0 : ∀ x y, iterShowdownScaledB 35 (freqBeatsB 35) 0 x y = orderListB L0 x y :=
    fun x y ↦ by cases x <;> cases y <;> decide
  have h1 : ∀ x y, iterShowdownScaledB 35 (freqBeatsB 35) 1 x y = orderListB L1 x y :=
    iterShowdownScaledB_step_tab h0 (fun x y ↦ by cases x <;> cases y <;> decide)
  have h2 : ∀ x y, iterShowdownScaledB 35 (freqBeatsB 35) 2 x y = orderListB L0 x y :=
    iterShowdownScaledB_step_tab h1 (fun x y ↦ by cases x <;> cases y <;> decide)
  have hne : iterShowdownBeats 35 (freqBeats 35) 1 ≠ iterShowdownBeats 35 (freqBeats 35) 0 :=
    iterShowdownBeats_ne_of_scaled (r := 35) (by decide) (h₁ := .flush) (h₀ := .twoPair)
      (by rw [h1, h0]; decide)
  have heq2 : iterShowdownBeats 35 (freqBeats 35) 2 = iterShowdownBeats 35 (freqBeats 35) 0 :=
    iterShowdownBeats_eq_of_scaled (r := 35) (by decide) (fun x y ↦ by rw [h2, h0])
  exact ⟨hne, fun n ↦ iterShowdownBeats_periodic_of_eq heq2 n (Nat.zero_le n)⟩

/-- Short-deck poker (`r = 9`, 36 cards): iterated showdown ranking enters an alternating
2-cycle at `n = 2`. -/
theorem shortDeck_iterShowdown_two_cycle :
    iterShowdownBeats 9 (freqBeats 9) 3 ≠ iterShowdownBeats 9 (freqBeats 9) 2 ∧
      ∀ n : ℕ, 2 ≤ n → iterShowdownBeats 9 (freqBeats 9) (n + 2) =
        iterShowdownBeats 9 (freqBeats 9) n := by
  let L0 : List HandType := [.straightFlush, .fourOfAKind, .flush, .fullHouse, .straight,
    .threeOfAKind, .twoPair, .onePair, .highCard]
  let L1 : List HandType := [.straightFlush, .fourOfAKind, .flush, .highCard, .threeOfAKind,
    .fullHouse, .straight, .onePair, .twoPair]
  let s2 : HandType → ℕ
    | .highCard => 4 | .flush => 3 | .fourOfAKind => 2 | .straightFlush => 1 | _ => 0
  let s3 : HandType → ℕ
    | .onePair => 7 | .twoPair => 6 | .threeOfAKind => 5 | .straight => 4
    | .fullHouse => 3 | .highCard => 2 | .flush => 1 | _ => 0
  have h0 : ∀ x y, iterShowdownScaledB 9 (freqBeatsB 9) 0 x y = orderListB L0 x y :=
    fun x y ↦ by cases x <;> cases y <;> decide
  have h1 : ∀ x y, iterShowdownScaledB 9 (freqBeatsB 9) 1 x y = orderListB L1 x y :=
    iterShowdownScaledB_step_tab h0 (fun x y ↦ by cases x <;> cases y <;> decide)
  have h2 : ∀ x y, iterShowdownScaledB 9 (freqBeatsB 9) 2 x y = scoreBeatsB s2 x y :=
    iterShowdownScaledB_step_tab h1 (fun x y ↦ by cases x <;> cases y <;> decide)
  have h3 : ∀ x y, iterShowdownScaledB 9 (freqBeatsB 9) 3 x y = scoreBeatsB s3 x y :=
    iterShowdownScaledB_step_tab h2 (fun x y ↦ by cases x <;> cases y <;> decide)
  have h4 : ∀ x y, iterShowdownScaledB 9 (freqBeatsB 9) 4 x y = scoreBeatsB s2 x y :=
    iterShowdownScaledB_step_tab h3 (fun x y ↦ by cases x <;> cases y <;> decide)
  refine ⟨iterShowdownBeats_ne_of_scaled (r := 9) (by decide) (h₁ := .highCard) (h₀ := .onePair)
      (by rw [h3, h2]; decide),
    iterShowdownBeats_periodic_of_eq
      (iterShowdownBeats_eq_of_scaled (r := 9) (by decide) (fun x y ↦ by rw [h4, h2]))⟩

/-- Standard 52-card poker (`r = 13`): iterated showdown ranking enters an alternating 2-cycle
at `n = 2`. -/
theorem standardDeck_iterShowdown_two_cycle :
    iterShowdownBeats 13 (freqBeats 13) 3 ≠ iterShowdownBeats 13 (freqBeats 13) 2 ∧
      ∀ n : ℕ, 2 ≤ n → iterShowdownBeats 13 (freqBeats 13) (n + 2) =
        iterShowdownBeats 13 (freqBeats 13) n := by
  let L0 : List HandType := [.straightFlush, .fourOfAKind, .fullHouse, .flush, .straight,
    .threeOfAKind, .twoPair, .onePair, .highCard]
  let L1 : List HandType := [.straightFlush, .fourOfAKind, .fullHouse, .flush, .straight,
    .threeOfAKind, .highCard, .twoPair, .onePair]
  let s2 : HandType → ℕ
    | .highCard => 7 | .threeOfAKind => 6 | .straight => 5 | .flush => 4
    | .fullHouse => 3 | .fourOfAKind => 2 | .straightFlush => 1 | _ => 0
  let s3 : HandType → ℕ
    | .onePair => 6 | .twoPair => 5 | .highCard => 4 | .straight => 3
    | .flush => 2 | .straightFlush => 1 | _ => 0
  have h0 : ∀ x y, iterShowdownScaledB 13 (freqBeatsB 13) 0 x y = orderListB L0 x y :=
    fun x y ↦ by cases x <;> cases y <;> decide
  have h1 : ∀ x y, iterShowdownScaledB 13 (freqBeatsB 13) 1 x y = orderListB L1 x y :=
    iterShowdownScaledB_step_tab h0 (fun x y ↦ by cases x <;> cases y <;> decide)
  have h2 : ∀ x y, iterShowdownScaledB 13 (freqBeatsB 13) 2 x y = scoreBeatsB s2 x y :=
    iterShowdownScaledB_step_tab h1 (fun x y ↦ by cases x <;> cases y <;> decide)
  have h3 : ∀ x y, iterShowdownScaledB 13 (freqBeatsB 13) 3 x y = scoreBeatsB s3 x y :=
    iterShowdownScaledB_step_tab h2 (fun x y ↦ by cases x <;> cases y <;> decide)
  have h4 : ∀ x y, iterShowdownScaledB 13 (freqBeatsB 13) 4 x y = scoreBeatsB s2 x y :=
    iterShowdownScaledB_step_tab h3 (fun x y ↦ by cases x <;> cases y <;> decide)
  refine ⟨iterShowdownBeats_ne_of_scaled (r := 13) (by decide) (h₁ := .highCard) (h₀ := .onePair)
      (by rw [h3, h2]; decide),
    iterShowdownBeats_periodic_of_eq
      (iterShowdownBeats_eq_of_scaled (r := 13) (by decide) (fun x y ↦ by rw [h4, h2]))⟩

/-- At `r = 23` (`92`-card deck), `freqBeats 23` is already a fixed point of iterated showdown
dynamics. -/
theorem ranks_23_iterShowdown_fixed_point :
    ∀ n : ℕ, iterShowdownBeats 23 (freqBeats 23) n = freqBeats 23 := by
  let L0 : List HandType := [.straightFlush, .fourOfAKind, .fullHouse, .straight,
    .threeOfAKind, .flush, .twoPair, .onePair, .highCard]
  have h0 : ∀ x y, iterShowdownScaledB 23 (freqBeatsB 23) 0 x y = orderListB L0 x y :=
    fun x y ↦ by cases x <;> cases y <;> decide
  have h1 : ∀ x y, iterShowdownScaledB 23 (freqBeatsB 23) 1 x y = orderListB L0 x y :=
    iterShowdownScaledB_step_tab h0 (fun x y ↦ by cases x <;> cases y <;> decide)
  have heq : iterShowdownBeats 23 (freqBeats 23) 1 = iterShowdownBeats 23 (freqBeats 23) 0 :=
    iterShowdownBeats_eq_of_scaled (r := 23) (by decide) (fun x y ↦ by rw [h1, h0])
  exact fun n ↦ iterShowdownBeats_const_of_eq (k := 0) heq n (Nat.zero_le n)

/-- At `r = 760` (`3040`-card deck), iterated showdown converges in a single step to a ranking
distinct from `freqBeats 760` (swapping `4X` and `ST`). -/
theorem ranks_760_iterShowdown_converges_one_step :
    iterShowdownBeats 760 (freqBeats 760) 1 ≠ freqBeats 760 ∧
      ∀ n : ℕ, 1 ≤ n → iterShowdownBeats 760 (freqBeats 760) n =
        iterShowdownBeats 760 (freqBeats 760) 1 := by
  let L0 : List HandType := [.straightFlush, .fourOfAKind, .straight, .fullHouse,
    .threeOfAKind, .twoPair, .onePair, .flush, .highCard]
  let L1 : List HandType := [.straightFlush, .straight, .fourOfAKind, .fullHouse,
    .threeOfAKind, .twoPair, .onePair, .flush, .highCard]
  have h0 : ∀ x y, iterShowdownScaledB 760 (freqBeatsB 760) 0 x y = orderListB L0 x y :=
    fun x y ↦ by cases x <;> cases y <;> decide
  have h1 : ∀ x y, iterShowdownScaledB 760 (freqBeatsB 760) 1 x y = orderListB L1 x y :=
    iterShowdownScaledB_step_tab h0 (fun x y ↦ by cases x <;> cases y <;> decide)
  have h2 : ∀ x y, iterShowdownScaledB 760 (freqBeatsB 760) 2 x y = orderListB L1 x y :=
    iterShowdownScaledB_step_tab h1 (fun x y ↦ by cases x <;> cases y <;> decide)
  have hne : iterShowdownBeats 760 (freqBeats 760) 1 ≠ iterShowdownBeats 760 (freqBeats 760) 0 :=
    iterShowdownBeats_ne_of_scaled (r := 760) (by decide) (h₁ := .straight) (h₀ := .fourOfAKind)
      (by rw [h1, h0]; decide)
  have heq : iterShowdownBeats 760 (freqBeats 760) 2 = iterShowdownBeats 760 (freqBeats 760) 1 :=
    iterShowdownBeats_eq_of_scaled (r := 760) (by decide) (fun x y ↦ by rw [h2, h1])
  exact ⟨hne, iterShowdownBeats_const_of_eq (k := 1) heq⟩

/-! ### Global stabilization for `r ≥ 761` (`poker_arxiv.tex:313`, Footnote 3) -/

/-- Explicit `5040`-scaled showdown-frequency polynomial under `freqBeats r` for `r ≥ 761`. -/
def showdownPoly761 (r : ℕ) (h : HandType) : ℤ :=
  let z : ℤ := r
  match h with
  | .straightFlush => 161280 * z ^ 3 - 1008000 * z ^ 2 + 2076480 * z - 1391040
  | .straight => 41126400 * z ^ 3 - 473800320 * z ^ 2 + 1894576320 * z - 2591991360
  | .fourOfAKind => 53760 * z ^ 4 - 201600 * z ^ 3 + 248640 * z ^ 2 - 100800 * z
  | .fullHouse => 967680 * z ^ 4 - 5281920 * z ^ 3 + 9072000 * z ^ 2 - 4757760 * z
  | .threeOfAKind => 215040 * z ^ 5 - 2150400 * z ^ 4 + 7526400 * z ^ 3 -
      10752000 * z ^ 2 - 20643840 * z + 77414400
  | .twoPair => 967680 * z ^ 5 - 8951040 * z ^ 4 + 29514240 * z ^ 3 -
      40400640 * z ^ 2 - 97251840 * z + 348364800
  | .onePair => 258048 * z ^ 6 - 3870720 * z ^ 5 + 21934080 * z ^ 4 - 58060800 * z ^ 3 -
      115089408 * z ^ 2 + 1641185280 * z - 3530096640
  | .flush => 844 * z ^ 7 - 17724 * z ^ 6 + 147700 * z ^ 5 - 620340 * z ^ 4 -
      756224 * z ^ 3 + 32541264 * z ^ 2 - 175923360 * z + 293509440
  | .highCard => 15540 * z ^ 7 - 326340 * z ^ 6 + 2719500 * z ^ 5 - 11421900 * z ^ 4 -
      13923840 * z ^ 3 + 599160240 * z ^ 2 - 3239157600 * z + 5404190400

private def stableChain761 : List HandType :=
  [.straightFlush, .straight, .fourOfAKind, .fullHouse, .threeOfAKind,
    .twoPair, .onePair, .flush, .highCard]

private theorem allHandAtoms_eq :
    allHandAtoms = [.fhAndFourOfAKind, .fourOfAKindOnly, .fhNotFourOfAKind, .threePair,
      .twoPairSF, .twoPairFl, .twoPairSt, .twoPairNone, .threeOfAKindSF, .threeOfAKindFl,
      .threeOfAKindSt, .threeOfAKindNone, .onePairSF, .onePairFlSt, .onePairFl, .onePairSt,
      .onePairNone, .noPairSF, .noPairFlSt, .noPairFl, .noPairSt, .noPairNone] := rfl

private def sumByMask (r : ℕ) : List Bool → List HandAtom → ℤ
  | true :: bs, a :: as => atomPolyScaled r a + sumByMask r bs as
  | false :: bs, _ :: as => sumByMask r bs as
  | _, _ => 0

private theorem sum_map_ite_eq_sumByMask (r : ℕ) (p : HandAtom → Bool) (L : List HandAtom) :
    (L.map fun a ↦ if p a then atomPolyScaled r a else 0).sum =
      sumByMask r (L.map p) L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      cases hpa : p a <;> simp [sumByMask, ih]

private def mask761 : HandType → List Bool
  | .straightFlush => [false, false, false, false, true, false, false, false, true, false,
      false, false, true, false, false, false, false, true, false, false, false, false]
  | .straight => [false, false, false, false, false, false, true, false, false, false,
      true, false, false, true, false, true, false, false, true, false, true, false]
  | .fourOfAKind => [true, true, false, false, false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false]
  | .fullHouse => [false, false, true, false, false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false]
  | .threeOfAKind => [false, false, false, false, false, false, false, false, false, true,
      false, true, false, false, false, false, false, false, false, false, false, false]
  | .twoPair => [false, false, false, true, false, true, false, true, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false]
  | .onePair => [false, false, false, false, false, false, false, false, false, false,
      false, false, false, false, true, false, true, false, false, false, false, false]
  | .flush => [false, false, false, false, false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, true, false, false]
  | .highCard => [false, false, false, false, false, false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, true]

private theorem mask761_eq (h : HandType) :
    (allHandAtoms.map fun a ↦ atomHas a h &&
      allHandTypes.all (fun h' ↦ !orderListB stableChain761 h h' || !atomHas a h')) =
      mask761 h := by
  cases h <;> decide

/-- Exact `5040`-scaled showdown-frequency polynomial under `freqBeats r` for all `r ≥ 761`. -/
theorem showdownFreq_ge_761_poly {r : ℕ} (hr : 761 ≤ r) (h : HandType) :
    5040 * (showdownFreq r h (freqBeats r) : ℤ) = showdownPoly761 r h := by
  have hgt : ∀ x y, freqBeats r x y ↔ orderListB stableChain761 x y = true := fun x y ↦ by
    rw [freqBeats_iff_idxOf_lt_of_chain (freqRanking_ge_761 hr)
      (fun a ↦ by cases a <;> decide) x y]
    dsimp only [orderListB, stableChain761]; simp only [decide_eq_true_eq]
  rw [five_thousand_forty_mul_showdownFreq (by omega : 8 ≤ r) h hgt, polyShowdownScaled,
    sum_map_ite_eq_sumByMask, mask761_eq, allHandAtoms_eq]
  cases h <;> dsimp only [sumByMask, mask761, atomPolyScaled, showdownPoly761] <;> ring

private theorem lt_of_scaled_diff {a b : ℕ} {d : ℤ}
    (h : 5040 * (b : ℤ) - 5040 * (a : ℤ) = d) (hd : 0 < d) : a < b := by omega

/-- Strict chain of showdown frequencies under `freqBeats r` for all `r ≥ 761`. -/
theorem showdownFreq_ge_761_strict_chain {r : ℕ} (hr : 761 ≤ r) :
    showdownFreq r .straightFlush (freqBeats r) < showdownFreq r .straight (freqBeats r) ∧
      showdownFreq r .straight (freqBeats r) < showdownFreq r .fourOfAKind (freqBeats r) ∧
      showdownFreq r .fourOfAKind (freqBeats r) < showdownFreq r .fullHouse (freqBeats r) ∧
      showdownFreq r .fullHouse (freqBeats r) < showdownFreq r .threeOfAKind (freqBeats r) ∧
      showdownFreq r .threeOfAKind (freqBeats r) < showdownFreq r .twoPair (freqBeats r) ∧
      showdownFreq r .twoPair (freqBeats r) < showdownFreq r .onePair (freqBeats r) ∧
      showdownFreq r .onePair (freqBeats r) < showdownFreq r .flush (freqBeats r) ∧
      showdownFreq r .flush (freqBeats r) < showdownFreq r .highCard (freqBeats r) := by
  set t : ℤ := (r : ℤ) - 761; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 761 := by omega
  have hp := fun h ↦ showdownFreq_ge_761_poly hr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_scaled_diff (by
      rw [hp, hp]; dsimp only [showdownPoly761]; rw [hr_eq]; ring : _ =
      40965120 * t ^ 3 + 93050576640 * t ^ 2 + 70453586367360 * t + 17781415959121920)
      (by positivity)
  · exact lt_of_scaled_diff (by
      rw [hp, hp]; dsimp only [showdownPoly761]; rw [hr_eq]; ring : _ =
      53760 * t ^ 4 + 122317440 * t ^ 3 + 92923494720 * t ^ 2 + 23688380634240 * t +
        89474585679360) (by positivity)
  · exact lt_of_scaled_diff (by
      rw [hp, hp]; dsimp only [showdownPoly761]; rw [hr_eq]; ring : _ =
      913920 * t ^ 4 + 2776892160 * t ^ 3 + 3164032038720 * t ^ 2 + 1602285749090880 * t +
        304277677673356800) (by positivity)
  · exact lt_of_scaled_diff (by
      rw [hp, hp]; dsimp only [showdownPoly761]; rw [hr_eq]; ring : _ =
      215040 * t ^ 5 + 815109120 * t ^ 4 + 1235863171200 * t ^ 3 + 936899856506880 * t ^ 2 +
        355127326699071360 * t + 53843481092715955200) (by positivity)
  · exact lt_of_scaled_diff (by
      rw [hp, hp]; dsimp only [showdownPoly761]; rw [hr_eq]; ring : _ =
      752640 * t ^ 5 + 2856994560 * t ^ 4 + 4338017134080 * t ^ 3 + 3293387688003840 * t ^ 2 +
        1250155964388871680 * t + 189821442276245606400) (by positivity)
  · exact lt_of_scaled_diff (by
      rw [hp, hp]; dsimp only [showdownPoly761]; rw [hr_eq]; ring : _ =
      258048 * t ^ 6 + 1173408768 * t ^ 5 + 2223236010240 * t ^ 4 + 2246565996864000 * t ^ 3 +
        1276950210114039552 * t ^ 2 + 387102622770955510272 * t + 48895135951089136988160)
      (by positivity)
  · exact lt_of_scaled_diff (by
      rw [hp, hp]; dsimp only [showdownPoly761]; rw [hr_eq]; ring : _ =
      844 * t ^ 7 + 4220216 * t ^ 6 + 9009184072 * t ^ 5 + 10638292520240 * t ^ 4 +
        7499646049362796 * t ^ 3 + 3153909140446434104 * t ^ 2 +
        731884055371490181408 * t + 72204316299850837717440) (by positivity)
  · exact lt_of_scaled_diff (by
      rw [hp, hp]; dsimp only [showdownPoly761]; rw [hr_eq]; ring : _ =
      14696 * t ^ 7 + 77976976 * t ^ 6 + 177319437680 * t ^ 5 + 224013036422560 * t ^ 4 +
        169801290506508584 * t ^ 3 + 77225268434451339664 * t ^ 2 +
        19512137914720684178880 * t + 2112871072659961594780800) (by positivity)

/-- For all `r ≥ 761`, one step of showdown ranking leaves `freqBeats r` invariant. -/
theorem showdownBeats_eq_freqBeats_of_ge_761 {r : ℕ} (hr : 761 ≤ r) :
    showdownBeats r (freqBeats r) = freqBeats r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := showdownFreq_ge_761_strict_chain hr
  let s : HandType → ℕ := fun h ↦ showdownFreq r h (freqBeats r)
  have hp : ∀ {a b : HandType} (L : List HandType),
      s a < s b → (b :: L).Pairwise (fun x y ↦ s x < s y) →
      (a :: b :: L).Pairwise (fun x y ↦ s x < s y) := fun L hab hL ↦
    List.pairwise_cons.mpr ⟨fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp hL).1 z hz'), hL⟩
  have hs_pw : stableChain761.Pairwise (fun a b ↦ s a < s b) :=
    hp _ h0 (hp _ h1 (hp _ h2 (hp _ h3 (hp _ h4 (hp _ h5
      (hp _ h6 (hp [] h7 (List.pairwise_singleton _ _))))))))
  have hget := List.pairwise_iff_getElem.mp hs_pw
  have hmem : ∀ h : HandType, h ∈ stableChain761 := fun h ↦ by cases h <;> decide
  funext h₁ h₀; apply propext
  rw [showdownBeats_iff, freqBeats_iff_idxOf_lt_of_chain (freqRanking_ge_761 hr) hmem h₁ h₀]
  have hi₀ := List.idxOf_lt_length_iff.mpr (hmem h₀)
  have hi₁ := List.idxOf_lt_length_iff.mpr (hmem h₁)
  have hg₀ : stableChain761[stableChain761.idxOf h₀] = h₀ := List.getElem_idxOf hi₀
  have hg₁ : stableChain761[stableChain761.idxOf h₁] = h₁ := List.getElem_idxOf hi₁
  constructor
  · intro hlt
    rcases Nat.lt_trichotomy (stableChain761.idxOf h₀) (stableChain761.idxOf h₁) with h | h | h
    · exact h
    · have hget' : (stableChain761[stableChain761.idxOf h₀]? : Option HandType) =
          stableChain761[stableChain761.idxOf h₁]? := by rw [h]
      rw [List.getElem?_eq_getElem hi₀, List.getElem?_eq_getElem hi₁, hg₀, hg₁,
        Option.some.injEq] at hget'
      exact absurd (hget' ▸ hlt) (Nat.lt_irrefl _)
    · have hgt : s h₁ < s h₀ := by simpa only [hg₀, hg₁] using hget _ _ hi₁ hi₀ h
      exact absurd hlt (Nat.not_lt.mpr hgt.le)
  · intro hij; simpa only [hg₀, hg₁] using hget _ _ hi₀ hi₁ hij

/-- For all `r ≥ 761` and every `n : ℕ`, `iterShowdownBeats r (freqBeats r) n = freqBeats r`. -/
theorem iterShowdownBeats_eq_freqBeats_of_ge_761 {r : ℕ} (hr : 761 ≤ r) (n : ℕ) :
    iterShowdownBeats r (freqBeats r) n = freqBeats r :=
  iterShowdownBeats_const_of_eq (k := 0) (showdownBeats_eq_freqBeats_of_ge_761 hr) n
    (Nat.zero_le n)

/-- For all `r ≥ 761` and every `n : ℕ`, `iterShowdownBeats r (canonicalFreqBeats r) n` equals
`canonicalFreqBeats r`. -/
theorem iterShowdownBeats_canonicalFreqBeats_eq_of_ge_761 {r : ℕ} (hr : 761 ≤ r) (n : ℕ) :
    iterShowdownBeats r (canonicalFreqBeats r) n = canonicalFreqBeats r := by
  rw [canonicalFreqBeats_eq_freqBeats (by omega)]
  exact iterShowdownBeats_eq_freqBeats_of_ge_761 hr n

/-- Asymptotic stabilization (`Filter.atTop`): eventually in `r`, every iterated showdown ranking
equals `freqBeats r`. -/
theorem eventually_iterShowdownBeats_eq_freqBeats :
    ∀ᶠ r in Filter.atTop, ∀ n : ℕ, iterShowdownBeats r (freqBeats r) n = freqBeats r :=
  Filter.eventually_atTop.mpr ⟨761, fun _ hr n ↦ iterShowdownBeats_eq_freqBeats_of_ge_761 hr n⟩

/-- Asymptotic stabilization (`Filter.atTop`) for `canonicalFreqBeats`. -/
theorem eventually_iterShowdownBeats_eq_canonicalFreqBeats :
    ∀ᶠ r in Filter.atTop, ∀ n : ℕ,
      iterShowdownBeats r (canonicalFreqBeats r) n = canonicalFreqBeats r :=
  Filter.eventually_atTop.mpr
    ⟨761, fun _ hr n ↦ iterShowdownBeats_canonicalFreqBeats_eq_of_ge_761 hr n⟩

/-! ### Table 2 asymptotics of showdown frequencies (`Asymptotics.IsEquivalent Filter.atTop`) -/

private theorem isEquivalent_of_showdown_poly {h : HandType} {d : ℕ} {c : ℝ}
    (b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ)
    (heq : ∀ r : ℕ, 761 ≤ r → (r : ℝ) ≠ 0 → (showdownPoly761 r h : ℝ) = 5040 * c * (r : ℝ) ^ d *
      (1 + b₁ * (r : ℝ)⁻¹ + b₂ * (r : ℝ)⁻¹ ^ 2 + b₃ * (r : ℝ)⁻¹ ^ 3 + b₄ * (r : ℝ)⁻¹ ^ 4 +
        b₅ * (r : ℝ)⁻¹ ^ 5 + b₆ * (r : ℝ)⁻¹ ^ 6 + b₇ * (r : ℝ)⁻¹ ^ 7))
    (hc0 : c ≠ 0 := by norm_num) :
    (fun r : ℕ ↦ (showdownFreq r h (freqBeats r) : ℝ)) ~[Filter.atTop]
      fun r ↦ c * (r : ℝ) ^ d := by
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
    (Filter.eventually_atTop.mpr ⟨761, fun r hr ↦ ?_⟩) hlim)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpoly := congrArg ((↑) : ℤ → ℝ) (showdownFreq_ge_761_poly hr h); push_cast at hpoly
  dsimp only [Pi.div_apply]; symm; rw [div_eq_iff (mul_ne_zero hc0 (pow_ne_zero d hr0))]
  have h2 := heq r hr hr0; linarith

/-- Table 2 asymptotic for high-card (`HC`) showdown frequency: `~ (37 / 12) * r ^ 7`,
matching `nothingCount_isEquivalent`. -/
theorem showdownFreq_highCard_isEquivalent :
    (fun r : ℕ ↦ (showdownFreq r .highCard (freqBeats r) : ℝ)) ~[Filter.atTop]
      fun r ↦ (37 / 12 : ℝ) * (r : ℝ) ^ 7 := by
  refine nothingCount_isEquivalent.congr_left (Filter.eventually_atTop.mpr ⟨7, fun r hr ↦ ?_⟩)
  dsimp only; rw [nothingCount_eq_showdownFreq_highCard_freqBeats hr]

/-- Leading asymptotic coefficient and degree for showdown frequency of each `HandType`
matching Table 2 (`SF` `32 r^3`, `ST` `8160 r^3`, `4X` `32/3 r^4`, `FH` `192 r^4`,
`3X` `128/3 r^5`, `2P` `192 r^5`, `1P` `256/5 r^6`, `FL` `211/1260 r^7`, `HC` `37/12 r^7`). -/
theorem showdownFreq_isEquivalent (h : HandType) :
    match h with
    | .straightFlush =>
        (fun r : ℕ ↦ (showdownFreq r .straightFlush (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ 32 * (r : ℝ) ^ 3
    | .straight =>
        (fun r : ℕ ↦ (showdownFreq r .straight (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ 8160 * (r : ℝ) ^ 3
    | .fourOfAKind =>
        (fun r : ℕ ↦ (showdownFreq r .fourOfAKind (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (32 / 3 : ℝ) * (r : ℝ) ^ 4
    | .fullHouse =>
        (fun r : ℕ ↦ (showdownFreq r .fullHouse (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ 192 * (r : ℝ) ^ 4
    | .threeOfAKind =>
        (fun r : ℕ ↦ (showdownFreq r .threeOfAKind (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (128 / 3 : ℝ) * (r : ℝ) ^ 5
    | .twoPair =>
        (fun r : ℕ ↦ (showdownFreq r .twoPair (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ 192 * (r : ℝ) ^ 5
    | .onePair =>
        (fun r : ℕ ↦ (showdownFreq r .onePair (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (256 / 5 : ℝ) * (r : ℝ) ^ 6
    | .flush =>
        (fun r : ℕ ↦ (showdownFreq r .flush (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (211 / 1260 : ℝ) * (r : ℝ) ^ 7
    | .highCard =>
        (fun r : ℕ ↦ (showdownFreq r .highCard (freqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (37 / 12 : ℝ) * (r : ℝ) ^ 7 := by
  cases h
  · exact showdownFreq_highCard_isEquivalent
  · exact isEquivalent_of_showdown_poly (d := 6) (-3870720 / 258048) (21934080 / 258048)
      (-58060800 / 258048) (-115089408 / 258048) (1641185280 / 258048) (-3530096640 / 258048) 0
      fun r _ hr0 ↦ by dsimp only [showdownPoly761]; push_cast; field_simp; ring
  · exact isEquivalent_of_showdown_poly (d := 5) (-8951040 / 967680) (29514240 / 967680)
      (-40400640 / 967680) (-97251840 / 967680) (348364800 / 967680) 0 0
      fun r _ hr0 ↦ by dsimp only [showdownPoly761]; push_cast; field_simp; ring
  · exact isEquivalent_of_showdown_poly (d := 5) (-2150400 / 215040) (7526400 / 215040)
      (-10752000 / 215040) (-20643840 / 215040) (77414400 / 215040) 0 0
      fun r _ hr0 ↦ by dsimp only [showdownPoly761]; push_cast; field_simp; ring
  · exact isEquivalent_of_showdown_poly (d := 3) (-473800320 / 41126400)
      (1894576320 / 41126400) (-2591991360 / 41126400) 0 0 0 0
      fun r _ hr0 ↦ by dsimp only [showdownPoly761]; push_cast; field_simp; ring
  · exact isEquivalent_of_showdown_poly (d := 7) (-17724 / 844) (147700 / 844) (-620340 / 844)
      (-756224 / 844) (32541264 / 844) (-175923360 / 844) (293509440 / 844)
      fun r _ hr0 ↦ by dsimp only [showdownPoly761]; push_cast; field_simp; ring
  · exact isEquivalent_of_showdown_poly (d := 4) (-5281920 / 967680) (9072000 / 967680)
      (-4757760 / 967680) 0 0 0 0
      fun r _ hr0 ↦ by dsimp only [showdownPoly761]; push_cast; field_simp; ring
  · exact isEquivalent_of_showdown_poly (d := 4) (-201600 / 53760) (248640 / 53760)
      (-100800 / 53760) 0 0 0 0
      fun r _ hr0 ↦ by dsimp only [showdownPoly761]; push_cast; field_simp; ring
  · exact isEquivalent_of_showdown_poly (d := 3) (-1008000 / 161280) (2076480 / 161280)
      (-1391040 / 161280) 0 0 0 0
      fun r _ hr0 ↦ by dsimp only [showdownPoly761]; push_cast; field_simp; ring

/-- Leading asymptotic coefficient and degree for showdown frequency under `canonicalFreqBeats`
matching Table 2 for all nine `HandType`s (`SF` `32 r^3`, `ST` `8160 r^3`, `4X` `32/3 r^4`,
`FH` `192 r^4`, `3X` `128/3 r^5`, `2P` `192 r^5`, `1P` `256/5 r^6`, `FL` `211/1260 r^7`,
`HC` `37/12 r^7`). -/
theorem showdownFreq_canonicalFreqBeats_isEquivalent (h : HandType) :
    match h with
    | .straightFlush =>
        (fun r : ℕ ↦ (showdownFreq r .straightFlush (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ 32 * (r : ℝ) ^ 3
    | .straight =>
        (fun r : ℕ ↦ (showdownFreq r .straight (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ 8160 * (r : ℝ) ^ 3
    | .fourOfAKind =>
        (fun r : ℕ ↦ (showdownFreq r .fourOfAKind (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (32 / 3 : ℝ) * (r : ℝ) ^ 4
    | .fullHouse =>
        (fun r : ℕ ↦ (showdownFreq r .fullHouse (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ 192 * (r : ℝ) ^ 4
    | .threeOfAKind =>
        (fun r : ℕ ↦ (showdownFreq r .threeOfAKind (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (128 / 3 : ℝ) * (r : ℝ) ^ 5
    | .twoPair =>
        (fun r : ℕ ↦ (showdownFreq r .twoPair (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ 192 * (r : ℝ) ^ 5
    | .onePair =>
        (fun r : ℕ ↦ (showdownFreq r .onePair (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (256 / 5 : ℝ) * (r : ℝ) ^ 6
    | .flush =>
        (fun r : ℕ ↦ (showdownFreq r .flush (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (211 / 1260 : ℝ) * (r : ℝ) ^ 7
    | .highCard =>
        (fun r : ℕ ↦ (showdownFreq r .highCard (canonicalFreqBeats r) : ℝ)) ~[Filter.atTop]
          fun r ↦ (37 / 12 : ℝ) * (r : ℝ) ^ 7 := by
  have hcongr (h' : HandType) :
      (fun r : ℕ ↦ (showdownFreq r h' (freqBeats r) : ℝ)) =ᶠ[Filter.atTop]
        fun r : ℕ ↦ (showdownFreq r h' (canonicalFreqBeats r) : ℝ) :=
    Filter.eventually_atTop.mpr ⟨7, fun r hr ↦ by
      dsimp only
      rw [canonicalFreqBeats_eq_freqBeats hr]⟩
  cases h
  · exact (showdownFreq_isEquivalent .highCard).congr_left (hcongr .highCard)
  · exact (showdownFreq_isEquivalent .onePair).congr_left (hcongr .onePair)
  · exact (showdownFreq_isEquivalent .twoPair).congr_left (hcongr .twoPair)
  · exact (showdownFreq_isEquivalent .threeOfAKind).congr_left (hcongr .threeOfAKind)
  · exact (showdownFreq_isEquivalent .straight).congr_left (hcongr .straight)
  · exact (showdownFreq_isEquivalent .flush).congr_left (hcongr .flush)
  · exact (showdownFreq_isEquivalent .fullHouse).congr_left (hcongr .fullHouse)
  · exact (showdownFreq_isEquivalent .fourOfAKind).congr_left (hcongr .fourOfAKind)
  · exact (showdownFreq_isEquivalent .straightFlush).congr_left (hcongr .straightFlush)

end

end Papers.arxiv_2511_06145
