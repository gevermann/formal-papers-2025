module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka, Petr
   C. Němec, "One inequality inspired by Erdős", arXiv:2503.03469,
   https://arxiv.org/abs/2503.03469. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.03469/README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2503_03469.Estimates

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Complete Sign Classification, Extremal Values, and Threshold Primes (`arXiv:2503.03469`)

This module proves the complete classification of zeros, negative values, positive values,
unboundedness above, and the global minimum of $x(n) = z(n) - (r(n) + 1) m(n)$ across all
positive integers $n \ge 1$ (`theorem1_i`--`theorem1_vi`), together with the threshold-prime
and digit properties of $547 = p_{101}$ (`isLeast_forall_pos_x`, `prime_547`, `prime_101`,
`nth_prime_100`, `primeCounting_547`, `remark4_digit_identities`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.03469».theorem1_i`, `Papers.«arxiv-2503.03469».theorem1_i_nat`:
  $x(n) = 0 \iff n \in \{436, 451, 529, 545, 546\}$.
- `Papers.«arxiv-2503.03469».theorem1_ii`, `Papers.«arxiv-2503.03469».theorem1_ii_nat`:
  $x(n) < 0 \iff (1 \le n \le 435) \vee n = 450 \vee (513 \le n \le 528)$.
- `Papers.«arxiv-2503.03469».theorem1_iii`, `Papers.«arxiv-2503.03469».theorem1_iii_nat`:
  $x(n) > 0 \iff (437 \le n \le 512 \wedge n \ne 450, 451) \vee (530 \le n \wedge n \ne 545, 546)$.
- `Papers.«arxiv-2503.03469».theorem1_iv`: $x(n) > 0$ for all $n \ge 547$.
- `Papers.«arxiv-2503.03469».theorem1_v`, `Papers.«arxiv-2503.03469».theorem1_v_unbounded`:
  $x(n)$ has no maximal value and is unbounded above.
- `Papers.«arxiv-2503.03469».theorem1_vi`, `Papers.«arxiv-2503.03469».theorem1_vi_nat`,
  `Papers.«arxiv-2503.03469».x_129`, `Papers.«arxiv-2503.03469».neg_58_le_x`:
  $x(129) = -59$ and $x(n) \ge -58$ for $n \ne 129$.
- `Papers.«arxiv-2503.03469».isLeast_forall_pos_x`, `Papers.«arxiv-2503.03469».prime_547`,
  `Papers.«arxiv-2503.03469».prime_101`, `Papers.«arxiv-2503.03469».nth_prime_100`,
  `Papers.«arxiv-2503.03469».primeCounting_547`,
  `Papers.«arxiv-2503.03469».remark4_digit_identities`: least positivity threshold $547$,
  primality of $547 = p_{101}$ and $101$, and base-$10$ digit identities.

## Source correspondence

- `main.tex` (`arXiv:2503.03469`):
  - Theorem 1(i)--(vi): `theorem1_i`, `theorem1_ii`, `theorem1_iii`, `theorem1_iv`,
    `theorem1_v`, `theorem1_vi`.
  - Remark 2 (concluding remark, lines 162--163): `isLeast_forall_pos_x`, `prime_547`,
    `prime_101`, `nth_prime_100`, `primeCounting_547`, `remark4_digit_identities`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03469

/-! ### 1. Verified Regime Checkers -/

private def coversFrom5 (cur : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℤ) → ℕ
  | [] => cur
  | (a, hi, _, _, _) :: rest =>
    if a ≤ cur ∧ cur ≤ hi then coversFrom5 (hi + 1) rest else cur

private lemma mem_of_lt_coversFrom5 {cur n : ℕ} (hcn : cur ≤ n) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ × ℤ), n < coversFrom5 cur L →
      ∃ t ∈ L, t.1 ≤ n ∧ n ≤ t.2.1
  | [], hn => by
    simp only [coversFrom5] at hn
    omega
  | (a, hi, rk, mv, zv) :: rest, hn => by
    simp only [coversFrom5] at hn
    split_ifs at hn with h
    · by_cases hnhi : n ≤ hi
      · exact ⟨(a, hi, rk, mv, zv), by simp, h.1.trans hcn, hnhi⟩
      · obtain ⟨t, ht, h1, h2⟩ := mem_of_lt_coversFrom5 (by omega) rest hn
        exact ⟨t, by simp [ht], h1, h2⟩
    · omega

private def checkNegRegime : ℕ × ℕ × ℕ × ℕ × ℤ → Bool
  | (a, hi, rk, mv, zv) =>
    decide (2 ^ rk < a ∧ a ≤ 2 ^ (rk + 1) ∧ mv ^ 2 ≤ 2 * a ∧ 2 * a < (mv + 1) ^ 2 ∧
      2 * (hi : ℤ) ≤ 3 * zv + 3 ∧ hi ≤ min (((mv + 1) ^ 2 - 1) / 2) (2 ^ (rk + 1)) ∧
      zv - ((rk : ℤ) + 2) * (mv : ℤ) < 0)

private lemma x_lt_zero_of_checkNegRegime {t : ℕ × ℕ × ℕ × ℕ × ℤ}
    (ht : checkNegRegime t = true) {n : ℕ} (han : t.1 ≤ n) (hnhi : n ≤ t.2.1) : x n < 0 := by
  rcases t with ⟨a, hi, rk, mv, zv⟩
  dsimp only at han hnhi
  simp only [checkNegRegime, decide_eq_true_eq] at ht
  rcases ht with ⟨h1, h2, hm1, hm2, hz, hb, hx⟩
  have hr : r a = rk + 1 := r_eq_succ_iff.mpr ⟨h1, h2⟩
  have hm : m a = mv := m_eq_iff.mpr ⟨hm1, hm2⟩
  have hba : hi ≤ b a := by
    rw [b_def, hr, hm]
    exact hb
  have hle : x n ≤ x hi := (x_mono_on_b_interval han hnhi hba).2.2.1
  have hxhi : x hi = z hi - ((r a : ℤ) + 1) * (m a : ℤ) :=
    (x_mono_on_b_interval (han.trans hnhi) le_rfl hba).2.1
  have hzhi : z hi ≤ zv := by
    have hlt : z hi < zv + 1 := z_lt_iff.mpr (by omega)
    omega
  rw [hr, hm] at hxhi
  push_cast at hxhi
  linarith

private def checkMinRegime : ℕ × ℕ × ℕ × ℕ × ℤ → Bool
  | (a, hi, rk, mv, zv) =>
    decide (2 ^ rk < a ∧ a ≤ 2 ^ (rk + 1) ∧ mv ^ 2 ≤ 2 * a ∧ 2 * a < (mv + 1) ^ 2 ∧
      3 * zv < 2 * (a : ℤ) ∧ hi ≤ min (((mv + 1) ^ 2 - 1) / 2) (2 ^ (rk + 1)) ∧
      -58 ≤ zv - ((rk : ℤ) + 2) * (mv : ℤ))

private lemma neg_58_le_of_checkMinRegime {t : ℕ × ℕ × ℕ × ℕ × ℤ}
    (ht : checkMinRegime t = true) {n : ℕ} (han : t.1 ≤ n) (hnhi : n ≤ t.2.1) :
    -58 ≤ x n := by
  rcases t with ⟨a, hi, rk, mv, zv⟩
  dsimp only at han hnhi
  simp only [checkMinRegime, decide_eq_true_eq] at ht
  rcases ht with ⟨h1, h2, hm1, hm2, hz, hb, hx⟩
  have hr : r a = rk + 1 := r_eq_succ_iff.mpr ⟨h1, h2⟩
  have hm : m a = mv := m_eq_iff.mpr ⟨hm1, hm2⟩
  have hba : hi ≤ b a := by
    rw [b_def, hr, hm]
    exact hb
  have hle : x a ≤ x n := (x_mono_on_b_interval han le_rfl (hnhi.trans hba)).1
  have hxa : zv - ((rk : ℤ) + 2) * (mv : ℤ) ≤ x a := by
    rw [x_def, hr, hm]
    have hza : zv ≤ z a := le_z_iff.mpr hz
    push_cast
    linarith
  linarith

private def coversFrom4 (cur : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => cur
  | (lo, hi, _, _) :: rest =>
    if lo ≤ cur ∧ cur ≤ hi then coversFrom4 (hi + 1) rest else cur

private lemma mem_of_lt_coversFrom4 {cur n : ℕ} (hcn : cur ≤ n) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ), n < coversFrom4 cur L →
      ∃ t ∈ L, t.1 ≤ n ∧ n ≤ t.2.1
  | [], hn => by
    simp only [coversFrom4] at hn
    omega
  | (lo, hi, rk, mv) :: rest, hn => by
    simp only [coversFrom4] at hn
    split_ifs at hn with h
    · by_cases hnhi : n ≤ hi
      · exact ⟨(lo, hi, rk, mv), by simp, h.1.trans hcn, hnhi⟩
      · obtain ⟨t, ht, h1, h2⟩ := mem_of_lt_coversFrom4 (by omega) rest hn
        exact ⟨t, by simp [ht], h1, h2⟩
    · omega

private def checkNegExpand : ℕ × ℕ × ℕ × ℕ → Bool
  | (a, hi, rk, mv) =>
    decide (2 ^ rk < a ∧ a ≤ 2 ^ (rk + 1) ∧ mv ^ 2 ≤ 2 * a ∧ 2 * a < (mv + 1) ^ 2 ∧
      2 * hi ≤ 3 * (rk + 2) * mv)

private lemma x_lt_zero_of_checkNegExpand {t : ℕ × ℕ × ℕ × ℕ}
    (ht : checkNegExpand t = true) {n : ℕ} (han : t.1 ≤ n) (hnhi : n ≤ t.2.1) : x n < 0 := by
  rcases t with ⟨a, hi, rk, mv⟩
  dsimp only at han hnhi
  simp only [checkNegExpand, decide_eq_true_eq] at ht
  rcases ht with ⟨h1, h2, hm1, hm2, hub⟩
  apply lemma2_ii_of_le han hnhi
  rw [r_eq_succ_iff.mpr ⟨h1, h2⟩, m_eq_iff.mpr ⟨hm1, hm2⟩]
  zify at hub ⊢
  linarith

private def checkPosExpand : ℕ × ℕ × ℕ × ℕ → Bool
  | (lo, bVal, rk, mv) =>
    decide (2 ^ rk < bVal ∧ bVal ≤ 2 ^ (rk + 1) ∧ mv ^ 2 ≤ 2 * bVal ∧
      2 * bVal < (mv + 1) ^ 2 ∧ 3 * (rk + 2) * mv + 4 ≤ 2 * lo)

private lemma x_pos_of_checkPosExpand {t : ℕ × ℕ × ℕ × ℕ}
    (ht : checkPosExpand t = true) {n : ℕ} (hlon : t.1 ≤ n) (hnb : n ≤ t.2.1) : 0 < x n := by
  rcases t with ⟨lo, bVal, rk, mv⟩
  dsimp only at hlon hnb
  simp only [checkPosExpand, decide_eq_true_eq] at ht
  rcases ht with ⟨h1, h2, hm1, hm2, hlb⟩
  apply lemma2_iii_of_le hlon hnb
  rw [r_eq_succ_iff.mpr ⟨h1, h2⟩, m_eq_iff.mpr ⟨hm1, hm2⟩]
  zify at hlb ⊢
  linarith

/-! ### 2. Sign Classification Across All Regimes -/

private def negRegimes : List (ℕ × ℕ × ℕ × ℕ × ℤ) :=
  [(2, 2, 0, 2, 1), (3, 4, 1, 2, 2), (5, 7, 2, 3, 4),
   (8, 8, 2, 4, 5), (9, 12, 3, 4, 7), (13, 16, 3, 5, 10)]

private def negExpandRegimes : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 37, 3, 5), (38, 84, 5, 8), (85, 156, 6, 13), (157, 229, 7, 17),
   (230, 283, 7, 21), (284, 345, 8, 23), (346, 390, 8, 26), (391, 405, 8, 27),
   (406, 420, 8, 28), (421, 435, 8, 29)]

private def posExpandRegimes : List (ℕ × ℕ × ℕ × ℕ) :=
  [(547, 562, 9, 33), (563, 595, 9, 34), (596, 661, 9, 36), (662, 829, 9, 40),
   (830, 1063, 10, 46), (1064, 1756, 10, 59), (1757, 4095, 11, 90)]

private def minRegimes1 : List (ℕ × ℕ × ℕ × ℕ × ℤ) :=
  [(2, 2, 0, 2, 1), (3, 4, 1, 2, 1), (5, 7, 2, 3, 3), (8, 8, 2, 4, 5),
   (9, 12, 3, 4, 5), (13, 16, 3, 5, 8), (17, 17, 4, 5, 11), (18, 24, 4, 6, 11),
   (25, 31, 4, 7, 16), (32, 32, 4, 8, 21), (33, 40, 5, 8, 21), (41, 49, 5, 9, 27),
   (50, 60, 5, 10, 33), (61, 64, 5, 11, 40), (65, 71, 6, 11, 43), (72, 84, 6, 12, 47),
   (85, 97, 6, 13, 56), (98, 112, 6, 14, 65), (113, 127, 6, 15, 75), (128, 128, 6, 16, 85)]

private def minRegimes2 : List (ℕ × ℕ × ℕ × ℕ × ℤ) :=
  [(130, 144, 7, 16, 86), (145, 161, 7, 17, 96), (162, 180, 7, 18, 107),
   (181, 199, 7, 19, 120), (200, 220, 7, 20, 133), (221, 241, 7, 21, 147),
   (242, 256, 7, 22, 161), (257, 264, 8, 22, 171), (265, 287, 8, 23, 176),
   (288, 312, 8, 24, 191), (313, 337, 8, 25, 208), (338, 364, 8, 26, 225),
   (365, 391, 8, 27, 243), (392, 420, 8, 28, 261), (421, 449, 8, 29, 280),
   (450, 480, 8, 30, 299)]

private lemma x_zero : x 0 = -1 :=
  x_eq_of_r_zero (zv := -1) (mv := 0) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma x_one : x 1 = -1 :=
  x_eq_of_r_zero (zv := 0) (mv := 1) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma x_436 : x 436 = 0 :=
  x_eq_of_r_succ (k := 8) (zv := 290) (mv := 29) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma x_437 : x 437 = 1 :=
  x_eq_of_r_succ (k := 8) (zv := 291) (mv := 29) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma b_437 : b 437 = 449 :=
  b_eq_of_r_succ (k := 8) (mv := 29) (by decide) (by decide) (by decide) (by decide)

private lemma x_450 : x 450 = -1 :=
  x_eq_of_r_succ (k := 8) (zv := 299) (mv := 30) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma x_451 : x 451 = 0 :=
  x_eq_of_r_succ (k := 8) (zv := 300) (mv := 30) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma x_452 : x 452 = 1 :=
  x_eq_of_r_succ (k := 8) (zv := 301) (mv := 30) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma b_452 : b 452 = 480 :=
  b_eq_of_r_succ (k := 8) (mv := 30) (by decide) (by decide) (by decide) (by decide)

private lemma x_481 : x 481 = 10 :=
  x_eq_of_r_succ (k := 8) (zv := 320) (mv := 31) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma b_481 : b 481 = 511 :=
  b_eq_of_r_succ (k := 8) (mv := 31) (by decide) (by decide) (by decide) (by decide)

private lemma x_512 : x 512 = 21 :=
  x_eq_of_r_succ (k := 8) (zv := 341) (mv := 32) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma b_513 : b 513 = 544 :=
  b_eq_of_r_succ (k := 9) (mv := 32) (by decide) (by decide) (by decide) (by decide)

private lemma x_529 : x 529 = 0 :=
  x_eq_of_r_succ (k := 9) (zv := 352) (mv := 32) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma x_545 : x 545 = 0 :=
  x_eq_of_r_succ (k := 9) (zv := 363) (mv := 33) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma x_546 : x 546 = 0 :=
  x_eq_of_r_succ (k := 9) (zv := 363) (mv := 33) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma x_513_to_544 {n : ℕ} (h1 : 513 ≤ n) (h2 : n ≤ 544) : x n = z n - 352 := by
  have hb : n ≤ b 513 := by
    rw [b_513]
    exact h2
  have hmid := (x_mono_on_b_interval h1 le_rfl hb).2.1
  have hr : r 513 = 10 := r_eq_succ_iff.mpr (by decide)
  have hm : m 513 = 32 := m_eq_iff.mpr (by decide)
  rw [hmid, hr, hm]
  norm_num

private lemma x_lt_zero_of_mem_neg_set {n : ℕ}
    (hn : n ≤ 435 ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528)) : x n < 0 := by
  rcases hn with h435 | rfl | ⟨h513, h528⟩
  · rcases le_or_gt n 12 with h12 | h13
    · rcases eq_or_ne n 0 with rfl | hn0
      · rw [x_zero]; norm_num
      · rcases eq_or_ne n 1 with rfl | hn1
        · rw [x_one]; norm_num
        · have hall : negRegimes.all checkNegRegime = true := by decide
          have hcov : n < coversFrom5 2 negRegimes := by
            rw [show coversFrom5 2 negRegimes = 17 by decide]
            omega
          obtain ⟨t, ht, hlo, hhi⟩ := mem_of_lt_coversFrom5 (by omega) negRegimes hcov
          exact x_lt_zero_of_checkNegRegime ((List.all_eq_true.mp hall) t ht) hlo hhi
    · have hall : negExpandRegimes.all checkNegExpand = true := by decide
      have hcov : n < coversFrom4 13 negExpandRegimes := by
        rw [show coversFrom4 13 negExpandRegimes = 436 by decide]
        omega
      obtain ⟨t, ht, hlo, hhi⟩ := mem_of_lt_coversFrom4 h13 negExpandRegimes hcov
      exact x_lt_zero_of_checkNegExpand ((List.all_eq_true.mp hall) t ht) hlo hhi
  · rw [x_450]; norm_num
  · rw [x_513_to_544 h513 (by omega)]
    have hz : z n ≤ 351 := by
      have hlt : z n < 352 := z_lt_iff.mpr (by omega)
      omega
    omega

private lemma x_eq_zero_of_mem_zero_set {n : ℕ}
    (hn : n ∈ ({436, 451, 529, 545, 546} : Finset ℕ)) : x n = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact x_436
  · exact x_451
  · exact x_529
  · exact x_545
  · exact x_546

private lemma x_pos_of_mem_pos_set {n : ℕ}
    (hn : ((437 ≤ n ∧ n ≤ 512) ∧ n ≠ 450 ∧ n ≠ 451) ∨
      (530 ≤ n ∧ n ≠ 545 ∧ n ≠ 546)) : 0 < x n := by
  rcases hn with ⟨⟨h437, h512⟩, h450, h451⟩ | ⟨h530, h545, h546⟩
  · by_cases h449 : n ≤ 449
    · have hb : n ≤ b 437 := by
        rw [b_437]
        exact h449
      have hmono := (x_mono_on_b_interval h437 le_rfl hb).1
      rw [x_437] at hmono
      omega
    · by_cases h480 : n ≤ 480
      · have hb : n ≤ b 452 := by
          rw [b_452]
          exact h480
        have hmono := (x_mono_on_b_interval (by omega) le_rfl hb).1
        rw [x_452] at hmono
        omega
      · by_cases h511 : n ≤ 511
        · have hb : n ≤ b 481 := by
            rw [b_481]
            exact h511
          have hmono := (x_mono_on_b_interval (by omega) le_rfl hb).1
          rw [x_481] at hmono
          omega
        · obtain rfl : n = 512 := by omega
          rw [x_512]
          norm_num
  · by_cases h544 : n ≤ 544
    · rw [x_513_to_544 (by omega) h544]
      have hz : 353 ≤ z n := le_z_iff.mpr (by omega)
      omega
    · have h547 : 547 ≤ n := by omega
      rcases le_or_gt n 4095 with h4095 | h4096
      · have hall : posExpandRegimes.all checkPosExpand = true := by decide
        have hcov : n < coversFrom4 547 posExpandRegimes := by
          rw [show coversFrom4 547 posExpandRegimes = 4096 by decide]
          omega
        obtain ⟨t, ht, hlo, hhi⟩ := mem_of_lt_coversFrom4 h547 posExpandRegimes hcov
        exact x_pos_of_checkPosExpand ((List.all_eq_true.mp hall) t ht) hlo hhi
      · rcases eq_or_ne n 4096 with rfl | hne
        · rw [remark3_4096.2.2.2]
          norm_num
        · exact remark3_gt_4096 (by omega)

/-! ### 3. Main Classification Theorems -/

/-- Exact characterization of all zeros of `x n` for positive integers `n`: `x n = 0` if and only
if `n ∈ {436, 451, 529, 545, 546}`. -/
theorem theorem1_i {n : ℕ} (hn : 0 < n) :
    x n = 0 ↔ n ∈ ({436, 451, 529, 545, 546} : Finset ℕ) := by
  refine ⟨fun hzero => ?_, x_eq_zero_of_mem_zero_set⟩
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases (by omega :
      ((1 ≤ n ∧ n ≤ 435) ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528)) ∨
      (((437 ≤ n ∧ n ≤ 512) ∧ n ≠ 450 ∧ n ≠ 451) ∨
        (530 ≤ n ∧ n ≠ 545 ∧ n ≠ 546))) with hneg | hpos
  · have hneg' : n ≤ 435 ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528) := by
      rcases hneg with ⟨_, h⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    exact absurd hzero (ne_of_lt (x_lt_zero_of_mem_neg_set hneg'))
  · exact absurd hzero (ne_of_gt (x_pos_of_mem_pos_set hpos))

/-- Exact characterization of all zeros of `x n` across all natural numbers `n`. -/
theorem theorem1_i_nat (n : ℕ) :
    x n = 0 ↔ n ∈ ({436, 451, 529, 545, 546} : Finset ℕ) := by
  refine ⟨fun hzero => ?_, x_eq_zero_of_mem_zero_set⟩
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases (by omega :
      (n ≤ 435 ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528)) ∨
      (((437 ≤ n ∧ n ≤ 512) ∧ n ≠ 450 ∧ n ≠ 451) ∨
        (530 ≤ n ∧ n ≠ 545 ∧ n ≠ 546))) with hneg | hpos
  · exact absurd hzero (ne_of_lt (x_lt_zero_of_mem_neg_set hneg))
  · exact absurd hzero (ne_of_gt (x_pos_of_mem_pos_set hpos))

/-- Exact characterization of negative values of `x n` for positive integers `n`:
`x n < 0` if and only if `1 ≤ n ≤ 435`, `n = 450`, or `513 ≤ n ≤ 528`. -/
theorem theorem1_ii {n : ℕ} (hn : 0 < n) :
    x n < 0 ↔ (1 ≤ n ∧ n ≤ 435) ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528) := by
  constructor
  · intro hlt
    by_contra hnot
    rcases (by omega :
        (n = 436 ∨ n = 451 ∨ n = 529 ∨ n = 545 ∨ n = 546) ∨
        (((437 ≤ n ∧ n ≤ 512) ∧ n ≠ 450 ∧ n ≠ 451) ∨
          (530 ≤ n ∧ n ≠ 545 ∧ n ≠ 546))) with hzero | hpos
    · have hmem : n ∈ ({436, 451, 529, 545, 546} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hzero
      have h0 := x_eq_zero_of_mem_zero_set hmem
      omega
    · exact absurd hlt (not_lt_of_gt (x_pos_of_mem_pos_set hpos))
  · rintro (⟨_, h435⟩ | rfl | h513)
    · exact x_lt_zero_of_mem_neg_set (Or.inl h435)
    · exact x_lt_zero_of_mem_neg_set (Or.inr (Or.inl rfl))
    · exact x_lt_zero_of_mem_neg_set (Or.inr (Or.inr h513))

/-- Exact characterization of negative values of `x n` on all natural numbers `n`. -/
theorem theorem1_ii_nat (n : ℕ) :
    x n < 0 ↔ n ≤ 435 ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528) := by
  constructor
  · intro hlt
    by_contra hnot
    rcases (by omega :
        (n = 436 ∨ n = 451 ∨ n = 529 ∨ n = 545 ∨ n = 546) ∨
        (((437 ≤ n ∧ n ≤ 512) ∧ n ≠ 450 ∧ n ≠ 451) ∨
          (530 ≤ n ∧ n ≠ 545 ∧ n ≠ 546))) with hzero | hpos
    · have hmem : n ∈ ({436, 451, 529, 545, 546} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hzero
      have h0 := x_eq_zero_of_mem_zero_set hmem
      omega
    · exact absurd hlt (not_lt_of_gt (x_pos_of_mem_pos_set hpos))
  · exact x_lt_zero_of_mem_neg_set

/-- Exact characterization of positive values of `x n` for positive integers `n`: `0 < x n` if
and only if either `437 ≤ n ≤ 512` with `n ≠ 450, 451`, or `530 ≤ n` with `n ≠ 545, 546`. -/
theorem theorem1_iii {n : ℕ} (hn : 0 < n) :
    0 < x n ↔ ((437 ≤ n ∧ n ≤ 512) ∧ n ≠ 450 ∧ n ≠ 451) ∨
      (530 ≤ n ∧ n ≠ 545 ∧ n ≠ 546) := by
  refine ⟨fun hgt => ?_, x_pos_of_mem_pos_set⟩
  by_contra hnot
  rcases (by omega :
      ((1 ≤ n ∧ n ≤ 435) ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528)) ∨
      (n = 436 ∨ n = 451 ∨ n = 529 ∨ n = 545 ∨ n = 546)) with hneg | hzero
  · have hneg' : n ≤ 435 ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528) := by
      rcases hneg with ⟨_, h⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    exact absurd hgt (not_lt_of_gt (x_lt_zero_of_mem_neg_set hneg'))
  · have hmem : n ∈ ({436, 451, 529, 545, 546} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hzero
    have h0 := x_eq_zero_of_mem_zero_set hmem
    omega

/-- Exact characterization of positive values of `x n` across all natural numbers `n`. -/
theorem theorem1_iii_nat (n : ℕ) :
    0 < x n ↔ ((437 ≤ n ∧ n ≤ 512) ∧ n ≠ 450 ∧ n ≠ 451) ∨
      (530 ≤ n ∧ n ≠ 545 ∧ n ≠ 546) := by
  refine ⟨fun hgt => ?_, x_pos_of_mem_pos_set⟩
  by_contra hnot
  rcases (by omega :
      (n ≤ 435 ∨ n = 450 ∨ (513 ≤ n ∧ n ≤ 528)) ∨
      (n = 436 ∨ n = 451 ∨ n = 529 ∨ n = 545 ∨ n = 546)) with hneg | hzero
  · exact absurd hgt (not_lt_of_gt (x_lt_zero_of_mem_neg_set hneg))
  · have hmem : n ∈ ({436, 451, 529, 545, 546} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hzero
    have h0 := x_eq_zero_of_mem_zero_set hmem
    omega

/-- Positivity of `x n` for every `n ≥ 547`. -/
theorem theorem1_iv {n : ℕ} (hn : 547 ≤ n) : 0 < x n :=
  x_pos_of_mem_pos_set (Or.inr ⟨by omega, by omega, by omega⟩)

/-! ### 4. Unboundedness Above and Global Minimum -/

private lemma six_mul_add_ten_le_two_pow_succ : ∀ {k : ℕ}, 5 ≤ k → 6 * (k + 1) + 10 ≤ 2 ^ (k + 1)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, hk => by omega
  | 5, _ => by decide
  | k + 6, _ => by
    have ih : 6 * (k + 5 + 1) + 10 ≤ 2 ^ (k + 5 + 1) :=
      six_mul_add_ten_le_two_pow_succ (by omega)
    have hpow : 2 ^ (k + 6 + 1) = 2 * 2 ^ (k + 5 + 1) := pow_succ' 2 (k + 5 + 1)
    omega

/-- `x n` is unbounded above: for every integer `B`, there exists `n > 0` with `B < x n`. -/
theorem theorem1_v_unbounded (B : ℤ) : ∃ n : ℕ, 0 < n ∧ B < x n := by
  set k : ℕ := max 6 (3 * B.natAbs + 2)
  have hk6 : 6 ≤ k := le_max_left 6 _
  set n : ℕ := 2 ^ (2 * k + 2)
  have hn_pos : 0 < n := Nat.one_le_pow (2 * k + 2) 2 (by decide)
  have hr : r n = 2 * k + 2 := r_two_pow (2 * k + 2)
  obtain ⟨_, hm_lt, hz⟩ := remark3_even (k + 1)
  have hidx1 : 2 * (k + 1) = 2 * k + 2 := by omega
  have hidx2 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
  have hidx3 : k + 1 + 1 = k + 2 := by omega
  rw [hidx1] at hm_lt hz
  rw [hidx2] at hz
  rw [hidx3] at hm_lt
  change m n < 2 ^ (k + 2) at hm_lt
  zify at hm_lt
  have hm_le : (m n : ℤ) ≤ (2 ^ (k + 2) : ℤ) - 1 := by omega
  have hpow_k1 : (6 * (k : ℤ) + 16) ≤ (2 ^ (k + 1) : ℤ) := by
    have hnat := six_mul_add_ten_le_two_pow_succ (by omega : 5 ≤ k)
    zify at hnat
    linarith
  have hpow_pos : (0 : ℤ) < 2 ^ (k + 2) := by positivity
  have hmul_le : 3 * (2 * (k : ℤ) + 3) * (m n : ℤ) ≤
      (6 * (k : ℤ) + 9) * ((2 ^ (k + 2) : ℤ) - 1) := by
    have hcoeff : (0 : ℤ) ≤ 6 * (k : ℤ) + 9 := by omega
    have h3 : 3 * (2 * (k : ℤ) + 3) = 6 * (k : ℤ) + 9 := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left hm_le hcoeff
  have hpow_eq : (2 ^ (2 * k + 3) : ℤ) = (2 ^ (k + 2) : ℤ) * (2 ^ (k + 1) : ℤ) := by ring
  have hx_eq : x n = z n - (2 * (k : ℤ) + 3) * (m n : ℤ) := by
    rw [x_def, hr]
    push_cast
    ring
  have h3x : 3 * x n ≥ (2 ^ (k + 2) : ℤ) * ((2 ^ (k + 1) : ℤ) - (6 * (k : ℤ) + 9)) +
      (6 * (k : ℤ) + 7) := by
    linarith
  have hgt_pow : (2 ^ (k + 2) : ℤ) ≤ 3 * x n := by nlinarith
  have hlt_pow : 3 * B + 1 < (2 ^ (k + 2) : ℤ) := by
    have hkB : 3 * B.natAbs + 2 ≤ k := le_max_right 6 _
    have hself : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
    zify at hself hkB
    have hB : B ≤ |B| := le_abs_self B
    linarith
  exact ⟨n, hn_pos, by omega⟩

/-- The sequence `x n` has no maximal value on the positive integers. -/
theorem theorem1_v : ¬ ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, 0 < k → x k ≤ x n := by
  rintro ⟨n, _, hn⟩
  obtain ⟨k, hk_pos, hlt⟩ := theorem1_v_unbounded (x n)
  exact absurd (hn k hk_pos) (not_le_of_gt hlt)

/-- For every `n`, there exists a positive integer `k` with `x n < x k`. -/
theorem theorem1_v_forall_exists_lt (n : ℕ) : ∃ k : ℕ, 0 < k ∧ x n < x k :=
  theorem1_v_unbounded (x n)

/-- Exact value `x 129 = -59`. -/
theorem x_129 : x 129 = -59 :=
  x_eq_of_r_succ (k := 7) (zv := 85) (mv := 16) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Global lower bound `x n ≥ -58` for all natural numbers `n ≠ 129`. -/
theorem neg_58_le_x {n : ℕ} (hne : n ≠ 129) : -58 ≤ x n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [x_zero]; norm_num
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [x_one]; norm_num
    · rcases le_or_gt n 128 with h128 | h130
      · have hall : minRegimes1.all checkMinRegime = true := by decide
        have hcov : n < coversFrom5 2 minRegimes1 := by
          rw [show coversFrom5 2 minRegimes1 = 129 by decide]
          omega
        obtain ⟨t, ht, hlo, hhi⟩ := mem_of_lt_coversFrom5 (by omega) minRegimes1 hcov
        exact neg_58_le_of_checkMinRegime ((List.all_eq_true.mp hall) t ht) hlo hhi
      · rcases le_or_gt n 480 with h480 | h481
        · have hall : minRegimes2.all checkMinRegime = true := by decide
          have hcov : n < coversFrom5 130 minRegimes2 := by
            rw [show coversFrom5 130 minRegimes2 = 481 by decide]
            omega
          obtain ⟨t, ht, hlo, hhi⟩ := mem_of_lt_coversFrom5 (by omega) minRegimes2 hcov
          exact neg_58_le_of_checkMinRegime ((List.all_eq_true.mp hall) t ht) hlo hhi
        · rcases le_or_gt n 512 with h512 | h513
          · have hpos : 0 < x n :=
              x_pos_of_mem_pos_set (Or.inl ⟨⟨by omega, h512⟩, by omega, by omega⟩)
            omega
          · rcases le_or_gt n 544 with h544 | h545
            · rw [x_513_to_544 h513 h544]
              have hz : 341 ≤ z n := le_z_iff.mpr (by omega)
              omega
            · rcases eq_or_ne n 545 with rfl | hne545
              · rw [x_545]; norm_num
              · rcases eq_or_ne n 546 with rfl | hne546
                · rw [x_546]; norm_num
                · have hpos : 0 < x n := theorem1_iv (by omega)
                  omega

/-- Global minimum of `x n`: `x 129 = -59` and `x n ≥ -58` for all positive integers `n ≠ 129`. -/
theorem theorem1_vi : x 129 = -59 ∧ ∀ n : ℕ, 0 < n → n ≠ 129 → -58 ≤ x n :=
  ⟨x_129, fun _ _ hne => neg_58_le_x hne⟩

/-- Global minimum of `x n` across all natural numbers: `x 129 = -59` and `x n ≥ -58` for
`n ≠ 129`. -/
theorem theorem1_vi_nat : x 129 = -59 ∧ ∀ n : ℕ, n ≠ 129 → -58 ≤ x n :=
  ⟨x_129, fun _ hne => neg_58_le_x hne⟩

/-! ### 5. Least Positivity Threshold `547 = p_{101}` and Digit Identities -/

/-- `547` is the least positive integer `n` such that `0 < x m` for every `m ≥ n`. -/
theorem isLeast_forall_pos_x :
    IsLeast {n : ℕ | 0 < n ∧ ∀ m : ℕ, n ≤ m → 0 < x m} 547 := by
  refine ⟨⟨by decide, fun m hm => theorem1_iv hm⟩, ?_⟩
  rintro n ⟨hn_pos, hn_all⟩
  by_contra hlt
  have h546 : n ≤ 546 := by omega
  have hpos546 : 0 < x 546 := hn_all 546 h546
  rw [x_546] at hpos546
  omega

/-- `547` is a prime number. -/
theorem prime_547 : Nat.Prime 547 := by
  norm_num

/-- `101` is a prime number. -/
theorem prime_101 : Nat.Prime 101 := by
  norm_num

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def primes101 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

private def siftedPrimePred (n : ℕ) : Bool :=
  decide (n ∈ smallPrimes ∨ ∀ q ∈ smallPrimes, ¬ q ∣ n)

private lemma smallPrimes_spec {p : ℕ} (hp : Nat.Prime p) (hp24 : p ≤ 24) :
    p ∈ smallPrimes := by
  have hcheck : ∀ q ∈ Finset.Icc 2 24, Nat.Prime q → q ∈ smallPrimes := by decide
  exact hcheck p (Finset.mem_Icc.mpr ⟨hp.two_le, hp24⟩) hp

private lemma prime_iff_sifted {n : ℕ} (hn2 : 2 ≤ n) (hn547 : n ≤ 547) :
    Nat.Prime n ↔ siftedPrimePred n = true := by
  simp only [siftedPrimePred, decide_eq_true_eq]
  constructor
  · intro hn
    rcases le_or_gt n 24 with h24 | h25
    · exact Or.inl (smallPrimes_spec hn h24)
    · right
      intro q hq hdvd
      have hq23 : q ≤ 23 := by
        have hmem : ∀ x ∈ smallPrimes, x ≤ 23 := by decide
        exact hmem q hq
      rcases hn.eq_one_or_self_of_dvd q hdvd with rfl | rfl
      · exact absurd hq (by decide)
      · omega
  · rintro (hmem | hcop)
    · have hall : smallPrimes.all (fun p => decide (Nat.Prime p)) = true := by decide
      exact decide_eq_true_eq.mp ((List.all_eq_true.mp hall) n hmem)
    · by_contra hnp
      set p := n.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hp24 : p ≤ 24 := by
        by_contra h25
        have h25' : 25 ≤ p := by omega
        have h625 : 25 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h25' 2
        omega
      exact hcop p (smallPrimes_spec hp_prime hp24) hp_dvd

private lemma filter_range_prime_548 :
    (Finset.range 548).filter Nat.Prime = primes101.toFinset := by
  have hmem_primes :
      primes101.all (fun n => decide (2 ≤ n ∧ n ≤ 547) && siftedPrimePred n) = true := by
    decide
  have h1 :
      (List.range 201).all
        (fun n => decide (n < 2) || !siftedPrimePred n || decide (n ∈ primes101)) = true := by
    decide
  have h2 :
      (List.range 180).all
        (fun i => !siftedPrimePred (i + 201) || decide (i + 201 ∈ primes101)) = true := by
    decide
  have h3 :
      (List.range 168).all
        (fun i => !siftedPrimePred (i + 381) || decide (i + 381 ∈ primes101)) = true := by
    decide
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨hn548, hp⟩
    have hn2 : 2 ≤ n := hp.two_le
    have hsift : siftedPrimePred n = true := (prime_iff_sifted hn2 (by omega)).mp hp
    rcases le_or_gt n 200 with h200 | h201
    · have hmem := (List.all_eq_true.mp h1) n (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_true_eq] at hmem
      rcases hmem with (hlt2 | hns) | hin
      · omega
      · exact absurd hsift (Bool.eq_false_iff.mp hns)
      · exact hin
    · rcases le_or_gt n 380 with h380 | h381
      · have hmem := (List.all_eq_true.mp h2) (n - 201) (List.mem_range.mpr (by omega))
        rw [Nat.sub_add_cancel h201] at hmem
        simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq] at hmem
        rcases hmem with hns | hin
        · exact absurd hsift (Bool.eq_false_iff.mp hns)
        · exact hin
      · have hmem := (List.all_eq_true.mp h3) (n - 381) (List.mem_range.mpr (by omega))
        rw [Nat.sub_add_cancel h381] at hmem
        simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq] at hmem
        rcases hmem with hns | hin
        · exact absurd hsift (Bool.eq_false_iff.mp hns)
        · exact hin
  · intro hn
    have hprop := (List.all_eq_true.mp hmem_primes) n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hprop
    exact ⟨by omega, (prime_iff_sifted hprop.1.1 hprop.1.2).mpr hprop.2⟩

/-- Exact prime-counting value `Nat.primeCounting 547 = 101`. -/
theorem primeCounting_547 : Nat.primeCounting 547 = 101 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    filter_range_prime_548]
  have hnodup : primes101.Nodup := by
    have hchain : List.IsChain (· < ·) primes101 := by decide
    exact (List.isChain_iff_pairwise.mp hchain).nodup
  rw [List.toFinset_card_of_nodup hnodup]
  rfl

/-- `547` is the `101`-st prime number (`Nat.nth Nat.Prime 100 = 547`). -/
theorem nth_prime_100 : Nat.nth Nat.Prime 100 = 547 := by
  have hcnt : Nat.count Nat.Prime 547 = 100 := by
    have h548 : Nat.count Nat.Prime 548 = 101 := primeCounting_547
    rw [Nat.count_succ] at h548
    split_ifs at h548
    · omega
    · exact absurd prime_547 ‹_›
  simpa only [hcnt] using Nat.nth_count prime_547

/-- Base-10 digit identities from the concluding remark: `1 + 0 + 1 = 2`, `16 = 2 ^ 4 = 5 + 4 + 7`,
and `7 = 1 + 6`. -/
theorem remark4_digit_identities :
    (Nat.digits 10 101).sum = 2 ∧
    (Nat.digits 10 547).sum = 16 ∧ 16 = 2 ^ 4 ∧
    (Nat.digits 10 16).sum = 7 := by
  decide

end Papers.arxiv_2503_03469
