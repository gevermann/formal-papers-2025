/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Vesco, "Guess my number! From
   binary tricks to general base representations, how many cards are needed?", arXiv:2510.01844
   (v3), https://arxiv.org/abs/2510.01844v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01844.CardScheme

/-!
# Optimality of Base `2` in Guessing-Card Schemes (Appendix Theorems 1 and 2)

Formalizes the two principal optimality theorems proved in the Appendix
of Guglielmo Vesco (*"Guess My Number! From Binary Tricks to General Base Representations - How
Many Cards Do You Need?"*, `arXiv:2510.01844v3`):

* **Theorem 1**: For every integer `n > 0` and every integer base `b > 2`,
  `N_card(2, n) ≤ N_card(b, n)`, with equality if and only if `(b = 3 ∧ n = 8)` (where both
  equal `4`) or `(b = 3 ∧ n = 2)` (where both equal `2`), and strict inequality in all other cases.
  Formalized in natural-number (`theorem_1_nat`, `theorem_1_eq_iff`, `theorem_1_strict_of_ne`),
  integer-floor (`theorem_1_int_floor`), and real-floor (`theorem_1_real_floor`) forms.
* **Theorem 2**: For every positive integer card budget `N_card > 0` and base
  `b > 2`, the largest binary-representable integer strictly exceeds the largest base-`b`
  representable integer: `2 ^ N_card - 1 > b ^ ⌊N_card / (b - 1)⌋ - 1`. Formalized for
  natural-number bases (`theorem_2_nat`, `theorem_2_real_floor`) and general real bases `b > 2`
  (`theorem_2_real_base`).
-/

@[expose] public section

namespace Papers.arxiv_2510_01844

/-! ### Appendix Theorem 1: Minimum Card Count Optimality of Base `2` -/

/-- **Theorem 1** (`\label{thm:1}`, natural-number form): for every integer `n > 0` and integer
base `b > 2`, `N_card(2, n) ≤ N_card(b, n)`. -/
theorem theorem_1_nat {n b : ℕ} (hn : 0 < n) (hb : 2 < b) :
    cardCount 2 n ≤ cardCount b n := by
  rw [cardCount_two, cardCount_def]
  exact Nat.log_two_add_one_le_mul_log_add_one hn hb

/-- **Theorem 1** (`\label{thm:1}`, equality characterization): for `n > 0` and `b > 2`,
`N_card(2, n) = N_card(b, n)` if and only if `(b = 3 ∧ n = 8) ∨ (b = 3 ∧ n = 2)`. -/
theorem theorem_1_eq_iff {n b : ℕ} (hn : 0 < n) (hb : 2 < b) :
    cardCount 2 n = cardCount b n ↔ (b = 3 ∧ n = 8) ∨ (b = 3 ∧ n = 2) := by
  rw [cardCount_two, cardCount_def]
  exact Nat.log_two_add_one_eq_iff hn hb

/-- Equality case `(b, n) = (3, 8)` in Theorem 1, where both sides equal `4`. -/
theorem theorem_1_eq_at_eight :
    cardCount 2 8 = 4 ∧ cardCount 3 8 = 4 :=
  cardCount_tie_eight

/-- Equality case `(b, n) = (3, 2)` in Theorem 1, where both sides equal `2`. -/
theorem theorem_1_eq_at_two :
    cardCount 2 2 = 2 ∧ cardCount 3 2 = 2 := by
  decide

/-- **Theorem 1** (`\label{thm:1}`, strict inequality off the two exceptional pairs): if `n > 0`,
`b > 2`, and `(b, n) ∉ {(3, 8), (3, 2)}`, then `N_card(2, n) < N_card(b, n)`. -/
theorem theorem_1_strict_of_ne {n b : ℕ} (hn : 0 < n) (hb : 2 < b)
    (hne : ¬ ((b = 3 ∧ n = 8) ∨ (b = 3 ∧ n = 2))) :
    cardCount 2 n < cardCount b n := by
  rw [cardCount_two, cardCount_def]
  exact Nat.log_two_add_one_lt_of_ne hn hb hne

/-- **Theorem 1** (`\label{thm:1}`, integer-floor logarithm form): for every integer `n > 0`
and integer base `b > 2`, `⌊log_2 n⌋ + 1 ≤ (b - 1) * (⌊log_b n⌋ + 1)`. -/
theorem theorem_1_int_floor {n b : ℕ} (hn : 0 < n) (hb : 2 < b) :
    ⌊Real.logb 2 (n : ℝ)⌋ + 1 ≤
      ((b : ℤ) - 1) * (⌊Real.logb (b : ℝ) (n : ℝ)⌋ + 1) := by
  have hnat : ((cardCount 2 n : ℕ) : ℤ) ≤ ((cardCount b n : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (theorem_1_nat hn hb)
  have h2 : ((cardCount 2 n : ℕ) : ℤ) = ⌊Real.logb 2 (n : ℝ)⌋ + 1 := by
    have := cardCount_eq_int_floor_logb one_lt_two hn
    norm_num at this
    exact this
  rw [h2, cardCount_eq_int_floor_logb (by omega : 1 < b) hn] at hnat
  exact hnat

/-- **Theorem 1** (`\label{thm:1}`, real-floor logarithm form with equality characterization): for
every integer `n > 0` and integer base `b > 2`,
`⌊log_2 n⌋ + 1 ≤ (b - 1) * (⌊log_b n⌋ + 1)` in `ℝ`, with equality if and only if
`(b = 3 ∧ n = 8) ∨ (b = 3 ∧ n = 2)`. -/
theorem theorem_1_real_floor {n b : ℕ} (hn : 0 < n) (hb : 2 < b) :
    (⌊Real.logb 2 (n : ℝ)⌋ : ℝ) + 1 ≤
      ((b : ℝ) - 1) * ((⌊Real.logb (b : ℝ) (n : ℝ)⌋ : ℝ) + 1) := by
  exact_mod_cast theorem_1_int_floor hn hb

/-- Real-floor equality characterization for Theorem 1. -/
theorem theorem_1_real_floor_eq_iff {n b : ℕ} (hn : 0 < n) (hb : 2 < b) :
    (⌊Real.logb 2 (n : ℝ)⌋ : ℝ) + 1 =
        ((b : ℝ) - 1) * ((⌊Real.logb (b : ℝ) (n : ℝ)⌋ : ℝ) + 1) ↔
      (b = 3 ∧ n = 8) ∨ (b = 3 ∧ n = 2) := by
  have h2 : ((cardCount 2 n : ℕ) : ℝ) = (⌊Real.logb 2 (n : ℝ)⌋ : ℝ) + 1 := by
    have := cardCount_eq_real_floor_logb one_lt_two hn
    norm_num at this
    exact this
  rw [← h2, ← cardCount_eq_real_floor_logb (by omega : 1 < b) hn, Nat.cast_inj]
  exact theorem_1_eq_iff hn hb

/-! ### Appendix Theorem 2: Maximum Representable Range Optimality of Base `2` -/

/-- **Theorem 2** (`\label{thm:2}`, natural-number form under `0 < N`): for every positive card
count `N > 0` and integer base `b > 2`,
`2 ^ N - 1 > b ^ ⌊N / (b - 1)⌋ - 1`. -/
theorem theorem_2_nat {N b : ℕ} (hN : 0 < N) (hb : 2 < b) :
    maxRepresentable 2 N > maxRepresentable b N := by
  rw [maxRepresentable_def, maxRepresentable_def]
  simp only [show 2 - 1 = 1 from rfl, Nat.div_one]
  exact Nat.pow_div_sub_one_lt_two_pow_sub_one hN hb

/-- **Theorem 2** (`\label{thm:2}`, integer-base real-floor form under `0 < N`): for every
positive integer card count `N > 0` and integer base `b > 2`,
`(2 : ℝ) ^ N - 1 > (b : ℝ) ^ ⌊(N : ℝ) / ((b : ℝ) - 1)⌋ - 1`. -/
theorem theorem_2_real_floor {N b : ℕ} (hN : 0 < N) (hb : 2 < b) :
    (2 : ℝ) ^ N - 1 > (b : ℝ) ^ ⌊(N : ℝ) / ((b : ℝ) - 1)⌋ - 1 :=
  Real.two_pow_sub_one_gt_rpow_floor hN (by exact_mod_cast hb)

/-- **Theorem 2** (`\label{thm:2}`, general real-base form under `0 < N`): for every positive
integer card count `N > 0` and real base `b > 2`,
`(2 : ℝ) ^ N - 1 > b ^ ⌊(N : ℝ) / (b - 1)⌋ - 1`. -/
theorem theorem_2_real_base {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 2 < b) :
    (2 : ℝ) ^ N - 1 > b ^ ⌊(N : ℝ) / (b - 1)⌋ - 1 :=
  Real.two_pow_sub_one_gt_rpow_floor hN hb

end Papers.arxiv_2510_01844
