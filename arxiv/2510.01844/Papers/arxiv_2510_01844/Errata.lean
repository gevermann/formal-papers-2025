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

public import Papers.arxiv_2510_01844.Optimality

/-!
# Compiled-Source Counterexamples and Sharp Repairs (`arXiv:2510.01844v3`)

Formalizes compiling counterexamples on genuine carriers and sharp mathematical repairs for two
discrepancies in `arXiv:2510.01844v3`:

1. **Appendix Theorem 2 (`\label{thm:2}`, boundary case `N_card = 0`, `main.tex:411-417`)**: the
   literal statement `∀ N_card ∈ ℕ, ∀ b > 2, 2 ^ N_card - 1 > b ^ ⌊N_card / (b - 1)⌋ - 1` fails
   at `N_card = 0` (where `2 ^ 0 - 1 = 0 = b ^ 0 - 1` for every `b > 2`, witnessed by
   `theorem_2_counterexample_at_zero`, `theorem_2_unrestricted_false`,
   `theorem_2_real_unrestricted_false`, and `theorem_2_eq_at_zero`). Restricting to `0 < N_card`
   yields the exact equivalences `theorem_2_repaired_iff` (natural base `b > 2`) and
   `theorem_2_real_repaired_iff` (real base `b > 2`).
2. **Appendix Proof of Theorem 1, Step 2 (`\label{thm:1}`, `main.tex:325-345`, intermediate bound at
   `x = 6`)**: the proof asserts `f(x) = (x - 1) / (2 * log_2 x) > 1` at `x = 6`,
   `(x - 1) ≥ 2 * log_2 x` for `x ≥ 6`, and `(x - 1) * m ≥ log_2 n` for `m = ⌊log_b n⌋ ≥ 1`. At
   `x = b = 6`, `2 ^ 5 = 32 < 36 = 6 ^ 2`, so `(6 - 1) < 2 * log_2 6`
   (`step2_bound_false_at_six`) and `f(6) < 1` (`step2_ratio_lt_one_at_six`); moreover, at
   `(b, n) = (6, 33)`, `m = 1` and `(6 - 1) * m = 5 < log_2 33` (`step2_log_ineq_false_at_six_33`).
   The bound `(b - 1) ≥ 2 * log_2 b` holds sharply for integer `b ≥ 7`
   (`step2_bound_repaired_iff`), and retaining the `+(b - 2)` term from Step 1 repairs
   `log_2 n < (b - 1) * m + (b - 2)` for all integer `b ≥ 6` (`step2_offset_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2510_01844

/-! ### 1. Boundary Discrepancy at `N_card = 0` in Appendix Theorem 2 -/

/-- Counterexample witness at `(N, b) = (0, 3)` falsifying the unguarded `N : ℕ` statement of
Appendix Theorem 2: `maxRepresentable 3 0 < maxRepresentable 2 0` fails since
both sides equal `0`. -/
theorem theorem_2_counterexample_at_zero :
    ¬ (maxRepresentable 2 0 > maxRepresentable 3 0) := by
  rw [maxRepresentable_def, maxRepresentable_def]
  decide

/-- Refutation of the universal `N : ℕ` statement of Appendix Theorem 2. -/
theorem theorem_2_unrestricted_false :
    ¬ (∀ (N b : ℕ), 2 < b → 2 ^ N - 1 > b ^ (N / (b - 1)) - 1) := by
  intro h
  have h03 := h 0 3 (by decide)
  have hmax : maxRepresentable 2 0 > maxRepresentable 3 0 := by
    rw [maxRepresentable_def, maxRepresentable_def]
    exact h03
  exact theorem_2_counterexample_at_zero hmax

/-- At `N = 0`, both sides of Appendix Theorem 2 equal `0` for every base `b` (including in `ℝ`). -/
theorem theorem_2_eq_at_zero {b : ℝ} (hb : 2 < b) :
    (2 : ℝ) ^ (0 : ℕ) - 1 = b ^ ⌊((0 : ℕ) : ℝ) / (b - 1)⌋ - 1 := by
  have hb_ne : b - 1 ≠ 0 := by linarith
  simp

/-- Sharp repair of Appendix Theorem 2: for every integer base `b > 2`, strict
inequality `2 ^ N - 1 > b ^ (N / (b - 1)) - 1` holds if and only if `0 < N`. -/
theorem theorem_2_repaired_iff {N b : ℕ} (hb : 2 < b) :
    (2 ^ N - 1 > b ^ (N / (b - 1)) - 1) ↔ 0 < N := by
  constructor
  · intro hgt
    by_contra h0
    have hN : N = 0 := by omega
    subst hN
    simp at hgt
  · intro hN
    exact Nat.pow_div_sub_one_lt_two_pow_sub_one hN hb

/-- Refutation of the universal `(N : ℕ)` and real-base `(b : ℝ)` statement of Appendix
Theorem 2: at `N = 0` and `b = 3`, both sides equal `0`. -/
theorem theorem_2_real_unrestricted_false :
    ¬ (∀ (N : ℕ) (b : ℝ), 2 < b → (2 : ℝ) ^ N - 1 > b ^ ⌊(N : ℝ) / (b - 1)⌋ - 1) := by
  intro h
  have h03 := h 0 3 (by norm_num)
  have heq := theorem_2_eq_at_zero (by norm_num : (2 : ℝ) < 3)
  linarith

/-- Sharp repair of Appendix Theorem 2 for real bases: for every real base
`b > 2` and natural card count `N`, `(2 : ℝ) ^ N - 1 > b ^ ⌊(N : ℝ) / (b - 1)⌋ - 1` holds if and
only if `0 < N`. -/
theorem theorem_2_real_repaired_iff {N : ℕ} {b : ℝ} (hb : 2 < b) :
    ((2 : ℝ) ^ N - 1 > b ^ ⌊(N : ℝ) / (b - 1)⌋ - 1) ↔ 0 < N := by
  constructor
  · intro hgt
    by_contra h0
    have hN : N = 0 := by omega
    subst hN
    have heq := theorem_2_eq_at_zero hb
    linarith
  · intro hN
    exact theorem_2_real_base hN hb

/-! ### 2. Intermediate Bound Discrepancy at `b = 6` in Theorem 1, Step 2 -/

/-- Counterexample at `b = 6` to the inequality `(b - 1) ≥ 2 * log_2 b` claimed in Step 2 of the
proof of Theorem 1: since `2 ^ 5 = 32 < 36 = 6 ^ 2`, one has `(6 : ℝ) - 1 < 2 * Real.logb 2 6`. -/
theorem step2_bound_false_at_six :
    (6 : ℝ) - 1 < 2 * Real.logb 2 6 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : Real.log ((2 : ℝ) ^ 5) < Real.log ((6 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  push_cast at hpow
  rw [Real.logb, mul_div_assoc', lt_div_iff₀ hlog2]
  linarith

/-- Counterexample at `b = 6` showing `f(6) = (6 - 1) / (2 * log_2 6) < 1`, refuting `f(6) > 1`
in Step 2 of the proof of Theorem 1. -/
theorem step2_ratio_lt_one_at_six :
    ((6 : ℝ) - 1) / (2 * Real.logb 2 6) < 1 := by
  have hlog_pos : 0 < 2 * Real.logb 2 6 := by
    have := Real.logb_pos one_lt_two (by norm_num : (1 : ℝ) < 6)
    linarith
  exact (div_lt_one hlog_pos).mpr step2_bound_false_at_six

/-- Counterexample at `(b, n) = (6, 33)` (where `m = ⌊log_6 33⌋ = 1`) refuting the intermediate
claim `(b - 1) * m ≥ log_2 n` in Step 2 of the proof of Theorem 1: since `2 ^ 5 = 32 < 33`,
`((6 - 1) * Nat.log 6 33 : ℝ) = 5 < Real.logb 2 33`. -/
theorem step2_log_ineq_false_at_six_33 :
    (((6 - 1) * Nat.log 6 33 : ℕ) : ℝ) < Real.logb 2 33 := by
  have hm : Nat.log 6 33 = 1 := by decide
  rw [hm]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : Real.log ((2 : ℝ) ^ 5) < Real.log 33 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hpow
  push_cast at hpow ⊢
  rw [Real.logb, lt_div_iff₀ hlog2]
  linarith

private lemma sq_le_two_pow_sub_one_of_seven_le {b : ℕ} (hb : 7 ≤ b) :
    b ^ 2 ≤ 2 ^ (b - 1) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    rw [hsub, pow_succ 2 (k - 1)]
    calc
      (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hlin (k ^ 2)
      _ = k ^ 2 * 2 := by ring
      _ ≤ 2 ^ (k - 1) * 2 := Nat.mul_le_mul_right 2 ih

/-- Sharp repair of the auxiliary bound `(b - 1) ≥ 2 * log_2 b`: for every integer base `b ≥ 2`,
`(b : ℝ) - 1 ≥ 2 * Real.logb 2 b` holds if and only if `7 ≤ b`. -/
theorem step2_bound_repaired_iff {b : ℕ} (hb : 2 ≤ b) :
    ((b : ℝ) - 1 ≥ 2 * Real.logb 2 b) ↔ 7 ≤ b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : 1 ≤ b := by omega
  have hiff_nat : ((b : ℝ) - 1 ≥ 2 * Real.logb 2 b) ↔ b ^ 2 ≤ 2 ^ (b - 1) := by
    rw [ge_iff_le, Real.logb, mul_div_assoc', div_le_iff₀ hlog2]
    have hlog_iff : (2 : ℝ) * Real.log b ≤ ((b : ℝ) - 1) * Real.log 2 ↔
        Real.log ((b : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ (b - 1)) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast [hb1]
      ring_nf
    rw [hlog_iff, Real.log_le_log_iff (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  rw [hiff_nat]
  constructor
  · intro hpow
    by_contra hlt
    rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) with
      rfl | rfl | rfl | rfl | rfl <;> exact absurd hpow (by decide)
  · exact sq_le_two_pow_sub_one_of_seven_le

/-- Sharp repair of the Step 2 logarithmic inequality for all bases `b ≥ 6` (including `b = 6`)
and all positive integers `n`: retaining the `+(b - 2)` term from Step 1 yields
`Real.logb 2 n < (b - 1) * Nat.log b n + (b - 2)`. -/
theorem step2_offset_repaired {b n : ℕ} (hb : 6 ≤ b) (hn : 0 < n) :
    Real.logb 2 n < (((b - 1) * Nat.log b n + (b - 2) : ℕ) : ℝ) := by
  set m := Nat.log b n
  have hb1 : 1 < b := by omega
  have hb4 : 4 ≤ b := by omega
  have hlt_b : n < b ^ (m + 1) := Nat.lt_pow_succ_log_self hb1 n
  have hpow_sub : b ^ (m + 1) - 1 < 2 ^ ((b - 1) * (m + 1) - 1) :=
    Nat.pow_sub_one_lt_two_pow_mul_sub_one hb4 (Nat.succ_pos m)
  have hexp : (b - 1) * (m + 1) - 1 = (b - 1) * m + (b - 2) := by
    have h1 : 1 ≤ (b - 1) * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
    have h2 : (b - 1) * (m + 1) = (b - 1) * m + (b - 2) + 1 := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  have hn_lt : n < 2 ^ ((b - 1) * m + (b - 2)) := by
    rw [← hexp]
    have hbm : 1 ≤ b ^ (m + 1) := Nat.one_le_pow (m + 1) b (by omega)
    omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.logb_lt_iff_lt_rpow one_lt_two hn_pos, Real.rpow_natCast]
  exact_mod_cast hn_lt

end Papers.arxiv_2510_01844
