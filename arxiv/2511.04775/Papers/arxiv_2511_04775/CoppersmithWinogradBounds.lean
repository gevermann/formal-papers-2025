module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.CoppersmithWinogradLaser
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity

/-!
# Unconditional Numerical Rectangular Matrix Multiplication Bounds

Combines the first-power Coppersmith–Winograd bound (`rectRankOmega_le_cw1`) with
`rectRankOmega_one_one_one_le_nine_quarters` ($\omega \le 9 / 4$) via rational Taylor bounds on
`Real.exp` to prove unconditional upper bounds on `rectOmega ℂ` sufficient for Corollary 3.2
($O(n^{2.2548})$) and Theorem 1.1 ($O(n^{2.22548})$) under standard Lean axioms.

## Main results

* `Papers.arxiv_2511_04775.rectOmega_warmup_lt`:
  `rectOmega ℂ 1 (491 / 1000) (2545 / 10000) < 1509 / 1000` (for Corollary 3.2).
* `Papers.arxiv_2511_04775.rectOmega_mainplus2_left_lt`,
  `Papers.arxiv_2511_04775.rectOmega_mainplus2_right_lt`: unconditional rectangular bounds for
  Theorem 1.1 ($O(n^{2.22548})$).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Tensor Finset

/-! ### Part 4: Unconditional numerical bounds for Corollary 3.2 and Theorem 1.1 -/

section NumericalBounds

/-- Upper bound `Real.log r ≤ b` for `b ≥ 0`, proved via `Real.sum_le_exp_of_nonneg` on `b / 16`. -/
private theorem log_le_of_exp16_pos {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (h : r ≤ (∑ m ∈ Finset.range 6, (b / 16) ^ m / (m.factorial : ℝ)) ^ 16) :
    Real.log r ≤ b := by
  rw [Real.log_le_iff_le_exp hr]
  have hstep := Real.sum_le_exp_of_nonneg (x := b / 16) (by positivity) 6
  have hpow : (∑ m ∈ Finset.range 6, (b / 16) ^ m / (m.factorial : ℝ)) ^ 16 ≤
      (Real.exp (b / 16)) ^ 16 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hstep 16
  rw [← Real.exp_nat_mul] at hpow
  have h16 : ((16 : ℕ) : ℝ) * (b / 16) = b := by norm_num; ring
  rw [h16] at hpow
  exact h.trans hpow

/-- Lower bound `a ≤ Real.log r` for `0 ≤ a ≤ 16`, proved via `Real.exp_bound'` on `a / 16`. -/
private theorem le_log_of_exp16_pos {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha16 : a ≤ 16)
    (h : ((∑ m ∈ Finset.range 6, (a / 16) ^ m / (m.factorial : ℝ)) +
      (a / 16) ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ))) ^ 16 ≤ r) :
    a ≤ Real.log r := by
  rw [Real.le_log_iff_exp_le hr]
  have hstep := Real.exp_bound' (x := a / 16) (by linarith) (by linarith) (n := 6) (by omega)
  have hpow : (Real.exp (a / 16)) ^ 16 ≤
      ((∑ m ∈ Finset.range 6, (a / 16) ^ m / (m.factorial : ℝ)) +
        (a / 16) ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ))) ^ 16 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hstep 16
  rw [← Real.exp_nat_mul] at hpow
  have h16 : ((16 : ℕ) : ℝ) * (a / 16) = a := by norm_num; ring
  rw [h16] at hpow
  exact hpow.trans h

/-- Upper bound `Real.log r ≤ b` for `-16 ≤ b ≤ 0`, proved via `Real.exp_bound'` on `-b / 16`. -/
private theorem log_le_of_exp16_neg {r b : ℝ} (hr : 0 < r) (hb0 : b ≤ 0) (hb16 : -16 ≤ b)
    (h : r * ((∑ m ∈ Finset.range 6, (-b / 16) ^ m / (m.factorial : ℝ)) +
      (-b / 16) ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ))) ^ 16 ≤ 1) :
    Real.log r ≤ b := by
  rw [Real.log_le_iff_le_exp hr]
  have hstep := Real.exp_bound' (x := -b / 16) (by linarith) (by linarith) (n := 6) (by omega)
  have hpow : (Real.exp (-b / 16)) ^ 16 ≤
      ((∑ m ∈ Finset.range 6, (-b / 16) ^ m / (m.factorial : ℝ)) +
        (-b / 16) ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ))) ^ 16 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hstep 16
  rw [← Real.exp_nat_mul] at hpow
  have h16 : ((16 : ℕ) : ℝ) * (-b / 16) = -b := by norm_num; ring
  rw [h16] at hpow
  have hmul : r * Real.exp (-b) ≤ 1 := (mul_le_mul_of_nonneg_left hpow hr.le).trans h
  rw [show Real.exp b = 1 / Real.exp (-b) by rw [one_div, Real.exp_neg, inv_inv],
    le_div_iff₀ (Real.exp_pos (-b))]
  exact hmul

private theorem log_seven_ge : (19459 / 10000 : ℝ) ≤ Real.log 7 :=
  le_log_of_exp16_pos (by norm_num) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)

private theorem log_nine_le : Real.log 9 ≤ (54931 / 25000 : ℝ) :=
  log_le_of_exp16_pos (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)

private theorem log_nine_ge : (219721 / 100000 : ℝ) ≤ Real.log 9 :=
  le_log_of_exp16_pos (by norm_num) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)

private theorem log_eleven_le : Real.log 11 ≤ (239791 / 100000 : ℝ) :=
  log_le_of_exp16_pos (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)

/-- Unconditional rectangular bound for Corollary 3.2 (`cor:warmup`, $O(n^{2.2548})$):
`rectOmega ℂ 1 (491 / 1000) (2545 / 10000) < 1509 / 1000`. -/
theorem rectOmega_warmup_lt :
    rectOmega ℂ 1 (491 / 1000) (2545 / 10000) < 1509 / 1000 := by
  have hcw := rectRankOmega_le_cw1 (F := ℂ) (q := 7) (g₁ := 1) (g₂ := 491 / 1000)
    (g₃ := 2545 / 10000) (t := 53 / 100) (c₁ := 7 / 100) (c₂ := 0) (c₃ := 977 / 200000)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hX : (645761 / 1000000 : ℝ) ≤ ternEntropy (13977 / 100000) (79023 / 100000) (7 / 100) := by
    have h1 := log_le_of_exp16_neg (r := (13977 / 100000 : ℝ)) (b := (-983 / 500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h2 := log_le_of_exp16_neg (r := (79023 / 100000 : ℝ)) (b := (-117 / 500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h3 := log_le_of_exp16_neg (r := (7 / 100 : ℝ)) (b := (-1329 / 500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h := ternEntropy_ge_of_log_le (by norm_num) (by norm_num) (by norm_num)
      (Or.inr h1) (Or.inr h2) (Or.inr h3)
    linarith
  have hY : (645761 / 1000000 : ℝ) ≤ ternEntropy (120977 / 200000) (79023 / 200000) 0 := by
    have h1 := log_le_of_exp16_neg (r := (120977 / 200000 : ℝ)) (b := (-501 / 1000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h2 := log_le_of_exp16_neg (r := (79023 / 200000 : ℝ)) (b := (-927 / 1000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h := ternEntropy_ge_of_log_le (bz := 0) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr h1) (Or.inr h2) (Or.inl rfl)
    linarith
  have hZ : (645761 / 1000000 : ℝ) ≤
      ternEntropy (33023 / 100000) (132977 / 200000) (977 / 200000) := by
    have h1 := log_le_of_exp16_neg (r := (33023 / 100000 : ℝ)) (b := (-553 / 500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h2 := log_le_of_exp16_neg (r := (132977 / 200000 : ℝ)) (b := (-407 / 1000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h3 := log_le_of_exp16_neg (r := (977 / 200000 : ℝ)) (b := (-133 / 25 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h := ternEntropy_ge_of_log_le (by norm_num) (by norm_num) (by norm_num)
      (Or.inr h1) (Or.inr h2) (Or.inr h3)
    linarith
  have hmin : (645761 / 1000000 : ℝ) ≤
      min (ternEntropy (53 / 100 * (2545 / 10000) + 0 + 977 / 200000)
            (53 / 100 * 1 + 53 / 100 * (491 / 1000)) (7 / 100))
        (min (ternEntropy (53 / 100 * 1 + 7 / 100 + 977 / 200000)
                (53 / 100 * (491 / 1000) + 53 / 100 * (2545 / 10000)) 0)
             (ternEntropy (53 / 100 * (491 / 1000) + 7 / 100 + 0)
                (53 / 100 * 1 + 53 / 100 * (2545 / 10000)) (977 / 200000))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · convert hX using 2 <;> norm_num
    · convert hY using 2 <;> norm_num
    · convert hZ using 2 <;> norm_num
  have hlt : (Real.log ((7 + 2 : ℕ) : ℝ) -
      min (ternEntropy (53 / 100 * (2545 / 10000) + 0 + 977 / 200000)
            (53 / 100 * 1 + 53 / 100 * (491 / 1000)) (7 / 100))
        (min (ternEntropy (53 / 100 * 1 + 7 / 100 + 977 / 200000)
                (53 / 100 * (491 / 1000) + 53 / 100 * (2545 / 10000)) 0)
             (ternEntropy (53 / 100 * (491 / 1000) + 7 / 100 + 0)
                (53 / 100 * 1 + 53 / 100 * (2545 / 10000)) (977 / 200000)))) /
      ((53 / 100 : ℝ) * Real.log (7 : ℕ)) < 1509 / 1000 := by
    have hlog7 : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    have h9 : Real.log ((7 + 2 : ℕ) : ℝ) ≤ 54931 / 25000 := by simpa using log_nine_le
    have h7 : (19459 / 10000 : ℝ) ≤ Real.log ((7 : ℕ) : ℝ) := by simpa using log_seven_ge
    nlinarith
  exact (rectOmega_le_rectRankOmega (by norm_num) (by norm_num) (by norm_num)).trans_lt
    (hcw.trans_lt hlt)

/-- First unconditional rectangular bound for Theorem 1.1 (`thm:mainplus2`, $O(n^{2.22548})$):
`rectOmega ℂ 1 (5492 / 10000) 1 < 20729 / 10000`. -/
theorem rectOmega_mainplus2_left_lt :
    rectOmega ℂ 1 (5492 / 10000) 1 < 20729 / 10000 := by
  have hcw := rectRankOmega_le_cw1 (F := ℂ) (q := 7) (g₁ := 1) (g₂ := 4503 / 10000) (g₃ := 1)
    (t := 378 / 1000) (c₁ := 2 / 1000) (c₂ := 2 / 1000) (c₃ := 348933 / 5000000)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hXY : (701139 / 1000000 : ℝ) ≤
      ternEntropy (2248933 / 5000000) (2741067 / 5000000) (1 / 500) := by
    have h1 := log_le_of_exp16_neg (r := (2248933 / 5000000 : ℝ)) (b := (-1997 / 2500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h2 := log_le_of_exp16_neg (r := (2741067 / 5000000 : ℝ)) (b := (-6009 / 10000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h3 := log_le_of_exp16_neg (r := (1 / 500 : ℝ)) (b := (-12429 / 2000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h := ternEntropy_ge_of_log_le (by norm_num) (by norm_num) (by norm_num)
      (Or.inr h1) (Or.inr h2) (Or.inr h3)
    linarith
  have hZ : (701139 / 1000000 : ℝ) ≤
      ternEntropy (871067 / 5000000) (189 / 250) (348933 / 5000000) := by
    have h1 := log_le_of_exp16_neg (r := (871067 / 5000000 : ℝ)) (b := (-17473 / 10000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h2 := log_le_of_exp16_neg (r := (189 / 250 : ℝ)) (b := (-699 / 2500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h3 := log_le_of_exp16_neg (r := (348933 / 5000000 : ℝ)) (b := (-13311 / 5000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h := ternEntropy_ge_of_log_le (by norm_num) (by norm_num) (by norm_num)
      (Or.inr h1) (Or.inr h2) (Or.inr h3)
    linarith
  have hmin : (701139 / 1000000 : ℝ) ≤
      min (ternEntropy (378 / 1000 * 1 + 2 / 1000 + 348933 / 5000000)
            (378 / 1000 * 1 + 378 / 1000 * (4503 / 10000)) (2 / 1000))
        (min (ternEntropy (378 / 1000 * 1 + 2 / 1000 + 348933 / 5000000)
                (378 / 1000 * (4503 / 10000) + 378 / 1000 * 1) (2 / 1000))
             (ternEntropy (378 / 1000 * (4503 / 10000) + 2 / 1000 + 2 / 1000)
                (378 / 1000 * 1 + 378 / 1000 * 1) (348933 / 5000000))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · convert hXY using 2 <;> norm_num
    · convert hXY using 2 <;> norm_num
    · convert hZ using 2 <;> norm_num
  have hsub_lt : rectRankOmega ℂ 1 (4503 / 10000) 1 < (16679 / 8200 : ℝ) := by
    refine hcw.trans_lt ?_
    have hlog7 : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    have h9 : Real.log ((7 + 2 : ℕ) : ℝ) ≤ 54931 / 25000 := by simpa using log_nine_le
    have h7 : (19459 / 10000 : ℝ) ≤ Real.log ((7 : ℕ) : ℝ) := by simpa using log_seven_ge
    nlinarith
  have hmix : rectRankOmega ℂ 1 (549246 / 1000000) 1 < 20729 / 10000 := by
    have hadd := rectRankOmega_add_le (F := ℂ)
      (a₁ := 9 / 50) (a₂ := 9 / 50) (a₃ := 9 / 50)
      (b₁ := 41 / 50) (b₂ := 41 / 50 * (4503 / 10000)) (b₃ := 41 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsm1 := rectRankOmega_smul_le (F := ℂ) (s := 9 / 50) (γ₁ := 1) (γ₂ := 1) (γ₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsm2 := rectRankOmega_smul_le (F := ℂ) (s := 41 / 50) (γ₁ := 1) (γ₂ := 4503 / 10000)
      (γ₃ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h94 := rectRankOmega_one_one_one_le_nine_quarters (F := ℂ)
    have heq : rectRankOmega ℂ (9 / 50 + 41 / 50) (9 / 50 + 41 / 50 * (4503 / 10000))
        (9 / 50 + 41 / 50) = rectRankOmega ℂ 1 (549246 / 1000000) 1 := by
      congr 1 <;> norm_num
    rw [heq] at hadd
    simp only [mul_one] at hsm1 hsm2
    nlinarith
  exact (rectOmega_mono (K := ℂ) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) le_rfl).trans_lt
    ((rectOmega_le_rectRankOmega (by norm_num) (by norm_num) (by norm_num)).trans_lt hmix)

/-- Second unconditional rectangular bound for Theorem 1.1 (`thm:mainplus2`, $O(n^{2.22548})$):
`rectOmega ℂ (2254 / 10000) (3967 / 10000) (2254 / 10000) < 6762 / 10000`. -/
theorem rectOmega_mainplus2_right_lt :
    rectOmega ℂ (2254 / 10000) (3967 / 10000) (2254 / 10000) < 6762 / 10000 := by
  have hcw := rectRankOmega_le_cw1 (F := ℂ) (q := 9) (g₁ := 1) (g₂ := 443 / 100) (g₃ := 1)
    (t := 145 / 1000) (c₁ := 31 / 1000) (c₂ := 31 / 1000) (c₃ := 113 / 20000)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hXY : (604552 / 1000000 : ℝ) ≤
      ternEntropy (3633 / 20000) (15747 / 20000) (31 / 1000) := by
    have h1 := log_le_of_exp16_neg (r := (3633 / 20000 : ℝ)) (b := (-213 / 125 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h2 := log_le_of_exp16_neg (r := (15747 / 20000 : ℝ)) (b := (-119 / 500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h3 := log_le_of_exp16_neg (r := (31 / 1000 : ℝ)) (b := (-434 / 125 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h := ternEntropy_ge_of_log_le (by norm_num) (by norm_num) (by norm_num)
      (Or.inr h1) (Or.inr h2) (Or.inr h3)
    linarith
  have hZ : (604552 / 1000000 : ℝ) ≤
      ternEntropy (14087 / 20000) (29 / 100) (113 / 20000) := by
    have h1 := log_le_of_exp16_neg (r := (14087 / 20000 : ℝ)) (b := (-349 / 1000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h2 := log_le_of_exp16_neg (r := (29 / 100 : ℝ)) (b := (-309 / 250 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h3 := log_le_of_exp16_neg (r := (113 / 20000 : ℝ)) (b := (-207 / 40 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have h := ternEntropy_ge_of_log_le (by norm_num) (by norm_num) (by norm_num)
      (Or.inr h1) (Or.inr h2) (Or.inr h3)
    linarith
  have hmin : (604552 / 1000000 : ℝ) ≤
      min (ternEntropy (145 / 1000 * 1 + 31 / 1000 + 113 / 20000)
            (145 / 1000 * 1 + 145 / 1000 * (443 / 100)) (31 / 1000))
        (min (ternEntropy (145 / 1000 * 1 + 31 / 1000 + 113 / 20000)
                (145 / 1000 * (443 / 100) + 145 / 1000 * 1) (31 / 1000))
             (ternEntropy (145 / 1000 * (443 / 100) + 31 / 1000 + 31 / 1000)
                (145 / 1000 * 1 + 145 / 1000 * 1) (113 / 20000))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · convert hXY using 2 <;> norm_num
    · convert hXY using 2 <;> norm_num
    · convert hZ using 2 <;> norm_num
  have hsub_lt : rectRankOmega ℂ 1 (443 / 100) 1 < (5631 / 1000 : ℝ) := by
    refine hcw.trans_lt ?_
    have hlog9 : 0 < Real.log (9 : ℝ) := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    have h11 : Real.log ((9 + 2 : ℕ) : ℝ) ≤ 239791 / 100000 := by simpa using log_eleven_le
    have h9 : (219721 / 100000 : ℝ) ≤ Real.log ((9 : ℕ) : ℝ) := by simpa using log_nine_ge
    nlinarith
  have hmix : rectRankOmega ℂ (2254 / 10000) (3969 / 10000) (2254 / 10000) < 6762 / 10000 := by
    have hadd := rectRankOmega_add_le (F := ℂ)
      (a₁ := 1754 / 10000) (a₂ := 1754 / 10000) (a₃ := 1754 / 10000)
      (b₁ := 1 / 20) (b₂ := 1 / 20 * (443 / 100)) (b₃ := 1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsm1 := rectRankOmega_smul_le (F := ℂ) (s := 1754 / 10000) (γ₁ := 1) (γ₂ := 1) (γ₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsm2 := rectRankOmega_smul_le (F := ℂ) (s := 1 / 20) (γ₁ := 1) (γ₂ := 443 / 100)
      (γ₃ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h94 := rectRankOmega_one_one_one_le_nine_quarters (F := ℂ)
    have heq : rectRankOmega ℂ (1754 / 10000 + 1 / 20) (1754 / 10000 + 1 / 20 * (443 / 100))
        (1754 / 10000 + 1 / 20) = rectRankOmega ℂ (2254 / 10000) (3969 / 10000) (2254 / 10000) := by
      congr 1 <;> norm_num
    rw [heq] at hadd
    simp only [mul_one] at hsm1 hsm2
    nlinarith
  exact (rectOmega_mono (K := ℂ) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) le_rfl).trans_lt
    ((rectOmega_le_rectRankOmega (by norm_num) (by norm_num) (by norm_num)).trans_lt hmix)

end NumericalBounds

end Papers.arxiv_2511_04775
