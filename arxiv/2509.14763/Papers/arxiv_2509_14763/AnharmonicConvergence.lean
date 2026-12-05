module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.AnharmonicFiniteCheck

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Barrier Closure and Convergence for Section 3 (`arXiv:2509.14763`)

Combines the regime-by-regime Lyapunov gain estimates (`aoGain_Sk_r1`–`aoGain_Sk_r5`), the
one-step inductive barrier inequalities (`aoStep_hi_ge36`, `aoStep_lo_ge36`) for `n ≥ 36`, and the
finite interval certificate (`aoSeq_bounds_le35`) to prove global two-sided bounds and the exact
large-order ratio limit `p(n, 1) / aoTemplate n 1 → 1` as `n → ∞`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology Real

namespace Papers.arxiv_2509_14763

/-! ### Five-regime Lyapunov gain lower bounds for `n ≥ 36` -/

theorem aoGain_Sk_r1 {n k : ℕ} (hn : 36 ≤ n) (hk1 : 1 ≤ k) (hle2 : k ≤ 2) :
    16 ≤ (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
      aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  rw [aoGain_decomp]
  linarith [aoG1_Sk_ge_le2 (n := n) (k := k) (by omega) hk1 hle2,
    aoG2_Sk_ge_le2 (n := n) (k := k) hn hk1 hle2]

private lemma aoGain_Sk_r2_ge9 {n k : ℕ} (hn : 36 ≤ n) (hk9 : 9 ≤ k) (hkn : k ≤ n) :
    47 / 10 ≤ (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
      aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  rw [aoGain_decomp]
  have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk3 : 3 ≤ k := by omega
  have hk_ge9 : (9 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk9
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have hg1 := aoG1_Sk_ge_ge3 (n := n) (k := k) (by omega) hk3 (by omega)
  have hg2 := aoG2_Sk_ge_ge3 (n := n) (k := k) hn hk3 (by omega)
  set m := 2 * n - k
  set S := 3 * n - k
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcS_succ : (S : ℝ) = ((S - 1 : ℕ) : ℝ) + 1 := by
    have : S = (S - 1) + 1 := by omega
    exact_mod_cast this
  have hb1 : (S : ℝ) / ((S - 1 : ℕ) : ℝ) ≤ 72 / 71 := by
    rw [div_le_div_iff₀ hS1_pos (by norm_num), hcS_succ]
    have h71 : (71 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    linarith only [h71]
  have hpos_s : 0 ≤ 1 + 9 / (4 * (k : ℝ)) +
      ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) :=
    add_nonneg (by positivity) (div_nonneg (by positivity) (mul_nonneg (by linarith)
      (by linarith)))
  by_cases h2k : 2 * k ≤ n
  · have hg1_nn : 0 ≤ (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
        (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg (aoPow34_nonneg m) (by linarith)) (by linarith))
        (mul_nonneg (by positivity) (by linarith))
    have hb_br : (98 / 100 : ℝ) ≤
        3 - ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
          (1 + 9 / (4 * (k : ℝ)) +
            ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) := by
      have hb2 : 9 / (4 * (k : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hk_ge9]
      have hb3 : ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤ 36 / 49 := by
        rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
        have h1 : 7 * ((k : ℝ) + 1) ≤ 10 * ((k : ℝ) - 2) := by linarith only [hk_ge9]
        have h2k_r : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
        have h2 : 35 * (k : ℝ) ≤ 18 * ((n : ℝ) - 1) := by linarith only [h2k_r, hn_ge]
        have hm := mul_le_mul h1 h2 (by positivity) (by linarith)
        linarith only [hm]
      have hm := mul_le_mul hb1 (show 1 + 9 / (4 * (k : ℝ)) +
          ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
          1 + 1 / 4 + 36 / 49 by linarith only [hb2, hb3]) hpos_s (by norm_num)
      linarith only [hm]
    have hb_ms : (5 : ℝ) ≤ (m : ℝ) / Real.sqrt (S : ℝ) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hS_pos)]
      have hsq : (5 * Real.sqrt (S : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hS_pos.le]
        have hm2 : 3 * (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show 3 * n ≤ 2 * m by omega)
        have hS_le : (S : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (show S ≤ 3 * n by omega)
        nlinarith [hm2, hS_le, hn_ge]
      exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.cast_nonneg m) hsq
    have hm_g2 := mul_le_mul hb_ms hb_br (by norm_num) (by positivity)
    linarith only [hg1, hg2, hg1_nn, hm_g2]
  · have hm_p : (72 / 5 : ℝ) ≤ aoPow34 m := by
      rw [le_aoPow34_iff (by norm_num)]
      have h36 : (36 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      have hp3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 36) h36 3
      linarith only [hp3]
    by_cases h3k : 3 * k ≤ 2 * n
    · have hk19 : (19 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      have hg1_pos : (1 : ℝ) ≤ (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
          (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) :=
        le_trans (by norm_num) (aoG1_rat_helper (a := 72 / 5) (p1 := 1) (q1 := 10)
          (p2 := 14) (q2 := 17) hk3 (by omega) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hm_p
          (by exact_mod_cast (show 1 * (2 * (S - 1)) ≤ 10 * k by omega)) (by linarith only [hk19]))
      have hb_br : (1 : ℝ) ≤
          3 - ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
            (1 + 9 / (4 * (k : ℝ)) +
              ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) := by
        have hb2 : 9 / (4 * (k : ℝ)) ≤ 9 / 76 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hk19]
        have hb3 : ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤ 96 / 119 := by
          rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
          have h1 : 17 * ((k : ℝ) + 1) ≤ 20 * ((k : ℝ) - 2) := by linarith only [hk19]
          have h3k_r : 3 * (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h3k
          have h2 : 35 * (k : ℝ) ≤ 24 * ((n : ℝ) - 1) := by linarith only [h3k_r, hn_ge]
          have hm := mul_le_mul h1 h2 (by positivity) (by linarith)
          linarith only [hm]
        have hm := mul_le_mul hb1 (show 1 + 9 / (4 * (k : ℝ)) +
            ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
            1 + 9 / 76 + 96 / 119 by linarith only [hb2, hb3]) hpos_s (by norm_num)
        linarith only [hm]
      have hb_ms : (5 : ℝ) ≤ (m : ℝ) / Real.sqrt (S : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hS_pos)]
        have hsq : (5 * Real.sqrt (S : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hS_pos.le]
          have hm3 : 4 * (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show 4 * n ≤ 3 * m by omega)
          have hS5 : 2 * (S : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 2 * S ≤ 5 * n by omega)
          nlinarith [hm3, hS5, hn_ge]
        exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.cast_nonneg m) hsq
      have hm_g2 := mul_le_mul hb_ms hb_br (by norm_num) (by positivity)
      linarith only [hg1, hg2, hg1_pos, hm_g2]
    · have hk25 : (25 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      have hb_ms : (39 / 10 : ℝ) ≤ (m : ℝ) / Real.sqrt (S : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hS_pos)]
        have hsq : ((39 / 10 : ℝ) * Real.sqrt (S : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hS_pos.le]
          have hm_ge : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
          have hS7 : 3 * (S : ℝ) ≤ 7 * (n : ℝ) := by exact_mod_cast (show 3 * S ≤ 7 * n by omega)
          nlinarith [hm_ge, hS7, hn_ge]
        exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.cast_nonneg m) hsq
      have hb2 : 9 / (4 * (k : ℝ)) ≤ 9 / 100 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hk25]
      by_cases h4k : 4 * k ≤ 3 * n
      · have hg1_pos : (7 / 4 : ℝ) ≤ (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
            (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) :=
          le_trans (by norm_num) (aoG1_rat_helper (a := 72 / 5) (p1 := 1) (q1 := 7)
            (p2 := 20) (q2 := 23) hk3 (by omega) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) hm_p
            (by exact_mod_cast (show 1 * (2 * (S - 1)) ≤ 7 * k by omega)) (by linarith only [hk25]))
        have hb_br : (1 : ℝ) ≤
            3 - ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
              (1 + 9 / (4 * (k : ℝ)) +
                ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) := by
          have hb3 : ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
              702 / 805 := by
            rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
            have h1 : 23 * ((k : ℝ) + 1) ≤ 26 * ((k : ℝ) - 2) := by linarith only [hk25]
            have h4k_r : 4 * (k : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h4k
            have h2 : 35 * (k : ℝ) ≤ 27 * ((n : ℝ) - 1) := by linarith only [h4k_r, hn_ge]
            have hm := mul_le_mul h1 h2 (by positivity) (by linarith)
            linarith only [hm]
          have hm := mul_le_mul hb1 (show 1 + 9 / (4 * (k : ℝ)) +
              ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
              1 + 9 / 100 + 702 / 805 by linarith only [hb2, hb3]) hpos_s (by norm_num)
          linarith only [hm]
        have hm_g2 := mul_le_mul hb_ms hb_br (by norm_num) (by positivity)
        linarith only [hg1, hg2, hg1_pos, hm_g2]
      · have hk28 : (28 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        have hg1_pos : (21 / 10 : ℝ) ≤ (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
            (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) :=
          le_trans (by norm_num) (aoG1_rat_helper (a := 72 / 5) (p1 := 1) (q1 := 6)
            (p2 := 23) (q2 := 26) hk3 (by omega) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) hm_p
            (by exact_mod_cast (show 1 * (2 * (S - 1)) ≤ 6 * k by omega)) (by linarith only [hk28]))
        have hb_br : (7 / 10 : ℝ) ≤
            3 - ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
              (1 + 9 / (4 * (k : ℝ)) +
                ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) := by
          have hb3 : ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
              936 / 805 := by
            rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
            have h1 : 23 * ((k : ℝ) + 1) ≤ 26 * ((k : ℝ) - 2) := by linarith only [hk28]
            have h2 : 35 * (k : ℝ) ≤ 36 * ((n : ℝ) - 1) := by linarith only [hk_le_n, hn_ge]
            have hm := mul_le_mul h1 h2 (by positivity) (by linarith)
            linarith only [hm]
          have hm := mul_le_mul hb1 (show 1 + 9 / (4 * (k : ℝ)) +
              ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
              1 + 9 / 100 + 936 / 805 by linarith only [hb2, hb3]) hpos_s (by norm_num)
          linarith only [hm]
        have hm_g2 := mul_le_mul hb_ms hb_br (by norm_num) (by positivity)
        linarith only [hg1, hg2, hg1_pos, hm_g2]

theorem aoGain_Sk_r2 {n k : ℕ} (hn : 36 ≤ n) (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    47 / 10 ≤ (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
      aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  by_cases hk8 : k ≤ 8
  · rw [aoGain_decomp]
    have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
    have hk_le8 : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8
    have hg1 := aoG1_Sk_ge_ge3 (n := n) (k := k) (by omega) hk3 (by omega)
    have hg2 := aoG2_Sk_ge_ge3 (n := n) (k := k) hn hk3 (by omega)
    set m := 2 * n - k
    set S := 3 * n - k
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcS_succ : (S : ℝ) = ((S - 1 : ℕ) : ℝ) + 1 := by
      have : S = (S - 1) + 1 := by omega
      exact_mod_cast this
    have hb1 : (S : ℝ) / ((S - 1 : ℕ) : ℝ) ≤ 100 / 99 := by
      rw [div_le_div_iff₀ hS1_pos (by norm_num), hcS_succ]
      have h99 : (99 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      linarith only [h99]
    have hb3 : ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤ 12 / 35 := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
      have hq : (k : ℝ) * ((k : ℝ) + 1) ≤ 12 * ((k : ℝ) - 2) := by
        have : ((k : ℝ) - 3) * ((k : ℝ) - 8) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        nlinarith
      have hm := mul_le_mul hq (show (35 : ℝ) ≤ (n : ℝ) - 1 by linarith)
        (by linarith) (by linarith)
      linarith only [hm]
    by_cases hk4 : k ≤ 4
    · have hb_g1 : -1 ≤ (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
          (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) := by
        have hk_quad : -6 * ((k : ℝ) - 2) ≤ (k : ℝ) * ((k : ℝ) - 5) := by
          have : 0 ≤ ((k : ℝ) - 3) * ((k : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        have hm_le : aoPow34 m ≤ (1 / 3 : ℝ) * ((S - 1 : ℕ) : ℝ) := by
          rw [aoPow34_le_iff (by positivity), mul_pow]
          have hmS1 : (m : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have h99 : (99 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
          have hc1 : (m : ℝ) ^ 3 ≤ ((S - 1 : ℕ) : ℝ) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) hmS1 3
          have hc2 : (1 : ℝ) ≤ (1 / 3 : ℝ) ^ 4 * ((S - 1 : ℕ) : ℝ) := by linarith only [h99]
          have hm1 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
          linarith [show ((S - 1 : ℕ) : ℝ) ^ 3 * ((1 / 3 : ℝ) ^ 4 * ((S - 1 : ℕ) : ℝ)) =
            (1 / 3 : ℝ) ^ 4 * ((S - 1 : ℕ) ^ 4 : ℝ) by ring, mul_one ((m : ℝ) ^ 3)]
        rw [le_div_iff₀ (mul_pos (by positivity) (by linarith))]
        have hm := mul_le_mul_of_nonneg_left hk_quad (aoPow34_nonneg m)
        have hm2 := mul_le_mul_of_nonneg_right hm_le (show (0 : ℝ) ≤ 6 * ((k : ℝ) - 2) by linarith)
        linarith
      have hb_br : (22 / 25 : ℝ) ≤
          3 - ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
            (1 + 9 / (4 * (k : ℝ)) +
              ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) := by
        have hb2 : 9 / (4 * (k : ℝ)) ≤ 3 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hk_ge]
        have hpos_s : 0 ≤ 1 + 9 / (4 * (k : ℝ)) +
            ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) :=
          add_nonneg (by positivity) (div_nonneg (by positivity) (mul_nonneg (by linarith)
            (by linarith)))
        have hm := mul_le_mul hb1 (show 1 + 9 / (4 * (k : ℝ)) +
            ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
            1 + 3 / 4 + 12 / 35 by linarith only [hb2, hb3]) hpos_s (by norm_num)
        linarith only [hm]
      have hb_ms : (33 / 5 : ℝ) ≤ (m : ℝ) / Real.sqrt (S : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hS_pos)]
        have hsq : ((33 / 5 : ℝ) * Real.sqrt (S : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hS_pos.le]
          have hm_ge : 2 * (n : ℝ) - 4 ≤ (m : ℝ) := by
            have hc : ((2 * n - 4 : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            exact hc ▸ Nat.cast_le.mpr (show 2 * n - 4 ≤ m by omega)
          have hS_le : (S : ℝ) ≤ 3 * (n : ℝ) - 3 := by
            have hc : ((3 * n - 3 : ℕ) : ℝ) = 3 * (n : ℝ) - 3 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            exact (Nat.cast_le.mpr (show S ≤ 3 * n - 3 by omega)).trans_eq hc
          nlinarith [hm_ge, hS_le, hn_ge]
        exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.cast_nonneg m) hsq
      have hm_g2 := mul_le_mul hb_ms hb_br (by norm_num) (by positivity)
      linarith only [hg1, hg2, hb_g1, hm_g2]
    · have hk_ge5 : (5 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      have hg1_nn : 0 ≤ (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
          (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) :=
        div_nonneg (mul_nonneg (mul_nonneg (aoPow34_nonneg m) (by linarith)) (by linarith))
          (mul_nonneg (by positivity) (by linarith))
      have hb_br : (1 : ℝ) ≤
          3 - ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
            (1 + 9 / (4 * (k : ℝ)) +
              ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) := by
        have hb2 : 9 / (4 * (k : ℝ)) ≤ 9 / 20 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hk_ge5]
        have hpos_s : 0 ≤ 1 + 9 / (4 * (k : ℝ)) +
            ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) :=
          add_nonneg (by positivity) (div_nonneg (by positivity) (mul_nonneg (by linarith)
            (by linarith)))
        have hm := mul_le_mul hb1 (show 1 + 9 / (4 * (k : ℝ)) +
            ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
            1 + 9 / 20 + 12 / 35 by linarith only [hb2, hb3]) hpos_s (by norm_num)
        linarith only [hm]
      have hb_ms : (6 : ℝ) ≤ (m : ℝ) / Real.sqrt (S : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hS_pos)]
        have hsq : (6 * Real.sqrt (S : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hS_pos.le]
          have hm_ge : 2 * (n : ℝ) - 8 ≤ (m : ℝ) := by
            have hc : ((2 * n - 8 : ℕ) : ℝ) = 2 * (n : ℝ) - 8 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            exact hc ▸ Nat.cast_le.mpr (show 2 * n - 8 ≤ m by omega)
          have hS_le : (S : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (show S ≤ 3 * n by omega)
          nlinarith [hm_ge, hS_le, hn_ge]
        exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.cast_nonneg m) hsq
      have hm_g2 := mul_le_mul hb_ms hb_br (by norm_num) (by positivity)
      linarith only [hg1, hg2, hg1_nn, hm_g2]
  · exact aoGain_Sk_r2_ge9 hn (by omega) hkn

theorem aoGain_Sk_r3 {n k : ℕ} (hn : 36 ≤ n) (hkn : n + 1 ≤ k) (hk2 : k ≤ 2 * n - 5) :
    43 / 20 ≤ (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
      aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  rw [aoGain_decomp]
  have hg2 := aoG2_Sk_ge_ge_n (n := n) (k := k) hn hkn (by omega)
  have hg1 := aoG1_Sk_ge_ge3 (n := n) (k := k) (by omega) (by omega) (by omega)
  set m := 2 * n - k
  set S := 3 * n - k
  by_cases hm12 : m ≤ 12
  · simp only [show ¬(13 ≤ m) by omega, ↓reduceIte] at hg2
    suffices h : (43 / 20 : ℝ) + 1 / 3 ≤ (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
        (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) by linarith only [hg1, hg2, h]
    by_cases hm6 : m ≤ 6
    · refine le_trans (by norm_num) (aoG1_rat_helper (a := 10 / 3) (p1 := 33) (q1 := 41)
        (p2 := 61) (q2 := 64) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_ ?_ ?_)
      · rw [le_aoPow34_iff (by norm_num)]
        have : (5 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) this 3]
      · exact_mod_cast (show 33 * (2 * (S - 1)) ≤ 41 * k by omega)
      · have : (66 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
    · refine le_trans (by norm_num) (aoG1_rat_helper (a := 21 / 5) (p1 := 30) (q1 := 47)
        (p2 := 55) (q2 := 58) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_ ?_ ?_)
      · rw [le_aoPow34_iff (by norm_num)]
        have : (7 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) this 3]
      · exact_mod_cast (show 30 * (2 * (S - 1)) ≤ 47 * k by omega)
      · have : (60 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
  · simp only [show 13 ≤ m by omega, ↓reduceIte] at hg2
    suffices h : (43 / 20 : ℝ) ≤ (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
        (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) by linarith only [hg1, hg2, h]
    by_cases hm20 : m ≤ 20
    · refine le_trans (by norm_num) (aoG1_rat_helper (a := 27 / 4) (p1 := 26) (q1 := 55)
        (p2 := 47) (q2 := 50) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_ ?_ ?_)
      · rw [le_aoPow34_iff (by norm_num)]
        have : (13 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13) this 3]
      · exact_mod_cast (show 26 * (2 * (S - 1)) ≤ 55 * k by omega)
      · have : (52 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
    · refine le_trans (by norm_num) (aoG1_rat_helper (a := 39 / 4) (p1 := 1) (q1 := 4)
        (p2 := 32) (q2 := 35) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_ ?_ ?_)
      · rw [le_aoPow34_iff (by norm_num)]
        have : (21 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21) this 3]
      · exact_mod_cast (show 1 * (2 * (S - 1)) ≤ 4 * k by omega)
      · have : (37 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith

theorem aoGain_Sk_r4 {n k : ℕ} (hn : 36 ≤ n) (hkt : 2 * n - 4 ≤ k) (hk2 : k ≤ 2 * n - 2) :
    99 / 100 ≤ (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
      aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  rw [aoGain_decomp]
  have hg2 := aoG2_Sk_ge_ge_n (n := n) (k := k) hn (by omega) (by omega)
  simp only [show ¬(13 ≤ 2 * n - k) by omega, ↓reduceIte] at hg2
  have hg1 := aoG1_Sk_ge_ge3 (n := n) (k := k) (by omega) (by omega) (by omega)
  suffices h : (99 / 100 : ℝ) + 1 / 3 ≤ (aoPow34 (2 * n - k) * (k : ℝ) * ((k : ℝ) - 5)) /
      (2 * ((3 * n - k - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) by linarith only [hg1, hg2, h]
  refine le_trans (by norm_num) (aoG1_rat_helper (a := 8 / 5) (p1 := 34) (q1 := 39)
    (p2 := 21) (q2 := 22) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_)
  · rw [le_aoPow34_iff (by norm_num)]
    have : (2 : ℝ) ≤ ((2 * n - k : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 3]
  · exact_mod_cast (show 34 * (2 * (3 * n - k - 1)) ≤ 39 * k by omega)
  · have : (68 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith

theorem aoGain_Sk_r5 {n : ℕ} (hn : 36 ≤ n) :
    8 / 3 ≤ (aoError n (2 * n - 1) - aoWeight₁ n (2 * n - 1) * aoError n (2 * n) -
      aoWeight₂ n (2 * n - 1) * aoError (n - 1) (2 * n - 3)) *
        ((3 * n - (2 * n - 1) : ℕ) : ℝ) * ((2 * n - 1 : ℕ) : ℝ) := by
  have hd := aoGain_decomp n (2 * n - 1)
  rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 - 2 = 2 * n - 3 by omega] at hd
  rw [hd]
  have hg2 := aoG2_Sk_ge_ge_n (n := n) (k := 2 * n - 1) hn (by omega) le_rfl
  simp only [show ¬(13 ≤ 2 * n - (2 * n - 1)) by omega, ↓reduceIte,
    show 2 * n - 1 + 1 = 2 * n by omega,
    show 2 * n - 1 - 2 = 2 * n - 3 by omega] at hg2
  have hg1 := aoG1_Sk_ge_top1 hn
  rw [show 3 * n - (2 * n - 1) = n + 1 by omega] at hg2 ⊢
  linarith only [hg1, hg2]

/-! ### Exported one-step inductive closure bounds for `n ≥ 36` -/

theorem aoStep_hi_ge36 {n k : ℕ} (hn : 36 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    aoWeight₁ n k * (1 + (1 / 4 : ℝ) * aoError n (k + 1)) +
        aoWeight₂ n k * (1 + (1 / 4 : ℝ) * aoError (n - 1) (k - 2)) ≤
      1 + (1 / 4 : ℝ) * aoError n k := by
  have hS_pos0 : (0 : ℝ) < ((3 * n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < ((3 * n - k : ℕ) : ℝ) * (k : ℝ) :=
    mul_pos hS_pos0 (Nat.cast_pos.mpr hk1)
  suffices hmul :
      (aoWeight₁ n k + aoWeight₂ n k - 1) * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤
        (1 / 4 : ℝ) * ((aoError n k - aoWeight₁ n k * aoError n (k + 1) -
          aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ)) by
    have h1 : aoWeight₁ n k + aoWeight₂ n k - 1 ≤
        (1 / 4 : ℝ) * (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
          aoWeight₂ n k * aoError (n - 1) (k - 2)) :=
      le_of_mul_le_mul_right (by linarith [hmul, show (1 / 4 : ℝ) *
          ((aoError n k - aoWeight₁ n k * aoError n (k + 1) -
            aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ)) =
        ((1 / 4 : ℝ) * (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
          aoWeight₂ n k * aoError (n - 1) (k - 2))) * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) by ring])
        hS_pos
    linarith
  by_cases hle2 : k ≤ 2
  · have hle0 : aoWeight₁ n k + aoWeight₂ n k - 1 ≤ 0 := by
      rw [aoWeight₂_of_lt (by omega), add_zero, aoWeight₁_eq (by omega) hk1 hk2]
      have : 3 * (2 * n - k) ≤ 2 * (3 * n - k) := by omega
      have hc : 3 * ((2 * n - k : ℕ) : ℝ) ≤ 2 * ((3 * n - k : ℕ) : ℝ) := by exact_mod_cast this
      rw [sub_nonpos, div_le_one (mul_pos zero_lt_two hS_pos0)]
      exact hc
    have hlhs : (aoWeight₁ n k + aoWeight₂ n k - 1) * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle0 hS_pos.le
    have hg := aoGain_Sk_r1 hn hk1 hle2
    linarith only [hlhs, hg]
  · by_cases hkn : k ≤ n
    · have hw := (le_div_iff₀ hS_pos).mp
        (aoWeight_sum_sub_one_le_pos (n := n) (k := k) (by omega) hk1 hk2)
      have hg := aoGain_Sk_r2 hn (by omega) hkn
      linarith only [hw, hg]
    · by_cases hkt5 : k ≤ 2 * n - 5
      · have hw := (le_div_iff₀ hS_pos).mp
          (aoWeight_sum_sub_one_le_ge_n (n := n) (k := k) (by omega) (by omega) hk2)
        have hg := aoGain_Sk_r3 hn (by omega) hkt5
        linarith only [hw, hg]
      · by_cases hkt2 : k ≤ 2 * n - 2
        · have hw := (le_div_iff₀ hS_pos).mp
            (aoWeight_sum_sub_one_le_near_top (n := n) (k := k) hn (by omega) hk2)
          have hg := aoGain_Sk_r4 hn (by omega) hkt2
          linarith only [hw, hg]
        · have hkeq : k = 2 * n - 1 := by omega
          subst hkeq
          have hw := (le_div_iff₀ hS_pos).mp
            (aoWeight_sum_sub_one_le_near_top (n := n) (k := 2 * n - 1) hn (by omega) le_rfl)
          have hg := aoGain_Sk_r5 hn
          rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 - 2 = 2 * n - 3 by omega]
          linarith only [hw, hg]

theorem aoStep_lo_ge36 {n k : ℕ} (hn : 36 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    1 - (2 / 5 : ℝ) * aoError n k ≤
      aoWeight₁ n k * (1 - (2 / 5 : ℝ) * aoError n (k + 1)) +
        aoWeight₂ n k * (1 - (2 / 5 : ℝ) * aoError (n - 1) (k - 2)) -
        ((3 / 8 : ℝ) * (13 / 8 : ℝ) * (aoTemplate (n - 1) k / ((k : ℝ) * aoTemplate n k)) +
          (if k ≤ 2 then (13 / 8 : ℝ) * (9 / 8 : ℝ) / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) else 0) +
          (2 * (13 / 8 : ℝ) ^ 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * (k : ℝ))) := by
  have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hS_pos0 : (0 : ℝ) < ((3 * n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hS_pos : (0 : ℝ) < ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := mul_pos hS_pos0 hk_pos
  set L :=
    (3 / 8 : ℝ) * (13 / 8 : ℝ) * (aoTemplate (n - 1) k / ((k : ℝ) * aoTemplate n k)) +
      (if k ≤ 2 then (13 / 8 : ℝ) * (9 / 8 : ℝ) / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) else 0) +
      (2 * (13 / 8 : ℝ) ^ 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * (k : ℝ))
  suffices hmul :
      ((1 - aoWeight₁ n k - aoWeight₂ n k) + L) * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤
        (2 / 5 : ℝ) * ((aoError n k - aoWeight₁ n k * aoError n (k + 1) -
          aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ)) by
    have h1 : (1 - aoWeight₁ n k - aoWeight₂ n k) + L ≤
        (2 / 5 : ℝ) * (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
          aoWeight₂ n k * aoError (n - 1) (k - 2)) :=
      le_of_mul_le_mul_right (by linarith [hmul, show (2 / 5 : ℝ) *
          ((aoError n k - aoWeight₁ n k * aoError n (k + 1) -
            aoWeight₂ n k * aoError (n - 1) (k - 2)) * ((3 * n - k : ℕ) : ℝ) * (k : ℝ)) =
        ((2 / 5 : ℝ) * (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
          aoWeight₂ n k * aoError (n - 1) (k - 2))) * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) by ring])
        hS_pos
    linarith
  have hw_neg := one_sub_aoWeight_sum_le (n := n) (k := k) (by omega) hk1 hk2
  have hi1_eq :
      (aoTemplate (n - 1) k / ((k : ℝ) * aoTemplate n k)) * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) =
        (aoTemplate (n - 1) k / aoTemplate n k) * ((3 * n - k : ℕ) : ℝ) := by
    field_simp [hk_pos.ne']
  have hmid_eq :
      ((2 * (13 / 8 : ℝ) ^ 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * (k : ℝ))) *
          (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) =
        (2 * (13 / 8 : ℝ) ^ 2) * (((3 * n - k : ℕ) : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
    field_simp [hk_pos.ne']
  have hmid_all : ((3 * n - k : ℕ) : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ 54 / 595 := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
    have hS3n : ((3 * n - k : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      exact_mod_cast (show 3 * n - k ≤ 3 * n by omega)
    nlinarith [hS3n, hn_ge]
  by_cases hle2 : k ≤ 2
  · have hw1 : (1 - aoWeight₁ n k - aoWeight₂ n k) * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤ 2 := by
      simp only [hle2, ↓reduceIte] at hw_neg
      exact (le_div_iff₀ hS_pos).mp hw_neg
    have hi1 : (aoTemplate (n - 1) k / aoTemplate n k) * ((3 * n - k : ℕ) : ℝ) ≤ 9 / 4 :=
      (le_div_iff₀ hS_pos0).mp (aoTemplate_prev_div_le (n := n) (k := k) (by omega) hk1)
    have hL_le : L * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤
        (3 / 8 : ℝ) * (13 / 8 : ℝ) * (9 / 4) + (13 / 8 : ℝ) * (9 / 8 : ℝ) +
          (2 * (13 / 8 : ℝ) ^ 2) * (54 / 595) := by
      dsimp [L]; simp only [hle2, ↓reduceIte]
      rw [add_mul, add_mul, mul_assoc ((3 / 8 : ℝ) * (13 / 8 : ℝ)), hi1_eq,
        div_mul_cancel₀ _ hS_pos.ne', hmid_eq]
      linarith only [hi1, hmid_all]
    have hg := aoGain_Sk_r1 hn hk1 hle2
    rw [add_mul]
    linarith only [hw1, hL_le, hg]
  · have hw1 : (1 - aoWeight₁ n k - aoWeight₂ n k) * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤ 0 := by
      simp only [hle2, ↓reduceIte] at hw_neg
      exact mul_nonpos_of_nonpos_of_nonneg hw_neg hS_pos.le
    by_cases hkn : k ≤ n
    · have hi1 : (aoTemplate (n - 1) k / aoTemplate n k) * ((3 * n - k : ℕ) : ℝ) ≤ 9 / 4 :=
        (le_div_iff₀ hS_pos0).mp (aoTemplate_prev_div_le (n := n) (k := k) (by omega) hk1)
      have hL_le : L * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤
          (3 / 8 : ℝ) * (13 / 8 : ℝ) * (9 / 4) + (2 * (13 / 8 : ℝ) ^ 2) * (54 / 595) := by
        dsimp [L]; simp only [hle2, ↓reduceIte, add_zero]
        rw [add_mul, mul_assoc ((3 / 8 : ℝ) * (13 / 8 : ℝ)), hi1_eq, hmid_eq]
        linarith only [hi1, hmid_all]
      have hg := aoGain_Sk_r2 hn (by omega) hkn
      rw [add_mul]
      linarith only [hw1, hL_le, hg]
    · by_cases hkt5 : k ≤ 2 * n - 5
      · have hi1 : (aoTemplate (n - 1) k / aoTemplate n k) * ((3 * n - k : ℕ) : ℝ) ≤ 9 / 16 :=
          (le_div_iff₀ hS_pos0).mp
            (aoTemplate_prev_div_le_ge_n (n := n) (k := k) (by omega) (by omega))
        have hmid_gen : ((3 * n - k : ℕ) : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ 36 / 595 := by
          rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
          have hS2n : ((3 * n - k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            exact_mod_cast (show 3 * n - k ≤ 2 * n by omega)
          nlinarith [hS2n, hn_ge]
        have hL_le : L * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤
            (3 / 8 : ℝ) * (13 / 8 : ℝ) * (9 / 16) + (2 * (13 / 8 : ℝ) ^ 2) * (36 / 595) := by
          dsimp [L]; simp only [hle2, ↓reduceIte, add_zero]
          rw [add_mul, mul_assoc ((3 / 8 : ℝ) * (13 / 8 : ℝ)), hi1_eq, hmid_eq]
          linarith only [hi1, hmid_gen]
        have hg := aoGain_Sk_r3 hn (by omega) hkt5
        rw [add_mul]
        linarith only [hw1, hL_le, hg]
      · have hmid_top : ((3 * n - k : ℕ) : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ 4 / 119 := by
          rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
          have hSn4 : ((3 * n - k : ℕ) : ℝ) ≤ (n : ℝ) + 4 := by
            exact_mod_cast (show 3 * n - k ≤ n + 4 by omega)
          nlinarith [hSn4, hn_ge]
        by_cases hkt2 : k ≤ 2 * n - 2
        · have hi1 : (aoTemplate (n - 1) k / aoTemplate n k) * ((3 * n - k : ℕ) : ℝ) ≤ 1 / 16 :=
            (le_div_iff₀ hS_pos0).mp
              (aoTemplate_prev_div_le_near_top (n := n) (k := k) (by omega) (by omega))
          have hL_le : L * (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) ≤
              (3 / 8 : ℝ) * (13 / 8 : ℝ) * (1 / 16) + (2 * (13 / 8 : ℝ) ^ 2) * (4 / 119) := by
            dsimp [L]; simp only [hle2, ↓reduceIte, add_zero]
            rw [add_mul, mul_assoc ((3 / 8 : ℝ) * (13 / 8 : ℝ)), hi1_eq, hmid_eq]
            linarith only [hi1, hmid_top]
          have hg := aoGain_Sk_r4 hn (by omega) hkt2
          rw [add_mul]
          linarith only [hw1, hL_le, hg]
        · have hkeq : k = 2 * n - 1 := by omega
          subst hkeq
          have hi1_0 : aoTemplate (n - 1) (2 * n - 1) = 0 := aoTemplate_of_gt (by omega)
          have hL_le : L * (((3 * n - (2 * n - 1) : ℕ) : ℝ) * ((2 * n - 1 : ℕ) : ℝ)) ≤
              (2 * (13 / 8 : ℝ) ^ 2) * (4 / 119) := by
            dsimp [L]; simp only [hle2, ↓reduceIte, add_zero, hi1_0, zero_div, mul_zero, zero_add]
            rw [hmid_eq]
            linarith only [hmid_top]
          have hg := aoGain_Sk_r5 hn
          rw [add_mul, show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 - 2 = 2 * n - 3 by omega]
          linarith only [hw1, hL_le, hg]

/-! ### Nonlinear convolution majorant and global two-sided convergence -/

private lemma aoTemplate_one_le_mul_two {n : ℕ} (hn : 2 ≤ n) :
    aoTemplate n 1 ≤ (20 / 3 : ℝ) * aoTemplate n 2 := by
  have hw := aoWeight₁_eq (n := n) (k := 1) (by omega) le_rfl (by omega)
  rw [aoWeight₁_def] at hw
  have htn1_pos : 0 < aoTemplate n 1 := aoTemplate_pos (by omega) le_rfl (by omega)
  have hS_pos : (0 : ℝ) < ((3 * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw' : (6 * aoTemplate n 2) / aoTemplate n 1 =
      (3 * ((2 * n - 1 : ℕ) : ℝ)) / (2 * ((3 * n - 1 : ℕ) : ℝ)) := by
    rw [← hw]; push_cast; field_simp [htn1_pos.ne']; ring
  have hge : (9 / 10 : ℝ) ≤ (3 * ((2 * n - 1 : ℕ) : ℝ)) / (2 * ((3 * n - 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (mul_pos zero_lt_two hS_pos)]
    have hnat : 18 * (3 * n - 1) ≤ 30 * (2 * n - 1) := by omega
    have hnat_r : (18 : ℝ) * ((3 * n - 1 : ℕ) : ℝ) ≤ 30 * ((2 * n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [← hw'] at hge
  have hmul := (le_div_iff₀ htn1_pos).mp hge
  linarith

private lemma aoConv_bound_ge36 {p : ℕ → ℕ → ℝ}
    (htop : ∀ {n : ℕ}, 1 ≤ n → p n (2 * n) = 1 / ((16 : ℝ) ^ n * (n.factorial : ℝ)))
    (hgt : ∀ {n k : ℕ}, 2 * n < k → p n k = 0)
    (hp11 : p 1 1 = 3 / 8)
    {n k : ℕ} (hn : 36 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1)
    (hnn : ∀ r j, 1 ≤ r → r < n → 1 ≤ j → 0 ≤ p r j)
    (hmaj : ∀ r j, 1 ≤ r → r < n → 1 ≤ j → p r j ≤ (13 / 8 : ℝ) * aoTemplate r j) :
    (∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k) / ((k : ℝ) * aoTemplate n k) ≤
      (3 / 8 : ℝ) * (13 / 8 : ℝ) * (aoTemplate (n - 1) k / ((k : ℝ) * aoTemplate n k)) +
        (if k ≤ 2 then (13 / 8 : ℝ) * (9 / 8 : ℝ) / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) else 0) +
        (2 * (13 / 8 : ℝ) ^ 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have htn_pos : 0 < aoTemplate n k := aoTemplate_pos (by omega) hk1 (by omega)
  have hden_pos : 0 < (k : ℝ) * aoTemplate n k := mul_pos hk_pos htn_pos
  have hIcc : Finset.Icc 1 (n - 1) = insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    show n - (n - 1) = 1 by omega]
  have ht1 : (p 1 1 * p (n - 1) k) / ((k : ℝ) * aoTemplate n k) ≤
      (3 / 8 : ℝ) * (13 / 8 : ℝ) * (aoTemplate (n - 1) k / ((k : ℝ) * aoTemplate n k)) := by
    rw [hp11]
    have hm := mul_le_mul_of_nonneg_left (hmaj (n - 1) k (by omega) (by omega) hk1)
      (by norm_num : (0 : ℝ) ≤ 3 / 8)
    exact (div_le_div_of_nonneg_right hm hden_pos.le).trans_eq (by ring)
  have htn1 : (p (n - 1) 1 * p 1 k) / ((k : ℝ) * aoTemplate n k) ≤
      if k ≤ 2 then (13 / 8 : ℝ) * (9 / 8 : ℝ) / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) else 0 := by
    split_ifs with hle2
    · have hp_n1 := hmaj (n - 1) 1 (by omega) (by omega) le_rfl
      have hprev := aoTemplate_prev_div_le (n := n) (k := 1) (by omega) le_rfl
      have htn1_pos : 0 < aoTemplate n 1 := aoTemplate_pos (by omega) le_rfl (by omega)
      have hprev_mul : aoTemplate (n - 1) 1 ≤
          ((9 / 4 : ℝ) / ((3 * n - 1 : ℕ) : ℝ)) * aoTemplate n 1 :=
        (div_le_iff₀ htn1_pos).mp hprev
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · rw [hp11, Nat.cast_one, one_mul, mul_one]
        have hm1 : p (n - 1) 1 * (3 / 8 : ℝ) ≤
            (13 / 8 : ℝ) * ((9 / 4 : ℝ) / ((3 * n - 1 : ℕ) : ℝ)) * aoTemplate n 1 * (3 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hp_n1.trans (by
              have h := mul_le_mul_of_nonneg_left hprev_mul (by norm_num : (0 : ℝ) ≤ 13 / 8)
              linarith))
            (by norm_num)
        refine (div_le_div_of_nonneg_right hm1 htn1_pos.le).trans ?_
        have hsimpl : ((13 / 8 : ℝ) * ((9 / 4 : ℝ) / ((3 * n - 1 : ℕ) : ℝ)) * aoTemplate n 1 *
            (3 / 8 : ℝ)) / aoTemplate n 1 =
            (13 / 8 : ℝ) * (27 / 32 : ℝ) / ((3 * n - 1 : ℕ) : ℝ) := by
          field_simp [htn1_pos.ne']
          ring
        rw [hsimpl]
        exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
      · have hp12 : p 1 2 = 1 / 16 := by
          have h := htop (le_rfl : 1 ≤ 1)
          norm_num at h
          exact h
        rw [hp12]
        have hS_le : (1 : ℝ) / ((3 * n - 1 : ℕ) : ℝ) ≤ 1 / ((3 * n - 2 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
        have hprev2 : ((9 / 4 : ℝ) / ((3 * n - 1 : ℕ) : ℝ)) * aoTemplate n 1 ≤
            ((9 / 4 : ℝ) / ((3 * n - 2 : ℕ) : ℝ)) * ((20 / 3 : ℝ) * aoTemplate n 2) := by
          have h1 : (9 / 4 : ℝ) / ((3 * n - 1 : ℕ) : ℝ) ≤ (9 / 4 : ℝ) / ((3 * n - 2 : ℕ) : ℝ) := by
            rw [div_eq_mul_one_div, div_eq_mul_one_div (9 / 4 : ℝ)]
            exact mul_le_mul_of_nonneg_left hS_le (by norm_num)
          exact mul_le_mul h1 (aoTemplate_one_le_mul_two (by omega)) htn1_pos.le (by positivity)
        have htn2_pos : 0 < aoTemplate n 2 := aoTemplate_pos (by omega) (by omega) (by omega)
        have hm1 : p (n - 1) 1 * (1 / 16 : ℝ) ≤
            (13 / 8 : ℝ) * (((9 / 4 : ℝ) / ((3 * n - 2 : ℕ) : ℝ)) *
              ((20 / 3 : ℝ) * aoTemplate n 2)) * (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hp_n1.trans (mul_le_mul_of_nonneg_left (hprev_mul.trans hprev2) (by norm_num)))
            (by norm_num)
        have hden2 : (0 : ℝ) < ((2 : ℕ) : ℝ) * aoTemplate n 2 := by positivity
        refine (div_le_div_of_nonneg_right hm1 hden2.le).trans ?_
        have hS2_ne : ((3 * n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsimpl : ((13 / 8 : ℝ) * (((9 / 4 : ℝ) / ((3 * n - 2 : ℕ) : ℝ)) *
            ((20 / 3 : ℝ) * aoTemplate n 2)) * (1 / 16 : ℝ)) / (((2 : ℕ) : ℝ) * aoTemplate n 2) =
            (13 / 8 : ℝ) * (15 / 16 : ℝ) / (((3 * n - 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) := by
          push_cast
          field_simp [htn2_pos.ne', hS2_ne]
          norm_num
        rw [hsimpl]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · rw [hgt (by omega : 2 * 1 < k), mul_zero, zero_div]
  have ht_mid :
      (∑ i ∈ Finset.Icc 2 (n - 2), p i 1 * p (n - i) k) / ((k : ℝ) * aoTemplate n k) ≤
        (2 * (13 / 8 : ℝ) ^ 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * (k : ℝ)) := by
    have hsum_le :
        ∑ i ∈ Finset.Icc 2 (n - 2), p i 1 * p (n - i) k ≤
          (13 / 8 : ℝ) ^ 2 * ∑ i ∈ Finset.Icc 2 (n - 2), aoTemplate i 1 * aoTemplate (n - i) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have h1 := hmaj i 1 (by omega) (by omega) le_rfl
      have h2 := hmaj (n - i) k (by omega) (by omega) hk1
      have hnn2 := hnn (n - i) k (by omega) (by omega) hk1
      have hm := mul_le_mul h1 h2 hnn2 (mul_nonneg (by norm_num) (aoTemplate_nonneg _ _))
      linarith [show ((13 / 8 : ℝ) * aoTemplate i 1) * ((13 / 8 : ℝ) * aoTemplate (n - i) k) =
        (13 / 8 : ℝ) ^ 2 * (aoTemplate i 1 * aoTemplate (n - i) k) by ring]
    have hdiv := (div_le_div_of_nonneg_right hsum_le hden_pos.le).trans_eq
      (mul_div_assoc ((13 / 8 : ℝ) ^ 2) _ _)
    refine hdiv.trans ?_
    have hc := mul_le_mul_of_nonneg_left (aoConv_interior_le (by omega) hk1 hk2)
      (by norm_num : (0 : ℝ) ≤ (13 / 8 : ℝ) ^ 2)
    exact hc.trans_eq (by ring)
  rw [add_div, add_div]
  linarith only [ht1, htn1, ht_mid]

/-- Global two-sided bounds on any positive-normalized Bender–Wu sequence `p(n, k)` for all
`n ≥ 1` and `1 ≤ k ≤ 2n`, combining the finite certificate (`1 ≤ n ≤ 35`) and the one-pass
inductive Lyapunov barrier (`n ≥ 36`). -/
theorem aoSeq_two_sided_bounds {p : ℕ → ℕ → ℝ}
    (htop : ∀ {n : ℕ}, 1 ≤ n → p n (2 * n) = 1 / ((16 : ℝ) ^ n * (n.factorial : ℝ)))
    (hgt : ∀ {n k : ℕ}, 2 * n < k → p n k = 0)
    (hp11 : p 1 1 = 3 / 8)
    (hrec : ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ 2 * n - 1 →
      2 * (k : ℝ) * p n k =
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * p n (k + 1) +
          (if 3 ≤ k then (1 / 4 : ℝ) * p (n - 1) (k - 2) else 0) -
          2 * ∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k)
    {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    (0 ≤ p n k ∧ p n k ≤ (13 / 8 : ℝ) * aoTemplate n k) ∧
      (35 ≤ n →
        (1 - (2 / 5 : ℝ) * aoError n k) * aoTemplate n k ≤ p n k ∧
          p n k ≤ (1 + (1 / 4 : ℝ) * aoError n k) * aoTemplate n k) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hn35 : n ≤ 35
    · exact aoSeq_bounds_le35 htop hgt hp11 hrec hn1 hn35 hk1 hk2
    · have hn36 : 36 ≤ n := by omega
      suffices hbar :
          (1 - (2 / 5 : ℝ) * aoError n k) * aoTemplate n k ≤ p n k ∧
            p n k ≤ (1 + (1 / 4 : ℝ) * aoError n k) * aoTemplate n k by
        have herr_le : aoError n k ≤ 5 / 2 := aoError_le_of_ge36 hn36
        have htn_nn : 0 ≤ aoTemplate n k := aoTemplate_nonneg n k
        refine ⟨⟨?_, ?_⟩, fun _ ↦ hbar⟩
        · exact (mul_nonneg (by linarith) htn_nn).trans hbar.1
        · exact hbar.2.trans (mul_le_mul_of_nonneg_right (by linarith) htn_nn)
      have hnn_prev : ∀ r j, 1 ≤ r → r < n → 1 ≤ j → 0 ≤ p r j := by
        intro r j hr1 hrn hj1
        by_cases hj2 : j ≤ 2 * r
        · exact (ih r hrn hr1 hj1 hj2).1.1
        · rw [hgt (by omega)]
      have hmaj_prev : ∀ r j, 1 ≤ r → r < n → 1 ≤ j → p r j ≤ (13 / 8 : ℝ) * aoTemplate r j := by
        intro r j hr1 hrn hj1
        by_cases hj2 : j ≤ 2 * r
        · exact (ih r hrn hr1 hj1 hj2).1.2
        · rw [hgt (by omega), aoTemplate_of_gt (by omega), mul_zero]
      suffices hstep : ∀ d : ℕ, d ≤ 2 * n - 1 →
          (1 - (2 / 5 : ℝ) * aoError n (2 * n - d)) * aoTemplate n (2 * n - d) ≤
              p n (2 * n - d) ∧
            p n (2 * n - d) ≤
              (1 + (1 / 4 : ℝ) * aoError n (2 * n - d)) * aoTemplate n (2 * n - d) by
        have h := hstep (2 * n - k) (by omega)
        rwa [show 2 * n - (2 * n - k) = k by omega] at h
      intro d hd
      induction d with
      | zero =>
        simp only [Nat.sub_zero, aoError_top, mul_zero, sub_zero, add_zero, one_mul,
          htop (by omega : 1 ≤ n), aoTemplate_top (by omega : 1 ≤ n)]
        exact ⟨le_rfl, le_rfl⟩
      | succ d ihd =>
        set j := 2 * n - (d + 1)
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ 2 * n - 1 := by omega
        have hj_succ : 2 * n - d = j + 1 := by omega
        have hih_j1 := ihd (by omega)
        rw [hj_succ] at hih_j1
        have hrec_j := hrec (n := n) (k := j) (by omega) hj1 hj2
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have htn_pos : 0 < aoTemplate n j := aoTemplate_pos (by omega) hj1 (by omega)
        have h2j_pos : 0 < 2 * (j : ℝ) * aoTemplate n j := by positivity
        have hp_div :
            p n j / aoTemplate n j =
              (((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) * p n (j + 1)) /
                  (2 * (j : ℝ) * aoTemplate n j) +
                (if 3 ≤ j then (1 / 4 : ℝ) * p (n - 1) (j - 2) else 0) /
                  (2 * (j : ℝ) * aoTemplate n j) -
                (∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) j) /
                  ((j : ℝ) * aoTemplate n j) := by
          have h1 : p n j / aoTemplate n j = (2 * (j : ℝ) * p n j) /
              (2 * (j : ℝ) * aoTemplate n j) := by
            field_simp [hj_pos.ne', htn_pos.ne']
          rw [h1, hrec_j, sub_div, add_div]
          congr 1
          field_simp [hj_pos.ne', htn_pos.ne']
        have hw1_hi :
            (((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) * p n (j + 1)) /
                (2 * (j : ℝ) * aoTemplate n j) ≤
              aoWeight₁ n j * (1 + (1 / 4 : ℝ) * aoError n (j + 1)) := by
          have hm := mul_le_mul_of_nonneg_left hih_j1.2
            (by positivity : (0 : ℝ) ≤ (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1))
          refine (div_le_div_of_nonneg_right hm h2j_pos.le).trans_eq ?_
          rw [aoWeight₁_def]
          field_simp [hj_pos.ne', htn_pos.ne']
        have hw1_lo :
            aoWeight₁ n j * (1 - (2 / 5 : ℝ) * aoError n (j + 1)) ≤
              (((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) * p n (j + 1)) /
                (2 * (j : ℝ) * aoTemplate n j) := by
          have hm := mul_le_mul_of_nonneg_left hih_j1.1
            (by positivity : (0 : ℝ) ≤ (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1))
          refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hm h2j_pos.le)
          rw [aoWeight₁_def]
          field_simp [hj_pos.ne', htn_pos.ne']
        have hw2_bounds :
            aoWeight₂ n j * (1 - (2 / 5 : ℝ) * aoError (n - 1) (j - 2)) ≤
                (if 3 ≤ j then (1 / 4 : ℝ) * p (n - 1) (j - 2) else 0) /
                  (2 * (j : ℝ) * aoTemplate n j) ∧
              (if 3 ≤ j then (1 / 4 : ℝ) * p (n - 1) (j - 2) else 0) /
                  (2 * (j : ℝ) * aoTemplate n j) ≤
                aoWeight₂ n j * (1 + (1 / 4 : ℝ) * aoError (n - 1) (j - 2)) := by
          by_cases hj3 : 3 ≤ j
          · have hih_prev :=
              (ih (n - 1) (by omega) (k := j - 2) (by omega) (by omega) (by omega)).2 (by omega)
            simp only [hj3, ↓reduceIte]
            rw [aoWeight₂_def]
            simp only [hj3, ↓reduceIte]
            constructor
            · have hm := mul_le_mul_of_nonneg_left hih_prev.1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
              refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hm h2j_pos.le)
              field_simp [hj_pos.ne', htn_pos.ne']
            · have hm := mul_le_mul_of_nonneg_left hih_prev.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
              refine (div_le_div_of_nonneg_right hm h2j_pos.le).trans_eq ?_
              field_simp [hj_pos.ne', htn_pos.ne']
          · simp only [hj3, ↓reduceIte, zero_div, aoWeight₂_of_lt (by omega : j < 3), zero_mul,
              le_rfl, and_self]
        have hconv_nn :
            0 ≤ (∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) j) /
              ((j : ℝ) * aoTemplate n j) := by
          refine div_nonneg (Finset.sum_nonneg fun i hi ↦ ?_) (by positivity)
          rw [Finset.mem_Icc] at hi
          exact mul_nonneg (hnn_prev i 1 hi.1 (by omega) le_rfl)
            (hnn_prev (n - i) j (by omega) (by omega) hj1)
        have hconv_le := aoConv_bound_ge36 htop hgt hp11 hn36 hj1 hj2 hnn_prev hmaj_prev
        have hstep_hi := aoStep_hi_ge36 hn36 hj1 hj2
        have hstep_lo := aoStep_lo_ge36 hn36 hj1 hj2
        constructor
        · rw [← le_div_iff₀ htn_pos, hp_div]
          linarith only [hw1_lo, hw2_bounds.1, hconv_le, hstep_lo]
        · rw [← div_le_iff₀ htn_pos, hp_div]
          linarith only [hw1_hi, hw2_bounds.2, hconv_nn, hstep_hi]

/-- Exact asymptotic convergence `p(n, 1) / aoTemplate n 1 → 1` as `n → ∞` for any sequence
`p(n, k)` satisfying the sign-normalized Bender–Wu recurrence. -/
theorem tendsto_aoSeq_one_div_aoTemplate {p : ℕ → ℕ → ℝ}
    (htop : ∀ {n : ℕ}, 1 ≤ n → p n (2 * n) = 1 / ((16 : ℝ) ^ n * (n.factorial : ℝ)))
    (hgt : ∀ {n k : ℕ}, 2 * n < k → p n k = 0)
    (hp11 : p 1 1 = 3 / 8)
    (hrec : ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ 2 * n - 1 →
      2 * (k : ℝ) * p n k =
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * p n (k + 1) +
          (if 3 ≤ k then (1 / 4 : ℝ) * p (n - 1) (k - 2) else 0) -
          2 * ∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k) :
    Tendsto (fun n : ℕ ↦ p n 1 / aoTemplate n 1) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n : ℕ ↦ 1 - (2 / 5 : ℝ) * aoError n 1) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_aoError_one_zero.const_mul (2 / 5 : ℝ))
  have hhi : Tendsto (fun n : ℕ ↦ 1 + (1 / 4 : ℝ) * aoError n 1) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_aoError_one_zero.const_mul (1 / 4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 35] with n hn
    have htn_pos : 0 < aoTemplate n 1 := aoTemplate_pos (by omega) le_rfl (by omega)
    exact (le_div_iff₀ htn_pos).mpr
      ((aoSeq_two_sided_bounds htop hgt hp11 hrec (by omega) le_rfl (by omega)).2 hn).1
  · filter_upwards [eventually_ge_atTop 35] with n hn
    have htn_pos : 0 < aoTemplate n 1 := aoTemplate_pos (by omega) le_rfl (by omega)
    exact (div_le_iff₀ htn_pos).mpr
      ((aoSeq_two_sided_bounds htop hgt hp11 hrec (by omega) le_rfl (by omega)).2 hn).2

end Papers.arxiv_2509_14763

end
