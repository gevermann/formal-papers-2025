module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Hai Le, Thanh Phong Pham, Tuan Thanh
   Nguyen, Kui Cai, Kees A. Schouhamer Immink, "From One-Dimensional Codes to Two-Dimensional
   Codes: A Universal Framework for the Bounded-Weight Constraint", arXiv:2509.01240 (v1),
   https://arxiv.org/abs/2509.01240. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01240.DivideAndConquer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Redundancy Bounds and Serialization for Divide-and-Conquer Codes

This module formalizes Section 3.3 of Viet Hai Le, Thanh Phong Pham, Tuan Thanh Nguyen, Kui Cai,
and Kees A. Schouhamer Immink, "From One-Dimensional Codes to Two-Dimensional Codes: A Universal
Framework for the Bounded-Weight Constraint" (`arXiv:2509.01240v1`).

## Main declarations

* `dcRedundancyBits_le`, `dcRedundancyBits_le_tight`: Section 3.3 inductive bounds
  $|{\rm Re}(n)| \le n(6 + \log_2 m)$ for all $m, n \ge 1$ and the sharpened bound
  $|{\rm Re}(n)| \le (n - 1)\log_2 m + \frac{11}{2}n - (\frac{5}{2}\log_2 n + 5)$ for $n \ge 16$.
* `encodeBits`, `decodeBits`, `decodeBits_encodeBits`: fixed-width binary encoding and decoding
  between natural numbers $< 2^w$ and `Fin w → ZMod 2`.
* `encodeDCHistory`, `decodeDCHistory`, `decodeDCHistory_encodeDCHistory`: lossless prefix-free
  bit serialization and deserialization of valid `DCHistory n` trees within
  `dcRedundancyBits m n` bits.

## Source correspondence

* `3.tex` (`\label{mainresult}`):
  * Section 3.3 (lines 171–180): `dcRedundancyBits_le`, `dcRedundancyBits_le_tight`,
    `encodeDCHistory`, `decodeDCHistory`, `decodeDCHistory_encodeDCHistory`.
-/

public section

namespace Papers.arxiv_2509_01240

section RedundancyBounds

/-- Pure integer recurrence capturing the `m = 1` overhead of `dcRedundancyBits m n`:
replacing `bitWidth (m * half + 1) + 2` by `bitWidth half + 3`. -/
private def dcBaseBound : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let k := n + 2
    let half := k / 2
    if k % 2 = 0 then
      2 * dcBaseBound half + bitWidth half + 3
    else
      dcBaseBound (half + 1) + dcBaseBound half + bitWidth half + bitWidth (half + 2) + 3
termination_by n => n

private theorem dcBaseBound_even (k : ℕ) :
    dcBaseBound (2 * (k + 1)) = 2 * dcBaseBound (k + 1) + bitWidth (k + 1) + 3 := by
  have hrew : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hrew, dcBaseBound]
  have hmod : (2 * k + 2) % 2 = 0 := by omega
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  simp [hmod, hdiv]

private theorem dcBaseBound_odd (k : ℕ) :
    dcBaseBound (2 * (k + 1) + 1) =
      dcBaseBound (k + 2) + dcBaseBound (k + 1) + bitWidth (k + 1) + bitWidth (k + 3) + 3 := by
  have hrew : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
  rw [hrew, dcBaseBound]
  have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
  simp [hdiv]

private theorem real_bitWidth_le_logb_add_one {k : ℕ} (hk : 1 ≤ k) :
    (bitWidth k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  rw [bitWidth_def]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk1
  · simp
  · have hpos : 0 < Nat.clog 2 k :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using hk1)
    have hlt : (2 : ℕ) ^ (Nat.clog 2 k - 1) < k :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (Nat.sub_lt hpos (by decide))
    have hltR : ((2 : ℝ) ^ ((Nat.clog 2 k - 1 : ℕ) : ℝ)) < (k : ℝ) := by
      have hcast : ((2 ^ (Nat.clog 2 k - 1) : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hlt
      norm_cast at hcast ⊢
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hle : ((Nat.clog 2 k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) hk_pos).mpr (le_of_lt hltR)
    have hcast_sub : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

private theorem bitWidth_mul_add_one_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (bitWidth (m * k + 1) : ℝ) ≤ Real.logb 2 (m : ℝ) + (bitWidth k : ℝ) + 1 := by
  by_contra hlt_goal
  push Not at hlt_goal
  let w : ℕ := bitWidth (m * k + 1)
  have hm_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hw_ge : bitWidth k + 2 ≤ w := by
    by_contra hw_lt
    have hw_le : w ≤ bitWidth k + 1 := by omega
    have hwR : (w : ℝ) ≤ (bitWidth k : ℝ) + 1 := by exact_mod_cast hw_le
    change Real.logb 2 (m : ℝ) + (bitWidth k : ℝ) + 1 < (w : ℝ) at hlt_goal
    linarith
  let c : ℕ := w - (bitWidth k + 1)
  have hc1 : 1 ≤ c := by omega
  have hw_sub : w - 1 = c + bitWidth k := by omega
  have hlog_lt : Real.logb 2 (m : ℝ) < (c : ℝ) := by
    have hcR : (c : ℝ) = (w : ℝ) - ((bitWidth k : ℝ) + 1) := by
      have : w = c + (bitWidth k + 1) := by omega
      have h1 : (w : ℝ) = (c : ℝ) + ((bitWidth k : ℝ) + 1) := by exact_mod_cast this
      linarith
    change Real.logb 2 (m : ℝ) + (bitWidth k : ℝ) + 1 < (w : ℝ) at hlt_goal
    linarith
  have hm_ltR : (m : ℝ) < (2 : ℝ) ^ (c : ℝ) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (Nat.cast_pos.mpr hm)).mp hlog_lt
  have hm_lt : m < 2 ^ c := by
    have h1 : (m : ℝ) < ((2 ^ c : ℕ) : ℝ) := by
      have hpow : (2 : ℝ) ^ (c : ℝ) = ((2 ^ c : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    exact Nat.cast_lt.mp h1
  have hm_le : m ≤ 2 ^ c - 1 := by omega
  have hk_pow : k ≤ 2 ^ bitWidth k := by
    rw [bitWidth_def]
    exact Nat.le_pow_clog (by decide) k
  have hprod : m * k + 1 ≤ (2 ^ c - 1) * 2 ^ bitWidth k + 1 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul hm_le hk_pow) 1
  have h2pow_pos : 1 ≤ 2 ^ bitWidth k := Nat.one_le_pow _ 2 (by decide)
  have h2c_pos : 1 ≤ 2 ^ c := Nat.one_le_pow _ 2 (by decide)
  have hexp : (2 ^ c - 1) * 2 ^ bitWidth k + 1 ≤ 2 ^ (w - 1) := by
    have hmul : (2 ^ c - 1) * 2 ^ bitWidth k + 2 ^ bitWidth k = 2 ^ c * 2 ^ bitWidth k := by
      have : (2 ^ c - 1 + 1) * 2 ^ bitWidth k = 2 ^ c * 2 ^ bitWidth k := by
        rw [Nat.sub_add_cancel h2c_pos]
      linarith
    have hpow_eq : 2 ^ c * 2 ^ bitWidth k = 2 ^ (w - 1) := by
      rw [← pow_add, ← hw_sub]
    omega
  have hw_lt : 2 ^ (w - 1) < m * k + 1 := by
    have hmk1 : 1 < m * k + 1 := by nlinarith
    have hw_pos : 0 < Nat.clog 2 (m * k + 1) :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using hmk1)
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mp
      (by simpa [w, bitWidth_def] using Nat.sub_lt hw_pos Nat.one_pos)
  omega

private theorem dcRedundancyBits_le_logb_add_dcBaseBound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (dcRedundancyBits m n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + (dcBaseBound n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn_gt
    · simp [dcBaseBound]
    · by_cases heven : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 1) := ⟨n / 2 - 1, by omega⟩
        have ih1 := ih (k + 1) (by omega) (by omega)
        have hstep := bitWidth_mul_add_one_le hm (by omega : 1 ≤ k + 1)
        have hcast : (dcRedundancyBits m (2 * (k + 1)) : ℝ) =
            2 * (dcRedundancyBits m (k + 1) : ℝ) + (bitWidth (m * (k + 1) + 1) : ℝ) + 2 := by
          rw [dcRedundancyBits_even]; push_cast; ring
        have hbcast : (dcBaseBound (2 * (k + 1)) : ℝ) =
            2 * (dcBaseBound (k + 1) : ℝ) + (bitWidth (k + 1) : ℝ) + 3 := by
          rw [dcBaseBound_even]; push_cast; ring
        have hsub1 : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
        have hsub2 : ((2 * (k + 1) - 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
          have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [this]; push_cast; ring
        rw [hcast, hbcast, hsub2]
        rw [hsub1] at ih1
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 1) + 1 := ⟨n / 2 - 1, by omega⟩
        have ih1 := ih (k + 2) (by omega) (by omega)
        have ih2 := ih (k + 1) (by omega) (by omega)
        have hstep := bitWidth_mul_add_one_le hm (by omega : 1 ≤ k + 1)
        have hcast : (dcRedundancyBits m (2 * (k + 1) + 1) : ℝ) =
            (dcRedundancyBits m (k + 2) : ℝ) + (dcRedundancyBits m (k + 1) : ℝ) +
              (bitWidth (m * (k + 1) + 1) : ℝ) + (bitWidth (k + 3) : ℝ) + 2 := by
          rw [dcRedundancyBits_odd]; push_cast; ring
        have hbcast : (dcBaseBound (2 * (k + 1) + 1) : ℝ) =
            (dcBaseBound (k + 2) : ℝ) + (dcBaseBound (k + 1) : ℝ) +
              (bitWidth (k + 1) : ℝ) + (bitWidth (k + 3) : ℝ) + 3 := by
          rw [dcBaseBound_odd]; push_cast; ring
        have hsub1 : ((k + 2 - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
          have : k + 2 - 1 = k + 1 := by omega
          rw [this]; push_cast; ring
        have hsub2 : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
        have hsub3 : ((2 * (k + 1) + 1 - 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by
          have : 2 * (k + 1) + 1 - 1 = 2 * k + 2 := by omega
          rw [this]; push_cast; ring
        rw [hcast, hbcast, hsub3]
        rw [hsub1] at ih1
        rw [hsub2] at ih2
        linarith

private theorem bitWidth_eq_of_lt_le {k b : ℕ} (h1 : 2 ^ (b - 1) < k) (h2 : k ≤ 2 ^ b)
    (hb : 1 ≤ b) : bitWidth k = b := by
  rw [bitWidth_def]
  have hu : Nat.clog 2 k ≤ b := (Nat.clog_le_iff_le_pow (by decide)).mpr h2
  have hl : b - 1 < Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by decide)).mpr h1
  omega

private theorem dcBaseBound_small_table {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 31) :
    (n ≤ 7 → dcBaseBound n ≤ 6 * n - 6) ∧
    ((8 ≤ n ∧ n ≤ 15) → dcBaseBound n ≤ 6 * n - 16) ∧
    ((16 ≤ n ∧ n ≤ 31) →
      (n = 21 ∧ dcBaseBound 21 = 98 ∨ n ≠ 21 ∧ 2 * dcBaseBound n ≤ 11 * n - 36)) := by
  have h1 : dcBaseBound 1 = 0 := by rw [dcBaseBound]
  have hbw2 : bitWidth 2 = 1 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw3 : bitWidth 3 = 2 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw4 : bitWidth 4 = 2 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw5 : bitWidth 5 = 3 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw6 : bitWidth 6 = 3 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw7 : bitWidth 7 = 3 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw8 : bitWidth 8 = 3 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw9 : bitWidth 9 = 4 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw10 : bitWidth 10 = 4 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw11 : bitWidth 11 = 4 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw12 : bitWidth 12 = 4 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw13 : bitWidth 13 = 4 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw14 : bitWidth 14 = 4 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw15 : bitWidth 15 = 4 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw16 : bitWidth 16 = 4 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have hbw17 : bitWidth 17 = 5 := bitWidth_eq_of_lt_le (by decide) (by decide) (by decide)
  have h2 : dcBaseBound 2 = 3 := by
    have he := dcBaseBound_even 0
    simp only [Nat.zero_add, Nat.mul_one, h1, bitWidth_one] at he; exact he
  have h3 : dcBaseBound 3 = 8 := by
    have ho := dcBaseBound_odd 0
    simp only [Nat.zero_add, Nat.mul_one, h2, h1, bitWidth_one, hbw3] at ho; exact ho
  have h4 : dcBaseBound 4 = 10 := by
    have he := dcBaseBound_even 1; simp only [h2, hbw2] at he; exact he
  have h5 : dcBaseBound 5 = 17 := by
    have ho := dcBaseBound_odd 1; simp only [h3, h2, hbw2, hbw4] at ho; exact ho
  have h6 : dcBaseBound 6 = 21 := by
    have he := dcBaseBound_even 2; simp only [h3, hbw3] at he; exact he
  have h7 : dcBaseBound 7 = 26 := by
    have ho := dcBaseBound_odd 2; simp only [h4, h3, hbw3, hbw5] at ho; exact ho
  have h8 : dcBaseBound 8 = 25 := by
    have he := dcBaseBound_even 3; simp only [h4, hbw4] at he; exact he
  have h9 : dcBaseBound 9 = 35 := by
    have ho := dcBaseBound_odd 3; simp only [h5, h4, hbw4, hbw6] at ho; exact ho
  have h10 : dcBaseBound 10 = 40 := by
    have he := dcBaseBound_even 4; simp only [h5, hbw5] at he; exact he
  have h11 : dcBaseBound 11 = 47 := by
    have ho := dcBaseBound_odd 4; simp only [h6, h5, hbw5, hbw7] at ho; exact ho
  have h12 : dcBaseBound 12 = 48 := by
    have he := dcBaseBound_even 5; simp only [h6, hbw6] at he; exact he
  have h13 : dcBaseBound 13 = 56 := by
    have ho := dcBaseBound_odd 5; simp only [h7, h6, hbw6, hbw8] at ho; exact ho
  have h14 : dcBaseBound 14 = 58 := by
    have he := dcBaseBound_even 6; simp only [h7, hbw7] at he; exact he
  have h15 : dcBaseBound 15 = 61 := by
    have ho := dcBaseBound_odd 6; simp only [h8, h7, hbw7, hbw9] at ho; exact ho
  have h16 : dcBaseBound 16 = 56 := by
    have he := dcBaseBound_even 7; simp only [h8, hbw8] at he; exact he
  have h17 : dcBaseBound 17 = 70 := by
    have ho := dcBaseBound_odd 7; simp only [h9, h8, hbw8, hbw10] at ho; exact ho
  have h18 : dcBaseBound 18 = 77 := by
    have he := dcBaseBound_even 8; simp only [h9, hbw9] at he; exact he
  have h19 : dcBaseBound 19 = 86 := by
    have ho := dcBaseBound_odd 8; simp only [h10, h9, hbw9, hbw11] at ho; exact ho
  have h20 : dcBaseBound 20 = 87 := by
    have he := dcBaseBound_even 9; simp only [h10, hbw10] at he; exact he
  have h21 : dcBaseBound 21 = 98 := by
    have ho := dcBaseBound_odd 9; simp only [h11, h10, hbw10, hbw12] at ho; exact ho
  have h22 : dcBaseBound 22 = 101 := by
    have he := dcBaseBound_even 10; simp only [h11, hbw11] at he; exact he
  have h23 : dcBaseBound 23 = 106 := by
    have ho := dcBaseBound_odd 10; simp only [h12, h11, hbw11, hbw13] at ho; exact ho
  have h24 : dcBaseBound 24 = 103 := by
    have he := dcBaseBound_even 11; simp only [h12, hbw12] at he; exact he
  have h25 : dcBaseBound 25 = 115 := by
    have ho := dcBaseBound_odd 11; simp only [h13, h12, hbw12, hbw14] at ho; exact ho
  have h26 : dcBaseBound 26 = 119 := by
    have he := dcBaseBound_even 12; simp only [h13, hbw13] at he; exact he
  have h27 : dcBaseBound 27 = 125 := by
    have ho := dcBaseBound_odd 12; simp only [h14, h13, hbw13, hbw15] at ho; exact ho
  have h28 : dcBaseBound 28 = 123 := by
    have he := dcBaseBound_even 13; simp only [h14, hbw14] at he; exact he
  have h29 : dcBaseBound 29 = 130 := by
    have ho := dcBaseBound_odd 13; simp only [h15, h14, hbw14, hbw16] at ho; exact ho
  have h30 : dcBaseBound 30 = 129 := by
    have he := dcBaseBound_even 14; simp only [h15, hbw15] at he; exact he
  have h31 : dcBaseBound 31 = 129 := by
    have ho := dcBaseBound_odd 14; simp only [h16, h15, hbw15, hbw17] at ho; exact ho
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨
      n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨
      n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ ?_⟩ <;>
    first | (left; exact ⟨rfl, by omega⟩) | (right; exact ⟨by omega, by omega⟩)

private theorem logb_odd_A2_step {N : ℕ} (hN : 8 ≤ N) :
    2 * Real.logb 2 (2 * (N : ℝ) + 1) + Real.logb 2 ((N + 2 : ℕ) : ℝ) ≤
      2 * Real.logb 2 ((N : ℝ) + 1) + Real.logb 2 (N : ℝ) + 3 := by
  have hpoly : (2 * (N : ℝ) + 1) ^ 2 * ((N : ℝ) + 2) ≤ 8 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 8 := ⟨N - 8, by omega⟩
    have hNcast : ((k + 8 : ℕ) : ℝ) = (k : ℝ) + 8 := by push_cast; ring
    rw [hNcast]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff : 8 * ((k : ℝ) + 8 + 1) ^ 2 * ((k : ℝ) + 8) -
        (2 * ((k : ℝ) + 8) + 1) ^ 2 * ((k : ℝ) + 8 + 2) =
        2294 + 831 * (k : ℝ) + 100 * (k : ℝ) ^ 2 + 4 * (k : ℝ) ^ 3 := by ring
    linarith [show 0 ≤ 2294 + 831 * (k : ℝ) + 100 * (k : ℝ) ^ 2 + 4 * (k : ℝ) ^ 3 by positivity]
  have hNp2 : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
  have hpoly' : (2 * (N : ℝ) + 1) ^ 2 * ((N + 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 3 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) := by
    rw [hNp2]; norm_num at hpoly ⊢; exact hpoly
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpoly'
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  norm_num at hlog ⊢
  linarith

private theorem dcBaseBound_le_two_log_sub_eight {n : ℕ} (hn : 8 ≤ n) :
    (dcBaseBound n : ℝ) ≤ 6 * (n : ℝ) - (2 * Real.logb 2 (n : ℝ) + 8) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < 16
    · have hk := (dcBaseBound_small_table (by omega) (by omega)).2.1 ⟨hn, by omega⟩
      have hkR : (dcBaseBound n : ℝ) ≤ 6 * (n : ℝ) - 16 := by
        have h1 : dcBaseBound n + 16 ≤ 6 * n := by omega
        have h2 : ((dcBaseBound n + 16 : ℕ) : ℝ) ≤ ((6 * n : ℕ) : ℝ) := Nat.cast_le.mpr h1
        push_cast at h2; linarith
      have hlog4 : Real.logb 2 (n : ℝ) ≤ 4 := by
        have hle : (n : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by
          have : n ≤ 16 := by omega
          have h1 : (n : ℝ) ≤ ((16 : ℕ) : ℝ) := Nat.cast_le.mpr this
          norm_num at h1 ⊢; exact h1
        exact (Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr (by omega))).mpr hle
      linarith
    · have hn16 : 16 ≤ n := by omega
      by_cases heven : n % 2 = 0
      · obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n / 2, by omega⟩
        have hN : 8 ≤ N := by omega
        have ihN := ih N (by omega) hN
        have hbw := real_bitWidth_le_logb_add_one (by omega : 1 ≤ N)
        have hrec : (dcBaseBound (2 * N) : ℝ) =
            2 * (dcBaseBound N : ℝ) + (bitWidth N : ℝ) + 3 := by
          obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
          rw [dcBaseBound_even]; push_cast; ring
        have hlog2N : Real.logb 2 ((2 * N : ℕ) : ℝ) = 1 + Real.logb 2 (N : ℝ) := by
          have hmul : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
          rw [hmul, Real.logb_mul (by norm_num) (Nat.cast_pos.mpr (by omega)).ne',
            Real.logb_self_eq_one (by norm_num)]
        have hlog_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
        have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
        have hstep : 2 * (dcBaseBound N : ℝ) + (bitWidth N : ℝ) + 3 ≤
            6 * (2 * (N : ℝ)) - (2 * (1 + Real.logb 2 (N : ℝ)) + 8) := by
          linarith [ihN, hbw, hlog_nn]
        rw [hrec, hlog2N, hcast]
        exact hstep
      · obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N + 1 := ⟨n / 2, by omega⟩
        have hN : 8 ≤ N := by omega
        have ih1 := ih (N + 1) (by omega) (by omega)
        have ih2 := ih N (by omega) hN
        have hbw1 := real_bitWidth_le_logb_add_one (by omega : 1 ≤ N)
        have hbw2 := real_bitWidth_le_logb_add_one (by omega : 1 ≤ N + 2)
        have hrec : (dcBaseBound (2 * N + 1) : ℝ) =
            (dcBaseBound (N + 1) : ℝ) + (dcBaseBound N : ℝ) +
              (bitWidth N : ℝ) + (bitWidth (N + 2) : ℝ) + 3 := by
          obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
          rw [dcBaseBound_odd]; push_cast; ring
        have hstep_log := logb_odd_A2_step hN
        have hcastN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        have hcast2N1 : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
        rw [hcastN1] at ih1
        have hstep :
            (dcBaseBound (N + 1) : ℝ) + (dcBaseBound N : ℝ) +
              (bitWidth N : ℝ) + (bitWidth (N + 2) : ℝ) + 3 ≤
            6 * ((2 * N + 1 : ℕ) : ℝ) - (2 * Real.logb 2 ((2 * N + 1 : ℕ) : ℝ) + 8) := by
          rw [hcast2N1]
          linarith [ih1, ih2, hbw1, hbw2, hstep_log]
        rw [hrec]
        exact hstep

private theorem dcBaseBound_le_six {n : ℕ} (hn : 1 ≤ n) :
    (dcBaseBound n : ℝ) ≤ 6 * (n : ℝ) - 6 := by
  by_cases hn8 : n < 8
  · have htab := (dcBaseBound_small_table hn (by omega)).1 (by omega)
    have h1 : dcBaseBound n + 6 ≤ 6 * n := by omega
    have h2 : ((dcBaseBound n + 6 : ℕ) : ℝ) ≤ ((6 * n : ℕ) : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2; linarith
  · have hbig := dcBaseBound_le_two_log_sub_eight (by omega : 8 ≤ n)
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    linarith

private theorem dcBaseBound_le_five_half {n : ℕ} (hn : 16 ≤ n) :
    (dcBaseBound n : ℝ) ≤ 11 / 2 * (n : ℝ) - (2 * Real.logb 2 (n : ℝ) + 8) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < 32
    · rcases (dcBaseBound_small_table (by omega) (by omega)).2.2 ⟨hn, by omega⟩ with
        ⟨rfl, hdb21⟩ | ⟨_, hk⟩
      · have hlog21 : Real.logb 2 ((21 : ℕ) : ℝ) ≤ 9 / 2 := by
          have hpow : Real.logb 2 (((21 : ℕ) : ℝ) ^ 2) ≤ Real.logb 2 ((2 : ℝ) ^ 9) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num)
          rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hpow
          norm_num at hpow ⊢; linarith
        rw [hdb21]; norm_num; linarith
      · have hkR : (2 * (dcBaseBound n : ℝ)) ≤ 11 * (n : ℝ) - 36 := by
          have h1 : 2 * dcBaseBound n + 36 ≤ 11 * n := by omega
          have h2 : ((2 * dcBaseBound n + 36 : ℕ) : ℝ) ≤ ((11 * n : ℕ) : ℝ) :=
            Nat.cast_le.mpr h1
          push_cast at h2; linarith
        have hlog5 : Real.logb 2 (n : ℝ) ≤ 5 := by
          have hle : (n : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by
            have : n ≤ 32 := by omega
            have h1 : (n : ℝ) ≤ ((32 : ℕ) : ℝ) := Nat.cast_le.mpr this
            norm_num at h1 ⊢; exact h1
          exact (Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr (by omega))).mpr hle
        linarith
    · have hn32 : 32 ≤ n := by omega
      by_cases heven : n % 2 = 0
      · obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n / 2, by omega⟩
        have hN : 16 ≤ N := by omega
        have ihN := ih N (by omega) hN
        have hbw := real_bitWidth_le_logb_add_one (by omega : 1 ≤ N)
        have hrec : (dcBaseBound (2 * N) : ℝ) =
            2 * (dcBaseBound N : ℝ) + (bitWidth N : ℝ) + 3 := by
          obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
          rw [dcBaseBound_even]; push_cast; ring
        have hlog2N : Real.logb 2 ((2 * N : ℕ) : ℝ) = 1 + Real.logb 2 (N : ℝ) := by
          have hmul : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
          rw [hmul, Real.logb_mul (by norm_num) (Nat.cast_pos.mpr (by omega)).ne',
            Real.logb_self_eq_one (by norm_num)]
        have hlog_ge : 4 ≤ Real.logb 2 (N : ℝ) := by
          have hle : (2 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by
            have h1 : ((16 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
            norm_num at h1 ⊢; exact h1
          exact (Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr (by omega))).mpr hle
        have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
        have hstep : 2 * (dcBaseBound N : ℝ) + (bitWidth N : ℝ) + 3 ≤
            11 / 2 * (2 * (N : ℝ)) - (2 * (1 + Real.logb 2 (N : ℝ)) + 8) := by
          linarith [ihN, hbw, hlog_ge]
        rw [hrec, hlog2N, hcast]
        exact hstep
      · obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N + 1 := ⟨n / 2, by omega⟩
        have hN : 16 ≤ N := by omega
        have ih1 := ih (N + 1) (by omega) (by omega)
        have ih2 := ih N (by omega) hN
        have hbw1 := real_bitWidth_le_logb_add_one (by omega : 1 ≤ N)
        have hbw2 := real_bitWidth_le_logb_add_one (by omega : 1 ≤ N + 2)
        have hrec : (dcBaseBound (2 * N + 1) : ℝ) =
            (dcBaseBound (N + 1) : ℝ) + (dcBaseBound N : ℝ) +
              (bitWidth N : ℝ) + (bitWidth (N + 2) : ℝ) + 3 := by
          obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
          rw [dcBaseBound_odd]; push_cast; ring
        have hstep_log := logb_odd_A2_step (by omega : 8 ≤ N)
        have hcastN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        have hcast2N1 : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
        rw [hcastN1] at ih1
        have hstep :
            (dcBaseBound (N + 1) : ℝ) + (dcBaseBound N : ℝ) +
              (bitWidth N : ℝ) + (bitWidth (N + 2) : ℝ) + 3 ≤
            11 / 2 * ((2 * N + 1 : ℕ) : ℝ) - (2 * Real.logb 2 ((2 * N + 1 : ℕ) : ℝ) + 8) := by
          rw [hcast2N1]
          linarith [ih1, ih2, hbw1, hbw2, hstep_log]
        rw [hrec]
        exact hstep

/-- Section 3.3 redundancy upper bound: $|{\rm Re}(n)| \le n(6 + \log_2 m) - 6$ for all
$m \ge 1$ and $n \ge 1$, matching $|{\rm Re}(n)| \le n(6 + \log_2 m)$ in Section 3.3. -/
theorem dcRedundancyBits_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (dcRedundancyBits m n : ℝ) ≤ (n : ℝ) * (6 + Real.logb 2 (m : ℝ)) := by
  have h1 := dcRedundancyBits_le_logb_add_dcBaseBound hm hn
  have h2 := dcBaseBound_le_six hn
  have hm_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hsub] at h1
  linarith [h1, h2, hm_nn]

/-- Refined Section 3.3 bound for $n \ge 16$:
$|{\rm Re}(n)| \le (n - 1) \log_2 m + \frac{11}{2} n - (2 \log_2 n + 8)$. -/
theorem dcRedundancyBits_le_tight {m n : ℕ} (hm : 1 ≤ m) (hn : 16 ≤ n) :
    (dcRedundancyBits m n : ℝ) ≤
      ((n : ℝ) - 1) * Real.logb 2 (m : ℝ) + 11 / 2 * (n : ℝ) -
        (2 * Real.logb 2 (n : ℝ) + 8) := by
  have hn1 : 1 ≤ n := by omega
  have h1 := dcRedundancyBits_le_logb_add_dcBaseBound hm hn1
  have h2 := dcBaseBound_le_five_half hn
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [hsub] at h1
  linarith

end RedundancyBounds

section BitSerialization

/-- Fixed-width binary encoding of a natural number `x` into `w` bits (`Fin w → ZMod 2`),
least significant bit first. -/
def encodeBits (w x : ℕ) : Fin w → ZMod 2 :=
  fun i ↦ ((x / 2 ^ i.val) % 2 : ℕ)

/-- Decoding a length-`w` binary vector back to a natural number. -/
def decodeBits {w : ℕ} (v : Fin w → ZMod 2) : ℕ :=
  ∑ i : Fin w, (v i).val * 2 ^ i.val

private theorem zmod_two_val_natCast_mod (x : ℕ) : (((x % 2 : ℕ) : ZMod 2)).val = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · simp [h]
  · rw [h]
    decide

theorem decodeBits_encodeBits {w x : ℕ} (hx : x < 2 ^ w) :
    decodeBits (encodeBits w x) = x := by
  induction w generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp [decodeBits]
  | succ w ih =>
    have hhi : x / 2 < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
      simpa [pow_succ'] using hx
    have ihx := ih hhi
    rw [decodeBits, Fin.sum_univ_succ]
    have h0 : (encodeBits (w + 1) x 0).val * 2 ^ (0 : Fin (w + 1)).val = x % 2 := by
      simp only [encodeBits, Fin.val_zero, pow_zero, Nat.div_one, mul_one,
        zmod_two_val_natCast_mod]
    have hrest :
        (∑ i : Fin w, (encodeBits (w + 1) x i.succ).val * 2 ^ (i.succ : ℕ)) =
          2 * decodeBits (encodeBits w (x / 2)) := by
      rw [decodeBits, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiv : x / 2 ^ (i.val + 1) = (x / 2) / 2 ^ i.val := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      simp only [encodeBits, Fin.val_succ]
      rw [hdiv, pow_succ]
      ring
    rw [h0, hrest, ihx]
    omega

/-- Encoding of `τ : Fin 3` into 2 bits (`Fin 2 → ZMod 2`). -/
private def encodeTau (τ : Fin 3) : Fin 2 → ZMod 2 :=
  encodeBits 2 τ.val

/-- Decoding of a 2-bit vector (`Fin 2 → ZMod 2`) to `Fin 3` (clamping `3 ↦ 0`). -/
private def decodeTau (v : Fin 2 → ZMod 2) : Fin 3 :=
  ⟨decodeBits v % 3, Nat.mod_lt _ (by decide)⟩

private theorem decodeTau_encodeTau (τ : Fin 3) : decodeTau (encodeTau τ) = τ := by
  have hlt : τ.val < 2 ^ 2 := by omega
  have hdec : decodeBits (encodeBits 2 τ.val) = τ.val := decodeBits_encodeBits hlt
  apply Fin.ext
  simp [decodeTau, encodeTau, hdec, Nat.mod_eq_of_lt τ.isLt]

private theorem dcRedundancyBits_even_len (m N : ℕ) (hN : 0 < N) :
    (dcRedundancyBits m N + dcRedundancyBits m N) + (bitWidth (m * N + 1) + 2) =
      dcRedundancyBits m (2 * N) := by
  have heq := dcRedundancyBits_even m (N - 1)
  have hN1 : N - 1 + 1 = N := by omega
  simp only [hN1] at heq
  rw [heq]
  omega

private theorem dcRedundancyBits_odd_len (m N : ℕ) (hN : 0 < N) :
    (dcRedundancyBits m (N + 1) + dcRedundancyBits m N) +
        ((bitWidth (N + 2) + bitWidth (m * N + 1)) + 2) =
      dcRedundancyBits m (2 * N + 1) := by
  have heq := dcRedundancyBits_odd m (N - 1)
  have hN1 : N - 1 + 1 = N := by omega
  have hN2 : N - 1 + 2 = N + 1 := by omega
  have hN3 : N - 1 + 3 = N + 2 := by omega
  simp only [hN1, hN2, hN3] at heq
  rw [heq]
  omega

/-- Cast a bit vector along an equality of lengths. -/
private def castBits {a b : ℕ} (h : a = b) (v : Fin a → ZMod 2) : Fin b → ZMod 2 :=
  fun i ↦ v (Fin.cast h.symm i)

@[simp]
private theorem castBits_apply {a b : ℕ} (h : a = b) (v : Fin a → ZMod 2) (i : Fin b) :
    castBits h v i = v (Fin.cast h.symm i) := rfl

private theorem castBits_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (v : Fin a → ZMod 2) :
    castBits h2 (castBits h1 v) = castBits (h1.trans h2) v := by
  cases h1; cases h2; rfl

private def sliceLeft {a b : ℕ} (v : Fin (a + b) → ZMod 2) : Fin a → ZMod 2 :=
  fun i ↦ v (Fin.castAdd b i)

private def sliceRight {a b : ℕ} (v : Fin (a + b) → ZMod 2) : Fin b → ZMod 2 :=
  fun i ↦ v (Fin.natAdd a i)

@[simp]
private theorem sliceLeft_seqConcat {a b : ℕ} (x : Fin a → ZMod 2) (y : Fin b → ZMod 2) :
    sliceLeft (seqConcat x y) = x := by
  ext i
  exact seqConcat_castAdd x y i

@[simp]
private theorem sliceRight_seqConcat {a b : ℕ} (x : Fin a → ZMod 2) (y : Fin b → ZMod 2) :
    sliceRight (seqConcat x y) = y := by
  ext i
  exact seqConcat_natAdd x y i

/-- Serialize a `DCHistory n` tree into a `Fin (dcRedundancyBits m n) → ZMod 2` bit vector,
packing subtrees and `(γ, t, τ)` indices within `dcRedundancyBits m n` bits. -/
noncomputable def encodeDCHistory (m : ℕ) :
    {n : ℕ} → DCHistory n → (Fin (dcRedundancyBits m n) → ZMod 2)
  | _, .leaf => fun i ↦ Fin.elim0 (Fin.cast (dcRedundancyBits_one m) i)
  | _, .nodeEven (N := N) hN t τ left right =>
      castBits (dcRedundancyBits_even_len m N hN)
        (seqConcat (seqConcat (encodeDCHistory m left) (encodeDCHistory m right))
          (seqConcat (encodeBits (bitWidth (m * N + 1)) t) (encodeTau τ)))
  | _, .nodeOdd (N := N) hN γ t τ left right =>
      castBits (dcRedundancyBits_odd_len m N hN)
        (seqConcat (seqConcat (encodeDCHistory m left) (encodeDCHistory m right))
          (seqConcat (seqConcat (encodeBits (bitWidth (N + 2)) γ)
            (encodeBits (bitWidth (m * N + 1)) t)) (encodeTau τ)))

/-- Fuel-free recursive decoder reconstructing a `DCHistory k` tree from
`dcRedundancyBits m k` bits. -/
noncomputable def decodeDCHistory (m : ℕ) (k : ℕ)
    (bits : Fin (dcRedundancyBits m k) → ZMod 2) : Option (DCHistory k) :=
  if hk1 : k ≤ 1 then
    if hk : k = 1 then hk ▸ some .leaf else none
  else
    let half := k / 2
    if he : k % 2 = 0 then
      have hNpos : 0 < half := by omega
      have hk_eq : 2 * half = k := by omega
      let hlen := (dcRedundancyBits_even_len m half hNpos).trans
        (congrArg (dcRedundancyBits m) hk_eq)
      let raw := castBits hlen.symm bits
      let bLR := sliceLeft raw
      let btτ := sliceRight raw
      match decodeDCHistory m half (sliceLeft bLR),
          decodeDCHistory m half (sliceRight bLR) with
      | some left, some right =>
          some (hk_eq ▸ DCHistory.nodeEven hNpos (decodeBits (sliceLeft btτ))
            (decodeTau (sliceRight btτ)) left right)
      | _, _ => none
    else
      have hNpos : 0 < half := by omega
      have hk_eq : 2 * half + 1 = k := by omega
      let hlen := (dcRedundancyBits_odd_len m half hNpos).trans
        (congrArg (dcRedundancyBits m) hk_eq)
      let raw := castBits hlen.symm bits
      let bLR := sliceLeft raw
      let brest := sliceRight raw
      let bγt := sliceLeft brest
      match decodeDCHistory m (half + 1) (sliceLeft bLR),
          decodeDCHistory m half (sliceRight bLR) with
      | some left, some right =>
          some (hk_eq ▸ DCHistory.nodeOdd hNpos (decodeBits (sliceLeft bγt))
            (decodeBits (sliceRight bγt)) (decodeTau (sliceRight brest)) left right)
      | _, _ => none
termination_by k
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide)
  · exact Nat.div_lt_self (by omega) (by decide)
  · omega
  · exact Nat.div_lt_self (by omega) (by decide)

private theorem bitWidth_lt_pow {k u : ℕ} (hk : k ≤ u) : k < 2 ^ bitWidth (u + 1) := by
  have h1 : u + 1 ≤ 2 ^ bitWidth (u + 1) := by
    rw [bitWidth_def]
    exact Nat.le_pow_clog (by decide) (u + 1)
  omega

private theorem decodeDCHistory_even_eq (m N : ℕ) (hN : 0 < N)
    (bits : Fin (dcRedundancyBits m (2 * N)) → ZMod 2) :
    decodeDCHistory m (2 * N) bits =
      let raw := castBits (dcRedundancyBits_even_len m N hN).symm bits
      let bLR := sliceLeft raw
      let btτ := sliceRight raw
      match decodeDCHistory m N (sliceLeft bLR), decodeDCHistory m N (sliceRight bLR) with
      | some left, some right =>
          some (DCHistory.nodeEven hN (decodeBits (sliceLeft btτ))
            (decodeTau (sliceRight btτ)) left right)
      | _, _ => none := by
  rw [decodeDCHistory]
  have hk1 : ¬ 2 * N ≤ 1 := by omega
  have he : (2 * N) % 2 = 0 := by omega
  rw [dite_eq_right_of_eq_false (eq_false hk1), dite_eq_left_of_eq_true (eq_true he)]
  dsimp only
  have hhalf : (2 * N) / 2 = N := by omega
  have heq : ∀ (h : ℕ) (hh : 0 < h) (hk_eq : 2 * h = 2 * N) (hhN : h = N),
      (let hlen := (dcRedundancyBits_even_len m h hh).trans
          (congrArg (dcRedundancyBits m) hk_eq)
       let raw := castBits hlen.symm bits
       let bLR := sliceLeft raw
       let btτ := sliceRight raw
       match decodeDCHistory m h (sliceLeft bLR), decodeDCHistory m h (sliceRight bLR) with
       | some left, some right =>
           some (hk_eq ▸ DCHistory.nodeEven hh (decodeBits (sliceLeft btτ))
             (decodeTau (sliceRight btτ)) left right)
       | _, _ => none) =
      (let raw := castBits (dcRedundancyBits_even_len m N hN).symm bits
       let bLR := sliceLeft raw
       let btτ := sliceRight raw
       match decodeDCHistory m N (sliceLeft bLR), decodeDCHistory m N (sliceRight bLR) with
       | some left, some right =>
           some (DCHistory.nodeEven hN (decodeBits (sliceLeft btτ))
             (decodeTau (sliceRight btτ)) left right)
       | _, _ => none) := by
    intro h hh hk_eq hhN
    subst hhN
    rfl
  exact heq ((2 * N) / 2) (by omega) (by omega) hhalf

private theorem decodeDCHistory_odd_eq (m N : ℕ) (hN : 0 < N)
    (bits : Fin (dcRedundancyBits m (2 * N + 1)) → ZMod 2) :
    decodeDCHistory m (2 * N + 1) bits =
      let raw := castBits (dcRedundancyBits_odd_len m N hN).symm bits
      let bLR := sliceLeft raw
      let brest := sliceRight raw
      let bγt := sliceLeft brest
      match decodeDCHistory m (N + 1) (sliceLeft bLR),
          decodeDCHistory m N (sliceRight bLR) with
      | some left, some right =>
          some (DCHistory.nodeOdd hN (decodeBits (sliceLeft bγt))
            (decodeBits (sliceRight bγt)) (decodeTau (sliceRight brest)) left right)
      | _, _ => none := by
  rw [decodeDCHistory]
  have hk1 : ¬ 2 * N + 1 ≤ 1 := by omega
  have he : ¬ (2 * N + 1) % 2 = 0 := by omega
  rw [dite_eq_right_of_eq_false (eq_false hk1), dite_eq_right_of_eq_false (eq_false he)]
  dsimp only
  have hhalf : (2 * N + 1) / 2 = N := by omega
  have heq : ∀ (h : ℕ) (hh : 0 < h) (hk_eq : 2 * h + 1 = 2 * N + 1) (hhN : h = N),
      (let hlen := (dcRedundancyBits_odd_len m h hh).trans
          (congrArg (dcRedundancyBits m) hk_eq)
       let raw := castBits hlen.symm bits
       let bLR := sliceLeft raw
       let brest := sliceRight raw
       let bγt := sliceLeft brest
       match decodeDCHistory m (h + 1) (sliceLeft bLR),
           decodeDCHistory m h (sliceRight bLR) with
       | some left, some right =>
           some (hk_eq ▸ DCHistory.nodeOdd hh (decodeBits (sliceLeft bγt))
             (decodeBits (sliceRight bγt)) (decodeTau (sliceRight brest)) left right)
       | _, _ => none) =
      (let raw := castBits (dcRedundancyBits_odd_len m N hN).symm bits
       let bLR := sliceLeft raw
       let brest := sliceRight raw
       let bγt := sliceLeft brest
       match decodeDCHistory m (N + 1) (sliceLeft bLR),
           decodeDCHistory m N (sliceRight bLR) with
       | some left, some right =>
           some (DCHistory.nodeOdd hN (decodeBits (sliceLeft bγt))
             (decodeBits (sliceRight bγt)) (decodeTau (sliceRight brest)) left right)
       | _, _ => none) := by
    intro h hh hk_eq hhN
    subst hhN
    rfl
  exact heq ((2 * N + 1) / 2) (by omega) (by omega) hhalf

/-- Lossless round-trip deserialization: any valid `DCHistory n` tree is uniquely recovered as
`some h` from `encodeDCHistory m h`. -/
theorem decodeDCHistory_encodeDCHistory (m : ℕ) :
    {n : ℕ} → (h : DCHistory n) → h.Valid m →
      decodeDCHistory m n (encodeDCHistory m h) = some h
  | _, .leaf, _ => by
      rw [decodeDCHistory]
      simp
  | _, .nodeEven (N := N) hN t τ left right, hval => by
      have hval' : t ≤ m * N ∧ left.Valid m ∧ right.Valid m :=
        (DCHistory.valid_nodeEven_iff m N hN t τ left right).mp hval
      rcases hval' with ⟨ht, hL_val, hR_val⟩
      have ihL := decodeDCHistory_encodeDCHistory m left hL_val
      have ihR := decodeDCHistory_encodeDCHistory m right hR_val
      rw [decodeDCHistory_even_eq m N hN]
      have hraw : castBits (dcRedundancyBits_even_len m N hN).symm
          (encodeDCHistory m (.nodeEven hN t τ left right)) =
          seqConcat (seqConcat (encodeDCHistory m left) (encodeDCHistory m right))
            (seqConcat (encodeBits (bitWidth (m * N + 1)) t) (encodeTau τ)) := by
        rw [encodeDCHistory, castBits_trans]
        ext i; simp
      dsimp only
      rw [hraw]
      simp only [sliceLeft_seqConcat, sliceRight_seqConcat, ihL, ihR,
        decodeBits_encodeBits (bitWidth_lt_pow ht), decodeTau_encodeTau τ]
  | _, .nodeOdd (N := N) hN γ t τ left right, hval => by
      have hval' : γ ≤ N + 1 ∧ t ≤ m * N ∧ left.Valid m ∧ right.Valid m :=
        (DCHistory.valid_nodeOdd_iff m N hN γ t τ left right).mp hval
      rcases hval' with ⟨hγ, ht, hL_val, hR_val⟩
      have ihL := decodeDCHistory_encodeDCHistory m left hL_val
      have ihR := decodeDCHistory_encodeDCHistory m right hR_val
      rw [decodeDCHistory_odd_eq m N hN]
      have hraw : castBits (dcRedundancyBits_odd_len m N hN).symm
          (encodeDCHistory m (.nodeOdd hN γ t τ left right)) =
          seqConcat (seqConcat (encodeDCHistory m left) (encodeDCHistory m right))
            (seqConcat (seqConcat (encodeBits (bitWidth (N + 2)) γ)
              (encodeBits (bitWidth (m * N + 1)) t)) (encodeTau τ)) := by
        rw [encodeDCHistory, castBits_trans]
        ext i; simp
      dsimp only
      rw [hraw]
      simp only [sliceLeft_seqConcat, sliceRight_seqConcat, ihL, ihR,
        decodeBits_encodeBits (bitWidth_lt_pow hγ),
        decodeBits_encodeBits (bitWidth_lt_pow ht), decodeTau_encodeTau τ]

end BitSerialization

end Papers.arxiv_2509_01240
