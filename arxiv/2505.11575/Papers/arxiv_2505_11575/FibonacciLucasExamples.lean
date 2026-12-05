module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "On Some Series Involving the Central Binomial Coefficients", arXiv:2505.11575 (v1),
   https://arxiv.org/abs/2505.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11575.FibonacciLucasSeries

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Golden-Ratio Central-Binomial Series Examples and Theorem 10 Discrepancy Witnesses

This module formalizes the source-discrepancy counterexamples for Theorem 10 and all twenty
specialized Fibonacci and Lucas golden-ratio series evaluations from Section 3 (Examples 11–13) of
Adegoke, Frontczak, and Goy (`arXiv:2505.11575v1`), proved under standard Lean axioms.

## Main declarations

* `four_mul_goldenRatio_zpow_neg_one_le_five`, `not_summable_ceil_centralBinom_div_odd_fib_neg`,
  `not_tendsto_sum_ceil_centralBinom_div_odd_fib_neg`,
  `tsum_ceil_centralBinom_div_odd_fib_m_two_ne_literal`,
  `not_tendsto_sum_Icc_floor_mul_centralBinom_fib_four`,
  `not_tendsto_sum_Icc_ceil_mul_centralBinom_fib_four`,
  `tsum_floor_mul_centralBinom_fib_eight_ne_printed`: counterexamples showing why Theorem 10
  requires $p \ge 4\alpha^{|m|}$, parity/branch handling at $\beta < 0$, $p > 4\alpha^{|m|}$ for
  the weighted series, and swapped $t^+ / t^-$ signs.
* Example 11 (`\label{Ex2}`, 8 series at $m = 1, s = 0, p \in \{8, 16\}$):
  `ex11C1`, `ex11C2`, `ex11D1`, `ex11D2`, `hasSum_ceil_centralBinom_div_eight_pow_odd_fib`
  through `tsum_floor_centralBinom_div_sixteen_pow_odd_lucas`.
* Example 12 (`\label{Ex1}`, 4 series at $m = 1, s = 0, p = 8$):
  `ex12A1`, `ex12A2`, `ex12B1`, `ex12B2`, `hasSum_ceil_centralBinom_div_eight_pow_fib` through
  `tsum_floor_centralBinom_div_eight_pow_lucas`.
* Example 13 (`\label{Ex3}`, 8 series at $m = 2, s = 0, p = 16$):
  `ex13E1`, `ex13E2`, `ex13H1Pos`, `ex13H1Neg`, `ex13H2Pos`, `ex13H2Neg`,
  `hasSum_floor_centralBinom_div_sixteen_pow_odd_fib_two_mul` through
  `tsum_ceil_centralBinom_div_sixteen_pow_lucas_two_mul`.

## Source correspondence

* Section 3, Theorem 10 (`\label{mn+s}`, pp. 7–8) discrepancy witnesses:
  `four_mul_goldenRatio_zpow_neg_one_le_five` through
  `tsum_floor_mul_centralBinom_fib_eight_ne_printed`.
* Section 3, Example 11 (`\label{Ex2}`, p. 8): `ex11C1` through
  `tsum_floor_centralBinom_div_sixteen_pow_odd_lucas`.
* Section 3, Example 12 (`\label{Ex1}`, pp. 8–9): `ex12A1` through
  `tsum_floor_centralBinom_div_eight_pow_lucas`.
* Section 3, Example 13 (`\label{Ex3}`, p. 9): `ex13E1` through
  `tsum_ceil_centralBinom_div_sixteen_pow_lucas_two_mul`.
-/

public section

noncomputable section

open Filter
open scoped Topology Real

namespace Papers.arxiv_2505_11575

/-! ### Golden-ratio algebraic helpers for Examples 11–13 -/

private lemma goldenRatio_bounds' :
    (8 : ℝ) / 5 < Real.goldenRatio ∧ Real.goldenRatio < 13 / 8 := by
  constructor <;> nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
private lemma goldenConj_eq_one_sub' : Real.goldenConj = 1 - Real.goldenRatio := by
  have hmul : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 := mul_inv_cancel₀ Real.goldenRatio_ne_zero
  rw [Real.inv_goldenRatio] at hmul; nlinarith [Real.goldenRatio_sq, hmul]
private lemma goldenConj_neg' : Real.goldenConj < 0 := by
  rw [goldenConj_eq_one_sub']; linarith [goldenRatio_bounds'.1]
private lemma abs_goldenConj' : |Real.goldenConj| = Real.goldenRatio - 1 := by
  rw [abs_of_neg goldenConj_neg', goldenConj_eq_one_sub']; ring
private lemma goldenConj_sq' : Real.goldenConj ^ 2 = 2 - Real.goldenRatio := by
  rw [goldenConj_eq_one_sub']; linear_combination Real.goldenRatio_sq
private lemma goldenRatio_pow4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
  linear_combination (Real.goldenRatio ^ 2 + Real.goldenRatio + 2) * Real.goldenRatio_sq
private lemma goldenConj_pow4 : Real.goldenConj ^ 4 = 5 - 3 * Real.goldenRatio := by
  have h1 : Real.goldenConj ^ 4 = (Real.goldenConj ^ 2) ^ 2 := by ring
  rw [h1, goldenConj_sq']; linear_combination Real.goldenRatio_sq
private lemma neg_goldenConj_mul_goldenRatio : (-Real.goldenConj) * Real.goldenRatio = 1 := by
  rw [goldenConj_eq_one_sub']; linear_combination Real.goldenRatio_sq

private lemma inv_sqrt_abs_goldenConj :
    1 / Real.sqrt |Real.goldenConj| = Real.goldenRatio / Real.sqrt Real.goldenRatio := by
  have hpos : 0 < Real.sqrt Real.goldenRatio := Real.sqrt_pos.mpr Real.goldenRatio_pos
  have hmul : Real.sqrt |Real.goldenConj| * Real.sqrt Real.goldenRatio = 1 := by
    rw [← Real.sqrt_mul (abs_nonneg _), abs_of_neg goldenConj_neg',
      neg_goldenConj_mul_goldenRatio, Real.sqrt_one]
  have h1 : Real.sqrt |Real.goldenConj| = (Real.sqrt Real.goldenRatio)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [one_div, h1, inv_inv, eq_div_iff hpos.ne', Real.mul_self_sqrt Real.goldenRatio_pos.le]

/-! ### Parameter-bound, conjugate-branch, and pairing counterexamples -/

/-- At $m = -1$ and $p = 5$, the inequality $4\alpha^m \le p$ holds. -/
theorem four_mul_goldenRatio_zpow_neg_one_le_five : 4 * Real.goldenRatio ^ (-1 : ℤ) ≤ 5 := by
  rw [zpow_neg_one, Real.inv_goldenRatio, goldenConj_eq_one_sub']; linarith [goldenRatio_bounds'.2]

private lemma four_pow_le_odd_mul_centralBinom (n : ℕ) :
    (4 : ℝ) ^ n ≤ (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
  have hnat : 2 ^ (2 * n) ≤ (2 * n + 1) * (2 * n).choose n := by
    have hle : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k ≤
        ∑ _k ∈ Finset.range (2 * n + 1), (2 * n).choose n :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa only [Nat.mul_div_right n zero_lt_two] using Nat.choose_le_middle k (2 * n)
    rwa [Nat.sum_range_choose (2 * n), Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have hcast : ((2 ^ (2 * n) : ℕ) : ℝ) ≤ (((2 * n + 1) * (2 * n).choose n : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast at hcast; rwa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hcast
private lemma six_fifths_pow_div_sq_mono {n : ℕ} (hn : 11 ≤ n) :
    ((6 : ℝ) / 5) ^ 11 / (2 * (11 : ℝ) + 1) ^ 2 ≤ ((6 : ℝ) / 5) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine ih.trans ?_
    have hk_cast : (11 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
    have hpoly : 5 * (2 * (k : ℝ) + 3) ^ 2 ≤ 6 * (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    have hpow : (0 : ℝ) < ((6 : ℝ) / 5) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpoly hpow.le
    calc ((6 : ℝ) / 5) ^ k * (2 * ((k : ℝ) + 1) + 1) ^ 2
      _ = ((6 : ℝ) / 5) ^ k * (2 * (k : ℝ) + 3) ^ 2 := by ring
      _ ≤ ((6 : ℝ) / 5) ^ k * (6 / 5 * (2 * (k : ℝ) + 1) ^ 2) := by linarith
      _ = ((6 : ℝ) / 5) ^ k * (6 / 5) * (2 * (k : ℝ) + 1) ^ 2 := by ring
private lemma not_tendsto_zero_ceil_centralBinom_div_odd_fib_neg :
    ¬ Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((5 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (-(n : ℤ)) : ℝ)) atTop (𝓝 0) := by
  intro h0
  set f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
      ((5 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (-(n : ℤ)) : ℝ)
  have hodd_lim : Tendsto (fun k : ℕ ↦ ‖f (2 * k + 1)‖) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp h0).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' zero_lt_two))
  set c : ℝ := ((6 : ℝ) / 5) ^ 11 / (2 * (11 : ℝ) + 1) ^ 2 / Real.sqrt 5
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hge : ∀ k : ℕ, 5 ≤ k → c ≤ ‖f (2 * k + 1)‖ := fun k hk ↦ by
    set n : ℕ := 2 * k + 1; have hn11 : 11 ≤ n := by omega
    have hfib : Real.goldenRatio ^ n / Real.sqrt 5 ≤ |(Int.fib (-(n : ℤ)) : ℝ)| := by
      have hbin := coe_intFib_binet (-(n : ℤ))
      rw [Real.goldenRatio_sub_goldenConj, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
        ← inv_pow, ← inv_pow, Real.inv_goldenConj, Odd.neg_pow ⟨k, rfl⟩ Real.goldenRatio,
        sub_neg_eq_add] at hbin
      have hpos : 0 < (Real.goldenRatio⁻¹ ^ n + Real.goldenRatio ^ n) / Real.sqrt 5 :=
        div_pos (add_pos (pow_pos (inv_pos.mpr Real.goldenRatio_pos) n)
          (pow_pos Real.goldenRatio_pos n)) (Real.sqrt_pos.mpr (by norm_num))
      rw [hbin, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_pos (inv_pos.mpr Real.goldenRatio_pos) n]) (Real.sqrt_nonneg 5)
    have hsign : |(-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ)| = 1 := by
      rw [neg_one_zpow_ceil_half, abs_pow, abs_neg, abs_one, one_pow]
    have hch : ((4 : ℝ) / 5) ^ n / (2 * (n : ℝ) + 1) ^ 2 ≤
        ((2 * n).choose n : ℝ) / ((5 : ℝ) ^ n * (2 * (n : ℝ) + 1)) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 := four_pow_le_odd_mul_centralBinom n
      have h4' : (4 : ℝ) ^ n * (2 * (n : ℝ) + 1) ≤
          ((2 * n).choose n : ℝ) * (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
      calc (4 : ℝ) ^ n / (5 : ℝ) ^ n * ((5 : ℝ) ^ n * (2 * (n : ℝ) + 1))
        _ = (4 : ℝ) ^ n * (2 * (n : ℝ) + 1) := by
            field_simp [pow_ne_zero n (by norm_num : (5 : ℝ) ≠ 0)]
        _ ≤ ((2 * n).choose n : ℝ) * (2 * (n : ℝ) + 1) ^ 2 := h4'
    have h65 : ((6 : ℝ) / 5) ^ n ≤ ((4 : ℝ) / 5) ^ n * Real.goldenRatio ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith [goldenRatio_bounds'.1]) n
    rw [Real.norm_eq_abs]; dsimp only [f]
    rw [abs_mul, abs_div, abs_mul, hsign, one_mul, Nat.abs_cast,
      abs_of_pos (by positivity : (0 : ℝ) < (5 : ℝ) ^ n * (2 * (n : ℝ) + 1))]
    calc c
      _ ≤ ((6 : ℝ) / 5) ^ n / (2 * (n : ℝ) + 1) ^ 2 / Real.sqrt 5 :=
          div_le_div_of_nonneg_right (six_fifths_pow_div_sq_mono hn11) (Real.sqrt_nonneg 5)
      _ ≤ (((4 : ℝ) / 5) ^ n * Real.goldenRatio ^ n) / (2 * (n : ℝ) + 1) ^ 2 / Real.sqrt 5 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h65 (by positivity))
            (Real.sqrt_nonneg 5)
      _ = ((4 : ℝ) / 5) ^ n / (2 * (n : ℝ) + 1) ^ 2 * (Real.goldenRatio ^ n / Real.sqrt 5) := by
          ring
      _ ≤ ((2 * n).choose n : ℝ) / ((5 : ℝ) ^ n * (2 * (n : ℝ) + 1)) *
            |(Int.fib (-(n : ℤ)) : ℝ)| := mul_le_mul hch hfib (by positivity) (by positivity)
  linarith [ge_of_tendsto' (hodd_lim.comp (tendsto_add_atTop_nat 5)) fun m ↦ hge (m + 5) (by omega)]

/-- At $m = -1$, $s = 0$, $p = 5$ (where $5 \ge 4\alpha^{-1}$), the ceiling-signed odd-denominator
Fibonacci series is not summable. -/
theorem not_summable_ceil_centralBinom_div_odd_fib_neg :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((5 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (-(n : ℤ)) : ℝ)) :=
  fun hs ↦ not_tendsto_zero_ceil_centralBinom_div_odd_fib_neg hs.tendsto_atTop_zero

/-- At $m = -1$, $s = 0$, $p = 5$ (where $5 \ge 4\alpha^{-1}$), the ordered partial sums of the
ceiling-signed odd-denominator Fibonacci series do not converge to any real limit. -/
theorem not_tendsto_sum_ceil_centralBinom_div_odd_fib_neg (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
          ((5 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (-(n : ℤ)) : ℝ)) atTop (𝓝 L) := by
  intro hL; refine not_tendsto_zero_ceil_centralBinom_div_odd_fib_neg ?_
  have hdiff := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  rw [sub_self] at hdiff
  exact hdiff.congr fun N ↦ by
    dsimp [Function.comp_def]; rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- At $m = 2$ and $p = 16$, the inequality $4\alpha^2 \le 16$ holds. -/
theorem four_mul_goldenRatio_sq_le_sixteen : 4 * Real.goldenRatio ^ (2 : ℤ) ≤ 16 := by
  rw [show Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]
  linarith [goldenRatio_bounds'.2]

/-- At $m = 2$, $s = 0$, $p = 16$, the ceiling-signed odd-denominator Fibonacci sum differs from
the literal real expression
using $\beta^{s - m/2} = \beta^{-1}$ because $1 / \sqrt{\beta^2} = -\beta^{-1}$. -/
theorem tsum_ceil_centralBinom_div_odd_fib_m_two_ne_literal :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (2 * (n : ℤ)) : ℝ)) ≠
      Real.sqrt (16 / 10) *
        (Real.goldenRatio ^ (-1 : ℤ) * Real.arctan (fibLucasHReal 16 2 Real.goldenRatio) -
          Real.goldenConj ^ (-1 : ℤ) * Real.arctan (fibLucasHReal 16 2 Real.goldenConj)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| ≤ 16 := by
    simpa using four_mul_goldenRatio_sq_le_sixteen
  have htsum := tsum_ceil_centralBinom_div_odd_fib_even (m := 2) 0 (by decide) hp
  simp only [add_zero, zpow_zero] at htsum
  rw [htsum, fibLucasHAbs_eq_fibLucasHReal_of_even 16 (by decide) Real.goldenRatio,
    fibLucasHAbs_eq_fibLucasHReal_of_even 16 (by decide) Real.goldenConj,
    show Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) = Real.goldenRatio by
      rw [show Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio ^ (2 : ℕ) by rfl,
        Real.sqrt_sq Real.goldenRatio_pos.le],
    show Real.sqrt (|Real.goldenConj| ^ (2 : ℤ)) = -Real.goldenConj by
      rw [show |Real.goldenConj| ^ (2 : ℤ) = |Real.goldenConj| ^ (2 : ℕ) by rfl,
        Real.sqrt_sq (abs_nonneg _), abs_of_neg goldenConj_neg']]
  have hβ_pos : 0 < fibLucasHReal 16 2 Real.goldenConj := by
    rw [fibLucasHReal_def]
    have hβ2 : 0 < Real.goldenConj ^ (2 : ℤ) := by
      rw [show Real.goldenConj ^ (2 : ℤ) = Real.goldenConj ^ (2 : ℕ) by rfl]
      exact sq_pos_of_neg goldenConj_neg'
    have hβ4 : 0 ≤ Real.goldenConj ^ (2 * (2 : ℤ)) := by
      rw [show (2 * (2 : ℤ)) = (4 : ℤ) by decide,
        show Real.goldenConj ^ (4 : ℤ) = Real.goldenConj ^ (4 : ℕ) by rfl,
        show Real.goldenConj ^ (4 : ℕ) = (Real.goldenConj ^ 2) ^ 2 by ring]
      exact sq_nonneg _
    exact div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hβ2)) (Real.sqrt_pos.mpr (by positivity))
  have harctan_pos : 0 < Real.arctan (fibLucasHReal 16 2 Real.goldenConj) := by
    simpa only [Real.arctan_zero] using Real.arctan_strictMono hβ_pos
  have hsq_pos : 0 < Real.sqrt (16 / 10) := Real.sqrt_pos.mpr (by norm_num)
  rw [show 1 / Real.goldenRatio = Real.goldenRatio ^ (-1 : ℤ) by rw [zpow_neg_one, one_div],
    show 1 / (-Real.goldenConj) = -Real.goldenConj ^ (-1 : ℤ) by
      rw [zpow_neg_one]; field_simp [Real.goldenConj_ne_zero]]
  have hb_neg_inv : 0 < -Real.goldenConj ^ (-1 : ℤ) := by
    rw [zpow_neg_one, Real.inv_goldenConj, neg_neg]; exact Real.goldenRatio_pos
  intro heq
  have hpos_prod : 0 < 2 * Real.sqrt (16 / 10) * (-Real.goldenConj ^ (-1 : ℤ)) *
      Real.arctan (fibLucasHReal 16 2 Real.goldenConj) := by positivity
  linarith

/-- Endpoint divergence of the floor-signed weighted Fibonacci series at $m = 0$, $s = 1$,
$p = 4 = 4\alpha^0$. -/
theorem not_tendsto_sum_Icc_floor_mul_centralBinom_fib_four (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n *
          (Int.fib (0 * (n : ℤ) + 1) : ℝ)) atTop (𝓝 L) := by
  have h := not_tendsto_sum_Icc_floor_mul_centralBinom_of_abs_eq_one (x := 1) (by norm_num) L
  refine fun hc ↦ h (hc.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_)
  have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
  have hfib : (Int.fib (0 * (n : ℤ) + 1) : ℝ) = 1 := by simp
  rw [hfib, h4, one_pow]; ring

/-- Endpoint divergence of the ceiling-signed weighted Fibonacci series at $m = 0$, $s = 1$,
$p = 4 = 4\alpha^0$. -/
theorem not_tendsto_sum_Icc_ceil_mul_centralBinom_fib_four (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n *
          (Int.fib (0 * (n : ℤ) + 1) : ℝ)) atTop (𝓝 L) := by
  have h := not_tendsto_sum_Icc_ceil_mul_centralBinom_of_abs_eq_one (x := 1) (by norm_num) L
  refine fun hc ↦ h (hc.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_)
  have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
  have hfib : (Int.fib (0 * (n : ℤ) + 1) : ℝ) = 1 := by simp
  rw [hfib, h4, one_pow]; ring

private lemma tsum_floor_mul_fib_eight_signs :
    0 < -(2 * Real.sqrt 5 / 5) * Real.sqrt 8 *
      (Real.goldenRatio * fibLucasTPos 8 1 Real.goldenRatio -
        Real.goldenConj * fibLucasTPos 8 1 Real.goldenConj) ∧
    -(2 * Real.sqrt 5 / 5) * Real.sqrt 8 *
      (Real.goldenRatio * fibLucasTNeg 8 1 Real.goldenRatio -
        Real.goldenConj * fibLucasTNeg 8 1 Real.goldenConj) < 0 := by
  set Rα : ℝ := Real.sqrt (8 ^ 2 + 16 * Real.goldenRatio ^ (2 : ℤ))
  set Rβ : ℝ := Real.sqrt (8 ^ 2 + 16 * Real.goldenConj ^ (2 : ℤ))
  have hRα_eq : Real.sqrt (8 ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ))) = Rα := by rfl
  have hRβ_eq : Real.sqrt (8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) = Rβ := by rfl
  have hRα_lt : Rα < 8 * Real.goldenRatio := by
    dsimp [Rα]; rw [Real.sqrt_lt' (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl]
    have hsq : (8 * Real.goldenRatio) ^ 2 = 64 * (Real.goldenRatio + 1) := by
      linear_combination 64 * Real.goldenRatio_sq
    rw [hsq, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.1]
  have hRβ_gt : 8 < Rβ := by
    dsimp [Rβ]; rw [Real.lt_sqrt (by positivity), show Real.goldenConj ^ (2 : ℤ) =
      Real.goldenConj ^ (2 : ℕ) by rfl]; nlinarith [sq_pos_of_neg goldenConj_neg']
  have hRα_gt : 10 < Rα := by
    dsimp [Rα]; rw [Real.lt_sqrt (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.1]
  have hdα_lo : 105 < 8 ^ 2 + 16 * Real.goldenRatio ^ (2 : ℤ) := by
    rw [show Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]
    linarith [goldenRatio_bounds'.1]
  have hdβ_hi : 8 ^ 2 + 16 * Real.goldenConj ^ (2 : ℤ) < 72 := by
    rw [show Real.goldenConj ^ (2 : ℤ) = Real.goldenConj ^ (2 : ℕ) by rfl, goldenConj_sq']
    linarith [goldenRatio_bounds'.1]
  have hPα_ub : Real.goldenRatio * fibLucasTPos 8 1 Real.goldenRatio < 39 / 2048 := by
    rw [fibLucasTPos_def, hRα_eq, zpow_one]
    have hsqrt_lt : Real.sqrt ((Rα + 4 * Real.goldenRatio) /
        (8 ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ))) ^ 3) < 1 / 256 := by
      have hdenα_pos : 0 < 8 ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ)) := by positivity
      rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (pow_pos hdenα_pos 3)]
      have hRα_11 : Rα < 11 := by
        dsimp [Rα]; rw [Real.sqrt_lt' (by norm_num), show Real.goldenRatio ^ (2 : ℤ) =
          Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
      have hnum : Rα + 4 * Real.goldenRatio < 35 / 2 := by linarith [hRα_11, goldenRatio_bounds'.2]
      have hlo' : (105 : ℝ) < 8 ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ)) := by
        simpa using hdα_lo
      have hpow : (105 : ℝ) ^ 3 < (8 ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ))) ^ 3 :=
        pow_lt_pow_left₀ hlo' (by norm_num) (by norm_num)
      have h1 : (35 / 2 : ℝ) < (1 / (256 : ℝ)) ^ 2 * 105 ^ 3 := by norm_num
      have hpos : (0 : ℝ) < (1 / (256 : ℝ)) ^ 2 := by positivity
      have h2 := mul_lt_mul_of_pos_left hpow hpos
      linarith
    have hm1 : 0 < 8 * Real.goldenRatio - Rα := by linarith
    have h8R : 8 * Real.goldenRatio - Rα < 3 := by linarith [goldenRatio_bounds'.2]
    have hprod1 : (8 * Real.goldenRatio - Rα) *
        Real.sqrt ((Rα + 4 * Real.goldenRatio) /
          (8 ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ))) ^ 3) < 3 * (1 / 256) := by
      nlinarith [Real.sqrt_nonneg ((Rα + 4 * Real.goldenRatio) /
        (8 ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ))) ^ 3)]
    nlinarith [goldenRatio_bounds'.2, Real.goldenRatio_pos]
  have hPβ_lb : 1 / 50 < Real.goldenConj * fibLucasTPos 8 1 Real.goldenConj := by
    rw [fibLucasTPos_def, hRβ_eq, zpow_one]
    have hnum_lb : 5 < Rβ + 4 * Real.goldenConj := by
      rw [goldenConj_eq_one_sub']; linarith [goldenRatio_bounds'.2, hRβ_gt]
    have hdenβ_pos : 0 < 8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ)) := by
      rw [show (2 * (1 : ℤ)) = (2 : ℤ) by decide, show Real.goldenConj ^ (2 : ℤ) =
        Real.goldenConj ^ (2 : ℕ) by rfl]; positivity
    have hsqrt_lb : (1 / 280 : ℝ) < Real.sqrt ((Rβ + 4 * Real.goldenConj) /
        (8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) ^ 3) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (pow_pos hdenβ_pos 3)]
      have hhi' : 8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ)) < 72 := by simpa using hdβ_hi
      have hpow : (8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) ^ 3 < 72 ^ 3 :=
        pow_lt_pow_left₀ hhi' hdenβ_pos.le (by norm_num)
      have h100 : (1 / (280 : ℝ)) ^ 2 * 72 ^ 3 < 5 := by norm_num
      have hpos : (0 : ℝ) ≤ (1 / (280 : ℝ)) ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hpow.le hpos]
    have hfac_lb : 12 < Rβ - 8 * Real.goldenConj := by
      rw [goldenConj_eq_one_sub']; linarith [goldenRatio_bounds'.1, hRβ_gt]
    have hgc_lb : 3 / 5 < -Real.goldenConj := by
      rw [goldenConj_eq_one_sub']; linarith [goldenRatio_bounds'.1]
    have hprod_lb : (12 : ℝ) * (1 / 280) < (Rβ - 8 * Real.goldenConj) *
        Real.sqrt ((Rβ + 4 * Real.goldenConj) /
          (8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) ^ 3) := by nlinarith
    have hrew : Real.goldenConj * ((8 * Real.goldenConj - Rβ) *
        Real.sqrt ((Rβ + 4 * Real.goldenConj) /
          (8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) ^ 3)) =
      (-Real.goldenConj) * ((Rβ - 8 * Real.goldenConj) *
        Real.sqrt ((Rβ + 4 * Real.goldenConj) /
          (8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) ^ 3)) := by ring
    rw [hrew]; nlinarith
  have hNα : 0 < fibLucasTNeg 8 1 Real.goldenRatio := by
    rw [fibLucasTNeg_def, hRα_eq, zpow_one]
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos
      (by linarith [hRα_gt, goldenRatio_bounds'.2]) (by positivity)))
  have hNβ : 0 < fibLucasTNeg 8 1 Real.goldenConj := by
    rw [fibLucasTNeg_def, hRβ_eq, zpow_one]
    have hf : 0 < 8 * Real.goldenConj + Rβ := by
      rw [goldenConj_eq_one_sub']; linarith [goldenRatio_bounds'.2, hRβ_gt]
    have hdenβ_pos : 0 < 8 ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ)) := by
      rw [show (2 * (1 : ℤ)) = (2 : ℤ) by decide, show Real.goldenConj ^ (2 : ℤ) =
        Real.goldenConj ^ (2 : ℕ) by rfl]; positivity
    exact mul_pos hf (Real.sqrt_pos.mpr (div_pos
      (by linarith [goldenConj_neg', hRβ_gt]) (pow_pos hdenβ_pos 3)))
  have hc : -(2 * Real.sqrt 5 / 5) * Real.sqrt 8 < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.sqrt_pos.mpr (by norm_num))
  have hn1 := mul_pos Real.goldenRatio_pos hNα
  have hn2 := mul_neg_of_neg_of_pos goldenConj_neg' hNβ
  exact ⟨mul_pos_of_neg_of_neg hc (by linarith), mul_neg_of_neg_of_pos hc (by linarith)⟩

/-- At $m = 1$, $s = 0$, $p = 8$ (where $8 > 4\alpha$), the floor-signed weighted Fibonacci series
is strictly positive and therefore unequal to the printed $t^-$ formula (which is strictly
negative). -/
theorem tsum_floor_mul_centralBinom_fib_eight_ne_printed :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.fib (n : ℤ) : ℝ)) ≠
      -(2 * Real.sqrt 5 / 5) * Real.sqrt 8 *
        (Real.goldenRatio * fibLucasTNeg 8 1 Real.goldenRatio -
          Real.goldenConj * fibLucasTNeg 8 1 Real.goldenConj) := by
  have hp : 4 * Real.goldenRatio ^ |(1 : ℤ)| < 8 := by
    simp only [abs_one, zpow_one]; linarith [goldenRatio_bounds'.2]
  have htsum := tsum_floor_mul_centralBinom_fib 1 0 hp
  simp only [one_mul, add_zero, zpow_one] at htsum
  linarith [htsum, tsum_floor_mul_fib_eight_signs.1, tsum_floor_mul_fib_eight_signs.2]

/-! ### Odd-denominator golden-ratio series at `p = 8` and `p = 16` -/

/-- Constant $C_1 = \sqrt{2 - 2\alpha + \sqrt{9 - 4\alpha}}$. -/
def ex11C1 : ℝ := Real.sqrt (2 - 2 * Real.goldenRatio + Real.sqrt (9 - 4 * Real.goldenRatio))

/-- Constant $C_2 = \sqrt{\sqrt{5 + 4\alpha} - 2\alpha}$. -/
def ex11C2 : ℝ := Real.sqrt (Real.sqrt (5 + 4 * Real.goldenRatio) - 2 * Real.goldenRatio)

/-- Constant $D_1 = \sqrt{4 - 4\alpha + \sqrt{33 - 16\alpha}}$. -/
def ex11D1 : ℝ := Real.sqrt (4 - 4 * Real.goldenRatio + Real.sqrt (33 - 16 * Real.goldenRatio))

/-- Constant $D_2 = \sqrt{\sqrt{16\alpha + 17} - 4\alpha}$. -/
def ex11D2 : ℝ := Real.sqrt (Real.sqrt (16 * Real.goldenRatio + 17) - 4 * Real.goldenRatio)

/-- Defining formula for `ex11C1`. -/
theorem ex11C1_def : ex11C1 =
    Real.sqrt (2 - 2 * Real.goldenRatio + Real.sqrt (9 - 4 * Real.goldenRatio)) := by rfl

/-- Defining formula for `ex11C2`. -/
theorem ex11C2_def : ex11C2 =
    Real.sqrt (Real.sqrt (5 + 4 * Real.goldenRatio) - 2 * Real.goldenRatio) := by rfl

/-- Defining formula for `ex11D1`. -/
theorem ex11D1_def : ex11D1 =
    Real.sqrt (4 - 4 * Real.goldenRatio + Real.sqrt (33 - 16 * Real.goldenRatio)) := by rfl

/-- Defining formula for `ex11D2`. -/
theorem ex11D2_def : ex11D2 =
    Real.sqrt (Real.sqrt (16 * Real.goldenRatio + 17) - 4 * Real.goldenRatio) := by rfl

private lemma fibLucasHAbs_eq_sqrt_rat {p : ℝ} (hp : 0 < p) {m : ℤ} {z : ℝ} (hz : z ≠ 0) :
    fibLucasHAbs p m z =
      Real.sqrt (Real.sqrt ((p / (4 * |z| ^ m)) ^ 2 + 1) - p / (4 * |z| ^ m)) := by
  have habs : 0 < |z| ^ m := zpow_pos (abs_pos.mpr hz) m
  have h2m : z ^ (2 * m) = (|z| ^ m) ^ 2 := by
    rw [← abs_zpow, sq_abs, mul_comm, zpow_mul, zpow_two, sq]
  have hrad_nn : 0 ≤ p ^ 2 + 16 * z ^ (2 * m) := by rw [h2m]; positivity
  have hsq_pos : 0 ≤ Real.sqrt (Real.sqrt ((p / (4 * |z| ^ m)) ^ 2 + 1) - p / (4 * |z| ^ m)) :=
    Real.sqrt_nonneg _
  have hrad_pos : 0 ≤ fibLucasHAbs p m z := by rw [fibLucasHAbs_def]; positivity
  refine (sq_eq_sq₀ hrad_pos hsq_pos).mp ?_
  have h1 : p / (4 * |z| ^ m) < Real.sqrt ((p / (4 * |z| ^ m)) ^ 2 + 1) := by
    rw [Real.lt_sqrt (by positivity)]; linarith
  rw [fibLucasHAbs_def, div_pow, mul_pow, Real.sq_sqrt habs.le, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (sub_nonneg.mpr h1.le)]
  have hdiff : (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p) *
      (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) - p) = 16 * (|z| ^ m) ^ 2 := by
    rw [← h2m]; linarith [Real.sq_sqrt hrad_nn]
  have hmul_ne : Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p ≠ 0 := by positivity
  have hsqrt_scale : Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) =
      4 * |z| ^ m * Real.sqrt ((p / (4 * |z| ^ m)) ^ 2 + 1) := by
    have hmul : p ^ 2 + 16 * z ^ (2 * m) =
        (4 * |z| ^ m) ^ 2 * ((p / (4 * |z| ^ m)) ^ 2 + 1) := by
      rw [h2m, div_pow]; field_simp [habs.ne']; ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hrhs : (2 : ℝ) ^ 2 * (|z| ^ m) / (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p) =
      (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) - p) / (4 * |z| ^ m) := by
    field_simp [hmul_ne, habs.ne']; linarith [hdiff]
  rw [hrhs, hsqrt_scale, show (4 * |z| ^ m * Real.sqrt ((p / (4 * |z| ^ m)) ^ 2 + 1) - p) /
      (4 * |z| ^ m) = Real.sqrt ((p / (4 * |z| ^ m)) ^ 2 + 1) - p / (4 * |z| ^ m) by
    field_simp [habs.ne']]

private lemma ex11_h_alpha_8 : fibLucasHAbs 8 1 Real.goldenRatio = ex11C1 := by
  rw [fibLucasHAbs_eq_sqrt_rat (by norm_num) Real.goldenRatio_ne_zero, ex11C1_def]
  have hdiv : (8 : ℝ) / (4 * |Real.goldenRatio| ^ (1 : ℤ)) = 2 * Real.goldenRatio - 2 := by
    rw [zpow_one, abs_of_pos Real.goldenRatio_pos, div_eq_iff (by positivity)]
    linear_combination -8 * Real.goldenRatio_sq
  have hsq : (2 * Real.goldenRatio - 2) ^ 2 + 1 = 9 - 4 * Real.goldenRatio := by
    linear_combination 4 * Real.goldenRatio_sq
  rw [hdiv, hsq]; ring_nf
private lemma ex11_h_beta_8 : fibLucasHAbs 8 1 Real.goldenConj = ex11C2 := by
  rw [fibLucasHAbs_eq_sqrt_rat (by norm_num) Real.goldenConj_ne_zero, ex11C2_def]
  have hdiv : (8 : ℝ) / (4 * |Real.goldenConj| ^ (1 : ℤ)) = 2 * Real.goldenRatio := by
    rw [zpow_one, abs_of_neg goldenConj_neg',
      div_eq_iff (mul_ne_zero (by norm_num) (neg_ne_zero.mpr Real.goldenConj_ne_zero))]
    linear_combination -8 * neg_goldenConj_mul_goldenRatio
  have hsq : (2 * Real.goldenRatio) ^ 2 + 1 = 5 + 4 * Real.goldenRatio := by
    linear_combination 4 * Real.goldenRatio_sq
  rw [hdiv, hsq]
private lemma ex11_h_alpha_16 : fibLucasHAbs 16 1 Real.goldenRatio = ex11D1 := by
  rw [fibLucasHAbs_eq_sqrt_rat (by norm_num) Real.goldenRatio_ne_zero, ex11D1_def]
  have hdiv : (16 : ℝ) / (4 * |Real.goldenRatio| ^ (1 : ℤ)) = 4 * Real.goldenRatio - 4 := by
    rw [zpow_one, abs_of_pos Real.goldenRatio_pos, div_eq_iff (by positivity)]
    linear_combination -16 * Real.goldenRatio_sq
  have hsq : (4 * Real.goldenRatio - 4) ^ 2 + 1 = 33 - 16 * Real.goldenRatio := by
    linear_combination 16 * Real.goldenRatio_sq
  rw [hdiv, hsq]; ring_nf
private lemma ex11_h_beta_16 : fibLucasHAbs 16 1 Real.goldenConj = ex11D2 := by
  rw [fibLucasHAbs_eq_sqrt_rat (by norm_num) Real.goldenConj_ne_zero, ex11D2_def]
  have hdiv : (16 : ℝ) / (4 * |Real.goldenConj| ^ (1 : ℤ)) = 4 * Real.goldenRatio := by
    rw [zpow_one, abs_of_neg goldenConj_neg',
      div_eq_iff (mul_ne_zero (by norm_num) (neg_ne_zero.mpr Real.goldenConj_ne_zero))]
    linear_combination -16 * neg_goldenConj_mul_goldenRatio
  have hsq : (4 * Real.goldenRatio) ^ 2 + 1 = 16 * Real.goldenRatio + 17 := by
    linear_combination 16 * Real.goldenRatio_sq
  rw [hdiv, hsq]

private lemma ex11_eight_prefactor_fib :
    Real.sqrt (8 / 10) * (1 / Real.sqrt Real.goldenRatio) =
      2 * Real.sqrt 5 / (5 * Real.sqrt Real.goldenRatio) := by
  have h1 : Real.sqrt (8 / 10) = 2 * Real.sqrt 5 / 5 := by
    rw [show (8 : ℝ) / 10 = (2 / 5) ^ 2 * 5 by norm_num, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num)]; ring
  rw [h1]; ring
private lemma ex11_eight_prefactor_lucas :
    Real.sqrt (8 / 2) * (1 / Real.sqrt Real.goldenRatio) = 2 / Real.sqrt Real.goldenRatio := by
  rw [show (8 : ℝ) / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
private lemma ex11_sixteen_prefactor_fib :
    Real.sqrt (16 / 10) * (1 / Real.sqrt Real.goldenRatio) =
      2 * Real.sqrt 10 / (5 * Real.sqrt Real.goldenRatio) := by
  have h1 : Real.sqrt (16 / 10) = 2 * Real.sqrt 10 / 5 := by
    rw [show (16 : ℝ) / 10 = (2 / 5) ^ 2 * 10 by norm_num, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num)]; ring
  rw [h1]; ring
private lemma ex11_sixteen_prefactor_lucas :
    Real.sqrt (16 / 2) * (1 / Real.sqrt Real.goldenRatio) =
      2 * Real.sqrt 2 / Real.sqrt Real.goldenRatio := by
  have h1 : Real.sqrt (16 / 2) = 2 * Real.sqrt 2 := by
    rw [show (16 : ℝ) / 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num)]
  rw [h1]; ring

private lemma ex11_term_eq (p n : ℕ) (ω : ℕ → ℝ) (F : ℤ → ℤ) :
    ω n * ((2 * n).choose n : ℝ) / ((p : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (F (n : ℤ) : ℝ) =
      ω n * ((2 * n).choose n : ℝ) / ((p : ℝ) ^ n * (2 * (n : ℝ) + 1)) *
        (F (1 * (n : ℤ) + 0) : ℝ) := by simp only [one_mul, add_zero]
private lemma ex11_hp8 : 4 * Real.goldenRatio ^ |(1 : ℤ)| ≤ 8 := by
  rw [abs_one, zpow_one]; linarith [goldenRatio_bounds'.2]
private lemma ex11_hp16 : 4 * Real.goldenRatio ^ |(1 : ℤ)| ≤ 16 := by
  rw [abs_one, zpow_one]; linarith [goldenRatio_bounds'.2]
private lemma ex11_lin_sub (c x y : ℝ) :
    c * (1 / Real.sqrt Real.goldenRatio * x - Real.goldenRatio / Real.sqrt Real.goldenRatio * y) =
      c * (1 / Real.sqrt Real.goldenRatio) * (x - Real.goldenRatio * y) := by ring
private lemma ex11_lin_add (c x y : ℝ) :
    c * (1 / Real.sqrt Real.goldenRatio * x + Real.goldenRatio / Real.sqrt Real.goldenRatio * y) =
      c * (1 / Real.sqrt Real.goldenRatio) * (x + Real.goldenRatio * y) := by ring

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil}
\binom{2n}{n}}{2^{3n}(2n+1)} F_n = \frac{2\sqrt{5}}{5\sqrt{\alpha}}
(\arctan C_1 - \alpha \mathrm{artanh} C_2)$. -/
theorem hasSum_ceil_centralBinom_div_eight_pow_odd_fib :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (n : ℤ) : ℝ))
      (2 * Real.sqrt 5 / (5 * Real.sqrt Real.goldenRatio) *
        (Real.arctan ex11C1 - Real.goldenRatio * Real.artanh ex11C2)) := by
  have h := (hasSum_ceil_centralBinom_div_odd_fib_odd (m := 1) 0 (by decide) ex11_hp8).congr_fun
    fun n ↦ ex11_term_eq 8 n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.fib
  simp only [zpow_zero, zpow_one] at h
  rwa [ex11_h_alpha_8, ex11_h_beta_8, inv_sqrt_abs_goldenConj, ex11_lin_sub,
    ex11_eight_prefactor_fib] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_eight_pow_odd_fib`. -/
theorem tsum_ceil_centralBinom_div_eight_pow_odd_fib :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (n : ℤ) : ℝ)) =
      2 * Real.sqrt 5 / (5 * Real.sqrt Real.goldenRatio) *
        (Real.arctan ex11C1 - Real.goldenRatio * Real.artanh ex11C2) :=
  hasSum_ceil_centralBinom_div_eight_pow_odd_fib.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil} \binom{2n}{n}}
{2^{3n}(2n+1)} L_n = \frac{2}{\sqrt{\alpha}} (\arctan C_1 + \alpha \mathrm{artanh} C_2)$. -/
theorem hasSum_ceil_centralBinom_div_eight_pow_odd_lucas :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (n : ℤ) : ℝ))
      (2 / Real.sqrt Real.goldenRatio *
        (Real.arctan ex11C1 + Real.goldenRatio * Real.artanh ex11C2)) := by
  have h := (hasSum_ceil_centralBinom_div_odd_lucas_odd (m := 1) 0 (by decide) ex11_hp8).congr_fun
    fun n ↦ ex11_term_eq 8 n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.lucas
  simp only [zpow_zero, zpow_one] at h
  rwa [ex11_h_alpha_8, ex11_h_beta_8, inv_sqrt_abs_goldenConj, ex11_lin_add,
    ex11_eight_prefactor_lucas] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_eight_pow_odd_lucas`. -/
theorem tsum_ceil_centralBinom_div_eight_pow_odd_lucas :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (n : ℤ) : ℝ)) =
      2 / Real.sqrt Real.goldenRatio *
        (Real.arctan ex11C1 + Real.goldenRatio * Real.artanh ex11C2) :=
  hasSum_ceil_centralBinom_div_eight_pow_odd_lucas.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor}
\binom{2n}{n}}{2^{3n}(2n+1)} F_n = \frac{2\sqrt{5}}{5\sqrt{\alpha}}
(\mathrm{artanh} C_1 - \alpha \arctan C_2)$. -/
theorem hasSum_floor_centralBinom_div_eight_pow_odd_fib :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (n : ℤ) : ℝ))
      (2 * Real.sqrt 5 / (5 * Real.sqrt Real.goldenRatio) *
        (Real.artanh ex11C1 - Real.goldenRatio * Real.arctan ex11C2)) := by
  have h := (hasSum_floor_centralBinom_div_odd_fib_odd (m := 1) 0 (by decide) ex11_hp8).congr_fun
    fun n ↦ ex11_term_eq 8 n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.fib
  simp only [zpow_zero, zpow_one] at h
  rwa [ex11_h_alpha_8, ex11_h_beta_8, inv_sqrt_abs_goldenConj, ex11_lin_sub,
    ex11_eight_prefactor_fib] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_eight_pow_odd_fib`. -/
theorem tsum_floor_centralBinom_div_eight_pow_odd_fib :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (n : ℤ) : ℝ)) =
      2 * Real.sqrt 5 / (5 * Real.sqrt Real.goldenRatio) *
        (Real.artanh ex11C1 - Real.goldenRatio * Real.arctan ex11C2) :=
  hasSum_floor_centralBinom_div_eight_pow_odd_fib.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor} \binom{2n}{n}}
{2^{3n}(2n+1)} L_n = \frac{2}{\sqrt{\alpha}} (\mathrm{artanh} C_1 + \alpha \arctan C_2)$. -/
theorem hasSum_floor_centralBinom_div_eight_pow_odd_lucas :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (n : ℤ) : ℝ))
      (2 / Real.sqrt Real.goldenRatio *
        (Real.artanh ex11C1 + Real.goldenRatio * Real.arctan ex11C2)) := by
  have h := (hasSum_floor_centralBinom_div_odd_lucas_odd (m := 1) 0 (by decide) ex11_hp8).congr_fun
    fun n ↦ ex11_term_eq 8 n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.lucas
  simp only [zpow_zero, zpow_one] at h
  rwa [ex11_h_alpha_8, ex11_h_beta_8, inv_sqrt_abs_goldenConj, ex11_lin_add,
    ex11_eight_prefactor_lucas] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_eight_pow_odd_lucas`. -/
theorem tsum_floor_centralBinom_div_eight_pow_odd_lucas :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (n : ℤ) : ℝ)) =
      2 / Real.sqrt Real.goldenRatio *
        (Real.artanh ex11C1 + Real.goldenRatio * Real.arctan ex11C2) :=
  hasSum_floor_centralBinom_div_eight_pow_odd_lucas.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil}
\binom{2n}{n}}{2^{4n}(2n+1)} F_n = \frac{2\sqrt{10}}{5\sqrt{\alpha}}
(\arctan D_1 - \alpha \mathrm{artanh} D_2)$. -/
theorem hasSum_ceil_centralBinom_div_sixteen_pow_odd_fib :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (n : ℤ) : ℝ))
      (2 * Real.sqrt 10 / (5 * Real.sqrt Real.goldenRatio) *
        (Real.arctan ex11D1 - Real.goldenRatio * Real.artanh ex11D2)) := by
  have h := (hasSum_ceil_centralBinom_div_odd_fib_odd (m := 1) 0 (by decide) ex11_hp16).congr_fun
    fun n ↦ ex11_term_eq 16 n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.fib
  simp only [zpow_zero, zpow_one] at h
  rwa [ex11_h_alpha_16, ex11_h_beta_16, inv_sqrt_abs_goldenConj, ex11_lin_sub,
    ex11_sixteen_prefactor_fib] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_sixteen_pow_odd_fib`. -/
theorem tsum_ceil_centralBinom_div_sixteen_pow_odd_fib :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (n : ℤ) : ℝ)) =
      2 * Real.sqrt 10 / (5 * Real.sqrt Real.goldenRatio) *
        (Real.arctan ex11D1 - Real.goldenRatio * Real.artanh ex11D2) :=
  hasSum_ceil_centralBinom_div_sixteen_pow_odd_fib.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil} \binom{2n}{n}}
{2^{4n}(2n+1)} L_n = \frac{2\sqrt{2}}{\sqrt{\alpha}} (\arctan D_1 + \alpha \mathrm{artanh} D_2)$. -/
theorem hasSum_ceil_centralBinom_div_sixteen_pow_odd_lucas :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (n : ℤ) : ℝ))
      (2 * Real.sqrt 2 / Real.sqrt Real.goldenRatio *
        (Real.arctan ex11D1 + Real.goldenRatio * Real.artanh ex11D2)) := by
  have h := (hasSum_ceil_centralBinom_div_odd_lucas_odd (m := 1) 0 (by decide) ex11_hp16).congr_fun
    fun n ↦ ex11_term_eq 16 n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.lucas
  simp only [zpow_zero, zpow_one] at h
  rwa [ex11_h_alpha_16, ex11_h_beta_16, inv_sqrt_abs_goldenConj, ex11_lin_add,
    ex11_sixteen_prefactor_lucas] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_sixteen_pow_odd_lucas`. -/
theorem tsum_ceil_centralBinom_div_sixteen_pow_odd_lucas :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (n : ℤ) : ℝ)) =
      2 * Real.sqrt 2 / Real.sqrt Real.goldenRatio *
        (Real.arctan ex11D1 + Real.goldenRatio * Real.artanh ex11D2) :=
  hasSum_ceil_centralBinom_div_sixteen_pow_odd_lucas.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor}
\binom{2n}{n}}{2^{4n}(2n+1)} F_n = \frac{2\sqrt{10}}{5\sqrt{\alpha}}
(\mathrm{artanh} D_1 - \alpha \arctan D_2)$. -/
theorem hasSum_floor_centralBinom_div_sixteen_pow_odd_fib :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (n : ℤ) : ℝ))
      (2 * Real.sqrt 10 / (5 * Real.sqrt Real.goldenRatio) *
        (Real.artanh ex11D1 - Real.goldenRatio * Real.arctan ex11D2)) := by
  have h := (hasSum_floor_centralBinom_div_odd_fib_odd (m := 1) 0 (by decide) ex11_hp16).congr_fun
    fun n ↦ ex11_term_eq 16 n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.fib
  simp only [zpow_zero, zpow_one] at h
  rwa [ex11_h_alpha_16, ex11_h_beta_16, inv_sqrt_abs_goldenConj, ex11_lin_sub,
    ex11_sixteen_prefactor_fib] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_sixteen_pow_odd_fib`. -/
theorem tsum_floor_centralBinom_div_sixteen_pow_odd_fib :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (n : ℤ) : ℝ)) =
      2 * Real.sqrt 10 / (5 * Real.sqrt Real.goldenRatio) *
        (Real.artanh ex11D1 - Real.goldenRatio * Real.arctan ex11D2) :=
  hasSum_floor_centralBinom_div_sixteen_pow_odd_fib.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor} \binom{2n}{n}}
{2^{4n}(2n+1)} L_n = \frac{2\sqrt{2}}{\sqrt{\alpha}} (\mathrm{artanh} D_1 + \alpha \arctan D_2)$. -/
theorem hasSum_floor_centralBinom_div_sixteen_pow_odd_lucas :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (n : ℤ) : ℝ))
      (2 * Real.sqrt 2 / Real.sqrt Real.goldenRatio *
        (Real.artanh ex11D1 + Real.goldenRatio * Real.arctan ex11D2)) := by
  have h := (hasSum_floor_centralBinom_div_odd_lucas_odd (m := 1) 0 (by decide) ex11_hp16).congr_fun
    fun n ↦ ex11_term_eq 16 n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.lucas
  simp only [zpow_zero, zpow_one] at h
  rwa [ex11_h_alpha_16, ex11_h_beta_16, inv_sqrt_abs_goldenConj, ex11_lin_add,
    ex11_sixteen_prefactor_lucas] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_sixteen_pow_odd_lucas`. -/
theorem tsum_floor_centralBinom_div_sixteen_pow_odd_lucas :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (n : ℤ) : ℝ)) =
      2 * Real.sqrt 2 / Real.sqrt Real.goldenRatio *
        (Real.artanh ex11D1 + Real.goldenRatio * Real.arctan ex11D2) :=
  hasSum_floor_centralBinom_div_sixteen_pow_odd_lucas.tsum_eq

/-! ### Unweighted golden-ratio series at `p = 8` -/

/-- Constant $A_1 = \sqrt{\sqrt{29(6-\alpha)} + 1 - 5\alpha}$. -/
def ex12A1 : ℝ := Real.sqrt (Real.sqrt (29 * (6 - Real.goldenRatio)) + 1 - 5 * Real.goldenRatio)

/-- Constant $A_2 = \sqrt{\sqrt{29(5+\alpha)} + 5\alpha - 4}$. -/
def ex12A2 : ℝ := Real.sqrt (Real.sqrt (29 * (5 + Real.goldenRatio)) + 5 * Real.goldenRatio - 4)

/-- Constant $B_1 = \sqrt{\sqrt{29(6-\alpha)} + 5\alpha - 1}$. -/
def ex12B1 : ℝ := Real.sqrt (Real.sqrt (29 * (6 - Real.goldenRatio)) + 5 * Real.goldenRatio - 1)

/-- Constant $B_2 = \sqrt{\sqrt{29(5+\alpha)} + 4 - 5\alpha}$. -/
def ex12B2 : ℝ := Real.sqrt (Real.sqrt (29 * (5 + Real.goldenRatio)) + 4 - 5 * Real.goldenRatio)

/-- Defining formula for `ex12A1`. -/
theorem ex12A1_def : ex12A1 =
    Real.sqrt (Real.sqrt (29 * (6 - Real.goldenRatio)) + 1 - 5 * Real.goldenRatio) := by rfl

/-- Defining formula for `ex12A2`. -/
theorem ex12A2_def : ex12A2 =
    Real.sqrt (Real.sqrt (29 * (5 + Real.goldenRatio)) + 5 * Real.goldenRatio - 4) := by rfl

/-- Defining formula for `ex12B1`. -/
theorem ex12B1_def : ex12B1 =
    Real.sqrt (Real.sqrt (29 * (6 - Real.goldenRatio)) + 5 * Real.goldenRatio - 1) := by rfl

/-- Defining formula for `ex12B2`. -/
theorem ex12B2_def : ex12B2 =
    Real.sqrt (Real.sqrt (29 * (5 + Real.goldenRatio)) + 4 - 5 * Real.goldenRatio) := by rfl

private lemma ex12_rad_alpha :
    (8 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ)) = 16 * (5 + Real.goldenRatio) := by
  rw [show (2 * (1 : ℤ)) = (2 : ℤ) by decide, show Real.goldenRatio ^ (2 : ℤ) =
    Real.goldenRatio ^ (2 : ℕ) by rfl]; linear_combination 16 * Real.goldenRatio_sq
private lemma ex12_rad_beta :
    (8 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ)) = 16 * (6 - Real.goldenRatio) := by
  rw [show (2 * (1 : ℤ)) = (2 : ℤ) by decide, show Real.goldenConj ^ (2 : ℤ) =
    Real.goldenConj ^ (2 : ℕ) by rfl, goldenConj_sq']; ring
private lemma ex12_norm_prod : (5 + Real.goldenRatio) * (6 - Real.goldenRatio) = 29 := by
  linear_combination -Real.goldenRatio_sq
private lemma sqrt_sixteen_eq_four : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma ex12_sqrt_five_add :
    (6 - Real.goldenRatio) * Real.sqrt (5 + Real.goldenRatio) =
      Real.sqrt (29 * (6 - Real.goldenRatio)) := by
  have h1 : 0 ≤ 6 - Real.goldenRatio := by linarith [goldenRatio_bounds'.2]
  rw [← Real.sqrt_sq h1, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1]
  congr 1
  linear_combination -(6 - Real.goldenRatio) * Real.goldenRatio_sq
private lemma ex12_sqrt_six_sub :
    (5 + Real.goldenRatio) * Real.sqrt (6 - Real.goldenRatio) =
      Real.sqrt (29 * (5 + Real.goldenRatio)) := by
  have h1 : 0 ≤ 5 + Real.goldenRatio := by linarith [goldenRatio_bounds'.1]
  rw [← Real.sqrt_sq h1, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1]
  congr 1
  linear_combination -(5 + Real.goldenRatio) * Real.goldenRatio_sq
private lemma ex12_r_alpha (sgn : ℝ) (hc : sgn = 1 ∨ sgn = -1) :
    Real.sqrt 8 * Real.sqrt ((Real.sqrt ((8 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ))) +
        sgn * (4 * Real.goldenRatio ^ (1 : ℤ))) /
        ((8 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ)))) =
      Real.sqrt 58 / 29 *
        Real.sqrt (Real.sqrt (29 * (6 - Real.goldenRatio)) + sgn * (5 * Real.goldenRatio - 1)) := by
  have h5p : 0 < 5 + Real.goldenRatio := by linarith [goldenRatio_bounds'.1]
  have h6m : 0 < 6 - Real.goldenRatio := by linarith [goldenRatio_bounds'.2]
  have h29 : (5 * Real.goldenRatio - 1) ^ 2 < 29 * (6 - Real.goldenRatio) := by
    nlinarith [goldenRatio_bounds'.1, goldenRatio_bounds'.2, Real.goldenRatio_sq]
  have hrad_gt : |5 * Real.goldenRatio - 1| < Real.sqrt (29 * (6 - Real.goldenRatio)) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; exact h29
  have hnn : 0 ≤ Real.sqrt (29 * (6 - Real.goldenRatio)) + sgn * (5 * Real.goldenRatio - 1) := by
    rcases hc with rfl | rfl <;> linarith [abs_lt.mp hrad_gt]
  have hrad_nn : 0 ≤ (Real.sqrt ((8 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ))) +
      sgn * (4 * Real.goldenRatio ^ (1 : ℤ))) /
      ((8 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (1 : ℤ))) := by
    rw [ex12_rad_alpha, zpow_one, Real.sqrt_mul (by norm_num), sqrt_sixteen_eq_four]
    have hgt : Real.goldenRatio < Real.sqrt (5 + Real.goldenRatio) := by
      rw [Real.lt_sqrt Real.goldenRatio_pos.le]; linarith [Real.goldenRatio_sq]
    rcases hc with rfl | rfl
    · positivity
    · exact div_nonneg (by linarith) (by positivity)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad_nn,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt hnn, ex12_rad_alpha, zpow_one,
    show Real.sqrt (16 * (5 + Real.goldenRatio)) = 4 * Real.sqrt (5 + Real.goldenRatio) by
      rw [Real.sqrt_mul (by norm_num), sqrt_sixteen_eq_four]]
  have hmul : (6 - Real.goldenRatio) / 29 = 1 / (5 + Real.goldenRatio) := by
    rw [div_eq_div_iff (by norm_num) h5p.ne']; linear_combination -Real.goldenRatio_sq
  have h5a : (6 - Real.goldenRatio) * Real.goldenRatio = 5 * Real.goldenRatio - 1 := by
    linear_combination -Real.goldenRatio_sq
  calc 8 * ((4 * Real.sqrt (5 + Real.goldenRatio) + sgn * (4 * Real.goldenRatio)) /
        (16 * (5 + Real.goldenRatio)))
    _ = 2 * (Real.sqrt (5 + Real.goldenRatio) + sgn * Real.goldenRatio) /
          (5 + Real.goldenRatio) := by
        rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (by norm_num) h5p.ne') h5p.ne']; ring
    _ = 2 * (Real.sqrt (5 + Real.goldenRatio) + sgn * Real.goldenRatio) *
          ((6 - Real.goldenRatio) / 29) := by rw [div_eq_mul_one_div, hmul]
    _ = 2 / 29 * ((6 - Real.goldenRatio) * Real.sqrt (5 + Real.goldenRatio) +
          sgn * ((6 - Real.goldenRatio) * Real.goldenRatio)) := by ring
    _ = 58 / 29 ^ 2 *
          (Real.sqrt (29 * (6 - Real.goldenRatio)) + sgn * (5 * Real.goldenRatio - 1)) := by
        rw [ex12_sqrt_five_add, h5a]; ring
private lemma ex12_r_beta (sgn : ℝ) (hc : sgn = 1 ∨ sgn = -1) :
    Real.sqrt 8 * Real.sqrt ((Real.sqrt ((8 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) +
        sgn * (4 * Real.goldenConj ^ (1 : ℤ))) /
        ((8 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ)))) =
      Real.sqrt 58 / 29 *
        Real.sqrt (Real.sqrt (29 * (5 + Real.goldenRatio)) + sgn * (4 - 5 * Real.goldenRatio)) := by
  have h5p : 0 < 5 + Real.goldenRatio := by linarith [goldenRatio_bounds'.1]
  have h6m : 0 < 6 - Real.goldenRatio := by linarith [goldenRatio_bounds'.2]
  have h29 : (4 - 5 * Real.goldenRatio) ^ 2 < 29 * (5 + Real.goldenRatio) := by
    nlinarith [goldenRatio_bounds'.1, goldenRatio_bounds'.2, Real.goldenRatio_sq]
  have hrad_gt : |4 - 5 * Real.goldenRatio| < Real.sqrt (29 * (5 + Real.goldenRatio)) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; exact h29
  have hnn : 0 ≤ Real.sqrt (29 * (5 + Real.goldenRatio)) + sgn * (4 - 5 * Real.goldenRatio) := by
    rcases hc with rfl | rfl <;> linarith [abs_lt.mp hrad_gt]
  have hrad_nn : 0 ≤ (Real.sqrt ((8 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) +
      sgn * (4 * Real.goldenConj ^ (1 : ℤ))) /
      ((8 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (1 : ℤ))) := by
    rw [ex12_rad_beta, zpow_one, Real.sqrt_mul (by norm_num), sqrt_sixteen_eq_four]
    have hgt : |Real.goldenConj| < Real.sqrt (6 - Real.goldenRatio) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs, goldenConj_sq']; linarith [goldenRatio_bounds'.1]
    rcases hc with rfl | rfl <;> exact div_nonneg
      (by linarith [abs_lt.mp hgt]) (by positivity)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad_nn,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt hnn, ex12_rad_beta, zpow_one,
    show Real.sqrt (16 * (6 - Real.goldenRatio)) = 4 * Real.sqrt (6 - Real.goldenRatio) by
      rw [Real.sqrt_mul (by norm_num), sqrt_sixteen_eq_four]]
  have hmul : (5 + Real.goldenRatio) / 29 = 1 / (6 - Real.goldenRatio) := by
    rw [div_eq_div_iff (by norm_num) h6m.ne']; linear_combination -Real.goldenRatio_sq
  have h5b : (5 + Real.goldenRatio) * Real.goldenConj = 4 - 5 * Real.goldenRatio := by
    rw [goldenConj_eq_one_sub']; linear_combination -Real.goldenRatio_sq
  calc 8 * ((4 * Real.sqrt (6 - Real.goldenRatio) + sgn * (4 * Real.goldenConj)) /
        (16 * (6 - Real.goldenRatio)))
    _ = 2 * (Real.sqrt (6 - Real.goldenRatio) + sgn * Real.goldenConj) /
          (6 - Real.goldenRatio) := by
        rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (by norm_num) h6m.ne') h6m.ne']; ring
    _ = 2 * (Real.sqrt (6 - Real.goldenRatio) + sgn * Real.goldenConj) *
          ((5 + Real.goldenRatio) / 29) := by rw [div_eq_mul_one_div, hmul]
    _ = 2 / 29 * ((5 + Real.goldenRatio) * Real.sqrt (6 - Real.goldenRatio) +
          sgn * ((5 + Real.goldenRatio) * Real.goldenConj)) := by ring
    _ = 58 / 29 ^ 2 *
          (Real.sqrt (29 * (5 + Real.goldenRatio)) + sgn * (4 - 5 * Real.goldenRatio)) := by
        rw [ex12_sqrt_six_sub, h5b]; ring

private lemma ex12_rneg_alpha :
    Real.sqrt 8 * fibLucasRNeg 8 1 Real.goldenRatio = Real.sqrt 58 / 29 * ex12A1 := by
  have h := ex12_r_alpha (-1) (Or.inr rfl)
  rw [fibLucasRNeg_def, ex12A1_def]; convert h using 2 <;> ring_nf
private lemma ex12_rneg_beta :
    Real.sqrt 8 * fibLucasRNeg 8 1 Real.goldenConj = Real.sqrt 58 / 29 * ex12A2 := by
  have h := ex12_r_beta (-1) (Or.inr rfl)
  rw [fibLucasRNeg_def, ex12A2_def]; convert h using 2 <;> ring_nf
private lemma ex12_rpos_alpha :
    Real.sqrt 8 * fibLucasRPos 8 1 Real.goldenRatio = Real.sqrt 58 / 29 * ex12B1 := by
  have h := ex12_r_alpha 1 (Or.inl rfl)
  rw [fibLucasRPos_def, ex12B1_def]; convert h using 2 <;> ring_nf
private lemma ex12_rpos_beta :
    Real.sqrt 8 * fibLucasRPos 8 1 Real.goldenConj = Real.sqrt 58 / 29 * ex12B2 := by
  have h := ex12_r_beta 1 (Or.inl rfl)
  rw [fibLucasRPos_def, ex12B2_def]; convert h using 2 <;> ring_nf

private lemma ex12_unweighted_term_eq (n : ℕ) (ω : ℕ → ℝ) (F : ℤ → ℤ) :
    ω n * ((2 * n).choose n : ℝ) / (8 : ℝ) ^ n * (F (n : ℤ) : ℝ) =
      ω n * ((2 * n).choose n : ℝ) / (8 : ℝ) ^ n * (F (1 * (n : ℤ) + 0) : ℝ) := by
  simp only [one_mul, add_zero]
private lemma ex12_fib_scale (X Y : ℝ) :
    Real.sqrt (8 / 5) * (X - Y) =
      Real.sqrt 290 / 145 * ((Real.sqrt 8 * X) * (29 / Real.sqrt 58) -
        (Real.sqrt 8 * Y) * (29 / Real.sqrt 58)) := by
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h58 : Real.sqrt 58 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h290 : Real.sqrt 290 = Real.sqrt 5 * Real.sqrt 58 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h85 : Real.sqrt (8 / 5) = Real.sqrt 8 / Real.sqrt 5 := by rw [Real.sqrt_div (by norm_num)]
  rw [h290, h85]; field_simp [h5, h58]; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil} \binom{2n}{n}}
{2^{3n}} F_n = \frac{\sqrt{290}}{145} (A_1 - A_2)$. -/
theorem hasSum_ceil_centralBinom_div_eight_pow_fib :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.fib (n : ℤ) : ℝ)) (Real.sqrt 290 / 145 * (ex12A1 - ex12A2)) := by
  have hp : 4 * Real.goldenRatio ^ |(1 : ℤ)| < 8 := by
    rw [abs_one, zpow_one]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_ceil_centralBinom_fib 1 0 hp).congr_fun
    fun n ↦ ex12_unweighted_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.fib
  simp only [zpow_zero, one_mul] at h
  rw [ex12_fib_scale, ex12_rneg_alpha, ex12_rneg_beta] at h
  have h58 : Real.sqrt 58 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rwa [show Real.sqrt 290 / 145 * (Real.sqrt 58 / 29 * ex12A1 * (29 / Real.sqrt 58) -
        Real.sqrt 58 / 29 * ex12A2 * (29 / Real.sqrt 58)) =
      Real.sqrt 290 / 145 * (ex12A1 - ex12A2) by field_simp [h58]] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_eight_pow_fib`. -/
theorem tsum_ceil_centralBinom_div_eight_pow_fib :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.fib (n : ℤ) : ℝ)) = Real.sqrt 290 / 145 * (ex12A1 - ex12A2) :=
  hasSum_ceil_centralBinom_div_eight_pow_fib.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil} \binom{2n}{n}}
{2^{3n}} L_n = \frac{\sqrt{58}}{29} (A_1 + A_2)$. -/
theorem hasSum_ceil_centralBinom_div_eight_pow_lucas :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.lucas (n : ℤ) : ℝ)) (Real.sqrt 58 / 29 * (ex12A1 + ex12A2)) := by
  have hp : 4 * Real.goldenRatio ^ |(1 : ℤ)| < 8 := by
    rw [abs_one, zpow_one]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_ceil_centralBinom_lucas 1 0 hp).congr_fun
    fun n ↦ ex12_unweighted_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.lucas
  simp only [zpow_zero, one_mul] at h
  rwa [mul_add, ex12_rneg_alpha, ex12_rneg_beta, ← mul_add] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_eight_pow_lucas`. -/
theorem tsum_ceil_centralBinom_div_eight_pow_lucas :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.lucas (n : ℤ) : ℝ)) = Real.sqrt 58 / 29 * (ex12A1 + ex12A2) :=
  hasSum_ceil_centralBinom_div_eight_pow_lucas.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor} \binom{2n}{n}}
{2^{3n}} F_n = \frac{\sqrt{290}}{145} (B_1 - B_2)$. -/
theorem hasSum_floor_centralBinom_div_eight_pow_fib :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.fib (n : ℤ) : ℝ)) (Real.sqrt 290 / 145 * (ex12B1 - ex12B2)) := by
  have hp : 4 * Real.goldenRatio ^ |(1 : ℤ)| < 8 := by
    rw [abs_one, zpow_one]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_floor_centralBinom_fib 1 0 hp).congr_fun
    fun n ↦ ex12_unweighted_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.fib
  simp only [zpow_zero, one_mul] at h
  rw [ex12_fib_scale, ex12_rpos_alpha, ex12_rpos_beta] at h
  have h58 : Real.sqrt 58 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rwa [show Real.sqrt 290 / 145 * (Real.sqrt 58 / 29 * ex12B1 * (29 / Real.sqrt 58) -
        Real.sqrt 58 / 29 * ex12B2 * (29 / Real.sqrt 58)) =
      Real.sqrt 290 / 145 * (ex12B1 - ex12B2) by field_simp [h58]] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_eight_pow_fib`. -/
theorem tsum_floor_centralBinom_div_eight_pow_fib :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.fib (n : ℤ) : ℝ)) = Real.sqrt 290 / 145 * (ex12B1 - ex12B2) :=
  hasSum_floor_centralBinom_div_eight_pow_fib.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor} \binom{2n}{n}}
{2^{3n}} L_n = \frac{\sqrt{58}}{29} (B_1 + B_2)$. -/
theorem hasSum_floor_centralBinom_div_eight_pow_lucas :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.lucas (n : ℤ) : ℝ)) (Real.sqrt 58 / 29 * (ex12B1 + ex12B2)) := by
  have hp : 4 * Real.goldenRatio ^ |(1 : ℤ)| < 8 := by
    rw [abs_one, zpow_one]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_floor_centralBinom_lucas 1 0 hp).congr_fun
    fun n ↦ ex12_unweighted_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.lucas
  simp only [zpow_zero, one_mul] at h
  rwa [mul_add, ex12_rpos_alpha, ex12_rpos_beta, ← mul_add] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_eight_pow_lucas`. -/
theorem tsum_floor_centralBinom_div_eight_pow_lucas :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (8 : ℝ) ^ n * (Int.lucas (n : ℤ) : ℝ)) = Real.sqrt 58 / 29 * (ex12B1 + ex12B2) :=
  hasSum_floor_centralBinom_div_eight_pow_lucas.tsum_eq

/-! ### Doubled-index golden-ratio series at `m = 2, s = 0, p = 16` -/

/-- Constant $E_1 = \sqrt{\sqrt{81 - 48\alpha} - 8 + 4\alpha}$. -/
def ex13E1 : ℝ := Real.sqrt (Real.sqrt (81 - 48 * Real.goldenRatio) - 8 + 4 * Real.goldenRatio)

/-- Constant $E_2 = \sqrt{\sqrt{33 + 48\alpha} - 4\alpha - 4}$. -/
def ex13E2 : ℝ := Real.sqrt (Real.sqrt (33 + 48 * Real.goldenRatio) - 4 * Real.goldenRatio - 4)

/-- Constant $H_1^+$. -/
def ex13H1Pos : ℝ :=
  Real.sqrt (Real.sqrt (18 + 3 * Real.goldenRatio) - 4) *
      (5 + Real.goldenRatio + Real.sqrt (18 + 3 * Real.goldenRatio)) /
    Real.sqrt (15 + 23 * Real.goldenRatio)

/-- Constant $H_1^-$. -/
def ex13H1Neg : ℝ :=
  Real.sqrt (Real.sqrt (18 + 3 * Real.goldenRatio) + 4) *
      (5 + Real.goldenRatio - Real.sqrt (18 + 3 * Real.goldenRatio)) /
    Real.sqrt (15 + 23 * Real.goldenRatio)

/-- Constant $H_2^+$. -/
def ex13H2Pos : ℝ :=
  Real.sqrt (Real.sqrt (21 - 3 * Real.goldenRatio) - 4) *
      (6 - Real.goldenRatio + Real.sqrt (21 - 3 * Real.goldenRatio)) /
    Real.sqrt (38 - 23 * Real.goldenRatio)

/-- Constant $H_2^-$. -/
def ex13H2Neg : ℝ :=
  Real.sqrt (Real.sqrt (21 - 3 * Real.goldenRatio) + 4) *
      (6 - Real.goldenRatio - Real.sqrt (21 - 3 * Real.goldenRatio)) /
    Real.sqrt (38 - 23 * Real.goldenRatio)

/-- Defining formula for `ex13E1`. -/
theorem ex13E1_def : ex13E1 =
    Real.sqrt (Real.sqrt (81 - 48 * Real.goldenRatio) - 8 + 4 * Real.goldenRatio) := by rfl

/-- Defining formula for `ex13E2`. -/
theorem ex13E2_def : ex13E2 =
    Real.sqrt (Real.sqrt (33 + 48 * Real.goldenRatio) - 4 * Real.goldenRatio - 4) := by rfl

/-- Defining formula for `ex13H1Pos`. -/
theorem ex13H1Pos_def : ex13H1Pos =
    Real.sqrt (Real.sqrt (18 + 3 * Real.goldenRatio) - 4) *
        (5 + Real.goldenRatio + Real.sqrt (18 + 3 * Real.goldenRatio)) /
      Real.sqrt (15 + 23 * Real.goldenRatio) := by rfl

/-- Defining formula for `ex13H1Neg`. -/
theorem ex13H1Neg_def : ex13H1Neg =
    Real.sqrt (Real.sqrt (18 + 3 * Real.goldenRatio) + 4) *
        (5 + Real.goldenRatio - Real.sqrt (18 + 3 * Real.goldenRatio)) /
      Real.sqrt (15 + 23 * Real.goldenRatio) := by rfl

/-- Defining formula for `ex13H2Pos`. -/
theorem ex13H2Pos_def : ex13H2Pos =
    Real.sqrt (Real.sqrt (21 - 3 * Real.goldenRatio) - 4) *
        (6 - Real.goldenRatio + Real.sqrt (21 - 3 * Real.goldenRatio)) /
      Real.sqrt (38 - 23 * Real.goldenRatio) := by rfl

/-- Defining formula for `ex13H2Neg`. -/
theorem ex13H2Neg_def : ex13H2Neg =
    Real.sqrt (Real.sqrt (21 - 3 * Real.goldenRatio) + 4) *
        (6 - Real.goldenRatio - Real.sqrt (21 - 3 * Real.goldenRatio)) /
      Real.sqrt (38 - 23 * Real.goldenRatio) := by rfl

private lemma ex13_h_alpha : fibLucasHAbs 16 2 Real.goldenRatio = ex13E1 := by
  rw [fibLucasHAbs_eq_sqrt_rat (by norm_num) Real.goldenRatio_ne_zero, ex13E1_def]
  have ha3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
    linear_combination (Real.goldenRatio + 1) * Real.goldenRatio_sq
  have hdiv : (16 : ℝ) / (4 * |Real.goldenRatio| ^ (2 : ℤ)) = 8 - 4 * Real.goldenRatio := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, abs_of_pos Real.goldenRatio_pos,
      div_eq_iff (by positivity)]
    linear_combination 16 * ha3 - 32 * Real.goldenRatio_sq
  have hsq : (8 - 4 * Real.goldenRatio) ^ 2 + 1 = 81 - 48 * Real.goldenRatio := by
    linear_combination 16 * Real.goldenRatio_sq
  rw [hdiv, hsq]; ring_nf
private lemma ex13_h_beta : fibLucasHAbs 16 2 Real.goldenConj = ex13E2 := by
  rw [fibLucasHAbs_eq_sqrt_rat (by norm_num) Real.goldenConj_ne_zero, ex13E2_def]
  have hdiv : (16 : ℝ) / (4 * |Real.goldenConj| ^ (2 : ℤ)) = 4 * Real.goldenRatio + 4 := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq_abs, goldenConj_sq',
      div_eq_iff (by linarith [goldenRatio_bounds'.2])]
    linear_combination 16 * Real.goldenRatio_sq
  have hsq : (4 * Real.goldenRatio + 4) ^ 2 + 1 = 33 + 48 * Real.goldenRatio := by
    linear_combination 16 * Real.goldenRatio_sq
  rw [hdiv, hsq]; ring_nf

private lemma ex13_odd_prefactor_fib :
    Real.sqrt (16 / 10) * (1 / Real.sqrt (Real.goldenRatio ^ (2 : ℤ))) =
      2 * Real.sqrt 10 / (5 * Real.goldenRatio) := by
  have h1 : Real.sqrt (16 / 10) = 2 * Real.sqrt 10 / 5 := by
    rw [show (16 : ℝ) / 10 = (2 / 5) ^ 2 * 10 by norm_num, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num)]; ring
  have h2 : Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) = Real.goldenRatio := by
    rw [show Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio ^ (2 : ℕ) by rfl,
      Real.sqrt_sq Real.goldenRatio_pos.le]
  rw [h1, h2, div_mul_div_comm, mul_one]
private lemma ex13_odd_prefactor_lucas :
    Real.sqrt (16 / 2) * (1 / Real.sqrt (Real.goldenRatio ^ (2 : ℤ))) =
      2 * Real.sqrt 2 / Real.goldenRatio := by
  have h1 : Real.sqrt (16 / 2) = 2 * Real.sqrt 2 := by
    rw [show (16 : ℝ) / 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) = Real.goldenRatio := by
    rw [show Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio ^ (2 : ℕ) by rfl,
      Real.sqrt_sq Real.goldenRatio_pos.le]
  rw [h1, h2]; ring
private lemma ex13_odd_beta_ratio :
    (1 / Real.sqrt (|Real.goldenConj| ^ (2 : ℤ))) / (1 / Real.sqrt (Real.goldenRatio ^ (2 : ℤ))) =
      Real.goldenRatio ^ 2 := by
  rw [show Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio ^ (2 : ℕ) by rfl,
    show |Real.goldenConj| ^ (2 : ℤ) = |Real.goldenConj| ^ (2 : ℕ) by rfl,
    Real.sqrt_sq Real.goldenRatio_pos.le, Real.sqrt_sq (abs_nonneg _),
    abs_of_neg goldenConj_neg', div_div_eq_mul_div, div_one, one_div_mul_eq_div,
    div_eq_iff (neg_ne_zero.mpr Real.goldenConj_ne_zero), goldenConj_eq_one_sub']
  linear_combination -Real.goldenRatio * Real.goldenRatio_sq
private lemma ex13_odd_term_eq (n : ℕ) (ω : ℕ → ℝ) (F : ℤ → ℤ) :
    ω n * ((2 * n).choose n : ℝ) / ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) *
        (F (2 * (n : ℤ)) : ℝ) =
      ω n * ((2 * n).choose n : ℝ) / ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) *
        (F (2 * (n : ℤ) + 0) : ℝ) := by
  simp only [add_zero]

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor}
\binom{2n}{n}}{2^{4n}(2n+1)} F_{2n} = \frac{2\sqrt{10}}{5\alpha}
(\mathrm{artanh} E_1 - \alpha^2 \mathrm{artanh} E_2)$. -/
theorem hasSum_floor_centralBinom_div_sixteen_pow_odd_fib_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (2 * (n : ℤ)) : ℝ))
      (2 * Real.sqrt 10 / (5 * Real.goldenRatio) *
        (Real.artanh ex13E1 - Real.goldenRatio ^ 2 * Real.artanh ex13E2)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| ≤ 16 := by
    rw [abs_of_nonneg (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_floor_centralBinom_div_odd_fib_even (m := 2) 0 (by decide) hp).congr_fun
    fun n ↦ ex13_odd_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.fib
  simp only [zpow_zero] at h
  rw [ex13_h_alpha, ex13_h_beta] at h
  have hpre : Real.sqrt (16 / 10) *
        (1 / Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) * Real.artanh ex13E1 -
          1 / Real.sqrt (|Real.goldenConj| ^ (2 : ℤ)) * Real.artanh ex13E2) =
      2 * Real.sqrt 10 / (5 * Real.goldenRatio) *
        (Real.artanh ex13E1 - Real.goldenRatio ^ 2 * Real.artanh ex13E2) := by
    rw [← ex13_odd_prefactor_fib, ← ex13_odd_beta_ratio]
    have hne : Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (zpow_pos Real.goldenRatio_pos 2)).ne'
    field_simp [hne]
  rwa [hpre] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_sixteen_pow_odd_fib_two_mul`. -/
theorem tsum_floor_centralBinom_div_sixteen_pow_odd_fib_two_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (2 * (n : ℤ)) : ℝ)) =
      2 * Real.sqrt 10 / (5 * Real.goldenRatio) *
        (Real.artanh ex13E1 - Real.goldenRatio ^ 2 * Real.artanh ex13E2) :=
  hasSum_floor_centralBinom_div_sixteen_pow_odd_fib_two_mul.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor}
\binom{2n}{n}}{2^{4n}(2n+1)} L_{2n} = \frac{2\sqrt{2}}{\alpha}
(\mathrm{artanh} E_1 + \alpha^2 \mathrm{artanh} E_2)$. -/
theorem hasSum_floor_centralBinom_div_sixteen_pow_odd_lucas_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (2 * (n : ℤ)) : ℝ))
      (2 * Real.sqrt 2 / Real.goldenRatio *
        (Real.artanh ex13E1 + Real.goldenRatio ^ 2 * Real.artanh ex13E2)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| ≤ 16 := by
    rw [abs_of_nonneg (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_floor_centralBinom_div_odd_lucas_even (m := 2) 0 (by decide) hp).congr_fun
    fun n ↦ ex13_odd_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.lucas
  simp only [zpow_zero] at h
  rw [ex13_h_alpha, ex13_h_beta] at h
  have hpre : Real.sqrt (16 / 2) *
        (1 / Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) * Real.artanh ex13E1 +
          1 / Real.sqrt (|Real.goldenConj| ^ (2 : ℤ)) * Real.artanh ex13E2) =
      2 * Real.sqrt 2 / Real.goldenRatio *
        (Real.artanh ex13E1 + Real.goldenRatio ^ 2 * Real.artanh ex13E2) := by
    rw [← ex13_odd_prefactor_lucas, ← ex13_odd_beta_ratio]
    have hne : Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (zpow_pos Real.goldenRatio_pos 2)).ne'
    field_simp [hne]
  rwa [hpre] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_sixteen_pow_odd_lucas_two_mul`. -/
theorem tsum_floor_centralBinom_div_sixteen_pow_odd_lucas_two_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (2 * (n : ℤ)) : ℝ)) =
      2 * Real.sqrt 2 / Real.goldenRatio *
        (Real.artanh ex13E1 + Real.goldenRatio ^ 2 * Real.artanh ex13E2) :=
  hasSum_floor_centralBinom_div_sixteen_pow_odd_lucas_two_mul.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil} \binom{2n}{n}}
{2^{4n}(2n+1)} F_{2n} = \frac{2\sqrt{10}}{5\alpha} (\arctan E_1 - \alpha^2 \arctan E_2)$. -/
theorem hasSum_ceil_centralBinom_div_sixteen_pow_odd_fib_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (2 * (n : ℤ)) : ℝ))
      (2 * Real.sqrt 10 / (5 * Real.goldenRatio) *
        (Real.arctan ex13E1 - Real.goldenRatio ^ 2 * Real.arctan ex13E2)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| ≤ 16 := by
    rw [abs_of_nonneg (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_ceil_centralBinom_div_odd_fib_even (m := 2) 0 (by decide) hp).congr_fun
    fun n ↦ ex13_odd_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.fib
  simp only [zpow_zero] at h
  rw [ex13_h_alpha, ex13_h_beta] at h
  have hpre : Real.sqrt (16 / 10) *
        (1 / Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) * Real.arctan ex13E1 -
          1 / Real.sqrt (|Real.goldenConj| ^ (2 : ℤ)) * Real.arctan ex13E2) =
      2 * Real.sqrt 10 / (5 * Real.goldenRatio) *
        (Real.arctan ex13E1 - Real.goldenRatio ^ 2 * Real.arctan ex13E2) := by
    rw [← ex13_odd_prefactor_fib, ← ex13_odd_beta_ratio]
    have hne : Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (zpow_pos Real.goldenRatio_pos 2)).ne'
    field_simp [hne]
  rwa [hpre] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_sixteen_pow_odd_fib_two_mul`. -/
theorem tsum_ceil_centralBinom_div_sixteen_pow_odd_fib_two_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (2 * (n : ℤ)) : ℝ)) =
      2 * Real.sqrt 10 / (5 * Real.goldenRatio) *
        (Real.arctan ex13E1 - Real.goldenRatio ^ 2 * Real.arctan ex13E2) :=
  hasSum_ceil_centralBinom_div_sixteen_pow_odd_fib_two_mul.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil} \binom{2n}{n}}
{2^{4n}(2n+1)} L_{2n} = \frac{2\sqrt{2}}{\alpha} (\arctan E_1 + \alpha^2 \arctan E_2)$. -/
theorem hasSum_ceil_centralBinom_div_sixteen_pow_odd_lucas_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (2 * (n : ℤ)) : ℝ))
      (2 * Real.sqrt 2 / Real.goldenRatio *
        (Real.arctan ex13E1 + Real.goldenRatio ^ 2 * Real.arctan ex13E2)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| ≤ 16 := by
    rw [abs_of_nonneg (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_ceil_centralBinom_div_odd_lucas_even (m := 2) 0 (by decide) hp).congr_fun
    fun n ↦ ex13_odd_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.lucas
  simp only [zpow_zero] at h
  rw [ex13_h_alpha, ex13_h_beta] at h
  have hpre : Real.sqrt (16 / 2) *
        (1 / Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) * Real.arctan ex13E1 +
          1 / Real.sqrt (|Real.goldenConj| ^ (2 : ℤ)) * Real.arctan ex13E2) =
      2 * Real.sqrt 2 / Real.goldenRatio *
        (Real.arctan ex13E1 + Real.goldenRatio ^ 2 * Real.arctan ex13E2) := by
    rw [← ex13_odd_prefactor_lucas, ← ex13_odd_beta_ratio]
    have hne : Real.sqrt (Real.goldenRatio ^ (2 : ℤ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (zpow_pos Real.goldenRatio_pos 2)).ne'
    field_simp [hne]
  rwa [hpre] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_sixteen_pow_odd_lucas_two_mul`. -/
theorem tsum_ceil_centralBinom_div_sixteen_pow_odd_lucas_two_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((16 : ℝ) ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (2 * (n : ℤ)) : ℝ)) =
      2 * Real.sqrt 2 / Real.goldenRatio *
        (Real.arctan ex13E1 + Real.goldenRatio ^ 2 * Real.arctan ex13E2) :=
  hasSum_ceil_centralBinom_div_sixteen_pow_odd_lucas_two_mul.tsum_eq

private lemma ex13_rad_alpha :
    (16 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (2 : ℤ)) = 16 * (18 + 3 * Real.goldenRatio) := by
  rw [show (2 * (2 : ℤ)) = (4 : ℤ) by decide, show Real.goldenRatio ^ (4 : ℤ) =
    Real.goldenRatio ^ (4 : ℕ) by rfl, goldenRatio_pow4]; ring
private lemma ex13_rad_beta :
    (16 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (2 : ℤ)) = 16 * (21 - 3 * Real.goldenRatio) := by
  rw [show (2 * (2 : ℤ)) = (4 : ℤ) by decide, show Real.goldenConj ^ (4 : ℤ) =
    Real.goldenConj ^ (4 : ℕ) by rfl, goldenConj_pow4]; ring

private lemma ex13_H1_identity (sgn : ℝ) (hc : sgn = 1 ∨ sgn = -1) :
    Real.sqrt 16 * Real.sqrt ((Real.sqrt ((16 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (2 : ℤ))) +
        sgn * (4 * Real.goldenRatio ^ (2 : ℤ))) /
        ((16 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (2 : ℤ)))) =
      Real.sqrt 150 / 15 *
        (Real.sqrt (Real.sqrt (18 + 3 * Real.goldenRatio) - sgn * 4) *
          (5 + Real.goldenRatio + sgn * Real.sqrt (18 + 3 * Real.goldenRatio)) /
          Real.sqrt (15 + 23 * Real.goldenRatio)) := by
  set S : ℝ := Real.sqrt (18 + 3 * Real.goldenRatio)
  have h18_pos : 0 < 18 + 3 * Real.goldenRatio := by linarith [goldenRatio_bounds'.1]
  have hS_sq : S ^ 2 = 18 + 3 * Real.goldenRatio := Real.sq_sqrt h18_pos.le
  have hS_gt4 : 4 < S := by
    dsimp [S]; rw [Real.lt_sqrt (by positivity)]; linarith [goldenRatio_bounds'.1]
  have hS_lt5a : S < 5 + Real.goldenRatio := by
    dsimp [S]; rw [Real.sqrt_lt' (by linarith [goldenRatio_bounds'.1])]
    nlinarith [goldenRatio_bounds'.1, Real.goldenRatio_sq]
  have h15_pos : 0 < 15 + 23 * Real.goldenRatio := by linarith [goldenRatio_bounds'.1]
  have ha2_eq : Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio + 1 := by
    rw [show Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]
  have hlhs_nn : 0 ≤ Real.sqrt 16 * Real.sqrt ((Real.sqrt ((16 : ℝ) ^ 2 + 16 * Real.goldenRatio ^
      (2 * (2 : ℤ))) + sgn * (4 * Real.goldenRatio ^ (2 : ℤ))) /
      ((16 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (2 : ℤ)))) := by positivity
  have hrhs_nn : 0 ≤ Real.sqrt 150 / 15 *
      (Real.sqrt (S - sgn * 4) * (5 + Real.goldenRatio + sgn * S) /
        Real.sqrt (15 + 23 * Real.goldenRatio)) := by
    rcases hc with rfl | rfl <;> exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (by linarith)) (Real.sqrt_nonneg _))
  have hrad_nn : 0 ≤ (Real.sqrt ((16 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (2 : ℤ))) +
      sgn * (4 * Real.goldenRatio ^ (2 : ℤ))) /
      ((16 : ℝ) ^ 2 + 16 * Real.goldenRatio ^ (2 * (2 : ℤ))) := by
    rw [ex13_rad_alpha, ha2_eq, Real.sqrt_mul (by norm_num), sqrt_sixteen_eq_four]
    rcases hc with rfl | rfl
    · positivity
    · have hS_gt : Real.goldenRatio + 1 < S := by
        dsimp [S]; rw [Real.lt_sqrt (by linarith [goldenRatio_bounds'.1])]
        have hsq : (Real.goldenRatio + 1) ^ 2 = 3 * Real.goldenRatio + 2 := by
          linear_combination Real.goldenRatio_sq
        rw [hsq]; linarith [goldenRatio_bounds'.1]
      exact div_nonneg (by linarith) (by positivity)
  refine (sq_eq_sq₀ hlhs_nn hrhs_nn).mp ?_
  rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad_nn,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt h15_pos.le, ex13_rad_alpha, ha2_eq,
    show Real.sqrt (16 * (18 + 3 * Real.goldenRatio)) = 4 * S by
      rw [Real.sqrt_mul (by norm_num), sqrt_sixteen_eq_four],
    show Real.sqrt (S - sgn * 4) ^ 2 = S - sgn * 4 by
      refine Real.sq_sqrt ?_; rcases hc with rfl | rfl <;> linarith]
  have hd_lhs : 16 * (18 + 3 * Real.goldenRatio) ≠ 0 := by positivity
  have hd_rhs : 15 ^ 2 * (15 + 23 * Real.goldenRatio) ≠ 0 := by positivity
  rw [mul_div_assoc', div_mul_div_comm, div_eq_div_iff hd_lhs hd_rhs]
  have h5_2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ', h5_2, mul_comm]
  have hS3 : S ^ 3 = (18 + 3 * Real.goldenRatio) * S := by rw [pow_succ', hS_sq]; ring
  rcases hc with rfl | rfl <;> (ring_nf; rw [hS3, hS_sq]; ring_nf; rw [h5_3, h5_2]; ring)

private lemma ex13_H2_identity (sgn : ℝ) (hc : sgn = 1 ∨ sgn = -1) :
    Real.sqrt 16 * Real.sqrt ((Real.sqrt ((16 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (2 : ℤ))) +
        sgn * (4 * Real.goldenConj ^ (2 : ℤ))) /
        ((16 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (2 : ℤ)))) =
      Real.sqrt 150 / 15 *
        (Real.sqrt (Real.sqrt (21 - 3 * Real.goldenRatio) - sgn * 4) *
          (6 - Real.goldenRatio + sgn * Real.sqrt (21 - 3 * Real.goldenRatio)) /
          Real.sqrt (38 - 23 * Real.goldenRatio)) := by
  set S : ℝ := Real.sqrt (21 - 3 * Real.goldenRatio)
  have h21_pos : 0 < 21 - 3 * Real.goldenRatio := by linarith [goldenRatio_bounds'.2]
  have hS_sq : S ^ 2 = 21 - 3 * Real.goldenRatio := Real.sq_sqrt h21_pos.le
  have hS_gt4 : 4 < S := by
    dsimp [S]; rw [Real.lt_sqrt (by positivity)]; linarith [goldenRatio_bounds'.2]
  have hS_lt6a : S < 6 - Real.goldenRatio := by
    dsimp [S]; rw [Real.sqrt_lt' (by linarith [goldenRatio_bounds'.2])]
    nlinarith [goldenRatio_bounds'.2, Real.goldenRatio_sq]
  have h38_pos : 0 < 38 - 23 * Real.goldenRatio := by linarith [goldenRatio_bounds'.2]
  have hb2_eq : Real.goldenConj ^ (2 : ℤ) = 2 - Real.goldenRatio := by
    rw [show Real.goldenConj ^ (2 : ℤ) = Real.goldenConj ^ (2 : ℕ) by rfl, goldenConj_sq']
  have hlhs_nn : 0 ≤ Real.sqrt 16 * Real.sqrt ((Real.sqrt ((16 : ℝ) ^ 2 + 16 * Real.goldenConj ^
      (2 * (2 : ℤ))) + sgn * (4 * Real.goldenConj ^ (2 : ℤ))) /
      ((16 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (2 : ℤ)))) := by positivity
  have hrhs_nn : 0 ≤ Real.sqrt 150 / 15 *
      (Real.sqrt (S - sgn * 4) * (6 - Real.goldenRatio + sgn * S) /
        Real.sqrt (38 - 23 * Real.goldenRatio)) := by
    rcases hc with rfl | rfl <;> exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (by linarith)) (Real.sqrt_nonneg _))
  have hrad_nn : 0 ≤ (Real.sqrt ((16 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (2 : ℤ))) +
      sgn * (4 * Real.goldenConj ^ (2 : ℤ))) /
      ((16 : ℝ) ^ 2 + 16 * Real.goldenConj ^ (2 * (2 : ℤ))) := by
    rw [ex13_rad_beta, hb2_eq, Real.sqrt_mul (by norm_num), sqrt_sixteen_eq_four]
    have hS_gt : 2 - Real.goldenRatio < S := by
      dsimp [S]; rw [Real.lt_sqrt (by linarith [goldenRatio_bounds'.2])]
      nlinarith [goldenRatio_bounds'.1, Real.goldenRatio_sq]
    rcases hc with rfl | rfl
    · exact div_nonneg (by linarith [goldenRatio_bounds'.2]) (by positivity)
    · exact div_nonneg (by linarith) (by positivity)
  refine (sq_eq_sq₀ hlhs_nn hrhs_nn).mp ?_
  rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad_nn,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt h38_pos.le, ex13_rad_beta, hb2_eq,
    show Real.sqrt (16 * (21 - 3 * Real.goldenRatio)) = 4 * S by
      rw [Real.sqrt_mul (by norm_num), sqrt_sixteen_eq_four],
    show Real.sqrt (S - sgn * 4) ^ 2 = S - sgn * 4 by
      refine Real.sq_sqrt ?_; rcases hc with rfl | rfl <;> linarith]
  have hd_lhs : 16 * (21 - 3 * Real.goldenRatio) ≠ 0 := by positivity
  have hd_rhs : 15 ^ 2 * (38 - 23 * Real.goldenRatio) ≠ 0 := by positivity
  rw [mul_div_assoc', div_mul_div_comm, div_eq_div_iff hd_lhs hd_rhs]
  have h5_2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ', h5_2, mul_comm]
  have hS3 : S ^ 3 = (21 - 3 * Real.goldenRatio) * S := by rw [pow_succ', hS_sq]; ring
  rcases hc with rfl | rfl <;> (ring_nf; rw [hS3, hS_sq]; ring_nf; rw [h5_3, h5_2]; ring)

private lemma ex13_rpos_alpha :
    Real.sqrt 16 * fibLucasRPos 16 2 Real.goldenRatio = Real.sqrt 150 / 15 * ex13H1Pos := by
  simpa only [fibLucasRPos_def, ex13H1Pos_def, one_mul, sub_one_mul, add_sub_assoc] using
    ex13_H1_identity 1 (Or.inl rfl)
private lemma ex13_rneg_alpha :
    Real.sqrt 16 * fibLucasRNeg 16 2 Real.goldenRatio = Real.sqrt 150 / 15 * ex13H1Neg := by
  have h := ex13_H1_identity (-1) (Or.inr rfl)
  rw [fibLucasRNeg_def, ex13H1Neg_def]; convert h using 2 <;> ring_nf
private lemma ex13_rpos_beta :
    Real.sqrt 16 * fibLucasRPos 16 2 Real.goldenConj = Real.sqrt 150 / 15 * ex13H2Pos := by
  have h := ex13_H2_identity 1 (Or.inl rfl)
  rw [fibLucasRPos_def, ex13H2Pos_def]; convert h using 2 <;> ring_nf
private lemma ex13_rneg_beta :
    Real.sqrt 16 * fibLucasRNeg 16 2 Real.goldenConj = Real.sqrt 150 / 15 * ex13H2Neg := by
  have h := ex13_H2_identity (-1) (Or.inr rfl)
  rw [fibLucasRNeg_def, ex13H2Neg_def]; convert h using 2 <;> ring_nf

private lemma ex13_unweighted_term_eq (n : ℕ) (ω : ℕ → ℝ) (F : ℤ → ℤ) :
    ω n * ((2 * n).choose n : ℝ) / (16 : ℝ) ^ n * (F (2 * (n : ℤ)) : ℝ) =
      ω n * ((2 * n).choose n : ℝ) / (16 : ℝ) ^ n * (F (2 * (n : ℤ) + 0) : ℝ) := by
  simp only [add_zero]
private lemma ex13_fib_scale (X Y : ℝ) :
    Real.sqrt (16 / 5) * (X - Y) =
      Real.sqrt 30 / 15 * ((Real.sqrt 16 * X) * (15 / Real.sqrt 150) -
        (Real.sqrt 16 * Y) * (15 / Real.sqrt 150)) := by
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h150 : Real.sqrt 150 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h150_eq : Real.sqrt 150 = Real.sqrt 5 * Real.sqrt 30 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h165 : Real.sqrt (16 / 5) = Real.sqrt 16 / Real.sqrt 5 := by
    rw [Real.sqrt_div (by norm_num)]
  rw [h150_eq, h165]; field_simp [h5, h150]

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor} \binom{2n}{n}}
{2^{4n}} F_{2n} = \frac{\sqrt{30}}{15} (H_1^+ - H_2^+)$. -/
theorem hasSum_floor_centralBinom_div_sixteen_pow_fib_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (16 : ℝ) ^ n * (Int.fib (2 * (n : ℤ)) : ℝ))
      (Real.sqrt 30 / 15 * (ex13H1Pos - ex13H2Pos)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| < 16 := by
    rw [abs_of_nonneg (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_floor_centralBinom_fib 2 0 hp).congr_fun
    fun n ↦ ex13_unweighted_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.fib
  simp only [zpow_zero, one_mul] at h
  rw [ex13_fib_scale, ex13_rpos_alpha, ex13_rpos_beta] at h
  have h150 : Real.sqrt 150 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rwa [show Real.sqrt 30 / 15 * (Real.sqrt 150 / 15 * ex13H1Pos * (15 / Real.sqrt 150) -
        Real.sqrt 150 / 15 * ex13H2Pos * (15 / Real.sqrt 150)) =
      Real.sqrt 30 / 15 * (ex13H1Pos - ex13H2Pos) by field_simp [h150]] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_sixteen_pow_fib_two_mul`. -/
theorem tsum_floor_centralBinom_div_sixteen_pow_fib_two_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (16 : ℝ) ^ n * (Int.fib (2 * (n : ℤ)) : ℝ)) =
      Real.sqrt 30 / 15 * (ex13H1Pos - ex13H2Pos) :=
  hasSum_floor_centralBinom_div_sixteen_pow_fib_two_mul.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lfloor n/2 \rfloor} \binom{2n}{n}}
{2^{4n}} L_{2n} = \frac{\sqrt{150}}{15} (H_1^+ + H_2^+)$. -/
theorem hasSum_floor_centralBinom_div_sixteen_pow_lucas_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (16 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ)) : ℝ))
      (Real.sqrt 150 / 15 * (ex13H1Pos + ex13H2Pos)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| < 16 := by
    rw [abs_of_nonneg (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_floor_centralBinom_lucas 2 0 hp).congr_fun
    fun n ↦ ex13_unweighted_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) Int.lucas
  simp only [zpow_zero, one_mul] at h
  rwa [mul_add, ex13_rpos_alpha, ex13_rpos_beta, ← mul_add] at h

/-- `tsum` form of `hasSum_floor_centralBinom_div_sixteen_pow_lucas_two_mul`. -/
theorem tsum_floor_centralBinom_div_sixteen_pow_lucas_two_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (16 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ)) : ℝ)) =
      Real.sqrt 150 / 15 * (ex13H1Pos + ex13H2Pos) :=
  hasSum_floor_centralBinom_div_sixteen_pow_lucas_two_mul.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil} \binom{2n}{n}}
{2^{4n}} F_{2n} = \frac{\sqrt{30}}{15} (H_1^- - H_2^-)$. -/
theorem hasSum_ceil_centralBinom_div_sixteen_pow_fib_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (16 : ℝ) ^ n * (Int.fib (2 * (n : ℤ)) : ℝ))
      (Real.sqrt 30 / 15 * (ex13H1Neg - ex13H2Neg)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| < 16 := by
    rw [abs_of_nonneg (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_ceil_centralBinom_fib 2 0 hp).congr_fun
    fun n ↦ ex13_unweighted_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.fib
  simp only [zpow_zero, one_mul] at h
  rw [ex13_fib_scale, ex13_rneg_alpha, ex13_rneg_beta] at h
  have h150 : Real.sqrt 150 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rwa [show Real.sqrt 30 / 15 * (Real.sqrt 150 / 15 * ex13H1Neg * (15 / Real.sqrt 150) -
        Real.sqrt 150 / 15 * ex13H2Neg * (15 / Real.sqrt 150)) =
      Real.sqrt 30 / 15 * (ex13H1Neg - ex13H2Neg) by field_simp [h150]] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_sixteen_pow_fib_two_mul`. -/
theorem tsum_ceil_centralBinom_div_sixteen_pow_fib_two_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (16 : ℝ) ^ n * (Int.fib (2 * (n : ℤ)) : ℝ)) =
      Real.sqrt 30 / 15 * (ex13H1Neg - ex13H2Neg) :=
  hasSum_ceil_centralBinom_div_sixteen_pow_fib_two_mul.tsum_eq

/-- Closed-form evaluation: $\sum_{n=0}^{\infty} \frac{(-1)^{\lceil n/2 \rceil} \binom{2n}{n}}
{2^{4n}} L_{2n} = \frac{\sqrt{150}}{15} (H_1^- + H_2^-)$. -/
theorem hasSum_ceil_centralBinom_div_sixteen_pow_lucas_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (16 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ)) : ℝ))
      (Real.sqrt 150 / 15 * (ex13H1Neg + ex13H2Neg)) := by
  have hp : 4 * Real.goldenRatio ^ |(2 : ℤ)| < 16 := by
    rw [abs_of_nonneg (by positivity), show Real.goldenRatio ^ (2 : ℤ) =
      Real.goldenRatio ^ (2 : ℕ) by rfl, Real.goldenRatio_sq]; linarith [goldenRatio_bounds'.2]
  have h := (hasSum_ceil_centralBinom_lucas 2 0 hp).congr_fun
    fun n ↦ ex13_unweighted_term_eq n (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) Int.lucas
  simp only [zpow_zero, one_mul] at h
  rwa [mul_add, ex13_rneg_alpha, ex13_rneg_beta, ← mul_add] at h

/-- `tsum` form of `hasSum_ceil_centralBinom_div_sixteen_pow_lucas_two_mul`. -/
theorem tsum_ceil_centralBinom_div_sixteen_pow_lucas_two_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (16 : ℝ) ^ n * (Int.lucas (2 * (n : ℤ)) : ℝ)) =
      Real.sqrt 150 / 15 * (ex13H1Neg + ex13H2Neg) :=
  hasSum_ceil_centralBinom_div_sixteen_pow_lucas_two_mul.tsum_eq

end Papers.arxiv_2505_11575

end
