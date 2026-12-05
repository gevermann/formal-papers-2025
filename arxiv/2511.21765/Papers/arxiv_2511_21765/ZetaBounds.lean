module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hariprasad M, "Convex Holder bound and its
   applications", arXiv:2511.21765 (v1), https://arxiv.org/abs/2511.21765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2511_21765.ConvexHolderBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Upper Bounds on Odd Values of the Riemann Zeta Function

This module formalizes Section 3.1 of Hariprasad M, *Convex Holder bound and its applications*
(`arXiv:2511.21765v1`), deriving the general inequality
$\zeta(2k + 1) \le \sqrt{\zeta(2k)\zeta(2k + 2)}$ for all integers $k \ge 1$ from Theorem 2.1,
together with the explicit closed-form upper bounds for $\zeta(3), \zeta(5), \zeta(7), \zeta(9)$,
and $\zeta(11)$ from Table 1.

## Main declarations

* `Papers.arxiv_2511_21765.odd_zeta_bound`: for every $k \ge 1$,
  `(riemannZeta (2 * k + 1)).re ≤
  Real.sqrt ((riemannZeta (2 * k)).re * (riemannZeta (2 * k + 2)).re)`.
* `Papers.arxiv_2511_21765.zeta_three_bound`: $\zeta(3) \le \frac{\pi^3}{6\sqrt{15}}$ (line 193
  and Table 1 row 1).
* `Papers.arxiv_2511_21765.zeta_five_bound`: $\zeta(5) \le \frac{\pi^5}{45\sqrt{42}}$ (Table 1
  row 2).
* `Papers.arxiv_2511_21765.zeta_seven_bound`: $\zeta(7) \le \frac{\pi^7}{945\sqrt{10}}$
  (Table 1 row 3).
* `Papers.arxiv_2511_21765.zeta_nine_bound`: $\zeta(9) \le \frac{\pi^9}{2835\sqrt{110}}$
  (Table 1 row 4).
* `Papers.arxiv_2511_21765.zeta_eleven_bound`:
  $\zeta(11) \le \frac{\pi^{11}\sqrt{691}}{467775\sqrt{273}}$ (Table 1 row 5, corrected).
* `Papers.arxiv_2511_21765.table1_zeta_eleven_closed_form_discrepancy`: disproof of the
  typographical denominator $5\sqrt{273}$ printed in Table 1 row 5.

## Source correspondence

* `dinus_inequality_1_.tex` (lines 186–213):
  * General bound $\zeta(2k + 1) \le \sqrt{\zeta(2k)\zeta(2k + 2)}$ (line 198): `odd_zeta_bound`.
  * Explicit bound for $\zeta(3)$ (line 193) and Table 1 closed forms (lines 202–213):
    `zeta_three_bound`, `zeta_five_bound`, `zeta_seven_bound`, `zeta_nine_bound`,
    `zeta_eleven_bound`.

## Formalization Notes

* Table 1 header (line 205) prints $\sqrt{\zeta(\frac{k-1}{2})\zeta(\frac{k+1}{2})}$ instead of
  $\sqrt{\zeta(k-1)\zeta(k+1)}$ for odd $k \in \{3, 5, 7, 9, 11\}$.
* Table 1 row 5 (line 210) omits the factor $93555$ in the denominator, printing
  $\frac{\pi^{11}\sqrt{691}}{5\sqrt{273}}$ instead of
  $\frac{\pi^{11}\sqrt{691}}{467775\sqrt{273}}$ (`table1_zeta_eleven_closed_form_discrepancy`).
-/

@[expose] public section

open scoped Nat Real

namespace Papers.arxiv_2511_21765

/-! ### 1. Series Representation and General Odd-Zeta Bound -/

private lemma riemannZeta_nat_re_eq_tsum {m : ℕ} (hm : 1 < m) :
    (riemannZeta (m : ℂ)).re = ∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ m := by
  have hm0 : m ≠ 0 := by omega
  have hsum_real : Summable fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ m := by
    have h_p := (Real.summable_nat_rpow_inv (p := (m : ℝ))).mpr (by exact_mod_cast hm)
    rw [← summable_nat_add_iff 1] at h_p
    refine h_p.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_natCast, one_div_pow, inv_eq_one_div]
  have h_term_eq : ∀ n : ℕ,
      1 / (((n + 1 : ℕ) : ℂ)) ^ m = (((1 / ((n : ℝ) + 1)) ^ m : ℝ) : ℂ) := by
    intro n
    push_cast
    ring
  have hsum_complex : Summable fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℂ)) ^ m := by
    refine Summable.of_norm ?_
    refine hsum_real.congr fun n ↦ ?_
    rw [h_term_eq n, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_all : Summable fun n : ℕ ↦ 1 / ((n : ℂ)) ^ m := by
    rw [← summable_nat_add_iff 1]
    exact hsum_complex
  rw [zeta_nat_eq_tsum_of_gt_one hm, hsum_all.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow hm0, div_zero, zero_add, Complex.re_tsum hsum_complex]
  refine tsum_congr fun n ↦ ?_
  rw [h_term_eq n, Complex.ofReal_re]

/-- **General odd-zeta bound (`dinus_inequality_1_.tex` line 198)**: for every integer $k \ge 1$,
\[
  \zeta(2k + 1) \le \sqrt{\zeta(2k)\,\zeta(2k + 2)}.
\]
-/
theorem odd_zeta_bound {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re ≤
      Real.sqrt ((riemannZeta ((2 * k : ℕ) : ℂ)).re *
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h2k_gt : 1 < 2 * k := by omega
  have h2k1_gt : 1 < 2 * k + 1 := by omega
  have h2k2_gt : 1 < 2 * k + 2 := by omega
  rw [riemannZeta_nat_re_eq_tsum h2k1_gt, riemannZeta_nat_re_eq_tsum h2k_gt,
    riemannZeta_nat_re_eq_tsum h2k2_gt]
  let g : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) ^ 2
  have hg_nn : ∀ n, 0 ≤ g n := fun _ ↦ by positivity
  have h_pow_eq : ∀ (n m : ℕ), g n ^ (m : ℝ) = (1 / ((n : ℝ) + 1)) ^ (2 * m) := by
    intro n m
    dsimp [g]
    rw [Real.rpow_natCast, ← pow_mul, mul_comm 2 m]
  have h_half_eq : ∀ n : ℕ,
      g n ^ (((2 * k + 1 : ℕ) : ℝ) / 2) = (1 / ((n : ℝ) + 1)) ^ (2 * k + 1) := by
    intro n
    dsimp [g]
    have hbase : 0 ≤ (1 / ((n : ℝ) + 1)) := by positivity
    rw [← Real.rpow_natCast (1 / ((n : ℝ) + 1)) 2, ← Real.rpow_mul hbase,
      Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hsum_even :
      ∀ {m : ℕ}, 1 < 2 * m → Summable fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 * m) := by
    intro m hm
    have h_p := (Real.summable_nat_rpow_inv (p := ((2 * m : ℕ) : ℝ))).mpr (by exact_mod_cast hm)
    rw [← summable_nat_add_iff 1] at h_p
    refine h_p.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_natCast, one_div_pow, inv_eq_one_div]
  have hsuml : Summable fun n ↦ g n ^ (k : ℝ) := by
    simp_rw [h_pow_eq _ k]
    exact hsum_even h2k_gt
  have hsumm : Summable fun n ↦ g n ^ ((k + 1 : ℕ) : ℝ) := by
    simp_rw [h_pow_eq _ (k + 1)]
    exact hsum_even h2k2_gt
  have h_interp := convex_holder_bound_tsum hg_nn
    (l := (k : ℝ)) (s := ((2 * k + 1 : ℕ) : ℝ) / 2) (m := ((k + 1 : ℕ) : ℝ))
    hk0 (by push_cast; linarith) (by push_cast; linarith) hsuml hsumm
  simp_rw [h_half_eq, h_pow_eq _ k, h_pow_eq _ (k + 1)] at h_interp
  have h_exp : (((k + 1 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) / 2) /
      (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = 1 / 2 := by
    push_cast
    ring
  have h_exp2 : (((2 * k + 1 : ℕ) : ℝ) / 2 - (k : ℝ)) /
      (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = 1 / 2 := by
    push_cast
    ring
  rw [h_exp, h_exp2, show 2 * (k + 1) = 2 * k + 2 by ring] at h_interp
  have h_nn1 : 0 ≤ ∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ (2 * k) := tsum_nonneg fun _ ↦ by positivity
  have h_nn2 : 0 ≤ ∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ (2 * k + 2) :=
    tsum_nonneg fun _ ↦ by positivity
  rw [← Real.mul_rpow h_nn1 h_nn2, ← Real.sqrt_eq_rpow] at h_interp
  exact h_interp

/-! ### 2. Explicit Closed-Form Upper Bounds for $\zeta(3), \zeta(5), \zeta(7), \zeta(9), \zeta(11)$
-/

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_succ_self_right, Nat.cast_one, Nat.cast_ofNat,
    bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by omega), zero_add] at h
  have hc52 : Nat.choose 5 2 = 10 := by decide
  rw [hc52] at h
  norm_num at h
  linarith

private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_succ_self_right, Nat.cast_one, Nat.cast_ofNat,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by omega), zero_add] at h
  have hc72 : Nat.choose 7 2 = 21 := by decide
  have hc74 : Nat.choose 7 4 = 35 := by decide
  rw [hc72, hc74] at h
  norm_num at h
  linarith

private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_succ_self_right, Nat.cast_one, Nat.cast_ofNat,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four, bernoulli_six,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by omega), zero_add] at h
  have hc92 : Nat.choose 9 2 = 36 := by decide
  have hc94 : Nat.choose 9 4 = 126 := by decide
  have hc96 : Nat.choose 9 6 = 84 := by decide
  rw [hc92, hc94, hc96] at h
  norm_num at h
  linarith

private lemma bernoulli_ten : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_succ_self_right, Nat.cast_one, Nat.cast_ofNat,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four, bernoulli_six, bernoulli_eight,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by omega), zero_add] at h
  have hc112 : Nat.choose 11 2 = 55 := by decide
  have hc114 : Nat.choose 11 4 = 330 := by decide
  have hc116 : Nat.choose 11 6 = 462 := by decide
  have hc118 : Nat.choose 11 8 = 165 := by decide
  rw [hc112, hc114, hc116, hc118] at h
  norm_num at h
  linarith

private lemma bernoulli_twelve : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_succ_self_right, Nat.cast_one, Nat.cast_ofNat,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four, bernoulli_six, bernoulli_eight,
    bernoulli_ten,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by omega),
    bernoulli_eq_zero_of_odd (by decide : Odd 11) (by omega), zero_add] at h
  have hc132 : Nat.choose 13 2 = 78 := by decide
  have hc134 : Nat.choose 13 4 = 715 := by decide
  have hc136 : Nat.choose 13 6 = 1716 := by decide
  have hc138 : Nat.choose 13 8 = 1287 := by decide
  have hc1310 : Nat.choose 13 10 = 286 := by decide
  rw [hc132, hc134, hc136, hc138, hc1310] at h
  norm_num at h
  linarith

private lemma riemannZeta_two_re : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]
  norm_cast

private lemma riemannZeta_four_re : (riemannZeta (4 : ℂ)).re = Real.pi ^ 4 / 90 := by
  rw [riemannZeta_four]
  norm_cast

private lemma riemannZeta_six_re : (riemannZeta (6 : ℂ)).re = Real.pi ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by omega)
  norm_num [bernoulli_six] at h
  rw [h, show 32 * (Real.pi : ℂ) ^ 6 * (1 / 42) / 720 =
      (((32 * Real.pi ^ 6 * (1 / 42) / 720 : ℝ)) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  ring

private lemma riemannZeta_eight_re : (riemannZeta (8 : ℂ)).re = Real.pi ^ 8 / 9450 := by
  have h := riemannZeta_two_mul_nat (k := 4) (by omega)
  norm_num [bernoulli_eight] at h
  rw [h, show 128 * (Real.pi : ℂ) ^ 8 * (1 / 30) / 40320 =
      (((128 * Real.pi ^ 8 * (1 / 30) / 40320 : ℝ)) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  ring

private lemma riemannZeta_ten_re : (riemannZeta (10 : ℂ)).re = Real.pi ^ 10 / 93555 := by
  have h := riemannZeta_two_mul_nat (k := 5) (by omega)
  norm_num [bernoulli_ten] at h
  rw [h, show 512 * (Real.pi : ℂ) ^ 10 * (5 / 66) / 3628800 =
      (((512 * Real.pi ^ 10 * (5 / 66) / 3628800 : ℝ)) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  ring

private lemma riemannZeta_twelve_re :
    (riemannZeta (12 : ℂ)).re = 691 * Real.pi ^ 12 / 638512875 := by
  have h := riemannZeta_two_mul_nat (k := 6) (by omega)
  norm_num [bernoulli_twelve] at h
  rw [h, show 2048 * (Real.pi : ℂ) ^ 12 * (691 / 2730) / 479001600 =
      (((2048 * Real.pi ^ 12 * (691 / 2730) / 479001600 : ℝ)) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]
  ring

/-- Explicit closed-form upper bound $\zeta(3) \le \frac{\pi^3}{6\sqrt{15}}$ (line 193 and Table 1
row 1). -/
theorem zeta_three_bound :
    (riemannZeta (3 : ℂ)).re ≤ Real.pi ^ 3 / (6 * Real.sqrt 15) := by
  have h := odd_zeta_bound (k := 1) le_rfl
  norm_num [riemannZeta_two_re, riemannZeta_four_re] at h
  refine h.trans_eq ?_
  have hsq : Real.pi ^ 2 / 6 * (Real.pi ^ 4 / 90) = (Real.pi ^ 3 / 6) ^ 2 * (1 / 15) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one,
    Real.sqrt_one]
  ring

/-- Explicit closed-form upper bound $\zeta(5) \le \frac{\pi^5}{45\sqrt{42}}$ (Table 1 row 2). -/
theorem zeta_five_bound :
    (riemannZeta (5 : ℂ)).re ≤ Real.pi ^ 5 / (45 * Real.sqrt 42) := by
  have h := odd_zeta_bound (k := 2) (by omega)
  norm_num [riemannZeta_four_re, riemannZeta_six_re] at h
  refine h.trans_eq ?_
  have hsq : Real.pi ^ 4 / 90 * (Real.pi ^ 6 / 945) = (Real.pi ^ 5 / 45) ^ 2 * (1 / 42) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one,
    Real.sqrt_one]
  ring

/-- Explicit closed-form upper bound $\zeta(7) \le \frac{\pi^7}{945\sqrt{10}}$ (Table 1 row 3). -/
theorem zeta_seven_bound :
    (riemannZeta (7 : ℂ)).re ≤ Real.pi ^ 7 / (945 * Real.sqrt 10) := by
  have h := odd_zeta_bound (k := 3) (by omega)
  norm_num [riemannZeta_six_re, riemannZeta_eight_re] at h
  refine h.trans_eq ?_
  have hsq : Real.pi ^ 6 / 945 * (Real.pi ^ 8 / 9450) = (Real.pi ^ 7 / 945) ^ 2 * (1 / 10) := by
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one,
    Real.sqrt_one]
  ring

/-- Explicit closed-form upper bound $\zeta(9) \le \frac{\pi^9}{2835\sqrt{110}}$ (Table 1 row 4). -/
theorem zeta_nine_bound :
    (riemannZeta (9 : ℂ)).re ≤ Real.pi ^ 9 / (2835 * Real.sqrt 110) := by
  have h := odd_zeta_bound (k := 4) (by omega)
  norm_num [riemannZeta_eight_re, riemannZeta_ten_re] at h
  refine h.trans_eq ?_
  have hsq : Real.pi ^ 8 / 9450 * (Real.pi ^ 10 / 93555) =
      (Real.pi ^ 9 / 2835) ^ 2 * (1 / 110) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one,
    Real.sqrt_one]
  ring

/-- Explicit closed-form upper bound $\zeta(11) \le \frac{\pi^{11}\sqrt{691}}{467775\sqrt{273}}$
(Table 1 row 5, corrected). -/
theorem zeta_eleven_bound :
    (riemannZeta (11 : ℂ)).re ≤ Real.pi ^ 11 * Real.sqrt 691 / (467775 * Real.sqrt 273) := by
  have h := odd_zeta_bound (k := 5) (by omega)
  norm_num [riemannZeta_ten_re, riemannZeta_twelve_re] at h
  refine h.trans_eq ?_
  have hsq : Real.pi ^ 10 / 93555 * (691 * Real.pi ^ 12 / 638512875) =
      (Real.pi ^ 11 / 467775) ^ 2 * (691 * (1 / 273)) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

/-- Disproof of the typographical denominator $5\sqrt{273}$ printed in Table 1 row 5 (line 210),
showing that $\sqrt{\zeta(10)\zeta(12)} = \frac{\pi^{11}\sqrt{691}}{467775\sqrt{273}}$ differs
from $\frac{\pi^{11}\sqrt{691}}{5\sqrt{273}}$. -/
theorem table1_zeta_eleven_closed_form_discrepancy :
    Real.pi ^ 11 * Real.sqrt 691 / (467775 * Real.sqrt 273) ≠
      Real.pi ^ 11 * Real.sqrt 691 / (5 * Real.sqrt 273) := by
  intro heq
  have hpi : Real.pi ^ 11 ≠ 0 := pow_ne_zero 11 Real.pi_ne_zero
  have h691 : Real.sqrt 691 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h273 : Real.sqrt 273 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnum : Real.pi ^ 11 * Real.sqrt 691 ≠ 0 := mul_ne_zero hpi h691
  field_simp [hnum, h273] at heq
  linarith

end Papers.arxiv_2511_21765
