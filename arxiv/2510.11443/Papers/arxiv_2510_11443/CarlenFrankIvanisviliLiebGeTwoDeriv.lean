module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoEst

/-!
# Positivity of `cfilHtilde' - r * cfilHtilde` Above the Cutoff ($p \ge 2$)

This module proves that `0 < deriv (cfilHtilde r) t - r * cfilHtilde r t` for all $r \in (0, 1)$
and $t \ge t_{\mathrm{cut}}(r)$.

## Main declarations

* `Papers.arxiv_2510_11443.deriv_sub_mul_cfilHtilde_pos`: positivity of the differential
  expression $H'(t) - r H(t)$ for $r \in (0, 1)$ and $t \ge t_{\mathrm{cut}}(r)$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

private lemma deriv_sub_mul_cfilHtilde_eq (r t : ℝ) :
    deriv (cfilHtilde r) t - r * cfilHtilde r t =
      (4 - r ^ 2) * Real.exp (-2 * t) +
        r * (r + 2 * (Real.cosh t) ^ (r - 1) * Real.exp (-t)) *
          (1 - Real.exp (-(2 - r) * t)) -
        (2 - r) * (r + 2 * (Real.cosh t) ^ r) * Real.exp (-(2 - r) * t) := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hcr : (Real.cosh t) ^ r = (Real.cosh t) ^ (r - 1) * Real.cosh t := by
    rw [← Real.rpow_add_one hc.ne', sub_add_cancel]
  have hcs : Real.cosh t - Real.sinh t = Real.exp (-t) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [(hasDerivAt_cfilHtilde r t).deriv, cfilHtilde_def, hcr]
  linear_combination
    2 * r * (Real.cosh t) ^ (r - 1) * (1 - Real.exp (-(2 - r) * t)) * hcs

private lemma deriv_sub_mul_cfilHtilde_ge {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ht0 : 0 ≤ t) :
    r ^ 2 - 2 * r * Real.exp (-(2 - r) * t) -
        (2 - r) * (2 : ℝ) ^ (1 - r) * Real.exp (-2 * (1 - r) * t) *
          (1 + r * Real.exp (-2 * t)) ≤
      deriv (cfilHtilde r) t - r * cfilHtilde r t := by
  rw [deriv_sub_mul_cfilHtilde_eq]
  have h4 : 0 ≤ 4 - r ^ 2 := by nlinarith only [hr0, hr1]
  have h4r : 0 ≤ (4 - r ^ 2) * Real.exp (-2 * t) := mul_nonneg h4 (Real.exp_pos _).le
  have h1m_nn : 0 ≤ 1 - Real.exp (-(2 - r) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr1, ht0]))
  have hcr_nn : 0 ≤ (Real.cosh t) ^ (r - 1) := Real.rpow_nonneg (Real.cosh_pos t).le _
  have hdrop2 : 0 ≤ r * (2 * (Real.cosh t) ^ (r - 1) * Real.exp (-t)) *
      (1 - Real.exp (-(2 - r) * t)) := by positivity
  have hcoshr := cosh_rpow_le_half_exp (t := t) hr0 hr1
  have h2r : 2 * (2 : ℝ) ^ (-r) = (2 : ℝ) ^ (1 - r) := by
    rw [show (1 - r : ℝ) = 1 + -r by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hexp_mul : Real.exp (r * t) * Real.exp (-(2 - r) * t) =
      Real.exp (-2 * (1 - r) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2r_nn : 0 ≤ 2 - r := by linarith only [hr1]
  have hmul := mul_le_mul_of_nonneg_left hcoshr
    (by positivity : 0 ≤ 2 * (2 - r) * Real.exp (-(2 - r) * t))
  have hlhs : 2 * (2 - r) * Real.exp (-(2 - r) * t) *
      ((2 : ℝ) ^ (-r) * Real.exp (r * t) * (1 + r * Real.exp (-2 * t))) =
      (2 - r) * (2 : ℝ) ^ (1 - r) * Real.exp (-2 * (1 - r) * t) *
        (1 + r * Real.exp (-2 * t)) := by
    calc 2 * (2 - r) * Real.exp (-(2 - r) * t) *
          ((2 : ℝ) ^ (-r) * Real.exp (r * t) * (1 + r * Real.exp (-2 * t)))
        = (2 - r) * (2 * (2 : ℝ) ^ (-r)) *
            (Real.exp (r * t) * Real.exp (-(2 - r) * t)) *
            (1 + r * Real.exp (-2 * t)) := by ring
      _ = (2 - r) * (2 : ℝ) ^ (1 - r) * Real.exp (-2 * (1 - r) * t) *
            (1 + r * Real.exp (-2 * t)) := by rw [h2r, hexp_mul]
  linarith only [h4r, hdrop2, hmul, hlhs]

private lemma deriv_2A_small_r {r t : ℝ} (hr0 : 0 < r) (hr15 : r ≤ 1 / 5)
    (ht_cut : tCut r ≤ t) : 0 < deriv (cfilHtilde r) t - r * cfilHtilde r t := by
  have hr_half : r ≤ 1 / 2 := by linarith only [hr15]
  rw [tCut_of_le_half hr_half] at ht_cut
  have ht_910 : 9 / (10 * r) ≤ t := (le_max_right _ _).trans ht_cut
  have ht_27 : 27 / 10 ≤ t := (le_max_left _ _).trans ht_cut
  have ht0 : 0 ≤ t := by linarith only [ht_27]
  have hbase := deriv_sub_mul_cfilHtilde_ge hr0.le (by linarith only [hr15]) ht0
  have hz1_lb : 81 / (50 * r) ≤ (2 - r) * t := by
    have h1 := mul_le_mul (by linarith only [hr15] : (9 / 5 : ℝ) ≤ 2 - r) ht_910
      (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hr0.le)) (by linarith only [hr15])
    linarith only [h1, show (9 / 5 : ℝ) * (9 / (10 * r)) = 81 / (50 * r) by ring]
  have hz2_lb : 36 / (25 * r) ≤ 2 * (1 - r) * t := by
    have h1 := mul_le_mul (by linarith only [hr15] : (8 / 5 : ℝ) ≤ 2 * (1 - r)) ht_910
      (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hr0.le)) (by linarith only [hr15])
    linarith only [h1, show (8 / 5 : ℝ) * (9 / (10 * r)) = 36 / (25 * r) by ring]
  have hem1 : Real.exp (-(2 - r) * t) ≤ 24 * (50 * r / 81) ^ 4 := by
    set z1 : ℝ := 81 / (50 * r)
    have hz1_pos : 0 < z1 := div_pos (by norm_num) (mul_pos (by norm_num) hr0)
    have hsum := Real.sum_le_exp_of_nonneg hz1_pos.le 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have hpow : z1 ^ 4 / 24 ≤ Real.exp z1 := by
      have h1 : 0 ≤ z1 := hz1_pos.le
      nlinarith only [hsum, h1, sq_nonneg z1, pow_nonneg h1 3]
    have hinv : Real.exp (-z1) ≤ (z1 ^ 4 / 24)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hpow
    have hinv_eq : (z1 ^ 4 / 24)⁻¹ = 24 * (50 * r / 81) ^ 4 := by
      dsimp only [z1]; field_simp [hr0.ne']
    have hexp_le : Real.exp (-(2 - r) * t) ≤ Real.exp (-z1) :=
      Real.exp_le_exp.mpr (by linarith only [hz1_lb])
    linarith only [hexp_le, hinv, hinv_eq]
  have hem2 : Real.exp (-2 * (1 - r) * t) ≤ 120 * (25 * r / 36) ^ 5 := by
    set z2 : ℝ := 36 / (25 * r)
    have hz2_pos : 0 < z2 := div_pos (by norm_num) (mul_pos (by norm_num) hr0)
    have hsum := Real.sum_le_exp_of_nonneg hz2_pos.le 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have hpow : z2 ^ 5 / 120 ≤ Real.exp z2 := by
      have h2 : 0 ≤ z2 := hz2_pos.le
      nlinarith only [hsum, h2, sq_nonneg z2, pow_nonneg h2 3, pow_nonneg h2 4]
    have hinv : Real.exp (-z2) ≤ (z2 ^ 5 / 120)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hpow
    have hinv_eq : (z2 ^ 5 / 120)⁻¹ = 120 * (25 * r / 36) ^ 5 := by
      dsimp only [z2]; field_simp [hr0.ne']
    have hexp_le : Real.exp (-2 * (1 - r) * t) ≤ Real.exp (-z2) :=
      Real.exp_le_exp.mpr (by linarith only [hz2_lb])
    linarith only [hexp_le, hinv, hinv_eq]
  have h2r_le : (2 : ℝ) ^ (1 - r) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - r) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hr0])
      _ = 2 := Real.rpow_one 2
  have hpre_le : (2 - r) * (2 : ℝ) ^ (1 - r) ≤ 4 := by
    have h1 : 2 - r ≤ 2 := by linarith only [hr0]
    have h2 : 0 ≤ (2 : ℝ) ^ (1 - r) := Real.rpow_nonneg zero_le_two _
    nlinarith only [h1, h2r_le, h2]
  have he2t_le : 1 + r * Real.exp (-2 * t) ≤ 6 / 5 := by
    have h1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht0])
    nlinarith only [hr0, hr15, h1]
  have hterm1 : 2 * r * Real.exp (-(2 - r) * t) ≤ 48 * (50 / 81) ^ 4 * r ^ 5 := by
    calc 2 * r * Real.exp (-(2 - r) * t)
        ≤ 2 * r * (24 * (50 * r / 81) ^ 4) := by gcongr
      _ = 48 * (50 / 81) ^ 4 * r ^ 5 := by ring
  have hterm2 : (2 - r) * (2 : ℝ) ^ (1 - r) * Real.exp (-2 * (1 - r) * t) *
        (1 + r * Real.exp (-2 * t)) ≤ 576 * (25 / 36) ^ 5 * r ^ 5 := by
    have h1 : 0 ≤ (2 - r) * (2 : ℝ) ^ (1 - r) :=
      mul_nonneg (by linarith only [hr15]) (Real.rpow_nonneg zero_le_two _)
    have h2 : 0 ≤ Real.exp (-2 * (1 - r) * t) := (Real.exp_pos _).le
    have h3 : 0 ≤ 1 + r * Real.exp (-2 * t) := by positivity
    calc (2 - r) * (2 : ℝ) ^ (1 - r) * Real.exp (-2 * (1 - r) * t) *
          (1 + r * Real.exp (-2 * t))
        ≤ 4 * (120 * (25 * r / 36) ^ 5) * (6 / 5) := by gcongr
      _ = 576 * (25 / 36) ^ 5 * r ^ 5 := by ring
  have hr3 : r ^ 3 ≤ (1 / 5) ^ 3 := pow_le_pow_left₀ hr0.le hr15 3
  have hcoef : (48 * (50 / 81 : ℝ) ^ 4 + 576 * (25 / 36) ^ 5) * r ^ 3 < 1 := by
    have hnum : (48 * (50 / 81 : ℝ) ^ 4 + 576 * (25 / 36) ^ 5) * (1 / 5) ^ 3 < 1 := by norm_num
    nlinarith only [hr3, hnum]
  have hpoly : 0 < r ^ 2 - 48 * (50 / 81) ^ 4 * r ^ 5 - 576 * (25 / 36) ^ 5 * r ^ 5 := by
    have heq : r ^ 2 - 48 * (50 / 81) ^ 4 * r ^ 5 - 576 * (25 / 36) ^ 5 * r ^ 5 =
        r ^ 2 * (1 - (48 * (50 / 81) ^ 4 + 576 * (25 / 36) ^ 5) * r ^ 3) := by ring
    rw [heq]
    exact mul_pos (sq_pos_of_pos hr0) (sub_pos.mpr hcoef)
  linarith only [hbase, hterm1, hterm2, hpoly]

private lemma deriv_2A_step (a b t_min : ℝ) (ha0 : 0 < a) (hb : b ≤ 1 / 2)
    {r t : ℝ} (har : a ≤ r) (hrb : r ≤ b) (ht_lo : 27 / 10 ≤ t) (ht_min : t_min ≤ t)
    (ht_min0 : 0 ≤ t_min)
    (hpos : 0 < a ^ 2 - 2 * b * (1 + (2 - b) * t_min + ((2 - b) * t_min) ^ 2 / 2 +
        ((2 - b) * t_min) ^ 3 / 6 + ((2 - b) * t_min) ^ 4 / 24 +
        ((2 - b) * t_min) ^ 5 / 120 + ((2 - b) * t_min) ^ 6 / 720)⁻¹ -
      (2 - a) * (2 * (1 + 69314 / 100000 * a + (69314 / 100000 * a) ^ 2 / 2 +
        (69314 / 100000 * a) ^ 3 / 6 + (69314 / 100000 * a) ^ 4 / 24)⁻¹) *
        (1 + 2 * (1 - b) * t_min + (2 * (1 - b) * t_min) ^ 2 / 2 +
        (2 * (1 - b) * t_min) ^ 3 / 6 + (2 * (1 - b) * t_min) ^ 4 / 24 +
        (2 * (1 - b) * t_min) ^ 5 / 120 + (2 * (1 - b) * t_min) ^ 6 / 720)⁻¹ *
        (1 + b * (1 / 155))) :
    0 < deriv (cfilHtilde r) t - r * cfilHtilde r t := by
  have hr0 : 0 ≤ r := by linarith only [ha0, har]
  have hr1 : r ≤ 1 := by linarith only [hrb, hb]
  have hb0 : 0 ≤ b := by linarith only [ha0, har, hrb]
  have h2a0 : 0 ≤ 2 - a := by linarith only [har, hrb, hb]
  have ht0 : 0 ≤ t := by linarith only [ht_lo]
  have hbase := deriv_sub_mul_cfilHtilde_ge hr0 hr1 ht0
  have ha2 : a ^ 2 ≤ r ^ 2 := by nlinarith only [ha0, har]
  have hz1_le : (2 - b) * t_min ≤ (2 - r) * t :=
    mul_le_mul (by linarith only [hrb]) ht_min ht_min0 (by linarith only [hrb, hb])
  have hem : Real.exp (-(2 - r) * t) ≤
      (1 + (2 - b) * t_min + ((2 - b) * t_min) ^ 2 / 2 + ((2 - b) * t_min) ^ 3 / 6 +
        ((2 - b) * t_min) ^ 4 / 24 + ((2 - b) * t_min) ^ 5 / 120 +
        ((2 - b) * t_min) ^ 6 / 720)⁻¹ := by
    have hexp : Real.exp (-(2 - r) * t) ≤ Real.exp (-((2 - b) * t_min)) :=
      Real.exp_le_exp.mpr (by linarith only [hz1_le])
    exact hexp.trans (exp_neg_le_inv_sum6 (mul_nonneg (by linarith only [hb]) ht_min0))
  have hz2_le : 2 * (1 - b) * t_min ≤ 2 * (1 - r) * t :=
    mul_le_mul (by linarith only [hrb]) ht_min ht_min0 (by linarith only [hrb, hb])
  have he2 : Real.exp (-2 * (1 - r) * t) ≤
      (1 + 2 * (1 - b) * t_min + (2 * (1 - b) * t_min) ^ 2 / 2 +
        (2 * (1 - b) * t_min) ^ 3 / 6 + (2 * (1 - b) * t_min) ^ 4 / 24 +
        (2 * (1 - b) * t_min) ^ 5 / 120 + (2 * (1 - b) * t_min) ^ 6 / 720)⁻¹ := by
    have hexp : Real.exp (-2 * (1 - r) * t) ≤ Real.exp (-(2 * (1 - b) * t_min)) :=
      Real.exp_le_exp.mpr (by linarith only [hz2_le])
    exact hexp.trans (exp_neg_le_inv_sum6 (mul_nonneg (by linarith only [hb]) ht_min0))
  have hc2 : (2 : ℝ) ^ (1 - r) ≤
      2 * (1 + 69314 / 100000 * a + (69314 / 100000 * a) ^ 2 / 2 +
        (69314 / 100000 * a) ^ 3 / 6 + (69314 / 100000 * a) ^ 4 / 24)⁻¹ := by
    have heq : (2 : ℝ) ^ (1 - r) = 2 * Real.exp (-(Real.log 2 * r)) := by
      rw [show (1 - r : ℝ) = 1 + -r by ring, Real.rpow_add zero_lt_two, Real.rpow_one,
        Real.rpow_neg zero_le_two, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
    have hlog : 69314 / 100000 * a ≤ Real.log 2 * r :=
      mul_le_mul log_two_bounds.1 har ha0.le (by linarith only [log_two_bounds.1])
    have hexp : Real.exp (-(Real.log 2 * r)) ≤ Real.exp (-(69314 / 100000 * a)) :=
      Real.exp_le_exp.mpr (by linarith only [hlog])
    have h4 := hexp.trans (exp_neg_le_inv_sum4 (by positivity : 0 ≤ 69314 / 100000 * a))
    rw [heq]; gcongr
  have he2t : Real.exp (-2 * t) ≤ 1 / 155 := by
    have hexp : Real.exp (-2 * t) ≤ Real.exp (-(27 / 5)) :=
      Real.exp_le_exp.mpr (by linarith only [ht_lo])
    have h6 := hexp.trans (exp_neg_le_inv_sum6 (by norm_num : (0 : ℝ) ≤ 27 / 5))
    have hnum : (1 + (27 / 5 : ℝ) + (27 / 5) ^ 2 / 2 + (27 / 5) ^ 3 / 6 +
        (27 / 5) ^ 4 / 24 + (27 / 5) ^ 5 / 120 + (27 / 5) ^ 6 / 720)⁻¹ ≤ 1 / 155 := by norm_num
    linarith only [h6, hnum]
  have h2r_le : 2 - r ≤ 2 - a := by linarith only [har]
  have h1r_le : 1 + r * Real.exp (-2 * t) ≤ 1 + b * (1 / 155) := by gcongr
  have hterm1 : 2 * r * Real.exp (-(2 - r) * t) ≤
      2 * b * (1 + (2 - b) * t_min + ((2 - b) * t_min) ^ 2 / 2 + ((2 - b) * t_min) ^ 3 / 6 +
        ((2 - b) * t_min) ^ 4 / 24 + ((2 - b) * t_min) ^ 5 / 120 +
        ((2 - b) * t_min) ^ 6 / 720)⁻¹ := by gcongr
  have hz2_nn : 0 ≤ 2 * (1 - b) * t_min := mul_nonneg (by linarith only [hb]) ht_min0
  have hterm2 : (2 - r) * (2 : ℝ) ^ (1 - r) * Real.exp (-2 * (1 - r) * t) *
        (1 + r * Real.exp (-2 * t)) ≤
      (2 - a) * (2 * (1 + 69314 / 100000 * a + (69314 / 100000 * a) ^ 2 / 2 +
        (69314 / 100000 * a) ^ 3 / 6 + (69314 / 100000 * a) ^ 4 / 24)⁻¹) *
        (1 + 2 * (1 - b) * t_min + (2 * (1 - b) * t_min) ^ 2 / 2 +
        (2 * (1 - b) * t_min) ^ 3 / 6 + (2 * (1 - b) * t_min) ^ 4 / 24 +
        (2 * (1 - b) * t_min) ^ 5 / 120 + (2 * (1 - b) * t_min) ^ 6 / 720)⁻¹ *
        (1 + b * (1 / 155)) := by
    have h_a : 0 ≤ 2 - r := by linarith only [hr1]
    have h_b : 0 ≤ (2 : ℝ) ^ (1 - r) := Real.rpow_nonneg zero_le_two _
    have h_c : 0 ≤ Real.exp (-2 * (1 - r) * t) := (Real.exp_pos _).le
    have h_d : 0 ≤ 1 + r * Real.exp (-2 * t) := by positivity
    have h_e : 0 ≤ (1 + 69314 / 100000 * a + (69314 / 100000 * a) ^ 2 / 2 +
        (69314 / 100000 * a) ^ 3 / 6 + (69314 / 100000 * a) ^ 4 / 24)⁻¹ := by positivity
    have h_f : 0 ≤ (1 + 2 * (1 - b) * t_min + (2 * (1 - b) * t_min) ^ 2 / 2 +
        (2 * (1 - b) * t_min) ^ 3 / 6 + (2 * (1 - b) * t_min) ^ 4 / 24 +
        (2 * (1 - b) * t_min) ^ 5 / 120 + (2 * (1 - b) * t_min) ^ 6 / 720)⁻¹ := by positivity
    gcongr
  linarith only [hbase, ha2, hterm1, hterm2, hpos]

private lemma deriv_2A_mid_r {r t : ℝ} (hr0 : 1 / 5 ≤ r) (hr1 : r ≤ 1 / 2)
    (ht_cut : tCut r ≤ t) : 0 < deriv (cfilHtilde r) t - r * cfilHtilde r t := by
  rw [tCut_of_le_half hr1] at ht_cut
  have ht_lo : 27 / 10 ≤ t := (le_max_left _ _).trans ht_cut
  have ht_910 : 9 / (10 * r) ≤ t := (le_max_right _ _).trans ht_cut
  have hr_pos : 0 < r := by linarith only [hr0]
  have h910_bound : ∀ {b : ℝ}, 0 < b → r ≤ b → 9 / (10 * b) ≤ t := fun {b} hb0 hrb ↦ by
    have h1 : 9 / (10 * b) ≤ 9 / (10 * r) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hrb])
    exact h1.trans ht_910
  rcases le_or_gt r (1 / 4) with h1 | h1
  · exact deriv_2A_step (1 / 5) (1 / 4) (18 / 5) (by norm_num) (by norm_num)
      hr0 h1 ht_lo (by linarith only [h910_bound (by norm_num : (0 : ℝ) < 1 / 4) h1])
      (by norm_num) (by norm_num)
  rcases le_or_gt r (29 / 100) with h2 | h2
  · exact deriv_2A_step (1 / 4) (29 / 100) (90 / 29) (by norm_num) (by norm_num)
      h1.le h2 ht_lo (by linarith only [h910_bound (by norm_num : (0 : ℝ) < 29 / 100) h2])
      (by norm_num) (by norm_num)
  rcases le_or_gt r (31 / 100) with h3 | h3
  · exact deriv_2A_step (29 / 100) (31 / 100) (90 / 31) (by norm_num) (by norm_num)
      h2.le h3 ht_lo (by linarith only [h910_bound (by norm_num : (0 : ℝ) < 31 / 100) h3])
      (by norm_num) (by norm_num)
  rcases le_or_gt r (33 / 100) with h4 | h4
  · exact deriv_2A_step (31 / 100) (33 / 100) (30 / 11) (by norm_num) (by norm_num)
      h3.le h4 ht_lo (by linarith only [h910_bound (by norm_num : (0 : ℝ) < 33 / 100) h4])
      (by norm_num) (by norm_num)
  rcases le_or_gt r (9 / 25) with h5 | h5
  · exact deriv_2A_step (33 / 100) (9 / 25) (27 / 10) (by norm_num) (by norm_num)
      h4.le h5 ht_lo ht_lo (by norm_num) (by norm_num)
  rcases le_or_gt r (2 / 5) with h6 | h6
  · exact deriv_2A_step (9 / 25) (2 / 5) (27 / 10) (by norm_num) (by norm_num)
      h5.le h6 ht_lo ht_lo (by norm_num) (by norm_num)
  rcases le_or_gt r (9 / 20) with h7 | h7
  · exact deriv_2A_step (2 / 5) (9 / 20) (27 / 10) (by norm_num) (by norm_num)
      h6.le h7 ht_lo ht_lo (by norm_num) (by norm_num)
  · exact deriv_2A_step (9 / 20) (1 / 2) (27 / 10) (by norm_num) (by norm_num)
      h7.le hr1 ht_lo ht_lo (by norm_num) (by norm_num)

private lemma deriv_2B_ge {r t : ℝ} (hr_half : 1 / 2 < r) (hr1 : r < 1)
    (ht : 22 / 10 ≤ t) :
    (1 - (1 - r)) ^ 2 - (1 + (1 - r)) * ((2 : ℝ) ^ (1 - r) * Real.exp (-(1 - r) * t) ^ 2) ≤
      deriv (cfilHtilde r) t - r * cfilHtilde r t := by
  set u : ℝ := 1 - r
  have hu0 : 0 < u := sub_pos.mpr hr1
  have hu_half : u < 1 / 2 := by dsimp only [u]; linarith only [hr_half]
  have hr0 : 0 < r := by linarith only [hr_half]
  set Em : ℝ := Real.exp (-t)
  set E2 : ℝ := Real.exp (-2 * t)
  set eu : ℝ := Real.exp (-u * t)
  set L1 : ℝ := (2 : ℝ) ^ u * eu
  set L2 : ℝ := (2 : ℝ) ^ u * eu ^ 2
  have hE2 : E2 = Em ^ 2 := by dsimp only [E2, Em]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hem2rt : Real.exp (-(2 - r) * t) = Em * eu := by
    dsimp only [Em, eu, u]; rw [← Real.exp_add]; congr 1; ring
  have hcoshr_neg : L1 * Em * (1 - u * E2) ≤ (Real.cosh t) ^ (r - 1) * Em := by
    rw [show r - 1 = -u by dsimp only [u]; ring, cosh_eq_half_exp]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (Real.exp_pos t).le]
    have h2u : (1 / 2 : ℝ) ^ (-u) = (2 : ℝ) ^ u := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
    have hexpu : (Real.exp t) ^ (-u) = eu := by
      rw [← Real.exp_mul]; dsimp only [eu]; congr 1; ring
    have h1u : 1 - u * E2 ≤ (1 + E2) ^ (-u) :=
      one_sub_mul_le_rpow_neg (Real.exp_pos _).le hu0.le
    rw [h2u, hexpu]
    have hmul := mul_le_mul_of_nonneg_left h1u (by positivity : 0 ≤ L1 * Em)
    linarith only [hmul, show L1 * Em * (1 + E2) ^ (-u) =
      (2 : ℝ) ^ u * eu * (1 + E2) ^ (-u) * Em by dsimp only [L1]; ring]
  have h2coshr : 2 * (Real.cosh t) ^ r * Real.exp (-(2 - r) * t) ≤ L2 * (1 + (1 - u) * E2) := by
    rw [hem2rt, cosh_eq_half_exp]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (Real.exp_pos t).le]
    have h2u : 2 * (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ u := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
        show u = 1 + -r by dsimp only [u]; ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    have hexpu2 : (Real.exp t) ^ r * (Em * eu) = eu ^ 2 := by
      rw [← Real.exp_mul]; dsimp only [Em, eu, u]
      rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    have h1u : (1 + E2) ^ r ≤ 1 + (1 - u) * E2 := by
      have h := rpow_one_add_le (Real.exp_pos (-2 * t)).le hr0.le hr1.le
      linarith only [h, show r * E2 = (1 - u) * E2 by dsimp only [u, E2]; ring]
    have hmul := mul_le_mul_of_nonneg_left h1u (by positivity : 0 ≤ L2)
    have hrew : 2 * ((1 / 2 : ℝ) ^ r * (Real.exp t) ^ r * (1 + E2) ^ r) * (Em * eu) =
        L2 * (1 + E2) ^ r := by
      calc 2 * ((1 / 2 : ℝ) ^ r * (Real.exp t) ^ r * (1 + E2) ^ r) * (Em * eu)
          = (2 * (1 / 2 : ℝ) ^ r) * ((Real.exp t) ^ r * (Em * eu)) * (1 + E2) ^ r := by ring
        _ = L2 * (1 + E2) ^ r := by rw [h2u, hexpu2]
    linarith only [hmul, hrew]
  have h1m_nn : 0 ≤ 1 - Real.exp (-(2 - r) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr1, ht]))
  have h2r_pos : 0 ≤ 2 - r := by linarith only [hr1]
  have hstep : (4 - r ^ 2) * E2 + r * (r + 2 * L1 * Em * (1 - u * E2)) * (1 - Em * eu) -
      (2 - r) * (r * (Em * eu) + L2 * (1 + (1 - u) * E2)) ≤
      deriv (cfilHtilde r) t - r * cfilHtilde r t := by
    rw [deriv_sub_mul_cfilHtilde_eq, hem2rt]
    have h1m : 0 ≤ 1 - Em * eu := by rw [← hem2rt]; exact h1m_nn
    have h2c : 2 * L1 * Em * (1 - u * E2) ≤ 2 * (Real.cosh t) ^ (r - 1) * Real.exp (-t) := by
      linarith only [hcoshr_neg]
    have hsub1 : r * (r + 2 * L1 * Em * (1 - u * E2)) * (1 - Em * eu) ≤
        r * (r + 2 * (Real.cosh t) ^ (r - 1) * Real.exp (-t)) * (1 - Em * eu) := by gcongr
    have h2c' : 2 * (Real.cosh t) ^ r * (Em * eu) ≤ L2 * (1 + (1 - u) * E2) := by
      rw [← hem2rt]; exact h2coshr
    have hsub2 : (2 - r) * (r * (Em * eu) + 2 * (Real.cosh t) ^ r * (Em * eu)) ≤
        (2 - r) * (r * (Em * eu) + L2 * (1 + (1 - u) * E2)) := by gcongr
    have hring1 : (2 - r) * (r + 2 * (Real.cosh t) ^ r) * (Em * eu) =
        (2 - r) * (r * (Em * eu) + 2 * (Real.cosh t) ^ r * (Em * eu)) := by ring
    have hE2_eq : E2 = Real.exp (-2 * t) := rfl
    linarith only [hsub1, hsub2, hring1, hE2_eq]
  have hEm_le : Em ≤ 1 / 8 := by
    have hexp : Real.exp (-t) ≤ Real.exp (-(22 / 10)) :=
      Real.exp_le_exp.mpr (by linarith only [ht])
    have h4 := hexp.trans (exp_neg_le_inv_sum4 (by norm_num : (0 : ℝ) ≤ 22 / 10))
    have hnum : (1 + (22 / 10 : ℝ) + (22 / 10) ^ 2 / 2 + (22 / 10) ^ 3 / 6 +
        (22 / 10) ^ 4 / 24)⁻¹ ≤ 1 / 8 := by norm_num
    linarith only [h4, hnum]
  have heu_le : eu ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hu0, ht])
  have hL1_le : L1 ≤ 1 := by
    have heq : L1 = Real.exp (u * (Real.log 2 - t)) := by
      dsimp only [L1, eu]; rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]; congr 1; ring
    rw [heq, Real.exp_le_one_iff]
    nlinarith only [hu0, ht, log_two_bounds.2]
  have hL1_eu_le : L1 * eu ≤ 1 :=
    (mul_le_mul hL1_le heu_le (Real.exp_pos _).le zero_le_one).trans (by norm_num)
  have hL2_le : L2 ≤ 1 := by
    have heq : L2 = L1 * eu := by dsimp only [L1, L2]; ring
    linarith only [heq, hL1_eu_le]
  have heu_le_L1 : eu ≤ L1 := by
    have h2u : 1 ≤ (2 : ℝ) ^ u := Real.one_le_rpow one_le_two hu0.le
    calc eu = 1 * eu := (one_mul eu).symm
      _ ≤ (2 : ℝ) ^ u * eu := by gcongr
  have hdrop1 : 0 ≤ 2 * r * Em * (L1 - eu) := by
    have := sub_nonneg.mpr heu_le_L1; positivity
  have hdrop2 : 0 ≤ 2 * r * L1 * u * E2 ^ 2 * eu := by positivity
  have hb1 : 2 * r * L1 * eu ≤ 2 * r := by nlinarith only [hr0, hL1_eu_le]
  have hb2 : 2 * r * L1 * u * Em ≤ 2 * r * u * (1 / 8) := by
    have hprod : L1 * Em ≤ 1 * (1 / 8) := mul_le_mul hL1_le hEm_le (Real.exp_pos _).le zero_le_one
    have hru : 0 ≤ 2 * r * u := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod hru
    linarith only [hmul]
  have hb3 : (1 - u ^ 2) * L2 ≤ 1 - u ^ 2 := by
    have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu0, hu_half]
    exact mul_le_of_le_one_right h1u2 hL2_le
  have he2_coef : 0 ≤ (4 - r ^ 2) - 2 * r * L1 * eu - 2 * r * L1 * u * Em - (1 - u ^ 2) * L2 := by
    have hid : 4 - (1 - u) ^ 2 - 2 * (1 - u) - 2 * (1 - u) * u * (1 / 8) - (1 - u ^ 2) =
        u * (15 + u) / 4 := by ring
    have hu_nn : 0 ≤ u * (15 + u) / 4 := by positivity
    rw [show r = 1 - u by dsimp only [u]; ring] at hb1 hb2 ⊢
    linarith only [hb1, hb2, hb3, hid, hu_nn]
  have hdrop3 : 0 ≤ E2 * ((4 - r ^ 2) - 2 * r * L1 * eu -
      2 * r * L1 * u * Em - (1 - u ^ 2) * L2) := mul_nonneg (Real.exp_pos _).le he2_coef
  have hid_main : (4 - r ^ 2) * E2 + r * (r + 2 * L1 * Em * (1 - u * E2)) * (1 - Em * eu) -
        (2 - r) * (r * (Em * eu) + L2 * (1 + (1 - u) * E2)) -
        ((1 - u) ^ 2 - (1 + u) * L2) =
      2 * r * Em * (L1 - eu) + 2 * r * L1 * u * E2 ^ 2 * eu +
        E2 * ((4 - r ^ 2) - 2 * r * L1 * eu - 2 * r * L1 * u * Em - (1 - u ^ 2) * L2) := by
    rw [hE2, show r = 1 - u by dsimp only [u]; ring]; ring
  linarith only [hstep, hdrop1, hdrop2, hdrop3, hid_main]

private lemma poly2B_step (a b : ℝ) (ha0 : 0 ≤ a) {u : ℝ} (hau : a ≤ u) (hub : u ≤ b)
    (hpos : 0 < 7 / 10 + 89 / 200 * a + 69343957 / 12000000 * a ^ 6 -
      (9287 / 6000 * b ^ 2 + 535279 / 240000 * b ^ 3 +
        16766143 / 12000000 * b ^ 4 + 1874161 / 500000 * b ^ 5)) :
    0 < 7 / 10 + 89 / 200 * u - 9287 / 6000 * u ^ 2 - 535279 / 240000 * u ^ 3 -
      16766143 / 12000000 * u ^ 4 - 1874161 / 500000 * u ^ 5 +
      69343957 / 12000000 * u ^ 6 := by
  have hu0 : 0 ≤ u := ha0.trans hau
  have h1 : 7 / 10 + 89 / 200 * a + 69343957 / 12000000 * a ^ 6 ≤
      7 / 10 + 89 / 200 * u + 69343957 / 12000000 * u ^ 6 := by gcongr
  have h2 : 9287 / 6000 * u ^ 2 + 535279 / 240000 * u ^ 3 +
        16766143 / 12000000 * u ^ 4 + 1874161 / 500000 * u ^ 5 ≤
      9287 / 6000 * b ^ 2 + 535279 / 240000 * b ^ 3 +
        16766143 / 12000000 * b ^ 4 + 1874161 / 500000 * b ^ 5 := by gcongr
  linarith only [hpos, h1, h2]

private lemma deriv_2B_gt_half {r t : ℝ} (hr_half : 1 / 2 < r) (hr1 : r < 1)
    (ht_cut : tCut r ≤ t) : 0 < deriv (cfilHtilde r) t - r * cfilHtilde r t := by
  rw [tCut_of_gt_half hr_half] at ht_cut
  have hbase := deriv_2B_ge hr_half hr1 ht_cut
  set u : ℝ := 1 - r
  have hu0 : 0 < u := sub_pos.mpr hr1
  have hu_half : u ≤ 1 / 2 := by dsimp only [u]; linarith only [hr_half]
  set x : ℝ := 37 / 10 * u
  set q5 : ℝ := x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120
  have hx0 : 0 ≤ x := by positivity
  have hq5_pos : 0 < 1 + q5 := by positivity
  have hL2_eq : (2 : ℝ) ^ u * Real.exp (-u * t) ^ 2 = Real.exp (-(2 * t - Real.log 2) * u) := by
    rw [Real.rpow_def_of_pos zero_lt_two, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hL2_le : (2 : ℝ) ^ u * Real.exp (-u * t) ^ 2 ≤ (1 + q5)⁻¹ := by
    have hcoeff : 37 / 10 ≤ 2 * t - Real.log 2 := by linarith only [ht_cut, log_two_le_tight]
    have hmul : x ≤ (2 * t - Real.log 2) * u := by
      dsimp only [x]; nlinarith only [hcoeff, hu0]
    have hexp : Real.exp (-(2 * t - Real.log 2) * u) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith only [hmul])
    have hpade := one_sub_exp_neg_ge_pade5 hx0
    have heq : (x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) /
        (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) = 1 - (1 + q5)⁻¹ := by
      dsimp only [q5]; field_simp [hq5_pos.ne']; ring
    have hexp_inv : Real.exp (-x) ≤ (1 + q5)⁻¹ := by linarith only [hpade, heq]
    linarith only [hL2_eq, hexp, hexp_inv]
  have hid : (1 - u) ^ 2 - (1 + u) * (1 + q5)⁻¹ =
      (u / (1 + q5)) * (7 / 10 + 89 / 200 * u - 9287 / 6000 * u ^ 2 -
        535279 / 240000 * u ^ 3 - 16766143 / 12000000 * u ^ 4 -
        1874161 / 500000 * u ^ 5 + 69343957 / 12000000 * u ^ 6) := by
    field_simp [hq5_pos.ne']; dsimp only [q5, x]; ring
  have hpoly : 0 < 7 / 10 + 89 / 200 * u - 9287 / 6000 * u ^ 2 - 535279 / 240000 * u ^ 3 -
      16766143 / 12000000 * u ^ 4 - 1874161 / 500000 * u ^ 5 +
      69343957 / 12000000 * u ^ 6 := by
    rcases le_or_gt u (1 / 4) with h1 | h1
    · exact poly2B_step 0 (1 / 4) le_rfl hu0.le h1 (by norm_num)
    rcases le_or_gt u (5 / 16) with h2 | h2
    · exact poly2B_step (1 / 4) (5 / 16) (by norm_num) h1.le h2 (by norm_num)
    rcases le_or_gt u (3 / 8) with h3 | h3
    · exact poly2B_step (5 / 16) (3 / 8) (by norm_num) h2.le h3 (by norm_num)
    rcases le_or_gt u (7 / 16) with h4 | h4
    · exact poly2B_step (3 / 8) (7 / 16) (by norm_num) h3.le h4 (by norm_num)
    · exact poly2B_step (7 / 16) (1 / 2) (by norm_num) h4.le hu_half (by norm_num)
  have hprod : 0 < (1 - u) ^ 2 - (1 + u) * (1 + q5)⁻¹ := by
    rw [hid]; exact mul_pos (div_pos hu0 hq5_pos) hpoly
  have h1u : 0 ≤ 1 + u := by linarith only [hu0]
  nlinarith only [hbase, hL2_le, hprod, h1u]

/-- For `r ∈ (0, 1)` and `t ≥ tCut r`, the derivative `deriv (cfilHtilde r) t` strictly exceeds
`r * cfilHtilde r t`. -/
lemma deriv_sub_mul_cfilHtilde_pos {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht : tCut r ≤ t) : 0 < deriv (cfilHtilde r) t - r * cfilHtilde r t := by
  rcases le_or_gt r (1 / 5) with h1 | h1
  · exact deriv_2A_small_r hr0 h1 ht
  rcases le_or_gt r (1 / 2) with h2 | h2
  · exact deriv_2A_mid_r h1.le h2 ht
  · exact deriv_2B_gt_half h2 hr1 ht

end Papers.arxiv_2510_11443
