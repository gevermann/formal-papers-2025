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
# Low-$r$ Medium-$t$ Nonpositivity of `cfilHtilde` ($p \ge 2$), Lower Band

This module proves that `cfilHtilde r t ≤ 0` for $r \in (0, 1/2]$ and
$7/2 \le t \le t_{\mathrm{cut}}(r)$, as well as for $r \in (0, 1/3]$ and $4/5 \le t \le 7/2$.

## Main declarations

* `Papers.arxiv_2510_11443.cfilHtilde_nonpos_1C_large`: nonpositivity for $r \in (0, 1/2]$ and
  $7/2 \le t \le t_{\mathrm{cut}}(r)$.
* `Papers.arxiv_2510_11443.cfilHtilde_nonpos_1C_lo`: nonpositivity for $r \in (0, 1/3]$ and
  $4/5 \le t \le \min(7/2, t_{\mathrm{cut}}(r))$.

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

private lemma cfil_1C_em_mul_ub {r t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (ht0 : 0 < t) :
    Real.exp (-r * t) * cfilHtilde r t ≤
      (2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-r * t)) *
        (1 - Real.exp (-2 * t) * Real.exp (r * t)) +
      (2 - r) * Real.exp (-2 * t) * (Real.exp (r * t) - Real.exp (-r * t)) -
      (2 : ℝ) ^ (1 - r) * r * Real.exp (-2 * t) * (1 - (1 - r) / 2 * Real.exp (-2 * t)) *
        (1 - Real.exp (-2 * t) * Real.exp (r * t)) := by
  set E := Real.exp (r * t)
  set Em := Real.exp (-r * t)
  set E2 := Real.exp (-2 * t)
  set D := 2 - r - (2 : ℝ) ^ (1 - r)
  have hcoshr := cosh_rpow_ge_half_exp (t := t) hr0.le (by linarith only [hr1])
  have h2r : 2 * (2 : ℝ) ^ (-r) = (2 : ℝ) ^ (1 - r) := by
    rw [show (1 - r : ℝ) = 1 + -r by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  have h2c : (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) ≤
      2 * (Real.cosh t) ^ r := by
    have hmul := mul_le_mul_of_nonneg_left hcoshr zero_le_two
    have hlhs : 2 * ((2 : ℝ) ^ (-r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2)) =
        (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) := by
      linear_combination E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) * h2r
    linarith only [hmul, hlhs]
  have he2e : E2 * E = Real.exp (-(2 - r) * t) := by
    dsimp only [E2, E]; rw [← Real.exp_add]; congr 1; ring
  have h1mx_nn : 0 ≤ 1 - E2 * E := by
    rw [he2e]; exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr1, ht0]))
  have hEmE : Em * E = 1 := by
    dsimp only [Em, E]; rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hH_ub : cfilHtilde r t ≤
      (2 - r) * (E - E2) -
        (r + (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2)) *
          (1 - E2 * E) := by
    rw [cfilHtilde_def]
    rw [← he2e]
    have hmul := mul_le_mul_of_nonneg_right (by linarith only [h2c] :
      r + (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) ≤
        r + 2 * (Real.cosh t) ^ r) h1mx_nn
    linarith only [hmul]
  have hEm_mul := mul_le_mul_of_nonneg_left hH_ub (Real.exp_pos (-r * t)).le
  have hid : Em * ((2 - r) * (E - E2) -
        (r + (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2)) *
          (1 - E2 * E)) =
      (D - r * Em) * (1 - E2 * E) + (2 - r) * E2 * (E - Em) -
        (2 : ℝ) ^ (1 - r) * r * E2 * (1 - (1 - r) / 2 * E2) * (1 - E2 * E) := by
    dsimp only [D]
    linear_combination
      ((2 - r) - (2 : ℝ) ^ (1 - r) * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) * (1 - E2 * E)) *
        hEmE
  linarith only [hEm_mul, hid]

lemma cfilHtilde_nonpos_1C_large {r t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (ht_lo : 7 / 2 ≤ t) (ht_cut : t ≤ tCut r) : cfilHtilde r t ≤ 0 := by
  rw [tCut_of_le_half hr1] at ht_cut
  have ht_910 : t ≤ 9 / (10 * r) := by
    rcases max_cases (27 / 10 : ℝ) (9 / (10 * r)) with h | h
    · linarith only [ht_lo, h.1, ht_cut]
    · linarith only [h.1, ht_cut]
  have hrt : r * t ≤ 9 / 10 := by
    have := mul_le_mul_of_nonneg_left ht_910 hr0.le
    rwa [show r * (9 / (10 * r)) = 9 / 10 by field_simp [hr0.ne']] at this
  have hrt0 : 0 ≤ r * t := by positivity
  have hE_ub : Real.exp (r * t) ≤ 246 / 100 := by
    have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) (n := 7)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    exact (Real.exp_le_exp.mpr hrt).trans (by linarith only [h])
  have hEm_lb : 4065 / 10000 ≤ Real.exp (-r * t) := by
    have h := exp_neg_ge_poly7 (by norm_num : (0 : ℝ) ≤ 9 / 10); norm_num at h
    have h1 := Real.exp_le_exp.mpr (by linarith only [hrt] : -(9 / 10 : ℝ) ≤ -r * t)
    linarith only [h, h1]
  have hexp7_lb : 1080 ≤ Real.exp 7 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 4) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    have he7 : Real.exp 7 = (Real.exp (7 / 4)) ^ 4 := by
      rw [show (7 : ℝ) = 7 / 4 + 7 / 4 + 7 / 4 + 7 / 4 by ring,
        Real.exp_add, Real.exp_add, Real.exp_add]; ring
    rw [he7]
    calc (1080 : ℝ) ≤ (57519 / 10000 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp (7 / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [h]) 4
  have hE2_ub : Real.exp (-2 * t) ≤ 1 / 1080 := by
    have h1 : Real.exp (-2 * t) ≤ Real.exp (-7) :=
      Real.exp_le_exp.mpr (by linarith only [ht_lo])
    rw [Real.exp_neg 7] at h1
    exact h1.trans ((inv_anti₀ (by norm_num) hexp7_lb).trans (by norm_num))
  have htE2_ub : t * Real.exp (-2 * t) ≤ 7 / 2160 := by
    set v := t - 7 / 2
    have htv : t ≤ 7 / 2 * Real.exp (2 * v) := by
      have h1 := Real.add_one_le_exp (2 * v)
      have h2 : t ≤ 7 / 2 * (1 + 2 * v) := by dsimp only [v]; linarith only [ht_lo]
      linarith only [h1, h2]
    have hexp_v : Real.exp (-2 * t) = Real.exp (-7) * Real.exp (-2 * v) := by
      dsimp only [v]; rw [← Real.exp_add]; congr 1; ring
    have hev : Real.exp (2 * v) * Real.exp (-2 * v) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have hmul : t * Real.exp (-2 * t) ≤ 7 / 2 * Real.exp (-7) := by
      calc t * Real.exp (-2 * t) ≤ (7 / 2 * Real.exp (2 * v)) * Real.exp (-2 * t) :=
            mul_le_mul_of_nonneg_right htv (Real.exp_pos _).le
        _ = 7 / 2 * Real.exp (-7) * (Real.exp (2 * v) * Real.exp (-2 * v)) := by
            rw [hexp_v]; ring
        _ = 7 / 2 * Real.exp (-7) := by rw [hev, mul_one]
    have hexp_neg7 : Real.exp (-7) ≤ 1 / 1080 := by
      rw [Real.exp_neg 7]; exact (inv_anti₀ (by norm_num) hexp7_lb).trans (by norm_num)
    linarith only [hmul, hexp_neg7]
  have hE_diff : Real.exp (r * t) - Real.exp (-r * t) ≤ 23 / 10 * (r * t) := by
    have ha := Real.exp_bound' hrt0 (by linarith only [hrt]) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ha; norm_num at ha
    have hb := exp_neg_alternating_nonneg 6 hrt0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
    rw [show -(r * t) = -r * t by ring] at hb
    have hx2 : (r * t) ^ 2 ≤ 81 / 100 := by nlinarith only [hrt0, hrt]
    have hx4 : (r * t) ^ 4 ≤ 6561 / 10000 := by nlinarith only [hx2, sq_nonneg (r * t)]
    have hcoeff : 2 + (r * t) ^ 2 / 3 + 11 / 600 * (r * t) ^ 4 ≤ 23 / 10 := by
      linarith only [hx2, hx4]
    have hmul := mul_le_mul_of_nonneg_left hcoeff hrt0
    have hid : r * t * (2 + (r * t) ^ 2 / 3 + 11 / 600 * (r * t) ^ 4) =
        2 * (r * t) + (r * t) ^ 3 / 3 + 11 / 600 * (r * t) ^ 5 := by ring
    linarith only [ha, hb, hmul, hid]
  have hD_ub := (two_sub_r_sub_two_rpow_bounds hr0.le hr1).2
  have hDm_ub : 2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-r * t) ≤ -202 / 10000 * r := by
    have hmul := mul_le_mul_of_nonneg_left hEm_lb hr0.le
    nlinarith only [hD_ub, hmul, sq_nonneg r]
  have h1mx_lb : 997 / 1000 ≤ 1 - Real.exp (-2 * t) * Real.exp (r * t) := by
    have hprod : Real.exp (-2 * t) * Real.exp (r * t) ≤ (1 / 1080) * (246 / 100) :=
      mul_le_mul hE2_ub hE_ub (Real.exp_pos _).le (by norm_num)
    linarith only [hprod]
  have htail_nn : 0 ≤ (2 : ℝ) ^ (1 - r) * r * Real.exp (-2 * t) *
      (1 - (1 - r) / 2 * Real.exp (-2 * t)) * (1 - Real.exp (-2 * t) * Real.exp (r * t)) := by
    have h1 : 0 ≤ 1 - (1 - r) / 2 * Real.exp (-2 * t) := by
      have hm : (1 - r) / 2 * Real.exp (-2 * t) ≤ 1 * (1 / 1080) :=
        mul_le_mul (by linarith only [hr0]) hE2_ub (Real.exp_pos _).le zero_le_one
      linarith only [hm]
    have h2r_nn : 0 ≤ (2 : ℝ) ^ (1 - r) := Real.rpow_nonneg zero_le_two _
    have h1mx_nn : 0 ≤ 1 - Real.exp (-2 * t) * Real.exp (r * t) := by linarith only [h1mx_lb]
    positivity
  have hterm1 : (2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-r * t)) *
      (1 - Real.exp (-2 * t) * Real.exp (r * t)) ≤ (-202 / 10000 * r) * (997 / 1000) := by
    have h1 := mul_le_mul_of_nonneg_right hDm_ub
      (by linarith only [h1mx_lb] : 0 ≤ 1 - Real.exp (-2 * t) * Real.exp (r * t))
    have h2 : (-202 / 10000 * r) * (1 - Real.exp (-2 * t) * Real.exp (r * t)) ≤
        (-202 / 10000 * r) * (997 / 1000) := by nlinarith only [hr0, h1mx_lb]
    exact h1.trans h2
  have hterm2 : (2 - r) * Real.exp (-2 * t) * (Real.exp (r * t) - Real.exp (-r * t)) ≤
      2 * (23 / 10 * (r * (7 / 2160))) := by
    have h2mr_nn : 0 ≤ 2 - r := by linarith only [hr1]
    have hE2_nn : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
    have h1 : (2 - r) * Real.exp (-2 * t) * (Real.exp (r * t) - Real.exp (-r * t)) ≤
        (2 - r) * Real.exp (-2 * t) * (23 / 10 * (r * t)) :=
      mul_le_mul_of_nonneg_left hE_diff (mul_nonneg h2mr_nn hE2_nn)
    have h2 : (2 - r) * Real.exp (-2 * t) * (23 / 10 * (r * t)) =
        (2 - r) * (23 / 10) * r * (t * Real.exp (-2 * t)) := by ring
    have h3 : (2 - r) * (23 / 10) * r * (t * Real.exp (-2 * t)) ≤
        2 * (23 / 10) * r * (7 / 2160) := by
      have hm1 : (2 - r) * (23 / 10) * r ≤ 2 * (23 / 10) * r := by nlinarith only [hr0]
      exact mul_le_mul hm1 htE2_ub (mul_nonneg (by linarith only [ht_lo]) hE2_nn) (by positivity)
    linarith only [h1, h2, h3]
  have hsum : Real.exp (-r * t) * cfilHtilde r t ≤ 0 := by
    have hub := cfil_1C_em_mul_ub hr0 hr1 (by linarith only [ht_lo])
    nlinarith only [hub, hterm1, hterm2, htail_nn, hr0]
  exact nonpos_of_mul_nonpos_right hsum (Real.exp_pos (-r * t))

private def loC0 (tb e2h e2l : ℝ) : ℝ :=
  -e2h ^ 2 * e2l + 3 * e2h * e2l + 4 * e2h * tb + 6137 / 10000 * e2h - 2 * e2l - 6137 / 10000

private def loC1 (ta tb e2h e2l : ℝ) : ℝ :=
  -e2h ^ 2 * e2l + e2h ^ 2 * e2l / tb + 13863 / 20000 * e2h ^ 2 * e2l / ta + 2 * e2h * e2l -
    e2h * e2l / tb - 41589 / 20000 * e2h * e2l / ta - 23863 / 10000 * e2h +
    2 / 5 * e2h / tb + 13863 / 10000 * e2l / ta + 1 - 2 / 5 / tb

private def loC2 (ta tb e2h e2l : ℝ) : ℝ :=
  -7 / 10 * e2h ^ 2 * e2l + e2h ^ 2 * e2l / tb - 1 / 5 * e2h ^ 2 * e2l / tb ^ 2 +
    13863 / 20000 * e2h ^ 2 * e2l / ta - 13863 / 20000 * e2h ^ 2 * e2l / (ta * tb) +
    7 / 5 * e2h * e2l + 3 / 5 * e2h * e2l / tb ^ 2 - 13863 / 10000 * e2h * e2l / ta +
    13863 / 20000 * e2h * e2l / (ta * tb) + 2 / 3 * e2h * tb - 7041 / 100000 * e2h +
    2 / 5 * e2h / tb - 2 / 5 * e2l / tb ^ 2 - 1 / 2

private def loC3 (ta tb e2h e2l : ℝ) : ℝ :=
  7 / 10 * e2h ^ 2 * e2l / tb - 1 / 5 * e2h ^ 2 * e2l / tb ^ 2 + 1 / 5 * e2h ^ 2 * e2l / tb ^ 3 +
    97041 / 200000 * e2h ^ 2 * e2l / ta - 13863 / 20000 * e2h ^ 2 * e2l / (ta * tb) +
    2 / 5 * e2h * e2l / tb ^ 2 - 1 / 5 * e2h * e2l / tb ^ 3 - 97041 / 100000 * e2h * e2l / ta -
    7 / 10 * e2h + 7 / 25 * e2h / tb + 1 / 6

private def loC4 (ta tb e2h e2l : ℝ) : ℝ :=
  -7 / 50 * e2h ^ 2 * e2l / tb ^ 2 + 1 / 5 * e2h ^ 2 * e2l / tb ^ 3 -
    97041 / 200000 * e2h ^ 2 * e2l / (ta * tb) + 7 / 25 * e2h * e2l / tb ^ 2 +
    11 / 300 * e2h * tb + 9 / 40 * e2h - 1 / 24

private def loC5 (tb e2h e2l : ℝ) : ℝ :=
  7 / 50 * e2h ^ 2 * e2l / tb ^ 3 - 61 / 600 * e2h + 1 / 120

private lemma loPoly_eq {ta tb e2h e2l x : ℝ} (hta : ta ≠ 0) (htb : tb ≠ 0) :
    (3863 / 10000 - 2 / 5 * (x / tb) -
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)) *
        (1 - e2h * (1 + x + 7 / 10 * x ^ 2)) +
      (2 - x / tb) * e2h * tb * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4) -
      (2 - 13863 / 10000 * (x / ta) + 2 / 5 * (x / tb) ^ 2) * e2l *
        (1 - (1 - x / tb) / 2 * e2h) * (1 - e2h * (1 + x + 7 / 10 * x ^ 2)) =
    loC0 tb e2h e2l + loC1 ta tb e2h e2l * x + loC2 ta tb e2h e2l * x ^ 2 +
      loC3 ta tb e2h e2l * x ^ 3 + loC4 ta tb e2h e2l * x ^ 4 +
      loC5 tb e2h e2l * x ^ 5 + (e2h / 48) * x ^ 6 - (7 * e2h / 1200) * x ^ 7 := by
  dsimp only [loC0, loC1, loC2, loC3, loC4, loC5]
  field_simp [hta, htb]; ring

private lemma cfilHtilde_1C_lo_step (ta tb e2h e2l xm : ℝ) {r t : ℝ}
    (hta : 4 / 5 ≤ ta) (htab : ta ≤ tb) (htb : tb ≤ 7 / 2)
    (he2h_poly : (1 - ta / 2 + (ta / 2) ^ 2 / 2 - (ta / 2) ^ 3 / 6 +
      (ta / 2) ^ 4 / 24 - (ta / 2) ^ 5 / 120 + (ta / 2) ^ 6 / 720) ^ 4 ≤ e2h)
    (he2h_ub : e2h ≤ 21 / 100)
    (he2l_poly : e2l ≤ (1 - tb / 2 + (tb / 2) ^ 2 / 2 - (tb / 2) ^ 3 / 6 +
      (tb / 2) ^ 4 / 24 - (tb / 2) ^ 5 / 120 + (tb / 2) ^ 6 / 720 - (tb / 2) ^ 7 / 5040) ^ 4)
    (he2l_nn : 0 ≤ e2l)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 3) (ht_lo : ta ≤ t) (ht_hi : t ≤ tb)
    (hxm_ub : xm ≤ 9 / 10) (hx_le : r * t ≤ xm)
    (hc2t : loC2 ta tb e2h e2l + max (loC3 ta tb e2h e2l) 0 * xm +
      max (loC4 ta tb e2h e2l) 0 * xm ^ 2 + max (loC5 tb e2h e2l) 0 * xm ^ 3 +
      e2h / 48 * xm ^ 4 ≤ 0)
    (hinc : 0 ≤ loC1 ta tb e2h e2l + 2 * (loC2 ta tb e2h e2l +
      max (loC3 ta tb e2h e2l) 0 * xm + max (loC4 ta tb e2h e2l) 0 * xm ^ 2 +
      max (loC5 tb e2h e2l) 0 * xm ^ 3 + e2h / 48 * xm ^ 4) * xm)
    (hend : loC0 tb e2h e2l + loC1 ta tb e2h e2l * xm + (loC2 ta tb e2h e2l +
      max (loC3 ta tb e2h e2l) 0 * xm + max (loC4 ta tb e2h e2l) 0 * xm ^ 2 +
      max (loC5 tb e2h e2l) 0 * xm ^ 3 + e2h / 48 * xm ^ 4) * xm ^ 2 ≤ 0) :
    cfilHtilde r t ≤ 0 := by
  have hta_pos : 0 < ta := by linarith only [hta]
  have htb_pos : 0 < tb := by linarith only [hta_pos, htab]
  have ht_pos : 0 < t := by linarith only [hta_pos, ht_lo]
  have he2h_nn : 0 ≤ e2h := by
    have h1 := exp_neg_le_poly6 (show 0 ≤ ta / 2 by positivity)
    exact (pow_nonneg (Real.exp_pos _).le 4).trans
      ((pow_le_pow_left₀ (Real.exp_pos _).le h1 4).trans he2h_poly)
  have hE2_ub : Real.exp (-2 * t) ≤ e2h := by
    have h0 : Real.exp (-2 * t) ≤ Real.exp (-2 * ta) :=
      Real.exp_le_exp.mpr (by linarith only [ht_lo])
    have heq : Real.exp (-2 * ta) = (Real.exp (-(ta / 2))) ^ 4 := by
      rw [show -2 * ta = -(ta / 2) + -(ta / 2) + -(ta / 2) + -(ta / 2) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add]; ring
    have h1 := exp_neg_le_poly6 (show 0 ≤ ta / 2 by positivity)
    exact h0.trans (heq ▸ (pow_le_pow_left₀ (Real.exp_pos _).le h1 4).trans he2h_poly)
  have hE2_lb : e2l ≤ Real.exp (-2 * t) := by
    have h0 : Real.exp (-2 * tb) ≤ Real.exp (-2 * t) :=
      Real.exp_le_exp.mpr (by linarith only [ht_hi])
    have heq : Real.exp (-2 * tb) = (Real.exp (-(tb / 2))) ^ 4 := by
      rw [show -2 * tb = -(tb / 2) + -(tb / 2) + -(tb / 2) + -(tb / 2) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add]; ring
    have h1 := exp_neg_ge_poly7 (show 0 ≤ tb / 2 by positivity)
    have h2 : 0 ≤ 1 - tb / 2 + (tb / 2) ^ 2 / 2 - (tb / 2) ^ 3 / 6 + (tb / 2) ^ 4 / 24 -
        (tb / 2) ^ 5 / 120 + (tb / 2) ^ 6 / 720 - (tb / 2) ^ 7 / 5040 := by
      have ht2 : tb / 2 ≤ 7 / 4 := by linarith only [htb]
      have htb0 : 0 ≤ tb / 2 := by positivity
      have ha : (tb / 2) ^ 7 / 5040 ≤ (tb / 2) ^ 6 / 720 := by
        nlinarith only [htb0, ht2, pow_nonneg htb0 6]
      have hb : (tb / 2) ^ 5 / 120 ≤ (tb / 2) ^ 4 / 24 := by
        nlinarith only [htb0, ht2, pow_nonneg htb0 4]
      have hc : (tb / 2) ^ 3 / 6 ≤ (tb / 2) ^ 2 / 2 := by
        nlinarith only [htb0, ht2, sq_nonneg (tb / 2)]
      nlinarith only [htb0, ht2, ha, hb, hc, sq_nonneg (tb / 2 - 1)]
    exact he2l_poly.trans ((pow_le_pow_left₀ h2 h1 4).trans (heq ▸ h0))
  set x := r * t
  have hx0 : 0 < x := mul_pos hr0 ht_pos
  have hx_910 : x ≤ 9 / 10 := hx_le.trans hxm_ub
  have hxtb_le : x / tb ≤ r := by
    rw [div_le_iff₀ htb_pos]; exact mul_le_mul_of_nonneg_left ht_hi hr0.le
  have hr_le_xta : r ≤ x / ta := by
    rw [le_div_iff₀ hta_pos]; exact mul_le_mul_of_nonneg_left ht_lo hr0.le
  have hE_ub : Real.exp x ≤ 1 + x + 7 / 10 * x ^ 2 := by
    have hb := Real.exp_bound' hx0.le (by linarith only [hx_910]) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
    have hx2 : x ^ 2 ≤ 81 / 100 := by nlinarith only [hx0, hx_910]
    have hpoly : 1 / 2 + x / 6 + x ^ 2 / 24 + x ^ 3 / 100 ≤ 7 / 10 := by
      nlinarith only [hx0, hx_910, hx2]
    linarith only [hb, mul_le_mul_of_nonneg_left hpoly (sq_nonneg x)]
  set Eml := 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120
  have hEml_le : Eml ≤ Real.exp (-x) := by
    have h := exp_neg_alternating_nonneg 6 hx0.le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    dsimp only [Eml]; linarith only [h]
  have hEml_ge : 3863 / 10000 ≤ Eml := by
    set d := 9 / 10 - x
    have hd : 0 ≤ d := sub_nonneg.mpr hx_910
    have hid : Eml = d ^ 5 / 120 + d ^ 4 / 240 + 101 / 1200 * d ^ 3 +
        767 / 4000 * d ^ 2 + 32867 / 80000 * d + 1623667 / 4000000 := by
      dsimp only [Eml, d]; ring
    rw [hid]; nlinarith only [pow_nonneg hd 5, pow_nonneg hd 4, pow_nonneg hd 3, sq_nonneg d, hd]
  have hD_bounds := two_sub_r_sub_two_rpow_bounds hr0.le (by linarith only [hr1])
  have hterm1_fac : (2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-x)) / r ≤
      3863 / 10000 - 2 / 5 * (x / tb) - Eml := by
    have h1 : 2 - r - (2 : ℝ) ^ (1 - r) ≤ r * (3863 / 10000 - 2 / 5 * r) := by
      linarith only [hD_bounds.2]
    have h2 : (2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-x)) / r ≤
        3863 / 10000 - 2 / 5 * r - Real.exp (-x) := by
      rw [div_le_iff₀ hr0]; linarith only [h1]
    linarith only [h2, hxtb_le, hEml_le]
  have hterm1_nonpos : 3863 / 10000 - 2 / 5 * (x / tb) - Eml ≤ 0 := by
    have hxtb0 : 0 ≤ x / tb := div_nonneg hx0.le htb_pos.le
    linarith only [hEml_ge, hxtb0]
  have h1mx_nn : 0 ≤ 1 - e2h * (1 + x + 7 / 10 * x ^ 2) := by
    have hx2 : x ^ 2 ≤ 81 / 100 := by nlinarith only [hx0, hx_910]
    have heu : 1 + x + 7 / 10 * x ^ 2 ≤ 2467 / 1000 := by linarith only [hx_910, hx2]
    linarith only [mul_le_mul he2h_ub heu (by positivity) (by norm_num)]
  have h1mx_le : 1 - e2h * (1 + x + 7 / 10 * x ^ 2) ≤ 1 - Real.exp (-2 * t) * Real.exp x := by
    linarith only [mul_le_mul hE2_ub hE_ub (Real.exp_pos _).le he2h_nn]
  have hterm1 : (2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-x)) / r *
      (1 - Real.exp (-2 * t) * Real.exp x) ≤
      (3863 / 10000 - 2 / 5 * (x / tb) - Eml) * (1 - e2h * (1 + x + 7 / 10 * x ^ 2)) :=
    (mul_le_mul_of_nonneg_right hterm1_fac (h1mx_nn.trans h1mx_le)).trans
      (mul_le_mul_of_nonpos_left h1mx_le hterm1_nonpos)
  have hterm2_diff :
      (Real.exp x - Real.exp (-x)) / r ≤ tb * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4) := by
    have ha := Real.exp_bound' hx0.le (by linarith only [hx_910]) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ha; norm_num at ha
    have hdiff : Real.exp x - Real.exp (-x) ≤ x * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4) := by
      dsimp only [Eml] at hEml_le
      have hid : x * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4) =
          (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100) -
            (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) := by ring
      linarith only [ha, hEml_le, hid]
    rw [div_le_iff₀ hr0]
    calc Real.exp x - Real.exp (-x)
        ≤ x * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4) := hdiff
      _ ≤ (r * tb) * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_hi hr0.le) (by positivity)
      _ = tb * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4) * r := by ring
  have hterm2 : (2 - r) * Real.exp (-2 * t) * ((Real.exp x - Real.exp (-x)) / r) ≤
      (2 - x / tb) * e2h * tb * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4) := by
    have h1 : (2 - r) * Real.exp (-2 * t) ≤ (2 - x / tb) * e2h :=
      mul_le_mul (by linarith only [hxtb_le]) hE2_ub (Real.exp_pos _).le
        (by linarith only [hr1, hxtb_le])
    have h2 : 0 ≤ (Real.exp x - Real.exp (-x)) / r :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hx0]))) hr0.le
    have h3 : (2 - r) * Real.exp (-2 * t) * ((Real.exp x - Real.exp (-x)) / r) ≤
        (2 - x / tb) * e2h * (tb * (2 + x ^ 2 / 3 + 11 / 600 * x ^ 4)) :=
      mul_le_mul h1 hterm2_diff h2 (mul_nonneg (by linarith only [hr1, hxtb_le]) he2h_nn)
    linarith only [h3]
  have hterm3 : (2 - 13863 / 10000 * (x / ta) + 2 / 5 * (x / tb) ^ 2) * e2l *
      (1 - (1 - x / tb) / 2 * e2h) * (1 - e2h * (1 + x + 7 / 10 * x ^ 2)) ≤
      (2 : ℝ) ^ (1 - r) * Real.exp (-2 * t) * (1 - (1 - r) / 2 * Real.exp (-2 * t)) *
        (1 - Real.exp (-2 * t) * Real.exp x) := by
    have h2r_lb : 2 - 13863 / 10000 * (x / ta) + 2 / 5 * (x / tb) ^ 2 ≤ (2 : ℝ) ^ (1 - r) := by
      have h1 : 2 - 13863 / 10000 * r + 2 / 5 * r ^ 2 ≤ (2 : ℝ) ^ (1 - r) := by
        linarith only [hD_bounds.2]
      have hsq : (x / tb) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (div_nonneg hx0.le htb_pos.le) hxtb_le 2
      linarith only [h1, hr_le_xta, hsq]
    have h2r_lb_nn : 0 ≤ 2 - 13863 / 10000 * (x / ta) + 2 / 5 * (x / tb) ^ 2 := by
      have hxta : x / ta ≤ 9 / 8 := by rw [div_le_iff₀ hta_pos]; linarith only [hx_910, hta]
      nlinarith only [hxta, sq_nonneg (x / tb)]
    have h1mr_le : (1 - r) / 2 * Real.exp (-2 * t) ≤ (1 - x / tb) / 2 * e2h :=
      mul_le_mul (by linarith only [hxtb_le]) hE2_ub (Real.exp_pos _).le
        (by linarith only [hr1, hxtb_le])
    have h1mr_nn : 0 ≤ 1 - (1 - x / tb) / 2 * e2h := by
      have hx_tb_nn : 0 ≤ x / tb := div_nonneg hx0.le htb_pos.le
      have h1 : (1 - x / tb) / 2 * e2h ≤ (1 / 2) * (21 / 100) := by
        nlinarith only [hx_tb_nn, he2h_ub, he2h_nn]
      linarith only [h1]
    have hp1 : (2 - 13863 / 10000 * (x / ta) + 2 / 5 * (x / tb) ^ 2) * e2l ≤
        (2 : ℝ) ^ (1 - r) * Real.exp (-2 * t) :=
      mul_le_mul h2r_lb hE2_lb he2l_nn (h2r_lb_nn.trans h2r_lb)
    have hp2 : (2 - 13863 / 10000 * (x / ta) + 2 / 5 * (x / tb) ^ 2) * e2l *
        (1 - (1 - x / tb) / 2 * e2h) ≤
        (2 : ℝ) ^ (1 - r) * Real.exp (-2 * t) * (1 - (1 - r) / 2 * Real.exp (-2 * t)) :=
      mul_le_mul hp1 (by linarith only [h1mr_le]) h1mr_nn
        (mul_nonneg (h2r_lb_nn.trans h2r_lb) (Real.exp_pos _).le)
    exact mul_le_mul hp2 h1mx_le h1mx_nn
      (mul_nonneg (mul_nonneg (h2r_lb_nn.trans h2r_lb) (Real.exp_pos _).le)
        (h1mr_nn.trans (by linarith only [h1mr_le])))
  have hcomb : Real.exp (-x) * cfilHtilde r t / r ≤
      loC0 tb e2h e2l + loC1 ta tb e2h e2l * x + loC2 ta tb e2h e2l * x ^ 2 +
        loC3 ta tb e2h e2l * x ^ 3 + loC4 ta tb e2h e2l * x ^ 4 +
        loC5 tb e2h e2l * x ^ 5 + (e2h / 48) * x ^ 6 - (7 * e2h / 1200) * x ^ 7 := by
    have hub := div_le_div_of_nonneg_right (cfil_1C_em_mul_ub hr0 (by linarith only [hr1]) ht_pos)
      hr0.le
    have hsplit : ((2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-x)) *
          (1 - Real.exp (-2 * t) * Real.exp x) +
        (2 - r) * Real.exp (-2 * t) * (Real.exp x - Real.exp (-x)) -
        (2 : ℝ) ^ (1 - r) * r * Real.exp (-2 * t) * (1 - (1 - r) / 2 * Real.exp (-2 * t)) *
          (1 - Real.exp (-2 * t) * Real.exp x)) / r =
        (2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-x)) / r *
          (1 - Real.exp (-2 * t) * Real.exp x) +
        (2 - r) * Real.exp (-2 * t) * ((Real.exp x - Real.exp (-x)) / r) -
        (2 : ℝ) ^ (1 - r) * Real.exp (-2 * t) * (1 - (1 - r) / 2 * Real.exp (-2 * t)) *
          (1 - Real.exp (-2 * t) * Real.exp x) := by field_simp [hr0.ne']
    have heq := loPoly_eq (e2h := e2h) (e2l := e2l) (x := x) hta_pos.ne' htb_pos.ne'
    dsimp only [x, Eml] at hsplit hub heq hterm1 hterm2 hterm3 ⊢
    rw [show -(r * t) = -r * t by ring] at hsplit hterm1 hterm2 ⊢
    linarith only [hub, hsplit, hterm1, hterm2, hterm3, heq]
  have hpoly_quad : loC0 tb e2h e2l + loC1 ta tb e2h e2l * x + loC2 ta tb e2h e2l * x ^ 2 +
      loC3 ta tb e2h e2l * x ^ 3 + loC4 ta tb e2h e2l * x ^ 4 +
      loC5 tb e2h e2l * x ^ 5 + (e2h / 48) * x ^ 6 - (7 * e2h / 1200) * x ^ 7 ≤ 0 := by
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have h3 : loC3 ta tb e2h e2l * x ^ 3 ≤ max (loC3 ta tb e2h e2l) 0 * xm * x ^ 2 := by
      have h1 :=
        mul_le_mul_of_nonneg_right (le_max_left (loC3 ta tb e2h e2l) 0) (pow_nonneg hx0.le 3)
      have h2 := mul_le_mul_of_nonneg_left hx_le (le_max_right (loC3 ta tb e2h e2l) 0)
      nlinarith only [h1, h2, hx2]
    have h4 : loC4 ta tb e2h e2l * x ^ 4 ≤ max (loC4 ta tb e2h e2l) 0 * xm ^ 2 * x ^ 2 := by
      have h1 :=
        mul_le_mul_of_nonneg_right (le_max_left (loC4 ta tb e2h e2l) 0) (pow_nonneg hx0.le 4)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx_le 2)
        (le_max_right (loC4 ta tb e2h e2l) 0)
      nlinarith only [h1, h2, hx2]
    have h5 : loC5 tb e2h e2l * x ^ 5 ≤ max (loC5 tb e2h e2l) 0 * xm ^ 3 * x ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left (loC5 tb e2h e2l) 0) (pow_nonneg hx0.le 5)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx_le 3)
        (le_max_right (loC5 tb e2h e2l) 0)
      nlinarith only [h1, h2, hx2]
    have h6 : e2h / 48 * x ^ 6 ≤ e2h / 48 * xm ^ 4 * x ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx_le 4)
        (show 0 ≤ e2h / 48 by positivity)
      nlinarith only [h, hx2]
    have h7 : 0 ≤ 7 * e2h / 1200 * x ^ 7 := by positivity
    have hq := quad_inc_nonpos hx_le hc2t hinc hend
    linarith only [h3, h4, h5, h6, h7, hq]
  have hnonpos : Real.exp (-r * t) * cfilHtilde r t / r ≤ 0 := by
    have h1 := hcomb.trans hpoly_quad
    rwa [show (-x : ℝ) = -r * t by dsimp only [x]; ring] at h1
  have hmul : Real.exp (-r * t) * cfilHtilde r t ≤ 0 := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg hnonpos hr0.le
    rwa [div_mul_cancel₀ _ hr0.ne'] at h1
  exact nonpos_of_mul_nonpos_right hmul (Real.exp_pos (-r * t))

lemma cfilHtilde_nonpos_1C_lo {r t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 3)
    (ht_lo : 4 / 5 ≤ t) (ht_hi : t ≤ 7 / 2) (ht_cut : t ≤ tCut r) : cfilHtilde r t ≤ 0 := by
  have hrt_910 : r * t ≤ 9 / 10 := by
    rw [tCut_of_le_half (by linarith only [hr1])] at ht_cut
    rcases le_or_gt t (27 / 10) with h27 | h27
    · nlinarith only [hr0, hr1, ht_lo, h27]
    · have ht9 : t ≤ 9 / (10 * r) := by
        rcases max_cases (27 / 10 : ℝ) (9 / (10 * r)) with h | h
        · linarith only [h27, h.1, ht_cut]
        · linarith only [h.1, ht_cut]
      have hm := mul_le_mul_of_nonneg_left ht9 hr0.le
      rwa [show r * (9 / (10 * r)) = 9 / 10 by field_simp [hr0.ne']] at hm
  rcases le_or_gt t (41 / 50) with h | h
  · exact cfilHtilde_1C_lo_step (4 / 5) (41 / 50) (20190 / 100000) (19398 / 100000) (41 / 150)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 ht_lo h (by norm_num) (by nlinarith only [hr0, hr1, h])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (21 / 25) with h1 | h1
  · exact cfilHtilde_1C_lo_step (41 / 50) (21 / 25) (19399 / 100000) (18637 / 100000) (21 / 75)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h.le h1 (by norm_num) (by nlinarith only [hr0, hr1, h1])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (87 / 100) with h2 | h2
  · exact cfilHtilde_1C_lo_step (21 / 25) (87 / 100) (18638 / 100000) (17552 / 100000) (87 / 300)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h1.le h2 (by norm_num) (by nlinarith only [hr0, hr1, h2])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (91 / 100) with h3 | h3
  · exact cfilHtilde_1C_lo_step (87 / 100) (91 / 100) (17553 / 100000) (16202 / 100000)
      (91 / 300) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hr0 hr1 h2.le h3 (by norm_num) (by nlinarith only [hr0, hr1, h3])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (19 / 20) with h4 | h4
  · exact cfilHtilde_1C_lo_step (91 / 100) (19 / 20) (16203 / 100000) (14956 / 100000) (19 / 60)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h3.le h4 (by norm_num) (by nlinarith only [hr0, hr1, h4])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t 1 with h5 | h5
  · exact cfilHtilde_1C_lo_step (19 / 20) 1 (14957 / 100000) (13533 / 100000) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h4.le h5 (by norm_num) (by nlinarith only [hr0, hr1, h5])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (53 / 50) with h6 | h6
  · exact cfilHtilde_1C_lo_step 1 (53 / 50) (13534 / 100000) (12003 / 100000) (53 / 150)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h5.le h6 (by norm_num) (by nlinarith only [hr0, hr1, h6])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (23 / 20) with h7 | h7
  · exact cfilHtilde_1C_lo_step (53 / 50) (23 / 20) (12004 / 100000) (10025 / 100000) (23 / 60)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h6.le h7 (by norm_num) (by nlinarith only [hr0, hr1, h7])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (127 / 100) with h8 | h8
  · exact cfilHtilde_1C_lo_step (23 / 20) (127 / 100) (10027 / 100000) (7886 / 100000) (127 / 300)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h7.le h8 (by norm_num) (by nlinarith only [hr0, hr1, h8])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (7 / 5) with h9 | h9
  · exact cfilHtilde_1C_lo_step (127 / 100) (7 / 5) (7888 / 100000) (6080 / 100000) (7 / 15)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h8.le h9 (by norm_num) (by nlinarith only [hr0, hr1, h9])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (39 / 25) with h10 | h10
  · exact cfilHtilde_1C_lo_step (7 / 5) (39 / 25) (6082 / 100000) (4415 / 100000) (39 / 75)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h9.le h10 (by norm_num) (by nlinarith only [hr0, hr1, h10])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (7 / 4) with h11 | h11
  · exact cfilHtilde_1C_lo_step (39 / 25) (7 / 4) (4417 / 100000) (3019 / 100000) (7 / 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h10.le h11 (by norm_num) (by nlinarith only [hr0, hr1, h11])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (99 / 50) with h12 | h12
  · exact cfilHtilde_1C_lo_step (7 / 4) (99 / 50) (3022 / 100000) (1905 / 100000) (99 / 150)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h11.le h12 (by norm_num) (by nlinarith only [hr0, hr1, h12])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (11 / 5) with h13 | h13
  · exact cfilHtilde_1C_lo_step (99 / 50) (11 / 5) (1910 / 100000) (1227 / 100000) (11 / 15)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h12.le h13 (by norm_num) (by nlinarith only [hr0, hr1, h13])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (49 / 20) with h14 | h14
  · exact cfilHtilde_1C_lo_step (11 / 5) (49 / 20) (1233 / 100000) (743 / 100000) (49 / 60)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h13.le h14 (by norm_num) (by nlinarith only [hr0, hr1, h14])
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  rcases le_or_gt t (14 / 5) with h15 | h15
  · exact cfilHtilde_1C_lo_step (49 / 20) (14 / 5) (752 / 100000) (367 / 100000) (9 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h14.le h15 (by norm_num) hrt_910
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])
  · exact cfilHtilde_1C_lo_step (14 / 5) (7 / 2) (381 / 100000) (87 / 100000) (9 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr0 hr1 h15.le ht_hi (by norm_num) hrt_910
      (by norm_num [loC2, loC3, loC4, loC5]) (by norm_num [loC1, loC2, loC3, loC4, loC5])
      (by norm_num [loC0, loC1, loC2, loC3, loC4, loC5])

end Papers.arxiv_2510_11443
