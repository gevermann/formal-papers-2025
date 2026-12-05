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

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLieb

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# High-Exponent Estimates for the Carlen–Frank–Ivanisvili–Lieb Inequality

This module establishes the positivity of `cfilHtilde r t` on $r \in [23/12, 2)$ and
$t \in [1/2, 3/2]$, used in `CarlenFrankIvanisviliLiebMid` for Equation (6.1) when $p \in (1, 2]$.

## Main declarations

* `Papers.arxiv_2510_11443.cfilHtilde_nonneg_branch2`: nonnegativity of `cfilHtilde r t` for
  $r \in [23/12, 2)$ and $t \in [1/2, 3/2]$.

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

private lemma exp_mul_exp_neg (z : ℝ) : Real.exp z * Real.exp (-z) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma exp_two_mul (z : ℝ) : Real.exp (2 * z) = (Real.exp z) ^ 2 := by
  rw [show 2 * z = z + z by ring, Real.exp_add, sq]

private lemma exp_neg_two_mul (z : ℝ) : Real.exp (-2 * z) = (Real.exp (-z)) ^ 2 := by
  rw [show -2 * z = -z + -z by ring, Real.exp_add, sq]

private lemma cfil_mid_poly2 (u t E2 Em2 L : ℝ) :
    u * (E2 * (1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6) - Em2) -
      ((2 - u) + 2 * ((E2 + 2 + Em2) / 4) * (1 - u * L + (u * L) ^ 2 / 2)) *
        (u * t - (u * t) ^ 2 / 2 + (u * t) ^ 3 / 6) =
    u * ((E2 - Em2 - (3 + (E2 + Em2) / 2) * t) +
      u * (-t * E2 + (1 + (E2 + 2 + Em2) / 2 * L) * t + (3 + (E2 + Em2) / 2) * (t ^ 2 / 2)) +
      u ^ 2 * ((t ^ 2 / 2) * E2 - (E2 + 2 + Em2) / 4 * L ^ 2 * t -
        (1 + (E2 + 2 + Em2) / 2 * L) * (t ^ 2 / 2) - (3 + (E2 + Em2) / 2) * (t ^ 3 / 6)) +
      u ^ 3 * (-(t ^ 3 / 6) * E2 + (E2 + 2 + Em2) / 4 * L ^ 2 * (t ^ 2 / 2) +
        (1 + (E2 + 2 + Em2) / 2 * L) * (t ^ 3 / 6)) -
      u ^ 4 * ((E2 + 2 + Em2) / 4 * L ^ 2 * (t ^ 3 / 6))) := by ring

private lemma exp_quad_lb_on {a b t c : ℝ} (ha : a ≤ t) (_hb : t ≤ b) (hc : c ≤ Real.exp a)
    (hc0 : 0 ≤ c) : c ^ 2 * (1 + 2 * (t - a)) ≤ (Real.exp t) ^ 2 := by
  have h1 : 1 + (t - a) ≤ Real.exp (t - a) := by linarith [Real.add_one_le_exp (t - a)]
  have h2 : c * (1 + (t - a)) ≤ Real.exp t := by
    calc c * (1 + (t - a)) ≤ Real.exp a * Real.exp (t - a) := by gcongr
      _ = Real.exp t := by rw [← Real.exp_add, add_sub_cancel]
  have h3 : (c * (1 + (t - a))) ^ 2 ≤ (Real.exp t) ^ 2 := by gcongr
  nlinarith only [h3, sq_nonneg c, sq_nonneg (t - a)]
private lemma cfil_b2_le1_step {t : ℝ} (a b c d L0 : ℝ) (ht0 : 0 ≤ t) (ht_le1 : t ≤ 1)
    (hab : a < b)
    (hat : a ≤ t) (htb : t ≤ b) (hc0 : 0 ≤ c) (hca : c ≤ Real.exp a) (hd0 : 0 ≤ d)
    (hcd : 1 ≤ c * d) (ha_num : L0 + (1 + a / 2) * d ^ 2 + 3 * a ≤ (1 - a / 2) * c ^ 2)
    (hb_num : L0 + (1 + b / 2) * d ^ 2 + 3 * b ≤ (1 - b / 2) * (c ^ 2 * (1 + 2 * (b - a)))) :
    L0 ≤ Real.exp (2 * t) - Real.exp (-2 * t) -
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * t := by
  have hE2 := exp_two_mul t
  have hEm2 := exp_neg_two_mul t
  rw [hE2, hEm2]
  have hq := exp_quad_lb_on hat htb hca hc0
  have h1 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1 - t / 2 by linarith only [ht_le1])
  have hconc : (b - a) * ((1 - t / 2) * (c ^ 2 * (1 + 2 * (t - a)))) =
      (b - t) * ((1 - a / 2) * c ^ 2) +
        (t - a) * ((1 - b / 2) * (c ^ 2 * (1 + 2 * (b - a)))) +
        (b - a) * c ^ 2 * (t - a) * (b - t) := by ring
  have hRem : 0 ≤ (b - a) * c ^ 2 * (t - a) * (b - t) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hat)) (sub_nonneg.mpr htb)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlin_eq : (b - t) * (L0 + (1 + a / 2) * d ^ 2 + 3 * a) +
      (t - a) * (L0 + (1 + b / 2) * d ^ 2 + 3 * b) =
      (b - a) * (L0 + (1 + t / 2) * d ^ 2 + 3 * t) := by ring
  have hfa := mul_le_mul_of_nonneg_left ha_num (sub_nonneg.mpr htb)
  have hfb := mul_le_mul_of_nonneg_left hb_num (sub_nonneg.mpr hat)
  have hE_side : (b - a) * (L0 + (1 + t / 2) * d ^ 2 + 3 * t) ≤
      (b - a) * ((1 - t / 2) * Real.exp t ^ 2) := by
    nlinarith only [h1, hconc, hRem, hfa, hfb, hlin_eq, hba]
  have hE_bound : L0 + (1 + t / 2) * d ^ 2 + 3 * t ≤ (1 - t / 2) * Real.exp t ^ 2 :=
    le_of_mul_le_mul_left hE_side hba
  have hEm_le : Real.exp (-t) ≤ d := by
    have het : c ≤ Real.exp t := hca.trans (Real.exp_le_exp.mpr hat)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos t)]; nlinarith only [het, hcd, hd0]
  have hEm_sq : Real.exp (-t) ^ 2 ≤ d ^ 2 := by gcongr
  have hEm_side : (1 + t / 2) * Real.exp (-t) ^ 2 ≤ (1 + t / 2) * d ^ 2 := by gcongr
  linarith only [hE_bound, hEm_side]
private lemma cfil_b2_le1_d2_from_ub {t L : ℝ} (a b E_hi D2_lo : ℝ) (ht0 : 0 < t)
    (hL_12 : 12 / 100 ≤ L) (ha12 : 1 / 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb1 : b ≤ 1)
    (_hE0 : 0 ≤ E_hi) (hEt : Real.exp t ≤ E_hi)
    (hnum : D2_lo ≤ (128 / 100) * a + 3 * (a ^ 2 / 2) - (b - b ^ 2 / 4) * E_hi ^ 2) :
    D2_lo ≤ -t * Real.exp (2 * t) +
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * t +
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * (t ^ 2 / 2) := by
  have hE2 := exp_two_mul t
  have hEm2 := exp_neg_two_mul t
  rw [hE2, hEm2]
  have hE_164 : (164 / 100 : ℝ) ≤ Real.exp t := by
    have h := exp_ge_sum7 (by norm_num : (0 : ℝ) ≤ 1 / 2); norm_num at h
    exact (by linarith only [h] : (164 / 100 : ℝ) ≤ Real.exp (1 / 2)).trans
      (Real.exp_le_exp.mpr (by linarith only [ha12, hat]))
  have hE_sq : (164 / 100 : ℝ) ^ 2 ≤ Real.exp t ^ 2 := by gcongr
  have hEm_sq : 0 ≤ Real.exp (-t) ^ 2 := sq_nonneg _
  have hL_fac : (128 / 100 : ℝ) ≤ 1 + (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 2 * L := by
    nlinarith only [hE_sq, hEm_sq, hL_12]
  have hL_term : (128 / 100 : ℝ) * t ≤
      (1 + (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 2 * L) * t :=
    mul_le_mul_of_nonneg_right hL_fac ht0.le
  have hquad_pos : 0 ≤ (Real.exp (-t) ^ 2 / 2) * (t ^ 2 / 2) := by positivity
  have hring : (128 / 100 : ℝ) * t + 3 * (t ^ 2 / 2) - (t - t ^ 2 / 4) * Real.exp t ^ 2 =
      -t * Real.exp t ^ 2 + (128 / 100) * t + (3 + Real.exp t ^ 2 / 2) * (t ^ 2 / 2) := by ring
  have hE2_ub : Real.exp t ^ 2 ≤ E_hi ^ 2 := by gcongr
  have htb_nn : 0 ≤ t - t ^ 2 / 4 := by nlinarith only [ha12, hat, htb, hb1, sq_nonneg t]
  have htb_le : t - t ^ 2 / 4 ≤ b - b ^ 2 / 4 := by
    nlinarith only [ha12, hat, htb, hb1, sq_nonneg (t - b)]
  have h1 : (t - t ^ 2 / 4) * Real.exp t ^ 2 ≤ (b - b ^ 2 / 4) * E_hi ^ 2 :=
    mul_le_mul htb_le hE2_ub (sq_nonneg _) (by linarith only [htb_nn, htb_le])
  have h2 : (128 / 100 : ℝ) * a + 3 * (a ^ 2 / 2) ≤ (128 / 100) * t + 3 * (t ^ 2 / 2) := by
    gcongr
  linarith only [hring, hL_term, hquad_pos, hnum, h1, h2]
private lemma cfil_b2_le1_d3_from_ub {t L : ℝ} (b E_hi D3_lo : ℝ) (ht1 : 1 / 2 ≤ t)
    (htb : t ≤ b) (hb1 : b ≤ 1) (hL0 : 0 ≤ L) (hL_ub : L ≤ t - 31 / 100) (_hE0 : 0 ≤ E_hi)
    (hEt : Real.exp t ≤ E_hi)
    (hnum : D3_lo ≤ (1 / 8 : ℝ) * (164 / 100) ^ 2 -
      ((E_hi ^ 2 + 2 + (61 / 100) ^ 2) / 4 * (69 / 100) ^ 2 * b +
        (1 + (E_hi ^ 2 + 2 + (61 / 100) ^ 2) / 2 * (69 / 100)) * (b ^ 2 / 2) +
        (3 + (E_hi ^ 2 + (61 / 100) ^ 2) / 2) * (b ^ 3 / 6))) :
    D3_lo ≤ (t ^ 2 / 2) * Real.exp (2 * t) -
      (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * t -
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * (t ^ 2 / 2) -
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * (t ^ 3 / 6) := by
  have hE2 := exp_two_mul t
  have hEm2 := exp_neg_two_mul t
  rw [hE2, hEm2]
  have ht0 : 0 < t := by linarith only [ht1]
  have hE2_1 : Real.exp t ^ 2 ≤ E_hi ^ 2 := by gcongr
  have hEm_61 : Real.exp (-t) ≤ 61 / 100 := by
    have h := exp_neg_le_poly6 (by norm_num : (0 : ℝ) ≤ 1 / 2); norm_num at h
    exact (Real.exp_le_exp.mpr (by linarith only [ht1] : -t ≤ -(1 / 2))).trans
      (by linarith only [h])
  have hEm2_1 : Real.exp (-t) ^ 2 ≤ (61 / 100) ^ 2 := by gcongr
  have hL_1 : L ≤ 69 / 100 := by linarith only [hL_ub, htb, hb1]
  have hL2_1 : L ^ 2 ≤ (69 / 100) ^ 2 := by gcongr
  have ht_b_sq : t ^ 2 ≤ b ^ 2 := by gcongr
  have ht_b_cb : t ^ 3 ≤ b ^ 3 := by gcongr
  have ha : (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 4 * L ^ 2 * t ≤
      (E_hi ^ 2 + 2 + (61 / 100) ^ 2) / 4 * (69 / 100) ^ 2 * b := by gcongr
  have hb : (1 + (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 2 * L) * (t ^ 2 / 2) ≤
      (1 + (E_hi ^ 2 + 2 + (61 / 100) ^ 2) / 2 * (69 / 100)) * (b ^ 2 / 2) := by gcongr
  have hc : (3 + (Real.exp t ^ 2 + Real.exp (-t) ^ 2) / 2) * (t ^ 3 / 6) ≤
      (3 + (E_hi ^ 2 + (61 / 100) ^ 2) / 2) * (b ^ 3 / 6) := by gcongr
  have hE_164 : (164 / 100 : ℝ) ≤ Real.exp t := by
    have h := exp_ge_sum7 (by norm_num : (0 : ℝ) ≤ 1 / 2); norm_num at h
    exact (by linarith only [h] : (164 / 100 : ℝ) ≤ Real.exp (1 / 2)).trans
      (Real.exp_le_exp.mpr ht1)
  have hd_lb : (1 / 8 : ℝ) * (164 / 100) ^ 2 ≤ (t ^ 2 / 2) * Real.exp t ^ 2 := by
    have : (1 / 8 : ℝ) ≤ t ^ 2 / 2 := by nlinarith only [ht1]
    exact mul_le_mul this (by gcongr : (164 / 100 : ℝ) ^ 2 ≤ Real.exp t ^ 2) (by positivity)
      (by positivity)
  linarith only [hnum, ha, hb, hc, hd_lb]
private lemma cfil_b2_le1_combine {u t L : ℝ} (D1_lo D2_lo D3_lo : ℝ) (hu0 : 0 < u)
    (hu1 : u ≤ 1 / 12)
    (hd4 : (-12 : ℝ) ≤ -(t ^ 3 / 6) * Real.exp (2 * t) +
      (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 2 / 2) +
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * (t ^ 3 / 6))
    (hd5 : (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 3 / 6) ≤ 8)
    (hD1 : D1_lo ≤ Real.exp (2 * t) - Real.exp (-2 * t) -
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * t)
    (hD2 : D2_lo ≤ -t * Real.exp (2 * t) +
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * t +
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * (t ^ 2 / 2))
    (hD2_np : D2_lo ≤ 0)
    (hD3 : D3_lo ≤ (t ^ 2 / 2) * Real.exp (2 * t) -
      (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * t -
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * (t ^ 2 / 2) -
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * (t ^ 3 / 6))
    (hD3_np : D3_lo ≤ 0)
    (hpos_num : 0 < D1_lo + (1 / 12) * D2_lo + (1 / 144) * D3_lo + (1 / 1728) * (-12) +
      (1 / 20736) * (-8)) :
    0 < u * (Real.exp (2 * t) * (1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6) -
      Real.exp (-2 * t)) -
      ((2 - u) + 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
        (1 - u * L + (u * L) ^ 2 / 2)) * (u * t - (u * t) ^ 2 / 2 + (u * t) ^ 3 / 6) := by
  have hu2 : u ^ 2 ≤ 1 / 144 := by nlinarith only [hu0, hu1]
  have hu3 : u ^ 3 ≤ 1 / 1728 := by nlinarith only [hu0, hu1, hu2]
  have hu4 : u ^ 4 ≤ 1 / 20736 := by nlinarith only [hu0, hu1, hu3]
  rw [cfil_mid_poly2]; refine mul_pos hu0 ?_
  have hm1 := mul_le_mul_of_nonneg_left hD2 hu0.le
  have hm2 := mul_le_mul_of_nonneg_left hD3 (sq_nonneg u)
  have hm3 := mul_le_mul_of_nonneg_left hd4 (pow_nonneg hu0.le 3)
  have hm4 := mul_le_mul_of_nonneg_left hd5 (pow_nonneg hu0.le 4)
  linarith only [hD1, hm1, hm2, hm3, hm4, hpos_num,
    mul_le_mul_of_nonpos_right hu1 hD2_np, mul_le_mul_of_nonpos_right hu2 hD3_np,
    show (1 / 1728 : ℝ) * (-12) ≤ u ^ 3 * (-12) by linarith only [hu3],
    show u ^ 4 * 8 ≤ (1 / 20736 : ℝ) * 8 by linarith only [hu4]]
private lemma cfilHtilde_nonneg_branch2_le1 {r t : ℝ} (hr_hi : 23 / 12 ≤ r) (hr2 : r < 2)
    (ht1 : 1 / 2 ≤ t) (ht_le1 : t ≤ 1) : 0 ≤ cfilHtilde r t := by
  have ht2 : t ≤ 3 / 2 := by linarith only [ht_le1]
  obtain ⟨hEm_ub, hEm_lb, hE_lb, hE_ub, hL_ub⟩ := mid_exp_bounds ht1 ht2
  have ht0 : 0 < t := by linarith only [ht1]
  have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
  set L := Real.log (Real.cosh t)
  have hL0 : 0 ≤ L := Real.log_nonneg (Real.one_le_cosh t)
  have hL2 : L ^ 2 ≤ 2 := by nlinarith only [hL0, hL_ub, ht2]
  have hL_lb : t - 70 / 100 ≤ L := by linarith only [(log_cosh_bounds t).1, log_two_bounds.2]
  have hEEm := exp_mul_exp_neg t
  have hE2 := exp_two_mul t
  have hEm2 := exp_neg_two_mul t
  set u := 2 - r with hu_def
  have hu0 : 0 < u := sub_pos.mpr hr2
  have hu1 : u ≤ 1 / 12 := by linarith only [hu_def, hr_hi]
  have hgut : 1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6 ≤ Real.exp (-u * t) := by
    have h := exp_neg_ge_poly3 (show 0 ≤ u * t by positivity)
    rwa [show -(u * t) = -u * t by ring] at h
  have hquad_nn : 0 ≤ 1 - u * L + (u * L) ^ 2 / 2 := by nlinarith only [sq_nonneg (u * L - 1)]
  have hcoshr_ub : (Real.cosh t) ^ r ≤
      (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * (1 - u * L + (u * L) ^ 2 / 2) := by
    have hC2 : (Real.cosh t) ^ 2 = (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 := by
      rw [Real.cosh_eq, hE2, hEm2]
      calc ((Real.exp t + Real.exp (-t)) / 2) ^ 2 =
            ((Real.exp t) ^ 2 + 2 * (Real.exp t * Real.exp (-t)) + (Real.exp (-t)) ^ 2) / 4 := by
                ring
        _ = _ := by rw [hEEm]; ring
    rw [← hC2, show r = (2 : ℝ) - u by linarith only [hu_def], sub_eq_add_neg,
      Real.rpow_add hc_pos, Real.rpow_two, Real.rpow_def_of_pos hc_pos,
      show L * -u = -u * L by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h := exp_neg_le_poly2 (show 0 ≤ u * L by positivity)
    rwa [show -(u * L) = -u * L by ring] at h
  have hert : Real.exp (2 * t) * (1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6) ≤
      Real.exp (r * t) := by
    rw [show r * t = 2 * t + (-u * t) by linarith only [hu_def], Real.exp_add]
    exact mul_le_mul_of_nonneg_left hgut (Real.exp_pos _).le
  have h1mx : 1 - Real.exp (-u * t) ≤ u * t - (u * t) ^ 2 / 2 + (u * t) ^ 3 / 6 := by
    linarith only [hgut]
  have h1mx_nn : 0 ≤ 1 - Real.exp (-u * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hu0, ht0]))
  have hL_12 : (12 / 100 : ℝ) ≤ L := by
    have hch12 : (11276 / 10000 : ℝ) ≤ Real.cosh (1 / 2) := by
      have he12 : (16487 / 10000 : ℝ) ≤ Real.exp (1 / 2) := by
        have h := exp_ge_sum7 (by norm_num : (0 : ℝ) ≤ 1 / 2); norm_num at h; linarith only [h]
      have hem12 : (6065 / 10000 : ℝ) ≤ Real.exp (-(1 / 2)) := by
        have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := 7)
          (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
        norm_num at hb
        have hee : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith only [hb, hee, Real.exp_pos (-(1 / 2))]
      rw [Real.cosh_eq]; linarith only [he12, hem12]
    have hch_t : Real.cosh (1 / 2) ≤ Real.cosh t :=
      (Real.cosh_le_cosh).mpr (by rw [abs_of_pos (by norm_num), abs_of_pos ht0]; exact ht1)
    have hex12 : Real.exp (12 / 100 : ℝ) ≤ 11275 / 10000 := by
      have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 12 / 100) (by norm_num) (n := 4)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
      linarith only [hb]
    exact (Real.le_log_iff_exp_le hc_pos).mpr (hex12.trans (by linarith only [hch12, hch_t]))
  have ht3 : t ^ 3 ≤ 27 / 8 := by nlinarith only [ht0, ht2, sq_nonneg t]
  have hd4 : (-12 : ℝ) ≤ -(t ^ 3 / 6) * Real.exp (2 * t) +
      (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 2 / 2) +
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * (t ^ 3 / 6) := by
    rw [hE2]
    have hpos_rem : 0 ≤ (Real.exp t ^ 2 + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 2 / 2) +
        (1 + (Real.exp t ^ 2 + 2 + Real.exp (-2 * t)) / 2 * L) * (t ^ 3 / 6) := by positivity
    nlinarith only [ht1, ht2, ht3, hE_lb, hE_ub, sq_nonneg (Real.exp t), pow_nonneg ht0.le 3,
      hpos_rem]
  have hd5 : (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 3 / 6) ≤ 8 := by
    rw [hE2, hEm2]
    have hE2_ub : Real.exp t ^ 2 ≤ (449 / 100) ^ 2 := by gcongr
    have hEm2_ub : Real.exp (-t) ^ 2 ≤ (61 / 100) ^ 2 := by gcongr
    have hmul : (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 4 * L ^ 2 * (t ^ 3 / 6) ≤
        ((449 / 100) ^ 2 + 2 + (61 / 100) ^ 2) / 4 * 2 * ((27 / 8) / 6) := by gcongr
    linarith only [hmul]
  have hexp_lb_pt : ∀ (a c : ℝ), 0 ≤ a →
      c ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120 + a ^ 6 / 720 →
      c ≤ Real.exp a := fun _ _ ha hc ↦ by have hs := exp_ge_sum7 ha; linarith only [hc, hs]
  have hexp_ub_pt : ∀ (b E_hi : ℝ), 0 ≤ b → b ≤ 1 → t ≤ b →
      1 + b + b ^ 2 / 2 + b ^ 3 / 6 + b ^ 4 / 24 + b ^ 5 / 120 + b ^ 6 / 720 + b ^ 7 / 1680 ≤
        E_hi → Real.exp t ≤ E_hi := by
    intro b E_hi hb0 hb1 htb hnum
    have hb := Real.exp_bound' hb0 hb1 (n := 7) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
    have hb7 : b ^ 7 * 8 / 35280 ≤ b ^ 7 / 1680 := by
      have := pow_nonneg hb0 7; linarith only [this]
    exact (Real.exp_le_exp.mpr htb).trans (by linarith only [hb, hb7, hnum])
  have hpoly_pos : 0 < u * (Real.exp (2 * t) * (1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6) -
      Real.exp (-2 * t)) -
      ((2 - u) + 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
        (1 - u * L + (u * L) ^ 2 / 2)) * (u * t - (u * t) ^ 2 / 2 + (u * t) ^ 3 / 6) := by
    rcases le_or_gt t (9 / 16) with ht916 | ht916
    · have hE916 : Real.exp t ≤ 176 / 100 :=
        hexp_ub_pt (9 / 16) (176 / 100) (by norm_num) (by norm_num) ht916 (by norm_num)
      refine cfil_b2_le1_combine (72 / 1000) (-50 / 100) (-1) hu0 hu1 hd4 hd5 ?_
        (cfil_b2_le1_d2_from_ub (1 / 2) (9 / 16) (176 / 100) (-50 / 100) ht0 hL_12 (by norm_num)
          ht1 ht916 (by norm_num) (by norm_num) hE916 (by norm_num))
        (by norm_num)
        (cfil_b2_le1_d3_from_ub (9 / 16) (176 / 100) (-1) ht1 ht916 (by norm_num) hL0 hL_ub
          (by norm_num) hE916 (by norm_num))
        (by norm_num) (by norm_num)
      rcases le_or_gt t (65 / 128) with h1 | h1
      · exact cfil_b2_le1_step (1 / 2) (65 / 128) (1648 / 1000) (607 / 1000) (72 / 1000) ht0.le
          ht_le1 (by norm_num) ht1 h1 (by norm_num) (hexp_lb_pt (1 / 2) (1648 / 1000) (by norm_num)
          (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases le_or_gt t (33 / 64) with h2 | h2
      · exact cfil_b2_le1_step (65 / 128) (33 / 64) (1661 / 1000) (603 / 1000) (72 / 1000) ht0.le
          ht_le1 (by norm_num) h1.le h2 (by norm_num) (hexp_lb_pt (65 / 128) (1661 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases le_or_gt t (17 / 32) with h3 | h3
      · exact cfil_b2_le1_step (33 / 64) (17 / 32) (1674 / 1000) (598 / 1000) (72 / 1000) ht0.le
          ht_le1 (by norm_num) h2.le h3 (by norm_num) (hexp_lb_pt (33 / 64) (1674 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact cfil_b2_le1_step (17 / 32) (9 / 16) (1701 / 1000) (588 / 1000) (72 / 1000) ht0.le
          ht_le1 (by norm_num) h3.le ht916 (by norm_num) (hexp_lb_pt (17 / 32) (1701 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_or_gt t (5 / 8) with ht58 | ht58
    · have hE58 : Real.exp t ≤ 187 / 100 :=
        hexp_ub_pt (5 / 8) (187 / 100) (by norm_num) (by norm_num) ht58 (by norm_num)
      refine cfil_b2_le1_combine (98 / 1000) (-66 / 100) (-1) hu0 hu1 hd4 hd5 ?_
        (cfil_b2_le1_d2_from_ub (9 / 16) (5 / 8) (187 / 100) (-66 / 100) ht0 hL_12 (by norm_num)
          ht916.le ht58 (by norm_num) (by norm_num) hE58 (by norm_num))
        (by norm_num)
        (cfil_b2_le1_d3_from_ub (5 / 8) (187 / 100) (-1) ht1 ht58 (by norm_num) hL0 hL_ub
          (by norm_num) hE58 (by norm_num))
        (by norm_num) (by norm_num)
      rcases le_or_gt t (19 / 32) with h1 | h1
      · exact cfil_b2_le1_step (9 / 16) (19 / 32) (1755 / 1000) (570 / 1000) (98 / 1000) ht0.le
          ht_le1 (by norm_num) ht916.le h1 (by norm_num) (hexp_lb_pt (9 / 16) (1755 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact cfil_b2_le1_step (19 / 32) (5 / 8) (1810 / 1000) (553 / 1000) (98 / 1000) ht0.le
          ht_le1 (by norm_num) h1.le ht58 (by norm_num) (hexp_lb_pt (19 / 32) (1810 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hE1' : Real.exp t ≤ 272 / 100 :=
      hexp_ub_pt 1 (272 / 100) (by norm_num) (by norm_num) ht_le1 (by norm_num)
    rcases le_or_gt t (11 / 16) with ht11 | ht11
    · have hE11 : Real.exp t ≤ 199 / 100 :=
        hexp_ub_pt (11 / 16) (199 / 100) (by norm_num) (by norm_num) ht11 (by norm_num)
      refine cfil_b2_le1_combine (140 / 1000) (-115 / 100) (-42 / 10) hu0 hu1 hd4 hd5 ?_
        (cfil_b2_le1_d2_from_ub (5 / 8) (11 / 16) (199 / 100) (-115 / 100) ht0 hL_12 (by norm_num)
          ht58.le ht11 (by norm_num) (by norm_num) hE11 (by norm_num))
        (by norm_num)
        (cfil_b2_le1_d3_from_ub 1 (272 / 100) (-42 / 10) ht1 ht_le1 le_rfl hL0 hL_ub (by norm_num)
          hE1' (by norm_num))
        (by norm_num) (by norm_num)
      rcases le_or_gt t (21 / 32) with h1 | h1
      · exact cfil_b2_le1_step (5 / 8) (21 / 32) (1868 / 1000) (536 / 1000) (140 / 1000) ht0.le
          ht_le1 (by norm_num) ht58.le h1 (by norm_num) (hexp_lb_pt (5 / 8) (1868 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact cfil_b2_le1_step (21 / 32) (11 / 16) (1927 / 1000) (519 / 1000) (140 / 1000) ht0.le
          ht_le1 (by norm_num) h1.le ht11 (by norm_num) (hexp_lb_pt (21 / 32) (1927 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_or_gt t (13 / 16) with ht13 | ht13
    · have hE13 : Real.exp t ≤ 226 / 100 :=
        hexp_ub_pt (13 / 16) (226 / 100) (by norm_num) (by norm_num) ht13 (by norm_num)
      refine cfil_b2_le1_combine (185 / 1000) (-175 / 100) (-42 / 10) hu0 hu1 hd4 hd5 ?_
        (cfil_b2_le1_d2_from_ub (11 / 16) (13 / 16) (226 / 100) (-175 / 100) ht0 hL_12
          (by norm_num) ht11.le ht13 (by norm_num) (by norm_num) hE13 (by norm_num))
        (by norm_num)
        (cfil_b2_le1_d3_from_ub 1 (272 / 100) (-42 / 10) ht1 ht_le1 le_rfl hL0 hL_ub (by norm_num)
          hE1' (by norm_num))
        (by norm_num) (by norm_num)
      rcases le_or_gt t (23 / 32) with h0 | h0
      · exact cfil_b2_le1_step (11 / 16) (23 / 32) (1988 / 1000) (504 / 1000) (185 / 1000) ht0.le
          ht_le1 (by norm_num) ht11.le h0 (by norm_num) (hexp_lb_pt (11 / 16) (1988 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases le_or_gt t (3 / 4) with h1 | h1
      · exact cfil_b2_le1_step (23 / 32) (3 / 4) (2051 / 1000) (488 / 1000) (185 / 1000) ht0.le
          ht_le1 (by norm_num) h0.le h1 (by norm_num) (hexp_lb_pt (23 / 32) (2051 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact cfil_b2_le1_step (3 / 4) (13 / 16) (2116 / 1000) (473 / 1000) (185 / 1000) ht0.le
          ht_le1 (by norm_num) h1.le ht13 (by norm_num) (hexp_lb_pt (3 / 4) (2116 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_or_gt t (7 / 8) with ht78 | ht78
    · have hE78 : Real.exp t ≤ 240 / 100 :=
        hexp_ub_pt (7 / 8) (240 / 100) (by norm_num) (by norm_num) ht78 (by norm_num)
      exact cfil_b2_le1_combine (29 / 100) (-200 / 100) (-42 / 10) hu0 hu1 hd4 hd5
        (cfil_b2_le1_step (13 / 16) (7 / 8) (2253 / 1000) (444 / 1000) (29 / 100) ht0.le ht_le1
          (by norm_num) ht13.le ht78 (by norm_num) (hexp_lb_pt (13 / 16) (2253 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (cfil_b2_le1_d2_from_ub (13 / 16) (7 / 8) (240 / 100) (-200 / 100) ht0 hL_12 (by norm_num)
          ht13.le ht78 (by norm_num) (by norm_num) hE78 (by norm_num))
        (by norm_num)
        (cfil_b2_le1_d3_from_ub 1 (272 / 100) (-42 / 10) ht1 ht_le1 le_rfl hL0 hL_ub (by norm_num)
          hE1' (by norm_num))
        (by norm_num) (by norm_num)
    · refine cfil_b2_le1_combine (35 / 100) (-340 / 100) (-42 / 10) hu0 hu1 hd4 hd5 ?_
        (cfil_b2_le1_d2_from_ub (7 / 8) 1 (272 / 100) (-340 / 100) ht0 hL_12 (by norm_num) ht78.le
          ht_le1 le_rfl (by norm_num) hE1' (by norm_num))
        (by norm_num)
        (cfil_b2_le1_d3_from_ub 1 (272 / 100) (-42 / 10) ht1 ht_le1 le_rfl hL0 hL_ub (by norm_num)
          hE1' (by norm_num))
        (by norm_num) (by norm_num)
      rcases le_or_gt t (15 / 16) with h1 | h1
      · exact cfil_b2_le1_step (7 / 8) (15 / 16) (2398 / 1000) (418 / 1000) (35 / 100) ht0.le
          ht_le1 (by norm_num) ht78.le h1 (by norm_num) (hexp_lb_pt (7 / 8) (2398 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact cfil_b2_le1_step (15 / 16) 1 (2553 / 1000) (392 / 1000) (35 / 100) ht0.le ht_le1
          (by norm_num) h1.le ht_le1 (by norm_num) (hexp_lb_pt (15 / 16) (2553 / 1000)
          (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [cfilHtilde_def]
  have hpos_r : 0 ≤ (2 - u) + 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
      (1 - u * L + (u * L) ^ 2 / 2) := by
    have h1 : 0 ≤ 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
        (1 - u * L + (u * L) ^ 2 / 2) := mul_nonneg (by positivity) hquad_nn
    linarith only [hu1, h1]
  have hfac_le : r + 2 * (Real.cosh t) ^ r ≤
      (2 - u) + 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
        (1 - u * L + (u * L) ^ 2 / 2) := by
    have h2c := mul_le_mul_of_nonneg_left hcoshr_ub zero_le_two
    linarith only [hu_def, h2c]
  have hprod := mul_le_mul hfac_le h1mx h1mx_nn hpos_r
  have hu_ert := mul_le_mul_of_nonneg_left (sub_le_sub_right hert (Real.exp (-2 * t))) hu0.le
  rw [show 2 - r = u by linarith only [hu_def]]
  linarith only [hu_ert, hprod, hpoly_pos]
private lemma exp_le_of_Icc1 {t b : ℝ} (ht1 : 1 ≤ t) (htb : t ≤ b) (hb32 : b ≤ 3 / 2) :
    Real.exp t ≤ (272 / 100) * (1 + (b - 1) + (b - 1) ^ 2 / 2 + (b - 1) ^ 3 / 3) := by
  have he1 : Real.exp 1 ≤ 272 / 100 := by
    have hb := Real.exp_bound' zero_le_one le_rfl (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb; linarith only [hb]
  have hs0 : 0 ≤ t - 1 := sub_nonneg.mpr ht1
  have hs1 : t - 1 ≤ 1 / 2 := by linarith only [htb, hb32]
  have hes : Real.exp (t - 1) ≤ 1 + (b - 1) + (b - 1) ^ 2 / 2 + (b - 1) ^ 3 / 3 := by
    have hb := Real.exp_bound' hs0 (by linarith only [hs1]) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    have hsb : t - 1 ≤ b - 1 := by linarith only [htb]
    have hsq : (t - 1) ^ 2 ≤ (b - 1) ^ 2 := by gcongr
    have hcu : (t - 1) ^ 3 * 4 / 18 ≤ (b - 1) ^ 3 / 3 := by
      have : (t - 1) ^ 3 ≤ (b - 1) ^ 3 := by gcongr
      linarith only [this, pow_nonneg hs0 3]
    linarith only [hb, hsb, hsq, hcu]
  have he_split : Real.exp t = Real.exp 1 * Real.exp (t - 1) := by
    rw [← Real.exp_add, add_sub_cancel]
  rw [he_split]; gcongr
private lemma log_cosh_ge_of_ge {a t c : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t)
    (hca : Real.exp c ≤ Real.cosh a) : c ≤ Real.log (Real.cosh t) := by
  have hcosh_mono : Real.cosh a ≤ Real.cosh t := by
    have hea : Real.exp a ≤ Real.exp t := Real.exp_le_exp.mpr hat
    have hdiff : 0 ≤ (Real.exp t - Real.exp a) * (1 - Real.exp (-(t + a))) :=
      mul_nonneg (sub_nonneg.mpr hea)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [ha0, hat])))
    have hprod_id : Real.exp t + Real.exp (-t) - (Real.exp a + Real.exp (-a)) =
        (Real.exp t - Real.exp a) * (1 - Real.exp (-(t + a))) := by
      calc Real.exp t + Real.exp (-t) - (Real.exp a + Real.exp (-a)) =
            Real.exp t - Real.exp a - Real.exp t * Real.exp (-(t + a)) +
              Real.exp a * Real.exp (-(t + a)) := by
              rw [← Real.exp_add, ← Real.exp_add, show t + -(t + a) = -a by ring,
                show a + -(t + a) = -t by ring]; ring
        _ = _ := by ring
    rw [Real.cosh_eq, Real.cosh_eq]; linarith only [hdiff, hprod_id]
  have hlog := Real.log_le_log (Real.exp_pos c) (hca.trans hcosh_mono)
  rwa [Real.log_exp] at hlog
private lemma interval_exp_log_bounds {a b t Ea Eb Emb La Lb : ℝ}
    (ha1 : 1 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb32 : b ≤ 3 / 2) (hEa0 : 0 ≤ Ea)
    (hEa_sum : Ea ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120 + a ^ 6 / 720)
    (hEb_num : (272 / 100) * (1 + (b - 1) + (b - 1) ^ 2 / 2 + (b - 1) ^ 3 / 3) ≤ Eb)
    (hEmb_num : 1 ≤ Ea * Emb) (hLa0 : 0 ≤ La) (hLa1 : La ≤ 1)
    (hLa_num : 1 + La + La ^ 2 / 2 + La ^ 3 / 6 + La ^ 4 * 5 / 96 ≤
      (Ea + (1 - a + a ^ 2 / 2 - a ^ 3 / 6 + a ^ 4 / 24 - a ^ 5 / 120)) / 2)
    (hLb_num : b - 56 / 100 ≤ Lb) :
    Ea ≤ Real.exp a ∧ Real.exp t ≤ Eb ∧ Real.exp (-t) ≤ Emb ∧
      La ≤ Real.log (Real.cosh t) ∧ Real.log (Real.cosh t) ≤ Lb := by
  have ha0 : 0 ≤ a := by linarith only [ha1]
  have ht1 : 1 ≤ t := by linarith only [ha1, hat]
  have hEa : Ea ≤ Real.exp a := by have hs := exp_ge_sum7 ha0; linarith only [hEa_sum, hs]
  have hEb : Real.exp t ≤ Eb := (exp_le_of_Icc1 ht1 htb hb32).trans hEb_num
  have hEmb : Real.exp (-t) ≤ Emb := by
    have hinv : (Real.exp a)⁻¹ ≤ Emb := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos a)]
      nlinarith only [hEa, hEmb_num, show 0 ≤ Emb by nlinarith only [hEa0, hEmb_num]]
    have hm : Real.exp (-t) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith only [hat])
    rw [Real.exp_neg, Real.exp_neg] at hm; rw [Real.exp_neg]; linarith only [hm, hinv]
  have hLa : La ≤ Real.log (Real.cosh t) := by
    refine log_cosh_ge_of_ge ha0 hat ?_
    have hb := Real.exp_bound' hLa0 hLa1 (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
    have hsm : 1 - a + a ^ 2 / 2 - a ^ 3 / 6 + a ^ 4 / 24 - a ^ 5 / 120 ≤ Real.exp (-a) := by
      have h := exp_neg_alternating_nonneg 6 ha0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
      linarith only [h]
    rw [Real.cosh_eq]; linarith only [hb, hLa_num, hEa, hsm]
  have hLb : Real.log (Real.cosh t) ≤ Lb := by
    have hem2 : Real.exp (-2 * t) ≤ 14 / 100 := by
      have he2 : 72 / 10 ≤ Real.exp 2 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
        norm_num at hs; linarith only [hs]
      have hinv : (Real.exp 2)⁻¹ ≤ 14 / 100 := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]; linarith only [he2]
      have hm : Real.exp (-2 * t) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith only [ht1])
      rw [Real.exp_neg] at hm; linarith only [hm, hinv]
    have hcosh_le : Real.cosh t ≤ Real.exp Lb := by
      have h57 : (57 / 100 : ℝ) ≤ Real.exp (-(56 / 100)) := by
        have he56 : Real.exp (56 / 100) ≤ 1752 / 1000 := by
          rw [show (56 / 100 : ℝ) = 14 / 25 by norm_num]
          have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 14 / 25) (by norm_num) (n := 4)
            (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
          norm_num at hb; linarith only [hb]
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos (56 / 100))]
        linarith only [he56]
      have hexp_mon : Real.exp (t - 56 / 100) ≤ Real.exp Lb :=
        Real.exp_le_exp.mpr (by linarith only [htb, hLb_num])
      have hsplit : Real.exp (t - 56 / 100) = Real.exp t * Real.exp (-(56 / 100)) := by
        rw [sub_eq_add_neg, Real.exp_add]
      rw [cosh_eq_half_exp]; nlinarith only [hem2, h57, hexp_mon, hsplit, Real.exp_pos t]
    have hlog := Real.log_le_log (Real.cosh_pos t) hcosh_le; rwa [Real.log_exp] at hlog
  exact ⟨hEa, hEb, hEmb, hLa, hLb⟩
private lemma cfilHtilde_nonneg_branch2_sub (r t a b Ea Eb Emb La Lb d1 d2 d3 : ℝ)
    (hr_hi : 23 / 12 ≤ r) (hr2 : r < 2) (ha1 : 1 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hb32 : b ≤ 3 / 2) (hEa0 : 0 ≤ Ea) (hEa : Ea ≤ Real.exp a) (hEb : Real.exp t ≤ Eb)
    (hEmb : Real.exp (-t) ≤ Emb) (hLa0 : 0 ≤ La) (hLa : La ≤ Real.log (Real.cosh t))
    (hLb : Real.log (Real.cosh t) ≤ Lb)
    (hd1_num : d1 ≤ (1 - a / 2) * Ea ^ 2 - 3 * b - (1 + b / 2) * Emb ^ 2)
    (hd2_num : d2 ≤ -b * Eb ^ 2 + (1 + (Ea ^ 2 + 2) / 2 * La) * a + (3 + Ea ^ 2 / 2) * (a ^ 2 / 2))
    (hd2_neg : d2 ≤ 0) (hd3_neg : d3 ≤ 0)
    (hd3_num : d3 ≤ (a ^ 2 / 2) * Ea ^ 2 - (Eb ^ 2 + 2 + Emb ^ 2) / 4 * Lb ^ 2 * b -
      (1 + (Eb ^ 2 + 2 + Emb ^ 2) / 2 * Lb) * (b ^ 2 / 2) -
      (3 + (Eb ^ 2 + Emb ^ 2) / 2) * (b ^ 3 / 6))
    (hcomb : 0 < d1 + (1 / 12) * d2 + (1 / 144) * d3 - 12 / 1728 - 8 / 20736) :
    0 ≤ cfilHtilde r t := by
  have ht0 : 0 < t := by linarith only [ha1, hat]
  have ht2 : t ≤ 3 / 2 := by linarith only [htb, hb32]
  have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
  set L := Real.log (Real.cosh t)
  have hL0 : 0 ≤ L := Real.log_nonneg (Real.one_le_cosh t)
  have hLb0 : 0 ≤ Lb := by linarith only [hL0, hLb]
  obtain ⟨_, _, hE_lb, hE_ub, hL_ub⟩ := mid_exp_bounds (by linarith only [ha1, hat]) ht2
  have hL2 : L ^ 2 ≤ 2 := by nlinarith only [hL0, hL_ub, ht2]
  have hEEm := exp_mul_exp_neg t; have hEm2 := exp_neg_two_mul t
  have hE2 := exp_two_mul t
  set u := 2 - r with hu_def
  have hu0 : 0 < u := sub_pos.mpr hr2
  have hu1 : u ≤ 1 / 12 := by linarith only [hu_def, hr_hi]
  have hgut : 1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6 ≤ Real.exp (-u * t) := by
    have h := exp_neg_ge_poly3 (show 0 ≤ u * t by positivity)
    rwa [show -(u * t) = -u * t by ring] at h
  have hquad_nn : 0 ≤ 1 - u * L + (u * L) ^ 2 / 2 := by nlinarith only [sq_nonneg (u * L - 1)]
  have hcoshr_ub : (Real.cosh t) ^ r ≤
      (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * (1 - u * L + (u * L) ^ 2 / 2) := by
    have hC2 : (Real.cosh t) ^ 2 = (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 := by
      rw [Real.cosh_eq, hE2, hEm2]
      calc ((Real.exp t + Real.exp (-t)) / 2) ^ 2 =
            ((Real.exp t) ^ 2 + 2 * (Real.exp t * Real.exp (-t)) + (Real.exp (-t)) ^ 2) / 4 := by
                ring
        _ = _ := by rw [hEEm]; ring
    rw [← hC2, show r = (2 : ℝ) - u by linarith only [hu_def], sub_eq_add_neg,
      Real.rpow_add hc_pos, Real.rpow_two, Real.rpow_def_of_pos hc_pos,
      show L * -u = -u * L by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h := exp_neg_le_poly2 (show 0 ≤ u * L by positivity)
    rwa [show -(u * L) = -u * L by ring] at h
  have hert : Real.exp (2 * t) * (1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6) ≤
      Real.exp (r * t) := by
    rw [show r * t = 2 * t + (-u * t) by linarith only [hu_def], Real.exp_add]
    exact mul_le_mul_of_nonneg_left hgut (Real.exp_pos _).le
  have h1mx : 1 - Real.exp (-u * t) ≤ u * t - (u * t) ^ 2 / 2 + (u * t) ^ 3 / 6 := by
    linarith only [hgut]
  have h1mx_nn : 0 ≤ 1 - Real.exp (-u * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hu0, ht0]))
  have hEa_t : Ea ≤ Real.exp t := hEa.trans (Real.exp_le_exp.mpr hat)
  have hEa2_t : Ea ^ 2 ≤ Real.exp t ^ 2 := by gcongr
  have hEb2_t : Real.exp t ^ 2 ≤ Eb ^ 2 := by gcongr
  have hEmb2_t : Real.exp (-t) ^ 2 ≤ Emb ^ 2 := by gcongr
  have hLb2_t : L ^ 2 ≤ Lb ^ 2 := by gcongr
  have hb0 : 0 ≤ b := by linarith only [ha1, hat, htb]
  have hd1 : d1 ≤ Real.exp (2 * t) - Real.exp (-2 * t) -
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * t := by
    rw [hE2, hEm2]; have hq := exp_quad_lb_on hat htb hEa hEa0
    have h1mt : 0 ≤ 1 - t / 2 := by linarith only [ht2]
    have ha1' : (1 - t / 2) * (Ea ^ 2 * (1 + 2 * (t - a))) ≤ (1 - t / 2) * Real.exp t ^ 2 := by
      gcongr
    have ha2' : (1 - a / 2) * Ea ^ 2 ≤ (1 - t / 2) * (Ea ^ 2 * (1 + 2 * (t - a))) := by
      have hid_t : (1 - t / 2) * (1 + 2 * (t - a)) - (1 - a / 2) = (t - a) * (3 / 2 - t) := by ring
      have hnn : 0 ≤ (t - a) * (3 / 2 - t) := mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr ht2)
      nlinarith only [hid_t, hnn, sq_nonneg Ea]
    have hb' : (1 + t / 2) * Real.exp (-t) ^ 2 ≤ (1 + b / 2) * Emb ^ 2 := by gcongr
    linarith only [hd1_num, ha1', ha2', hb', htb]
  have hd2 : d2 ≤ -t * Real.exp (2 * t) +
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * t +
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * (t ^ 2 / 2) := by
    rw [hE2, hEm2]; have ha0 : 0 ≤ a := by linarith only [ha1]
    have ha' : t * Real.exp t ^ 2 ≤ b * Eb ^ 2 := by gcongr
    have hEm2_nn : 0 ≤ Real.exp (-t) ^ 2 := sq_nonneg _
    have hnum : Ea ^ 2 + 2 ≤ Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2 := by
      linarith only [hEa2_t, hEm2_nn]
    have hfac1 : (Ea ^ 2 + 2) / 2 * La ≤
        (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 2 * L := by gcongr
    have hfac2 : 1 + (Ea ^ 2 + 2) / 2 * La ≤
        1 + (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 2 * L := by linarith only [hfac1]
    have hb' : (1 + (Ea ^ 2 + 2) / 2 * La) * a ≤
        (1 + (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 2 * L) * t := by gcongr
    have hfac3 : 3 + Ea ^ 2 / 2 ≤ 3 + (Real.exp t ^ 2 + Real.exp (-t) ^ 2) / 2 := by
      linarith only [hEa2_t, hEm2_nn]
    have hc' : (3 + Ea ^ 2 / 2) * (a ^ 2 / 2) ≤
        (3 + (Real.exp t ^ 2 + Real.exp (-t) ^ 2) / 2) * (t ^ 2 / 2) := by gcongr
    linarith only [hd2_num, ha', hb', hc']
  have hd3 : d3 ≤ (t ^ 2 / 2) * Real.exp (2 * t) -
      (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * t -
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * (t ^ 2 / 2) -
      (3 + (Real.exp (2 * t) + Real.exp (-2 * t)) / 2) * (t ^ 3 / 6) := by
    rw [hE2, hEm2]; have ha0 : 0 ≤ a := by linarith only [ha1]
    have hpos_b : 0 ≤ 1 + (Eb ^ 2 + 2 + Emb ^ 2) / 2 * Lb := by positivity
    have hpos_c : 0 ≤ 3 + (Eb ^ 2 + Emb ^ 2) / 2 := by positivity
    have ha' : (a ^ 2 / 2) * Ea ^ 2 ≤ (t ^ 2 / 2) * Real.exp t ^ 2 := by gcongr
    have hb' : (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 4 * L ^ 2 * t ≤
        (Eb ^ 2 + 2 + Emb ^ 2) / 4 * Lb ^ 2 * b := by gcongr
    have hc' : (1 + (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 2 * L) * (t ^ 2 / 2) ≤
        (1 + (Eb ^ 2 + 2 + Emb ^ 2) / 2 * Lb) * (b ^ 2 / 2) := by gcongr
    have hd' : (3 + (Real.exp t ^ 2 + Real.exp (-t) ^ 2) / 2) * (t ^ 3 / 6) ≤
        (3 + (Eb ^ 2 + Emb ^ 2) / 2) * (b ^ 3 / 6) := by gcongr
    linarith only [hd3_num, ha', hb', hc', hd']
  have ht3 : t ^ 3 ≤ 27 / 8 := by nlinarith only [ht0, ht2, sq_nonneg t]
  have hd4 : (-12 : ℝ) ≤ -(t ^ 3 / 6) * Real.exp (2 * t) +
      (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 2 / 2) +
      (1 + (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 2 * L) * (t ^ 3 / 6) := by
    rw [hE2]
    have hpos_rem : 0 ≤ (Real.exp t ^ 2 + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 2 / 2) +
        (1 + (Real.exp t ^ 2 + 2 + Real.exp (-2 * t)) / 2 * L) * (t ^ 3 / 6) := by positivity
    nlinarith only [ht0, ht2, ht3, hE_lb, hE_ub, sq_nonneg (Real.exp t), pow_nonneg ht0.le 3,
      hpos_rem]
  have hd5 : (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 3 / 6) ≤ 8 := by
    rw [hE2, hEm2]
    have hEm_ub : Real.exp (-t) ≤ 61 / 100 :=
      (mid_exp_bounds (by linarith only [ha1, hat]) ht2).1
    have hE2_ub : Real.exp t ^ 2 ≤ (449 / 100) ^ 2 := by gcongr
    have hEm2_ub : Real.exp (-t) ^ 2 ≤ (61 / 100) ^ 2 := by gcongr
    have hmul : (Real.exp t ^ 2 + 2 + Real.exp (-t) ^ 2) / 4 * L ^ 2 * (t ^ 3 / 6) ≤
        ((449 / 100) ^ 2 + 2 + (61 / 100) ^ 2) / 4 * 2 * ((27 / 8) / 6) := by gcongr
    linarith only [hmul]
  have hu2 : u ^ 2 ≤ 1 / 144 := by nlinarith only [hu0, hu1]
  have hu3 : u ^ 3 ≤ 1 / 1728 := by nlinarith only [hu0, hu1, hu2]
  have hu4 : u ^ 4 ≤ 1 / 20736 := by nlinarith only [hu0, hu1, hu3]
  have hid := cfil_mid_poly2 u t (Real.exp (2 * t)) (Real.exp (-2 * t)) L
  have hrem_nn : 0 ≤ (Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4 * L ^ 2 * (t ^ 3 / 6) := by
    positivity
  have hpoly_pos : 0 < u * (Real.exp (2 * t) * (1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6) -
      Real.exp (-2 * t)) -
      ((2 - u) + 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
        (1 - u * L + (u * L) ^ 2 / 2)) * (u * t - (u * t) ^ 2 / 2 + (u * t) ^ 3 / 6) := by
    rw [hid]; refine mul_pos hu0 ?_
    nlinarith only [hu0, hu1, hu2, hu3, hu4, hd1, hd2, hd3, hd4, hd5, hd2_neg, hd3_neg, hcomb,
      hrem_nn, sq_nonneg u, pow_nonneg hu0.le 3, pow_nonneg hu0.le 4]
  rw [cfilHtilde_def]
  have hpos_r : 0 ≤ (2 - u) + 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
      (1 - u * L + (u * L) ^ 2 / 2) := by
    have h1 : 0 ≤ 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
        (1 - u * L + (u * L) ^ 2 / 2) := mul_nonneg (by positivity) hquad_nn
    linarith only [hu1, h1]
  have hfac_le : r + 2 * (Real.cosh t) ^ r ≤
      (2 - u) + 2 * ((Real.exp (2 * t) + 2 + Real.exp (-2 * t)) / 4) *
        (1 - u * L + (u * L) ^ 2 / 2) := by
    have h2c := mul_le_mul_of_nonneg_left hcoshr_ub zero_le_two
    linarith only [hu_def, h2c]
  have hprod := mul_le_mul hfac_le h1mx h1mx_nn hpos_r
  have hu_ert := mul_le_mul_of_nonneg_left (sub_le_sub_right hert (Real.exp (-2 * t))) hu0.le
  rw [show 2 - r = u by linarith only [hu_def]]
  linarith only [hu_ert, hprod, hpoly_pos]
private lemma cfilHtilde_nonneg_branch2_gt1 {r t : ℝ} (hr_hi : 23 / 12 ≤ r) (hr2 : r < 2)
    (ht_gt1 : 1 < t) (ht2 : t ≤ 3 / 2) : 0 ≤ cfilHtilde r t := by
  have step : ∀ (a b Ea Eb Emb La Lb d1 d2 d3 : ℝ), a ≤ t → t ≤ b →
      (1 ≤ a ∧ b ≤ 3 / 2 ∧
        Ea ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120 + a ^ 6 / 720 ∧
        (272 / 100) * (1 + (b - 1) + (b - 1) ^ 2 / 2 + (b - 1) ^ 3 / 3) ≤ Eb ∧ 1 ≤ Ea * Emb ∧
        0 ≤ La ∧ La ≤ 1 ∧
        1 + La + La ^ 2 / 2 + La ^ 3 / 6 + La ^ 4 * 5 / 96 ≤
          (Ea + (1 - a + a ^ 2 / 2 - a ^ 3 / 6 + a ^ 4 / 24 - a ^ 5 / 120)) / 2 ∧
        b - 56 / 100 ≤ Lb ∧ 0 ≤ Ea ∧
        d1 ≤ (1 - a / 2) * Ea ^ 2 - 3 * b - (1 + b / 2) * Emb ^ 2 ∧
        d2 ≤ -b * Eb ^ 2 + (1 + (Ea ^ 2 + 2) / 2 * La) * a + (3 + Ea ^ 2 / 2) * (a ^ 2 / 2) ∧
        d2 ≤ 0 ∧ d3 ≤ 0 ∧
        d3 ≤ (a ^ 2 / 2) * Ea ^ 2 - (Eb ^ 2 + 2 + Emb ^ 2) / 4 * Lb ^ 2 * b -
          (1 + (Eb ^ 2 + 2 + Emb ^ 2) / 2 * Lb) * (b ^ 2 / 2) -
          (3 + (Eb ^ 2 + Emb ^ 2) / 2) * (b ^ 3 / 6) ∧
        0 < d1 + (1 / 12) * d2 + (1 / 144) * d3 - 12 / 1728 - 8 / 20736) →
      0 ≤ cfilHtilde r t := by
    intro a b Ea Eb Emb La Lb d1 d2 d3 hat htb
      ⟨ha1, hb32, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    obtain ⟨hEa, hEb, hEmb, hLa, hLb⟩ :=
      interval_exp_log_bounds ha1 hat htb hb32 h8 h1 h2 h3 h4 h5 h6 h7
    exact cfilHtilde_nonneg_branch2_sub r t a b Ea Eb Emb La Lb d1 d2 d3 hr_hi hr2 ha1 hat htb hb32
      h8 hEa hEb hEmb h4 hLa hLb h9 h10 h11 h12 h13 h14
  rcases le_or_gt t (17 / 16) with h1 | h1
  · exact step 1 (17 / 16) (1359 / 500) (291 / 100) (46 / 125) (21 / 50) (51 / 100) (7 / 25)
      (-27 / 10) (-1) ht_gt1.le h1 (by norm_num)
  rcases le_or_gt t (9 / 8) with h2 | h2
  · exact step (17 / 16) (9 / 8) (2893 / 1000) (31 / 10) (173 / 500) (47 / 100) (57 / 100)
      (7 / 20) (-16 / 5) (-2) h1.le h2 (by norm_num)
  rcases le_or_gt t (19 / 16) with h3 | h3
  · exact step (9 / 8) (19 / 16) (3079 / 1000) (33 / 10) (13 / 40) (13 / 25) (63 / 100) (2 / 5)
      (-18 / 5) (-2) h2.le h3 (by norm_num)
  rcases le_or_gt t (5 / 4) with h4 | h4
  · exact step (19 / 16) (5 / 4) (1639 / 500) (351 / 100) (153 / 500) (57 / 100) (69 / 100)
      (9 / 20) (-4) (-3) h3.le h4 (by norm_num)
  rcases le_or_gt t (21 / 16) with h5 | h5
  · exact step (5 / 4) (21 / 16) (3489 / 1000) (15 / 4) (287 / 1000) (31 / 50) (76 / 100)
      (12 / 25) (-47 / 10) (-4) h4.le h5 (by norm_num)
  rcases le_or_gt t (11 / 8) with h6 | h6
  · exact step (21 / 16) (11 / 8) (3713 / 1000) (399 / 100) (27 / 100) (67 / 100) (82 / 100)
      (12 / 25) (-26 / 5) (-5) h5.le h6 (by norm_num)
  rcases le_or_gt t (45 / 32) with h7 | h7
  · exact step (11 / 8) (45 / 32) (494 / 125) (413 / 100) (127 / 500) (73 / 100) (85 / 100)
      (27 / 50) (-18 / 5) (-5) h6.le h7 (by norm_num)
  rcases le_or_gt t (23 / 16) with h8 | h8
  · exact step (45 / 32) (23 / 16) (2039 / 500) (213 / 50) (123 / 500) (3 / 4) (88 / 100)
      (51 / 100) (-37 / 10) (-6) h7.le h8 (by norm_num)
  rcases le_or_gt t (47 / 32) with h9 | h9
  · exact step (23 / 16) (47 / 32) (4207 / 1000) (22 / 5) (119 / 500) (39 / 50) (91 / 100)
      (23 / 50) (-19 / 5) (-7) h8.le h9 (by norm_num)
  · exact step (47 / 32) (3 / 2) (217 / 50) (91 / 20) (231 / 1000) (81 / 100) (47 / 50) (39 / 100)
      (-19 / 5) (-8) h9.le ht2 (by norm_num)
lemma cfilHtilde_nonneg_branch2 {r t : ℝ} (hr_hi : 23 / 12 ≤ r) (hr2 : r < 2)
    (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) : 0 ≤ cfilHtilde r t := by
  rcases le_or_gt t 1 with ht_le1 | ht_gt1
  · exact cfilHtilde_nonneg_branch2_le1 hr_hi hr2 ht1 ht_le1
  · exact cfilHtilde_nonneg_branch2_gt1 hr_hi hr2 ht_gt1 ht2
end Papers.arxiv_2510_11443
