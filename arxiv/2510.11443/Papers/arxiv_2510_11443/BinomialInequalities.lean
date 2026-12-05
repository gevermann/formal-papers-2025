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

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwo
public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebMid

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Binomial Inequalities for Generalized Jacobi Elliptic Functions (Section 6)

This module proves the reversed Carlen–Frank–Ivanisvili–Lieb inequality (Equation (6.1)) for
$p \in (1, 2]$ and deduces the Edmunds–Lang inequalities (Theorem 6.1), the binomial
inequalities for generalized Jacobi elliptic functions (Theorem 6.2), and the binomial
inequalities for generalized trigonometric functions (Corollary 6.3).

## Main declarations

* `Papers.arxiv_2510_11443.carlen_frank_ivanisvili_lieb_le_two`: Equation (6.1) for
  $p \in (1, 2]$.
* `Papers.arxiv_2510_11443.edmunds_lang_ge_two`, `edmunds_lang_le_two`: Theorem 6.1.
* `Papers.arxiv_2510_11443.gjef_binomial_ineq_i_ge_two`, `gjef_binomial_ineq_i_le_two`,
  `gjef_binomial_ineq_ii_ge_two`, `gjef_binomial_ineq_ii_le_two`: Theorem 6.2.
* `Papers.arxiv_2510_11443.gtf_binomial_ineq_i_ge_two`, `gtf_binomial_ineq_i_le_two`,
  `gtf_binomial_ineq_ii_ge_two`, `gtf_binomial_ineq_ii_le_two`: Corollary 6.3.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, Theorem 6.1 `\label{thm:elineq}`, Theorem
  6.2 (lines 1477–1505),
  Corollary 6.3 `\label{cor:s+c}`, lines 1446–1530, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

private lemma deriv_sub_mul_cfilHtilde_eq_hi (r t : ℝ) :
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

private lemma cfil_hi_bracket_neg_Ici {r z : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hz : 3 / 2 ≤ z) :
    2 * r * Real.exp (-z) * (1 - Real.exp (-(2 - r) * z)) -
      2 * (2 - r) * Real.cosh z * Real.exp (-(2 - r) * z) ≤ 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hu0 : 0 < 2 - r := sub_pos.mpr hr2
  have hu1 : 2 - r < 1 := by linarith only [hr1]
  have hconv : Real.exp ((2 - r) * z) ≤ 1 + (2 - r) * (Real.exp z - 1) := by
    let f : ℝ → ℝ := fun t ↦ Real.exp (t * z)
    let f' : ℝ → ℝ := fun t ↦ z * Real.exp (t * z)
    have hf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
      simpa [f, f', Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (t * z)).comp t ((hasDerivAt_id t).mul_const z)
    have hcont : ContinuousOn f (Set.Icc 0 1) :=
      fun t _ ↦ (hf t).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hu0
      (hcont.mono (Set.Icc_subset_Icc_right hu1.le)) (fun t _ ↦ hf t)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hu1
      (hcont.mono (Set.Icc_subset_Icc_left hu0.le)) (fun t _ ↦ hf t)
    have hmono : f' c₁ ≤ f' c₂ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith only [hz])
      exact mul_le_mul_of_nonneg_right (hc₁.2.le.trans hc₂.1.le) (by linarith only [hz])
    have hq : (Real.exp ((2 - r) * z) - 1) / (2 - r) ≤
        (Real.exp z - Real.exp ((2 - r) * z)) / (r - 1) := by
      simpa [f, one_mul, zero_mul, Real.exp_zero, show (1 : ℝ) - (2 - r) = r - 1 by ring] using
        hslope₁.symm.trans_le (hmono.trans_eq hslope₂)
    have hcross : (r - 1) * (Real.exp ((2 - r) * z) - 1) ≤
        (2 - r) * (Real.exp z - Real.exp ((2 - r) * z)) := by
      rw [div_le_div_iff₀ hu0 (sub_pos.mpr hr1)] at hq
      linarith only [hq]
    linarith only [hcross]
  have hmul : 2 * r * (Real.exp ((2 - r) * z) - 1) ≤ (2 - r) * (Real.exp (2 * z) + 1) := by
    have hez_ge1 : 0 ≤ Real.exp z - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith only [hz]))
    have hexp2 : Real.exp (2 * z) = (Real.exp z) ^ 2 := by
      rw [show 2 * z = z + z by ring, Real.exp_add, sq]
    have h_mul1 : 2 * r * (Real.exp ((2 - r) * z) - 1) ≤ 2 * r * ((2 - r) * (Real.exp z - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hconv]) (by positivity)
    have h_mul2 : 2 * r * ((2 - r) * (Real.exp z - 1)) ≤ 4 * ((2 - r) * (Real.exp z - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hr2]) (mul_nonneg hu0.le hez_ge1)
    have h_mul3 : 4 * (Real.exp z - 1) ≤ Real.exp (2 * z) + 1 := by
      have hsq : 0 ≤ (Real.exp z - 2) ^ 2 + 1 := by positivity
      linarith only [hsq, hexp2]
    have h_mul4 : (2 - r) * (4 * (Real.exp z - 1)) ≤ (2 - r) * (Real.exp (2 * z) + 1) :=
      mul_le_mul_of_nonneg_left h_mul3 hu0.le
    linarith only [h_mul1, h_mul2, h_mul4]
  have heu : Real.exp (-(2 - r) * z) * Real.exp ((2 - r) * z) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hez : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp (2 * z) = Real.exp z * Real.exp z := by
    rw [show 2 * z = z + z by ring, Real.exp_add]
  have hcos : 2 * Real.cosh z = Real.exp z + Real.exp (-z) := by rw [Real.cosh_eq]; ring
  have hpos : 0 ≤ Real.exp (-z) * Real.exp (-(2 - r) * z) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hmul hpos
  have hl : Real.exp (-z) * Real.exp (-(2 - r) * z) * (2 * r * (Real.exp ((2 - r) * z) - 1)) =
      2 * r * Real.exp (-z) * (1 - Real.exp (-(2 - r) * z)) := by
    calc Real.exp (-z) * Real.exp (-(2 - r) * z) * (2 * r * (Real.exp ((2 - r) * z) - 1))
        = 2 * r * Real.exp (-z) * (Real.exp (-(2 - r) * z) * Real.exp ((2 - r) * z) -
            Real.exp (-(2 - r) * z)) := by ring
      _ = _ := by rw [heu]
  have hr' : Real.exp (-z) * Real.exp (-(2 - r) * z) * ((2 - r) * (Real.exp (2 * z) + 1)) =
      2 * (2 - r) * Real.cosh z * Real.exp (-(2 - r) * z) := by
    calc Real.exp (-z) * Real.exp (-(2 - r) * z) * ((2 - r) * (Real.exp (2 * z) + 1))
        = (2 - r) * (Real.exp (-z) * Real.exp (2 * z) + Real.exp (-z)) *
            Real.exp (-(2 - r) * z) := by ring
      _ = (2 - r) * (Real.exp (-z) * Real.exp z * Real.exp z + Real.exp (-z)) *
            Real.exp (-(2 - r) * z) := by rw [hexp2]; ring_nf
      _ = (2 - r) * (Real.exp z + Real.exp (-z)) * Real.exp (-(2 - r) * z) := by
            rw [hez, one_mul]
      _ = _ := by rw [← hcos]; ring
  linarith only [h1, hl, hr']

private lemma cfil_hi_lo_box {v z a xlb : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 2)
    (ha0 : 3 / 2 ≤ a) (hza : a ≤ z) (hxlb0 : 0 ≤ xlb) (hx : xlb ≤ Real.exp (-z))
    (hpoly : 1 + 2 * v + v ^ 2 - (1 - v) * (1 + v * (a - 7 / 10) + (v * (a - 7 / 10)) ^ 2 / 2) *
        (1 + v * a + (v * a) ^ 2 / 2) +
      2 * (1 + v) * (-(7 / 10) * v * (1 + v * (a - 7 / 20))) * xlb +
      (3 - 2 * v - v ^ 2 - (3 + v) * (1 + v * (a - 7 / 10) + (v * (a - 7 / 10)) ^ 2 / 2) *
        (1 + v * a + (v * a) ^ 2 / 2)) * xlb ^ 2 ≤ 0) :
    let P := 1 + v * (z - 7 / 10) + (v * (z - 7 / 10)) ^ 2 / 2
    let Y := 1 + v * z + (v * z) ^ 2 / 2
    let x := Real.exp (-z)
    (1 + 2 * v + v ^ 2 - (1 - v) * P * Y) + 2 * (1 + v) * (P - Y) * x +
      (3 - 2 * v - v ^ 2 - (3 + v) * P * Y) * x ^ 2 ≤ 0 := by
  intro P Y x
  set Pa := 1 + v * (a - 7 / 10) + (v * (a - 7 / 10)) ^ 2 / 2
  set Ya := 1 + v * a + (v * a) ^ 2 / 2
  have hPa_pos : 1 ≤ Pa := by
    have hq : 0 ≤ v * (a - 7 / 10) := mul_nonneg hv0.le (by linarith only [ha0])
    dsimp only [Pa]; nlinarith only [hq, sq_nonneg (v * (a - 7 / 10))]
  have hYa_pos : 1 ≤ Ya := by
    have hy : 0 ≤ v * a := mul_nonneg hv0.le (by linarith only [ha0])
    dsimp only [Ya]; nlinarith only [hy, sq_nonneg (v * a)]
  have hP_ge : Pa ≤ P := by
    have h1 : v * (a - 7 / 10) ≤ v * (z - 7 / 10) := mul_le_mul_of_nonneg_left (by linarith) hv0.le
    have h2 : 0 ≤ v * (a - 7 / 10) := mul_nonneg hv0.le (by linarith only [ha0])
    dsimp only [Pa, P]; nlinarith only [h1, h2]
  have hY_ge : Ya ≤ Y := by
    have h1 : v * a ≤ v * z := mul_le_mul_of_nonneg_left hza hv0.le
    have h2 : 0 ≤ v * a := mul_nonneg hv0.le (by linarith only [ha0])
    dsimp only [Ya, Y]; nlinarith only [h1, h2]
  have hPY_ge : Pa * Ya ≤ P * Y :=
    mul_le_mul hP_ge hY_ge (by linarith only [hYa_pos]) (by linarith only [hPa_pos, hP_ge])
  have ht0_le : 1 + 2 * v + v ^ 2 - (1 - v) * P * Y ≤ 1 + 2 * v + v ^ 2 - (1 - v) * Pa * Ya := by
    have h1v : 0 ≤ 1 - v := by linarith only [hv1]
    nlinarith only [h1v, hPY_ge]
  have hPsubY_eq : P - Y = -(7 / 10) * v * (1 + v * (z - 7 / 20)) := by dsimp only [P, Y]; ring
  have hPsubY_ub : P - Y ≤ -(7 / 10) * v * (1 + v * (a - 7 / 20)) := by
    rw [hPsubY_eq]
    have h1 : v * (a - 7 / 20) ≤ v * (z - 7 / 20) :=
      mul_le_mul_of_nonneg_left (by linarith only [hza]) hv0.le
    have h2 := mul_le_mul_of_nonpos_left (by linarith only [h1] : 1 + v * (a - 7 / 20) ≤
      1 + v * (z - 7 / 20)) (by linarith only [hv0] : -(7 / 10) * v ≤ 0)
    linarith only [h2]
  have hPa_sub_neg : -(7 / 10) * v * (1 + v * (a - 7 / 20)) ≤ 0 := by
    have h : 0 ≤ 1 + v * (a - 7 / 20) := by nlinarith only [hv0, ha0]
    nlinarith only [hv0, h]
  have ht1_le : 2 * (1 + v) * (P - Y) * x ≤
      2 * (1 + v) * (-(7 / 10) * v * (1 + v * (a - 7 / 20))) * xlb := by
    have h1 : 2 * (1 + v) * (P - Y) ≤ 2 * (1 + v) * (-(7 / 10) * v * (1 + v * (a - 7 / 20))) :=
      mul_le_mul_of_nonneg_left hPsubY_ub (by linarith only [hv0])
    have h2 : 2 * (1 + v) * (-(7 / 10) * v * (1 + v * (a - 7 / 20))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hv0]) hPa_sub_neg
    calc 2 * (1 + v) * (P - Y) * x
        ≤ 2 * (1 + v) * (-(7 / 10) * v * (1 + v * (a - 7 / 20))) * x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ 2 * (1 + v) * (-(7 / 10) * v * (1 + v * (a - 7 / 20))) * xlb :=
          mul_le_mul_of_nonpos_left hx h2
  have hc2_neg : 3 - 2 * v - v ^ 2 - (3 + v) * Pa * Ya ≤ 0 := by
    have h1 : 1 ≤ Pa * Ya := by nlinarith only [hPa_pos, hYa_pos]
    nlinarith only [hv0, h1]
  have hc2_le : 3 - 2 * v - v ^ 2 - (3 + v) * P * Y ≤ 3 - 2 * v - v ^ 2 - (3 + v) * Pa * Ya := by
    nlinarith only [hv0, hPY_ge]
  have hx2 : xlb ^ 2 ≤ x ^ 2 := by nlinarith only [hxlb0, hx]
  have ht2_le : (3 - 2 * v - v ^ 2 - (3 + v) * P * Y) * x ^ 2 ≤
      (3 - 2 * v - v ^ 2 - (3 + v) * Pa * Ya) * xlb ^ 2 := by
    calc (3 - 2 * v - v ^ 2 - (3 + v) * P * Y) * x ^ 2
        ≤ (3 - 2 * v - v ^ 2 - (3 + v) * Pa * Ya) * x ^ 2 :=
          mul_le_mul_of_nonneg_right hc2_le (sq_nonneg x)
      _ ≤ (3 - 2 * v - v ^ 2 - (3 + v) * Pa * Ya) * xlb ^ 2 :=
          mul_le_mul_of_nonpos_left hx2 hc2_neg
  linarith only [ht0_le, ht1_le, ht2_le, hpoly]

private lemma deriv_sub_mul_cfilHtilde_eq_hi_decomp (r z : ℝ) :
    deriv (cfilHtilde r) z - r * cfilHtilde r z =
      (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-(2 - r) * z)) -
        (2 - r) * r * Real.exp (-(2 - r) * z) +
        (Real.cosh z) ^ (r - 1) * (2 * r * Real.exp (-z) * (1 - Real.exp (-(2 - r) * z)) -
          2 * (2 - r) * Real.cosh z * Real.exp (-(2 - r) * z)) := by
  have hc : 0 < Real.cosh z := Real.cosh_pos z
  have hcr : (Real.cosh z) ^ r = (Real.cosh z) ^ (r - 1) * Real.cosh z := by
    rw [← Real.rpow_add_one hc.ne', sub_add_cancel]
  rw [deriv_sub_mul_cfilHtilde_eq_hi, hcr]
  ring

private lemma deriv_sub_mul_cfilHtilde_nonpos_Ici_lo {r z : ℝ} (hr1 : 1 < r) (hr_lo : r ≤ 3 / 2)
    (hz : 3 / 2 ≤ z) : deriv (cfilHtilde r) z - r * cfilHtilde r z ≤ 0 := by
  have hr2 : r < 2 := by linarith only [hr_lo]
  have hv0 : 0 < r - 1 := sub_pos.mpr hr1
  have hz0 : 0 ≤ z := by linarith only [hz]
  have hbr := cfil_hi_bracket_neg_Ici hr1 hr2 hz
  have hc : 0 < Real.cosh z := Real.cosh_pos z
  rw [deriv_sub_mul_cfilHtilde_eq_hi_decomp]
  set v := r - 1
  have hv1 : v ≤ 1 / 2 := by dsimp only [v]; linarith only [hr_lo]
  have hlogc : z - 7 / 10 ≤ Real.log (Real.cosh z) := by
    linarith only [(log_cosh_bounds z).1, log_two_bounds.2]
  have hq_nn : 0 ≤ v * (z - 7 / 10) := mul_nonneg hv0.le (by linarith only [hz])
  have hP_le : 1 + v * (z - 7 / 10) + (v * (z - 7 / 10)) ^ 2 / 2 ≤ (Real.cosh z) ^ (r - 1) := by
    have h1 : 1 + v * (z - 7 / 10) + (v * (z - 7 / 10)) ^ 2 / 2 ≤
        Real.exp (v * (z - 7 / 10)) := by
      have h := Real.sum_le_exp_of_nonneg hq_nn 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith only [h]
    have h2 : Real.exp (v * (z - 7 / 10)) ≤ Real.exp ((r - 1) * Real.log (Real.cosh z)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogc hv0.le)
    rw [mul_comm (r - 1) (Real.log (Real.cosh z)), ← Real.rpow_def_of_pos hc] at h2
    exact h1.trans h2
  have hy_nn : 0 ≤ v * z := mul_nonneg hv0.le hz0
  have hY_le : 1 + v * z + (v * z) ^ 2 / 2 ≤ Real.exp (v * z) := by
    have h := Real.sum_le_exp_of_nonneg hy_nn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith only [h]
  have hstep1 : (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-(2 - r) * z)) -
      (2 - r) * r * Real.exp (-(2 - r) * z) +
      (Real.cosh z) ^ (r - 1) * (2 * r * Real.exp (-z) * (1 - Real.exp (-(2 - r) * z)) -
        2 * (2 - r) * Real.cosh z * Real.exp (-(2 - r) * z)) ≤
      (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-(2 - r) * z)) -
        (2 - r) * r * Real.exp (-(2 - r) * z) +
        (1 + v * (z - 7 / 10) + (v * (z - 7 / 10)) ^ 2 / 2) *
          (2 * r * Real.exp (-z) * (1 - Real.exp (-(2 - r) * z)) -
            2 * (2 - r) * Real.cosh z * Real.exp (-(2 - r) * z)) := by
    have hmul := mul_le_mul_of_nonpos_right hP_le hbr
    linarith only [hmul]
  set P := 1 + v * (z - 7 / 10) + (v * (z - 7 / 10)) ^ 2 / 2
  set Y := 1 + v * z + (v * z) ^ 2 / 2
  set x := Real.exp (-z)
  have hr_v : r = 1 + v := by dsimp only [v]; ring
  have hu_v : 2 - r = 1 - v := by dsimp only [v]; ring
  have hexp_u : Real.exp (-(2 - r) * z) = x * Real.exp (v * z) := by
    rw [hu_v]; dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-2 * z) = x ^ 2 := by
    dsimp only [x]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hcos : 2 * Real.cosh z = x⁻¹ + x := by
    rw [Real.cosh_eq]; dsimp only [x]; rw [Real.exp_neg, inv_inv]; ring
  have hex_ne : x ≠ 0 := (Real.exp_pos (-z)).ne'
  have hrew : (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-(2 - r) * z)) -
      (2 - r) * r * Real.exp (-(2 - r) * z) +
      P * (2 * r * Real.exp (-z) * (1 - Real.exp (-(2 - r) * z)) -
        2 * (2 - r) * Real.cosh z * Real.exp (-(2 - r) * z)) =
      ((4 - (1 + v) ^ 2) * x ^ 2 + (1 + v) ^ 2 + 2 * (1 + v) * P * x) -
        Real.exp (v * z) * ((1 - v) * P + 2 * (1 + v) * x + (3 + v) * P * x ^ 2) := by
    rw [hexp_u, hu_v, hr_v, hexp2, show Real.exp (-z) = x from rfl]
    calc (4 - (1 + v) ^ 2) * x ^ 2 + (1 + v) ^ 2 * (1 - x * Real.exp (v * z)) -
          (1 - v) * (1 + v) * (x * Real.exp (v * z)) +
          P * (2 * (1 + v) * x * (1 - x * Real.exp (v * z)) -
            2 * (1 - v) * Real.cosh z * (x * Real.exp (v * z)))
        = ((4 - (1 + v) ^ 2) * x ^ 2 + (1 + v) ^ 2 + 2 * (1 + v) * P * x) -
            Real.exp (v * z) * (2 * (1 + v) * x + 2 * (1 + v) * P * x ^ 2 +
              (1 - v) * P * (x * (2 * Real.cosh z))) := by ring
      _ = _ := by
          rw [hcos, show x * (x⁻¹ + x) = 1 + x ^ 2 by field_simp [hex_ne]]
          ring
  have hP_pos : 0 ≤ P := by dsimp only [P]; nlinarith only [hq_nn]
  have hB_nn : 0 ≤ (1 - v) * P + 2 * (1 + v) * x + (3 + v) * P * x ^ 2 := by
    have h1v : 0 ≤ 1 - v := by linarith only [hv1]
    have hx0 : 0 ≤ x := (Real.exp_pos (-z)).le
    have h1 : 0 ≤ (1 - v) * P := mul_nonneg h1v hP_pos
    have h2 : 0 ≤ 2 * (1 + v) * x := mul_nonneg (by linarith only [hv0]) hx0
    have h3 : 0 ≤ (3 + v) * P * x ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith only [hv0]) hP_pos) (sq_nonneg x)
    linarith only [h1, h2, h3]
  have hstep2 : ((4 - (1 + v) ^ 2) * x ^ 2 + (1 + v) ^ 2 + 2 * (1 + v) * P * x) -
      Real.exp (v * z) * ((1 - v) * P + 2 * (1 + v) * x + (3 + v) * P * x ^ 2) ≤
      (1 + 2 * v + v ^ 2 - (1 - v) * P * Y) + 2 * (1 + v) * (P - Y) * x +
        (3 - 2 * v - v ^ 2 - (3 + v) * P * Y) * x ^ 2 := by
    have h1 : Y * ((1 - v) * P + 2 * (1 + v) * x + (3 + v) * P * x ^ 2) ≤
        Real.exp (v * z) * ((1 - v) * P + 2 * (1 + v) * x + (3 + v) * P * x ^ 2) :=
      mul_le_mul_of_nonneg_right hY_le hB_nn
    linarith only [h1]
  refine hstep1.trans ((hrew ▸ hstep2).trans ?_)
  rcases le_or_gt 2 z with hz2 | hz_lt2
  · have hq2 : (13 / 10) * v ≤ v * (z - 7 / 10) := by nlinarith only [hv0, hz2]
    have hy2 : 2 * v ≤ v * z := by nlinarith only [hv0, hz2]
    have hP2 : 1 + 13 / 10 * v + 169 / 200 * v ^ 2 ≤ P := by
      dsimp only [P]; nlinarith only [hq2, hq_nn, hv0, sq_nonneg (v * (z - 7 / 10) - 13 / 10 * v)]
    have hY2 : 1 + 2 * v + 2 * v ^ 2 ≤ Y := by
      dsimp only [Y]; nlinarith only [hy2, hy_nn, hv0, sq_nonneg (v * z - 2 * v)]
    have ht0_le : 1 + 2 * v + v ^ 2 - (1 - v) * P * Y ≤ 0 := by
      have h1v : 0 ≤ 1 - v := by linarith only [hv1]
      have hPY2 : (1 + 13 / 10 * v + 169 / 200 * v ^ 2) * (1 + 2 * v + 2 * v ^ 2) ≤ P * Y :=
        mul_le_mul hP2 hY2 (by nlinarith only [hv0]) (by nlinarith only [hP_pos])
      have hdiff : (1 - v) * (1 + 13 / 10 * v + 169 / 200 * v ^ 2) * (1 + 2 * v + 2 * v ^ 2) -
          (1 + 2 * v + v ^ 2) =
          v * (3 / 10 + 229 / 200 * v - 231 / 200 * v ^ 2 - 13 / 5 * v ^ 3 - 169 / 100 * v ^ 4)
          := by ring
      have hv2 : v ^ 2 ≤ (1 / 2) * v := by nlinarith only [hv0, hv1]
      have hv3 : v ^ 3 ≤ (1 / 4) * v := by nlinarith only [hv0, hv1, hv2]
      have hv4 : v ^ 4 ≤ (1 / 8) * v := by nlinarith only [hv0, hv1, hv3]
      have hbr2 : 0 ≤ 3 / 10 + 229 / 200 * v - 231 / 200 * v ^ 2 - 13 / 5 * v ^ 3 -
          169 / 100 * v ^ 4 := by nlinarith only [hv0, hv1, hv2, hv3, hv4]
      have hprod0 : 0 ≤ (1 - v) * (1 + 13 / 10 * v + 169 / 200 * v ^ 2) *
          (1 + 2 * v + 2 * v ^ 2) - (1 + 2 * v + v ^ 2) := by
        rw [hdiff]; exact mul_nonneg hv0.le hbr2
      nlinarith only [h1v, hPY2, hprod0]
    have ht1_le : 2 * (1 + v) * (P - Y) * x ≤ 0 := by
      have hdiff : P - Y = -(7 / 10) * v * (1 + v * (z - 7 / 20)) := by dsimp only [P, Y]; ring
      have hPY_neg : P - Y ≤ 0 := by
        rw [hdiff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hv0]) (by nlinarith only [hv0, hz2])
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hv0]) hPY_neg) (Real.exp_pos _).le
    have ht2_le : (3 - 2 * v - v ^ 2 - (3 + v) * P * Y) * x ^ 2 ≤ 0 := by
      have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith only [hq_nn]
      have hY1 : 1 ≤ Y := by dsimp only [Y]; nlinarith only [hy_nn]
      have hPY1 : 1 ≤ P * Y := by nlinarith only [hP1, hY1]
      have hc : 3 - 2 * v - v ^ 2 - (3 + v) * P * Y ≤ 0 := by nlinarith only [hv0, hPY1]
      exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg x)
    linarith only [ht0_le, ht1_le, ht2_le]
  · have run_box : ∀ (a b xlb : ℝ), 3 / 2 ≤ a → a ≤ z → z ≤ b → 0 ≤ xlb →
        (1 - b + b ^ 2 / 2 - b ^ 3 / 6 + b ^ 4 / 24 - b ^ 5 / 120 + b ^ 6 / 720 -
          b ^ 7 / 5040 ≥ xlb) →
        (1 + 2 * v + v ^ 2 - (1 - v) * (1 + v * (a - 7 / 10) + (v * (a - 7 / 10)) ^ 2 / 2) *
            (1 + v * a + (v * a) ^ 2 / 2) +
          2 * (1 + v) * (-(7 / 10) * v * (1 + v * (a - 7 / 20))) * xlb +
          (3 - 2 * v - v ^ 2 - (3 + v) * (1 + v * (a - 7 / 10) + (v * (a - 7 / 10)) ^ 2 / 2) *
            (1 + v * a + (v * a) ^ 2 / 2)) * xlb ^ 2 ≤ 0) →
        (1 + 2 * v + v ^ 2 - (1 - v) * P * Y) + 2 * (1 + v) * (P - Y) * x +
          (3 - 2 * v - v ^ 2 - (3 + v) * P * Y) * x ^ 2 ≤ 0 := by
      intro a b xlb ha0 haz hzb hxlb0 hx_poly hmain
      have hb0 : 0 ≤ b := by linarith only [ha0, haz, hzb]
      have hxlb : xlb ≤ x := by
        calc xlb ≤ _ := hx_poly
          _ ≤ Real.exp (-b) := exp_neg_ge_poly7 hb0
          _ ≤ x := Real.exp_le_exp.mpr (by linarith only [hzb])
      exact cfil_hi_lo_box hv0 hv1 ha0 haz hxlb0 hxlb hmain
    have hv2 : v ^ 2 ≤ (1 / 2) * v := by nlinarith only [hv0, hv1]
    have hv3 : v ^ 3 ≤ (1 / 4) * v := by nlinarith only [hv0, hv1, hv2]
    have hv4 : v ^ 4 ≤ (1 / 8) * v := by nlinarith only [hv0, hv1, hv3]
    rcases le_or_gt z (153 / 100) with hz1 | hz1
    · refine run_box (3 / 2) (153 / 100) (215 / 1000) (by norm_num) hz hz1 (by norm_num)
        (by norm_num) ?_
      nlinarith only [hv0, hv1, hv2, hv3, hv4]
    rcases le_or_gt z (159 / 100) with hz2 | hz2
    · refine run_box (153 / 100) (159 / 100) (203 / 1000) (by norm_num) hz1.le hz2
        (by norm_num) (by norm_num) ?_
      nlinarith only [hv0, hv1, hv2, hv3, hv4]
    rcases le_or_gt z (167 / 100) with hz3 | hz3
    · refine run_box (159 / 100) (167 / 100) (186 / 1000) (by norm_num) hz2.le hz3
        (by norm_num) (by norm_num) ?_
      nlinarith only [hv0, hv1, hv2, hv3, hv4]
    rcases le_or_gt z (177 / 100) with hz4 | hz4
    · refine run_box (167 / 100) (177 / 100) (168 / 1000) (by norm_num) hz3.le hz4
        (by norm_num) (by norm_num) ?_
      nlinarith only [hv0, hv1, hv2, hv3, hv4]
    · refine run_box (177 / 100) 2 (130 / 1000) (by norm_num) hz4.le hz_lt2.le
        (by norm_num) (by norm_num) ?_
      nlinarith only [hv0, hv1, hv2, hv3, hv4]

private lemma cfil_hi_gt_half_step1 {r z : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hz : 3 / 2 ≤ z) :
    (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-(2 - r) * z)) -
      (2 - r) * r * Real.exp (-(2 - r) * z) +
      (Real.cosh z) ^ (r - 1) *
        (2 * r * Real.exp (-z) * (1 - Real.exp (-(2 - r) * z)) -
          2 * (2 - r) * Real.cosh z * Real.exp (-(2 - r) * z)) ≤
    (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-(2 - r) * z)) -
      (2 - r) * r * Real.exp (-(2 - r) * z) +
      (2 : ℝ) ^ (-(r - 1)) *
        (2 * r * Real.exp (-(2 - r) * z) * (1 - Real.exp (-(2 - r) * z)) -
          (2 - r) * Real.exp (2 * (r - 1) * z)) := by
  have hu0 : 0 < 2 - r := sub_pos.mpr hr2
  have hv0 : 0 < r - 1 := sub_pos.mpr hr1
  have hbr := cfil_hi_bracket_neg_Ici hr1 hr2 hz
  set u := 2 - r
  set v := r - 1
  have hcr1_lb : (2 : ℝ) ^ (-v) * Real.exp (v * z) ≤ (Real.cosh z) ^ (r - 1) := by
    have h1 : (1 / 2 : ℝ) * Real.exp z ≤ Real.cosh z := by
      rw [Real.cosh_eq]; linarith only [Real.exp_pos (-z)]
    have h2 := Real.rpow_le_rpow (by positivity) h1 hv0.le
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos z).le,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, ← Real.exp_mul, mul_comm z (r - 1)] at h2
    exact h2
  have hstep1 : (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-u * z)) -
      u * r * Real.exp (-u * z) +
      (Real.cosh z) ^ (r - 1) * (2 * r * Real.exp (-z) * (1 - Real.exp (-u * z)) -
        2 * u * Real.cosh z * Real.exp (-u * z)) ≤
      (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-u * z)) -
        u * r * Real.exp (-u * z) +
        ((2 : ℝ) ^ (-v) * Real.exp (v * z)) *
          (2 * r * Real.exp (-z) * (1 - Real.exp (-u * z)) -
            2 * u * ((1 / 2 : ℝ) * Real.exp z) * Real.exp (-u * z)) := by
    have hcr1_nn : 0 ≤ (2 : ℝ) ^ (-v) * Real.exp (v * z) := by positivity
    have hbr_nn : 2 * r * Real.exp (-z) * (1 - Real.exp (-u * z)) -
        2 * u * Real.cosh z * Real.exp (-u * z) ≤
        2 * r * Real.exp (-z) * (1 - Real.exp (-u * z)) -
          2 * u * ((1 / 2 : ℝ) * Real.exp z) * Real.exp (-u * z) := by
      have hc_lb : (1 / 2 : ℝ) * Real.exp z ≤ Real.cosh z := by
        rw [Real.cosh_eq]; linarith only [Real.exp_pos (-z)]
      have h1 : 2 * u * ((1 / 2 : ℝ) * Real.exp z) ≤ 2 * u * Real.cosh z :=
        mul_le_mul_of_nonneg_left hc_lb (by linarith only [hu0])
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u * z)).le
      linarith only [h2]
    calc _ ≤ ((2 : ℝ) ^ (-v) * Real.exp (v * z)) * (2 * r * Real.exp (-z) *
          (1 - Real.exp (-u * z)) - 2 * u * Real.cosh z * Real.exp (-u * z)) +
          ((4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-u * z)) -
            u * r * Real.exp (-u * z)) := by
          have := mul_le_mul_of_nonpos_right hcr1_lb hbr
          linarith only [this]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hbr_nn hcr1_nn
          linarith only [this]
  have hexp_vw : Real.exp (v * z) * Real.exp (-z) = Real.exp (-u * z) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u, v]; ring
  have hexp_2v : Real.exp (v * z) * Real.exp z * Real.exp (-u * z) = Real.exp (2 * v * z) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [u, v]; ring
  have hsimp : ((2 : ℝ) ^ (-v) * Real.exp (v * z)) *
      (2 * r * Real.exp (-z) * (1 - Real.exp (-u * z)) -
        2 * u * ((1 / 2 : ℝ) * Real.exp z) * Real.exp (-u * z)) =
      (2 : ℝ) ^ (-v) * (2 * r * Real.exp (-u * z) * (1 - Real.exp (-u * z)) -
        u * Real.exp (2 * v * z)) := by
    calc _ = (2 : ℝ) ^ (-v) * (2 * r * (Real.exp (v * z) * Real.exp (-z)) *
          (1 - Real.exp (-u * z)) - u * (Real.exp (v * z) * Real.exp z * Real.exp (-u * z))) := by
          ring
      _ = _ := by rw [hexp_vw, hexp_2v]
  refine hstep1.trans_eq ?_
  rw [hsimp]

private lemma cfil_hi_le_mp_bound {a : ℝ} (ha_le : a ≤ 2 / 5) :
    695 / 1000 - 9 / 20 * a ≤
      1 - 7 / 10 * (1 / 2 + a) + (69314 / 100000) ^ 2 * (1 / 2 + a) ^ 2 / 2 -
        (7 / 10) ^ 3 * (1 / 2 + a) ^ 3 / 6 := by
  have hid :
      (1 - 7 / 10 * (1 / 2 + a) + (69314 / 100000) ^ 2 * (1 / 2 + a) ^ 2 / 2 -
        (7 / 10) ^ 3 * (1 / 2 + a) ^ 3 / 6) - (695 / 1000 - 9 / 20 * a) =
      -343 / 6000 * a ^ 3 + 772357649 / 5000000000 * a ^ 2 -
        263267351 / 5000000000 * a + 474572947 / 60000000000 := by ring
  have ha3 : a ^ 3 ≤ (2 / 5) * a ^ 2 := by nlinarith only [ha_le, sq_nonneg a]
  have hsq : 0 ≤ 13 / 100 * a ^ 2 - 13 / 250 * a + 13 / 2500 := by
    rw [show (13 / 100 : ℝ) * a ^ 2 - 13 / 250 * a + 13 / 2500 =
        13 / 100 * (a - 1 / 5) ^ 2 by ring]
    positivity
  linarith only [hid, ha_le, sq_nonneg a, ha3, hsq]

private lemma cfil_hi_le_C0_w_le {a w m₀ : ℝ} (ha0 : 0 < a) (ha_ub : a < 1 / 2)
    (hw_ok : 3 / 2 * (1 / 2 - a) ≤ w) (hw_le : w ≤ 3 / 2) (hm₀ : 1 / 2 ≤ m₀) :
    (2 + (3 / 2 + a)) * (1 / 20) +
        3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) -
        (3 / 2 + a) * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) +
        m₀ * (3 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
          (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2)) ≤
      (2 + (3 / 2 + a)) * (1 / 20) +
        3 / 2 * (3 / 2 + a) ^ 2 *
          (1 - 48 / 100 * (3 / 2 * (1 / 2 - a)) +
            115 / 1000 * (3 / 2 * (1 / 2 - a)) ^ 2) -
        (3 / 2 + a) *
          (1 - (3 / 2 * (1 / 2 - a)) + (3 / 2 * (1 / 2 - a)) ^ 2 / 2 -
            (3 / 2 * (1 / 2 - a)) ^ 3 / 6) +
        m₀ * (3 * (3 / 2 + a) *
            (1 - 12 / 10 * (3 / 2 * (1 / 2 - a)) +
              52 / 100 * (3 / 2 * (1 / 2 - a)) ^ 2) -
          (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2)) := by
  set w₀ := 3 / 2 * (1 / 2 - a)
  have hw₀_ub : w₀ ≤ 3 / 4 := by dsimp only [w₀]; linarith only [ha0]
  have hw_sub_nn : 0 ≤ w - w₀ := sub_nonneg.mpr hw_ok
  have hw₀_nn : 0 ≤ w₀ := by dsimp only [w₀]; linarith only [ha_ub]
  have hS_ub : w + w₀ ≤ 9 / 4 - 3 / 2 * a := by dsimp only [w₀]; linarith only [hw_le]
  have hS_94 : w + w₀ ≤ 9 / 4 := by linarith only [hS_ub, ha0]
  have hconc : 0 ≤ 7 * (w + w₀) - 4 * (w ^ 2 + w * w₀ + w₀ ^ 2) := by
    have hid : (3 / 2 - w₀) * (7 * (w + w₀) - 4 * (w ^ 2 + w * w₀ + w₀ ^ 2)) =
        (3 / 2 - w) * (2 * w₀ * (7 - 6 * w₀)) +
          (w - w₀) * (2 * (3 / 4 - w₀) * (1 + 2 * w₀)) +
          4 * (3 / 2 - w₀) * (3 / 2 - w) * (w - w₀) := by ring
    have hpos_den : 0 < 3 / 2 - w₀ := by linarith only [hw₀_ub]
    have ht1 : 0 ≤ (3 / 2 - w) * (2 * w₀ * (7 - 6 * w₀)) :=
      mul_nonneg (sub_nonneg.mpr hw_le) (mul_nonneg (by positivity) (by linarith only [hw₀_ub]))
    have ht2 : 0 ≤ (w - w₀) * (2 * (3 / 4 - w₀) * (1 + 2 * w₀)) :=
      mul_nonneg hw_sub_nn (mul_nonneg (by linarith only [hw₀_ub]) (by positivity))
    have ht3 : 0 ≤ 4 * (3 / 2 - w₀) * (3 / 2 - w) * (w - w₀) :=
      mul_nonneg (mul_nonneg (by linarith only [hpos_den]) (sub_nonneg.mpr hw_le)) hw_sub_nn
    exact nonneg_of_mul_nonneg_right (by linarith only [hid, ht1, ht2, ht3]) hpos_den
  have hP_ub : 1 - (w + w₀) / 2 + (w ^ 2 + w * w₀ + w₀ ^ 2) / 6 ≤
      1 - 5 / 24 * (w + w₀) := by linarith only [hconc]
  have hQ2_m : 3 * m₀ * (-12 / 10 + 52 / 100 * (w + w₀)) ≤
      3 / 2 * (-12 / 10 + 52 / 100 * (w + w₀)) := by
    have h1 : -12 / 10 + 52 / 100 * (w + w₀) ≤ 0 := by linarith only [hS_94]
    nlinarith only [hm₀, h1]
  have hB_eq : 3 / 2 * (3 / 2 + a) * (-48 / 100 + 115 / 1000 * (w + w₀)) +
      3 / 2 * (-12 / 10 + 52 / 100 * (w + w₀)) + (1 - 5 / 24 * (w + w₀)) =
      (69 / 400 * a + 1993 / 2400) * (w + w₀) - 18 / 25 * a - 47 / 25 := by ring
  have hB_ub : (69 / 400 * a + 1993 / 2400) * (w + w₀) - 18 / 25 * a - 47 / 25 ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hS_ub (by positivity : 0 ≤ 69 / 400 * a + 1993 / 2400)
    have h2 : (69 / 400 * a + 1993 / 2400) * (9 / 4 - 3 / 2 * a) -
        18 / 25 * a - 47 / 25 = -207 / 800 * a ^ 2 - 631 / 400 * a - 37 / 3200 := by ring
    linarith only [h1, h2, ha0, sq_nonneg a]
  have hbr_nonpos :
      3 / 2 * (3 / 2 + a) * (-48 / 100 + 115 / 1000 * (w + w₀)) +
        3 * m₀ * (-12 / 10 + 52 / 100 * (w + w₀)) +
        (1 - (w + w₀) / 2 + (w ^ 2 + w * w₀ + w₀ ^ 2) / 6) ≤ 0 := by
    linarith only [hP_ub, hQ2_m, hB_eq, hB_ub]
  have hdiff :
      ((2 + (3 / 2 + a)) * (1 / 20) +
          3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) -
          (3 / 2 + a) * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) +
          m₀ * (3 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
            (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2))) -
        ((2 + (3 / 2 + a)) * (1 / 20) +
          3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w₀ + 115 / 1000 * w₀ ^ 2) -
          (3 / 2 + a) * (1 - w₀ + w₀ ^ 2 / 2 - w₀ ^ 3 / 6) +
          m₀ * (3 * (3 / 2 + a) * (1 - 12 / 10 * w₀ + 52 / 100 * w₀ ^ 2) -
            (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2))) =
      ((w - w₀) * (3 / 2 + a)) *
        (3 / 2 * (3 / 2 + a) * (-48 / 100 + 115 / 1000 * (w + w₀)) +
          3 * m₀ * (-12 / 10 + 52 / 100 * (w + w₀)) +
          (1 - (w + w₀) / 2 + (w ^ 2 + w * w₀ + w₀ ^ 2) / 6)) := by ring
  have hmul := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hw_sub_nn (by linarith only [ha0] : 0 ≤ 3 / 2 + a)) hbr_nonpos
  linarith only [hdiff, hmul]

private lemma cfil_hi_le_case_a_le {a w s m : ℝ} (ha0 : 0 < a) (ha_le : a ≤ 2 / 5)
    (hw_ok : 3 / 2 * (1 / 2 - a) ≤ w) (hw_le : w ≤ 3 / 2) (hs0 : 0 ≤ s)
    (hm_ge : 695 / 1000 - 9 / 20 * a ≤ m) (hm_nn : 0 ≤ m)
    (hC0_coeff : 3 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
      (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2) ≤ 0)
    (hC1_coeff : 2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
      446 / 100 - 219 / 100 * (6 * a) ≤ 0) :
    ((2 + (3 / 2 + a)) * (1 / 20) +
        3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) -
        (3 / 2 + a) * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) +
        m * (3 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
          (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2))) +
      ((3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) +
        m * (2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
          446 / 100 - 219 / 100 * (6 * a))) * s -
      219 / 100 * m * s ^ 2 ≤ 0 := by
  set w₀ := 3 / 2 * (1 / 2 - a)
  have hc0 : (2 + (3 / 2 + a)) * (1 / 20) +
      3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) -
      (3 / 2 + a) * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) +
      m * (3 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
        (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2)) ≤ 0 := by
    have h1 := mul_le_mul_of_nonpos_right hm_ge hC0_coeff
    have h2 := cfil_hi_le_C0_w_le (m₀ := 695 / 1000 - 9 / 20 * a)
      ha0 (by linarith only [ha_le]) hw_ok hw_le (by linarith only [ha_le])
    have hpoly_eq :
        (2 + (3 / 2 + a)) * (1 / 20) +
            3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w₀ + 115 / 1000 * w₀ ^ 2) -
            (3 / 2 + a) * (1 - w₀ + w₀ ^ 2 / 2 - w₀ ^ 3 / 6) +
            (695 / 1000 - 9 / 20 * a) *
              (3 * (3 / 2 + a) * (1 - 12 / 10 * w₀ + 52 / 100 * w₀ ^ 2) -
                (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2)) =
          -14031 / 8000 * a ^ 4 + 176409 / 20000 * a ^ 3 - 137853 / 80000 * a ^ 2 -
            173773 / 80000 * a - 11003 / 640000 := by dsimp only [w₀]; ring
    dsimp only [w₀] at hpoly_eq
    have ha3 : a ^ 3 ≤ (2 / 5) * a ^ 2 := by nlinarith only [ha0, ha_le, sq_nonneg a]
    have ha2 : a ^ 2 ≤ (2 / 5) * a := by nlinarith only [ha0, ha_le]
    linarith only [h1, h2, hpoly_eq, ha0, ha2, ha3, pow_nonneg ha0.le 4]
  have hc1 : (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) +
      m * (2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
        446 / 100 - 219 / 100 * (6 * a)) ≤ 0 := by
    have h1 := mul_le_mul_of_nonpos_right hm_ge hC1_coeff
    have hS_94 : w + w₀ ≤ 9 / 4 := by dsimp only [w₀]; linarith only [ha0, hw_le]
    have hw_sub_nn : 0 ≤ w - w₀ := sub_nonneg.mpr hw_ok
    have hQ1_le : 1 - 48 / 100 * w + 115 / 1000 * w ^ 2 ≤
        1 - 48 / 100 * w₀ + 115 / 1000 * w₀ ^ 2 := by
      have hid : (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) -
          (1 - 48 / 100 * w₀ + 115 / 1000 * w₀ ^ 2) =
          (w - w₀) * (-48 / 100 + 115 / 1000 * (w + w₀)) := by ring
      linarith only [hid, mul_nonpos_of_nonneg_of_nonpos hw_sub_nn
        (by linarith only [hS_94] : -48 / 100 + 115 / 1000 * (w + w₀) ≤ 0)]
    have hQ2_le : 1 - 12 / 10 * w + 52 / 100 * w ^ 2 ≤
        1 - 12 / 10 * w₀ + 52 / 100 * w₀ ^ 2 := by
      have hid : (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
          (1 - 12 / 10 * w₀ + 52 / 100 * w₀ ^ 2) =
          (w - w₀) * (-12 / 10 + 52 / 100 * (w + w₀)) := by ring
      linarith only [hid, mul_nonpos_of_nonneg_of_nonpos hw_sub_nn
        (by linarith only [hS_94] : -12 / 10 + 52 / 100 * (w + w₀) ≤ 0)]
    have hq1_r := mul_le_mul_of_nonneg_left hQ1_le (sq_nonneg (3 / 2 + a))
    have hq2_r : (695 / 1000 - 9 / 20 * a) *
          (2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
            446 / 100 - 219 / 100 * (6 * a)) ≤
        (695 / 1000 - 9 / 20 * a) *
          (2 * (3 / 2 + a) * (1 - 12 / 10 * w₀ + 52 / 100 * w₀ ^ 2) -
            446 / 100 - 219 / 100 * (6 * a)) := by
      have hmul := mul_le_mul_of_nonneg_left hQ2_le
        (by nlinarith only [ha0, ha_le] : 0 ≤ 2 * (695 / 1000 - 9 / 20 * a) * (3 / 2 + a))
      linarith only [hmul]
    set y := 2 / 5 - a
    have hy0 : 0 ≤ y := sub_nonneg.mpr ha_le
    have hy_ub : y ≤ 2 / 5 := by dsimp only [y]; linarith only [ha0]
    have hpoly_eq : (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w₀ + 115 / 1000 * w₀ ^ 2) +
          (695 / 1000 - 9 / 20 * a) *
            (2 * (3 / 2 + a) * (1 - 12 / 10 * w₀ + 52 / 100 * w₀ ^ 2) -
              446 / 100 - 219 / 100 * (6 * a)) =
        -3177 / 4000 * y ^ 4 + 1107 / 2000 * y ^ 3 + 2158661 / 200000 * y ^ 2 -
          6052821 / 1000000 * y - 667289 / 40000000 := by dsimp only [w₀, y]; ring
    dsimp only [w₀] at hq1_r hq2_r hpoly_eq
    have hy3 : y ^ 3 ≤ (2 / 5) * y ^ 2 := by nlinarith only [hy0, hy_ub, sq_nonneg y]
    have hy2 : y ^ 2 ≤ (2 / 5) * y := by nlinarith only [hy0, hy_ub]
    linarith only [h1, hq1_r, hq2_r, hpoly_eq, hy0, hy2, hy3, pow_nonneg hy0 4]
  have hc2 : 0 ≤ 219 / 100 * m * s ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hm_nn) (sq_nonneg s)
  linarith only [hc0, mul_nonpos_of_nonpos_of_nonneg hc1 hs0, hc2]

private lemma cfil_hi_le_case_a_hi {a w s m : ℝ} (ha_hi : 2 / 5 < a) (ha_ub : a < 1 / 2)
    (hw_pos : 0 < w) (hw_ok : 3 / 2 * (1 / 2 - a) ≤ w) (hw_le : w ≤ 3 / 2) (hs0 : 0 ≤ s)
    (hm_ge : 1 / 2 ≤ m)
    (hC0_coeff : 3 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
      (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2) ≤ 0)
    (hC1_coeff : 2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
      446 / 100 - 219 / 100 * (6 * a) ≤ 0) :
    ((2 + (3 / 2 + a)) * (1 / 20) +
        3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) -
        (3 / 2 + a) * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) +
        m * (3 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
          (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2))) +
      ((3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) +
        m * (2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
          446 / 100 - 219 / 100 * (6 * a))) * s -
      219 / 100 * m * s ^ 2 ≤ 0 := by
  have ha0 : 0 < a := by linarith only [ha_hi]
  set w₀ := 3 / 2 * (1 / 2 - a)
  have hc0 : (2 + (3 / 2 + a)) * (1 / 20) +
      3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) -
      (3 / 2 + a) * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) +
      m * (3 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
        (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2)) ≤ -1 / 2 := by
    have h1 := mul_le_mul_of_nonpos_right hm_ge hC0_coeff
    have h2 := cfil_hi_le_C0_w_le ha0 ha_ub hw_ok hw_le le_rfl
    set y := a - 2 / 5
    have hy0 : 0 ≤ y := sub_nonneg.mpr ha_hi.le
    have hy_ub : y ≤ 1 / 10 := by dsimp only [y]; linarith only [ha_ub]
    have hpoly_eq :
        (2 + (3 / 2 + a)) * (1 / 20) +
            3 / 2 * (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w₀ + 115 / 1000 * w₀ ^ 2) -
            (3 / 2 + a) * (1 - w₀ + w₀ ^ 2 / 2 - w₀ ^ 3 / 6) +
            (1 / 2 : ℝ) *
              (3 * (3 / 2 + a) * (1 - 12 / 10 * w₀ + 52 / 100 * w₀ ^ 2) -
                (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2)) =
          -1 / 2 - 279 / 1600 * y ^ 4 + 8829 / 4000 * y ^ 3 - 53937 / 80000 * y ^ 2 -
            1282271 / 400000 * y - 298079 / 16000000 := by dsimp only [w₀, y]; ring
    dsimp only [w₀] at hpoly_eq
    have hy3 : y ^ 3 ≤ (1 / 10) * y ^ 2 := by nlinarith only [hy0, hy_ub, sq_nonneg y]
    linarith only [h1, h2, hpoly_eq, hy0, sq_nonneg y, hy3, pow_nonneg hy0 4]
  have hQ1_ub : 1 - 48 / 100 * w + 115 / 1000 * w ^ 2 ≤ 1 := by nlinarith only [hw_pos, hw_le]
  have hQ2_ub : 1 - 12 / 10 * w + 52 / 100 * w ^ 2 ≤ 1 := by nlinarith only [hw_pos, hw_le]
  have hQ2_nn : 0 ≤ 1 - 12 / 10 * w + 52 / 100 * w ^ 2 := by
    nlinarith only [sq_nonneg (w - 15 / 13)]
  have hQ1_nn : 0 ≤ 1 - 48 / 100 * w + 115 / 1000 * w ^ 2 := by
    nlinarith only [sq_nonneg (w - 1)]
  have hc1 : (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) +
      m * (2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
        446 / 100 - 219 / 100 * (6 * a)) ≤ 6 / 5 := by
    have h1 := mul_le_mul_of_nonpos_right hm_ge hC1_coeff
    have hr2_ub : (3 / 2 + a) ^ 2 ≤ 4 := by nlinarith only [ha0, ha_ub]
    have hrQ1 : (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) ≤ 4 := by
      simpa only [mul_one] using mul_le_mul hr2_ub hQ1_ub hQ1_nn (by norm_num)
    have hrQ2 : 2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) ≤ 4 := by
      simpa only [mul_one] using mul_le_mul (by linarith only [ha_ub]) hQ2_ub hQ2_nn (by norm_num)
    linarith only [h1, hrQ1, hrQ2, ha_hi]
  have hc2 : s ^ 2 ≤ 219 / 100 * m * s ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by linarith only [hm_ge] : (1 : ℝ) ≤ 219 / 100 * m) (sq_nonneg s)
  have h1s := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc1] :
      (3 / 2 + a) ^ 2 * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) +
        m * (2 * (3 / 2 + a) * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) -
          446 / 100 - 219 / 100 * (6 * a)) - 6 / 5 ≤ 0) hs0
  have hsq : -1 / 2 + 6 / 5 * s - s ^ 2 ≤ 0 := by nlinarith only [sq_nonneg (s - 3 / 5)]
  linarith only [hc0, h1s, hc2, hsq]

private lemma deriv_sub_mul_cfilHtilde_nonpos_Ici_hi_le {r z : ℝ} (hr_hi : 3 / 2 < r)
    (hr2 : r < 2) (hz : 3 / 2 ≤ z) (hw_le : (2 - r) * z ≤ 3 / 2) :
    deriv (cfilHtilde r) z - r * cfilHtilde r z ≤ 0 := by
  have hr1 : 1 < r := by linarith only [hr_hi]
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hu0 : 0 < 2 - r := sub_pos.mpr hr2
  have hv0 : 0 < r - 1 := sub_pos.mpr hr1
  set u := 2 - r
  set v := r - 1
  have hv1 : v < 1 := by dsimp only [v]; linarith only [hr2]
  have hv_half : 1 / 2 < v := by dsimp only [v]; linarith only [hr_hi]
  have h2v_lb : max (1 / 2 : ℝ)
      (1 - 7 / 10 * v + (69314 / 100000) ^ 2 * v ^ 2 / 2 - (7 / 10) ^ 3 * v ^ 3 / 6) ≤
      (2 : ℝ) ^ (-v) := by
    refine max_le ?_ ?_
    · calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-v) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hv1])
    · rw [Real.rpow_def_of_pos zero_lt_two, mul_neg, mul_comm (Real.log 2) v]
      have hp3 := exp_neg_ge_poly3 (mul_nonneg hv0.le (Real.log_pos one_lt_two).le)
      have hl1 : 69314 / 100000 ≤ Real.log 2 := log_two_bounds.1
      have hl2 : Real.log 2 ≤ 7 / 10 := log_two_bounds.2
      have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
      have hv3_nn : 0 ≤ v ^ 3 := pow_nonneg hv0.le 3
      have h_ord1 : v * Real.log 2 ≤ (7 / 10) * v := by nlinarith only [hv0, hl2]
      have h_ord2 : (69314 / 100000) ^ 2 * v ^ 2 ≤ (v * Real.log 2) ^ 2 := by
        have : (69314 / 100000) * v ≤ v * Real.log 2 := by nlinarith only [hv0, hl1]
        nlinarith only [hv0, this]
      have h_ord3 : (v * Real.log 2) ^ 3 ≤ (7 / 10) ^ 3 * v ^ 3 := by
        have h1 : 0 ≤ v * Real.log 2 := mul_nonneg hv0.le (Real.log_pos one_lt_two).le
        calc (v * Real.log 2) ^ 3 ≤ ((7 / 10) * v) ^ 3 := pow_le_pow_left₀ h1 h_ord1 3
          _ = (7 / 10) ^ 3 * v ^ 3 := by ring
      nlinarith only [hp3, h_ord1, h_ord2, h_ord3, hv2_nn, hv3_nn]
  set w := u * z
  have hw_pos : 0 < w := mul_pos hu0 (by linarith only [hz])
  have h1mw_ub : 1 - Real.exp (-w) ≤ w * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) := by
    have hp7 := exp_neg_ge_poly7 hw_pos.le
    have hq : w - w ^ 2 / 2 + w ^ 3 / 6 - w ^ 4 / 24 + w ^ 5 / 120 - w ^ 6 / 720 +
        w ^ 7 / 5040 ≤ w * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) := by
      have h67 : w ^ 7 / 5040 ≤ w ^ 6 / 720 := by
        have : w ^ 6 ≥ 0 := pow_nonneg hw_pos.le 6
        nlinarith only [hw_le, this]
      have h_quad : 0 ≤ 1 / 50 - 31 / 600 * w + 1 / 24 * w ^ 2 - 1 / 120 * w ^ 3 := by
        rcases le_or_gt w 1 with hw1 | hw1
        · have hid : 1 / 50 - 31 / 600 * w + 1 / 24 * w ^ 2 - 1 / 120 * w ^ 3 =
              1 / 1000 + 1 / 60 * (1 - w - 1 / 5) ^ 2 + 1 / 120 * (1 - w) ^ 3 := by ring
          rw [hid]
          have h1 : 0 ≤ (1 - w) ^ 3 := pow_nonneg (sub_nonneg.mpr hw1) 3
          have h2 : 0 ≤ (1 - w - 1 / 5) ^ 2 := sq_nonneg _
          linarith only [h1, h2]
        · have hid : 1 / 50 - 31 / 600 * w + 1 / 24 * w ^ 2 - 1 / 120 * w ^ 3 =
              1 / 600 + 1 / 150 * (w - 1) + (w - 1) ^ 2 * (1 / 60 - (w - 1) / 120) := by ring
          rw [hid]
          have h1 : 0 ≤ 1 / 60 - (w - 1) / 120 := by linarith only [hw_le]
          have h2 : 0 ≤ (w - 1) ^ 2 * (1 / 60 - (w - 1) / 120) := mul_nonneg (sq_nonneg _) h1
          linarith only [hw1, h2]
      have hmul_w2 : 0 ≤ w ^ 2 * (1 / 50 - 31 / 600 * w + 1 / 24 * w ^ 2 - 1 / 120 * w ^ 3) :=
        mul_nonneg (sq_nonneg w) h_quad
      have hid2 : w * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) -
          (w - w ^ 2 / 2 + w ^ 3 / 6 - w ^ 4 / 24 + w ^ 5 / 120) =
          w ^ 2 * (1 / 50 - 31 / 600 * w + 1 / 24 * w ^ 2 - 1 / 120 * w ^ 3) := by ring
      linarith only [h67, hmul_w2, hid2]
    linarith only [hp7, hq]
  have hew_lb : 1 - w + w ^ 2 / 2 - w ^ 3 / 6 ≤ Real.exp (-w) := exp_neg_ge_poly3 hw_pos.le
  have hew_ub : Real.exp (-w) ≤ 1 - w + w ^ 2 / 2 := exp_neg_le_poly2 hw_pos.le
  have hew_prod : Real.exp (-w) * (1 - Real.exp (-w)) ≤
      w * (1 - 12 / 10 * w + 52 / 100 * w ^ 2) := by
    have h1mw_nn : 0 ≤ 1 - Real.exp (-w) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h_mul : Real.exp (-w) * (1 - Real.exp (-w)) ≤
        (1 - w + w ^ 2 / 2) * (w * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2)) :=
      mul_le_mul hew_ub h1mw_ub h1mw_nn (by nlinarith only [sq_nonneg (w - 1)])
    have h_poly : (1 - w + w ^ 2 / 2) * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) ≤
        1 - 12 / 10 * w + 52 / 100 * w ^ 2 := by
      have hdiff : 1 - 12 / 10 * w + 52 / 100 * w ^ 2 -
          (1 - w + w ^ 2 / 2) * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2) =
          w * (28 / 100 - 575 / 1000 * w + 355 / 1000 * w ^ 2 - 575 / 10000 * w ^ 3) := by
        ring
      have hcub : 0 ≤ 28 / 100 - 575 / 1000 * w + 355 / 1000 * w ^ 2 - 575 / 10000 * w ^ 3 := by
        rcases le_or_gt w 1 with hw1 | hw1
        · have hw32 : w ^ 3 ≤ w ^ 2 := by nlinarith only [hw_pos, hw1]
          nlinarith only [hw32, sq_nonneg (w - 115 / 119)]
        · have h_at1 : 28 / 100 - 575 / 1000 * w + 355 / 1000 * w ^ 2 - 575 / 10000 * w ^ 3 =
              1 / 400 - 3 / 80 * (w - 1) + 73 / 400 * (w - 1) ^ 2 -
                23 / 400 * (w - 1) ^ 3 := by ring
          have h_sub : (w - 1) ^ 3 ≤ (1 / 2) * (w - 1) ^ 2 := by
            nlinarith only [hw1, hw_le, sq_nonneg (w - 1)]
          nlinarith only [h_at1, h_sub, hw1, sq_nonneg (w - 1 - 15 / 123)]
      have hmul_w := mul_nonneg hw_pos.le hcub
      linarith only [hdiff, hmul_w]
    nlinarith only [h_mul, h_poly, hw_pos]
  set a := v - 1 / 2
  have ha0 : 0 < a := sub_pos.mpr hv_half
  have ha_ub : a < 1 / 2 := by dsimp only [a]; linarith only [hv1]
  set s := z - 3 / 2
  have hs0 : 0 ≤ s := sub_nonneg.mpr hz
  set d := 3 * a + s
  have hd_nn : 0 ≤ d := by positivity
  have hd_le : d ≤ 2 * v * z - 3 / 2 := by
    have : 2 * v * z - 3 / 2 = 3 * a + s + 2 * a * s := by dsimp only [a, s]; ring
    nlinarith only [this, ha0, hs0]
  have hez_lb : 447 / 100 + 446 / 100 * d + 219 / 100 * d ^ 2 ≤ Real.exp (2 * v * z) := by
    have hx_pos : 0 ≤ 2 * v * z := by positivity
    have h7 := exp_ge_sum7 hx_pos
    have hsum_d : 447 / 100 + 446 / 100 * d + 219 / 100 * d ^ 2 ≤
        1 + (3 / 2 + d) + (3 / 2 + d) ^ 2 / 2 + (3 / 2 + d) ^ 3 / 6 + (3 / 2 + d) ^ 4 / 24 +
          (3 / 2 + d) ^ 5 / 120 + (3 / 2 + d) ^ 6 / 720 := by
      have hexp_d : 1 + (3 / 2 + d) + (3 / 2 + d) ^ 2 / 2 + (3 / 2 + d) ^ 3 / 6 +
          (3 / 2 + d) ^ 4 / 24 + (3 / 2 + d) ^ 5 / 120 + (3 / 2 + d) ^ 6 / 720 =
          4585 / 1024 + 5711 / 1280 * d + 563 / 256 * d ^ 2 + 67 / 96 * d ^ 3 +
            29 / 192 * d ^ 4 + 1 / 48 * d ^ 5 + 1 / 720 * d ^ 6 := by ring
      rw [hexp_d]
      have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd_nn 3
      have hd4 : 0 ≤ d ^ 4 := pow_nonneg hd_nn 4
      have hd5 : 0 ≤ d ^ 5 := pow_nonneg hd_nn 5
      have hd6 : 0 ≤ d ^ 6 := pow_nonneg hd_nn 6
      linarith only [hd_nn, sq_nonneg d, hd3, hd4, hd5, hd6]
    have h_mono : 1 + (3 / 2 + d) + (3 / 2 + d) ^ 2 / 2 + (3 / 2 + d) ^ 3 / 6 +
        (3 / 2 + d) ^ 4 / 24 + (3 / 2 + d) ^ 5 / 120 + (3 / 2 + d) ^ 6 / 720 ≤
        1 + 2 * v * z + (2 * v * z) ^ 2 / 2 + (2 * v * z) ^ 3 / 6 + (2 * v * z) ^ 4 / 24 +
          (2 * v * z) ^ 5 / 120 + (2 * v * z) ^ 6 / 720 := by
      have hpow : ∀ k : ℕ, (3 / 2 + d) ^ k ≤ (2 * v * z) ^ k :=
        fun k ↦ pow_le_pow_left₀ (by linarith only [hd_nn]) (by linarith only [hd_le]) k
      linarith only [hpow 1, hpow 2, hpow 3, hpow 4, hpow 5, hpow 6]
    linarith only [h7, hsum_d, h_mono]
  have hm2z : Real.exp (-2 * z) ≤ 1 / 20 := by
    calc Real.exp (-2 * z) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith only [hz])
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ 1 / 20 := by
          rw [inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
          have h := exp_ge_sum7 (by norm_num : (0 : ℝ) ≤ 3 / 2)
          norm_num at h
          have he3 : Real.exp 3 = (Real.exp (3 / 2)) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; norm_num
          rw [he3]
          have hsq := pow_le_pow_left₀ (by norm_num) h 2
          norm_num at hsq; linarith only [hsq]
  have hr_a : r = 3 / 2 + a := by dsimp only [a, v]; ring
  have hv_a : v = 1 / 2 + a := by dsimp only [a]; ring
  have hz_s : z = 3 / 2 + s := by dsimp only [s]; ring
  set Q2 := 1 - 12 / 10 * w + 52 / 100 * w ^ 2
  set w₀ := 3 / 2 * (1 / 2 - a)
  have hw_ok : w₀ ≤ w := by
    have h1 : u * (3 / 2) ≤ u * z := mul_le_mul_of_nonneg_left hz hu0.le
    have hu_eq : u = 1 / 2 - a := by dsimp only [a, u, v]; ring
    dsimp only [w, w₀]; linarith only [h1, hu_eq]
  have hQ2_lin : Q2 ≤ 1 - 42 / 100 * w := by
    have h1 : (1 - 42 / 100 * w) - Q2 = 52 / 100 * w * (3 / 2 - w) := by dsimp only [Q2]; ring
    have h2 : 0 ≤ 52 / 100 * w * (3 / 2 - w) := by nlinarith only [hw_pos, hw_le]
    linarith only [h1, h2]
  have hQ2_w₀ : Q2 ≤ 685 / 1000 + 63 / 100 * a := by
    have h1 : 1 - 42 / 100 * w ≤ 1 - 42 / 100 * w₀ := by linarith only [hw_ok]
    have h2 : 1 - 42 / 100 * w₀ = 685 / 1000 + 63 / 100 * a := by dsimp only [w₀]; ring
    linarith only [hQ2_lin, h1, h2]
  have hC0_coeff :
      3 * r * Q2 - (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hQ2_w₀ (by linarith only [hr0] : 0 ≤ 3 * r)
    rw [hr_a] at hmul ⊢
    have hid : 3 * (3 / 2 + a) * (685 / 1000 + 63 / 100 * a) -
        (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2) =
        -111 / 80 - 849 / 100 * a - 891 / 50 * a ^ 2 := by ring
    linarith only [hmul, hid, ha0, sq_nonneg a]
  have hC1_coeff : 2 * r * Q2 - 446 / 100 - 219 / 100 * (6 * a) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hQ2_w₀ (by linarith only [hr0] : 0 ≤ 2 * r)
    rw [hr_a] at hmul ⊢
    have hid : 2 * (3 / 2 + a) * (685 / 1000 + 63 / 100 * a) - 446 / 100 -
        219 / 100 * (6 * a) = -481 / 200 - 247 / 25 * a + 63 / 50 * a ^ 2 := by ring
    have ha2 : a ^ 2 ≤ (1 / 2) * a := by nlinarith only [ha0, ha_ub]
    linarith only [hmul, hid, ha0, ha2]
  set ezPoly := 447 / 100 + 446 / 100 * d + 219 / 100 * d ^ 2
  set c2Poly := 2 * r * z * Q2 - ezPoly
  have hc2_ub : 2 * r * Real.exp (-w) * (1 - Real.exp (-w)) - u * Real.exp (2 * v * z) ≤
      u * c2Poly := by
    have h1 := mul_le_mul_of_nonneg_left hew_prod (by linarith only [hr0] : 0 ≤ 2 * r)
    have h2 : 2 * r * (w * Q2) = u * (2 * r * z * Q2) := by dsimp only [w, Q2]; ring
    have h3 := mul_le_mul_of_nonneg_left hez_lb hu0.le
    dsimp only [Q2] at h1; dsimp only [c2Poly, Q2]; linarith only [h1, h2, h3]
  have hc2_neg : c2Poly ≤ 0 := by
    have hdec : c2Poly =
        (3 * r * Q2 - (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2)) +
        (2 * r * Q2 - 446 / 100 - 219 / 100 * (6 * a)) * s - 219 / 100 * s ^ 2 := by
      dsimp only [c2Poly, ezPoly, d]; rw [hz_s]; ring
    rw [hdec]
    have h1 : (2 * r * Q2 - 446 / 100 - 219 / 100 * (6 * a)) * s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC1_coeff hs0
    have h2 : 0 ≤ 219 / 100 * s ^ 2 := mul_nonneg (by norm_num) (sq_nonneg s)
    linarith only [hC0_coeff, h1, h2]
  set m := max (1 / 2 : ℝ)
    (1 - 7 / 10 * v + (69314 / 100000) ^ 2 * v ^ 2 / 2 - (7 / 10) ^ 3 * v ^ 3 / 6)
  have h_twov_step : (2 : ℝ) ^ (-v) *
      (2 * r * Real.exp (-w) * (1 - Real.exp (-w)) - u * Real.exp (2 * v * z)) ≤
      u * (m * c2Poly) := by
    have h_a : (2 : ℝ) ^ (-v) *
        (2 * r * Real.exp (-w) * (1 - Real.exp (-w)) - u * Real.exp (2 * v * z)) ≤
        (2 : ℝ) ^ (-v) * (u * c2Poly) :=
      mul_le_mul_of_nonneg_left hc2_ub (Real.rpow_pos_of_pos zero_lt_two _).le
    have h_b : (2 : ℝ) ^ (-v) * (u * c2Poly) ≤ m * (u * c2Poly) :=
      mul_le_mul_of_nonpos_right h2v_lb (mul_nonpos_of_nonneg_of_nonpos hu0.le hc2_neg)
    linarith only [h_a, h_b]
  have h_pos_step : (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-w)) -
      u * r * Real.exp (-w) ≤
      u * ((2 + r) * (1 / 20) + r ^ 2 * (z * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2)) -
        r * (1 - w + w ^ 2 / 2 - w ^ 3 / 6)) := by
    have h1 : (4 - r ^ 2) * Real.exp (-2 * z) ≤ u * (2 + r) * (1 / 20) := by
      have : 4 - r ^ 2 = u * (2 + r) := by dsimp only [u]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hm2z (by nlinarith only [hu0, hr0])
    have h2 : r ^ 2 * (1 - Real.exp (-w)) ≤
        u * (r ^ 2 * (z * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2))) := by
      have hmul := mul_le_mul_of_nonneg_left h1mw_ub (sq_nonneg r)
      have heq : r ^ 2 * (w * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2)) =
          u * (r ^ 2 * (z * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2))) := by
        dsimp only [w]; ring
      linarith only [hmul, heq]
    have h3 : u * r * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) ≤ u * r * Real.exp (-w) :=
      mul_le_mul_of_nonneg_left hew_lb (mul_nonneg hu0.le hr0.le)
    linarith only [h1, h2, h3]
  have h_main_div_u : (2 + r) * (1 / 20) + r ^ 2 * (z * (1 - 48 / 100 * w + 115 / 1000 * w ^ 2))
      - r * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) + m * c2Poly ≤ 0 := by
    set Q1 := 1 - 48 / 100 * w + 115 / 1000 * w ^ 2
    have hdecomp : (2 + r) * (1 / 20) + r ^ 2 * (z * Q1) - r * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) +
        m * c2Poly =
        ((2 + r) * (1 / 20) + 3 / 2 * r ^ 2 * Q1 - r * (1 - w + w ^ 2 / 2 - w ^ 3 / 6) +
          m * (3 * r * Q2 - (447 / 100 + 446 / 100 * (3 * a) + 219 / 100 * (3 * a) ^ 2))) +
        (r ^ 2 * Q1 + m * (2 * r * Q2 - 446 / 100 - 219 / 100 * (6 * a))) * s -
        219 / 100 * m * s ^ 2 := by
      dsimp only [c2Poly, ezPoly, d]; rw [hz_s]; ring
    rw [hdecomp]
    dsimp only [Q1, Q2, w₀] at hw_ok hC0_coeff hC1_coeff ⊢
    rw [hr_a] at hC0_coeff hC1_coeff ⊢
    rcases le_or_gt a (2 / 5) with ha_le | ha_hi
    · set mp := 1 - 7 / 10 * v + (69314 / 100000) ^ 2 * v ^ 2 / 2 - (7 / 10) ^ 3 * v ^ 3 / 6
      have hm_lin : 695 / 1000 - 9 / 20 * a ≤ mp := by
        dsimp only [mp]; rw [hv_a]; exact cfil_hi_le_mp_bound ha_le
      have hm_ge : 695 / 1000 - 9 / 20 * a ≤ m := hm_lin.trans (le_max_right _ _)
      have hm_nn : 0 ≤ m := le_trans (by norm_num) (le_max_left _ _)
      exact cfil_hi_le_case_a_le ha0 ha_le hw_ok hw_le hs0 hm_ge hm_nn hC0_coeff hC1_coeff
    · have hm_ge : 1 / 2 ≤ m := le_max_left _ _
      exact cfil_hi_le_case_a_hi ha_hi ha_ub hw_pos hw_ok hw_le hs0 hm_ge hC0_coeff hC1_coeff
  have hu_neg := mul_nonpos_of_nonneg_of_nonpos hu0.le h_main_div_u
  rw [deriv_sub_mul_cfilHtilde_eq_hi_decomp]
  refine (cfil_hi_gt_half_step1 hr1 hr2 hz).trans ?_
  have heq1 : -(2 - r) * z = -w := by dsimp only [w, u]; ring
  have heq2 : 2 * (r - 1) * z = 2 * v * z := rfl
  have heq3 : (2 : ℝ) ^ (-(r - 1)) = (2 : ℝ) ^ (-v) := rfl
  rw [heq1, heq2, heq3, show 2 - r = u from rfl]
  linarith only [h_pos_step, h_twov_step, hu_neg]

private lemma deriv_sub_mul_cfilHtilde_nonpos_Ici_hi_gt {r z : ℝ} (hr_hi : 3 / 2 < r)
    (hr2 : r < 2) (hz : 3 / 2 ≤ z) (hw_gt : 3 / 2 < (2 - r) * z) :
    deriv (cfilHtilde r) z - r * cfilHtilde r z ≤ 0 := by
  have hr1 : 1 < r := by linarith only [hr_hi]
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hu0 : 0 < 2 - r := sub_pos.mpr hr2
  have hv0 : 0 < r - 1 := sub_pos.mpr hr1
  set u := 2 - r
  set v := r - 1
  have hv1 : v < 1 := by dsimp only [v]; linarith only [hr2]
  have hv_half : 1 / 2 < v := by dsimp only [v]; linarith only [hr_hi]
  have hu_half : u < 1 / 2 := by dsimp only [u]; linarith only [hr_hi]
  set w := u * z
  have hz_gt3 : 3 < z := by nlinarith only [hu0, hu_half, hw_gt]
  have hm2z : Real.exp (-2 * z) ≤ 1 / 400 := by
    calc Real.exp (-2 * z) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith only [hz_gt3])
      _ = (Real.exp 6)⁻¹ := Real.exp_neg 6
      _ ≤ 1 / 400 := by
          rw [inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
          have h := exp_ge_sum7 (by norm_num : (0 : ℝ) ≤ 3 / 2); norm_num at h
          have he6 : Real.exp 6 = (Real.exp (3 / 2)) ^ 4 := by
            rw [show (6 : ℝ) = (3 / 2 + 3 / 2) + (3 / 2 + 3 / 2) by ring, Real.exp_add,
              Real.exp_add]; ring
          rw [he6]
          have h4 := pow_le_pow_left₀ (by norm_num) h 4
          norm_num at h4; linarith only [h4]
  have h1mw_le1 : 1 - Real.exp (-w) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hew_q : Real.exp (-w) * (1 - Real.exp (-w)) ≤ 1 / 4 := by
    nlinarith only [sq_nonneg (Real.exp (-w) - 1 / 2)]
  set y := 3 * v / u
  have hy_ge3 : 3 ≤ y := by
    dsimp only [y]; rw [le_div_iff₀ hu0]; nlinarith only [hv_half, hu_half]
  have hy_lt : y < 2 * v * z := by
    dsimp only [y]; rw [div_lt_iff₀ hu0]; nlinarith only [hw_gt, hv0]
  have he2vz : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp (2 * v * z) := by
    have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ y by linarith only [hy_ge3]) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    norm_num at h1
    exact (by linarith only [h1] : _ ≤ Real.exp y).trans (Real.exp_le_exp.mpr hy_lt.le)
  have hc2_lb : 2 * r * Real.exp (-w) * (1 - Real.exp (-w)) - u * Real.exp (2 * v * z) ≤
      r / 2 - u * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) := by
    have h1 := mul_le_mul_of_nonneg_left hew_q (by linarith only [hr0])
    have h2 := mul_le_mul_of_nonneg_left he2vz hu0.le
    linarith only [h1, h2]
  have hc2_neg : r / 2 - u * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) ≤ 0 := by
    rw [← mul_le_mul_iff_of_pos_left (pow_pos hu0 3)]
    have hmul_eq : u ^ 3 * (r / 2 - u * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24)) =
        u ^ 3 * r / 2 - u ^ 4 - 3 * v * u ^ 3 - 9 / 2 * v ^ 2 * u ^ 2 -
          9 / 2 * v ^ 3 * u - 27 / 8 * v ^ 4 := by
      dsimp only [y]; field_simp [hu0.ne']; ring
    rw [hmul_eq, mul_zero]
    have hr_u : r = 2 - u := by dsimp only [u]; ring
    have hv_u : v = 1 - u := by dsimp only [u, v]; ring
    rw [hr_u, hv_u]
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu0, hu_half]
    have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith only [hu0, hu_half, hu2]
    nlinarith only [hu0, hu_half, hu2, hu3, sq_nonneg (1 - u)]
  have h2v_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-v) := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-v) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hv1])
  have h_term2 : (2 : ℝ) ^ (-v) *
      (2 * r * Real.exp (-w) * (1 - Real.exp (-w)) - u * Real.exp (2 * v * z)) ≤
      (1 / 2 : ℝ) * (r / 2 - u * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24)) :=
    (mul_le_mul_of_nonneg_left hc2_lb (Real.rpow_pos_of_pos zero_lt_two _).le).trans
      (mul_le_mul_of_nonpos_right h2v_half hc2_neg)
  have h_term1 : (4 - r ^ 2) * Real.exp (-2 * z) + r ^ 2 * (1 - Real.exp (-w)) -
      u * r * Real.exp (-w) ≤ u * (2 + r) * (1 / 400) + r ^ 2 := by
    have h1 : (4 - r ^ 2) * Real.exp (-2 * z) ≤ u * (2 + r) * (1 / 400) := by
      have : 4 - r ^ 2 = u * (2 + r) := by dsimp only [u]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hm2z (by nlinarith only [hu0, hr0])
    have h2 : r ^ 2 * (1 - Real.exp (-w)) ≤ r ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1mw_le1 (sq_nonneg r)
    have h3 : 0 ≤ u * r * Real.exp (-w) := by positivity
    linarith only [h1, h2, h3]
  have h_final_2b : u * (2 + r) * (1 / 400) + r ^ 2 +
      (1 / 2 : ℝ) * (r / 2 - u * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24)) ≤ 0 := by
    rw [← mul_le_mul_iff_of_pos_left (pow_pos hu0 3)]
    have hmul_eq : u ^ 3 * (u * (2 + r) * (1 / 400) + r ^ 2 +
        (1 / 2 : ℝ) * (r / 2 - u * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24))) =
        u ^ 4 * (2 + r) * (1 / 400) + u ^ 3 * r ^ 2 + u ^ 3 * r / 4 -
          (1 / 2 : ℝ) * (u ^ 4 + 3 * v * u ^ 3 + 9 / 2 * v ^ 2 * u ^ 2 +
            9 / 2 * v ^ 3 * u + 27 / 8 * v ^ 4) := by
      dsimp only [y]; field_simp [hu0.ne']; ring
    rw [hmul_eq, mul_zero]
    have hr_u : r = 2 - u := by dsimp only [u]; ring
    have hv_u : v = 1 - u := by dsimp only [u, v]; ring
    rw [hr_u, hv_u]
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu0, hu_half]
    have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith only [hu0, hu_half, hu2]
    have hu4 : u ^ 4 ≤ 1 / 16 := by nlinarith only [hu2]
    nlinarith only [hu0, hu_half, hu2, hu3, hu4, sq_nonneg (1 - u)]
  rw [deriv_sub_mul_cfilHtilde_eq_hi_decomp]
  refine (cfil_hi_gt_half_step1 hr1 hr2 hz).trans ?_
  have heq1 : -(2 - r) * z = -w := by dsimp only [w, u]; ring
  have heq2 : 2 * (r - 1) * z = 2 * v * z := rfl
  have heq3 : (2 : ℝ) ^ (-(r - 1)) = (2 : ℝ) ^ (-v) := rfl
  rw [heq1, heq2, heq3, show 2 - r = u from rfl]
  linarith only [h_term1, h_term2, h_final_2b]

private lemma deriv_sub_mul_cfilHtilde_nonpos_Ici {r z : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (hz : 3 / 2 ≤ z) : deriv (cfilHtilde r) z - r * cfilHtilde r z ≤ 0 := by
  rcases le_or_gt r (3 / 2) with hr_lo | hr_hi
  · exact deriv_sub_mul_cfilHtilde_nonpos_Ici_lo hr1 hr_lo hz
  · rcases le_or_gt ((2 - r) * z) (3 / 2) with hw_le | hw_gt
    · exact deriv_sub_mul_cfilHtilde_nonpos_Ici_hi_le hr_hi hr2 hz hw_le
    · exact deriv_sub_mul_cfilHtilde_nonpos_Ici_hi_gt hr_hi hr2 hz hw_gt

private lemma cfilPhi_le_zero_of_nonneg {r t : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (ht : 0 ≤ t) :
    cfilPhi r t ≤ 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have h2r : 0 < 2 - r := sub_pos.mpr hr2
  set g : ℝ → ℝ := fun s ↦ Real.exp (-r * s) * cfilHtilde r s
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (Real.exp (-r * s) * (deriv (cfilHtilde r) s - r * cfilHtilde r s)) s :=
    fun s ↦ by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-r * x)) (-r * Real.exp (-r * s)) s := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (-r * s)).comp s ((hasDerivAt_id s).const_mul (-r))
      have hH := hasDerivAt_cfilHtilde r s
      have hm := hexp.mul hH
      rw [hH.deriv]
      convert hm using 1; ring
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg_deriv s).continuousAt
  have hg_anti : AntitoneOn g (Set.Ici (3 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (3 / 2)) hg_cont.continuousOn
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hg_deriv s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (deriv_sub_mul_cfilHtilde_nonpos_Ici hr1 hr2 hs.le)
  set u := 2 - r with hu_def
  have hu0 : 0 < u := h2r
  have hu1 : u < 1 := by linarith only [hu_def, hr1]
  set T := 16 / (1 - u)
  have hT_gt16 : 16 < T := by
    have : 0 < 1 - u := sub_pos.mpr hu1
    rw [lt_div_iff₀ this]; linarith only [hu0]
  have hHT : cfilHtilde r T ≤ 0 := by
    have hcr_lb : (2 : ℝ) ^ (-r) * Real.exp (r * T) ≤ (Real.cosh T) ^ r := by
      have h1 : (1 / 2 : ℝ) * Real.exp T ≤ Real.cosh T := by
        rw [Real.cosh_eq]; linarith only [Real.exp_pos (-T)]
      have h2 := Real.rpow_le_rpow (by positivity) h1 hr0.le
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos T).le,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, ← Real.exp_mul, mul_comm T r] at h2
      exact h2
    have h1mu_nn : 0 ≤ 1 - Real.exp (-u * T) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hu0, hT_gt16]))
    have h2u_lb : 1 - (7 / 10) * (1 - u) ≤ (2 : ℝ) ^ (1 - r) := by
      have h := Real.add_one_le_exp ((u - 1) * Real.log 2)
      rw [Real.rpow_def_of_pos zero_lt_two, show 1 - r = u - 1 by linarith only [hu_def],
        mul_comm (Real.log 2)]
      nlinarith only [h, log_two_bounds.2, hu1]
    have hdom : u ≤ (2 : ℝ) ^ (1 - r) * (1 - Real.exp (-u * T)) := by
      rcases le_or_gt u (1 / 2) with hu_le | hu_gt
      · have huT : 16 * u ≤ u * T := by nlinarith only [hu0, hT_gt16]
        rcases le_or_gt u (1 / 16) with ha | hb
        · have hexp : Real.exp (-u * T) ≤ 1 - 16 * u + 128 * u ^ 2 := by
            have h := exp_neg_le_poly2 (show 0 ≤ 16 * u by positivity)
            rw [show -(16 * u) = -16 * u by ring] at h
            have h' : 1 - 16 * u + (16 * u) ^ 2 / 2 = 1 - 16 * u + 128 * u ^ 2 := by ring
            exact (Real.exp_le_exp.mpr (by linarith only [huT])).trans (h'.symm ▸ h)
          have h2half : 1 / 2 ≤ (2 : ℝ) ^ (1 - r) := by
            calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ (1 - r) := Real.rpow_le_rpow_of_exponent_le one_le_two
                  (by linarith only [hr2])
          nlinarith only [hu0, ha, hexp, h2half, h1mu_nn]
        · rcases le_or_gt u (3 / 16) with hu_mid | hu_hi
          · have hexp : Real.exp (-u * T) ≤ 1 / 2 := by
              calc Real.exp (-u * T) ≤ Real.exp (-1) :=
                    Real.exp_le_exp.mpr (by linarith only [huT, hb])
                _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
                _ ≤ 1 / 2 := by
                    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
                    linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h1m : 1 / 2 ≤ 1 - Real.exp (-u * T) := by linarith only [hexp]
            have hmul := mul_le_mul h2u_lb h1m (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _).le
            linarith only [hu_mid, hmul]
          · have hexp : Real.exp (-u * T) ≤ 1 / 20 := by
              calc Real.exp (-u * T) ≤ Real.exp (-3) :=
                    Real.exp_le_exp.mpr (by linarith only [huT, hu_hi])
                _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
                _ ≤ 1 / 20 := by
                    rw [inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
                    have h := exp_ge_sum7 zero_le_one
                    norm_num at h
                    have h0 : (163 / 60 : ℝ) ≤ Real.exp 1 := by linarith only [h]
                    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
                      rw [show (3 : ℝ) = (1 + 1) + 1 by ring, Real.exp_add, Real.exp_add]; ring
                    rw [he3]
                    have h1 : (163 / 60 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
                      pow_le_pow_left₀ (by norm_num) h0 3
                    linarith only [h1]
            have h1m : 19 / 20 ≤ 1 - Real.exp (-u * T) := by linarith only [hexp]
            have hmul := mul_le_mul h2u_lb h1m (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _).le
            linarith only [hu_le, hmul]
      · set δ := 1 - u
        have hδ0 : 0 < δ := sub_pos.mpr hu1
        have huT : 8 / δ ≤ u * T := by
          dsimp only [T, δ]
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith only [hu_gt]) hδ0.le
        have hexp : Real.exp (-u * T) ≤ δ / 32 := by
          calc Real.exp (-u * T) ≤ Real.exp (-(8 / δ)) :=
                Real.exp_le_exp.mpr (by linarith only [huT])
            _ = (Real.exp (8 / δ))⁻¹ := Real.exp_neg (8 / δ)
            _ ≤ δ / 32 := by
                rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
                have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 8 / δ by positivity) 3
                simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
                norm_num at h
                have hsq : 32 / δ ≤ (8 / δ) ^ 2 / 2 := by
                  rw [div_pow, div_div, div_le_div_iff₀ hδ0 (by positivity)]
                  nlinarith only [hδ0, show δ ≤ 1 / 2 by linarith only [hu_gt]]
                linarith only [h, hsq, show (0 : ℝ) ≤ 8 / δ by positivity]
        have h1m : 1 - δ / 32 ≤ 1 - Real.exp (-u * T) := by linarith only [hexp]
        have hmul := mul_le_mul h2u_lb h1m
          (by linarith only [hδ0, show δ ≤ 1 / 2 by linarith only [hu_gt]])
          (Real.rpow_pos_of_pos zero_lt_two _).le
        nlinarith only [hδ0, show δ ≤ 1 / 2 by linarith only [hu_gt], hmul]
    have h2r_eq : (2 : ℝ) ^ (1 - r) = 2 * (2 : ℝ) ^ (-r) := by
      rw [show (1 : ℝ) - r = 1 + -r by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [cfilHtilde_def]
    have hprod : 2 * ((2 : ℝ) ^ (-r) * Real.exp (r * T)) * (1 - Real.exp (-u * T)) ≤
        (r + 2 * (Real.cosh T) ^ r) * (1 - Real.exp (-u * T)) := by
      have : 2 * ((2 : ℝ) ^ (-r) * Real.exp (r * T)) ≤ r + 2 * (Real.cosh T) ^ r := by
        linarith only [hr0, hcr_lb]
      gcongr
    have hdom' : u * Real.exp (r * T) ≤ 2 * ((2 : ℝ) ^ (-r) * Real.exp (r * T)) *
        (1 - Real.exp (-u * T)) := by
      rw [h2r_eq] at hdom
      calc u * Real.exp (r * T) ≤ (2 * (2 : ℝ) ^ (-r) * (1 - Real.exp (-u * T))) * Real.exp (r * T)
          := by gcongr
        _ = _ := by ring
    have he2 : 0 < u * Real.exp (-2 * T) := by positivity
    linarith only [hprod, hdom', he2]
  have hg_mid : 0 ≤ g (3 / 2) := mul_nonneg (Real.exp_pos _).le
    (cfilHtilde_nonneg_of_Icc_mid hr1 hr2 (by norm_num) le_rfl)
  have hg_T : g T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hHT
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc' (by linarith only [hT_gt16] : (3 / 2 : ℝ) ≤ T)
      hg_cont.continuousOn ⟨hg_T, hg_mid⟩
  have ht₀_pos : 0 < t₀ := by linarith only [ht₀_mem.1]
  rcases le_or_gt t t₀ with ht_le | ht_gt
  · have hanti : AntitoneOn (cfilPhi r) (Set.Icc 0 t₀) := by
      refine cfilPhi_antitoneOn_of_Htilde_nonneg hr0 fun z hz ↦ ?_
      rcases le_or_gt z (1 / 2) with h1 | h2
      · exact (cfilHtilde_pos_of_Ioc_half hr1 hr2 hz.1 h1).le
      · rcases le_or_gt z (3 / 2) with h3 | h4
        · exact cfilHtilde_nonneg_of_Icc_mid hr1 hr2 h2.le h3
        · have hg_z : 0 ≤ g z :=
            ht₀_eq.symm.trans_le (hg_anti h4.le ht₀_mem.1 hz.2.le)
          exact nonneg_of_mul_nonneg_right hg_z (Real.exp_pos _)
    exact (hanti ⟨le_rfl, ht₀_pos.le⟩ ⟨ht, ht_le⟩ ht).trans (cfilPhi_zero r).le
  · by_contra! hlt
    set ε : ℝ := cfilPhi r t / 2 with hε_def
    have hε : 0 < ε := by linarith only [hε_def, hlt]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (cfilPhi_tendsto_zero hr0) ε hε
    set x : ℝ := max t N
    have hxt : t ≤ x := le_max_left t N
    have hxN : N ≤ x := le_max_right t N
    have hx_dist : |cfilPhi r x| < ε := by simpa [Real.dist_eq, sub_zero] using hN x hxN
    have hmono : MonotoneOn (cfilPhi r) (Set.Icc t₀ x) := by
      refine cfilPhi_monotoneOn_of_Htilde_nonpos hr0 fun z hz ↦ ?_
      have hg_z : g z ≤ 0 :=
        ht₀_eq ▸ hg_anti ht₀_mem.1 (ht₀_mem.1.trans hz.1.le) hz.1.le
      exact nonpos_of_mul_nonpos_right hg_z (Real.exp_pos _)
    have hx_le : cfilPhi r t ≤ cfilPhi r x :=
      hmono ⟨ht_gt.le, hxt⟩ ⟨ht_gt.le.trans hxt, le_rfl⟩ hxt
    have hx_lt : cfilPhi r x < ε := (abs_lt.mp hx_dist).2
    linarith only [hε_def, hlt, hx_le, hx_lt]

private lemma cfil_unit_ineq_of_lt_two {p u : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((1 + u ^ (2 * p)) ^ (2 / p) + 2 ^ (2 / p) * u ^ 2) ^ (p - 1) *
      (1 + u ^ (2 * p)) ^ (-(p - 2) / p) * (1 + u ^ 2) ^ (-p) ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  rcases eq_or_lt_of_le hp2 with rfl | hplt2
  · rw [div_self two_ne_zero, show -((2 : ℝ) - 2) / 2 = 0 by norm_num, Real.rpow_one,
      Real.rpow_one, Real.rpow_zero, mul_one, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.rpow_neg h1u2.le, Real.rpow_two, mul_inv_le_iff₀ (pow_pos h1u2 2), one_mul]
    nlinarith only [sq_nonneg (u ^ 2 - 1)]
  set r := 2 / p
  have hr1 : 1 < r := (one_lt_div hp0).mpr hplt2
  have hr2 : r < 2 := by rw [div_lt_iff₀ hp0]; linarith only [hp1]
  set t := -Real.log u
  have ht0 : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1)
  have hphi := cfilPhi_le_zero_of_nonneg hr1 hr2 (mul_nonneg hp0.le ht0)
  have hlog_lhs := log_cfil_unit_eq_cfilPhi hp0 hu0
  rw [← Real.log_nonpos_iff (by positivity), hlog_lhs]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hphi

/-- Carlen–Frank–Ivanisvili–Lieb inequality (Equation (6.1)) for $p \in (1, 2]$. -/
theorem carlen_frank_ivanisvili_lieb_le_two {p α : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (1 + ((2 * α ^ (p / 2) * (1 - α) ^ (p / 2)) / (α ^ p + (1 - α) ^ p)) ^ (2 / p)) ^
      (p - 1) * (α ^ p + (1 - α) ^ p) ≤ 1 := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [cfil_rhs_zero hp1]
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [cfil_rhs_one hp1]
  obtain ⟨u, hu0, hu1, heq⟩ := cfil_interior_reduce hp1 ⟨hα0, hα1⟩
  rw [heq]; exact cfil_unit_ineq_of_lt_two hp1 hp2 hu0 hu1

/-! ### 2. Binomial Inequalities for Generalized Trigonometric Functions (Theorem 6.1,
    Corollary 6.3) -/

private lemma cfil_pair_reduce {p s c : ℝ} (hp : 1 < p) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hpyth : s ^ p + c ^ p = 1) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, 0 < s + c ∧
      (1 + ((2 * α ^ (p / 2) * (1 - α) ^ (p / 2)) / (α ^ p + (1 - α) ^ p)) ^ (2 / p)) ^
        (p - 1) * (α ^ p + (1 - α) ^ p) =
      (1 + 2 ^ (2 / p) * (s * c)) ^ (p - 1) * (s + c) ^ (-p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsc_pos : 0 < s + c := by
    by_contra! hle
    have hs0 : s = 0 := by linarith only [hs, hc, hle]
    have hc0 : c = 0 := by linarith only [hs, hc, hle]
    rw [hs0, hc0, Real.zero_rpow hp0.ne', add_zero] at hpyth; norm_num at hpyth
  set α := s / (s + c)
  refine ⟨α, ⟨div_nonneg hs hsc_pos.le, (div_le_one hsc_pos).mpr (by linarith only [hc])⟩,
      hsc_pos, ?_⟩
  have h1α : 1 - α = c / (s + c) := by dsimp only [α]; field_simp [hsc_pos.ne']; ring
  have hsum_α : α ^ p + (1 - α) ^ p = (s + c) ^ (-p) := by
    rw [show α = s / (s + c) from rfl, h1α, Real.div_rpow hs hsc_pos.le,
      Real.div_rpow hc hsc_pos.le, ← add_div, hpyth, one_div, ← Real.rpow_neg hsc_pos.le]
  have hmid_α : (2 * α ^ (p / 2) * (1 - α) ^ (p / 2)) / (α ^ p + (1 - α) ^ p) =
      2 * (s * c) ^ (p / 2) := by
    rw [hsum_α, show α = s / (s + c) from rfl, h1α, Real.div_rpow hs hsc_pos.le,
      Real.div_rpow hc hsc_pos.le, Real.mul_rpow hs hc]
    have hsp : ((s + c) ^ (p / 2)) * ((s + c) ^ (p / 2)) = (s + c) ^ p := by
      rw [← Real.rpow_add hsc_pos]; congr 1; ring
    have hneg : (s + c) ^ p * (s + c) ^ (-p) = 1 := by
      rw [← Real.rpow_add hsc_pos, add_neg_cancel, Real.rpow_zero]
    field_simp [(Real.rpow_pos_of_pos hsc_pos _).ne']
    calc s ^ (p / 2) * c ^ (p / 2) =
          s ^ (p / 2) * c ^ (p / 2) * ((s + c) ^ p * (s + c) ^ (-p)) := by rw [hneg, mul_one]
      _ = s ^ (p / 2) * c ^ (p / 2) *
            (((s + c) ^ (p / 2) * (s + c) ^ (p / 2)) * (s + c) ^ (-p)) := by rw [hsp]
      _ = _ := by ring
  rw [hmid_α, hsum_α, Real.mul_rpow zero_le_two (Real.rpow_nonneg (mul_nonneg hs hc) _),
    ← Real.rpow_mul (mul_nonneg hs hc), show p / 2 * (2 / p) = 1 by field_simp [hp0.ne'],
    Real.rpow_one, ← mul_assoc]

private lemma cfil_pair_ge_two {p s c : ℝ} (hp : 2 ≤ p) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hpyth : s ^ p + c ^ p = 1) : (s + c) ^ conjExp p ≤ 1 + 2 ^ (2 / p) * s * c := by
  have hp1 : 1 < p := by linarith only [hp]
  obtain ⟨α, hα, hsc_pos, heq⟩ := cfil_pair_reduce hp1 hs hc hpyth
  have hcfil := carlen_frank_ivanisvili_lieb_ge_two hp hα
  rw [heq] at hcfil
  have hm := mul_le_mul_of_nonneg_right hcfil (Real.rpow_nonneg hsc_pos.le p)
  rw [one_mul, mul_assoc, ← Real.rpow_add hsc_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hm
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hsc_pos.le p) hm
    (one_div_nonneg.mpr (sub_nonneg.mpr hp1.le))
  rw [← Real.rpow_mul hsc_pos.le, mul_one_div, ← conjExp_def,
    ← Real.rpow_mul (by positivity), mul_one_div, div_self (sub_ne_zero.mpr hp1.ne'),
    Real.rpow_one, ← mul_assoc] at hr
  exact hr

private lemma cfil_pair_le_two {p s c : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hpyth : s ^ p + c ^ p = 1) : 1 + 2 ^ (2 / p) * s * c ≤ (s + c) ^ conjExp p := by
  obtain ⟨α, hα, hsc_pos, heq⟩ := cfil_pair_reduce hp1 hs hc hpyth
  have hcfil := carlen_frank_ivanisvili_lieb_le_two hp1 hp2 hα
  rw [heq] at hcfil
  have hm := mul_le_mul_of_nonneg_right hcfil (Real.rpow_nonneg hsc_pos.le p)
  rw [one_mul, mul_assoc, ← Real.rpow_add hsc_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hm
  have hr := Real.rpow_le_rpow (by positivity) hm (one_div_nonneg.mpr (sub_nonneg.mpr hp1.le))
  rw [← Real.rpow_mul hsc_pos.le, mul_one_div, ← conjExp_def,
    ← Real.rpow_mul (by positivity), mul_one_div, div_self (sub_ne_zero.mpr hp1.ne'),
    Real.rpow_one, ← mul_assoc] at hr
  exact hr

private lemma sinP_cosP_props {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Icc 0 (Real.piP p / 2)) :
    0 ≤ Real.sinP p x ∧ 0 ≤ Real.cosP p x ∧ (Real.sinP p x) ^ p + (Real.cosP p x) ^ p = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs_nn : 0 ≤ Real.sinP p x := by
    rw [← sinPQ_self_eq_sinP hp]; exact sinPQ_nonneg_of_mem_Icc hp hp0 (piPQ_self_eq_piP hp ▸ hx)
  have hc_nn : 0 ≤ Real.cosP p x := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [Real.cosP_zero hp]; exact zero_le_one
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [Real.cosP_piP_div_two hp]
    rw [← cosPQ_self_eq_cosP hp ⟨hx0, hx1⟩]
    exact (cosPQ_pos_of_mem_Ioo hp hp0 ⟨hx0, piPQ_self_eq_piP hp ▸ hx1⟩).le
  have hpyth := Real.abs_sinP_rpow_add_abs_cosP_rpow hp x
  rw [abs_of_nonneg hs_nn, abs_of_nonneg hc_nn] at hpyth
  exact ⟨hs_nn, hc_nn, hpyth⟩

/-- Theorem 6.1 (Edmunds and Lang 2023) for $p \ge 2$:
$(\sin_p x + \cos_p x)^{p^*} \le 1 + 2^{2/p} \sin_p x \cos_p x$ on $[0, \pi_p / 2]$. -/
theorem edmunds_lang_ge_two {p x : ℝ} (hp : 2 ≤ p) (hx : x ∈ Set.Icc (0 : ℝ) (Real.piP p / 2)) :
    (Real.sinP p x + Real.cosP p x) ^ conjExp p ≤
      1 + 2 ^ (2 / p) * Real.sinP p x * Real.cosP p x := by
  obtain ⟨hs, hc, hpyth⟩ := sinP_cosP_props (by linarith only [hp]) hx
  simpa [mul_assoc] using cfil_pair_ge_two hp hs hc hpyth

/-- Theorem 6.1 (Edmunds and Lang 2023) for $p \in (1, 2]$:
$(\sin_p x + \cos_p x)^{p^*} \ge 1 + 2^{2/p} \sin_p x \cos_p x$ on $[0, \pi_p / 2]$. -/
theorem edmunds_lang_le_two {p x : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hx : x ∈ Set.Icc (0 : ℝ) (Real.piP p / 2)) :
    1 + 2 ^ (2 / p) * Real.sinP p x * Real.cosP p x ≤
      (Real.sinP p x + Real.cosP p x) ^ conjExp p := by
  obtain ⟨hs, hc, hpyth⟩ := sinP_cosP_props hp1 hx
  simpa [mul_assoc] using cfil_pair_le_two hp1 hp2 hs hc hpyth

private lemma sinPQ_cosPQ_props {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hx : x ∈ Set.Icc 0 (piPQ p q / 2)) :
    0 ≤ sinPQ p q x ∧ 0 ≤ cosPQ p q x ∧ (cosPQ p q x) ^ p + (sinPQ p q x) ^ q = 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hs := sinPQ_nonneg_of_mem_Icc hp hq0 hx
  have hc : 0 ≤ cosPQ p q x := by
    rw [cosPQ_eq_of_mem_Icc hp hq0 hx]; refine Real.rpow_nonneg (sub_nonneg.mpr ?_) _
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [sinPQ_zero hp hq0, Real.zero_rpow hq0.ne']
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [sinPQ_piPQ_div_two hp hq0, Real.one_rpow]
    exact (Real.rpow_lt_rpow hs (sinPQ_lt_one_of_mem_Ioo hp hq0 ⟨hx0, hx1⟩) hq0).le.trans
      (Real.one_rpow q).le
  exact ⟨hs, hc, cosPQ_rpow_add_sinPQ_rpow hp hq0 hx⟩

/-- Corollary 6.3(i) for $p \ge 2$ and $q > 1$:
$(\sin_{p,q}^{q/p} x + \cos_{p,q} x)^{p^*} \le 1 + 2^{2/p} \sin_{p,q}^{q/p} x \cos_{p,q} x$
on $[0, \pi_{p,q} / 2]$. -/
theorem gtf_binomial_ineq_i_ge_two {p q x : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hx : x ∈ Set.Icc (0 : ℝ) (piPQ p q / 2)) :
    ((sinPQ p q x) ^ (q / p) + cosPQ p q x) ^ conjExp p ≤
      1 + 2 ^ (2 / p) * (sinPQ p q x) ^ (q / p) * cosPQ p q x := by
  have hp0 : 0 < p := by linarith only [hp]
  obtain ⟨hs, hc, hpyth⟩ := sinPQ_cosPQ_props (by linarith only [hp]) hq hx
  have hpyth' : ((sinPQ p q x) ^ (q / p)) ^ p + (cosPQ p q x) ^ p = 1 := by
    rw [← Real.rpow_mul hs, div_mul_cancel₀ _ hp0.ne', add_comm]; exact hpyth
  simpa [mul_assoc] using cfil_pair_ge_two hp (Real.rpow_nonneg hs _) hc hpyth'

/-- Corollary 6.3(i) for $p \in (1, 2]$ and $q > 1$:
$(\sin_{p,q}^{q/p} x + \cos_{p,q} x)^{p^*} \ge 1 + 2^{2/p} \sin_{p,q}^{q/p} x \cos_{p,q} x$
on $[0, \pi_{p,q} / 2]$. -/
theorem gtf_binomial_ineq_i_le_two {p q x : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q)
    (hx : x ∈ Set.Icc (0 : ℝ) (piPQ p q / 2)) :
    1 + 2 ^ (2 / p) * (sinPQ p q x) ^ (q / p) * cosPQ p q x ≤
      ((sinPQ p q x) ^ (q / p) + cosPQ p q x) ^ conjExp p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨hs, hc, hpyth⟩ := sinPQ_cosPQ_props hp1 hq hx
  have hpyth' : ((sinPQ p q x) ^ (q / p)) ^ p + (cosPQ p q x) ^ p = 1 := by
    rw [← Real.rpow_mul hs, div_mul_cancel₀ _ hp0.ne', add_comm]; exact hpyth
  simpa [mul_assoc] using cfil_pair_le_two hp1 hp2 (Real.rpow_nonneg hs _) hc hpyth'

/-- Corollary 6.3(ii) for $p > 1$ and $q \ge 2$:
$(\sin_{p,q} x + \cos_{p,q}^{p/q} x)^{q^*} \le 1 + 2^{2/q} \sin_{p,q} x \cos_{p,q}^{p/q} x$
on $[0, \pi_{p,q} / 2]$. -/
theorem gtf_binomial_ineq_ii_ge_two {p q x : ℝ} (hp : 1 < p) (hq : 2 ≤ q)
    (hx : x ∈ Set.Icc (0 : ℝ) (piPQ p q / 2)) :
    (sinPQ p q x + (cosPQ p q x) ^ (p / q)) ^ conjExp q ≤
      1 + 2 ^ (2 / q) * sinPQ p q x * (cosPQ p q x) ^ (p / q) := by
  have hq0 : 0 < q := by linarith only [hq]
  obtain ⟨hs, hc, hpyth⟩ := sinPQ_cosPQ_props hp (by linarith only [hq]) hx
  have hpyth' : (sinPQ p q x) ^ q + ((cosPQ p q x) ^ (p / q)) ^ q = 1 := by
    rw [← Real.rpow_mul hc, div_mul_cancel₀ _ hq0.ne', add_comm]; exact hpyth
  simpa [mul_assoc] using cfil_pair_ge_two hq hs (Real.rpow_nonneg hc _) hpyth'

/-- Corollary 6.3(ii) for $p > 1$ and $q \in (1, 2]$:
$(\sin_{p,q} x + \cos_{p,q}^{p/q} x)^{q^*} \ge 1 + 2^{2/q} \sin_{p,q} x \cos_{p,q}^{p/q} x$
on $[0, \pi_{p,q} / 2]$. -/
theorem gtf_binomial_ineq_ii_le_two {p q x : ℝ} (hp : 1 < p) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hx : x ∈ Set.Icc (0 : ℝ) (piPQ p q / 2)) :
    1 + 2 ^ (2 / q) * sinPQ p q x * (cosPQ p q x) ^ (p / q) ≤
      (sinPQ p q x + (cosPQ p q x) ^ (p / q)) ^ conjExp q := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  obtain ⟨hs, hc, hpyth⟩ := sinPQ_cosPQ_props hp hq1 hx
  have hpyth' : (sinPQ p q x) ^ q + ((cosPQ p q x) ^ (p / q)) ^ q = 1 := by
    rw [← Real.rpow_mul hc, div_mul_cancel₀ _ hq0.ne', add_comm]; exact hpyth
  simpa [mul_assoc] using cfil_pair_le_two hq1 hq2 hs (Real.rpow_nonneg hc _) hpyth'

private lemma snPQR_cnPQR_props {p q r x k : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) (KPQR p q r k)) :
    0 ≤ snPQR p q r x k ∧ 0 ≤ cnPQR p q r x k ∧
      (cnPQR p q r x k) ^ p + (snPQR p q r x k) ^ q = 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  exact ⟨snPQR_nonneg_of_mem_Icc hp hq0 r hk hx, cnPQR_nonneg_of_mem_Icc hp hq0 r hk hx,
    cnPQR_rpow_add_snPQR_rpow hp hq0 r hk hx⟩

/-- Theorem 6.2(i) for $p \ge 2$ and $q, r > 1$, $k \in [0, 1)$:
$(\mathrm{sn}_{p,q,r}^{q/p}(x, k) + \mathrm{cn}_{p,q,r}(x, k))^{p^*} \le
1 + 2^{2/p} \mathrm{sn}_{p,q,r}^{q/p}(x, k) \mathrm{cn}_{p,q,r}(x, k)$
on $[0, K_{p,q,r}(k)]$. -/
theorem gjef_binomial_ineq_i_ge_two {p q r x k : ℝ} (hp : 2 ≤ p) (hq : 1 < q) (_hr : 1 < r)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) (KPQR p q r k)) :
    ((snPQR p q r x k) ^ (q / p) + cnPQR p q r x k) ^ conjExp p ≤
      1 + 2 ^ (2 / p) * (snPQR p q r x k) ^ (q / p) * cnPQR p q r x k := by
  have hp0 : 0 < p := by linarith only [hp]
  obtain ⟨hs, hc, hpyth⟩ := snPQR_cnPQR_props (by linarith only [hp]) hq hk hx
  have hpyth' : ((snPQR p q r x k) ^ (q / p)) ^ p + (cnPQR p q r x k) ^ p = 1 := by
    rw [← Real.rpow_mul hs, div_mul_cancel₀ _ hp0.ne', add_comm]; exact hpyth
  simpa [mul_assoc] using cfil_pair_ge_two hp (Real.rpow_nonneg hs _) hc hpyth'

/-- Theorem 6.2(i) for $p \in (1, 2]$ and $q, r > 1$, $k \in [0, 1)$:
$(\mathrm{sn}_{p,q,r}^{q/p}(x, k) + \mathrm{cn}_{p,q,r}(x, k))^{p^*} \ge
1 + 2^{2/p} \mathrm{sn}_{p,q,r}^{q/p}(x, k) \mathrm{cn}_{p,q,r}(x, k)$
on $[0, K_{p,q,r}(k)]$. -/
theorem gjef_binomial_ineq_i_le_two {p q r x k : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q)
    (_hr : 1 < r) (hk : k ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) (KPQR p q r k)) :
    1 + 2 ^ (2 / p) * (snPQR p q r x k) ^ (q / p) * cnPQR p q r x k ≤
      ((snPQR p q r x k) ^ (q / p) + cnPQR p q r x k) ^ conjExp p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨hs, hc, hpyth⟩ := snPQR_cnPQR_props hp1 hq hk hx
  have hpyth' : ((snPQR p q r x k) ^ (q / p)) ^ p + (cnPQR p q r x k) ^ p = 1 := by
    rw [← Real.rpow_mul hs, div_mul_cancel₀ _ hp0.ne', add_comm]; exact hpyth
  simpa [mul_assoc] using cfil_pair_le_two hp1 hp2 (Real.rpow_nonneg hs _) hc hpyth'

/-- Theorem 6.2(ii) for $p, r > 1$, $q \ge 2$, and $k \in [0, 1)$:
$(\mathrm{sn}_{p,q,r}(x, k) + \mathrm{cn}_{p,q,r}^{p/q}(x, k))^{q^*} \le
1 + 2^{2/q} \mathrm{sn}_{p,q,r}(x, k) \mathrm{cn}_{p,q,r}^{p/q}(x, k)$
on $[0, K_{p,q,r}(k)]$. -/
theorem gjef_binomial_ineq_ii_ge_two {p q r x k : ℝ} (hp : 1 < p) (hq : 2 ≤ q) (_hr : 1 < r)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) (KPQR p q r k)) :
    (snPQR p q r x k + (cnPQR p q r x k) ^ (p / q)) ^ conjExp q ≤
      1 + 2 ^ (2 / q) * snPQR p q r x k * (cnPQR p q r x k) ^ (p / q) := by
  have hq0 : 0 < q := by linarith only [hq]
  obtain ⟨hs, hc, hpyth⟩ := snPQR_cnPQR_props hp (by linarith only [hq]) hk hx
  have hpyth' : (snPQR p q r x k) ^ q + ((cnPQR p q r x k) ^ (p / q)) ^ q = 1 := by
    rw [← Real.rpow_mul hc, div_mul_cancel₀ _ hq0.ne', add_comm]; exact hpyth
  simpa [mul_assoc] using cfil_pair_ge_two hq hs (Real.rpow_nonneg hc _) hpyth'

/-- Theorem 6.2(ii) for $p, r > 1$, $q \in (1, 2]$, and $k \in [0, 1)$:
$(\mathrm{sn}_{p,q,r}(x, k) + \mathrm{cn}_{p,q,r}^{p/q}(x, k))^{q^*} \ge
1 + 2^{2/q} \mathrm{sn}_{p,q,r}(x, k) \mathrm{cn}_{p,q,r}^{p/q}(x, k)$
on $[0, K_{p,q,r}(k)]$. -/
theorem gjef_binomial_ineq_ii_le_two {p q r x k : ℝ} (hp : 1 < p) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (_hr : 1 < r) (hk : k ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) (KPQR p q r k)) :
    1 + 2 ^ (2 / q) * snPQR p q r x k * (cnPQR p q r x k) ^ (p / q) ≤
      (snPQR p q r x k + (cnPQR p q r x k) ^ (p / q)) ^ conjExp q := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  obtain ⟨hs, hc, hpyth⟩ := snPQR_cnPQR_props hp hq1 hk hx
  have hpyth' : (snPQR p q r x k) ^ q + ((cnPQR p q r x k) ^ (p / q)) ^ q = 1 := by
    rw [← Real.rpow_mul hc, div_mul_cancel₀ _ hq0.ne', add_comm]; exact hpyth
  simpa [mul_assoc] using cfil_pair_le_two hq1 hq2 hs (Real.rpow_nonneg hc _) hpyth'


end Papers.arxiv_2510_11443
