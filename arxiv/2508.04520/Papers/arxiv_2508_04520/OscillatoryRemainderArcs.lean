module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/


public import Papers.arxiv_2508_04520.OscillatoryBoundHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Oscillatory-Region Remainder Kernel Estimates (Arcs and Outer/Middle Slits)

Proves the arc, near-`-1`, away-middle, and away-outer segment estimates entering Lemma 10
(`\label{Lem:Cp+u}`) under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 3: Lemma 10 (`\label{Lem:Cp+u}`) Segment Estimates -/

theorem norm_oscRemainderKernel_arcs_le {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    ‖∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ *
        (oscAmplitude α β γ (oscOuterArcParam γ θ) /
          ((oscW γ (oscOuterArcParam γ θ)) ^ (2 * p) *
            (oscW γ (oscOuterArcParam γ θ) - (u : ℂ))))‖ +
      ‖∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ *
        (oscAmplitude α β γ (oscCenterArcParam γ θ) /
          ((oscW γ (oscCenterArcParam γ θ)) ^ (2 * p) *
            (oscW γ (oscCenterArcParam γ θ) - (u : ℂ))))‖ ≤
      Real.pi + 24 * Real.pi * γ ^ (2 * α) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have h_arc (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
      (hw1 : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 < ‖oscW γ (f θ)‖)
      (hw2 : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 < ‖oscW γ (f θ) - (u : ℂ)‖)
      (hbd : ∀ θ ∈ Set.Ioo 0 Real.pi, ‖deriv f θ * oscAmplitude α β γ (f θ)‖ ≤ C) :
      ‖∫ θ in (0 : ℝ)..Real.pi, deriv f θ * (oscAmplitude α β γ (f θ) /
        ((oscW γ (f θ)) ^ (2 * p) * (oscW γ (f θ) - (u : ℂ))))‖ ≤ C * Real.pi := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := C) ?_).trans_eq
      (by simp [abs_of_pos Real.pi_pos])
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ0 hθpi hθm
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθm
    have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨lt_of_le_of_ne hθm.1.le (Ne.symm hθ0), lt_of_le_of_ne hθm.2 hθpi⟩
    have hden : 1 ≤ ‖(oscW γ (f θ)) ^ (2 * p) * (oscW γ (f θ) - (u : ℂ))‖ := by
      rw [norm_mul, norm_pow]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hw1 θ hθ).le) (hw2 θ hθ).le
    rw [← mul_div_assoc, norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) hC ((hbd θ hθ).trans (le_mul_of_one_le_right hC hden))
  have h1 := h_arc (oscOuterArcParam γ) 1 zero_le_one
    (fun _ hθ ↦ one_lt_norm_oscW_oscOuterArcParam hγ0 hγπ hθ)
    (fun _ hθ ↦ one_lt_norm_oscW_sub_oscOuterArcParam hγ0 hγπ hθ u) fun θ _ ↦ by
      have hder : ‖deriv (oscOuterArcParam γ) θ‖ = 4 * Real.exp 1 := by
        rw [deriv_oscOuterArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [norm_mul, hder, norm_oscAmplitude, norm_oscOuterArcParam_sub_cos, norm_sub_rev 1]
      have hprod := mul_le_mul (norm_oscOuterArcParam_sub_one_rpow_le (γ := γ) (θ := θ) hα0).1
        (norm_oscOuterArcParam_add_one_rpow_le (γ := γ) (θ := θ) hβ0).1 (by positivity) zero_le_one
      rw [one_mul] at hprod
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod (by positivity))
        (by positivity)).trans_eq (by field_simp [(Real.exp_pos 1).ne'])
  have h2 := h_arc (oscCenterArcParam γ) (24 * γ ^ (2 * α)) (by positivity)
    (fun _ hθ ↦ one_lt_norm_oscW_oscCenterArcParam hγ0 hγπ hθ)
    (fun _ hθ ↦ one_lt_norm_oscW_sub_oscCenterArcParam hγ0 hγπ hθ u) fun θ _ ↦ by
      have hder : ‖deriv (oscCenterArcParam γ) θ‖ = Real.sin γ ^ 2 / 8 := by
        rw [deriv_oscCenterArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hsin_pos.le]
      rw [norm_mul, hder, norm_oscAmplitude, norm_oscCenterArcParam_sub_cos]
      have hprod : ‖1 - oscCenterArcParam γ θ‖ ^ α * ‖oscCenterArcParam γ θ + 1‖ ^ β ≤
          24 * γ ^ (2 * α) := by
        rw [norm_sub_rev 1]
        exact (mul_le_mul (norm_oscCenterArcParam_sub_one_rpow_le (θ := θ) hγ0 hγπ hα hα0)
          (norm_oscCenterArcParam_add_one_rpow_le (θ := θ) hγ0 hγπ hβ hβ0)
          (by positivity) (by positivity)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod hsin_pos.le)
        hsin_pos.le).trans_eq (by field_simp [(Real.sin_pos_of_pos_of_lt_pi hγ0 hlt).ne'])
  linarith

theorem norm_oscRemainderKernel_near_neg_one_le {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
    ‖∫ t in (-1 - Real.sqrt (Real.cos γ + 1))..(-1 : ℝ), oscUpperLimit F t‖ +
      ‖∫ t in (-1 : ℝ)..(1 - Real.sqrt 3), oscUpperLimit F t‖ ≤
      1184 * Real.pi * (Real.pi - γ) * γ ^ β / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) := by
  intro F
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hβ1 : 0 < β + 1 := by linarith
  have hpi_sub : 0 < Real.pi - γ := by linarith [Real.pi_pos]
  have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 7 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 142 / 100 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsq_le_s2 : Real.sqrt (Real.cos γ + 1) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by linarith [Real.cos_le_one γ])
  have hsq_le2 : Real.sqrt (Real.cos γ + 1) ≤ 2 := hsq_le_s2.trans (by linarith [hs2_lt])
  let K : ℝ := 74 * Real.pi * (Real.pi - γ) * (3 / 2 : ℝ) * (11 / 8 : ℝ) /
    (Real.sqrt (β + 1) * γ ^ (p + 1))
  have hK_nn : 0 ≤ K := by positivity
  have hpt : ∀ {t : ℝ},
      t ∈ Set.Ico (-1 - Real.sqrt (Real.cos γ + 1)) (-1) ∪ Set.Ioc (-1) (1 - Real.sqrt 3) →
      t ≠ -1 → t ≠ Real.cos γ → t ≠ 1 → ‖oscUpperLimit F t‖ ≤ K * |t + 1| ^ ((β - 1) / 2) := by
    intro t ht ht1 htc ht2
    have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
        Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
      ht.elim (fun hm ↦ Or.inr ⟨by linarith [hm.1, hsq_le2, Real.exp_one_gt_two, Real.cos_le_one γ],
        hm.2⟩) (fun hm ↦ Or.inl (Or.inr ⟨hm.1, by linarith [hm.2, Real.sin_sq_le_one γ, hc_nn]⟩))
    have him := abs_im_oscWUpper_ge_near_neg_one hγ0 hγπ hβ ht
    have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
    have ht1_ge : 1 ≤ |t - 1| := by
      rw [abs_of_neg (by rcases ht with hm | hm <;> linarith [hm.2])]
      rcases ht with hm | hm <;> linarith [hm.2]
    have h1t_rpow : |1 - t| ^ (α - (β + 1) / 2) ≤ 1 := by
      rw [abs_sub_comm 1 t]; exact Real.rpow_le_one_of_one_le_of_nonpos ht1_ge (by linarith)
    have htc_ge : Real.sqrt 3 - 1 ≤ |t - Real.cos γ| := by
      rw [abs_of_neg (by rcases ht with hm | hm <;> linarith [hm.2, hc_nn])]
      rcases ht with hm | hm <;> linarith [hm.2, hc_nn]
    have htc_rpow : |t - Real.cos γ| ^ ((β - 1) / 2) ≤ (11 / 8 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by linarith) htc_ge (by linarith : (β - 1) / 2 ≤ 0)
      have h2 := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < Real.sqrt 3 - 1)
        (by linarith) (by linarith : (-1 : ℝ) ≤ (β - 1) / 2)
      rw [Real.rpow_neg_one] at h2
      have h3 : (Real.sqrt 3 - 1)⁻¹ = (Real.sqrt 3 + 1) / 2 := by
        rw [inv_eq_one_div, div_eq_div_iff (by linarith) two_ne_zero]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact h1.trans (h2.trans (by rw [h3]; linarith))
    have h2_rpow : (2 : ℝ) ^ ((β + 1) / 2) ≤ 3 / 2 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (β + 1) / 2 ≤ 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      exact h1.trans (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)).le
    have h1t_pos : 0 < |1 - t| := by linarith [abs_sub_comm 1 t, ht1_ge]
    have htp1_pos : 0 < |t + 1| := abs_pos.mpr (by intro h0; exact ht1 (by linarith))
    have htc_pos : 0 < |t - Real.cos γ| := by linarith
    have hq_pos : 0 < |(t - 1) / (2 * (t - Real.cos γ))| := by
      rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; positivity
    refine (norm_oscUpperLimit_F_le hγ0 hγπ ht1 htc ht2 hts p u (by positivity)
      (him.trans him_wu)).trans ?_
    have hexp_eq : |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
        (|(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) * |t + 1| ^ ((β + 1) / 2)) =
        (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) *
          |t - Real.cos γ| ^ ((β - 1) / 2) * |t + 1| ^ ((β - 1) / 2) := by
      have h1 : |1 - t| ^ α = |1 - t| ^ (α - (β + 1) / 2) * |1 - t| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_add h1t_pos]; congr 1; ring
      have h2 : |t + 1| ^ β = |t + 1| ^ ((β - 1) / 2) * |t + 1| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_add htp1_pos]; congr 1; ring
      have h3 : |t - Real.cos γ| ^ ((β - 1) / 2) =
          |t - Real.cos γ|⁻¹ * |t - Real.cos γ| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_neg_one |t - Real.cos γ|, ← Real.rpow_add htc_pos]; congr 1; ring
      rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm t 1,
        Real.div_rpow h1t_pos.le (by positivity), Real.mul_rpow two_pos.le htc_pos.le, h1, h2, h3]
      field_simp [(Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos htc_pos _).ne',
        (Real.rpow_pos_of_pos htp1_pos _).ne', (Real.rpow_pos_of_pos h1t_pos _).ne']
    have h_alg : |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
        (γ ^ p * (γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) *
          |(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) * |t + 1| ^ ((β + 1) / 2))) =
        (74 * Real.pi * (Real.pi - γ) / (Real.sqrt (β + 1) * γ ^ (p + 1))) *
          (|1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
            (|(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) * |t + 1| ^ ((β + 1) / 2))) := by
      rw [pow_succ]; field_simp [hγ0.ne', hpi_sub.ne', (Real.sqrt_pos.mpr hβ1).ne',
        (pow_pos hγ0 p).ne']
    rw [h_alg, hexp_eq]
    have hprod_le : (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) *
        |t - Real.cos γ| ^ ((β - 1) / 2) ≤ (3 / 2 : ℝ) * (11 / 8 : ℝ) := by
      have h1 : (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) ≤ (3 / 2 : ℝ) * 1 :=
        mul_le_mul h2_rpow h1t_rpow (by positivity) (by norm_num)
      exact (mul_le_mul h1 htc_rpow (by positivity) (by norm_num)).trans_eq (by ring)
    have hmul_l := mul_le_mul_of_nonneg_left hprod_le
      (by positivity : 0 ≤ 74 * Real.pi * (Real.pi - γ) / (Real.sqrt (β + 1) * γ ^ (p + 1)))
    have hmul_r := mul_le_mul_of_nonneg_right hmul_l
      (by positivity : 0 ≤ |t + 1| ^ ((β - 1) / 2))
    calc 74 * Real.pi * (Real.pi - γ) / (Real.sqrt (β + 1) * γ ^ (p + 1)) *
          ((2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) *
            |t - Real.cos γ| ^ ((β - 1) / 2) * |t + 1| ^ ((β - 1) / 2))
        = 74 * Real.pi * (Real.pi - γ) / (Real.sqrt (β + 1) * γ ^ (p + 1)) *
            ((2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) *
              |t - Real.cos γ| ^ ((β - 1) / 2)) * |t + 1| ^ ((β - 1) / 2) := by ring
      _ ≤ K * |t + 1| ^ ((β - 1) / 2) := hmul_r.trans_eq (by dsimp [K]; ring)
  have hbnd1 : ‖∫ t in (-1 - Real.sqrt (Real.cos γ + 1))..(-1 : ℝ), oscUpperLimit F t‖ ≤
      K * (5 / 4 : ℝ) / ((β + 1) / 2) := by
    have hle := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
      (f := oscUpperLimit F) (a := -1 - Real.sqrt (Real.cos γ + 1)) (b := -1) (K := K)
      (u := (β - 1) / 2) (by linarith) (by linarith [Real.sqrt_nonneg (Real.cos γ + 1)]) (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-1 : ℝ))] with t ht1 htm
        have ht_lt : t < -1 := lt_of_le_of_ne htm.2 ht1
        have h_abs : |t + 1| = -1 - t := by rw [abs_of_neg (by linarith)]; ring
        simpa [h_abs] using hpt (Or.inl ⟨htm.1.le, ht_lt⟩) ht1 (by linarith [hc_nn]) (by linarith))
    have hpow : (-1 - (-1 - Real.sqrt (Real.cos γ + 1))) ^ ((β + 1) / 2) ≤ 5 / 4 := by
      rw [show -1 - (-1 - Real.sqrt (Real.cos γ + 1)) = Real.sqrt (Real.cos γ + 1) by ring]
      have h1 := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq_le_s2 (by positivity : 0 ≤ (β + 1) / 2)
      have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have h2 := Real.rpow_le_rpow_of_exponent_le hs2_ge1 (by linarith : (β + 1) / 2 ≤ 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h2
      have h3 : Real.sqrt (Real.sqrt 2) ≤ 5 / 4 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        calc Real.sqrt 2 ≤ 142 / 100 := hs2_lt.le
          _ ≤ (5 / 4 : ℝ) ^ 2 := by norm_num
      exact h1.trans (h2.trans h3)
    rw [show (β - 1) / 2 + 1 = (β + 1) / 2 by ring] at hle
    exact hle.trans (by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hK_nn) (by positivity))
  have hbnd2 : ‖∫ t in (-1 : ℝ)..(1 - Real.sqrt 3), oscUpperLimit F t‖ ≤
      K * 1 / ((β + 1) / 2) := by
    have hle := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_right
      (f := oscUpperLimit F) (a := -1) (b := 1 - Real.sqrt 3) (K := K)
      (u := (β - 1) / 2) (by linarith) (by linarith) (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with t htm
        have h_abs : |t + 1| = t - (-1 : ℝ) := by
          rw [abs_of_pos (by linarith [htm.1]), sub_neg_eq_add]
        have hs3_pos : 0 < Real.sqrt 3 := by positivity
        simpa [h_abs] using hpt (Or.inr htm) htm.1.ne' (by linarith [htm.2, hc_nn])
          (by linarith [htm.2, hs3_pos]))
    have hpow : (1 - Real.sqrt 3 - (-1 : ℝ)) ^ ((β + 1) / 2) ≤ 1 := by
      rw [show (1 - Real.sqrt 3 - (-1 : ℝ)) = 2 - Real.sqrt 3 by ring]
      exact Real.rpow_le_one (by linarith) (by linarith) (by positivity)
    rw [show (β - 1) / 2 + 1 = (β + 1) / 2 by ring] at hle
    exact hle.trans (by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hK_nn) (by positivity))
  have hpi_gb := one_le_pi_div_two_mul_rpow hγ0 hγπ hβ hβ0
  have hrpow_eq : (β + 1) ^ (3 / 2 : ℝ) = (β + 1) * Real.sqrt (β + 1) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hβ1, Real.rpow_one]
  have hconst : (3 / 2 : ℝ) * (11 / 8 : ℝ) * (9 / 2 : ℝ) * (Real.pi / 2) ≤ 16 := by
    nlinarith [Real.pi_lt_d2]
  calc ‖∫ t in (-1 - Real.sqrt (Real.cos γ + 1))..(-1 : ℝ), oscUpperLimit F t‖ +
        ‖∫ t in (-1 : ℝ)..(1 - Real.sqrt 3), oscUpperLimit F t‖
      ≤ K * (5 / 4 : ℝ) / ((β + 1) / 2) + K * 1 / ((β + 1) / 2) := add_le_add hbnd1 hbnd2
    _ = (74 * Real.pi * (Real.pi - γ) / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1))) *
          ((3 / 2 : ℝ) * (11 / 8 : ℝ) * (9 / 2 : ℝ) * 1) := by
        dsimp [K]; rw [hrpow_eq]; field_simp [hβ1.ne', (Real.sqrt_pos.mpr hβ1).ne', hγ0.ne']; ring
    _ ≤ (74 * Real.pi * (Real.pi - γ) / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1))) *
          (16 * γ ^ β) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (3 / 2 : ℝ) * (11 / 8 : ℝ) * (9 / 2 : ℝ) * 1
            ≤ ((3 / 2 : ℝ) * (11 / 8 : ℝ) * (9 / 2 : ℝ) * (Real.pi / 2)) * γ ^ β := by
              nlinarith [mul_le_mul_of_nonneg_left hpi_gb (by norm_num : 0 ≤
                (3 / 2 : ℝ) * (11 / 8) * (9 / 2))]
          _ ≤ 16 * γ ^ β := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hγ0.le _)
    _ = 1184 * Real.pi * (Real.pi - γ) * γ ^ β / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) := by ring

theorem norm_oscRemainderKernel_away_middle_le {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
    ‖∫ t in (1 - Real.sqrt 3)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t‖ +
      ‖∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(Real.cos (γ / 2)), oscUpperLimit F t‖ ≤
      128 * Real.sqrt (3 * Real.pi) / γ ^ (p + 3) * ProbabilityTheory.beta (α + 1) (β + 1) := by
  intro F
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hα : -1 < α := hβ.trans_le hβα
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hsin_ge : γ ^ 2 / 32 ≤ Real.sin γ ^ 2 / 8 := by
    have hs := half_mul_le_sin hγ0.le hγπ; nlinarith
  obtain ⟨ε, _, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  let M : ℝ := 64 * Real.sqrt (3 * Real.pi) / γ ^ (p + 3)
  have hM_nn : 0 ≤ M := by positivity
  let phi : ℝ → ℝ := fun t ↦ |1 - t| ^ α * |t + 1| ^ β
  have hphi_int : IntervalIntegrable phi volume (-1) 1 := by
    have h0 :=
      TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := -1) (q := 1) hβ hα
    have heq : ∀ t : ℝ, |t - (-1 : ℝ)| ^ β * |t - 1| ^ α = phi t := fun t ↦ by
      simp only [phi, sub_neg_eq_add, abs_sub_comm 1 t, mul_comm]
    exact ⟨h0.1.congr_fun (fun t _ ↦ heq t) measurableSet_Ioc,
      h0.2.congr_fun (fun t _ ↦ heq t) measurableSet_Ioc⟩
  have hpt : ∀ {t : ℝ},
      t ∈ Set.Icc (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Icc (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2)) →
      t ≠ -1 → t ≠ Real.cos γ → t ≠ 1 → ‖oscUpperLimit F t‖ ≤ M * phi t := by
    intro t ht ht1 htc ht2
    have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
        Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
      ht.elim (fun hm ↦ Or.inl (Or.inr ⟨by linarith [hm.1, hord2.1], hm.2⟩))
        (fun hm ↦ Or.inl (Or.inl (Or.inr ⟨hm.1, by linarith [hm.2, hord3.2]⟩)))
    have ht_away : t ∈ Set.Ioc (1 + Real.sqrt (1 - Real.cos γ)) (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Icc (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Icc (-4 * Real.exp 1 + Real.cos γ) (-1 - Real.sqrt (Real.cos γ + 1)) ∪
        Set.Icc (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2)) :=
      ht.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) (fun h ↦ Or.inr h)
    have him := (abs_im_oscWUpper_gt_away_from_endpoints hγ0 hγπ ht_away).le
    have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
    have htc_ge : γ ^ 2 / 32 ≤ |t - Real.cos γ| := by
      rcases ht with hm | hm
      · rw [abs_of_neg (by linarith [hm.2, hsin_pos])]; linarith [hm.2, hsin_ge]
      · rw [abs_of_pos (by linarith [hm.1, hsin_pos])]; linarith [hm.1, hsin_ge]
    refine (norm_oscUpperLimit_F_le hγ0 hγπ ht1 htc ht2 hts p u (by positivity)
      (him.trans him_wu)).trans ?_
    refine (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) htc_ge)
        (by positivity)).trans_eq ?_
    dsimp [M, phi]; rw [show p + 3 = p + 1 + 2 by ring, pow_add, pow_add, pow_one]; field_simp; ring
  have h1 : ‖∫ t in (1 - Real.sqrt 3)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t‖ ≤
      M * ∫ t in (1 - Real.sqrt 3)..(Real.cos γ - Real.sin γ ^ 2 / 8), phi t := by
    have hi_sub := (hphi_int.mono_set (by
      rw [Set.uIcc_of_le hord2.2.le, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by linarith [hord2.1]) (by linarith [hcos.2,
        hsin_pos]))).const_mul M
    refine (intervalIntegral.norm_integral_le_of_norm_le hord2.2.le (by
      filter_upwards with t htm
      exact hpt (Or.inl ⟨htm.1.le, htm.2⟩) (by linarith [hord2.1, htm.1])
        (by linarith [htm.2, hsin_pos]) (by linarith [htm.2, hsin_pos, hcos.2])) hi_sub).trans_eq
      (intervalIntegral.integral_const_mul _ _)
  have h2 : ‖∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(Real.cos (γ / 2)), oscUpperLimit F t‖ ≤
      M * ∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(Real.cos (γ / 2)), phi t := by
    have hi_sub := (hphi_int.mono_set (by
      rw [Set.uIcc_of_le hord3.1.le, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by linarith [hcos.1, hsin_pos])
        (by linarith [hord3.2]))).const_mul M
    refine (intervalIntegral.norm_integral_le_of_norm_le hord3.1.le (by
      filter_upwards with t htm
      exact hpt (Or.inr ⟨htm.1.le, htm.2⟩) (by linarith [htm.1, hcos.1, hsin_pos])
        (by linarith [htm.1, hsin_pos]) (by linarith [htm.2, hord3.2])) hi_sub).trans_eq
      (intervalIntegral.integral_const_mul _ _)
  have hsum_phi : (∫ t in (1 - Real.sqrt 3)..(Real.cos γ - Real.sin γ ^ 2 / 8), phi t) +
      (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(Real.cos (γ / 2)), phi t) ≤
      ∫ t in (-1 : ℝ)..1, phi t := by
    have hm_mid : Real.cos γ ∈ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hcos.1.le, hcos.2.le⟩
    have hi1 := hphi_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm_mid)
    have hi2 := hphi_int.mono_set (Set.uIcc_subset_uIcc hm_mid Set.right_mem_uIcc)
    have hnn : ∀ {s : Set ℝ}, 0 ≤ᵐ[volume.restrict s] phi :=
      Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    have ha1 := intervalIntegral.integral_mono_interval (by linarith [hord2.1]) hord2.2.le
      (by linarith [hsin_pos]) hnn hi1
    have ha2 := intervalIntegral.integral_mono_interval (by linarith [hcos.1, hsin_pos]) hord3.1.le
      (by linarith [hord3.2]) hnn hi2
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact add_le_add ha1 ha2
  have hbeta_eq : ∫ t in (-1 : ℝ)..1, phi t =
      (2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (f := phi) (a := 0) (b :=
      1) two_ne_zero (-1)
    rw [mul_zero, zero_add, mul_one, show (2 : ℝ) + (-1) = 1 by norm_num] at hcomp
    have hcongr : (∫ x in (0 : ℝ)..1, phi (2 * x + (-1))) =
        (2 : ℝ) ^ (α + β) * ∫ x in (0 : ℝ)..1, x ^ ((β + 1) - 1) * (1 - x) ^ ((α + 1) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      dsimp only [phi]
      rw [show 1 - (2 * x + (-1)) = 2 * (1 - x) by ring, show 2 * x + (-1) + 1 = 2 * x by ring,
        abs_of_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hx.2)),
        abs_of_nonneg (mul_nonneg zero_le_two hx.1),
        Real.mul_rpow zero_le_two (sub_nonneg.mpr hx.2), Real.mul_rpow zero_le_two hx.1,
        add_sub_cancel_right, add_sub_cancel_right, Real.rpow_add two_pos]
      ring
    have heval : ∫ x in (0 : ℝ)..1, x ^ ((β + 1) - 1) * (1 - x) ^ ((α + 1) - 1) =
        ProbabilityTheory.beta (α + 1) (β + 1) := by
      rw [TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
        ProbabilityTheory.beta_comm]
    have hmul : ∫ t in (-1 : ℝ)..1, phi t = 2 * ∫ x in (0 : ℝ)..1, phi (2 * x + (-1)) := by
      rw [hcomp, smul_eq_mul]; field_simp
    calc ∫ t in (-1 : ℝ)..1, phi t
        = (2 ^ (α + β) * 2) * ProbabilityTheory.beta (α + 1) (β + 1) := by
          rw [hmul, hcongr, heval]; ring
      _ = (2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) := by
          rw [← Real.rpow_add_one two_pos.ne' (α + β)]
  have h2pow : (2 : ℝ) ^ (α + β + 1) ≤ 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : α + β +
      1 ≤ 1)
  have hbeta_nn : 0 ≤ ProbabilityTheory.beta (α + 1) (β + 1) :=
    (ProbabilityTheory.beta_pos (by linarith) (by linarith)).le
  calc ‖∫ t in (1 - Real.sqrt 3)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t‖ +
        ‖∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(Real.cos (γ / 2)), oscUpperLimit F t‖
      ≤ M * ∫ t in (-1 : ℝ)..1, phi t := by nlinarith [h1, h2, hsum_phi]
    _ ≤ M * (2 * ProbabilityTheory.beta (α + 1) (β + 1)) := by
        rw [hbeta_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2pow hbeta_nn) hM_nn
    _ = 128 * Real.sqrt (3 * Real.pi) / γ ^ (p + 3) * ProbabilityTheory.beta (α + 1) (β + 1) := by
        dsimp [M]; ring

theorem norm_oscRemainderKernel_away_outer_le {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
    ‖∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - Real.sqrt (Real.cos γ + 1)),
          oscUpperLimit F t‖ +
        ‖∫ t in (1 + Real.sqrt (1 - Real.cos γ))..(Real.cos γ + 4 * Real.exp 1),
          oscUpperLimit F t‖ ≤
      (3 * Real.pi / 64 + Real.pi ^ 2 / 256) *
        (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
          ((β + 1) * γ ^ (p + 3))) := by
  intro F
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  obtain ⟨ε, _, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  have hsq_ge1 : 1 ≤ Real.sqrt (Real.cos γ + 1) := Real.le_sqrt_of_sq_le (by linarith)
  have hδ1 : γ / 3 ≤ Real.sqrt (1 - Real.cos γ) := by
    have hsin := half_mul_le_sin (by linarith : 0 ≤ γ / 2) (by linarith : γ / 2 ≤ Real.pi / 2)
    refine Real.le_sqrt_of_sq_le ?_
    have h1c : 1 - Real.cos γ = 2 * Real.sin (γ / 2) ^ 2 := by
      nth_rw 1 [show γ = 2 * (γ / 2) by ring]; rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (γ / 2)]
    rw [h1c]; nlinarith
  have hleft : ‖∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - Real.sqrt (Real.cos γ + 1)),
        oscUpperLimit F t‖ ≤
      (Real.pi ^ 2 / 256) * (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
        ((β + 1) * γ ^ (p + 3))) := by
    let C := 2 * Real.sqrt (3 * Real.pi) / (2 * γ ^ (p + 1))
    have hC_nn : 0 ≤ C := by positivity
    have hle := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
      (f := oscUpperLimit F) (a := -4 * Real.exp 1 + Real.cos γ)
      (b := -1 - Real.sqrt (Real.cos γ + 1)) (K := C) (u := β) hβ
      (by linarith [hord1.1]) (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr
          (measure_singleton (-1 - Real.sqrt (Real.cos γ + 1)))] with t htb htm
        have htm_lt : t < -1 - Real.sqrt (Real.cos γ + 1) := lt_of_le_of_ne htm.2 htb
        have ht_lt : t < -1 := by linarith [htm.2, hsq_ge1]
        have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
            Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
            Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
            Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) := Or.inr ⟨htm.1.le, ht_lt⟩
        have ht_away : t ∈ Set.Ioc (1 + Real.sqrt (1 - Real.cos γ)) (Real.cos γ + 4 * Real.exp 1) ∪
            Set.Icc (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
            Set.Icc (-4 * Real.exp 1 + Real.cos γ) (-1 - Real.sqrt (Real.cos γ + 1)) ∪
            Set.Icc (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2)) :=
          Or.inl (Or.inr ⟨htm.1.le, htm.2⟩)
        have him := (abs_im_oscWUpper_gt_away_from_endpoints hγ0 hγπ ht_away).le
        have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
        have h1t : |1 - t| ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
          (by rw [abs_of_pos (by linarith)]; linarith) hα0
        have htc : 2 ≤ |t - Real.cos γ| := by
          rw [abs_of_neg (by linarith [hc_nn])]; linarith [htm.2, hsq_ge1, hc_nn]
        have htp1_ge : -1 - Real.sqrt (Real.cos γ + 1) - t ≤ |t + 1| := by
          rw [abs_of_neg (by linarith)]; linarith [Real.sqrt_nonneg (Real.cos γ + 1)]
        have hb_le : |t + 1| ^ β ≤ (-1 - Real.sqrt (Real.cos γ + 1) - t) ^ β :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr htm_lt) htp1_ge hβ0
        refine (norm_oscUpperLimit_F_le hγ0 hγπ ht_lt.ne (by linarith [hc_nn])
          (by linarith) hts p u (by positivity) (him.trans him_wu)).trans ?_
        refine (div_le_div_of_nonneg_right (div_le_div₀ (by positivity)
          (mul_le_of_le_one_left (by positivity) h1t) two_pos htc) (by positivity)).trans ?_
        calc |t + 1| ^ β / 2 / (γ ^ p * (γ / (2 * Real.sqrt (3 * Real.pi))))
            = C * |t + 1| ^ β := by
              dsimp [C]; rw [pow_succ]; field_simp [hγ0.ne', (pow_pos hγ0 p).ne']
          _ ≤ C * (-1 - Real.sqrt (Real.cos γ + 1) - t) ^ β :=
              mul_le_mul_of_nonneg_left hb_le hC_nn)
    have hpow_neg : (4 * Real.exp 1 - Real.cos γ - 1) ^ (β + 1) ≤ (4 * Real.exp 1 + 1) ^ (α + 1) :=
      (Real.rpow_le_rpow (by linarith [Real.exp_one_gt_two, hcos.2])
        (by linarith [hc_nn]) hβ1.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_one_gt_two]) (by linarith))
    have hlen : (-1 - Real.sqrt (Real.cos γ + 1) - (-4 * Real.exp 1 + Real.cos γ)) ^ (β + 1) ≤
        (4 * Real.exp 1 + 1) ^ (α + 1) :=
      (Real.rpow_le_rpow (by linarith [hord1.1]) (by linarith [hsq_ge1]) hβ1.le).trans hpow_neg
    have hγ2 : γ ^ 2 ≤ Real.pi ^ 2 / 4 := by nlinarith [Real.pi_pos]
    calc ‖∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - Real.sqrt (Real.cos γ + 1)),
            oscUpperLimit F t‖
        ≤ C * ((4 * Real.exp 1 + 1) ^ (α + 1) / (β + 1)) :=
          hle.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlen hβ1.le) hC_nn)
      _ = (γ ^ 2 / 64) * (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
            ((β + 1) * γ ^ (p + 3))) := by
          dsimp [C]; rw [show p + 3 = p + 1 + 2 by ring, pow_add]
          field_simp [hγ0.ne', hβ1.ne', (pow_pos hγ0 (p + 1)).ne']; ring
      _ ≤ (Real.pi ^ 2 / 256) * (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
            ((β + 1) * γ ^ (p + 3))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hright : ‖∫ t in (1 + Real.sqrt (1 - Real.cos γ))..(Real.cos γ + 4 * Real.exp 1),
        oscUpperLimit F t‖ ≤
      (3 * Real.pi / 64) * (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
        ((β + 1) * γ ^ (p + 3))) := by
    let C := 2 * Real.sqrt (3 * Real.pi) / (γ / 3 * γ ^ (p + 1))
    have hC_nn : 0 ≤ C := by positivity
    have hle := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_right
      (f := oscUpperLimit F) (a := 1 + Real.sqrt (1 - Real.cos γ))
      (b := Real.cos γ + 4 * Real.exp 1) (K := C) (u := α) hα (by linarith [hord4.2]) (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with t htm
        have hδ_pos : 0 < Real.sqrt (1 - Real.cos γ) := Real.sqrt_pos.mpr (by linarith [hcos.2])
        have ht_gt1 : 1 < t := by linarith [htm.1, hδ_pos]
        have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
            Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
            Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
            Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) := Or.inl (Or.inl (Or.inl ⟨ht_gt1, htm.2⟩))
        have ht_away : t ∈ Set.Ioc (1 + Real.sqrt (1 - Real.cos γ)) (Real.cos γ + 4 * Real.exp 1) ∪
            Set.Icc (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
            Set.Icc (-4 * Real.exp 1 + Real.cos γ) (-1 - Real.sqrt (Real.cos γ + 1)) ∪
            Set.Icc (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2)) :=
          Or.inl (Or.inl (Or.inl ⟨htm.1, htm.2⟩))
        have him := (abs_im_oscWUpper_gt_away_from_endpoints hγ0 hγπ ht_away).le
        have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
        have htp1 : |t + 1| ^ β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
          (by rw [abs_of_pos (by linarith)]; linarith) hβ0
        have htc : γ / 3 ≤ |t - Real.cos γ| := by
          rw [abs_of_pos (by linarith [hcos.2])]; linarith [htm.1, hcos.2, hδ1]
        have h1t_ge : t - (1 + Real.sqrt (1 - Real.cos γ)) ≤ |1 - t| := by
          rw [abs_of_neg (by linarith)]; linarith [Real.sqrt_nonneg (1 - Real.cos γ)]
        have ha_le : |1 - t| ^ α ≤ (t - (1 + Real.sqrt (1 - Real.cos γ))) ^ α :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr htm.1) h1t_ge hα0
        refine (norm_oscUpperLimit_F_le hγ0 hγπ (by linarith) (by linarith [hcos.2])
          ht_gt1.ne' hts p u (by positivity) (him.trans him_wu)).trans ?_
        refine (div_le_div_of_nonneg_right (div_le_div₀ (by positivity)
          (mul_le_of_le_one_right (by positivity) htp1) (by positivity) htc)
          (by positivity)).trans ?_
        calc |1 - t| ^ α / (γ / 3) / (γ ^ p * (γ / (2 * Real.sqrt (3 * Real.pi))))
            = C * |1 - t| ^ α := by
              dsimp [C]; rw [pow_succ]; field_simp [hγ0.ne', (pow_pos hγ0 p).ne']
          _ ≤ C * (t - (1 + Real.sqrt (1 - Real.cos γ))) ^ α :=
              mul_le_mul_of_nonneg_left ha_le hC_nn)
    have hpow_pos : (4 * Real.exp 1 + Real.cos γ - 1) ^ (α + 1) ≤ (4 * Real.exp 1 + 1) ^ (α + 1) :=
      Real.rpow_le_rpow (by linarith [Real.exp_one_gt_two, hc_nn]) (by linarith [hcos.2]) hα1.le
    have hlen : (Real.cos γ + 4 * Real.exp 1 - (1 + Real.sqrt (1 - Real.cos γ))) ^ (α + 1) ≤
        (4 * Real.exp 1 + 1) ^ (α + 1) :=
      (Real.rpow_le_rpow (by linarith [hord4.2])
        (by linarith [Real.sqrt_nonneg (1 - Real.cos γ)]) hα1.le).trans hpow_pos
    calc ‖∫ t in (1 + Real.sqrt (1 - Real.cos γ))..(Real.cos γ + 4 * Real.exp 1),
            oscUpperLimit F t‖
        ≤ C * ((4 * Real.exp 1 + 1) ^ (α + 1) / (β + 1)) :=
          hle.trans (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hlen hβ1
            (by linarith)) hC_nn)
      _ = (3 * γ / 32) * (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
            ((β + 1) * γ ^ (p + 3))) := by
          dsimp [C]; rw [show p + 3 = p + 1 + 2 by ring, pow_add]
          field_simp [hγ0.ne', hβ1.ne', (pow_pos hγ0 (p + 1)).ne']; ring
      _ ≤ (3 * Real.pi / 64) * (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
            ((β + 1) * γ ^ (p + 3))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem norm_oscRemainderKernel_near_one_left_le {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
    ‖∫ t in (Real.cos (γ / 2))..(1 : ℝ), oscUpperLimit F t‖ ≤
      48 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) := by
  intro F
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hα : -1 < α := hβ.trans_le hβα
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hc2_ge : 1 / 2 < Real.cos (γ / 2) := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos ⟨by positivity,
      by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : γ / 2 < Real.pi / 3)
  have hc2_gt : Real.cos γ < Real.cos (γ / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hγ0.le, hlt.le⟩ (by linarith)
  have hc2_lt : Real.cos (γ / 2) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (by positivity : 0 < γ / 2)
  obtain ⟨ε, _, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  let K : ℝ := 3 * 2 ^ ((α + 1) / 2) * 2 ^ (1 - α) * γ ^ (α - 1) / (Real.sqrt (α + 1) * γ ^ p)
  have hK_nn : 0 ≤ K := by positivity
  have hle := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
    (f := oscUpperLimit F) (a := Real.cos (γ / 2)) (b := 1) (K := K) (u := (α - 1) / 2)
    (by linarith) hc2_lt.le (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht2 htm
      have ht_ico : t ∈ Set.Ico (Real.cos (γ / 2)) 1 := ⟨htm.1.le, lt_of_le_of_ne htm.2 ht2⟩
      have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
          Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
          Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
          Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
        Or.inl (Or.inl (Or.inr ⟨by linarith [ht_ico.1, hord3.1], ht_ico.2⟩))
      have ht1 : t ≠ -1 := by linarith [ht_ico.1, hc2_ge]
      have htc : t ≠ Real.cos γ := by linarith [ht_ico.1, hc2_gt]
      have him := abs_im_oscWUpper_ge_near_one_left hγ0 hγπ hα ht_ico
      have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
      have htp1_ge : 1 ≤ |t + 1| := by
        rw [abs_of_pos (by linarith [ht_ico.1, hc2_ge])]; linarith [ht_ico.1, hc2_ge]
      have htp1_rpow : |t + 1| ^ (β - (α + 1) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos htp1_ge (by linarith)
      have htc_ge : γ ^ 2 / 4 ≤ |t - Real.cos γ| := by
        rw [abs_of_pos (by linarith [ht_ico.1, hc2_gt])]
        exact (gamma_sq_div_four_le_cos_half_sub_cos hγ0 hγπ).trans (by linarith [ht_ico.1])
      have htc_rpow : |t - Real.cos γ| ^ ((α - 1) / 2) ≤ 2 ^ (1 - α) * γ ^ (α - 1) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) htc_ge
          (by linarith : (α - 1) / 2 ≤ 0)).trans_eq ?_
        have h4 : ((4 : ℝ) ^ ((α - 1) / 2))⁻¹ = (2 : ℝ) ^ (1 - α) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
          congr 1; push_cast; ring
        have hγ_p : (γ ^ 2) ^ ((α - 1) / 2) = γ ^ (α - 1) := by
          rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ0.le]; congr 1; push_cast; ring
        rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, h4, hγ_p, mul_comm]
      have h1t_pos : 0 < |1 - t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ht2))
      have htp1_pos : 0 < |t + 1| := by linarith
      have htc_pos : 0 < |t - Real.cos γ| := abs_pos.mpr (sub_ne_zero.mpr htc)
      have hq_pos : 0 < |(t + 1) / (2 * (t - Real.cos γ))| := by
        rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; positivity
      have hden_pos : 0 < (1 / 3 : ℝ) * Real.sqrt (α + 1) *
          |(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2) :=
        mul_pos (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hα1))
          (Real.rpow_pos_of_pos hq_pos _)) (Real.rpow_pos_of_pos (by rwa [abs_sub_comm]) _)
      refine (norm_oscUpperLimit_F_le hγ0 hγπ ht1 htc ht2 hts p u hden_pos
        (him.trans him_wu)).trans ?_
      have hexp_eq : |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
          (|(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2)) =
          2 ^ ((α + 1) / 2) * |t + 1| ^ (β - (α + 1) / 2) *
            |t - Real.cos γ| ^ ((α - 1) / 2) * (1 - t) ^ ((α - 1) / 2) := by
        have h1 : |t + 1| ^ β = |t + 1| ^ (β - (α + 1) / 2) * |t + 1| ^ ((α + 1) / 2) := by
          rw [← Real.rpow_add htp1_pos]; congr 1; ring
        have h2 : |1 - t| ^ α = (1 - t) ^ ((α - 1) / 2) * |1 - t| ^ ((α + 1) / 2) := by
          rw [abs_of_pos (sub_pos.mpr ht_ico.2), ← Real.rpow_add (sub_pos.mpr ht_ico.2)]
          congr 1; ring
        have h3 : |t - Real.cos γ| ^ ((α - 1) / 2) =
            |t - Real.cos γ|⁻¹ * |t - Real.cos γ| ^ ((α + 1) / 2) := by
          rw [← Real.rpow_neg_one |t - Real.cos γ|, ← Real.rpow_add htc_pos]; congr 1; ring
        rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm t 1,
          Real.div_rpow htp1_pos.le (by positivity), Real.mul_rpow two_pos.le htc_pos.le, h1, h2,
            h3]
        field_simp [(Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos htc_pos _).ne',
          (Real.rpow_pos_of_pos h1t_pos _).ne', (Real.rpow_pos_of_pos htp1_pos _).ne']
      have h_alg : |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
          (γ ^ p * ((1 / 3 : ℝ) * Real.sqrt (α + 1) *
            |(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2))) =
          (3 / (Real.sqrt (α + 1) * γ ^ p)) *
            (|1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
              (|(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2))) := by
        ring
      rw [h_alg, hexp_eq]
      have hprod_le : 2 ^ ((α + 1) / 2) * |t + 1| ^ (β - (α + 1) / 2) *
          |t - Real.cos γ| ^ ((α - 1) / 2) ≤
          2 ^ ((α + 1) / 2) * 1 * (2 ^ (1 - α) * γ ^ (α - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left htp1_rpow (by positivity)) htc_rpow
          (by positivity) (by positivity)
      have hmul_l := mul_le_mul_of_nonneg_left hprod_le
        (by positivity : 0 ≤ 3 / (Real.sqrt (α + 1) * γ ^ p))
      have hmul_r := mul_le_mul_of_nonneg_right hmul_l
        (Real.rpow_nonneg (sub_nonneg.mpr ht_ico.2.le) ((α - 1) / 2))
      calc 3 / (Real.sqrt (α + 1) * γ ^ p) *
            (2 ^ ((α + 1) / 2) * |t + 1| ^ (β - (α + 1) / 2) *
              |t - Real.cos γ| ^ ((α - 1) / 2) * (1 - t) ^ ((α - 1) / 2))
          = 3 / (Real.sqrt (α + 1) * γ ^ p) *
              (2 ^ ((α + 1) / 2) * |t + 1| ^ (β - (α + 1) / 2) *
                |t - Real.cos γ| ^ ((α - 1) / 2)) * (1 - t) ^ ((α - 1) / 2) := by ring
        _ ≤ K * (1 - t) ^ ((α - 1) / 2) := hmul_r.trans_eq (by dsimp [K]; ring))
  have h1c_pow : (1 - Real.cos (γ / 2)) ^ ((α + 1) / 2) ≤ γ ^ (α + 1) := by
    have h_cos_half : 1 - Real.cos (γ / 2) ≤ γ ^ 2 / 8 := by
      have h1c : 1 - Real.cos (γ / 2) = 2 * Real.sin (γ / 4) ^ 2 := by
        nth_rw 1 [show γ / 2 = 2 * (γ / 4) by ring]; rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (γ / 4)]
      have hsq : Real.sin (γ / 4) ^ 2 ≤ (γ / 4) ^ 2 := by
        rw [← sq_abs (Real.sin (γ / 4)), ← sq_abs (γ / 4)]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      rw [h1c]; nlinarith
    have h1 := Real.rpow_le_rpow (sub_nonneg.mpr hc2_lt.le)
      h_cos_half (by positivity : 0 ≤ (α + 1) / 2)
    have h8 : (8 : ℝ) ^ (-((α + 1) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h2 : (γ ^ 2 / 8) ^ ((α + 1) / 2) = 8 ^ (-((α + 1) / 2)) * γ ^ (α + 1) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ0.le,
        show ((2 : ℕ) : ℝ) * ((α + 1) / 2) = α + 1 by push_cast; ring, mul_comm]
    exact h1.trans (h2.le.trans (mul_le_of_le_one_left (Real.rpow_nonneg hγ0.le _) h8))
  have h2pow : (2 : ℝ) ^ ((α + 1) / 2) * 2 ^ (1 - α) ≤ 4 := by
    rw [← Real.rpow_add two_pos]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith : (α + 1) / 2 + (1 - α) ≤ 2)).trans_eq (by norm_num)
  have hγ_pow : γ ^ (α - 1) * γ ^ (α + 1) / γ ^ p ≤ 2 * γ ^ α / γ ^ (p + 1) := by
    have hprod : γ ^ (α - 1) * γ ^ (α + 1) = γ ^ α * γ ^ α := by
      rw [← Real.rpow_add hγ0, ← Real.rpow_add hγ0]; congr 1; ring
    have h1 : γ ^ (α + 1) ≤ 2 :=
      (Real.rpow_le_rpow hγ0.le (by linarith [Real.pi_lt_d2] : γ ≤ 2) hα1.le).trans
        ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : α + 1 ≤ 1)).trans_eq
          (Real.rpow_one 2))
    rw [hprod, div_le_div_iff₀ (pow_pos hγ0 p) (pow_pos hγ0 (p + 1)), pow_succ]
    calc γ ^ α * γ ^ α * (γ ^ p * γ) = (γ ^ α * γ) * γ ^ α * γ ^ p := by ring
      _ = γ ^ (α + 1) * γ ^ α * γ ^ p := by rw [← Real.rpow_add_one hγ0.ne']
      _ ≤ 2 * γ ^ α * γ ^ p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
          (Real.rpow_nonneg hγ0.le _)) (pow_nonneg hγ0.le _)
  have hrpow_a : (α + 1) ^ (3 / 2 : ℝ) = (α + 1) * Real.sqrt (α + 1) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hα1, Real.rpow_one]
  have hrpow_ab : (β + 1) ^ (3 / 2 : ℝ) ≤ (α + 1) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hβ1.le (by linarith) (by positivity)
  rw [show (α - 1) / 2 + 1 = (α + 1) / 2 by ring] at hle
  calc ‖∫ t in (Real.cos (γ / 2))..(1 : ℝ), oscUpperLimit F t‖
      ≤ K * (γ ^ (α + 1) / ((α + 1) / 2)) :=
        hle.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1c_pow (by positivity))
          hK_nn)
    _ = 2 * 3 * (2 ^ ((α + 1) / 2) * 2 ^ (1 - α)) * (γ ^ (α - 1) * γ ^ (α + 1) / γ ^ p) /
          (α + 1) ^ (3 / 2 : ℝ) := by
        dsimp [K]; rw [hrpow_a]; field_simp [hα1.ne', (Real.sqrt_pos.mpr hα1).ne',
          (pow_pos hγ0 p).ne']
    _ ≤ 2 * 3 * 4 * (2 * γ ^ α / γ ^ (p + 1)) / (α + 1) ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h2pow (by norm_num))
          hγ_pow (by positivity) (by positivity)) (by positivity)
    _ ≤ 48 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) := by
        rw [show 2 * 3 * 4 * (2 * γ ^ α / γ ^ (p + 1)) / (α + 1) ^ (3 / 2 : ℝ) =
          48 * γ ^ α / ((α + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hrpow_ab (pow_nonneg hγ0.le _))

end Papers.arxiv_2508_04520
end
end
