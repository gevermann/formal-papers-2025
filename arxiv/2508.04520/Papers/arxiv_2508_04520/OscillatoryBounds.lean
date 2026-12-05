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
public import Papers.arxiv_2508_04520.OscillatoryRemainderArcs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Oscillatory-Region Remainder Kernel Bound (Lemma 10)

Completes the near-`1` slit estimates and establishes Lemma 10 (`norm_oscRemainderKernel_le`,
`\label{Lem:Cp+u}`) bounding `‖oscRemainderKernel α β γ p u‖ ≤ oscCPlus α β γ p` under
standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

private theorem norm_oscRemainderKernel_near_one_right_mid_le {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
    ‖∫ t in (1 + (1 - Real.cos γ) / 2)..(1 + Real.sqrt (1 - Real.cos γ)),
        oscUpperLimit F t‖ ≤
      165 / ((β + 1) * γ ^ (p + 3)) := by
  intro F
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have h1c : 0 < 1 - Real.cos γ := by linarith [hcos.2]
  have hδ : 0 < Real.sqrt (1 - Real.cos γ) := Real.sqrt_pos.mpr h1c
  have hδ_le1 : Real.sqrt (1 - Real.cos γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h1c_le_δ : 1 - Real.cos γ ≤ Real.sqrt (1 - Real.cos γ) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h1c_ge := gamma_sq_div_five_le_one_sub_cos hγ0 hγπ
  have hα : -1 < α := hβ.trans_le hβα
  have hα1 : 0 < α + 1 := by linarith
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hβ1 : 0 < β + 1 := by linarith
  let M : ℝ := 5 * (4 * Real.sqrt 2) / γ ^ (p + 3)
  have hM_nn : 0 ≤ M := by positivity
  have hle := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_right
    (f := oscUpperLimit F) (a := 1 + (1 - Real.cos γ) / 2)
    (b := 1 + Real.sqrt (1 - Real.cos γ)) (K := M) (u := α) hα (by linarith) (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t htm
      have ht_gt1 : 1 < t := by linarith [htm.1]
      have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
          Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
          Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
          Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
        Or.inl (Or.inl (Or.inl ⟨ht_gt1, by linarith [htm.2, hδ_le1, Real.exp_one_gt_two, hc_nn]⟩))
      have hA_nn := (oscS_lt_one_and_oscA_pos hγ0 hγπ ht_gt1 htm.2).2.2.le
      have hA_le_two : oscA γ t ≤ 2 := by
        have hs_pos := (oscS_lt_one_and_oscA_pos hγ0 hγπ ht_gt1 htm.2).1
        have h1 : (oscS γ t)⁻¹ - 1 = (2 * (1 - Real.cos γ) - (t - 1) ^ 2) / (t ^ 2 - 1) := by
          have ht1_ne : t ^ 2 - 1 ≠ 0 := by nlinarith
          have htc_ne : t - Real.cos γ ≠ 0 := by linarith [hcos.2]
          rw [oscS_def]; field_simp [ht1_ne, htc_ne]; ring
        have hden_ge : 1 - Real.cos γ ≤ t ^ 2 - 1 := by nlinarith [htm.1]
        have hnum_le : 2 * (1 - Real.cos γ) - (t - 1) ^ 2 ≤ 2 * (1 - Real.cos γ) := by
          linarith [sq_nonneg (t - 1)]
        rw [oscA_def, ← Real.log_inv]
        refine ((Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)).trans_eq h1).trans
          ((div_le_div₀ (by positivity) hnum_le h1c hden_ge).trans_eq ?_)
        field_simp [h1c.ne']
      have h_inv_w : ‖oscWUpper γ t - (u : ℂ)‖⁻¹ ≤ 4 * Real.sqrt 2 / γ := by
        have h1 := norm_oscWUpper_sub_inv_le_abs hγ0 hγπ ht_gt1 htm.2 u
        have h_cauchy : (Real.sqrt (oscA γ t + γ) + |u|) / (|oscA γ t - u ^ 2| + γ) ≤
            4 / γ := by
          by_cases hu : u ^ 2 ≤ 4
          · have hu_abs : |u| ≤ 2 := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num; exact hu⟩
            have hsq : Real.sqrt (oscA γ t + γ) ≤ 2 :=
              Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.pi_lt_d2]⟩
            refine div_le_div₀ (by positivity) (by linarith) hγ0
              (by linarith [abs_nonneg (oscA γ t - u ^ 2)])
          · push Not at hu
            have hu_pos : 0 < |u| := abs_pos.mpr (by intro h0; simp [h0] at hu; norm_num at hu)
            have h2u : 2 < |u| := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.lt_sqrt_of_sq_lt (by norm_num; exact hu)
            have hden_ge : u ^ 2 / 2 ≤ |oscA γ t - u ^ 2| + γ := by
              rw [abs_of_neg (by linarith)]; linarith
            have hsq : Real.sqrt (oscA γ t + γ) ≤ |u| := by
              refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
              rw [sq_abs]; linarith [Real.pi_lt_d2]
            calc (Real.sqrt (oscA γ t + γ) + |u|) / (|oscA γ t - u ^ 2| + γ)
                ≤ (|u| + |u|) / (u ^ 2 / 2) :=
                  div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
              _ = 4 / |u| := by rw [← sq_abs u]; field_simp [hu_pos.ne']; ring
              _ ≤ 4 / 2 := div_le_div_of_nonneg_left (by norm_num) two_pos h2u.le
              _ = 2 := by norm_num
              _ ≤ 4 / γ := by rw [le_div_iff₀ hγ0]; linarith [Real.pi_lt_d2]
        refine h1.trans ?_
        rw [mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left h_cauchy (Real.sqrt_nonneg 2)).trans_eq (by ring)
      have h_dpos : 0 < γ / (4 * Real.sqrt 2) := by positivity
      have h_d : γ / (4 * Real.sqrt 2) ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
        have hW : 0 < ‖oscWUpper γ t - (u : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦
          oscWUpper_im_ne_zero hγ0 hγπ (by linarith) (by linarith [hcos.2]) ht_gt1.ne'
            (by simpa using congrArg Complex.im h0)
        have h2 := mul_le_mul_of_nonneg_right h_inv_w hW.le
        rw [inv_mul_cancel₀ hW.ne'] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 hγ0.le
        have h4 : (4 * Real.sqrt 2 / γ * ‖oscWUpper γ t - (u : ℂ)‖) * γ =
            ‖oscWUpper γ t - (u : ℂ)‖ * (4 * Real.sqrt 2) := by
          field_simp [hγ0.ne']
        rw [div_le_iff₀ (by positivity)]
        linarith
      have htp1 : |t + 1| ^ β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by rw [abs_of_pos (by linarith)]; linarith) hβ0
      have htc : γ ^ 2 / 5 ≤ |t - Real.cos γ| := by
        rw [abs_of_pos (by linarith [hcos.2])]; linarith
      have h1t_sub : t - (1 + (1 - Real.cos γ) / 2) ≤ |1 - t| := by
        rw [abs_of_neg (by linarith)]; linarith
      have ha_le : |1 - t| ^ α ≤ (t - (1 + (1 - Real.cos γ) / 2)) ^ α :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr htm.1) h1t_sub hα0
      refine (norm_oscUpperLimit_F_le hγ0 hγπ (by linarith) (by linarith [hcos.2])
        ht_gt1.ne' hts p u h_dpos h_d).trans ?_
      refine (div_le_div_of_nonneg_right (div_le_div₀ (by positivity)
        (mul_le_of_le_one_right (by positivity) htp1) (by positivity) htc) (by positivity)).trans ?_
      have h_alg : |1 - t| ^ α / (γ ^ 2 / 5) / (γ ^ p * (γ / (4 * Real.sqrt 2))) =
        M * |1 - t| ^ α := by
        dsimp [M]; rw [show p + 3 = p + 2 + 1 by ring, pow_add, pow_add, pow_one]
        field_simp [hγ0.ne', (pow_pos hγ0 p).ne']
      rw [h_alg]
      exact mul_le_mul_of_nonneg_left ha_le hM_nn)
  have hlen : (1 + Real.sqrt (1 - Real.cos γ) - (1 + (1 - Real.cos γ) / 2)) ^ (α + 1) ≤
      1 := by
    rw [show 1 + Real.sqrt (1 - Real.cos γ) - (1 + (1 - Real.cos γ) / 2) =
      Real.sqrt (1 - Real.cos γ) - (1 - Real.cos γ) / 2 by ring]
    exact Real.rpow_le_one (by linarith) (by linarith) hα1.le
  have hconst : 20 * Real.sqrt 2 ≤ 165 := by
    have : Real.sqrt 2 < 142 / 100 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    nlinarith
  rw [← Real.rpow_natCast γ (p + 3)]
  calc ‖∫ t in (1 + (1 - Real.cos γ) / 2)..(1 + Real.sqrt (1 - Real.cos γ)),
          oscUpperLimit F t‖
      ≤ M * ((1 + Real.sqrt (1 - Real.cos γ) - (1 + (1 - Real.cos γ) / 2)) ^ (α + 1) /
          (α + 1)) := hle
    _ ≤ M * (1 / (β + 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hlen hβ1 (by linarith)) hM_nn
    _ = (20 * Real.sqrt 2) / ((β + 1) * γ ^ (p + 3)) := by
        dsimp [M]; field_simp [hβ1.ne', (pow_pos hγ0 (p + 3)).ne']; ring
    _ ≤ 165 / ((β + 1) * (γ : ℝ) ^ ((p + 3 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]
        exact div_le_div_of_nonneg_right hconst (by positivity)

private lemma osc_near_one_cos_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    Real.cos γ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 ≤ Real.cos γ ∧ 0 < 1 - Real.cos γ ∧
      Real.sqrt (1 - Real.cos γ) ≤ 1 ∧ 1 - Real.cos γ ≤ Real.sqrt (1 - Real.cos γ) := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have h1c : 0 < 1 - Real.cos γ := by linarith [hcos.2]
  have hδ_le1 : Real.sqrt (1 - Real.cos γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h1c_le_δ : 1 - Real.cos γ ≤ Real.sqrt (1 - Real.cos γ) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  exact ⟨hcos, hc_nn, h1c, hδ_le1, h1c_le_δ⟩

private noncomputable def oscTipP (α γ : ℝ) (p : ℕ) : ℝ :=
  3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p

private noncomputable def oscTipGExp (α γ t : ℝ) : ℝ :=
  Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t

private noncomputable def oscTipGCau (α γ u t : ℝ) : ℝ :=
  if 1 / 8 ≤ u ^ 2 then
    5 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * (oscNegDerivA γ t / (|oscA γ t - u ^ 2| + γ))
  else 0

private noncomputable def oscTipMaj (α γ : ℝ) (p : ℕ) (u t : ℝ) : ℝ :=
  oscTipP α γ p *
    (16 * oscTipGExp α γ t + (if oscA γ t ≤ 2 * u ^ 2 then oscTipGCau α γ u t else 0))

private theorem norm_oscUpperLimit_near_one_right_tip_pt {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo 1 (1 + (1 - Real.cos γ) / 2)) :
    ‖oscUpperLimit
        (fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t‖ ≤
      oscTipMaj α γ p u t := by
  obtain ⟨hcos, hc_nn, h1c, hδ_le1, h1c_le_δ⟩ := osc_near_one_cos_bounds hγ0 hγπ
  have h1c_ge := gamma_sq_div_five_le_one_sub_cos hγ0 hγπ
  have hα : -1 < α := hβ.trans_le hβα
  have hα1 : 0 < α + 1 := by linarith
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hP_nn : 0 ≤ oscTipP α γ p := by dsimp [oscTipP]; positivity
  have ht_ub : t ≤ 1 + Real.sqrt (1 - Real.cos γ) := by linarith [ht.2, h1c_le_δ]
  have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
      Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
      Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
      Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
    Or.inl (Or.inl (Or.inl ⟨ht.1, by linarith [ht_ub, hδ_le1, Real.exp_one_gt_two, hc_nn]⟩))
  have hup := oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ (by linarith [ht.1])
    (by linarith [ht.1, hcos.2]) ht.1.ne' (2 * p) 1 u
  simp only [pow_one] at hup
  have ht1_pos : 0 < t - 1 := sub_pos.mpr ht.1
  have htp1_pos : 0 < t + 1 := by linarith [ht.1]
  have htc_pos : 0 < t - Real.cos γ := by linarith [ht.1, hcos.2]
  have hamp_le : ‖oscAmplitudeUpper α β γ t‖ ≤ (t - 1) ^ α / (t - Real.cos γ) := by
    rw [norm_oscAmplitudeUpper α β (by linarith [ht.1]) (by linarith [ht.1, hcos.2]) ht.1.ne',
      abs_sub_comm 1 t, abs_of_pos ht1_pos, abs_of_pos htp1_pos, abs_of_pos htc_pos]
    have htp1_le : (t + 1) ^ β ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) hβ0
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.rpow_nonneg ht1_pos.le α) htp1_le) htc_pos.le
  have hs_pos := (oscS_lt_one_and_oscA_pos hγ0 hγπ ht.1 ht_ub).1
  have hA_ge : 1 / 4 ≤ oscA γ t := by
    have hs_le : oscS γ t ≤ 3 / 4 := by
      rw [oscS_def]
      have hden : 0 < 2 * (t - Real.cos γ) := by linarith [ht.1, hcos.2]
      have hsq1 : (t - 1) ^ 2 ≤ (1 - Real.cos γ) / 4 := by
        nlinarith [ht.1, ht.2, hc_nn, hcos.2]
      rw [div_le_iff₀ hden]; linarith [ht.1, ht.2, hsq1]
    rw [oscA_def]
    linarith [Real.log_le_sub_one_of_pos hs_pos, hs_le]
  have h_amp_exp : (t - 1) ^ α / (t - Real.cos γ) ≤
      15 * γ ^ (2 * α) * Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t := by
    have h_exp : Real.exp (-(α + 1) * oscA γ t) = (oscS γ t) ^ (α + 1) := by
      rw [oscA_def, neg_mul_neg, mul_comm, Real.rpow_def_of_pos hs_pos]
    have htp1_half : (t + 1) / 2 ≤ 5 / 4 := by
      have : 1 - Real.cos γ ≤ 1 := by linarith [hc_nn]
      linarith [ht.2]
    have h2tp1 : 2 * ((t + 1) / 2) ^ (-α) ≤ 5 / 2 := by
      have h1 : ((t + 1) / 2) ^ (-α) ≤ (5 / 4 : ℝ) ^ (-α) :=
        Real.rpow_le_rpow (by linarith) htp1_half (by linarith)
      have h2 : (5 / 4 : ℝ) ^ (-α) ≤ 5 / 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -α ≤ 1)).trans_eq
          (Real.rpow_one _)
      linarith
    have htc_ge : γ ^ 2 / 5 ≤ t - Real.cos γ := by linarith [ht.1]
    have htc_a : (t - Real.cos γ) ^ α ≤ 5 * γ ^ (2 * α) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) htc_ge hα0
      have h2 : (γ ^ 2 / 5) ^ α = ((5 : ℝ) ^ (-α)) * γ ^ (2 * α) := by
        rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ0.le,
          show ((2 : ℕ) : ℝ) * α = 2 * α by push_cast; ring, mul_comm]
      have h3 : (5 : ℝ) ^ (-α) ≤ 5 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -α ≤ 1)).trans_eq
          (Real.rpow_one 5)
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hγ0.le _)))
    have h_num_ge : 4 * (t - Real.cos γ) ≤ 3 * (t ^ 2 - 2 * t * Real.cos γ + 1) := by
      have hid : 3 * (t ^ 2 - 2 * t * Real.cos γ + 1) - 4 * (t - Real.cos γ) =
          3 * (t - 1) ^ 2 + 6 * (t - 1) * (1 - Real.cos γ) +
            2 * ((1 - Real.cos γ) - 2 * (t - 1)) := by ring
      nlinarith [ht.1, ht.2, h1c]
    have h_num_pos : 0 < t ^ 2 - 2 * t * Real.cos γ + 1 := by nlinarith [ht.1, hcos.2]
    have h_id : (t - 1) ^ α / (t - Real.cos γ) =
        2 * ((t + 1) / 2) ^ (-α) * (t - Real.cos γ) ^ α *
          ((t - Real.cos γ) / (t ^ 2 - 2 * t * Real.cos γ + 1)) *
          Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t := by
      have hr1 : (t - 1) ^ (α + 1) = (t - 1) ^ α * (t - 1) :=
        Real.rpow_add_one ht1_pos.ne' α
      have hr2 : (t + 1) ^ (α + 1) = (t + 1) ^ α * (t + 1) :=
        Real.rpow_add_one htp1_pos.ne' α
      have hr3 : (t - Real.cos γ) ^ (α + 1) = (t - Real.cos γ) ^ α * (t - Real.cos γ) :=
        Real.rpow_add_one htc_pos.ne' α
      have hr4 : (2 : ℝ) ^ (α + 1) = 2 ^ α * 2 :=
        Real.rpow_add_one two_ne_zero α
      have hr5 : ((t + 1) / 2) ^ (-α) = 2 ^ α / (t + 1) ^ α := by
        rw [Real.div_rpow htp1_pos.le two_pos.le, Real.rpow_neg htp1_pos.le,
          Real.rpow_neg two_pos.le, inv_div_inv]
      have hden_nn : 0 ≤ 2 * (t - Real.cos γ) := (mul_pos two_pos htc_pos).le
      have hnum_nn : 0 ≤ t ^ 2 - 1 := by nlinarith [ht.1]
      rw [h_exp, oscS_def, oscNegDerivA_def,
        Real.div_rpow hnum_nn hden_nn,
        Real.mul_rpow two_pos.le htc_pos.le,
        show t ^ 2 - 1 = (t - 1) * (t + 1) by ring,
        Real.mul_rpow ht1_pos.le htp1_pos.le,
        hr1, hr2, hr3, hr4, hr5]
      field_simp [(Real.rpow_pos_of_pos two_pos α).ne',
        (Real.rpow_pos_of_pos ht1_pos α).ne',
        (Real.rpow_pos_of_pos htp1_pos α).ne',
        (Real.rpow_pos_of_pos htc_pos α).ne',
        ht1_pos.ne', htp1_pos.ne', htc_pos.ne', h_num_pos.ne']
      exact (div_self (by linarith)).symm
    rw [h_id]
    have h_rat : (t - Real.cos γ) / (t ^ 2 - 2 * t * Real.cos γ + 1) ≤ 3 / 4 :=
      (div_le_iff₀ h_num_pos).mpr (by linarith)
    have h_pre : 2 * ((t + 1) / 2) ^ (-α) * (t - Real.cos γ) ^ α *
        ((t - Real.cos γ) / (t ^ 2 - 2 * t * Real.cos γ + 1)) ≤
        (5 / 2) * (5 * γ ^ (2 * α)) * (3 / 4) := by
      have hpos2 : 0 ≤ (t - Real.cos γ) ^ α := Real.rpow_nonneg htc_pos.le α
      have hpos3 : 0 ≤ (t - Real.cos γ) / (t ^ 2 - 2 * t * Real.cos γ + 1) :=
        div_nonneg htc_pos.le h_num_pos.le
      exact mul_le_mul (mul_le_mul h2tp1 htc_a hpos2 (by norm_num)) h_rat hpos3 (by positivity)
    have h_exp_neg_pos : 0 ≤ Real.exp (-(α + 1) * oscA γ t) := (Real.exp_pos _).le
    have h_nd_pos : 0 ≤ oscNegDerivA γ t := (oscNegDerivA_pos hγ0 hγπ ht.1).le
    calc 2 * ((t + 1) / 2) ^ (-α) * (t - Real.cos γ) ^ α *
          ((t - Real.cos γ) / (t ^ 2 - 2 * t * Real.cos γ + 1)) *
          Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t
        ≤ ((5 / 2) * (5 * γ ^ (2 * α)) * (3 / 4)) *
            Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_pre h_exp_neg_pos) h_nd_pos
      _ ≤ 15 * γ ^ (2 * α) * Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t := by
          have h10 : (5 / 2 : ℝ) * (5 * γ ^ (2 * α)) * (3 / 4) ≤ 15 * γ ^ (2 * α) := by
            nlinarith [Real.rpow_nonneg hγ0.le (2 * α)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 h_exp_neg_pos)
            h_nd_pos
  have h_inv_w := norm_oscWUpper_sub_inv_le_abs hγ0 hγπ ht.1 ht_ub u
  rw [hup, norm_div, norm_mul, norm_pow]
  have h_pow_w : γ ^ p ≤ ‖oscWUpper γ t‖ ^ (2 * p) := norm_oscWUpper_pow_ge hγ0 hγπ hts p
  have h_div_w : ‖oscAmplitudeUpper α β γ t‖ /
      (‖oscWUpper γ t‖ ^ (2 * p) * ‖oscWUpper γ t - (u : ℂ)‖) =
      (‖oscAmplitudeUpper α β γ t‖ / γ ^ p) *
        (γ ^ p / ‖oscWUpper γ t‖ ^ (2 * p)) * ‖oscWUpper γ t - (u : ℂ)‖⁻¹ := by
    have hw_pos : 0 < ‖oscWUpper γ t‖ :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hγ0) (sqrt_le_norm_oscWUpper hγ0 hγπ hts)
    field_simp [hγ0.ne', (pow_pos hγ0 p).ne', hw_pos.ne']
  rw [h_div_w]
  have h_w1 : γ ^ p / ‖oscWUpper γ t‖ ^ (2 * p) ≤ 1 :=
    (div_le_one (lt_of_lt_of_le (pow_pos hγ0 p) h_pow_w)).mpr h_pow_w
  have h_nd_nn : 0 ≤ oscNegDerivA γ t := (oscNegDerivA_pos hγ0 hγπ ht.1).le
  have h_step1 : (‖oscAmplitudeUpper α β γ t‖ / γ ^ p) *
      (γ ^ p / ‖oscWUpper γ t‖ ^ (2 * p)) * ‖oscWUpper γ t - (u : ℂ)‖⁻¹ ≤
      oscTipP α γ p * (Real.exp (-(α + 1) * oscA γ t) * (Real.sqrt (oscA γ t + γ) + |u|) /
        (|oscA γ t - u ^ 2| + γ) * oscNegDerivA γ t) := by
    have h1 : (‖oscAmplitudeUpper α β γ t‖ / γ ^ p) * (γ ^ p / ‖oscWUpper γ t‖ ^ (2 * p)) ≤
        (15 * γ ^ (2 * α) * Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t) / γ ^ p :=
      (mul_le_mul_of_nonneg_left h_w1 (by positivity)).trans (by
        rw [mul_one]; exact div_le_div_of_nonneg_right (hamp_le.trans h_amp_exp) (by positivity))
    exact (mul_le_mul h1 h_inv_w (by positivity) (by positivity)).trans_eq
      (by dsimp [oscTipP]; ring)
  refine h_step1.trans (mul_le_mul_of_nonneg_left ?_ hP_nn)
  by_cases hAu : oscA γ t ≤ 2 * u ^ 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hAu h)]
    have h_pt_cau := tip_kernel_pointwise_bound hα1 hγ0 hγπ hA_ge (u := u)
    calc (Real.exp (-(α + 1) * oscA γ t) * (Real.sqrt (oscA γ t + γ) + |u|) /
            (|oscA γ t - u ^ 2| + γ)) * oscNegDerivA γ t
        ≤ (16 * Real.exp (-(α + 1) * oscA γ t) +
            (if 1 / 8 ≤ u ^ 2 then
              5 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) / (|oscA γ t - u ^ 2| + γ)
            else 0)) * oscNegDerivA γ t :=
          mul_le_mul_of_nonneg_right h_pt_cau h_nd_nn
      _ = 16 * oscTipGExp α γ t + oscTipGCau α γ u t := by
          dsimp [oscTipGExp, oscTipGCau]; split_ifs <;> ring
  · push Not at hAu
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hAu.not_ge), add_zero]
    have h_ge2 : Real.exp (-(α + 1) * oscA γ t) * (Real.sqrt (oscA γ t + γ) + |u|) /
        (|oscA γ t - u ^ 2| + γ) ≤ 16 * Real.exp (-(α + 1) * oscA γ t) :=
      tip_kernel_pointwise_ge_two_u_sq hγ0 hγπ hA_ge hAu.le
    exact (mul_le_mul_of_nonneg_right h_ge2 h_nd_nn).trans_eq (by dsimp [oscTipGExp]; ring)

private theorem norm_oscRemainderKernel_near_one_right_tip_eps {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) ((1 + (1 - Real.cos γ) / 2) - 1)) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
    ‖∫ t in (1 + ε₀)..(1 + (1 - Real.cos γ) / 2), oscUpperLimit F t‖ ≤
      2300 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) +
        (if γ ≤ 1 then 150 else 0) / ((β + 1) * γ ^ (p + 3)) := by
  intro F
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have h1c : 0 < 1 - Real.cos γ := by linarith [hcos.2]
  have h1c_le1 : 1 - Real.cos γ ≤ 1 := by linarith
  have h1c_le_δ : 1 - Real.cos γ ≤ Real.sqrt (1 - Real.cos γ) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hα : -1 < α := hβ.trans_le hβα
  have hα1 : 0 < α + 1 := by linarith
  have hP_nn : 0 ≤ oscTipP α γ p := by dsimp [oscTipP]; positivity
  set b_end := 1 + (1 - Real.cos γ) / 2
  have ha1 : 1 < 1 + ε₀ := by linarith [hε₀.1]
  have hab : 1 + ε₀ ≤ b_end := by linarith [hε₀.2]
  have hb_ub : b_end ≤ 1 + Real.sqrt (1 - Real.cos γ) := by
    dsimp [b_end]; linarith [h1c_le_δ]
  have h_cont_exp : ContinuousOn (oscTipGExp α γ) (Set.Icc (1 + ε₀) b_end) :=
    ContinuousOn.mul (ContinuousOn.rexp (ContinuousOn.const_mul (fun t ht ↦
      (hasDerivAt_oscA hγ0 hγπ (by linarith [ht.1, ha1])).continuousAt.continuousWithinAt) _))
      (oscNegDerivA_continuousOn hγ0 hγπ ha1)
  have h_cont_cau : ContinuousOn (oscTipGCau α γ u) (Set.Icc (1 + ε₀) b_end) := by
    by_cases hu2 : 1 / 8 ≤ u ^ 2
    · have h_eq : oscTipGCau α γ u = fun t ↦
          5 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) *
            (oscNegDerivA γ t / (|oscA γ t - u ^ 2| + γ)) := by
        ext t; exact ite_eq_left hu2
      rw [h_eq]
      exact ContinuousOn.const_mul (ContinuousOn.div (oscNegDerivA_continuousOn hγ0 hγπ ha1)
        (ContinuousOn.add (ContinuousOn.abs (ContinuousOn.sub
          (fun t ht ↦ (hasDerivAt_oscA hγ0 hγπ
            (by linarith [ht.1, ha1])).continuousAt.continuousWithinAt)
          continuousOn_const))
          continuousOn_const) fun t _ ↦
            (by linarith [abs_nonneg (oscA γ t - u ^ 2), hγ0] :
              |oscA γ t - u ^ 2| + γ ≠ 0)) _
    · have h_eq : oscTipGCau α γ u = fun _ ↦ (0 : ℝ) := by
        ext t; exact ite_eq_right hu2
      rw [h_eq]
      exact continuousOn_const
  have h_int_exp_i : IntervalIntegrable (oscTipGExp α γ) volume (1 + ε₀) b_end :=
    h_cont_exp.intervalIntegrable_of_Icc hab
  have h_int_cau_i : IntervalIntegrable (oscTipGCau α γ u) volume (1 + ε₀) b_end :=
    h_cont_cau.intervalIntegrable_of_Icc hab
  have h_int_ind : IntervalIntegrable
      (fun t ↦ if oscA γ t ≤ 2 * u ^ 2 then oscTipGCau α γ u t else 0)
      volume (1 + ε₀) b_end := by
    have hmeas_A : Measurable (oscA γ) := by
      have h_eq : oscA γ = fun t ↦ -Real.log ((t ^ 2 - 1) / (2 * (t - Real.cos γ))) := by
        ext t; rw [oscA_def, oscS_def]
      rw [h_eq]
      exact (Real.measurable_log.comp
        (((measurable_id.pow_const 2).sub measurable_const).div
          (measurable_const.mul (measurable_id.sub measurable_const)))).neg
    have hs : MeasurableSet {t : ℝ | oscA γ t ≤ 2 * u ^ 2} :=
      measurableSet_le hmeas_A measurable_const
    have h_eq_fn : (fun t ↦ if oscA γ t ≤ 2 * u ^ 2 then oscTipGCau α γ u t else 0) =
        ({t : ℝ | oscA γ t ≤ 2 * u ^ 2}.indicator (oscTipGCau α γ u)) := by
      ext t; by_cases h : oscA γ t ≤ 2 * u ^ 2 <;> simp [h]
    rw [h_eq_fn]
    exact ⟨h_int_cau_i.1.indicator hs, h_int_cau_i.2.indicator hs⟩
  have h_int_maj : IntervalIntegrable (oscTipMaj α γ p u) volume (1 + ε₀) b_end :=
    (h_int_exp_i.const_mul 16).add h_int_ind |>.const_mul (oscTipP α γ p)
  have h_norm_le : ‖∫ t in (1 + ε₀)..b_end, oscUpperLimit F t‖ ≤
      ∫ t in (1 + ε₀)..b_end, oscTipMaj α γ p u t :=
    intervalIntegral.norm_integral_le_of_norm_le hab (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b_end)] with t htb htm
      exact norm_oscUpperLimit_near_one_right_tip_pt hγ0 hγπ hβ hβα hα0 p u
        ⟨by linarith [htm.1, ha1], lt_of_le_of_ne htm.2 htb⟩) h_int_maj
  have h_int_exp := tip_exp_integral_le hγ0 hγπ hα1 ha1 hab hb_ub
  have h_ind_le : (∫ t in (1 + ε₀)..b_end,
      if oscA γ t ≤ 2 * u ^ 2 then oscTipGCau α γ u t else 0) ≤
      if 1 / 8 ≤ u ^ 2 then
        10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log ((u ^ 2 + γ) / γ)
      else 0 := by
    let ind_cau := fun t ↦ if oscA γ t ≤ 2 * u ^ 2 then oscTipGCau α γ u t else 0
    by_cases h_exists : ∃ t ∈ Set.Icc (1 + ε₀) b_end, oscA γ t ≤ 2 * u ^ 2
    · obtain ⟨t₀, ht₀_mem, ht₀_A⟩ := h_exists
      let S := Set.Icc (1 + ε₀) b_end ∩ {t | oscA γ t ≤ 2 * u ^ 2}
      have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem, ht₀_A⟩
      have hS_bdd : BddBelow S := ⟨1 + ε₀, fun _ hx ↦ hx.1.1⟩
      set t₁ := sInf S
      have ht₁_mem : t₁ ∈ Set.Icc (1 + ε₀) b_end :=
        ⟨le_csInf hS_ne fun _ hx ↦ hx.1.1, (csInf_le hS_bdd ⟨ht₀_mem, ht₀_A⟩).trans ht₀_mem.2⟩
      have ht₁_A : oscA γ t₁ ≤ 2 * u ^ 2 := by
        by_contra! hgt
        have hcont : ContinuousAt (oscA γ) t₁ :=
          (hasDerivAt_oscA hγ0 hγπ (by linarith [ht₁_mem.1])).continuousAt
        obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont (oscA γ t₁ - 2 * u ^ 2)
          (by linarith)
        obtain ⟨y, hy_S, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₁ hδ₀)
        have h_dist : dist y t₁ < δ₀ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hy_S))]; linarith
        have h_fdist : dist (oscA γ y) (oscA γ t₁) < oscA γ t₁ - 2 * u ^ 2 := hball h_dist
        rw [Real.dist_eq] at h_fdist
        have h_low : -(oscA γ t₁ - 2 * u ^ 2) < oscA γ y - oscA γ t₁ :=
          (abs_lt.mp h_fdist).1
        have hyA : oscA γ y ≤ 2 * u ^ 2 := hy_S.2
        linarith only [h_low, hyA]
      have h_anti := oscA_antitoneOn (b := b_end) hγ0 hγπ ha1
      have h_sub_le : ∀ t ∈ Set.Icc t₁ b_end, oscA γ t ≤ 2 * u ^ 2 := fun t ht ↦
        (h_anti ht₁_mem ⟨by linarith [ht₁_mem.1, ht.1], ht.2⟩ ht.1).trans ht₁_A
      have hi_left := h_int_ind.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hab]; exact ht₁_mem))
      have hi_right := h_int_ind.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hab]; exact ht₁_mem) Set.right_mem_uIcc)
      have h_int_left_zero : (∫ t in (1 + ε₀)..t₁, ind_cau t) = 0 := by
        refine intervalIntegral.integral_zero_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₁)] with t hne htm
        rw [Set.uIoc_of_le ht₁_mem.1] at htm
        have ht_lt : t < t₁ := lt_of_le_of_ne htm.2 hne
        have hnot_A : ¬ oscA γ t ≤ 2 * u ^ 2 := fun hA ↦
          ht_lt.not_ge (csInf_le hS_bdd ⟨⟨htm.1.le, ht_lt.le.trans ht₁_mem.2⟩, hA⟩)
        exact ite_eq_right_iff.mpr (fun hA ↦ absurd hA hnot_A)
      have h_int_right_eq : (∫ t in t₁..b_end, ind_cau t) =
          ∫ t in t₁..b_end, oscTipGCau α γ u t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le ht₁_mem.2] at ht
        exact ite_eq_left_iff.mpr (fun hA ↦ absurd (h_sub_le t ht) hA)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right, h_int_left_zero,
        zero_add, h_int_right_eq]
      dsimp [oscTipGCau]; split_ifs with hu2
      · rw [intervalIntegral.integral_const_mul]
        have hcau := tip_cauchy_integral_le hγ0 hγπ (by linarith [ht₁_mem.1]) ht₁_mem.2
          hb_ub u h_sub_le
        calc 5 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) *
              ∫ t in t₁..b_end, oscNegDerivA γ t / (|oscA γ t - u ^ 2| + γ)
            ≤ 5 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) *
                (2 * Real.log ((u ^ 2 + γ) / γ)) :=
              mul_le_mul_of_nonneg_left hcau (by positivity)
          _ = 10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log ((u ^ 2 + γ) / γ) := by ring
      · simp
    · push Not at h_exists
      have h_zero : (∫ t in (1 + ε₀)..b_end, ind_cau t) = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hab] at ht
        exact ite_eq_right_iff.mpr (fun hA ↦ absurd hA (not_le_of_gt (h_exists t ht)))
      rw [h_zero]; split_ifs
      · have hlog_nn : 0 ≤ Real.log ((u ^ 2 + γ) / γ) :=
          Real.log_nonneg ((one_le_div hγ0).mpr (by linarith [sq_nonneg u]))
        positivity
      · exact le_rfl
  have h_maj_le : (∫ t in (1 + ε₀)..b_end, oscTipMaj α γ p u t) ≤
      2300 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) +
        (if γ ≤ 1 then 150 else 0) / ((β + 1) * γ ^ (p + 3)) := by
    have h_eq : (∫ t in (1 + ε₀)..b_end, oscTipMaj α γ p u t) =
        oscTipP α γ p * (16 * (∫ t in (1 + ε₀)..b_end, oscTipGExp α γ t) +
          (∫ t in (1 + ε₀)..b_end,
            if oscA γ t ≤ 2 * u ^ 2 then oscTipGCau α γ u t else 0)) := by
      dsimp [oscTipMaj]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (h_int_exp_i.const_mul 16) h_int_ind,
        intervalIntegral.integral_const_mul]
    rw [h_eq]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left h_int_exp (by norm_num)) h_ind_le) hP_nn).trans ?_
    have h16_32 : (16 : ℝ) * (1 / (α + 1)) ≤ 32 / (α + 1) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hα1.le
    refine (mul_le_mul_of_nonneg_left (add_le_add h16_32 le_rfl) hP_nn).trans ?_
    simpa [oscTipP] using tip_tail_bound hγ0 hγπ hβ hβα hα0 p u
  exact h_norm_le.trans h_maj_le

private theorem norm_oscRemainderKernel_near_one_right_tip_le {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
    ‖∫ t in (1 : ℝ)..(1 + (1 - Real.cos γ) / 2), oscUpperLimit F t‖ ≤
      2300 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) +
        (if γ ≤ 1 then 150 else 0) / ((β + 1) * γ ^ (p + 3)) := by
  intro F
  obtain ⟨hcos, hc_nn, h1c, hδ_le1, h1c_le_δ⟩ := osc_near_one_cos_bounds hγ0 hγπ
  have hα : -1 < α := hβ.trans_le hβα
  set b_end := 1 + (1 - Real.cos γ) / 2
  have hb_gt1 : 1 < b_end := by dsimp [b_end]; linarith [h1c]
  have hi_slit :
      IntervalIntegrable (oscUpperLimit F) volume 1 (Real.cos γ + 4 * Real.exp 1) := by
    simpa only [pow_one] using
      (intervalIntegrable_oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ hα hα0 hβ (by linarith)
        (2 * p) le_rfl u).2.2.2
  have hord4_le : b_end ≤ Real.cos γ + 4 * Real.exp 1 := by
    have := Real.exp_one_gt_two; dsimp [b_end]; linarith [h1c_le_δ, hδ_le1, hc_nn]
  have hi_sub : IntervalIntegrable (oscUpperLimit F) volume 1 b_end :=
    hi_slit.mono_set (by
      rw [Set.uIcc_of_le hb_gt1.le, Set.uIcc_of_le (by linarith [hδ_le1, Real.exp_one_gt_two,
        hc_nn] : (1 : ℝ) ≤ Real.cos γ + 4 * Real.exp 1)]
      exact Set.Icc_subset_Icc le_rfl hord4_le)
  have hc := intervalIntegral.continuousOn_primitive_interval' (μ := volume) hi_sub.symm
    (Set.left_mem_uIcc (a := b_end) (b := 1))
  have hlim : Tendsto (fun ε₀ : ℝ ↦ (1 : ℝ) + ε₀) (𝓝[>] 0) (𝓝[Set.uIcc b_end 1] 1) := by
    have hlim0 : Tendsto (fun ε₀ : ℝ ↦ (1 : ℝ) + ε₀) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((continuousAt_id : ContinuousAt id (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds)
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hb_gt1)),
      self_mem_nhdsWithin] with ε₀ (hlt : ε₀ < b_end - 1) (h0 : 0 < ε₀)
    rw [Set.uIcc_of_ge hb_gt1.le]
    exact ⟨by linarith only [h0], by linarith only [hlt]⟩
  have ht_int : Tendsto (fun ε₀ : ℝ ↦ ∫ t in (1 + ε₀)..b_end, oscUpperLimit F t) (𝓝[>] 0)
      (𝓝 (∫ t in (1 : ℝ)..b_end, oscUpperLimit F t)) := by
    have h1 := ((hc 1 Set.right_mem_uIcc).tendsto.comp hlim).neg
    have h2 : (-∫ t in b_end..(1 : ℝ), oscUpperLimit F t) =
        ∫ t in (1 : ℝ)..b_end, oscUpperLimit F t := by
      rw [intervalIntegral.integral_symm 1 b_end, neg_neg]
    exact (h2 ▸ h1).congr fun ε₀ ↦ (intervalIntegral.integral_symm b_end (1 + ε₀)).symm
  refine le_of_tendsto (ht_int.norm) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hb_gt1)),
    self_mem_nhdsWithin] with ε₀ (hlt : ε₀ < b_end - 1) (h0 : 0 < ε₀)
  exact norm_oscRemainderKernel_near_one_right_tip_eps hγ0 hγπ hβ hβα hα0 p u ⟨h0, hlt⟩

/-- **Lemma 10** (`\label{Lem:Cp+u}`): uniform bound
`‖oscRemainderKernel α β γ p u‖ ≤ oscCPlus α β γ p` for all `u : ℝ` when `0 < γ ≤ π / 2` and
`-1 < β ≤ α ≤ 0`. -/
theorem norm_oscRemainderKernel_le {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    ‖oscRemainderKernel α β γ p u‖ ≤ oscCPlus α β γ p := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨hcos, hc_nn, _, hδ_le1, h1c_le_δ⟩ := osc_near_one_cos_bounds hγ0 hγπ
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hβ1 : 0 < β + 1 := by linarith
  obtain ⟨ε, _, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  let F : ℂ → ℂ := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
  have hi :
      IntervalIntegrable (oscUpperLimit F) volume (-4 * Real.exp 1 + Real.cos γ) (-1) ∧
        IntervalIntegrable (oscUpperLimit F) volume (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∧
          IntervalIntegrable (oscUpperLimit F) volume (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∧
            IntervalIntegrable (oscUpperLimit F) volume 1 (Real.cos γ + 4 * Real.exp 1) := by
    simpa only [pow_one] using
      intervalIntegrable_oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ hα hα0 hβ hβ0
        (2 * p) le_rfl u
  have hsplit1 : (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 : ℝ), oscUpperLimit F t) =
      (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - Real.sqrt (Real.cos γ + 1)),
        oscUpperLimit F t) +
      (∫ t in (-1 - Real.sqrt (Real.cos γ + 1))..(-1 : ℝ), oscUpperLimit F t) := by
    have hm : (-1 - Real.sqrt (Real.cos γ + 1)) ∈
        Set.uIcc (-4 * Real.exp 1 + Real.cos γ) (-1 : ℝ) := by
      rw [Set.uIcc_of_le (by linarith [hord1.1, hord1.2])]
      exact ⟨hord1.1.le, by linarith [Real.sqrt_nonneg (Real.cos γ + 1)]⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi.1.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
      (hi.1.mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))).symm
  have hsplit2 : (∫ t in (-1 : ℝ)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t) =
      (∫ t in (-1 : ℝ)..(1 - Real.sqrt 3), oscUpperLimit F t) +
      (∫ t in (1 - Real.sqrt 3)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t) := by
    have hm : (1 - Real.sqrt 3) ∈ Set.uIcc (-1 : ℝ) (Real.cos γ - Real.sin γ ^ 2 / 8) := by
      rw [Set.uIcc_of_le (by linarith [hord2.1, hord2.2])]
      exact ⟨by linarith [hord2.1], hord2.2.le⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi.2.1.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
      (hi.2.1.mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))).symm
  have hsplit3 : (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 : ℝ), oscUpperLimit F t) =
      (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(Real.cos (γ / 2)), oscUpperLimit F t) +
      (∫ t in (Real.cos (γ / 2))..(1 : ℝ), oscUpperLimit F t) := by
    have hm : Real.cos (γ / 2) ∈ Set.uIcc (Real.cos γ + Real.sin γ ^ 2 / 8) (1 : ℝ) := by
      rw [Set.uIcc_of_le (by linarith [hord3.1, hord3.2])]
      exact ⟨hord3.1.le, by linarith [hord3.2]⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi.2.2.1.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
      (hi.2.2.1.mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))).symm
  have hsplit4 : (∫ t in (1 : ℝ)..(Real.cos γ + 4 * Real.exp 1), oscUpperLimit F t) =
      (∫ t in (1 : ℝ)..(1 + (1 - Real.cos γ) / 2), oscUpperLimit F t) +
      (∫ t in (1 + (1 - Real.cos γ) / 2)..(1 + Real.sqrt (1 - Real.cos γ)),
        oscUpperLimit F t) +
      (∫ t in (1 + Real.sqrt (1 - Real.cos γ))..(Real.cos γ + 4 * Real.exp 1),
        oscUpperLimit F t) := by
    have hm1 : (1 + (1 - Real.cos γ) / 2) ∈
        Set.uIcc (1 : ℝ) (Real.cos γ + 4 * Real.exp 1) := by
      rw [Set.uIcc_of_le (by linarith [hord4.1, hord4.2])]
      exact ⟨by linarith, by linarith [h1c_le_δ, hδ_le1, Real.exp_one_gt_two, hc_nn]⟩
    have hm2 : (1 + Real.sqrt (1 - Real.cos γ)) ∈
        Set.uIcc (1 : ℝ) (Real.cos γ + 4 * Real.exp 1) := by
      rw [Set.uIcc_of_le (by linarith [hord4.1, hord4.2])]
      exact ⟨by linarith [Real.sqrt_nonneg (1 - Real.cos γ)], hord4.2.le⟩
    have hi_a := hi.2.2.2.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm2)
    have hi_b := hi.2.2.2.mono_set (Set.uIcc_subset_uIcc hm2 Set.right_mem_uIcc)
    have hm1' : (1 + (1 - Real.cos γ) / 2) ∈
        Set.uIcc (1 : ℝ) (1 + Real.sqrt (1 - Real.cos γ)) := by
      rw [Set.uIcc_of_le (by linarith [Real.sqrt_nonneg (1 - Real.cos γ)])]
      exact ⟨by linarith, by linarith [h1c_le_δ]⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi_a.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm1'))
        (hi_a.mono_set (Set.uIcc_subset_uIcc hm1' Set.right_mem_uIcc))]
  have harcs := norm_oscRemainderKernel_arcs_le hγ0 hγπ hβ hβα hα0 p u
  have hneg1 := norm_oscRemainderKernel_near_neg_one_le hγ0 hγπ hβ hβα hα0 p u
  have hmid := norm_oscRemainderKernel_away_middle_le hγ0 hγπ hβ hβα hα0 p u
  have hout := norm_oscRemainderKernel_away_outer_le hγ0 hγπ hβ hβα hα0 p u
  have hone_l := norm_oscRemainderKernel_near_one_left_le hγ0 hγπ hβ hβα hα0 p u
  have hone_rm := norm_oscRemainderKernel_near_one_right_mid_le hγ0 hγπ hβ hβα hα0 p u
  have hone_rt := norm_oscRemainderKernel_near_one_right_tip_le hγ0 hγπ hβ hβα hα0 p u
  have h_tri : ‖oscRemainderKernel α β γ p u‖ ≤
      (‖∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)‖ +
        ‖∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)‖) +
      (‖∫ t in (-1 - Real.sqrt (Real.cos γ + 1))..(-1 : ℝ), oscUpperLimit F t‖ +
        ‖∫ t in (-1 : ℝ)..(1 - Real.sqrt 3), oscUpperLimit F t‖) +
      (‖∫ t in (1 - Real.sqrt 3)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t‖ +
        ‖∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(Real.cos (γ / 2)), oscUpperLimit F t‖) +
      (‖∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - Real.sqrt (Real.cos γ + 1)),
          oscUpperLimit F t‖ +
        ‖∫ t in (1 + Real.sqrt (1 - Real.cos γ))..(Real.cos γ + 4 * Real.exp 1),
          oscUpperLimit F t‖) +
      ‖∫ t in (Real.cos (γ / 2))..(1 : ℝ), oscUpperLimit F t‖ +
      ‖∫ t in (1 + (1 - Real.cos γ) / 2)..(1 + Real.sqrt (1 - Real.cos γ)),
        oscUpperLimit F t‖ +
      ‖∫ t in (1 : ℝ)..(1 + (1 - Real.cos γ) / 2), oscUpperLimit F t‖ := by
    rw [oscRemainderKernel_def]
    change ‖oscKeyholeIntegral γ F‖ ≤ _
    rw [oscKeyholeIntegral_def, hsplit1, hsplit2, hsplit3, hsplit4]
    set a_out := ∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)
    set a_cen := ∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)
    set s1_a := ∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - Real.sqrt (Real.cos γ + 1)),
      oscUpperLimit F t
    set s1_b := ∫ t in (-1 - Real.sqrt (Real.cos γ + 1))..(-1 : ℝ), oscUpperLimit F t
    set s2_a := ∫ t in (-1 : ℝ)..(1 - Real.sqrt 3), oscUpperLimit F t
    set s2_b := ∫ t in (1 - Real.sqrt 3)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t
    set s3_a := ∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(Real.cos (γ / 2)), oscUpperLimit F t
    set s3_b := ∫ t in (Real.cos (γ / 2))..(1 : ℝ), oscUpperLimit F t
    set s4_a := ∫ t in (1 : ℝ)..(1 + (1 - Real.cos γ) / 2), oscUpperLimit F t
    set s4_b := ∫ t in (1 + (1 - Real.cos γ) / 2)..(1 + Real.sqrt (1 - Real.cos γ)),
      oscUpperLimit F t
    set s4_c := ∫ t in (1 + Real.sqrt (1 - Real.cos γ))..(Real.cos γ + 4 * Real.exp 1),
      oscUpperLimit F t
    have h1 := norm_add_le (a_out + (s1_a + s1_b) + (s2_a + s2_b) - a_cen + (s3_a + s3_b))
      (s4_a + s4_b + s4_c)
    have h2 := norm_add_le (a_out + (s1_a + s1_b) + (s2_a + s2_b) - a_cen) (s3_a + s3_b)
    have h3 := norm_sub_le (a_out + (s1_a + s1_b) + (s2_a + s2_b)) a_cen
    have h4 := norm_add_le (a_out + (s1_a + s1_b)) (s2_a + s2_b)
    have h5 := norm_add_le a_out (s1_a + s1_b)
    have h6 := norm_add_le s1_a s1_b
    have h7 := norm_add_le s2_a s2_b
    have h8 := norm_add_le s3_a s3_b
    have h9 := norm_add_le (s4_a + s4_b) s4_c
    have h10 := norm_add_le s4_a s4_b
    linarith
  have h_num1 : 3 * Real.pi / 64 + Real.pi ^ 2 / 256 ≤ 1 / 4 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h_tip_extra :
      165 / ((β + 1) * γ ^ (p + 3)) + (if γ ≤ 1 then 150 else 0) / ((β + 1) * γ ^ (p + 3)) ≤
        315 / ((β + 1) * γ ^ (p + 3)) := by
    have h_num : (165 : ℝ) + (if γ ≤ 1 then 150 else 0) ≤ 315 := by split_ifs <;> norm_num
    rw [← add_div]
    exact div_le_div_of_nonneg_right h_num (by positivity)
  have h_rem_extra :
      315 / ((β + 1) * γ ^ (p + 3)) ≤
        112 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
          ((β + 1) * γ ^ (p + 3)) := by
    have hsq3pi : 3 ≤ Real.sqrt (3 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have hexp_ge : 1 ≤ (4 * Real.exp 1 + 1) ^ (α + 1) :=
      Real.one_le_rpow (by linarith [Real.exp_one_gt_two]) (by linarith)
    have hnum : (315 : ℝ) ≤ 112 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) := by
      have h1 : (336 : ℝ) ≤ 112 * Real.sqrt (3 * Real.pi) := by linarith
      nlinarith
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have h_out_comb :
      (3 * Real.pi / 64 + Real.pi ^ 2 / 256) *
          (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
            ((β + 1) * γ ^ (p + 3))) +
        (165 / ((β + 1) * γ ^ (p + 3)) +
          (if γ ≤ 1 then 150 else 0) / ((β + 1) * γ ^ (p + 3))) ≤
      128 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
        ((β + 1) * γ ^ (p + 3)) := by
    have h1 : (3 * Real.pi / 64 + Real.pi ^ 2 / 256) * 64 ≤ 16 := by linarith
    have h_out1 : (3 * Real.pi / 64 + Real.pi ^ 2 / 256) *
        (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
          ((β + 1) * γ ^ (p + 3))) ≤
        16 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
          ((β + 1) * γ ^ (p + 3)) := by
      rw [show (3 * Real.pi / 64 + Real.pi ^ 2 / 256) *
            (64 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
              ((β + 1) * γ ^ (p + 3))) =
          ((3 * Real.pi / 64 + Real.pi ^ 2 / 256) * 64) *
            Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
            ((β + 1) * γ ^ (p + 3)) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (by positivity)) (by positivity)
    have h128 :
        16 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
            ((β + 1) * γ ^ (p + 3)) +
          112 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
            ((β + 1) * γ ^ (p + 3)) =
        128 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) /
          ((β + 1) * γ ^ (p + 3)) := by ring
    linarith [h_out1, h_tip_extra, h_rem_extra, h128]
  have h_sum_tip :
      48 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) +
        2300 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) ≤
      9280 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) := by
    rw [← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num) (Real.rpow_nonneg hγ0.le _)) (by positivity)
  dsimp only [F] at h_tri
  dsimp only at hneg1 hmid hout hone_l hone_rm hone_rt
  rw [oscCPlus_def, add_div]
  linarith [h_tri, harcs, hneg1, hmid, hout, hone_l, hone_rm, hone_rt, h_out_comb, h_sum_tip]

end Papers.arxiv_2508_04520
end
end
