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


public import Papers.arxiv_2508_04520.OscillatoryBounds
public import Papers.arxiv_2508_04520.OscillatoryRegion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuity of the Oscillatory Remainder Kernel and Amplitude Bound

Proves continuity of `oscRemainderKernel α β γ p` on `ℝ` and the explicit bound
`oscCPlus α β γ 0 / (2 * π)` on
`‖oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)‖`
(`\label{Eq:I2juer}`) under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 4: Continuity of `oscRemainderKernel` and Amplitude Bound -/

private theorem continuous_arc_integral {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (p : ℕ) (f : ℝ → ℂ) (hcont_f : Continuous f) (hcont_d : Continuous (deriv f))
    (hmem : ∀ θ ∈ Set.Ioo 0 Real.pi, f θ ∈ oscUpperHalf)
    (hw1 : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 < ‖oscW γ (f θ)‖)
    (hw2 : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ u : ℝ, 1 < ‖oscW γ (f θ) - (u : ℂ)‖)
    (C : ℝ) (hC : 0 ≤ C)
    (hamp : ∀ θ ∈ Set.Ioo 0 Real.pi, ‖deriv f θ * oscAmplitude α β γ (f θ)‖ ≤ C) :
    Continuous (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
      deriv f θ * (oscAmplitude α β γ (f θ) /
        ((oscW γ (f θ)) ^ (2 * p) * (oscW γ (f θ) - (u : ℂ))))) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ C)
    (fun u ↦ ?_) (fun u ↦ ?_) intervalIntegrable_const ?_
  · rw [Set.uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ContinuousOn.aestronglyMeasurable (fun θ hθ ↦ ?_) measurableSet_Ioo
    have hup := hmem θ hθ
    have hw_ne : oscW γ (f θ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw1 θ hθ])
    have hwu_ne : oscW γ (f θ) - (u : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw2 θ hθ u])
    have hdw : ContinuousAt (fun t ↦ oscW γ (f t)) θ :=
      (((differentiableOn_oscW hγ0 hlt).continuousOn.continuousWithinAt hup).continuousAt
        (isOpen_oscUpperHalf.mem_nhds hup)).comp hcont_f.continuousAt
    have hda : ContinuousAt (fun t ↦ oscAmplitude α β γ (f t)) θ :=
      (((differentiableOn_oscAmplitude α β γ).continuousOn.continuousWithinAt hup).continuousAt
        (isOpen_oscUpperHalf.mem_nhds hup)).comp hcont_f.continuousAt
    exact (hcont_d.continuousAt.mul
      (hda.div ((hdw.pow (2 * p)).mul (hdw.sub continuousAt_const))
        (mul_ne_zero (pow_ne_zero (2 * p) hw_ne) hwu_ne))).continuousWithinAt
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ0 hθpi hθm
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθm
    have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨lt_of_le_of_ne hθm.1.le (Ne.symm hθ0), lt_of_le_of_ne hθm.2 hθpi⟩
    have hden : 1 ≤ ‖(oscW γ (f θ)) ^ (2 * p) * (oscW γ (f θ) - (u : ℂ))‖ := by
      rw [norm_mul, norm_pow]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hw1 θ hθ).le) (hw2 θ hθ u).le
    rw [← mul_div_assoc, norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) hC ((hamp θ hθ).trans (le_mul_of_one_le_right hC hden))
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ0 hθpi hθm
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθm
    have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨lt_of_le_of_ne hθm.1.le (Ne.symm hθ0), lt_of_le_of_ne hθm.2 hθpi⟩
    have hw_ne : oscW γ (f θ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw1 θ hθ])
    refine Continuous.const_mul (Continuous.div continuous_const
      (Continuous.mul continuous_const (continuous_const.sub Complex.continuous_ofReal))
      fun u ↦ ?_) _
    have hne : oscW γ (f θ) - (u : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw2 θ hθ u])
    exact mul_ne_zero (pow_ne_zero (2 * p) hw_ne) hne

private theorem continuous_slit_const {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα0 : α ≤ 0) (hβ0 : β ≤ 0) (p : ℕ) {a b : ℝ} (hab : a ≤ b)
    (h_av : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1)
    (hts : ∀ t ∈ Set.Ioo a b, t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
      Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
      Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
      Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1))
    (haway : ∀ t ∈ Set.Ioo a b,
      t ∈ Set.Ioc (1 + Real.sqrt (1 - Real.cos γ)) (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Icc (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Icc (-4 * Real.exp 1 + Real.cos γ) (-1 - Real.sqrt (Real.cos γ + 1)) ∪
        Set.Icc (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2)))
    (hi_all : ∀ u : ℝ, IntervalIntegrable
      (oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ))))) volume a b)
    {c1 c2 cc : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hcc : 0 < cc)
    (hb1 : ∀ t ∈ Set.Ioo a b, c1 ≤ |1 - t|) (hb2 : ∀ t ∈ Set.Ioo a b, c2 ≤ |t + 1|)
    (hbc : ∀ t ∈ Set.Ioo a b, cc ≤ |t - Real.cos γ|) :
    Continuous (fun u : ℝ ↦ ∫ t in a..b,
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
  let M : ℝ := c1 ^ α * c2 ^ β / cc / (γ ^ p * (γ / (2 * Real.sqrt (3 * Real.pi))))
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ M)
    (fun u ↦ by rw [Set.uIoc_of_le hab]; exact (hi_all u).aestronglyMeasurable)
    (fun u ↦ ?_) intervalIntegrable_const ?_
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb htm
    rw [Set.uIoc_of_le hab] at htm
    have ht : t ∈ Set.Ioo a b := ⟨htm.1, lt_of_le_of_ne htm.2 htb⟩
    obtain ⟨ht1, htc, ht2⟩ := h_av t ht
    have him := (abs_im_oscWUpper_gt_away_from_endpoints hγ0 hγπ (haway t ht)).le
    have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
    refine (norm_oscUpperLimit_F_le hγ0 hγπ ht1 htc ht2 (hts t ht) p u (by positivity)
      (him.trans him_wu)).trans ?_
    exact div_le_div_of_nonneg_right (div_le_div₀ (by positivity)
      (mul_le_mul (Real.rpow_le_rpow_of_nonpos hc1 (hb1 t ht) hα0)
        (Real.rpow_le_rpow_of_nonpos hc2 (hb2 t ht) hβ0) (by positivity) (by positivity))
      hcc (hbc t ht)) (by positivity)
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb htm
    rw [Set.uIoc_of_le hab] at htm
    obtain ⟨ht1, htc, ht2⟩ := h_av t ⟨htm.1, lt_of_le_of_ne htm.2 htb⟩
    have him := oscWUpper_im_ne_zero hγ0 hγπ ht1 htc ht2
    have hw_ne : oscWUpper γ t ≠ 0 := fun h0 ↦ him (by simp [h0])
    have hcongr : (fun u : ℝ ↦ oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) = fun u : ℝ ↦
        oscAmplitudeUpper α β γ t / ((oscWUpper γ t) ^ (2 * p) * (oscWUpper γ t - (u : ℂ))) := by
      ext u; simpa using oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ ht1 htc ht2 (2 * p) 1 u
    rw [hcongr]
    refine Continuous.div continuous_const
      (Continuous.mul continuous_const (continuous_const.sub Complex.continuous_ofReal)) fun u ↦
        mul_ne_zero (pow_ne_zero (2 * p) hw_ne) fun h0 ↦
          him (by simpa using congrArg Complex.im h0)

private theorem continuous_slit_rpow {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (p : ℕ) {a b c s K : ℝ} (hab : a ≤ b) (hs : -1 < s)
    (h_av : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1)
    (hi_all : ∀ u : ℝ, IntervalIntegrable
      (oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ))))) volume a b)
    (hbd : ∀ u : ℝ, ∀ t ∈ Set.Ioo a b,
      ‖oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t‖ ≤ K * |t - c| ^ s) :
    Continuous (fun u : ℝ ↦ ∫ t in a..b,
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
  have hi_abs : IntervalIntegrable (fun x : ℝ ↦ |x| ^ s) volume (a - c) (b - c) :=
    ((intervalIntegral.intervalIntegrable_cpow' (a := a - c) (b := b - c) (r := (s : ℂ))
      (by simpa using hs)).norm).congr fun x _ ↦ by
        rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]
  have hi_dom : IntervalIntegrable (fun t : ℝ ↦ K * |t - c| ^ s) volume a b := by
    simpa [sub_add_cancel] using (hi_abs.comp_sub_right c).const_mul K
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun t ↦ K * |t - c| ^ s)
    (fun u ↦ by rw [Set.uIoc_of_le hab]; exact (hi_all u).aestronglyMeasurable)
    (fun u ↦ ?_) hi_dom ?_
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb htm
    rw [Set.uIoc_of_le hab] at htm; exact hbd u t ⟨htm.1, lt_of_le_of_ne htm.2 htb⟩
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb htm
    rw [Set.uIoc_of_le hab] at htm
    obtain ⟨ht1, htc, ht2⟩ := h_av t ⟨htm.1, lt_of_le_of_ne htm.2 htb⟩
    have him := oscWUpper_im_ne_zero hγ0 hγπ ht1 htc ht2
    have hw_ne : oscWUpper γ t ≠ 0 := fun h0 ↦ him (by simp [h0])
    have hcongr : (fun u : ℝ ↦ oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) = fun u : ℝ ↦
        oscAmplitudeUpper α β γ t / ((oscWUpper γ t) ^ (2 * p) * (oscWUpper γ t - (u : ℂ))) := by
      ext u; simpa using oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ ht1 htc ht2 (2 * p) 1 u
    rw [hcongr]
    refine Continuous.div continuous_const
      (Continuous.mul continuous_const (continuous_const.sub Complex.continuous_ofReal)) fun u ↦
        mul_ne_zero (pow_ne_zero (2 * p) hw_ne) fun h0 ↦
          him (by simpa using congrArg Complex.im h0)

private theorem continuous_oscRemainder_s1 {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hβ : -1 < β) (hα0 : α ≤ 0) (hβ0 : β ≤ 0) (p : ℕ)
    (hord1 : -4 * Real.exp 1 + Real.cos γ < -1 - Real.sqrt (Real.cos γ + 1) ∧
      -1 - Real.sqrt (Real.cos γ + 1) < -1 - 0)
    (hi_slit : ∀ u : ℝ, IntervalIntegrable
      (oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))))
      volume (-4 * Real.exp 1 + Real.cos γ) (-1)) :
    Continuous (fun u : ℝ ↦
      ∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 : ℝ),
        oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
          ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hsq_ge1 : 1 ≤ Real.sqrt (Real.cos γ + 1) := Real.le_sqrt_of_sq_le (by linarith)
  let m := -1 - Real.sqrt (Real.cos γ + 1)
  have hm : m ∈ Set.uIcc (-4 * Real.exp 1 + Real.cos γ) (-1 : ℝ) := by
    rw [Set.uIcc_of_le (by linarith [hord1.1, hord1.2])]
    exact ⟨hord1.1.le, by linarith [Real.sqrt_nonneg (Real.cos γ + 1)]⟩
  have hc_a : Continuous (fun u : ℝ ↦ ∫ t in (-4 * Real.exp 1 + Real.cos γ)..m,
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) :=
    continuous_slit_const hγ0 hγπ hα0 hβ0 p hord1.1.le
      (fun t ht ↦ ⟨by linarith [ht.2, hsq_ge1], by linarith [ht.2, hsq_ge1, hc_nn],
        by linarith [ht.2, hsq_ge1]⟩)
      (fun t ht ↦ Or.inr ⟨ht.1.le, by linarith [ht.2, hsq_ge1]⟩)
      (fun t ht ↦ Or.inl (Or.inr ⟨ht.1.le, ht.2.le⟩))
      (fun u ↦ (hi_slit u).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
      zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (fun t ht ↦ by rw [abs_of_pos (by linarith [ht.2, hsq_ge1])]; linarith [ht.2, hsq_ge1])
      (fun t ht ↦ by rw [abs_of_neg (by linarith [ht.2, hsq_ge1])]; linarith [ht.2, hsq_ge1])
      (fun t ht ↦ by rw [abs_of_neg (by linarith [ht.2, hsq_ge1, hc_nn])]; linarith [ht.2,
        hsq_ge1, hc_nn])
  have hc_b : Continuous (fun u : ℝ ↦ ∫ t in m..(-1 : ℝ),
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
    let K : ℝ := 74 * Real.pi * (Real.pi - γ) * 2 /
      (Real.sqrt (β + 1) * (1 - Real.cos γ) * γ ^ (p + 1))
    refine continuous_slit_rpow hγ0 hγπ p (c := (-1 : ℝ)) (K := K)
      (by linarith [Real.sqrt_nonneg (Real.cos γ + 1)])
      (by linarith : -1 < (β - 1) / 2)
      (fun t ht ↦ ⟨ht.2.ne, by linarith [ht.2, hcos.1], by linarith [ht.2]⟩)
      (fun u ↦ (hi_slit u).mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))
      fun u t ht ↦ ?_
    have ht_neg : t ∈ Set.Ico (-1 - Real.sqrt (Real.cos γ + 1)) (-1) ∪
        Set.Ioc (-1) (1 - Real.sqrt 3) := Or.inl ⟨ht.1.le, ht.2⟩
    have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
        Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
      Or.inr ⟨by linarith [hord1.1, ht.1], ht.2⟩
    have him := abs_im_oscWUpper_ge_near_neg_one hγ0 hγπ hβ ht_neg
    have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
    have h1t_pos : 0 < |1 - t| := by rw [abs_of_pos (by linarith [ht.2])]; linarith [ht.2]
    have htp1_pos : 0 < |t - (-1 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr ht.2.ne)
    have htc_pos : 0 < |t - Real.cos γ| := by
      rw [abs_of_neg (by linarith [ht.2, hc_nn])]; linarith [ht.2, hc_nn]
    have h1t_rpow : |1 - t| ^ (α - (β + 1) / 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
      rw [abs_of_pos (by linarith [ht.2])]; linarith [ht.2]
    have htc_ge : 1 - Real.cos γ ≤ |t - Real.cos γ| := by
      rw [abs_of_neg (by linarith [ht.2, hc_nn])]; linarith [ht.2, hc_nn]
    have htc_rpow : |t - Real.cos γ| ^ ((β - 1) / 2) ≤ (1 - Real.cos γ)⁻¹ := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by linarith [hcos.2]) htc_ge
        (by linarith : (β - 1) / 2 ≤ 0)
      have h2 := Real.rpow_le_rpow_of_exponent_ge (x := 1 - Real.cos γ) (by linarith [hcos.2])
        (by linarith [hc_nn]) (by linarith : (-1 : ℝ) ≤ (β - 1) / 2)
      rw [Real.rpow_neg_one] at h2
      exact h1.trans h2
    have h2_rpow : (2 : ℝ) ^ ((β + 1) / 2) ≤ 2 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith : (β + 1) / 2 ≤ 1)
    have hq_pos : 0 < |(t - 1) / (2 * (t - Real.cos γ))| := by
      rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos]
      exact div_pos (by rwa [abs_sub_comm]) (mul_pos two_pos htc_pos)
    have hden_pos : 0 < γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) *
        |(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) * |t + 1| ^ ((β + 1) / 2) := by
      have : 0 < |t + 1| := by simpa [sub_neg_eq_add] using htp1_pos
      exact mul_pos (mul_pos (div_pos (mul_pos hγ0 (Real.sqrt_pos.mpr (by linarith)))
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [Real.pi_pos])))
        (Real.rpow_pos_of_pos hq_pos _)) (Real.rpow_pos_of_pos this _)
    refine (norm_oscUpperLimit_F_le hγ0 hγπ ht.2.ne (by linarith [ht.2, hc_nn])
      (by linarith [ht.2]) hts p u hden_pos (him.trans him_wu)).trans ?_
    have htp1_eq : |t + 1| = |t - (-1 : ℝ)| := by ring_nf
    rw [htp1_eq]
    have hexp_eq : |1 - t| ^ α * |t - (-1 : ℝ)| ^ β / |t - Real.cos γ| /
        (|(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) * |t - (-1 : ℝ)| ^ ((β + 1) / 2)) =
        (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) *
          |t - Real.cos γ| ^ ((β - 1) / 2) * |t - (-1 : ℝ)| ^ ((β - 1) / 2) := by
      have h1 : |1 - t| ^ α = |1 - t| ^ (α - (β + 1) / 2) * |1 - t| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_add h1t_pos]; congr 1; ring
      have h2 : |t - (-1 : ℝ)| ^ β =
          |t - (-1 : ℝ)| ^ ((β - 1) / 2) * |t - (-1 : ℝ)| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_add htp1_pos]; congr 1; ring
      have h3 : |t - Real.cos γ| ^ ((β - 1) / 2) =
          |t - Real.cos γ|⁻¹ * |t - Real.cos γ| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_neg_one |t - Real.cos γ|, ← Real.rpow_add htc_pos]; congr 1; ring
      rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos, abs_sub_comm t 1,
        Real.div_rpow h1t_pos.le (by positivity), Real.mul_rpow two_pos.le htc_pos.le, h1, h2, h3]
      field_simp [(Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos htc_pos _).ne',
        (Real.rpow_pos_of_pos htp1_pos _).ne', (Real.rpow_pos_of_pos h1t_pos _).ne']
    have h_alg : |1 - t| ^ α * |t - (-1 : ℝ)| ^ β / |t - Real.cos γ| /
        (γ ^ p * (γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) *
          |(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) *
          |t - (-1 : ℝ)| ^ ((β + 1) / 2))) =
        (74 * Real.pi * (Real.pi - γ) / (Real.sqrt (β + 1) * γ ^ (p + 1))) *
          (|1 - t| ^ α * |t - (-1 : ℝ)| ^ β / |t - Real.cos γ| /
            (|(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) *
              |t - (-1 : ℝ)| ^ ((β + 1) / 2))) := by
      rw [pow_succ]; field_simp [hγ0.ne', (by linarith [Real.pi_pos] : Real.pi - γ ≠ 0),
        (Real.sqrt_pos.mpr (by linarith : 0 < β + 1)).ne', (pow_pos hγ0 p).ne']
    rw [h_alg, hexp_eq]
    have hprod_le : (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) *
        |t - Real.cos γ| ^ ((β - 1) / 2) ≤ 2 * (1 - Real.cos γ)⁻¹ := by
      have h1 : (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) ≤ 2 * 1 :=
        mul_le_mul h2_rpow h1t_rpow (by positivity) (by norm_num)
      exact (mul_le_mul h1 htc_rpow (by positivity) (by norm_num)).trans_eq (by ring)
    have hmul_l := mul_le_mul_of_nonneg_left hprod_le
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 74) Real.pi_pos.le)
        (sub_nonneg.mpr (by linarith [Real.pi_pos] : γ ≤ Real.pi)))
        (mul_nonneg (Real.sqrt_nonneg (β + 1)) (pow_nonneg hγ0.le (p + 1))))
    have hmul_r := mul_le_mul_of_nonneg_right hmul_l
      (by positivity : 0 ≤ |t - (-1 : ℝ)| ^ ((β - 1) / 2))
    rw [← mul_assoc]
    exact hmul_r.trans_eq (by
      dsimp [K]
      field_simp [(by linarith [hcos.2] : 1 - Real.cos γ ≠ 0),
        (Real.sqrt_pos.mpr (by linarith : 0 < β + 1)).ne', hγ0.ne', (pow_pos hγ0 (p + 1)).ne'])
  exact (hc_a.add hc_b).congr fun u ↦ intervalIntegral.integral_add_adjacent_intervals
    ((hi_slit u).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
    ((hi_slit u).mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))

private theorem continuous_oscRemainder_s2 {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hβ : -1 < β) (hα0 : α ≤ 0) (hβ0 : β ≤ 0) (p : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hord2 : -1 + ε < 1 - Real.sqrt 3 ∧ 1 - Real.sqrt 3 < Real.cos γ - Real.sin γ ^ 2 / 8)
    (hi_slit : ∀ u : ℝ, IntervalIntegrable
      (oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))))
      volume (-1) (Real.cos γ - Real.sin γ ^ 2 / 8)) :
    Continuous (fun u : ℝ ↦
      ∫ t in (-1 : ℝ)..(Real.cos γ - Real.sin γ ^ 2 / 8),
        oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
          ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 7 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  let m := 1 - Real.sqrt 3
  have hm : m ∈ Set.uIcc (-1 : ℝ) (Real.cos γ - Real.sin γ ^ 2 / 8) := by
    rw [Set.uIcc_of_le (by linarith [hord2.1, hord2.2])]
    exact ⟨by linarith [hord2.1], hord2.2.le⟩
  have hc_a : Continuous (fun u : ℝ ↦ ∫ t in (-1 : ℝ)..m,
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
    let K : ℝ := 74 * Real.pi * (Real.pi - γ) * 4 / (Real.sqrt (β + 1) * γ ^ (p + 1))
    refine continuous_slit_rpow hγ0 hγπ p (c := (-1 : ℝ)) (K := K) (by linarith [hord2.1, hε0])
      (by linarith : -1 < (β - 1) / 2)
      (fun t ht ↦ ⟨ht.1.ne', by linarith [ht.2, hc_nn], by linarith [ht.2, hs3_pos]⟩)
      (fun u ↦ (hi_slit u).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
      fun u t ht ↦ ?_
    have ht_neg : t ∈ Set.Ico (-1 - Real.sqrt (Real.cos γ + 1)) (-1) ∪
        Set.Ioc (-1) (1 - Real.sqrt 3) := Or.inr ⟨ht.1, ht.2.le⟩
    have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
        Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
      Or.inl (Or.inr ⟨ht.1, by linarith [ht.2, hord2.2]⟩)
    have him := abs_im_oscWUpper_ge_near_neg_one hγ0 hγπ hβ ht_neg
    have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
    have h1t_pos : 0 < |1 - t| := by
      rw [abs_of_pos (by linarith [ht.2, hs3_pos])]; linarith [ht.2, hs3_pos]
    have htp1_pos : 0 < |t - (-1 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr ht.1.ne')
    have htc_pos : 0 < |t - Real.cos γ| := by
      rw [abs_of_neg (by linarith [ht.2, hc_nn])]; linarith [ht.2, hc_nn]
    have h1t_rpow : |1 - t| ^ (α - (β + 1) / 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
      rw [abs_of_pos (by linarith [ht.2, hs3_pos])]; linarith [ht.2, hs3_gt1]
    have htc_ge : Real.sqrt 3 - 1 ≤ |t - Real.cos γ| := by
      rw [abs_of_neg (by linarith [ht.2, hc_nn])]; linarith [ht.2, hc_nn]
    have htc_rpow : |t - Real.cos γ| ^ ((β - 1) / 2) ≤ 2 := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by linarith [hs3_gt1]) htc_ge
        (by linarith : (β - 1) / 2 ≤ 0)
      have h2 := Real.rpow_le_rpow_of_exponent_ge (x := Real.sqrt 3 - 1) (by linarith [hs3_gt1])
        (by linarith [hs3_lt]) (by linarith : (-1 : ℝ) ≤ (β - 1) / 2)
      rw [Real.rpow_neg_one] at h2
      have h3 : (Real.sqrt 3 - 1)⁻¹ = (Real.sqrt 3 + 1) / 2 := by
        rw [inv_eq_one_div, div_eq_div_iff (by linarith) two_ne_zero]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact h1.trans (h2.trans (by rw [h3]; linarith [hs3_lt]))
    have h2_rpow : (2 : ℝ) ^ ((β + 1) / 2) ≤ 2 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith : (β + 1) / 2 ≤ 1)
    have hq_pos : 0 < |(t - 1) / (2 * (t - Real.cos γ))| := by
      rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos]
      exact div_pos (by rwa [abs_sub_comm]) (mul_pos two_pos htc_pos)
    have hden_pos : 0 < γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) *
        |(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) * |t + 1| ^ ((β + 1) / 2) := by
      have : 0 < |t + 1| := by simpa [sub_neg_eq_add] using htp1_pos
      exact mul_pos (mul_pos (div_pos (mul_pos hγ0 (Real.sqrt_pos.mpr (by linarith)))
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [Real.pi_pos])))
        (Real.rpow_pos_of_pos hq_pos _)) (Real.rpow_pos_of_pos this _)
    refine (norm_oscUpperLimit_F_le hγ0 hγπ ht.1.ne' (by linarith [ht.2, hc_nn])
      (by linarith [ht.2, hs3_pos]) hts p u hden_pos (him.trans him_wu)).trans ?_
    have htp1_eq : |t + 1| = |t - (-1 : ℝ)| := by ring_nf
    rw [htp1_eq]
    have hexp_eq : |1 - t| ^ α * |t - (-1 : ℝ)| ^ β / |t - Real.cos γ| /
        (|(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) * |t - (-1 : ℝ)| ^ ((β + 1) / 2)) =
        (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) *
          |t - Real.cos γ| ^ ((β - 1) / 2) * |t - (-1 : ℝ)| ^ ((β - 1) / 2) := by
      have h1 : |1 - t| ^ α = |1 - t| ^ (α - (β + 1) / 2) * |1 - t| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_add h1t_pos]; congr 1; ring
      have h2 : |t - (-1 : ℝ)| ^ β =
          |t - (-1 : ℝ)| ^ ((β - 1) / 2) * |t - (-1 : ℝ)| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_add htp1_pos]; congr 1; ring
      have h3 : |t - Real.cos γ| ^ ((β - 1) / 2) =
          |t - Real.cos γ|⁻¹ * |t - Real.cos γ| ^ ((β + 1) / 2) := by
        rw [← Real.rpow_neg_one |t - Real.cos γ|, ← Real.rpow_add htc_pos]; congr 1; ring
      rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos, abs_sub_comm t 1,
        Real.div_rpow h1t_pos.le (by positivity), Real.mul_rpow two_pos.le htc_pos.le, h1, h2, h3]
      field_simp [(Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos htc_pos _).ne',
        (Real.rpow_pos_of_pos htp1_pos _).ne', (Real.rpow_pos_of_pos h1t_pos _).ne']
    have h_alg : |1 - t| ^ α * |t - (-1 : ℝ)| ^ β / |t - Real.cos γ| /
        (γ ^ p * (γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) *
          |(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) *
          |t - (-1 : ℝ)| ^ ((β + 1) / 2))) =
        (74 * Real.pi * (Real.pi - γ) / (Real.sqrt (β + 1) * γ ^ (p + 1))) *
          (|1 - t| ^ α * |t - (-1 : ℝ)| ^ β / |t - Real.cos γ| /
            (|(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) *
              |t - (-1 : ℝ)| ^ ((β + 1) / 2))) := by
      rw [pow_succ]; field_simp [hγ0.ne', (by linarith [Real.pi_pos] : Real.pi - γ ≠ 0),
        (Real.sqrt_pos.mpr (by linarith : 0 < β + 1)).ne', (pow_pos hγ0 p).ne']
    rw [h_alg, hexp_eq]
    have hprod_le : (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) *
        |t - Real.cos γ| ^ ((β - 1) / 2) ≤ 4 := by
      have h1 : (2 : ℝ) ^ ((β + 1) / 2) * |1 - t| ^ (α - (β + 1) / 2) ≤ 2 * 1 :=
        mul_le_mul h2_rpow h1t_rpow (by positivity) (by norm_num)
      exact (mul_le_mul h1 htc_rpow (by positivity) (by norm_num)).trans (by norm_num)
    have hmul_l := mul_le_mul_of_nonneg_left hprod_le
      (by positivity : 0 ≤ 74 * Real.pi * (Real.pi - γ) / (Real.sqrt (β + 1) * γ ^ (p + 1)))
    have hmul_r := mul_le_mul_of_nonneg_right hmul_l
      (by positivity : 0 ≤ |t - (-1 : ℝ)| ^ ((β - 1) / 2))
    rw [← mul_assoc]
    exact hmul_r.trans_eq (by dsimp [K]; ring)
  have hc_b : Continuous (fun u : ℝ ↦ ∫ t in m..(Real.cos γ - Real.sin γ ^ 2 / 8),
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) :=
    continuous_slit_const hγ0 hγπ hα0 hβ0 p hord2.2.le
      (fun t ht ↦ ⟨by linarith [ht.1, hord2.1, hε0], by linarith [ht.2, hsin_pos],
        by linarith [ht.2, hsin_pos, hcos.2]⟩)
      (fun t ht ↦ Or.inl (Or.inr ⟨by linarith [hord2.1, hε0, ht.1], ht.2.le⟩))
      (fun t ht ↦ Or.inl (Or.inl (Or.inr ⟨ht.1.le, ht.2.le⟩)))
      (fun u ↦ (hi_slit u).mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))
      (by linarith [hcos.2, hsin_pos] : 0 < 1 - Real.cos γ + Real.sin γ ^ 2 / 8)
      (by linarith : (0 : ℝ) < 1 / 4) hsin_pos
      (fun t ht ↦ by
        rw [abs_of_pos (by linarith [ht.2, hsin_pos, hcos.2])]
        linarith [ht.2, hsin_pos, hcos.2])
      (fun t ht ↦ by rw [abs_of_pos (by linarith [ht.1, hs3_lt])]; linarith [ht.1, hs3_lt])
      (fun t ht ↦ by rw [abs_of_neg (by linarith [ht.2, hsin_pos])]; linarith [ht.2])
  exact (hc_a.add hc_b).congr fun u ↦ intervalIntegral.integral_add_adjacent_intervals
    ((hi_slit u).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
    ((hi_slit u).mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))

private theorem continuous_oscRemainder_s3 {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ0 : β ≤ 0) (p : ℕ)
    (hord3 : Real.cos γ + Real.sin γ ^ 2 / 8 < Real.cos (γ / 2) ∧ Real.cos (γ / 2) < 1 - 0)
    (hi_slit : ∀ u : ℝ, IntervalIntegrable
      (oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))))
      volume (Real.cos γ + Real.sin γ ^ 2 / 8) 1) :
    Continuous (fun u : ℝ ↦
      ∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 : ℝ),
        oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
          ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hc2_ge : 1 / 2 < Real.cos (γ / 2) := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos ⟨by positivity,
      by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : γ / 2 < Real.pi / 3)
  have hc2_lt : Real.cos (γ / 2) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (by positivity : 0 < γ / 2)
  let m := Real.cos (γ / 2)
  have hm : m ∈ Set.uIcc (Real.cos γ + Real.sin γ ^ 2 / 8) (1 : ℝ) := by
    rw [Set.uIcc_of_le (by linarith [hord3.1, hord3.2])]
    exact ⟨hord3.1.le, by linarith [hord3.2]⟩
  have hc_a : Continuous (fun u : ℝ ↦ ∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..m,
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) :=
    continuous_slit_const hγ0 hγπ hα0 hβ0 p hord3.1.le
      (fun t ht ↦ ⟨by linarith [ht.1, hcos.1, hsin_pos], by linarith [ht.1, hsin_pos],
        by linarith [ht.2, hc2_lt]⟩)
      (fun t ht ↦ Or.inl (Or.inl (Or.inr ⟨ht.1.le, by linarith [ht.2, hc2_lt]⟩)))
      (fun t ht ↦ Or.inr ⟨ht.1.le, ht.2.le⟩)
      (fun u ↦ (hi_slit u).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
      (by linarith : 0 < 1 - Real.cos (γ / 2)) (by norm_num : (0 : ℝ) < 1) hsin_pos
      (fun t ht ↦ by rw [abs_of_pos (by linarith [ht.2, hc2_lt])]; linarith [ht.2])
      (fun t ht ↦ by
        rw [abs_of_pos (by linarith [ht.1, hc_nn, hsin_pos])]
        linarith [ht.1, hc_nn, hsin_pos])
      (fun t ht ↦ by rw [abs_of_pos (by linarith [ht.1, hsin_pos])]; linarith [ht.1])
  have hc_b : Continuous (fun u : ℝ ↦ ∫ t in m..(1 : ℝ),
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
    refine continuous_slit_rpow hγ0 hγπ p (c := (1 : ℝ))
      (K := 3 / (Real.sqrt (α + 1) * γ ^ p) *
        (2 ^ ((α + 1) / 2) * 1 * (2 ^ (1 - α) * γ ^ (α - 1))))
      hc2_lt.le (by linarith : -1 < (α - 1) / 2)
      (fun t ht ↦ ⟨by linarith [ht.1, hc2_ge], by linarith [ht.1, hord3.1, hsin_pos], ht.2.ne⟩)
      (fun u ↦ (hi_slit u).mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))
      fun u t ht ↦ ?_
    have ht_ico : t ∈ Set.Ico (Real.cos (γ / 2)) 1 := ⟨ht.1.le, ht.2⟩
    have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
        Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
      Or.inl (Or.inl (Or.inr ⟨by linarith [ht.1, hord3.1], ht.2⟩))
    have ht1 : t ≠ -1 := by linarith [ht.1, hc2_ge]
    have htc : t ≠ Real.cos γ := by linarith [ht.1, hord3.1, hsin_pos]
    have him := abs_im_oscWUpper_ge_near_one_left hγ0 hγπ hα ht_ico
    have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
    have htp1_ge : 1 ≤ |t + 1| := by
      rw [abs_of_pos (by linarith [ht.1, hc2_ge])]; linarith [ht.1, hc2_ge]
    have htp1_rpow : |t + 1| ^ (β - (α + 1) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos htp1_ge (by linarith)
    have htc_ge : γ ^ 2 / 4 ≤ |t - Real.cos γ| := by
      rw [abs_of_pos (by linarith [ht.1, hord3.1, hsin_pos])]
      exact (gamma_sq_div_four_le_cos_half_sub_cos hγ0 hγπ).trans (by linarith [ht.1])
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
    have htp1_pos : 0 < |t + 1| := by linarith
    have htc_pos : 0 < |t - Real.cos γ| := abs_pos.mpr (sub_ne_zero.mpr htc)
    have hq_pos : 0 < |(t + 1) / (2 * (t - Real.cos γ))| := by
      rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos]
      exact div_pos htp1_pos (mul_pos two_pos htc_pos)
    have hden_pos : 0 < (1 / 3 : ℝ) * Real.sqrt (α + 1) *
        |(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2) :=
      mul_pos (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith)))
        (Real.rpow_pos_of_pos hq_pos _))
        (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ht.2.ne)) _)
    refine (norm_oscUpperLimit_F_le hγ0 hγπ ht1 htc ht.2.ne hts p u hden_pos
      (him.trans him_wu)).trans ?_
    have hexp_eq : |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
        (|(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2)) =
        2 ^ ((α + 1) / 2) * |t + 1| ^ (β - (α + 1) / 2) *
          |t - Real.cos γ| ^ ((α - 1) / 2) * |t - 1| ^ ((α - 1) / 2) := by
      have h1 : |t + 1| ^ β = |t + 1| ^ (β - (α + 1) / 2) * |t + 1| ^ ((α + 1) / 2) := by
        rw [← Real.rpow_add htp1_pos]; congr 1; ring
      have h2 : |1 - t| ^ α = |t - 1| ^ ((α - 1) / 2) * |t - 1| ^ ((α + 1) / 2) := by
        rw [abs_sub_comm 1 t, ← Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr ht.2.ne))]
        congr 1; ring
      have h3 : |t - Real.cos γ| ^ ((α - 1) / 2) =
          |t - Real.cos γ|⁻¹ * |t - Real.cos γ| ^ ((α + 1) / 2) := by
        rw [← Real.rpow_neg_one |t - Real.cos γ|, ← Real.rpow_add htc_pos]; congr 1; ring
      rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos,
        Real.div_rpow htp1_pos.le (by positivity), Real.mul_rpow two_pos.le htc_pos.le, h1, h2, h3]
      field_simp [(Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos htc_pos _).ne',
        (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ht.2.ne)) _).ne',
        (Real.rpow_pos_of_pos htp1_pos _).ne']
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
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul_l (by positivity)
  exact (hc_a.add hc_b).congr fun u ↦ intervalIntegral.integral_add_adjacent_intervals
    ((hi_slit u).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
    ((hi_slit u).mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))

private theorem continuous_oscRemainder_s4 {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ0 : β ≤ 0) (p : ℕ)
    (hord4 : 1 + 0 < 1 + Real.sqrt (1 - Real.cos γ) ∧
      1 + Real.sqrt (1 - Real.cos γ) < Real.cos γ + 4 * Real.exp 1)
    (hi_slit : ∀ u : ℝ, IntervalIntegrable
      (oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))))
      volume 1 (Real.cos γ + 4 * Real.exp 1)) :
    Continuous (fun u : ℝ ↦
      ∫ t in (1 : ℝ)..(Real.cos γ + 4 * Real.exp 1),
        oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
          ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hδ : 0 < Real.sqrt (1 - Real.cos γ) := Real.sqrt_pos.mpr (by linarith [hcos.2])
  let m := 1 + Real.sqrt (1 - Real.cos γ)
  have hm : m ∈ Set.uIcc (1 : ℝ) (Real.cos γ + 4 * Real.exp 1) := by
    rw [Set.uIcc_of_le (by linarith [hord4.1, hord4.2])]
    exact ⟨by linarith [Real.sqrt_nonneg (1 - Real.cos γ)], hord4.2.le⟩
  have hc_a : Continuous (fun u : ℝ ↦ ∫ t in (1 : ℝ)..m,
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
    refine continuous_slit_rpow hγ0 hγπ p (c := (1 : ℝ))
      (K := 580 / (Real.sqrt (α + 1) * γ ^ (p + 1)) * (2 * (1 - Real.cos γ)⁻¹))
      (by linarith [Real.sqrt_nonneg (1 - Real.cos γ)])
      (by linarith : -1 < (α - 1) / 2)
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.1, hcos.2], ht.1.ne'⟩)
      (fun u ↦ (hi_slit u).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
      fun u t ht ↦ ?_
    have ht_ioc : t ∈ Set.Ioc 1 (1 + Real.sqrt (1 - Real.cos γ)) ∪
        Set.Ico (Real.cos (γ / 2)) 1 := Or.inl ⟨ht.1, ht.2.le⟩
    have hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
        Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) :=
      Or.inl (Or.inl (Or.inl ⟨ht.1, by linarith [ht.2, hord4.2]⟩))
    have ht1 : t ≠ -1 := by linarith [ht.1]
    have htc : t ≠ Real.cos γ := by linarith [ht.1, hcos.2]
    have him := abs_im_oscWUpper_ge_near_one hγ0 hγπ hα ht_ioc
    have him_wu : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
    have htp1_ge : 1 ≤ |t + 1| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    have htp1_rpow : |t + 1| ^ (β - (α + 1) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos htp1_ge (by linarith)
    have htc_ge : 1 - Real.cos γ ≤ |t - Real.cos γ| := by
      rw [abs_of_pos (by linarith [ht.1, hcos.2])]; linarith [ht.1]
    have h1c_pos : 0 < 1 - Real.cos γ := by linarith [hcos.2]
    have htc_pos : 0 < |t - Real.cos γ| := by linarith
    have htp1_pos : 0 < |t + 1| := by linarith [htp1_ge]
    have ht1_pos : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr ht.1.ne')
    have htc_rpow : |t - Real.cos γ| ^ ((α - 1) / 2) ≤ (1 - Real.cos γ)⁻¹ := by
      have h1 := Real.rpow_le_rpow_of_nonpos h1c_pos htc_ge (by linarith : (α - 1) / 2 ≤ 0)
      have h2 := Real.rpow_le_rpow_of_exponent_ge (x := 1 - Real.cos γ) h1c_pos
        (by linarith [hc_nn]) (by linarith : (-1 : ℝ) ≤ (α - 1) / 2)
      rw [Real.rpow_neg_one] at h2
      exact h1.trans h2
    have h2_rpow : (2 : ℝ) ^ ((α + 1) / 2) ≤ 2 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith : (α + 1) / 2 ≤ 1)
    have hq_pos : 0 < |(t + 1) / (2 * (t - Real.cos γ))| := by
      rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos]
      exact div_pos htp1_pos (mul_pos two_pos htc_pos)
    have hden_pos : 0 < γ * Real.sqrt (α + 1) / 580 *
        |(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2) :=
      mul_pos (mul_pos (div_pos (mul_pos hγ0 (Real.sqrt_pos.mpr (by linarith))) (by norm_num))
        (Real.rpow_pos_of_pos hq_pos _)) (Real.rpow_pos_of_pos ht1_pos _)
    refine (norm_oscUpperLimit_F_le hγ0 hγπ ht1 htc ht.1.ne' hts p u hden_pos
      (him.trans him_wu)).trans ?_
    have hexp_eq : |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
        (|(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2)) =
        (2 : ℝ) ^ ((α + 1) / 2) * |t + 1| ^ (β - (α + 1) / 2) *
          |t - Real.cos γ| ^ ((α - 1) / 2) * |t - 1| ^ ((α - 1) / 2) := by
      have h1 : |t + 1| ^ β = |t + 1| ^ (β - (α + 1) / 2) * |t + 1| ^ ((α + 1) / 2) := by
        rw [← Real.rpow_add htp1_pos]; congr 1; ring
      have h2 : |1 - t| ^ α = |t - 1| ^ ((α - 1) / 2) * |t - 1| ^ ((α + 1) / 2) := by
        rw [abs_sub_comm 1 t, ← Real.rpow_add ht1_pos]; congr 1; ring
      have h3 : |t - Real.cos γ| ^ ((α - 1) / 2) =
          |t - Real.cos γ|⁻¹ * |t - Real.cos γ| ^ ((α + 1) / 2) := by
        rw [← Real.rpow_neg_one |t - Real.cos γ|, ← Real.rpow_add htc_pos]; congr 1; ring
      rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos,
        Real.div_rpow htp1_pos.le (by positivity), Real.mul_rpow two_pos.le htc_pos.le, h1, h2, h3]
      field_simp [(Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos htc_pos _).ne',
        (Real.rpow_pos_of_pos ht1_pos _).ne', (Real.rpow_pos_of_pos htp1_pos _).ne']
    have h_alg : |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
        (γ ^ p * (γ * Real.sqrt (α + 1) / 580 *
          |(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2))) =
        (580 / (Real.sqrt (α + 1) * γ ^ (p + 1))) *
          (|1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| /
            (|(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2))) := by
      rw [pow_succ]; field_simp [hγ0.ne', (Real.sqrt_pos.mpr (by linarith : 0 < α + 1)).ne',
        (pow_pos hγ0 p).ne']
    rw [h_alg, hexp_eq]
    have hprod_le : (2 : ℝ) ^ ((α + 1) / 2) * |t + 1| ^ (β - (α + 1) / 2) *
        |t - Real.cos γ| ^ ((α - 1) / 2) ≤ 2 * (1 - Real.cos γ)⁻¹ := by
      have h1 : (2 : ℝ) ^ ((α + 1) / 2) * |t + 1| ^ (β - (α + 1) / 2) ≤ 2 * 1 :=
        mul_le_mul h2_rpow htp1_rpow (by positivity) (by norm_num)
      exact (mul_le_mul h1 htc_rpow (by positivity) (by norm_num)).trans_eq (by ring)
    have hmul_l := mul_le_mul_of_nonneg_left hprod_le
      (by positivity : 0 ≤ 580 / (Real.sqrt (α + 1) * γ ^ (p + 1)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul_l (by positivity)
  have hc_b : Continuous (fun u : ℝ ↦ ∫ t in m..(Real.cos γ + 4 * Real.exp 1),
      oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
        ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) :=
    continuous_slit_const hγ0 hγπ hα0 hβ0 p hord4.2.le
      (fun t ht ↦ ⟨by linarith [ht.1, hδ], by linarith [ht.1, hδ, hcos.2],
        by linarith [ht.1, hδ]⟩)
      (fun t ht ↦ Or.inl (Or.inl (Or.inl ⟨by linarith [ht.1, hδ], ht.2.le⟩)))
      (fun t ht ↦ Or.inl (Or.inl (Or.inl ⟨ht.1, ht.2.le⟩)))
      (fun u ↦ (hi_slit u).mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))
      hδ (by norm_num : (0 : ℝ) < 2) hδ
      (fun t ht ↦ by rw [abs_of_neg (by linarith [ht.1, hδ])]; linarith [ht.1])
      (fun t ht ↦ by rw [abs_of_pos (by linarith [ht.1, hδ])]; linarith [ht.1, hδ])
      (fun t ht ↦ by rw [abs_of_pos (by linarith [ht.1, hδ, hcos.2])]; linarith [ht.1, hcos.2])
  exact (hc_a.add hc_b).congr fun u ↦ intervalIntegral.integral_add_adjacent_intervals
    ((hi_slit u).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm))
    ((hi_slit u).mono_set (Set.uIcc_subset_uIcc hm Set.right_mem_uIcc))

/-- Continuity of `u ↦ oscRemainderKernel α β γ p u` on `ℝ` for `0 < γ ≤ π / 2` and
`-1 < β ≤ α ≤ 0`. -/
theorem continuous_oscRemainderKernel (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    Continuous (oscRemainderKernel α β γ p) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  obtain ⟨ε, hε0, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  have hcont_out : Continuous (oscOuterArcParam γ) := by
    rw [show oscOuterArcParam γ = fun θ : ℝ ↦
        (Real.cos γ : ℂ) + ((4 * Real.exp 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) from
      funext (oscOuterArcParam_def γ)]
    fun_prop
  have hcont_dout : Continuous (deriv (oscOuterArcParam γ)) := by
    rw [show deriv (oscOuterArcParam γ) =
        fun θ : ℝ ↦ Complex.I * ((4 * Real.exp 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by
      ext θ; exact deriv_oscOuterArcParam γ θ]
    fun_prop
  have hcont_cen : Continuous (oscCenterArcParam γ) := by
    rw [show oscCenterArcParam γ = fun θ : ℝ ↦
        (Real.cos γ : ℂ) + ((Real.sin γ ^ 2 / 8 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) from
      funext (oscCenterArcParam_def γ)]
    fun_prop
  have hcont_dcen : Continuous (deriv (oscCenterArcParam γ)) := by
    rw [show deriv (oscCenterArcParam γ) =
        fun θ : ℝ ↦ Complex.I * ((Real.sin γ ^ 2 / 8 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)) by
      ext θ; exact deriv_oscCenterArcParam γ θ]
    fun_prop
  have harc_out := continuous_arc_integral (α := α) (β := β) hγ0 hγπ p (oscOuterArcParam γ)
    hcont_out hcont_dout (fun _ hθ ↦ oscOuterArcParam_mem_oscUpperHalf hθ)
    (fun _ hθ ↦ one_lt_norm_oscW_oscOuterArcParam hγ0 hγπ hθ)
    (fun _ hθ u ↦ one_lt_norm_oscW_sub_oscOuterArcParam hγ0 hγπ hθ u) 1 zero_le_one fun θ _ ↦ by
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
  have harc_cen := continuous_arc_integral (α := α) (β := β) hγ0 hγπ p (oscCenterArcParam γ)
    hcont_cen hcont_dcen (fun _ hθ ↦ oscCenterArcParam_mem_oscUpperHalf hγ0 hlt hθ)
    (fun _ hθ ↦ one_lt_norm_oscW_oscCenterArcParam hγ0 hγπ hθ)
    (fun _ hθ u ↦ one_lt_norm_oscW_sub_oscCenterArcParam hγ0 hγπ hθ u)
    (24 * γ ^ (2 * α)) (by positivity) fun θ _ ↦ by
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
  have hi_slit (u : ℝ) := by
    simpa only [pow_one] using
      intervalIntegrable_oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ hα hα0 hβ hβ0
        (2 * p) le_rfl u
  have h_s1 := continuous_oscRemainder_s1 hγ0 hγπ hβ hα0 hβ0 p
    ⟨hord1.1, by linarith [hord1.2, hε0]⟩ (fun u ↦ (hi_slit u).1)
  have h_s2 := continuous_oscRemainder_s2 hγ0 hγπ hβ hα0 hβ0 p hε0 hord2
    (fun u ↦ (hi_slit u).2.1)
  have h_s3 := continuous_oscRemainder_s3 hγ0 hγπ hα hα0 hβ0 p
    ⟨hord3.1, by linarith [hord3.2, hε0]⟩ (fun u ↦ (hi_slit u).2.2.1)
  have h_s4 := continuous_oscRemainder_s4 hγ0 hγπ hα hα0 hβ0 p
    ⟨by linarith [hord4.1, hε0], hord4.2⟩ (fun u ↦ (hi_slit u).2.2.2)
  have h_eq : oscRemainderKernel α β γ p = fun u : ℝ ↦
      (∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ *
        (oscAmplitude α β γ (oscOuterArcParam γ θ) /
          ((oscW γ (oscOuterArcParam γ θ)) ^ (2 * p) *
            (oscW γ (oscOuterArcParam γ θ) - (u : ℂ))))) +
      (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 : ℝ),
        oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
          ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) +
      (∫ t in (-1 : ℝ)..(Real.cos γ - Real.sin γ ^ 2 / 8),
        oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
          ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) -
      (∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ *
        (oscAmplitude α β γ (oscCenterArcParam γ θ) /
          ((oscW γ (oscCenterArcParam γ θ)) ^ (2 * p) *
            (oscW γ (oscCenterArcParam γ θ) - (u : ℂ))))) +
      (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 : ℝ),
        oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
          ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) +
      (∫ t in (1 : ℝ)..(Real.cos γ + 4 * Real.exp 1),
        oscUpperLimit (fun z ↦ oscAmplitude α β γ z /
          ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) t) := by
    ext u; rw [oscRemainderKernel_def, oscKeyholeIntegral_def]
  rw [h_eq]
  exact ((((harc_out.add h_s1).add h_s2).sub harc_cen).add h_s3).add h_s4

/-- Uniform bound on `‖oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)‖`
by `oscCPlus α β γ 0 / (2 * π)` (`\label{Eq:I2juer}`). -/
theorem norm_oscAmplitude_div_deriv_oscW_le {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (u : ℝ) :
    ‖oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)‖ ≤
      oscCPlus α β γ 0 / (2 * Real.pi) := by
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  rw [oscAmplitude_div_deriv_oscW_eq_keyhole α β hγ0 hγπ hα hα0 hβ hβ0 u]
  have hk : oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ))) =
      oscRemainderKernel α β γ 0 u := by
    rw [oscRemainderKernel_def]
    simp only [Nat.mul_zero, pow_zero, one_mul]
  rw [hk, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (norm_oscRemainderKernel_le hγ0 hγπ hβ hβα hα0 0 u)
    (by positivity)

end Papers.arxiv_2508_04520

end
end
