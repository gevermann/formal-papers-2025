module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.OneLayerThreshold
public import Papers.arxiv_2501_04212.TwoLayerGrowth

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unified Growth Functional `F(R)` and Theorem 2.5

Formalizes the right-Lipschitz estimate at `R_c` (`twoLayerGrowthFunc_sub_at_criticalRadius_le`),
the unified growth functional `tumorGrowthFunc` (`F(R)`), `stationaryRadius` (`R_s`),
characterization of `IsOneLayerStationarySol`, the three-regime stationary classification
Theorem 2.5, and the two-sided linear slope estimate at `R_c`
(`tumorGrowthFunc_linear_at_criticalRadius`) for `arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 2 (`(2.14)`–`(2.25)`) and
  Section 3 (exponential convergence across the critical threshold `σ̄ = σ^*`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Right-Lipschitz Estimate of `F₂` at `R_c` -/

private lemma shellSolZero_sub_sigmaHat_ge_quad {f : ℝ → ℝ} {σ₀ σHat r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hr : 0 ≤ r) :
    (f σHat / 6) * r ^ 2 ≤ shellSolZero f σ₀ σHat r - σHat := by
  set v₀ := shellSolZero f σ₀ σHat
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hr
    ((by fun_prop : ContinuousOn (fun α : ℝ ↦ (f σHat / 3) * α) (Icc 0 r)
      ).intervalIntegrable_of_Icc hr)
    (((continuousOn_zeroVolterraRHS_shellSolZero hf σHat).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hr) fun α hα ↦ by
      rw [zeroVolterraRHS_def]
      have hc_u : ContinuousOn (fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (v₀ (α * u))) (Icc 0 1) :=
        (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
          ((continuousOn_shellSolZero hf σHat).comp
            (continuous_const.mul continuous_id).continuousOn fun u hu ↦ mul_nonneg hα.1 hu.1))
      have hin := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((by fun_prop : ContinuousOn (fun u : ℝ ↦ u ^ 2 * f σHat) (Icc 0 1)
          ).intervalIntegrable_of_Icc zero_le_one)
        (hc_u.intervalIntegrable_of_Icc zero_le_one) fun u (hu : u ∈ Icc 0 1) ↦ by
          have hge := shellSolZero_ge_sigmaHat hf hHat (mul_nonneg hα.1 hu.1)
          change u ^ 2 * f σHat ≤ u ^ 2 * fExt f σ₀ (shellSolZero f σ₀ σHat (α * u))
          rw [fExt_eq_of_ge (hHat.trans hge)]
          exact mul_le_mul_of_nonneg_left
            (hf.strictMonoOn.monotoneOn hHat (hHat.trans hge) hge) (sq_nonneg u)
      rw [intervalIntegral.integral_mul_const, integral_pow] at hin
      change f σHat / 3 * α ≤ α * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v₀ (α * u))
      nlinarith [hα.1]
  have heval : ∫ α in (0 : ℝ)..r, (f σHat / 3) * α = (f σHat / 6) * r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  dsimp [v₀]; rw [shellSolZero_eq_integral hf σHat hr]; linarith

/-- Local right-Lipschitz estimate at `R_c`: for every `b ≥ R_c`, there exists `L ≥ 0` such that
`F₂(R_c) - F₂(R) ≤ L (R - R_c)` for all `R ∈ [R_c, b]`. -/
theorem twoLayerGrowthFunc_sub_at_criticalRadius_le {f h : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σQ σTilde σBar : ℝ} (ν b : ℝ) (hA1 : ConditionA1 f h σ₀ σQ)
    (hA2 : ConditionA2 g σ₀ σTilde) (hA3 : ConditionA3 g σ₀ σQ σTilde ν)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hb : criticalRadius f σ₀ σQ σBar ≤ b) :
    ∃ L ≥ 0, ∀ R ∈ Icc (criticalRadius f σ₀ σQ σBar) b,
      twoLayerGrowthFunc f h g σ₀ σQ σBar ν (criticalRadius f σ₀ σQ σBar) -
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν R ≤ L * (R - criticalRadius f σ₀ σQ σBar) := by
  set Rc := criticalRadius f σ₀ σQ σBar
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  rcases eq_or_lt_of_le hb with rfl | hb_gt
  · exact ⟨0, le_rfl, fun R hR ↦ by have hEq := le_antisymm hR.2 hR.1; subst hEq; simp⟩
  set R₁ := twoLayerRadius f h σ₀ σQ σBar 1
  have hR₁_gt : Rc < R₁ := by
    have h1 := strictMonoOn_twoLayerRadius hA1 hQ hQBar self_mem_Ici (by norm_num) one_pos
    rwa [twoLayerRadius_zero_eq] at h1
  set R_cut := min b R₁
  have hRc_cut : Rc < R_cut := lt_min hb_gt hR₁_gt
  set v₀ := shellSolZero f σ₀ σQ
  obtain ⟨K0, hK0, hbd⟩ := twoLayerGrowthFunc_sub_Rc_bound g ν b hA1 hA2 hQ hQBar hb
  have h_quad_v₀ : ∀ ρ ∈ Icc (0 : ℝ) 1, (f σQ / 6) * ρ ^ 2 ≤ v₀ ρ - σQ :=
    fun ρ hρ ↦ shellSolZero_sub_sigmaHat_ge_quad hA1.isConsumptionRate_f hQ.le hρ.1
  have h_v₀_mono_gap : ∀ ρ ∈ Icc (0 : ℝ) 1,
      (f σQ / 6) * ρ ^ 2 ≤ v₀ (twoLayerRadius f h σ₀ σQ σBar ρ) - v₀ Rc := fun ρ hρ ↦ by
    have h_v₀_at_R : v₀ (twoLayerRadius f h σ₀ σQ σBar ρ) = σBar +
        (v₀ (twoLayerRadius f h σ₀ σQ σBar ρ) -
          proliferatingProfile f h σ₀ σQ ρ (twoLayerRadius f h σ₀ σQ σBar ρ)) := by
      have h1 : proliferatingProfile f h σ₀ σQ ρ (twoLayerRadius f h σ₀ σQ σBar ρ) = σBar := by
        rw [proliferatingProfile_def, twoLayerRadius_def]
        exact shellIVP_shootRadius hA1.isConsumptionRate_f hQ hQBar hρ.1
          (quiescentFlux_nonneg_of hA1 hQ ρ hρ.1)
      linarith
    have h_diff_ge : v₀ ρ - σQ ≤ v₀ (twoLayerRadius f h σ₀ σQ σBar ρ) -
        proliferatingProfile f h σ₀ σQ ρ (twoLayerRadius f h σ₀ σQ σBar ρ) := by
      rcases eq_or_lt_of_le hρ.1 with rfl | hpos
      · have h0 : v₀ 0 = σQ := shellSolZero_at_zero hA1.isConsumptionRate_f σQ
        simp [v₀, proliferatingProfile_zero, h0]
      · set Rρ := twoLayerRadius f h σ₀ σQ σBar ρ
        have hRρ_gt : ρ < Rρ := by
          change ρ < twoLayerRadius f h σ₀ σQ σBar ρ
          rw [twoLayerRadius_def]
          exact shootRadius_gt_rho hA1.isConsumptionRate_f hQ hQBar hρ.1
            (quiescentFlux_nonneg_of hA1 hQ ρ hρ.1)
        have hc_diff : ContinuousOn (fun r ↦ v₀ r - proliferatingProfile f h σ₀ σQ ρ r)
            (Icc ρ Rρ) :=
          ((continuousOn_shellSolZero hA1.isConsumptionRate_f σQ).mono fun _ (hr : _ ∈ Icc ρ Rρ) ↦
            hρ.1.trans hr.1).sub ((contDiffOn_proliferatingProfile hA1 hρ.1).continuousOn.mono
            Icc_subset_Ici_self)
        have hmono : MonotoneOn (fun r ↦ v₀ r - proliferatingProfile f h σ₀ σQ ρ r) (Icc ρ Rρ) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc ρ Rρ) hc_diff (fun r hr ↦ ?_) fun r hr ↦ ?_
          · rw [interior_Icc] at hr
            have hr0 : 0 < r := hpos.trans hr.1
            exact (((contDiffOn_shellSolZero_Ioi hA1.isConsumptionRate_f σQ).differentiableOn
              two_ne_zero r hr0).differentiableAt (Ioi_mem_nhds hr0) |>.sub
              (((contDiffOn_proliferatingProfile hA1 hρ.1).differentiableOn two_ne_zero r
                hr.1.le).differentiableAt (Ici_mem_nhds hr.1))).differentiableWithinAt
          · rw [interior_Icc] at hr
            have hd1 := ((contDiffOn_shellSolZero_Ioi hA1.isConsumptionRate_f σQ).differentiableOn
              two_ne_zero r (hpos.trans hr.1)).differentiableAt
              (Ioi_mem_nhds (hpos.trans hr.1)) |>.hasDerivAt
            have hd2 := ((contDiffOn_proliferatingProfile hA1 hρ.1).differentiableOn two_ne_zero r
              hr.1.le).differentiableAt (Ici_mem_nhds hr.1) |>.hasDerivAt
            have hsub_d := (hd1.sub hd2).deriv
            change deriv (fun r ↦ v₀ r - proliferatingProfile f h σ₀ σQ ρ r) r =
              deriv (shellSolZero f σ₀ σQ) r - deriv (proliferatingProfile f h σ₀ σQ ρ) r at hsub_d
            rw [hsub_d]
            have hlt := (lem2_2_iii hA1 hQ le_rfl hpos hr.1).2
            rw [proliferatingProfile_zero] at hlt; linarith
        simpa [proliferatingProfile_at_rho hA1 hρ.1] using
          hmono (left_mem_Icc.mpr hRρ_gt.le) (right_mem_Icc.mpr hRρ_gt.le) hRρ_gt.le
    have hRc_val : v₀ Rc = σBar := shellSolZero_criticalRadius hA1.isConsumptionRate_f hQ hQBar
    linarith [h_quad_v₀ ρ hρ]
  obtain ⟨Lv, _, hLv⟩ := shellSolZero_lipschitz_Icc (σQ := σQ) hA1.isConsumptionRate_f hRc_pos.le
    hRc_cut.le
  have hfQ_pos : 0 < f σQ := hA1.f_pos hQ
  set C_rho : ℝ := 6 * Lv / f σQ
  have h_rho_sq_le : ∀ R ∈ Icc Rc R_cut,
      (twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2 ≤ C_rho * (R - Rc) := fun R hR ↦ by
    set ρ := twoLayerCoreRadius f h σ₀ σQ σBar R
    have hρ0 := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR.1).1
    have hR_eq := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR.1).2
    have hρ1 : ρ ≤ 1 := by
      have hm := (strictMonoOn_twoLayerCoreRadius hA1 hQ hQBar).monotoneOn hR.1
        (hRc_cut.le.trans (min_le_right b R₁)) (hR.2.trans (min_le_right b R₁))
      change ρ ≤ twoLayerCoreRadius f h σ₀ σQ σBar R₁ at hm
      rwa [show R₁ = twoLayerRadius f h σ₀ σQ σBar 1 from rfl,
        twoLayerCoreRadius_twoLayerRadius hA1 hQ hQBar zero_le_one] at hm
    have h1 := h_v₀_mono_gap ρ ⟨hρ0, hρ1⟩
    rw [hR_eq] at h1
    have h2 := (le_abs_self (v₀ R - v₀ Rc)).trans (hLv R hR Rc (left_mem_Icc.mpr hRc_cut.le))
    rw [abs_of_nonneg (sub_nonneg.mpr hR.1)] at h2
    have h3 : (f σQ / 6) * ρ ^ 2 ≤ Lv * (R - Rc) := h1.trans h2
    rw [show C_rho * (R - Rc) = (6 / f σQ) * (Lv * (R - Rc)) by dsimp [C_rho]; ring]
    calc ρ ^ 2 = (6 / f σQ) * ((f σQ / 6) * ρ ^ 2) := by field_simp [hfQ_pos.ne']
      _ ≤ (6 / f σQ) * (Lv * (R - Rc)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  set L_cut := K0 * (C_rho * (1 + 1 / Rc ^ 2) + 1)
  have hL_cut0 : 0 ≤ L_cut := by positivity
  have h_gap_cut : 0 < R_cut - Rc := sub_pos.mpr hRc_cut
  set L_tail := (twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc -
    twoLayerGrowthFunc f h g σ₀ σQ σBar ν b) / (R_cut - Rc)
  have h_anti := strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have hL_tail0 : 0 ≤ L_tail := div_nonneg (sub_nonneg.mpr
    (h_anti.antitoneOn (le_refl Rc) hb_gt.le hb_gt.le)) h_gap_cut.le
  refine ⟨max L_cut L_tail, le_max_of_le_left hL_cut0, fun R hR ↦ ?_⟩
  rcases le_or_gt R R_cut with hle | hgt
  · have hρ1 : twoLayerCoreRadius f h σ₀ σQ σBar R ≤ 1 := by
      have hm := (strictMonoOn_twoLayerCoreRadius hA1 hQ hQBar).monotoneOn hR.1
        (hRc_cut.le.trans (min_le_right b R₁)) (hle.trans (min_le_right b R₁))
      rwa [show R₁ = twoLayerRadius f h σ₀ σQ σBar 1 from rfl,
        twoLayerCoreRadius_twoLayerRadius hA1 hQ hQBar zero_le_one] at hm
    have hbdR : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc -
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν R ≤
        K0 * ((twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2 +
          (twoLayerEta f h σ₀ σQ σBar R) ^ 2 + (R - Rc)) := by
      have h1 := (le_abs_self (twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc -
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν R)).trans_eq (abs_sub_comm _ _)
      have h2 := h1.trans (hbd R hR hρ1)
      rwa [abs_of_nonneg (sub_nonneg.mpr hR.1)] at h2
    have hρ2 := h_rho_sq_le R ⟨hR.1, hle⟩
    have hη2 : (twoLayerEta f h σ₀ σQ σBar R) ^ 2 ≤ (C_rho / Rc ^ 2) * (R - Rc) := by
      rw [twoLayerEta_def, shootEta_def, ← twoLayerCoreRadius_def, div_pow]
      calc (twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2 / R ^ 2
          ≤ (twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2 / Rc ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hRc_pos)
              (by nlinarith [hRc_pos, hR.1])
        _ ≤ (C_rho * (R - Rc)) / Rc ^ 2 := div_le_div_of_nonneg_right hρ2 (sq_nonneg Rc)
        _ = (C_rho / Rc ^ 2) * (R - Rc) := by ring
    have h_step : K0 * ((twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2 +
        (twoLayerEta f h σ₀ σQ σBar R) ^ 2 + (R - Rc)) ≤ L_cut * (R - Rc) := by
      dsimp [L_cut]
      calc K0 * ((twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2 +
            (twoLayerEta f h σ₀ σQ σBar R) ^ 2 + (R - Rc))
          ≤ K0 * (C_rho * (R - Rc) + (C_rho / Rc ^ 2) * (R - Rc) + (R - Rc)) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hρ2 hη2) le_rfl) hK0
        _ = K0 * (C_rho * (1 + 1 / Rc ^ 2) + 1) * (R - Rc) := by ring
    exact hbdR.trans (h_step.trans (mul_le_mul_of_nonneg_right (le_max_left L_cut L_tail)
      (sub_nonneg.mpr hR.1)))
  · have h_fg : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc -
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν R ≤
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc -
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν b := by
      linarith [h_anti.antitoneOn hR.1 hb_gt.le hR.2]
    have h_lin : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc -
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν b ≤ L_tail * (R - Rc) := by
      calc twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc - twoLayerGrowthFunc f h g σ₀ σQ σBar ν b
          = L_tail * (R_cut - Rc) := by dsimp [L_tail]; field_simp [h_gap_cut.ne']
        _ ≤ L_tail * (R - Rc) := mul_le_mul_of_nonneg_left (by linarith) hL_tail0
    exact (h_fg.trans h_lin).trans (mul_le_mul_of_nonneg_right (le_max_right L_cut L_tail)
      (sub_nonneg.mpr hR.1))

/-! ### 2. Unified Growth Functional `F(R)` and Theorem 2.5 -/

/-- Unified tumor growth functional `F(R)` combining one-layer `F₁(R)` on `(0, R_c]` and
two-layer `F₂(R)` on `(R_c, +∞)`. -/
noncomputable def tumorGrowthFunc (f h g : ℝ → ℝ) (σ₀ σQ σBar ν R : ℝ) : ℝ :=
  if R ≤ criticalRadius f σ₀ σQ σBar then oneLayerGrowthFunc f g σ₀ σBar R
  else twoLayerGrowthFunc f h g σ₀ σQ σBar ν R

theorem tumorGrowthFunc_def (f h g : ℝ → ℝ) (σ₀ σQ σBar ν R : ℝ) :
    tumorGrowthFunc f h g σ₀ σQ σBar ν R =
      if R ≤ criticalRadius f σ₀ σQ σBar then oneLayerGrowthFunc f g σ₀ σBar R
      else twoLayerGrowthFunc f h g σ₀ σQ σBar ν R := by rfl

theorem tumorGrowthFunc_of_le {f h g : ℝ → ℝ} {σ₀ σQ σBar ν R : ℝ}
    (hR : R ≤ criticalRadius f σ₀ σQ σBar) :
    tumorGrowthFunc f h g σ₀ σQ σBar ν R = oneLayerGrowthFunc f g σ₀ σBar R :=
  ite_eq_left hR

theorem tumorGrowthFunc_of_gt {f h g : ℝ → ℝ} {σ₀ σQ σBar ν R : ℝ}
    (hR : criticalRadius f σ₀ σQ σBar < R) :
    tumorGrowthFunc f h g σ₀ σQ σBar ν R = twoLayerGrowthFunc f h g σ₀ σQ σBar ν R :=
  ite_eq_right (not_le_of_gt hR)

theorem tumorGrowthFunc_of_ge {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σBar : ℝ} (ν R : ℝ)
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) :
    tumorGrowthFunc f h g σ₀ σQ σBar ν R = twoLayerGrowthFunc f h g σ₀ σQ σBar ν R := by
  rcases eq_or_lt_of_le hR with rfl | hgt
  · rw [tumorGrowthFunc_of_le le_rfl,
      oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar,
      twoLayerGrowthFunc_at_criticalRadius g ν hA1 hQ hQBar]
  · exact tumorGrowthFunc_of_gt hgt

theorem tumorGrowthFunc_at_criticalRadius (f h g : ℝ → ℝ) (σ₀ σQ σBar ν : ℝ) :
    tumorGrowthFunc f h g σ₀ σQ σBar ν (criticalRadius f σ₀ σQ σBar) =
      oneLayerGrowthFunc f g σ₀ σBar (criticalRadius f σ₀ σQ σBar) :=
  tumorGrowthFunc_of_le le_rfl

theorem continuousOn_tumorGrowthFunc {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ}
    (ν : ℝ) (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContinuousOn (tumorGrowthFunc f h g σ₀ σQ σBar ν) (Ioi 0) := by
  set Rc := criticalRadius f σ₀ σQ σBar
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have hc1 := (contDiffOn_oneLayerGrowthFunc hA1.isConsumptionRate_f hA2
    (hQ.trans hQBar)).continuousOn
  have hc2 := continuousOn_twoLayerGrowthFunc g ν hA1 hA2 hQ hQBar
  intro R hR
  rcases lt_trichotomy R Rc with hlt | rfl | hgt
  · have h_ev : tumorGrowthFunc f h g σ₀ σQ σBar ν =ᶠ[𝓝 R] oneLayerGrowthFunc f g σ₀ σBar :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hx ↦ tumorGrowthFunc_of_le hx.le
    exact ((hc1.continuousAt (isOpen_Ioi.mem_nhds hR)).congr_of_eventuallyEq
      h_ev).continuousWithinAt
  · have h_left : ContinuousWithinAt (tumorGrowthFunc f h g σ₀ σQ σBar ν) (Iic Rc) Rc :=
      (hc1.continuousAt (isOpen_Ioi.mem_nhds hRc_pos)).continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ tumorGrowthFunc_of_le hx)
        (tumorGrowthFunc_of_le le_rfl)
    have h_right : ContinuousWithinAt (tumorGrowthFunc f h g σ₀ σQ σBar ν) (Ici Rc) Rc :=
      (hc2 Rc self_mem_Ici).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin
          fun x hx ↦ tumorGrowthFunc_of_ge g ν x hA1 hQ hQBar hx)
        (tumorGrowthFunc_of_ge g ν Rc hA1 hQ hQBar le_rfl)
    have h_union : ContinuousWithinAt (tumorGrowthFunc f h g σ₀ σQ σBar ν) (Iic Rc ∪ Ici Rc) Rc :=
      h_left.union h_right
    rw [Iic_union_Ici] at h_union
    exact h_union.mono (subset_univ _)
  · have h_ev : tumorGrowthFunc f h g σ₀ σQ σBar ν =ᶠ[𝓝 R]
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hx ↦ tumorGrowthFunc_of_gt hx
    exact ((hc2.continuousAt (Ici_mem_nhds hgt)).congr_of_eventuallyEq h_ev).continuousWithinAt

theorem strictAntiOn_tumorGrowthFunc {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ}
    (ν : ℝ) (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    StrictAntiOn (tumorGrowthFunc f h g σ₀ σQ σBar ν) (Ioi 0) := by
  set Rc := criticalRadius f σ₀ σQ σBar
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have h1 := strictAntiOn_oneLayerGrowthFunc hA1.isConsumptionRate_f hA2 (hQ.trans hQBar)
  have h2 := strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have h_bridge : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc = oneLayerGrowthFunc f g σ₀ σBar Rc := by
    rw [oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar,
      twoLayerGrowthFunc_at_criticalRadius g ν hA1 hQ hQBar]
  intro R₁ hR₁ R₂ hR₂ h12
  rcases le_or_gt R₂ Rc with h2_le | h2_gt
  · rw [tumorGrowthFunc_of_le (h12.le.trans h2_le), tumorGrowthFunc_of_le h2_le]
    exact h1 hR₁ hR₂ h12
  · rcases le_or_gt R₁ Rc with h1_le | h1_gt
    · rw [tumorGrowthFunc_of_le h1_le, tumorGrowthFunc_of_gt h2_gt]
      have h1_rc := h1.antitoneOn hR₁ hRc_pos h1_le
      have h2_rc := h2 self_mem_Ici h2_gt.le h2_gt
      linarith
    · rw [tumorGrowthFunc_of_gt h1_gt, tumorGrowthFunc_of_gt h2_gt]
      exact h2 h1_gt.le h2_gt.le h12

theorem hasDerivAt_tumorGrowthFunc_of_lt_Rc {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ}
    (ν R : ℝ) (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hR0 : 0 < R)
    (hR : R < criticalRadius f σ₀ σQ σBar) :
    HasDerivAt (tumorGrowthFunc f h g σ₀ σQ σBar ν)
      (deriv (oneLayerGrowthFunc f g σ₀ σBar) R) R ∧
      deriv (oneLayerGrowthFunc f g σ₀ σBar) R < 0 := by
  have hd1 := ((contDiffOn_oneLayerGrowthFunc hA1.isConsumptionRate_f hA2
    (hQ.trans hQBar)).contDiffAt (isOpen_Ioi.mem_nhds hR0)).differentiableAt one_ne_zero
    |>.hasDerivAt
  have hev : tumorGrowthFunc f h g σ₀ σQ σBar ν =ᶠ[𝓝 R] oneLayerGrowthFunc f g σ₀ σBar :=
    Filter.eventually_of_mem (Iio_mem_nhds hR) fun _ hx ↦ tumorGrowthFunc_of_le hx.le
  exact ⟨hd1.congr_of_eventuallyEq hev,
    deriv_oneLayerGrowthFunc_neg hA1.isConsumptionRate_f hA2 (hQ.trans hQBar) hR0⟩

theorem hasDerivAt_tumorGrowthFunc_of_gt_Rc {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ}
    (ν R : ℝ) (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar < R) :
    HasDerivAt (tumorGrowthFunc f h g σ₀ σQ σBar ν)
      (deriv (twoLayerGrowthFunc f h g σ₀ σQ σBar ν) R) R ∧
      deriv (twoLayerGrowthFunc f h g σ₀ σQ σBar ν) R < 0 := by
  have hd2 := ((contDiffOn_twoLayerGrowthFunc (ν := ν) hA1 hA2 hQ hQBar).contDiffAt
    (isOpen_Ioi.mem_nhds hR)).differentiableAt one_ne_zero |>.hasDerivAt
  have hev : tumorGrowthFunc f h g σ₀ σQ σBar ν =ᶠ[𝓝 R] twoLayerGrowthFunc f h g σ₀ σQ σBar ν :=
    Filter.eventually_of_mem (Ioi_mem_nhds hR) fun _ hx ↦ tumorGrowthFunc_of_gt hx
  exact ⟨hd2.congr_of_eventuallyEq hev, deriv_twoLayerGrowthFunc_neg hA1 hA2 hA3 hQ hQBar hR⟩

theorem tumorGrowthFunc_bounds {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ} (ν R : ℝ)
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hR : 0 < R) :
    -(ν / 3) ≤ tumorGrowthFunc f h g σ₀ σQ σBar ν R ∧
      tumorGrowthFunc f h g σ₀ σQ σBar ν R ≤ g σBar / 3 := by
  have h_anti := strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have h_lb : -(ν / 3) ≤ tumorGrowthFunc f h g σ₀ σQ σBar ν R := by
    refine le_of_tendsto (tendsto_twoLayerGrowthFunc_atTop g ν hA1 hA2 hQ hQBar) ?_
    filter_upwards [eventually_gt_atTop (max R (criticalRadius f σ₀ σQ σBar))] with R' hR'
    rw [← tumorGrowthFunc_of_gt ((le_max_right _ _).trans_lt hR')]
    exact (h_anti hR (hR.trans ((le_max_left _ _).trans_lt hR'))
      ((le_max_left _ _).trans_lt hR')).le
  have h_ub : tumorGrowthFunc f h g σ₀ σQ σBar ν R ≤ g σBar / 3 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_oneLayerGrowthFunc_zero_right hA1.isConsumptionRate_f hA2 (hQ.trans hQBar)) ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (lt_min hR (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar)))]
      with r hr hr_lt
    rw [← tumorGrowthFunc_of_le (hr_lt.trans_le (min_le_right _ _)).le]
    exact (h_anti hr hR (hr_lt.trans_le (min_le_left _ _))).le
  exact ⟨h_lb, h_ub⟩

theorem tumorGrowthFunc_pos_at_zero {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ} (ν : ℝ)
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    Tendsto (tumorGrowthFunc f h g σ₀ σQ σBar ν) (𝓝[>] 0) (𝓝 (g σBar / 3)) := by
  refine (tendsto_oneLayerGrowthFunc_zero_right hA1.isConsumptionRate_f hA2
    (hQ.trans hQBar)).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar))] with R hR
  exact (tumorGrowthFunc_of_le hR.le).symm

/-- Canonical stationary tumor radius `R_s` (`0` when `g(σ̄) ≤ 0`, i.e., `σ̄ ≤ σ̃`). -/
noncomputable def stationaryRadius (f h g : ℝ → ℝ) (σ₀ σQ σBar ν : ℝ) : ℝ :=
  if 0 < g σBar then sInf {R ∈ Ioi (0 : ℝ) | tumorGrowthFunc f h g σ₀ σQ σBar ν R ≤ 0} else 0

theorem stationaryRadius_def (f h g : ℝ → ℝ) (σ₀ σQ σBar ν : ℝ) :
    stationaryRadius f h g σ₀ σQ σBar ν =
      if 0 < g σBar then sInf {R ∈ Ioi (0 : ℝ) | tumorGrowthFunc f h g σ₀ σQ σBar ν R ≤ 0}
      else 0 := by rfl

theorem stationaryRadius_root {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hT : σTilde < σBar) :
    0 < stationaryRadius f h g σ₀ σQ σBar ν ∧
      tumorGrowthFunc f h g σ₀ σQ σBar ν (stationaryRadius f h g σ₀ σQ σBar ν) = 0 := by
  have hQ := hA3.sigma0_lt_sigmaQ; have hQBar : σQ < σBar := hA3.sigmaQ_lt_sigmaTilde.trans hT
  have hg_pos : 0 < g σBar := hA2.g_pos_of_gt hT
  set F := tumorGrowthFunc f h g σ₀ σQ σBar ν
  have h_pos0 : ∃ a > 0, 0 < F a := by
    have hev := (tumorGrowthFunc_pos_at_zero g ν hA1 hA2 hQ hQBar)
      (Ioi_mem_nhds (div_pos hg_pos (by norm_num : (0 : ℝ) < 3)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    have ha_pos : 0 < δ / 2 := half_pos hδ
    have ha_mem : tumorGrowthFunc f h g σ₀ σQ σBar ν (δ / 2) ∈ Ioi 0 :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]; exact half_lt_self hδ) ha_pos
    exact ⟨δ / 2, ha_pos, ha_mem⟩
  have h_neg_inf : ∃ b > criticalRadius f σ₀ σQ σBar, F b < 0 := by
    have h_lim := tendsto_twoLayerGrowthFunc_atTop g ν hA1 hA2 hQ hQBar
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((h_lim.eventually (Iio_mem_nhds
      (by linarith [hA3.nu_pos] : -(ν / 3) < 0))).and
      (eventually_gt_atTop (criticalRadius f σ₀ σQ σBar)))
    set b := max M₀ (criticalRadius f σ₀ σQ σBar + 1)
    have hb_gt := (lt_add_one (criticalRadius f σ₀ σQ σBar)).trans_le (le_max_right M₀ _)
    have hFb_eq : F b = twoLayerGrowthFunc f h g σ₀ σQ σBar ν b := tumorGrowthFunc_of_gt hb_gt
    exact ⟨b, hb_gt, by rw [hFb_eq]; exact (hM₀ b (le_max_left _ _)).1⟩
  obtain ⟨a, ha0, hFa⟩ := h_pos0; obtain ⟨b, hb_gt, hFb⟩ := h_neg_inf
  have hb0 : 0 < b := (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans hb_gt
  have h_anti := strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have hab : a < b := by by_contra hle; push Not at hle; linarith [h_anti.antitoneOn hb0 ha0 hle]
  obtain ⟨r, hr, hFr⟩ := intermediate_value_Icc' hab.le
    ((continuousOn_tumorGrowthFunc g ν hA1 hA2 hQ hQBar).mono fun _ hx ↦ ha0.trans_le hx.1)
    ⟨hFb.le, hFa.le⟩
  have hr0 : 0 < r := ha0.trans_le hr.1
  have h_sInf : stationaryRadius f h g σ₀ σQ σBar ν = r := by
    rw [stationaryRadius_def, ite_eq_left hg_pos]
    refine le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨hr0, hFr.le⟩)
      (le_csInf ⟨r, hr0, hFr.le⟩ fun x hx ↦ not_lt.mp fun hlt ↦ ?_)
    have := h_anti hx.1 hr0 hlt; linarith [hx.2]
  exact ⟨h_sInf ▸ hr0, h_sInf ▸ hFr⟩

theorem eqOn_oneLayerProfile_of_stationary {f g : ℝ → ℝ} {σ₀ σQ σBar : ℝ} {σ : ℝ → ℝ}
    {R : ℝ} (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hsol : IsOneLayerStationarySol f g σ₀ σQ σBar σ R) :
    EqOn σ (oneLayerProfile f σ₀ σBar R) (Icc 0 R) := by
  have hR := hsol.R_pos
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2 * deriv σ s
  have hψ_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt ψ (s ^ 2 * f (σ s)) s := fun s hs ↦ by
    rw [← hsol.ode s hs]
    exact hasDerivAt_sq_mul_deriv_of_contDiffOn isOpen_Ioo hs hs.1.ne' hsol.contDiffOn_Ioo
  have hψ_mono : MonotoneOn ψ (Ioo 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ioo] at hs
        exact (hψ_deriv s hs).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ioo] at hs; rw [(hψ_deriv s hs).deriv]
    exact mul_nonneg (sq_nonneg s) (hf.nonneg (hsol.ge_sigma0 s (Ioo_subset_Icc_self hs)))
  have hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
    have hc0 := hsol.continuousOn 0 (left_mem_Icc.mpr hR.le)
    have h_blow : ∀ (sgn : ℝ) {c δ : ℝ}, sgn = 1 ∨ sgn = -1 → 0 < c → δ ∈ Ioo 0 R →
        (∀ s ∈ Ioo 0 δ, c ≤ sgn * ψ s) → False := by
      intro sgn c δ hsgn hc hδ hbd
      have hg_mono : MonotoneOn (fun s ↦ sgn * σ s + c / s) (Ioo 0 δ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ)
          ((continuousOn_const.mul ((hsol.continuousOn.mono (Icc_subset_Icc_right hδ.2.le)).mono
            Ioo_subset_Icc_self)).add (continuousOn_const.div continuousOn_id fun _ hx ↦ hx.1.ne'))
          (fun s hs ↦ by
            rw [interior_Ioo] at hs
            exact (((hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hsol.contDiffOn_Ioo
              ⟨hs.1, hs.2.trans hδ.2⟩).const_mul sgn).add
              ((hasDerivAt_inv hs.1.ne').const_mul c)).differentiableAt.differentiableWithinAt)
          fun s hs ↦ ?_
        rw [interior_Ioo] at hs
        have hsum : HasDerivAt (fun x ↦ sgn * σ x + c / x)
            (sgn * deriv σ s + c * -(s ^ 2)⁻¹) s := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo
            hsol.contDiffOn_Ioo ⟨hs.1, hs.2.trans hδ.2⟩).const_mul sgn).fun_add
            ((hasDerivAt_inv hs.1.ne').const_mul c)
        have hdv : c / s ^ 2 ≤ sgn * deriv σ s := by
          rw [div_le_iff₀ (sq_pos_of_pos hs.1)]; linarith [hbd s hs, show
            sgn * (s ^ 2 * deriv σ s) = sgn * deriv σ s * s ^ 2 by ring]
        rw [hsum.deriv]
        linarith [hdv, show c * -(s ^ 2)⁻¹ = -(c / s ^ 2) by rw [div_eq_mul_inv]; ring]
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc0.tendsto 1 one_pos
      let M0 := |sgn * σ (δ / 2) + c / (δ / 2)| + |σ 0| + 2
      have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
      let s := min (δ / 2) (min (δ₁ / 2) (c / (2 * M0)))
      have hs_pos : 0 < s := lt_min (half_pos hδ.1) (lt_min (half_pos hδ₁) (by positivity))
      have hs_lt_d : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ.1)
      have hs_lt_d1 : s < δ₁ :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁)
      have hvs := hg_mono ⟨hs_pos, hs_lt_d⟩ ⟨half_pos hδ.1, half_lt_self hδ.1⟩ (min_le_left _ _)
      have hdist := hball ⟨hs_pos.le, hs_lt_d.le.trans hδ.2.le⟩
        (by simpa [Real.dist_eq, abs_of_pos hs_pos] using hs_lt_d1)
      rw [Real.dist_eq] at hdist
      have hsgn_abs : |sgn * σ s| = |σ s| := by rcases hsgn with rfl | rfl <;> simp
      have hv_abs : |sgn * σ s| ≤ |σ 0| + 1 := by
        rw [hsgn_abs]
        calc |σ s| = |(σ s - σ 0) + σ 0| := by ring_nf
          _ ≤ |σ s - σ 0| + |σ 0| := abs_add_le _ _
          _ ≤ 1 + |σ 0| := add_le_add hdist.le le_rfl
          _ = |σ 0| + 1 := add_comm _ _
      have hc_le : c / s ≤ M0 := by
        dsimp only at hvs; dsimp [M0]
        linarith [le_abs_self (sgn * σ (δ / 2) + c / (δ / 2)), neg_le_abs (sgn * σ s), hv_abs]
      have h1 : 2 * M0 * s ≤ c :=
        (le_div_iff₀' (by positivity : 0 < 2 * M0)).mp ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : c ≤ M0 * s := (div_le_iff₀ hs_pos).mp hc_le
      linarith [mul_pos hM0_pos hs_pos]
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have h_not_neg : ∀ δ ∈ Ioo 0 R, -ε < ψ δ := fun δ hδ ↦ by
      by_contra hle; push Not at hle
      exact h_blow (-1) (Or.inr rfl) hε hδ fun s hs ↦ by
        have := (hψ_mono ⟨hs.1, hs.2.trans hδ.2⟩ hδ hs.2.le).trans hle; dsimp [ψ]; linarith
    obtain ⟨δ, hδ, hδ_lt⟩ : ∃ δ ∈ Ioo 0 R, ψ δ < ε := by
      by_contra h_all; push Not at h_all
      exact h_blow 1 (Or.inl rfl) hε ⟨half_pos hR, half_lt_self hR⟩ fun s hs ↦ by
        simpa using h_all s ⟨hs.1, hs.2.trans (half_lt_self hR)⟩
    refine ⟨δ, hδ.1, fun s hs_gt hs_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_gt] at hs_dist
    simpa [Real.dist_eq, ψ] using abs_lt.mpr
      ⟨h_not_neg s ⟨hs_gt, hs_dist.trans hδ.2⟩,
        (hψ_mono ⟨hs_gt, hs_dist.trans hδ.2⟩ hδ hs_dist.le).trans_lt hδ_lt⟩
  have hcont_f : ContinuousOn (fun s ↦ s ^ 2 * f (σ s)) (Icc 0 R) :=
    (continuousOn_id.pow 2).mul (hf.contDiffOn.continuousOn.comp hsol.continuousOn hsol.ge_sigma0)
  have h_deriv_eq : ∀ r ∈ Ioo 0 R,
      deriv σ r = (1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * f (σ s) := by
    intro r hr; let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, s ^ 2 * f (σ s)
    have hftc : ∀ ε ∈ Ioo 0 r, ψ r - ψ ε = F r - F ε := fun ε hε ↦ by
      have hi1 : IntervalIntegrable (fun s ↦ s ^ 2 * f (σ s)) volume 0 ε :=
        (hcont_f.mono (Icc_subset_Icc_right (hε.2.le.trans hr.2.le))).intervalIntegrable_of_Icc
          hε.1.le
      have hi2 : IntervalIntegrable (fun s ↦ s ^ 2 * f (σ s)) volume ε r :=
        (hcont_f.mono (Icc_subset_Icc hε.1.le hr.2.le)).intervalIntegrable_of_Icc hε.2.le
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ψ)
        (f' := fun s ↦ s ^ 2 * f (σ s)) (a := ε) (b := r) (fun s hs ↦ by
          rw [uIcc_of_le hε.2.le] at hs
          exact hψ_deriv s ⟨hε.1.trans_le hs.1, hs.2.trans_lt hr.2⟩) hi2
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      dsimp only [F]; linarith [hint, hadd]
    have hF_lim : Tendsto (fun ε ↦ F r - F ε) (𝓝[>] 0) (𝓝 (F r)) := by
      have hpc := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        ((hcont_f.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        (uIcc_of_le hr.1.le ▸ left_mem_Icc.mpr hr.1.le)
      rw [uIcc_of_le hr.1.le] at hpc
      have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
        simpa [F] using (hpc 0 (left_mem_Icc.mpr hr.1.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.tendsto,
            mem_of_superset (Ioo_mem_nhdsGT hr.1) fun _ h ↦ ⟨h.1.le, h.2.le⟩⟩)
      simpa using tendsto_const_nhds.sub hF0
    have hψr : ψ r = F r := tendsto_nhds_unique
      ((by simpa using tendsto_const_nhds.sub hψ_lim : Tendsto (fun ε ↦ ψ r - ψ ε) (𝓝[>] 0)
        (𝓝 (ψ r))).congr' (mem_of_superset (Ioo_mem_nhdsGT hr.1) hftc)) hF_lim
    dsimp [ψ, F] at hψr; rw [← hψr]; field_simp [hr.1.ne']
  have h_int_eq : ∀ r ∈ Icc 0 R, σ r = σ 0 + ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ σ α := by
    let g₁ : ℝ → ℝ := zeroVolterraRHS f σ₀ σ
    have hg₁_cont : ContinuousOn g₁ (Icc 0 R) := by
      have hker : ContinuousOn (uncurry fun u α : ℝ ↦ u ^ 2 * fExt f σ₀ (σ (α * u)))
          (Icc 0 1 ×ˢ Icc 0 R) :=
        (continuousOn_fst.pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
          (hsol.continuousOn.comp (continuousOn_snd.mul continuousOn_fst) fun _ hp ↦
            ⟨mul_nonneg hp.2.1 hp.1.1, (mul_le_of_le_one_right hp.2.1 hp.1.2).trans hp.2.2⟩))
      exact continuousOn_id.mul (intervalIntegral.continuousOn_integral_of_continuousOn hker
        continuousOn_const continuousOn_const
        (fun _ _ ↦ left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ right_mem_Icc.mpr zero_le_one))
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp
    have hint_g1 := (hg₁_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
      (μ := volume) hr0.le
    have h_sub : ∀ ε ∈ Ioo 0 r, σ r - σ ε = (∫ α in (0 : ℝ)..r, g₁ α) - ∫ α in (0 : ℝ)..ε, g₁ α :=
      fun ε hε ↦ by
        have hint_sub : IntervalIntegrable g₁ volume ε r :=
          (hg₁_cont.mono (Icc_subset_Icc hε.1.le hr.2)).intervalIntegrable_of_Icc hε.2.le
        have hint_diff := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
          (hsol.continuousOn.mono (Icc_subset_Icc hε.1.le hr.2)) (fun α hα ↦ by
            have hα_mem : α ∈ Ioo 0 R := ⟨hε.1.trans hα.1, hα.2.trans_le hr.2⟩
            have hda := hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hsol.contDiffOn_Ioo hα_mem
            rw [h_deriv_eq α hα_mem] at hda
            have hcongr : ∫ s in (0 : ℝ)..α, s ^ 2 * f (σ s) =
                ∫ s in (0 : ℝ)..α, s ^ 2 * fExt f σ₀ (σ s) := by
              rw [intervalIntegral.integral_of_le hα_mem.1.le,
                intervalIntegral.integral_of_le hα_mem.1.le]
              refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
              rw [fExt_eq_of_ge (hsol.ge_sigma0 s ⟨hs.1.le, hs.2.trans hα_mem.2.le⟩)]
            rwa [hcongr, ← r_mul_integral_unit_sq (fun s ↦ fExt f σ₀ (σ s)) hα_mem.1.ne'] at hda)
          hint_sub
        have hi1 : IntervalIntegrable g₁ volume 0 ε :=
          (hg₁_cont.mono (Icc_subset_Icc_right (hε.2.le.trans hr.2))).intervalIntegrable_of_Icc
            hε.1.le
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hint_sub
        linarith [hint_diff, hadd]
    have h_lhs : Tendsto (fun ε ↦ σ r - σ ε) (𝓝[>] 0) (𝓝 (σ r - σ 0)) :=
      tendsto_const_nhds.sub (((hsol.continuousOn 0 (left_mem_Icc.mpr hR.le)).mono
        (Icc_subset_Icc_right hr.2)).tendsto.mono_left (nhdsWithin_le_iff.mpr
          (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr0))
            self_mem_nhdsWithin) fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2.le, hx1.le⟩)))
    have h_rhs : Tendsto (fun ε ↦ (∫ α in (0 : ℝ)..r, g₁ α) - ∫ α in (0 : ℝ)..ε, g₁ α)
        (𝓝[>] 0) (𝓝 (∫ α in (0 : ℝ)..r, g₁ α)) := by
      have hpc := intervalIntegral.continuousOn_primitive_interval' (μ := volume) hint_g1
        (uIcc_of_le hr0.le ▸ left_mem_Icc.mpr hr0.le)
      rw [uIcc_of_le hr0.le] at hpc
      have hF0 : Tendsto (fun ε ↦ ∫ α in (0 : ℝ)..ε, g₁ α) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hpc 0 (left_mem_Icc.mpr hr0.le)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨continuousWithinAt_id.tendsto,
            mem_of_superset (Ioo_mem_nhdsGT hr0) fun _ h ↦ ⟨h.1.le, h.2.le⟩⟩)
      simpa using tendsto_const_nhds.sub hF0
    linarith [tendsto_nhds_unique (h_lhs.congr' (mem_of_superset (Ioo_mem_nhdsGT hr0) h_sub)) h_rhs]
  have h_eq_zero := eq_of_zero_volterra_on_Icc hf hR.le hsol.continuousOn
    ((continuousOn_shellSolZero hf (σ 0)).mono Icc_subset_Ici_self)
    h_int_eq fun _ hr ↦ shellSolZero_eq_integral hf (σ 0) hr.1
  have hc2 : ContDiffOn ℝ 2 σ (Ioc 0 R) :=
    ((contDiffOn_shellSolZero_Ici hf (σ 0)).mono fun _ (hx : _ ∈ Ioc 0 R) ↦ hx.1.le).congr
      (h_eq_zero.mono Ioc_subset_Icc_self)
  exact eqOn_oneLayerProfile_of_isQuiescentBVP hf hBar hR
    ⟨hsol.continuousOn, hc2, hsol.ge_sigma0, hsol.derivWithin_zero, hsol.at_R, hsol.ode⟩

theorem oneLayerStationarySol_iff {f g : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) (hQBar : σQ < σBar) {σ : ℝ → ℝ} {R : ℝ} :
    IsOneLayerStationarySol f g σ₀ σQ σBar σ R ↔
      R ∈ Ioc 0 (criticalRadius f σ₀ σQ σBar) ∧
        EqOn σ (oneLayerProfile f σ₀ σBar R) (Icc 0 R) ∧
        oneLayerGrowthFunc f g σ₀ σBar R = 0 := by
  have hBar : σ₀ < σBar := h0Q.trans hQBar
  refine ⟨fun hsol ↦ ?_, fun ⟨⟨hR0, hRc⟩, heq, hF0⟩ ↦ ?_⟩
  · have heq := eqOn_oneLayerProfile_of_stationary hf hBar hsol
    have h0_ge : σQ ≤ oneLayerProfile f σ₀ σBar R 0 := by
      rw [← heq (left_mem_Icc.mpr hsol.R_pos.le)]; exact hsol.at_zero_ge_sigmaQ
    have hvol : oneLayerGrowthFunc f g σ₀ σBar R = 0 := by
      rw [oneLayerGrowthFunc_def]
      have hint : ∫ r in (0 : ℝ)..R, g (oneLayerProfile f σ₀ σBar R r) * r ^ 2 =
          ∫ r in (0 : ℝ)..R, g (σ r) * r ^ 2 := by
        rw [intervalIntegral.integral_of_le hsol.R_pos.le,
          intervalIntegral.integral_of_le hsol.R_pos.le]
        exact setIntegral_congr_fun measurableSet_Ioc
          fun _ hr ↦ by rw [heq (Ioc_subset_Icc_self hr)]
      rw [hint, hsol.volume_balance, mul_zero]
    exact ⟨⟨hsol.R_pos, (sigmaQ_le_oneLayerProfile_zero_iff hf h0Q hQBar hsol.R_pos).mp h0_ge⟩,
      heq, hvol⟩
  · have hbvp := oneLayerProfile_isQuiescentBVP hf hBar hR0
    have h0_ge := (sigmaQ_le_oneLayerProfile_zero_iff hf h0Q hQBar hR0).mpr hRc
    have hc2_full := contDiff_two_oneLayerProfile hf hBar hR0
    have hvol : (∫ r in (0 : ℝ)..R, g (σ r) * r ^ 2) = 0 := by
      have hint : ∫ r in (0 : ℝ)..R, g (σ r) * r ^ 2 =
          ∫ r in (0 : ℝ)..R, g (oneLayerProfile f σ₀ σBar R r) * r ^ 2 := by
        rw [intervalIntegral.integral_of_le hR0.le, intervalIntegral.integral_of_le hR0.le]
        exact setIntegral_congr_fun measurableSet_Ioc
          fun _ hr ↦ by rw [heq (Ioc_subset_Icc_self hr)]
      rw [oneLayerGrowthFunc_def] at hF0
      exact hint.trans ((mul_eq_zero.mp hF0).resolve_left (by positivity))
    refine ⟨hR0, hbvp.continuousOn.congr heq, (hc2_full.contDiffOn.mono (subset_univ _)).congr
        (heq.mono Ioo_subset_Icc_self), fun r hr ↦ heq hr ▸ hbvp.ge_sigma0 r hr,
      hbvp.derivWithin_zero.congr heq (heq (left_mem_Icc.mpr hR0.le)),
      (heq (right_mem_Icc.mpr hR0.le)).trans hbvp.at_rho,
      (heq (left_mem_Icc.mpr hR0.le)).symm ▸ h0_ge, fun r hr ↦ ?_, fun r hr ↦ ?_, hvol⟩
    · rw [heq (Ioc_subset_Icc_self hr)]
      exact h0_ge.trans_lt (strictMonoOn_oneLayerProfile_r hf hBar hR0 (left_mem_Icc.mpr hR0.le)
        (Ioc_subset_Icc_self hr) hr.1)
    · have hev : σ =ᶠ[𝓝 r] oneLayerProfile f σ₀ σBar R :=
        Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun _ hx ↦ heq (Ioo_subset_Icc_self hx)
      have hod := hbvp.ode r hr
      rw [radialLaplacian_def] at hod ⊢
      rw [hev.deriv.eq_of_nhds, hev.deriv.deriv_eq, hod, heq (Ioo_subset_Icc_self hr)]

/-- Theorem 2.5: complete three-regime classification of stationary tumor
solutions for `(1.1)` under `(A1)`–`(A3)`.
- `(i)` If `σ̄ > σ^*`, there exists a unique two-layer stationary solution `(σ_s, ρ_s, R_s)` with
  `R_s = stationaryRadius > R_c`, `ρ_s = ρ(R_s)`, `σ_s = Σ(·, ρ_s, R_s)`, `F(R_s) = 0`, and no
  one-layer stationary solution exists.
- `(ii)` If `σ̃ < σ̄ ≤ σ^*`, there exists a unique one-layer stationary solution `(σ_s, R_s)` with
  `R_s = stationaryRadius ∈ (0, R_c]`, `σ_s = W(·, R_s)`, `F(R_s) = 0`, and no two-layer
  stationary solution exists.
- `(iii)` If `σ̄ ≤ σ̃`, neither two-layer nor one-layer stationary solutions exist
  (only `R_s = 0`). -/
theorem thm2_5 {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hA2 : ConditionA2 g σ₀ σTilde) (hA3 : ConditionA3 g σ₀ σQ σTilde ν)
    (hBar : σ₀ < σBar) :
    (criticalNutrient f g σ₀ σQ < σBar →
      let Rs := stationaryRadius f h g σ₀ σQ σBar ν
      let ρs := twoLayerCoreRadius f h σ₀ σQ σBar Rs
      let σs := twoLayerProfile f h σ₀ σQ ρs
      criticalRadius f σ₀ σQ σBar < Rs ∧
        tumorGrowthFunc f h g σ₀ σQ σBar ν Rs = 0 ∧
        IsTwoLayerStationarySol f h g σ₀ σQ σBar ν σs ρs Rs ∧
        (∀ σ' ρ' R', IsTwoLayerStationarySol f h g σ₀ σQ σBar ν σ' ρ' R' →
          R' = Rs ∧ ρ' = ρs ∧ EqOn σ' σs (Icc 0 Rs)) ∧
        (∀ σ' R', ¬ IsOneLayerStationarySol f g σ₀ σQ σBar σ' R')) ∧
    ((σTilde < σBar ∧ σBar ≤ criticalNutrient f g σ₀ σQ) →
      let Rs := stationaryRadius f h g σ₀ σQ σBar ν
      let σs := oneLayerProfile f σ₀ σBar Rs
      Rs ∈ Ioc 0 (criticalRadius f σ₀ σQ σBar) ∧
        tumorGrowthFunc f h g σ₀ σQ σBar ν Rs = 0 ∧
        IsOneLayerStationarySol f g σ₀ σQ σBar σs Rs ∧
        (∀ σ' R', IsOneLayerStationarySol f g σ₀ σQ σBar σ' R' →
          R' = Rs ∧ EqOn σ' σs (Icc 0 Rs)) ∧
        (∀ σ' ρ' R', ¬ IsTwoLayerStationarySol f h g σ₀ σQ σBar ν σ' ρ' R')) ∧
    (σBar ≤ σTilde →
      stationaryRadius f h g σ₀ σQ σBar ν = 0 ∧
        (∀ σ' ρ' R', ¬ IsTwoLayerStationarySol f h g σ₀ σQ σBar ν σ' ρ' R') ∧
        (∀ σ' R', ¬ IsOneLayerStationarySol f g σ₀ σQ σBar σ' R')) := by
  have hQ := hA3.sigma0_lt_sigmaQ; have hQT := hA3.sigmaQ_lt_sigmaTilde
  have hT_star := sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT
  have hTwo_root : ∀ {σ' ρ' R'}, σQ < σBar →
      IsTwoLayerStationarySol f h g σ₀ σQ σBar ν σ' ρ' R' →
      criticalRadius f σ₀ σQ σBar < R' ∧
        ρ' = twoLayerCoreRadius f h σ₀ σQ σBar R' ∧
        EqOn σ' (twoLayerProfile f h σ₀ σQ (twoLayerCoreRadius f h σ₀ σQ σBar R')) (Icc 0 R') ∧
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν R' = 0 := by
    intro σ' ρ' R' hQBar hsol
    rw [isTwoLayerStationarySol_iff hA1 hQ] at hsol
    obtain ⟨hρ0, hρR, heq, hBar_eq, hvol⟩ := hsol
    have hshoot : twoLayerRadius f h σ₀ σQ σBar ρ' = R' := by
      rw [twoLayerRadius_def]; exact (eq_shootRadius_of_eq hA1.isConsumptionRate_f hQ hQBar
        hρ0.le (quiescentFlux_nonneg_of hA1 hQ ρ' hρ0.le) hρR.le
        (by simpa [proliferatingProfile_def] using hBar_eq)).symm
    have hρ_eq : ρ' = twoLayerCoreRadius f h σ₀ σQ σBar R' := by
      rw [← hshoot]; exact (twoLayerCoreRadius_twoLayerRadius hA1 hQ hQBar hρ0.le).symm
    have hR_gt : criticalRadius f σ₀ σQ σBar < R' := by
      rw [← hshoot, ← twoLayerRadius_zero_eq (f := f) (h := h) σ₀ σQ σBar]
      exact strictMonoOn_twoLayerRadius hA1 hQ hQBar self_mem_Ici hρ0.le hρ0
    have hF0 : twoLayerGrowthFunc f h g σ₀ σQ σBar ν R' = 0 := by
      rw [twoLayerGrowthFunc_def, ← hρ_eq, hvol, mul_zero]
    exact ⟨hR_gt, hρ_eq, hρ_eq ▸ heq, hF0⟩
  refine ⟨fun h_gt ↦ ?_, fun ⟨hT, h_le⟩ ↦ ?_, fun h_le ↦ ?_⟩
  · have hT := hT_star.trans h_gt; have hQBar := hQT.trans hT
    set Rc := criticalRadius f σ₀ σQ σBar
    obtain ⟨Rs0, hFRs⟩ := stationaryRadius_root hA1 hA2 hA3 hT
    set Rs := stationaryRadius f h g σ₀ σQ σBar ν
    set ρs := twoLayerCoreRadius f h σ₀ σQ σBar Rs; set σs := twoLayerProfile f h σ₀ σQ ρs
    have hRc_pos : 0 < oneLayerGrowthFunc f g σ₀ σBar Rc := by
      rw [oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar]
      exact (criticalGrowthFunc_pos_iff hA1.isConsumptionRate_f hA2 hQ hQT hQBar).mpr h_gt
    have hRs_gt : Rc < Rs := by
      by_contra hle; push Not at hle
      have hle1 := (strictAntiOn_oneLayerGrowthFunc hA1.isConsumptionRate_f hA2
        (hQ.trans hQBar)).antitoneOn Rs0 (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar) hle
      rw [tumorGrowthFunc_of_le hle] at hFRs; linarith
    have hF2 : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rs = 0 := by
      rwa [← tumorGrowthFunc_of_gt hRs_gt]
    have hρs0 := twoLayerCoreRadius_pos_of_gt hA1 hQ hQBar hRs_gt
    have hBar_eq : proliferatingProfile f h σ₀ σQ ρs Rs = σBar := by
      rw [proliferatingProfile_def]
      have h_eq := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hRs_gt.le).2
      rw [twoLayerRadius_def] at h_eq
      have hsr := shellIVP_shootRadius hA1.isConsumptionRate_f hQ hQBar hρs0.le
        (quiescentFlux_nonneg_of hA1 hQ ρs hρs0.le)
      rwa [← h_eq]
    have hvol : (∫ r in ρs..Rs, g (σs r) * r ^ 2) - ν / 3 * ρs ^ 3 = 0 := by
      rw [twoLayerGrowthFunc_def] at hF2
      exact (mul_eq_zero.mp hF2).resolve_left (by positivity)
    refine ⟨hRs_gt, hFRs, (isTwoLayerStationarySol_iff hA1 hQ).mpr
        ⟨hρs0, twoLayerCoreRadius_lt_self hA1 hQ hQBar hRs_gt.le, fun _ _ ↦ rfl, hBar_eq, hvol⟩,
      fun σ' ρ' R' hsol' ↦ ?_, fun σ' R' h1sol ↦ ?_⟩
    · obtain ⟨hR'_gt, hρ'_eq, heq', hF2'⟩ := hTwo_root hQBar hsol'
      have hReq := (strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar).injOn
        hR'_gt.le hRs_gt.le (hF2'.trans hF2.symm)
      subst hReq; exact ⟨rfl, hρ'_eq, heq'⟩
    · rw [oneLayerStationarySol_iff hA1.isConsumptionRate_f hQ hQBar] at h1sol
      obtain ⟨hR'mem, _, hF1⟩ := h1sol
      have := (strictAntiOn_oneLayerGrowthFunc hA1.isConsumptionRate_f hA2
        (hQ.trans hQBar)).antitoneOn hR'mem.1 (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar)
        hR'mem.2
      linarith
  · have hQBar := hQT.trans hT; set Rc := criticalRadius f σ₀ σQ σBar
    obtain ⟨Rs0, hFRs⟩ := stationaryRadius_root hA1 hA2 hA3 hT
    set Rs := stationaryRadius f h g σ₀ σQ σBar ν; set σs := oneLayerProfile f σ₀ σBar Rs
    have hRc_le0 : oneLayerGrowthFunc f g σ₀ σBar Rc ≤ 0 := by
      rw [oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar]
      rcases eq_or_lt_of_le h_le with rfl | hlt
      · exact (criticalGrowthFunc_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT).le
      · exact ((criticalGrowthFunc_neg_iff hA1.isConsumptionRate_f hA2 hQ hQT hQBar).mpr hlt).le
    have hRs_le : Rs ≤ Rc := by
      by_contra hgt; push Not at hgt
      have h2 := (strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar) self_mem_Ici
        hgt.le hgt
      rw [tumorGrowthFunc_of_gt hgt] at hFRs
      rw [twoLayerGrowthFunc_at_criticalRadius g ν hA1 hQ hQBar,
        ← oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar] at h2
      linarith
    have hF1 : oneLayerGrowthFunc f g σ₀ σBar Rs = 0 := by rwa [← tumorGrowthFunc_of_le hRs_le]
    refine ⟨⟨Rs0, hRs_le⟩, hFRs, (oneLayerStationarySol_iff hA1.isConsumptionRate_f hQ hQBar).mpr
        ⟨⟨Rs0, hRs_le⟩, fun _ _ ↦ rfl, hF1⟩, fun σ' R' h1sol ↦ ?_, fun σ' ρ' R' h2sol ↦ ?_⟩
    · rw [oneLayerStationarySol_iff hA1.isConsumptionRate_f hQ hQBar] at h1sol
      obtain ⟨hR'mem, heq', hF1'⟩ := h1sol
      have hReq := (strictAntiOn_oneLayerGrowthFunc hA1.isConsumptionRate_f hA2
        (hQ.trans hQBar)).injOn hR'mem.1 Rs0 (hF1'.trans hF1.symm)
      subst hReq; exact ⟨rfl, heq'⟩
    · obtain ⟨hR'_gt, _, _, hF2'⟩ := hTwo_root hQBar h2sol
      have h2 := (strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar) self_mem_Ici
        hR'_gt.le hR'_gt
      rw [twoLayerGrowthFunc_at_criticalRadius g ν hA1 hQ hQBar,
        ← oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar] at h2
      linarith
  · have hg_nonpos : ¬ 0 < g σBar := not_lt.mpr <| (eq_or_lt_of_le h_le).elim
      (fun h ↦ h ▸ hA2.g_at_tilde.le) fun h ↦ (hA2.g_neg_of_lt hBar.le h).le
    refine ⟨by rw [stationaryRadius_def, ite_eq_right hg_nonpos],
      fun σ' ρ' R' h2sol ↦ ?_, fun σ' R' h1sol ↦ ?_⟩
    · have h_mono := strictMonoOn_twoLayerProfile (R := R') hA1 hQ h2sol.rho_pos
      have heq := ((isTwoLayerStationarySol_iff hA1 hQ).mp h2sol).2.2.1
      have h_neg_int : ∫ r in ρ'..R', g (σ' r) * r ^ 2 < 0 := by
        have hc : ContinuousOn (fun r ↦ -(g (σ' r) * r ^ 2)) (Icc ρ' R') :=
          ((hA2.contDiffOn_g.continuousOn.comp
            (h2sol.contDiffOn_one.continuousOn.mono (Icc_subset_Icc_left h2sol.rho_pos.le))
            fun r hr ↦ h2sol.ge_sigma0 r ⟨h2sol.rho_pos.le.trans hr.1, hr.2⟩).mul
            (continuousOn_id.pow 2)).neg
        have hpos : 0 < ∫ r in ρ'..R', -(g (σ' r) * r ^ 2) := by
          refine intervalIntegral.integral_pos h2sol.rho_lt_R hc (fun r hr ↦ ?_) ?_
          · have hr_le : σ' r ≤ σTilde := by
              rw [heq ⟨h2sol.rho_pos.le.trans hr.1.le, hr.2⟩]
              exact (h_mono.monotoneOn ⟨h2sol.rho_pos.le.trans hr.1.le, hr.2⟩
                (right_mem_Icc.mpr (h2sol.rho_pos.le.trans h2sol.rho_lt_R.le)) hr.2).trans
                ((heq (right_mem_Icc.mpr (h2sol.rho_pos.le.trans h2sol.rho_lt_R.le))).symm ▸
                  h2sol.at_R.symm ▸ h_le)
            rcases eq_or_lt_of_le hr_le with h_eq | h_lt
            · rw [h_eq, hA2.g_at_tilde, zero_mul, neg_zero]
            · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hA2.g_neg_of_lt
                (h2sol.ge_sigma0 r ⟨h2sol.rho_pos.le.trans hr.1.le, hr.2⟩) h_lt).le (sq_nonneg r))
          · have hmid_mem : (ρ' + R') / 2 ∈ Icc 0 R' :=
              ⟨by linarith [h2sol.rho_pos, h2sol.rho_lt_R], by linarith [h2sol.rho_lt_R]⟩
            have hlt : σ' ((ρ' + R') / 2) < σTilde := by
              rw [heq hmid_mem]
              exact (h_mono hmid_mem
                (right_mem_Icc.mpr (h2sol.rho_pos.le.trans h2sol.rho_lt_R.le))
                (by linarith [h2sol.rho_lt_R])).trans_le
                ((heq (right_mem_Icc.mpr (h2sol.rho_pos.le.trans h2sol.rho_lt_R.le))).symm ▸
                  h2sol.at_R.symm ▸ h_le)
            exact ⟨(ρ' + R') / 2, ⟨by linarith [h2sol.rho_lt_R], by linarith [h2sol.rho_lt_R]⟩,
              neg_pos.mpr (mul_neg_of_neg_of_pos (hA2.g_neg_of_lt (h2sol.ge_sigma0 _ hmid_mem)
                hlt) (sq_pos_of_pos (by linarith [h2sol.rho_pos, h2sol.rho_lt_R])))⟩
        rw [intervalIntegral.integral_neg] at hpos; linarith
      have hnu : 0 < ν / 3 * ρ' ^ 3 :=
        mul_pos (div_pos hA3.nu_pos (by norm_num)) (pow_pos h2sol.rho_pos 3)
      linarith [h2sol.volume_balance]
    · have heq := eqOn_oneLayerProfile_of_stationary hA1.isConsumptionRate_f hBar h1sol
      have hR := h1sol.R_pos
      have hmono := strictMonoOn_oneLayerProfile_r hA1.isConsumptionRate_f hBar hR
      have h_neg_int : ∫ r in (0 : ℝ)..R', g (σ' r) * r ^ 2 < 0 := by
        have hc : ContinuousOn (fun r ↦ -(g (σ' r) * r ^ 2)) (Icc 0 R') :=
          ((hA2.contDiffOn_g.continuousOn.comp h1sol.continuousOn h1sol.ge_sigma0).mul
            (continuousOn_id.pow 2)).neg
        have hpos : 0 < ∫ r in (0 : ℝ)..R', -(g (σ' r) * r ^ 2) := by
          refine intervalIntegral.integral_pos hR hc (fun r hr ↦ ?_) ?_
          · have hr_lt : σ' r ≤ σTilde := by
              rw [heq (Ioc_subset_Icc_self hr)]
              exact (hmono.monotoneOn (Ioc_subset_Icc_self hr) (right_mem_Icc.mpr hR.le) hr.2).trans
                ((oneLayerProfile_at_R hA1.isConsumptionRate_f hBar hR).symm ▸ h_le)
            rcases eq_or_lt_of_le hr_lt with h_eq | h_lt
            · rw [h_eq, hA2.g_at_tilde, zero_mul, neg_zero]
            · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hA2.g_neg_of_lt
                (h1sol.ge_sigma0 r (Ioc_subset_Icc_self hr)) h_lt).le (sq_nonneg r))
          · have hlt : σ' (R' / 2) < σTilde := by
              rw [heq ⟨(half_pos hR).le, (half_lt_self hR).le⟩]
              exact (hmono ⟨(half_pos hR).le, (half_lt_self hR).le⟩ (right_mem_Icc.mpr hR.le)
                (half_lt_self hR)).trans_le
                ((oneLayerProfile_at_R hA1.isConsumptionRate_f hBar hR).symm ▸ h_le)
            exact ⟨R' / 2, ⟨(half_pos hR).le, (half_lt_self hR).le⟩,
              neg_pos.mpr (mul_neg_of_neg_of_pos (hA2.g_neg_of_lt (h1sol.ge_sigma0 _
                ⟨(half_pos hR).le, (half_lt_self hR).le⟩) hlt) (sq_pos_of_pos (half_pos hR)))⟩
        rw [intervalIntegral.integral_neg] at hpos; linarith
      linarith [h1sol.volume_balance]

/-! ### 3. Two-Sided Linear Slope Estimates at `R_c` -/

private lemma twoLayerEta_sq_ge_sub_Rc {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    let Rc := criticalRadius f σ₀ σQ σBar
    let b₀ := min (Rc + 1) (twoLayerRadius f h σ₀ σQ σBar 1)
    ∃ c_eta > 0, ∀ R ∈ Icc Rc b₀, c_eta * (R - Rc) ≤ (twoLayerEta f h σ₀ σQ σBar R) ^ 2 := by
  set Rc := criticalRadius f σ₀ σQ σBar
  set R₁ := twoLayerRadius f h σ₀ σQ σBar 1
  set b₀ := min (Rc + 1) R₁
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have hR₁_gt : Rc < R₁ := by
    have h1 := strictMonoOn_twoLayerRadius hA1 hQ hQBar self_mem_Ici (by norm_num) one_pos
    rwa [twoLayerRadius_zero_eq] at h1
  have hRc_b₀ : Rc < b₀ := lt_min (lt_add_one Rc) hR₁_gt
  have hb₀_pos : 0 < b₀ := hRc_pos.trans hRc_b₀
  set M := (1 / 3 : ℝ) * h σQ + 1
  have hM : 0 < M := by dsimp [M]; linarith [hA1.h_pos hQ]
  obtain ⟨C₀, hC₀, hbound⟩ := shellIVP_sub_shellSolZero_le_mul_sq hA1.isConsumptionRate_f hQ.le
    hb₀_pos.le hM.le
  set v₀ := shellSolZero f σ₀ σQ
  have hfQ_pos : 0 < f σQ := hA1.f_pos hQ
  refine ⟨f σQ * Rc / (3 * C₀ * b₀ ^ 2), by positivity, fun R hR ↦ ?_⟩
  rcases eq_or_lt_of_le hR.1 with rfl | hRcR
  · simpa using sq_nonneg _
  set ρ := twoLayerCoreRadius f h σ₀ σQ σBar R
  set η := twoLayerEta f h σ₀ σQ σBar R
  have hρ0 := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR.1).1
  have hR_eq := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR.1).2
  have hρ1 : ρ ≤ 1 := by
    have hm := (strictMonoOn_twoLayerCoreRadius hA1 hQ hQBar).monotoneOn hR.1
      (hRc_b₀.le.trans (min_le_right _ _)) (hR.2.trans (min_le_right _ _))
    change ρ ≤ twoLayerCoreRadius f h σ₀ σQ σBar R₁ at hm
    rwa [show R₁ = twoLayerRadius f h σ₀ σQ σBar 1 from rfl,
      twoLayerCoreRadius_twoLayerRadius hA1 hQ hQBar zero_le_one] at hm
  have hS0 : 0 ≤ quiescentFlux h σ₀ σQ ρ := quiescentFlux_nonneg_of hA1 hQ ρ hρ0
  have hS_le : quiescentFlux h σ₀ σQ ρ ≤ M * ρ := by
    rcases eq_or_lt_of_le hρ0 with h0 | hpos
    · have h0' : ρ = 0 := h0.symm
      rw [h0', quiescentFlux_zero, mul_zero]
    · have := (quiescentFlux_lt hA1 hQ hpos).le; dsimp [M]; nlinarith
  have hρR : R ∈ Icc ρ (max b₀ 1) :=
    ⟨(twoLayerCoreRadius_lt_self hA1 hQ hQBar hR.1).le, hR.2.trans (le_max_left _ _)⟩
  have hbd := hbound ρ ⟨hρ0, hρ1⟩ (quiescentFlux h σ₀ σQ ρ) ⟨hS0, hS_le⟩ R hρR
  have hv_bar : shellIVP f σ₀ σQ ρ (quiescentFlux h σ₀ σQ ρ) R = σBar := by
    have hs := shellIVP_shootRadius hA1.isConsumptionRate_f hQ hQBar hρ0 hS0
    rwa [← twoLayerRadius_def, hR_eq] at hs
  have hv₀_Rc : v₀ Rc = σBar := shellSolZero_criticalRadius hA1.isConsumptionRate_f hQ hQBar
  have hv₀_diff_le : v₀ R - v₀ Rc ≤ C₀ * ρ ^ 2 := by
    rw [hv₀_Rc, ← hv_bar]; exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hbd)
  have h_deriv_ge : ∀ r ∈ Icc Rc R, f σQ / 3 * Rc ≤ deriv v₀ r := fun r hr ↦ by
    have hr0 : 0 < r := hRc_pos.trans_le hr.1
    rw [(hasDerivAt_shellSolZero_pos hA1.isConsumptionRate_f σQ hr0).deriv,
      shellSolZero_deriv_eq_div_sq hA1.isConsumptionRate_f σQ hr0]
    have hc_int : ContinuousOn (fun s ↦ s ^ 2 * fExt f σ₀ (v₀ s)) (Icc 0 r) :=
      (continuousOn_pow 2).mul ((contDiff_fExt hA1.isConsumptionRate_f).continuous.comp_continuousOn
        ((continuousOn_shellSolZero hA1.isConsumptionRate_f σQ).mono Icc_subset_Ici_self))
    have hin := intervalIntegral.integral_mono_on (μ := volume) hr0.le
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 2 * f σQ) (Icc 0 r)
        ).intervalIntegrable_of_Icc hr0.le)
      (hc_int.intervalIntegrable_of_Icc hr0.le) fun s hs ↦ by
        have hge := shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f hQ.le hs.1
        rw [fExt_eq_of_ge (hQ.le.trans hge)]
        exact mul_le_mul_of_nonneg_left
          (hA1.strictMonoOn_f.monotoneOn hQ.le (hQ.le.trans hge) hge) (sq_nonneg s)
    rw [intervalIntegral.integral_mul_const, integral_pow] at hin
    have hdiv : f σQ / 3 * r ≤
        (1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * fExt f σ₀ (v₀ s) := by
      calc f σQ / 3 * r = (1 / r ^ 2) * (r ^ 3 / 3 * f σQ) := by field_simp [hr0.ne']
        _ ≤ (1 / r ^ 2) * _ := mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) hin)
            (by positivity)
    exact (mul_le_mul_of_nonneg_left hr.1 (by positivity)).trans hdiv
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope v₀ (deriv v₀) hRcR
    ((continuousOn_shellSolZero hA1.isConsumptionRate_f σQ).mono fun _ hr ↦
      hRc_pos.le.trans hr.1) fun r hr ↦
    (hasDerivAt_shellSolZero_pos hA1.isConsumptionRate_f σQ (hRc_pos.trans hr.1)).congr_deriv
      (hasDerivAt_shellSolZero_pos hA1.isConsumptionRate_f σQ (hRc_pos.trans hr.1)).deriv.symm
  have hmv : f σQ / 3 * Rc ≤ (v₀ R - v₀ Rc) / (R - Rc) :=
    hsl ▸ h_deriv_ge ξ (Ioo_subset_Icc_self hξ)
  have hv₀_diff_ge : (f σQ / 3 * Rc) * (R - Rc) ≤ v₀ R - v₀ Rc :=
    (le_div_iff₀ (sub_pos.mpr hRcR)).mp hmv
  have hηR : ρ = η * R := (twoLayerEta_mul_radius hA1 hQ hQBar hR.1).symm
  have hρ_le_η : ρ ≤ η * b₀ :=
    hηR ▸ mul_le_mul_of_nonneg_left hR.2 (twoLayerEta_nonneg hA1 hQ hQBar hR.1)
  have hρ2_le : ρ ^ 2 ≤ η ^ 2 * b₀ ^ 2 :=
    (pow_le_pow_left₀ hρ0 hρ_le_η 2).trans_eq (mul_pow η b₀ 2)
  have h_chain : (f σQ / 3 * Rc) * (R - Rc) ≤ C₀ * (η ^ 2 * b₀ ^ 2) :=
    (hv₀_diff_ge.trans hv₀_diff_le).trans (mul_le_mul_of_nonneg_left hρ2_le hC₀.le)
  calc f σQ * Rc / (3 * C₀ * b₀ ^ 2) * (R - Rc)
      = ((f σQ / 3 * Rc) * (R - Rc)) / (C₀ * b₀ ^ 2) := by ring
    _ ≤ (C₀ * (η ^ 2 * b₀ ^ 2)) / (C₀ * b₀ ^ 2) :=
        div_le_div_of_nonneg_right h_chain (by positivity)
    _ = η ^ 2 := by field_simp [hC₀.ne', hb₀_pos.ne']

private lemma radialLaplacian_criticalScaled_eq {f : ℝ → ℝ} {σ₀ σQ Rc s : ℝ}
    (hf : IsConsumptionRate f σ₀) (hQ : σ₀ ≤ σQ) (hRc : 0 < Rc) (hs : 0 < s) :
    let uce : ℝ → ℝ := fun x ↦ evenShellSolZero f σ₀ σQ (x * Rc)
    HasDerivAt uce (Rc * deriv (shellSolZero f σ₀ σQ) (s * Rc)) s ∧
    HasDerivAt (deriv uce) (Rc ^ 2 * f (uce s) - 2 / s * deriv uce s) s := by
  set v₀ := shellSolZero f σ₀ σQ
  set uce : ℝ → ℝ := fun x ↦ evenShellSolZero f σ₀ σQ (x * Rc)
  have hu1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt uce (Rc * deriv v₀ (x * Rc)) x := fun x hx ↦ by
    have hxRc : 0 < x * Rc := mul_pos hx hRc
    have hev : uce =ᶠ[𝓝 x] fun y ↦ v₀ (y * Rc) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦
        evenShellSolZero_eq_of_nonneg _ _ _ (mul_nonneg hy.le hRc.le)
    have hd := (hasDerivAt_shellSolZero_pos hf σQ hxRc).congr_deriv
      (hasDerivAt_shellSolZero_pos hf σQ hxRc).deriv.symm
    exact ((hd.comp x ((hasDerivAt_id x).mul_const Rc)).congr_of_eventuallyEq hev).congr_deriv
      (by simp [v₀, mul_comm])
  have hev_duce : deriv uce =ᶠ[𝓝 s] fun x ↦ Rc * deriv v₀ (x * Rc) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ (hu1 x hx).deriv
  have hc2 := ((hasDerivAt_deriv_shellSolZero_pos hf σQ (mul_pos hs hRc)).comp s
    ((hasDerivAt_id s).mul_const Rc)).const_mul Rc
  have hval : v₀ (s * Rc) = uce s :=
    (evenShellSolZero_eq_of_nonneg _ _ _ (mul_nonneg hs.le hRc.le)).symm
  have hge : σ₀ ≤ uce s :=
    hQ.trans (hval ▸ shellSolZero_ge_sigmaHat hf hQ (mul_nonneg hs.le hRc.le))
  refine ⟨hu1 s hs, (hc2.congr_of_eventuallyEq hev_duce).congr_deriv ?_⟩
  change Rc * ((fExt f σ₀ (v₀ (s * Rc)) - 2 / (s * Rc) * deriv v₀ (s * Rc)) * (1 * Rc)) =
    Rc ^ 2 * f (uce s) - 2 / s * deriv uce s
  rw [hval, fExt_eq_of_ge hge, (hu1 s hs).deriv]
  field_simp [hs.ne', hRc.ne']

private lemma twoLayerScaledProfile_sub_critical_barrier {f h : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    let Rc := criticalRadius f σ₀ σQ σBar
    let b₀ := min (Rc + 1) (twoLayerRadius f h σ₀ σQ σBar 1)
    ∃ ε > 0, ∀ R ∈ Ioo Rc b₀, ∀ s ∈ Icc (twoLayerEta f h σ₀ σQ σBar R) 1,
      twoLayerScaledProfile f h σ₀ σQ σBar R s ≤
        criticalScaledProfile f σ₀ σQ σBar s - ε * (R - Rc) * (1 - s ^ 2) := by
  set Rc := criticalRadius f σ₀ σQ σBar
  set b₀ := min (Rc + 1) (twoLayerRadius f h σ₀ σQ σBar 1)
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  obtain ⟨c_eta, hc_eta, h_eta_sq⟩ := twoLayerEta_sq_ge_sub_Rc hA1 hQ hQBar
  obtain ⟨Mf, hMf0, hMf_lip, _⟩ := exists_lipschitz_fExt hA1.isConsumptionRate_f
  have hfQ_pos : 0 < f σQ := hA1.f_pos hQ
  set ε : ℝ := min ((f σQ / 6) * Rc ^ 2 * c_eta) (Rc * f σQ / (6 + b₀ ^ 2 * Mf + 1))
  have hε_pos : 0 < ε := by
    have hb₀_pos : 0 < b₀ := hRc_pos.trans (lt_min (lt_add_one Rc) (by
      have h1 := strictMonoOn_twoLayerRadius hA1 hQ hQBar self_mem_Ici (by norm_num) one_pos
      rwa [twoLayerRadius_zero_eq] at h1))
    exact lt_min (by positivity) (div_pos (mul_pos hRc_pos hfQ_pos) (by positivity))
  refine ⟨ε, hε_pos, fun R hR ↦ ?_⟩
  set η := twoLayerEta f h σ₀ σQ σBar R
  set uR := twoLayerScaledProfile f h σ₀ σQ σBar R
  set v₀ := shellSolZero f σ₀ σQ
  set uce : ℝ → ℝ := fun x ↦ evenShellSolZero f σ₀ σQ (x * Rc)
  set φ : ℝ → ℝ := fun x ↦ ε * (R - Rc) * (1 - x ^ 2)
  set w : ℝ → ℝ := fun x ↦ uR x - uce x + φ x
  have hη := twoLayerEta_mem_Ioo hA1 hQ hQBar hR.1
  have hbvp := (lem2_3_existsUnique hA1 hQ hQBar hR.1.le).1
  have huce_c2 : ContDiff ℝ 2 uce :=
    (contDiff_evenShellSolZero hA1.isConsumptionRate_f σQ).comp (contDiff_id.mul contDiff_const)
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))
  have huR_c2 : ContDiffOn ℝ 2 uR (Ioo η 1) := hbvp.contDiffOn_Ioc.mono Ioo_subset_Ioc_self
  have hw_cont : ContinuousOn w (Icc η 1) :=
    (hbvp.continuousOn.sub huce_c2.continuous.continuousOn).add hφ_c2.continuous.continuousOn
  have hw_c2 : ContDiffOn ℝ 2 w (Ioo η 1) :=
    (huR_c2.sub huce_c2.contDiffOn).add hφ_c2.contDiffOn
  have hw_eta : w η ≤ 0 := by
    have h_quad := shellSolZero_sub_sigmaHat_ge_quad hA1.isConsumptionRate_f hQ.le
      (mul_nonneg hη.1.le hRc_pos.le)
    have h_uce_eta : uce η = v₀ (η * Rc) :=
      evenShellSolZero_eq_of_nonneg _ _ _ (mul_nonneg hη.1.le hRc_pos.le)
    have huR_eta : uR η = σQ := twoLayerScaledProfile_at_eta hA1 hQ hQBar hR.1.le
    have h_one_sub : 1 - η ^ 2 ≤ 1 := by nlinarith [sq_nonneg η]
    have hε1 : ε ≤ (f σQ / 6) * Rc ^ 2 * c_eta := min_le_left _ _
    have h_φ_le : φ η ≤ (f σQ / 6) * (η * Rc) ^ 2 :=
      calc φ η = ε * (R - Rc) * (1 - η ^ 2) := rfl
        _ ≤ ε * (R - Rc) * 1 :=
          mul_le_mul_of_nonneg_left h_one_sub (mul_nonneg hε_pos.le (sub_nonneg.mpr hR.1.le))
        _ ≤ ((f σQ / 6) * Rc ^ 2 * c_eta) * (R - Rc) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hε1 (sub_nonneg.mpr hR.1.le)
        _ = (f σQ / 6) * Rc ^ 2 * (c_eta * (R - Rc)) := by ring
        _ ≤ (f σQ / 6) * Rc ^ 2 * η ^ 2 :=
          mul_le_mul_of_nonneg_left (h_eta_sq R ⟨hR.1.le, hR.2.le⟩) (by positivity)
        _ = (f σQ / 6) * (η * Rc) ^ 2 := by ring
    dsimp [w]; rw [huR_eta, h_uce_eta]; linarith
  have hw_one : w 1 ≤ 0 := by
    have huR_one : uR 1 = σBar := twoLayerScaledProfile_at_one hA1 hQ hQBar hR.1.le
    have huce_one : uce 1 = σBar := by
      dsimp [uce]; rw [one_mul, evenShellSolZero_eq_of_nonneg _ _ _ hRc_pos.le]
      exact shellSolZero_criticalRadius hA1.isConsumptionRate_f hQ hQBar
    have hφ_one : φ 1 = 0 := by dsimp [φ]; ring
    dsimp [w]; linarith
  have hw_ode : ∀ s ∈ Ioo η 1, 0 < w s → 0 < radialLaplacian w s := fun s hs hws ↦ by
    have hs0 : 0 < s := hη.1.trans hs.1
    have huce_d1 : ∀ x ∈ Ioo η 1, HasDerivAt uce (deriv uce x) x := fun x hx ↦
      have hd := (radialLaplacian_criticalScaled_eq hA1.isConsumptionRate_f hQ.le hRc_pos
        (hη.1.trans hx.1)).1
      hd.congr_deriv hd.deriv.symm
    have huce_d2 : HasDerivAt (deriv uce) (Rc ^ 2 * f (uce s) - 2 / s * deriv uce s) s :=
      (radialLaplacian_criticalScaled_eq hA1.isConsumptionRate_f hQ.le hRc_pos hs0).2
    have hφ_d1 : ∀ x : ℝ, HasDerivAt φ (-2 * ε * (R - Rc) * x) x := fun x ↦
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).const_mul
        (ε * (R - Rc))).congr_deriv (by ring)
    have hφ_d2 : HasDerivAt (deriv φ) (-2 * ε * (R - Rc)) s := by
      have hev : deriv φ =ᶠ[𝓝 s] fun x ↦ -2 * ε * (R - Rc) * x :=
        Eventually.of_forall fun x ↦ (hφ_d1 x).deriv
      exact (((hasDerivAt_id s).const_mul (-2 * ε * (R - Rc))).congr_of_eventuallyEq
        hev).congr_deriv (by ring)
    have hw_d1 : ∀ x ∈ Ioo η 1, HasDerivAt w (deriv uR x - deriv uce x + deriv φ x) x :=
      fun x hx ↦
        ((hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo huR_c2 hx).sub (huce_d1 x hx)).add
          ((hφ_d1 x).congr_deriv (hφ_d1 x).deriv.symm)
    have hev_dw : deriv w =ᶠ[𝓝 s] fun x ↦ deriv uR x - deriv uce x + deriv φ x :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun x hx ↦ (hw_d1 x hx).deriv
    have hw_d2 := ((((hasDerivAt_deriv_of_contDiffOn_isOpen isOpen_Ioo huR_c2 hs).sub huce_d2).add
      hφ_d2).congr_of_eventuallyEq hev_dw).deriv
    have hlap_uR : deriv (deriv uR) s + 2 / s * deriv uR s = R ^ 2 * f (uR s) := by
      simpa [radialLaplacian_def] using hbvp.ode s hs
    have hlap_w : radialLaplacian w s =
        R ^ 2 * f (uR s) - Rc ^ 2 * f (uce s) - 6 * ε * (R - Rc) := by
      rw [radialLaplacian_def, (hw_d1 s hs).deriv, hw_d2, (hφ_d1 s).deriv]
      have hsub_uR : deriv (deriv uR) s = R ^ 2 * f (uR s) - 2 / s * deriv uR s := by linarith
      have hs' : 2 / s * s = 2 := by field_simp [hs0.ne']
      have h_s : 2 / s * (deriv uR s - deriv uce s + -2 * ε * (R - Rc) * s) =
          2 / s * deriv uR s - 2 / s * deriv uce s - 4 * ε * (R - Rc) :=
        calc 2 / s * (deriv uR s - deriv uce s + -2 * ε * (R - Rc) * s)
            = 2 / s * deriv uR s - 2 / s * deriv uce s -
                2 * ε * (R - Rc) * (2 / s * s) := by ring
          _ = 2 / s * deriv uR s - 2 / s * deriv uce s - 4 * ε * (R - Rc) := by
              rw [hs']; ring
      linarith
    have huce_ge : σQ ≤ uce s := by
      dsimp [uce]; rw [evenShellSolZero_eq_of_nonneg _ _ _ (mul_pos hs0 hRc_pos).le]
      exact shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f hQ.le (mul_pos hs0 hRc_pos).le
    have huR_ge : σQ ≤ uR s := twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR.1.le hs.1.le
    have hR_rc_pos : 0 < R - Rc := sub_pos.mpr hR.1
    have hf_ge : f σQ ≤ f (uce s) :=
      hA1.strictMonoOn_f.monotoneOn hQ.le (hQ.le.trans huce_ge) huce_ge
    have hR2_diff : 2 * Rc * f σQ * (R - Rc) ≤ (R ^ 2 - Rc ^ 2) * f (uce s) :=
      calc 2 * Rc * f σQ * (R - Rc) ≤ (R + Rc) * f σQ * (R - Rc) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith [hR.1]) hfQ_pos.le) hR_rc_pos.le
        _ ≤ (R + Rc) * f (uce s) * (R - Rc) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hf_ge (by linarith [hRc_pos, hR.1])) hR_rc_pos.le
        _ = (R ^ 2 - Rc ^ 2) * f (uce s) := by ring
    have h_f_diff : (2 * Rc * f σQ - b₀ ^ 2 * Mf * ε) * (R - Rc) ≤
        R ^ 2 * f (uR s) - Rc ^ 2 * f (uce s) := by
      rcases le_or_gt (uce s) (uR s) with hle | hlt
      · have hf_mon : f (uce s) ≤ f (uR s) :=
          hA1.strictMonoOn_f.monotoneOn (hQ.le.trans huce_ge) (hQ.le.trans huR_ge) hle
        have h1 : 0 ≤ R ^ 2 * (f (uR s) - f (uce s)) :=
          mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hf_mon)
        have h2 : 0 ≤ b₀ ^ 2 * Mf * ε * (R - Rc) := by positivity
        linarith
      · have hs2 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
        have hφ_lt : φ s ≤ ε * (R - Rc) :=
          calc φ s = ε * (R - Rc) * (1 - s ^ 2) := rfl
            _ ≤ ε * (R - Rc) * 1 :=
              mul_le_mul_of_nonneg_left hs2 (mul_nonneg hε_pos.le hR_rc_pos.le)
            _ = ε * (R - Rc) := mul_one _
        have h_gap : uce s - uR s < ε * (R - Rc) := by dsimp [w] at hws; linarith
        have hlip := hMf_lip.dist_le_mul (uce s) (uR s)
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hMf0,
          fExt_eq_of_ge (hQ.le.trans huce_ge), fExt_eq_of_ge (hQ.le.trans huR_ge),
          abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr (hA1.strictMonoOn_f
            (hQ.le.trans huR_ge) (hQ.le.trans huce_ge) hlt))] at hlip
        have hR2_le : R ^ 2 ≤ b₀ ^ 2 := by
          exact pow_le_pow_left₀ (hRc_pos.trans hR.1).le hR.2.le 2
        have hf_sub : R ^ 2 * (f (uce s) - f (uR s)) ≤ b₀ ^ 2 * Mf * ε * (R - Rc) :=
          calc R ^ 2 * (f (uce s) - f (uR s))
              ≤ b₀ ^ 2 * (Mf * (uce s - uR s)) := mul_le_mul hR2_le hlip
                (sub_nonneg.mpr (hA1.strictMonoOn_f.monotoneOn (hQ.le.trans huR_ge)
                  (hQ.le.trans huce_ge) hlt.le)) (sq_nonneg b₀)
            _ ≤ b₀ ^ 2 * (Mf * (ε * (R - Rc))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_gap.le hMf0) (sq_nonneg b₀)
            _ = b₀ ^ 2 * Mf * ε * (R - Rc) := by ring
        linarith
    have hε2 : ε ≤ Rc * f σQ / (6 + b₀ ^ 2 * Mf + 1) := min_le_right _ _
    have hden : 0 < 6 + b₀ ^ 2 * Mf + 1 := by positivity
    have h1 : (6 + b₀ ^ 2 * Mf + 1) * ε ≤ Rc * f σQ := (le_div_iff₀' hden).mp hε2
    have hε_bound : (6 + b₀ ^ 2 * Mf) * ε < 2 * Rc * f σQ :=
      calc (6 + b₀ ^ 2 * Mf) * ε < (6 + b₀ ^ 2 * Mf + 1) * ε := by linarith [hε_pos]
        _ ≤ Rc * f σQ := h1
        _ ≤ 2 * Rc * f σQ := by linarith [mul_pos hRc_pos hfQ_pos]
    have h_pos_coef : 0 < 2 * Rc * f σQ - (6 + b₀ ^ 2 * Mf) * ε := sub_pos.mpr hε_bound
    have h_mul := mul_pos h_pos_coef hR_rc_pos
    rw [hlap_w]; linarith
  have hnonpos := radial_nonpos_on_Icc hw_cont hw_c2 hw_eta hw_one hw_ode
  intro s hs
  have hs0 : 0 ≤ s := (twoLayerEta_nonneg hA1 hQ hQBar hR.1.le).trans hs.1
  have huc_eq : uce s = criticalScaledProfile f σ₀ σQ σBar s := by
    rw [criticalScaledProfile_def]
    exact evenShellSolZero_eq_of_nonneg _ _ _ (mul_nonneg hs0 hRc_pos.le)
  have hle := hnonpos s hs
  dsimp [w, φ] at hle; rw [huc_eq] at hle; linarith

private lemma exists_derivWithin_g_pos_Icc {g : ℝ → ℝ} {σ₀ σQ σTilde σBar : ℝ}
    (hA2 : ConditionA2 g σ₀ σTilde) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ∃ c_val ∈ Ioo σQ σBar, ∃ δ_g > 0, ∃ c_g > 0,
      Icc (c_val - δ_g) (c_val + δ_g) ⊆ Ioo σQ σBar ∧
      ∀ y₁ y₂, y₁ ∈ Icc (c_val - δ_g) (c_val + δ_g) →
        y₂ ∈ Icc (c_val - δ_g) (c_val + δ_g) → y₁ ≤ y₂ → c_g * (y₂ - y₁) ≤ g y₂ - g y₁ := by
  have hg_lt : g σQ < g σBar := hA2.strictMonoOn_g hQ.le (hQ.le.trans hQBar.le) hQBar
  obtain ⟨c_val, hc_val, hsl_g⟩ := exists_deriv_eq_slope g hQBar
    (hA2.contDiffOn_g.continuousOn.mono fun _ hx ↦ hQ.le.trans hx.1) fun x hx ↦
      ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        (mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, hQ.trans hx.1⟩)
        ).differentiableWithinAt
  have hmem_c : Ici σ₀ ∈ 𝓝 c_val :=
    mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, hQ.trans hc_val.1⟩
  have hdg_pos : 0 < derivWithin g (Ici σ₀) c_val := by
    have hdg := ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt hmem_c).hasDerivAt
    rw [← derivWithin_of_mem_nhds hmem_c] at hdg; rw [← hdg.deriv, hsl_g]
    exact div_pos (sub_pos.mpr hg_lt) (sub_pos.mpr hQBar)
  set c_g := derivWithin g (Ici σ₀) c_val / 2
  have hc_g_pos : 0 < c_g := half_pos hdg_pos
  have hdg_cont : ContinuousAt (derivWithin g (Ici σ₀)) c_val :=
    (hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).continuousAt hmem_c
  obtain ⟨δ_g₁, hδ_g₁, hball_dg⟩ := Metric.continuousAt_iff.mp hdg_cont c_g hc_g_pos
  set δ_g := min (δ_g₁ / 2) (min (c_val - σQ) (σBar - c_val) / 2)
  have hδ_g_pos : 0 < δ_g :=
    lt_min (half_pos hδ_g₁) (half_pos (lt_min (sub_pos.mpr hc_val.1) (sub_pos.mpr hc_val.2)))
  have hIcc_g : Icc (c_val - δ_g) (c_val + δ_g) ⊆ Ioo σQ σBar := fun y hy ↦
    ⟨by have h1 : δ_g ≤ (c_val - σQ) / 2 := (min_le_right _ _).trans
          (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two); linarith [hy.1, hc_val.1],
     by have h2 : δ_g ≤ (σBar - c_val) / 2 := (min_le_right _ _).trans
          (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two); linarith [hy.2, hc_val.2]⟩
  refine ⟨c_val, hc_val, δ_g, hδ_g_pos, c_g, hc_g_pos, hIcc_g, fun y₁ y₂ hy₁ hy₂ hy12 ↦ ?_⟩
  rcases eq_or_lt_of_le hy12 with rfl | hlt
  · simp
  have hsub : Icc y₁ y₂ ⊆ Ioo σQ σBar := fun y hy ↦ hIcc_g ⟨hy₁.1.trans hy.1, hy.2.trans hy₂.2⟩
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope g (derivWithin g (Ici σ₀)) hlt
    (hA2.contDiffOn_g.continuousOn.mono fun y hy ↦ hQ.le.trans (hsub hy).1.le) fun y hy ↦ by
      have hm : Ici σ₀ ∈ 𝓝 y := mem_nhds_iff.mpr
        ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, hQ.trans (hsub (Ioo_subset_Icc_self hy)).1⟩
      exact ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt hm
        ).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hm).symm
  have hξ_mem : ξ ∈ Icc (c_val - δ_g) (c_val + δ_g) := ⟨hy₁.1.trans hξ.1.le, hξ.2.le.trans hy₂.2⟩
  have hd_lt : dist ξ c_val < δ_g₁ := by
    have h1 : δ_g ≤ δ_g₁ / 2 := min_le_left _ _; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hξ_mem.1, hδ_g₁], by linarith [hξ_mem.2, hδ_g₁]⟩
  have hb := hball_dg hd_lt; rw [Real.dist_eq] at hb
  have hge : c_g ≤ derivWithin g (Ici σ₀) ξ := by dsimp [c_g] at *; linarith [(abs_lt.mp hb).1]
  rwa [hsl, le_div_iff₀ (sub_pos.mpr hlt)] at hge

private lemma twoLayerGrowthFunc_linear_at_criticalRadius {f h : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σQ σTilde σBar : ℝ} (ν : ℝ)
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hQBar : σQ < σBar) :
    let Rc := criticalRadius f σ₀ σQ σBar
    ∃ δ > 0, ∃ c > 0, ∀ R ∈ Icc Rc (Rc + δ),
      c * (R - Rc) ≤ twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc -
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν R := by
  have hQ := hA3.sigma0_lt_sigmaQ
  set Rc := criticalRadius f σ₀ σQ σBar
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  obtain ⟨c_val, hc_val, δ_g, hδ_g_pos, c_g, hc_g_pos, _, h_g_mvt⟩ :=
    exists_derivWithin_g_pos_Icc hA2 hQ hQBar
  set uc := criticalScaledProfile f σ₀ σQ σBar
  have huc_cont : ContinuousOn uc (Icc 0 1) := by
    refine ((continuousOn_shellSolZero hA1.isConsumptionRate_f σQ).comp
      (continuous_id.mul continuous_const).continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ mul_nonneg hs.1 hRc_pos.le).congr fun s _ ↦ ?_
    simp [uc, criticalScaledProfile_def]
  have huc_0 : uc 0 = σQ := criticalScaledProfile_zero hA1.isConsumptionRate_f σQ σBar
  have huc_1 : uc 1 = σBar := criticalScaledProfile_one hA1.isConsumptionRate_f hQ hQBar
  obtain ⟨s₀, hs₀, huc_s₀⟩ := intermediate_value_Icc zero_le_one huc_cont
    ⟨huc_0.symm ▸ hc_val.1.le, huc_1.symm ▸ hc_val.2.le⟩
  have hs₀_0 : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by
    rw [← h0, huc_0] at huc_s₀; linarith [hc_val.1]
  have hs₀_1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h1 ↦ by
    rw [h1, huc_1] at huc_s₀; linarith [hc_val.2]
  obtain ⟨rs, hrs, hball_uc⟩ := Metric.continuousAt_iff.mp
    (huc_cont.continuousAt (Icc_mem_nhds hs₀_0 hs₀_1)) (δ_g / 2) (half_pos hδ_g_pos)
  set θ := min (s₀ / 2) (min ((1 - s₀) / 2) (rs / 2))
  have hθ : 0 < θ :=
    lt_min (half_pos hs₀_0) (lt_min (half_pos (sub_pos.mpr hs₀_1)) (half_pos hrs))
  set s₁ := s₀ - θ; set s₂ := s₀ + θ
  have hs₁_pos : 0 < s₁ := by
    dsimp [s₁, θ]; linarith [min_le_left (s₀ / 2) (min ((1 - s₀) / 2) (rs / 2))]
  have hs₁₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hs₂_lt : s₂ < 1 := by
    have hθ_lt : θ ≤ (1 - s₀) / 2 :=
      (min_le_right (s₀ / 2) _).trans (min_le_left ((1 - s₀) / 2) (rs / 2))
    dsimp [s₂]; linarith [sub_pos.mpr hs₀_1]
  have h_uc_near : ∀ s ∈ Icc s₁ s₂, |uc s - c_val| < δ_g / 2 := fun s hs ↦ by
    have hθr : θ ≤ rs / 2 := (min_le_right (s₀ / 2) _).trans (min_le_right ((1 - s₀) / 2) _)
    have hd : dist s s₀ < rs := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by dsimp [s₁] at hs; linarith only [hs.1, hθr, hrs],
        by dsimp [s₂] at hs; linarith only [hs.2, hθr, hrs]⟩
    simpa [Real.dist_eq, huc_s₀] using hball_uc hd
  set b₀ := min (Rc + 1) (twoLayerRadius f h σ₀ σQ σBar 1)
  have hR₁_gt : Rc < twoLayerRadius f h σ₀ σQ σBar 1 := by
    have h1 := strictMonoOn_twoLayerRadius hA1 hQ hQBar self_mem_Ici (by norm_num) one_pos
    rwa [twoLayerRadius_zero_eq] at h1
  have hRc_b₀ : Rc < b₀ := lt_min (lt_add_one Rc) hR₁_gt
  have hb₀_pos : 0 < b₀ := hRc_pos.trans hRc_b₀
  obtain ⟨ε, hε_pos, h_bar⟩ := twoLayerScaledProfile_sub_critical_barrier hA1 hQ hQBar
  set M_f := (1 / 3 : ℝ) * h σQ + 1
  have hM_f : 0 < M_f := by dsimp [M_f]; linarith [hA1.h_pos hQ]
  obtain ⟨C₀, hC₀, hbound⟩ := shellIVP_sub_shellSolZero_le_mul_sq hA1.isConsumptionRate_f hQ.le
    hb₀_pos.le hM_f.le
  obtain ⟨Lv, hLv0, hLv⟩ := shellSolZero_lipschitz_Icc (σQ := σQ) hA1.isConsumptionRate_f
    le_rfl (hb₀_pos.le.trans (le_max_left b₀ 1))
  obtain ⟨δ₁, hδ₁, hball_η⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_twoLayerEta hA1 hQ hQBar Rc self_mem_Ici) s₁ hs₁_pos
  set ρ_lim_bd := min 1 (Real.sqrt (δ_g / (4 * C₀)))
  have hρ_lim_pos : 0 < ρ_lim_bd := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨δ₂, hδ₂, hball_ρ⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_twoLayerCoreRadius hA1 hQ hQBar Rc self_mem_Ici) ρ_lim_bd hρ_lim_pos
  set δ := min ((b₀ - Rc) / 2) (min (δ₁ / 2) (min (δ₂ / 2) (δ_g / (4 * (Lv + 1)))))
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hRc_b₀))
    (lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (by positivity)))
  have hδ_b₀ : δ ≤ (b₀ - Rc) / 2 := min_le_left _ _
  have hδ_lt_b₀ : Rc + δ < b₀ := by linarith only [sub_pos.mpr hRc_b₀, hδ_b₀]
  set c₂ := c_g * ε * (1 - s₂ ^ 2) * ((s₂ ^ 3 - s₁ ^ 3) / 3)
  have hc₂_pos : 0 < c₂ := by
    have h1s : 0 < 1 - s₂ ^ 2 := by nlinarith [hs₁_pos, hs₁₂, hs₂_lt]
    have hs3 : 0 < s₂ ^ 3 - s₁ ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hs₁₂ hs₁_pos.le (by decide))
    exact mul_pos (mul_pos (mul_pos hc_g_pos hε_pos) h1s) (div_pos hs3 (by norm_num))
  refine ⟨δ, hδ_pos, c₂, hc₂_pos, fun R hR ↦ ?_⟩
  rcases eq_or_lt_of_le hR.1 with rfl | hRcR
  · simp
  have hR_b₀ : R ∈ Ioo Rc b₀ := ⟨hRcR, hR.2.trans_lt hδ_lt_b₀⟩
  have hη_le_s₁ : twoLayerEta f h σ₀ σQ σBar R ≤ s₁ := by
    have hδ₁_le : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hd : dist R Rc < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hR.1)]; linarith only [hR.2, hδ₁_le, hδ₁]
    have hb := hball_η hR.1 hd
    rw [Real.dist_eq, twoLayerEta_at_criticalRadius, sub_zero,
      abs_of_nonneg (twoLayerEta_nonneg hA1 hQ hQBar hR.1)] at hb; exact hb.le
  have hρ_le_bd : twoLayerCoreRadius f h σ₀ σQ σBar R ≤ ρ_lim_bd := by
    have hδ₂_le : δ ≤ δ₂ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd : dist R Rc < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hR.1)]; linarith only [hR.2, hδ₂_le, hδ₂]
    have hb := hball_ρ hR.1 hd
    rw [Real.dist_eq, twoLayerCoreRadius_at_criticalRadius, sub_zero,
      abs_of_nonneg (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR.1).1] at hb; exact hb.le
  set η := twoLayerEta f h σ₀ σQ σBar R
  set ρ := twoLayerCoreRadius f h σ₀ σQ σBar R
  set uR := twoLayerScaledProfile f h σ₀ σQ σBar R
  have hη_pos := (twoLayerEta_mem_Ioo hA1 hQ hQBar hRcR).1
  have hη_lt1 := (twoLayerEta_mem_Ioo hA1 hQ hQBar hRcR).2
  have hρ_pos := twoLayerCoreRadius_pos_of_gt hA1 hQ hQBar hRcR
  have hC₀_ρ2 : C₀ * ρ ^ 2 ≤ δ_g / 4 := by
    have hsq : ρ ^ 2 ≤ δ_g / (4 * C₀) := (pow_le_pow_left₀ hρ_pos.le
      (hρ_le_bd.trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt (by positivity))
    calc C₀ * ρ ^ 2 ≤ C₀ * (δ_g / (4 * C₀)) := mul_le_mul_of_nonneg_left hsq hC₀.le
      _ = δ_g / 4 := by field_simp [hC₀.ne']
  have hLv_R : Lv * (R - Rc) ≤ δ_g / 4 := by
    have hδg : δ ≤ δ_g / (4 * (Lv + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hR_le : R - Rc ≤ δ_g / (4 * (Lv + 1)) := by linarith only [hR.2, hδg]
    calc Lv * (R - Rc) ≤ (Lv + 1) * (δ_g / (4 * (Lv + 1))) :=
          mul_le_mul (by linarith only) hR_le (sub_nonneg.mpr hR.1) (by positivity)
      _ = δ_g / 4 := by field_simp [(by positivity : Lv + 1 ≠ 0)]
  have huR_prox : ∀ s ∈ Icc η 1, |uR s - uc s| ≤ δ_g / 2 := fun s hs ↦ by
    have hsr : s * R ∈ Icc ρ (max b₀ 1) := by
      refine ⟨?_, (mul_le_of_le_one_left (hRc_pos.trans hRcR).le hs.2).trans
        (hR_b₀.2.le.trans (le_max_left _ _))⟩
      calc ρ = η * R := (twoLayerEta_mul_radius hA1 hQ hQBar hR.1).symm
        _ ≤ s * R := mul_le_mul_of_nonneg_right hs.1 (hRc_pos.trans hRcR).le
    have hS_le : quiescentFlux h σ₀ σQ ρ ≤ M_f * ρ := by
      have := (quiescentFlux_lt hA1 hQ hρ_pos).le; dsimp [M_f]; nlinarith
    have h1 := hbound ρ ⟨hρ_pos.le, hρ_le_bd.trans (min_le_left _ _)⟩
      (quiescentFlux h σ₀ σQ ρ) ⟨(quiescentFlux_pos hA1 hQ hρ_pos).le, hS_le⟩ (s * R) hsr
    have h2 := hLv (s * R) ⟨mul_nonneg (hη_pos.le.trans hs.1) (hRc_pos.trans hRcR).le,
        (mul_le_of_le_one_left (hRc_pos.trans hRcR).le hs.2).trans
          (hR_b₀.2.le.trans (le_max_left _ _))⟩
      (s * Rc) ⟨mul_nonneg (hη_pos.le.trans hs.1) hRc_pos.le,
        (mul_le_of_le_one_left hRc_pos.le hs.2).trans (hRc_b₀.le.trans (le_max_left _ _))⟩
    have hmul : |s * R - s * Rc| ≤ R - Rc := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hη_pos.le.trans hs.1),
        abs_of_nonneg (sub_nonneg.mpr hR.1)]; exact mul_le_of_le_one_left (sub_nonneg.mpr hR.1) hs.2
    have h3 : |uR s - uc s| ≤ C₀ * ρ ^ 2 + Lv * (R - Rc) := by
      dsimp [uR, uc]; rw [twoLayerScaledProfile_eq_proliferating, proliferatingProfile_def,
        criticalScaledProfile_def]
      exact (abs_sub_le _ (shellSolZero f σ₀ σQ (s * R)) _).trans
        (add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hmul hLv0)))
    linarith only [h3, hC₀_ρ2, hLv_R]
  have huR_le_uc : ∀ s ∈ Icc η 1, uR s ≤ uc s := fun s hs ↦ by
    have hnn : 0 ≤ ε * (R - Rc) * (1 - s ^ 2) :=
      mul_nonneg (mul_nonneg hε_pos.le (sub_nonneg.mpr hR.1))
        (sub_nonneg.mpr (pow_le_one₀ (hη_pos.le.trans hs.1) hs.2))
    linarith only [h_bar R hR_b₀ s hs, hnn]
  have hc_uc : ContinuousOn (fun s ↦ g (uc s) * s ^ 2) (Icc 0 1) :=
    (hA2.contDiffOn_g.continuousOn.comp huc_cont fun s hs ↦ hQ.le.trans (by
      dsimp [uc]; rw [criticalScaledProfile_def]
      exact shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f hQ.le
        (mul_nonneg hs.1 hRc_pos.le))).mul (continuousOn_id.pow 2)
  have hc_uR : ContinuousOn (fun s ↦ g (uR s) * s ^ 2) (Icc η 1) :=
    (hA2.contDiffOn_g.continuousOn.comp (lem2_3_existsUnique hA1 hQ hQBar hR.1).1.continuousOn
      fun s hs ↦ hQ.le.trans (twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR.1 hs.1)).mul
      (continuousOn_id.pow 2)
  have hc_diff : ContinuousOn (fun s ↦ (g (uc s) - g (uR s)) * s ^ 2) (Icc η 1) :=
    ((hc_uc.mono (Icc_subset_Icc_left hη_pos.le)).fun_sub hc_uR).congr fun _ _ ↦ by dsimp only; ring
  have h_ii_uc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun s ↦ g (uc s) * s ^ 2) volume a b :=
    fun ha hab hb ↦ (hc_uc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have h_split : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc -
      twoLayerGrowthFunc f h g σ₀ σQ σBar ν R =
      (∫ s in η..1, (g (uc s) - g (uR s)) * s ^ 2) +
        ((∫ s in (0 : ℝ)..η, g (uc s) * s ^ 2) + ν / 3 * η ^ 3) := by
    rw [twoLayerGrowthFunc_eq_unit g ν hA1 hQ hQBar hR.1,
      twoLayerGrowthFunc_eq_unit g ν hA1 hQ hQBar le_rfl, twoLayerEta_at_criticalRadius,
      zero_pow (by decide), mul_zero, sub_zero]
    have hcongr : ∫ s in (0 : ℝ)..1, g (twoLayerScaledProfile f h σ₀ σQ σBar Rc s) * s ^ 2 =
        ∫ s in (0 : ℝ)..1, g (uc s) * s ^ 2 := intervalIntegral.integral_congr fun s _ ↦ by
      dsimp [uc]; rw [twoLayerScaledProfile_eq_proliferating, twoLayerCoreRadius_at_criticalRadius,
        proliferatingProfile_zero, criticalScaledProfile_def]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (h_ii_uc le_rfl hη_pos.le hη_lt1.le) (h_ii_uc hη_pos.le hη_lt1.le le_rfl)
    have hsub' : ∫ s in η..1, (g (uc s) - g (uR s)) * s ^ 2 =
        (∫ s in η..1, g (uc s) * s ^ 2) - ∫ s in η..1, g (uR s) * s ^ 2 := by
      rw [← intervalIntegral.integral_sub (h_ii_uc hη_pos.le hη_lt1.le le_rfl)
        (hc_uR.intervalIntegrable_of_Icc hη_lt1.le)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr, ← hadd, hsub']; ring
  have h_core_nn : 0 ≤ (∫ s in (0 : ℝ)..η, g (uc s) * s ^ 2) + ν / 3 * η ^ 3 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hη_pos.le
      (((continuous_pow 2).intervalIntegrable (μ := volume) 0 η).const_mul (g σQ))
      (h_ii_uc le_rfl hη_pos.le hη_lt1.le) fun s hs ↦ by
        have hge : σQ ≤ uc s := by
          dsimp [uc]; rw [criticalScaledProfile_def]
          exact shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f hQ.le (mul_nonneg hs.1 hRc_pos.le)
        exact mul_le_mul_of_nonneg_right
          (hA2.strictMonoOn_g.monotoneOn hQ.le (hQ.le.trans hge) hge) (sq_nonneg s)
    rw [intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (by decide : 3 ≠ 0), sub_zero] at hm
    have hlb := mul_nonneg (div_nonneg hA3.g_sigmaQ_add_nu_nonneg (by norm_num : (0 : ℝ) ≤ 3))
      (pow_nonneg hη_pos.le 3)
    linarith only [hm, hlb]
  have h_diff_nn : ∀ s ∈ Icc η 1, 0 ≤ (g (uc s) - g (uR s)) * s ^ 2 := fun s hs ↦ by
    have huR_ge := twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR.1 hs.1
    have hg_le := hA2.strictMonoOn_g.monotoneOn (hQ.le.trans huR_ge)
      (hQ.le.trans (huR_ge.trans (huR_le_uc s hs))) (huR_le_uc s hs)
    exact mul_nonneg (sub_nonneg.mpr hg_le) (sq_nonneg s)
  have h_ii : ∀ {a b : ℝ}, η ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun s ↦ (g (uc s) - g (uR s)) * s ^ 2) volume a b :=
    fun ha hab hb ↦ (hc_diff.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (h_ii le_rfl hη_le_s₁ (hs₁₂.le.trans hs₂_lt.le)) (h_ii hη_le_s₁ hs₁₂.le hs₂_lt.le)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (h_ii le_rfl (hη_le_s₁.trans hs₁₂.le) hs₂_lt.le)
    (h_ii (hη_le_s₁.trans hs₁₂.le) hs₂_lt.le le_rfl)
  have hi_a : 0 ≤ ∫ s in η..s₁, (g (uc s) - g (uR s)) * s ^ 2 := intervalIntegral.integral_nonneg
    hη_le_s₁ fun s hs ↦ h_diff_nn s ⟨hs.1, hs.2.trans (hs₁₂.le.trans hs₂_lt.le)⟩
  have hi_c : 0 ≤ ∫ s in s₂..1, (g (uc s) - g (uR s)) * s ^ 2 := intervalIntegral.integral_nonneg
    hs₂_lt.le fun s hs ↦ h_diff_nn s ⟨(hη_le_s₁.trans hs₁₂.le).trans hs.1, hs.2⟩
  have hi_b : c₂ * (R - Rc) ≤ ∫ s in s₁..s₂, (g (uc s) - g (uR s)) * s ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hs₁₂.le
      (((continuous_pow 2).intervalIntegrable (μ := volume) s₁ s₂).const_mul
        (c_g * ε * (1 - s₂ ^ 2) * (R - Rc)))
      (h_ii hη_le_s₁ hs₁₂.le hs₂_lt.le) fun s hs ↦ by
        have hs_mem : s ∈ Icc η 1 := ⟨hη_le_s₁.trans hs.1, hs.2.trans hs₂_lt.le⟩
        have huc_n := h_uc_near s hs
        have hdiff_p := huR_prox s hs_mem
        have huc_in : uc s ∈ Icc (c_val - δ_g) (c_val + δ_g) :=
          ⟨by linarith only [(abs_lt.mp huc_n).1, hδ_g_pos],
           by linarith only [(abs_lt.mp huc_n).2, hδ_g_pos]⟩
        have huR_in : uR s ∈ Icc (c_val - δ_g) (c_val + δ_g) :=
          ⟨by linarith only [(abs_lt.mp huc_n).1, (abs_le.mp hdiff_p).1, hδ_g_pos],
           by linarith only [huR_le_uc s hs_mem, huc_in.2]⟩
        have h1s2 : 1 - s₂ ^ 2 ≤ 1 - s ^ 2 :=
          sub_le_sub_left (pow_le_pow_left₀ (hη_pos.le.trans hs_mem.1) hs.2 2) 1
        have h_gap_s : ε * (1 - s₂ ^ 2) * (R - Rc) ≤ uc s - uR s := by
          have h0 := mul_le_mul_of_nonneg_left h1s2 (mul_nonneg hε_pos.le (sub_nonneg.mpr hR.1))
          rw [mul_right_comm] at h0; linarith only [h0, h_bar R hR_b₀ s hs_mem]
        have hg_lb : c_g * ε * (1 - s₂ ^ 2) * (R - Rc) ≤ g (uc s) - g (uR s) := by
          have h0 := mul_le_mul_of_nonneg_left h_gap_s hc_g_pos.le
          rw [← mul_assoc, ← mul_assoc] at h0
          linarith only [h0, h_g_mvt (uR s) (uc s) huR_in huc_in (huR_le_uc s hs_mem)]
        exact mul_le_mul_of_nonneg_right hg_lb (sq_nonneg s)
    rw [intervalIntegral.integral_const_mul, integral_pow] at hm
    norm_num at hm; exact (le_of_eq (by dsimp [c₂]; ring)).trans hm
  linarith only [h_split, h1, h2, hi_a, hi_b, hi_c, h_core_nn]

/-- Two-sided linear slope lower bounds for `tumorGrowthFunc` around `R_c`: there exist
`δ ∈ (0, R_c / 2)` and `c > 0` such that `F(R) - F(R_c) ≥ c (R_c - R)` on `[R_c - δ, R_c]` and
`F(R_c) - F(R) ≥ c (R - R_c)` on `[R_c, R_c + δ]`. -/
theorem tumorGrowthFunc_linear_at_criticalRadius {f h : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σQ σTilde σBar : ℝ} (ν : ℝ)
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hQBar : σQ < σBar) :
    let Rc := criticalRadius f σ₀ σQ σBar
    ∃ δ ∈ Ioo 0 (Rc / 2), ∃ c > 0,
      (∀ R ∈ Icc (Rc - δ) Rc,
        c * (Rc - R) ≤ tumorGrowthFunc f h g σ₀ σQ σBar ν R -
          tumorGrowthFunc f h g σ₀ σQ σBar ν Rc) ∧
      (∀ R ∈ Icc Rc (Rc + δ),
        c * (R - Rc) ≤ tumorGrowthFunc f h g σ₀ σQ σBar ν Rc -
          tumorGrowthFunc f h g σ₀ σQ σBar ν R) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  set Rc := criticalRadius f σ₀ σQ σBar
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have hc1_on : ContDiffOn ℝ 1 (oneLayerGrowthFunc f g σ₀ σBar) (Ioi 0) :=
    contDiffOn_oneLayerGrowthFunc hA1.isConsumptionRate_f hA2 (hQ.trans hQBar)
  obtain ⟨m₁, hm₁_mem, hm₁_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨Rc / 2, left_mem_Icc.mpr (by linarith)⟩
    ((hc1_on.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
      fun r (hr : r ∈ Icc (Rc / 2) Rc) ↦ (half_pos hRc_pos).trans_le hr.1)
  set c₁ := -deriv (oneLayerGrowthFunc f g σ₀ σBar) m₁
  have hc₁_pos : 0 < c₁ := neg_pos.mpr (deriv_oneLayerGrowthFunc_neg hA1.isConsumptionRate_f hA2
    (hQ.trans hQBar) ((half_pos hRc_pos).trans_le hm₁_mem.1))
  have h_left_c1 : ∀ R ∈ Icc (Rc / 2) Rc,
      c₁ * (Rc - R) ≤ oneLayerGrowthFunc f g σ₀ σBar R -
        oneLayerGrowthFunc f g σ₀ σBar Rc := fun R hR ↦ by
    rcases eq_or_lt_of_le hR.2 with rfl | hR_lt
    · simp
    have hsub : Icc R Rc ⊆ Ioi 0 := fun r hr ↦ (half_pos hRc_pos).trans_le (hR.1.trans hr.1)
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (oneLayerGrowthFunc f g σ₀ σBar)
      (deriv (oneLayerGrowthFunc f g σ₀ σBar)) hR_lt (hc1_on.continuousOn.mono hsub) fun r hr ↦
        ((hc1_on.contDiffAt (isOpen_Ioi.mem_nhds (hsub (Ioo_subset_Icc_self hr)))
          ).differentiableAt one_ne_zero).hasDerivAt
    have hm : deriv (oneLayerGrowthFunc f g σ₀ σBar) ξ ≤
        deriv (oneLayerGrowthFunc f g σ₀ σBar) m₁ :=
      hm₁_max ⟨hR.1.trans hξ.1.le, hξ.2.le⟩
    rw [hsl, div_le_iff₀ (sub_pos.mpr hR_lt)] at hm; dsimp [c₁]; linarith
  obtain ⟨δ₂, hδ₂, c₂, hc₂, h_right⟩ :=
    twoLayerGrowthFunc_linear_at_criticalRadius g ν hA1 hA2 hA3 hQBar
  set δ := min (Rc / 4) δ₂
  have hδ_pos : 0 < δ := lt_min (by positivity) hδ₂
  have hδ_half : δ < Rc / 2 := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, ⟨hδ_pos, hδ_half⟩, min c₁ c₂, lt_min hc₁_pos hc₂, fun R hR ↦ ?_, fun R hR ↦ ?_⟩
  · rw [tumorGrowthFunc_of_le hR.2, tumorGrowthFunc_of_le le_rfl]
    exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sub_nonneg.mpr hR.2)).trans
      (h_left_c1 R ⟨by linarith only [hR.1, hδ_half], hR.2⟩)
  · rw [tumorGrowthFunc_of_ge g ν Rc hA1 hQ hQBar le_rfl,
      tumorGrowthFunc_of_ge g ν R hA1 hQ hQBar hR.1]
    exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sub_nonneg.mpr hR.1)).trans
      (h_right R ⟨hR.1, hR.2.trans (add_le_add_right (min_le_right _ _) Rc)⟩)

end Papers.arxiv_2501_04212
