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

public import Papers.arxiv_2501_04212.StationarySolutions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Radius and Core-Ratio Bounds (Propositions 2.6 and 2.7)

Formalizes the critical-radius lower bound `6 (σ̄ - σ_Q) / f(σ̄) ≤ R_c²`, the integral-weighted
core-ratio and radius bounds Propositions 2.6 (`\label{prop2.6}`, `(2.26)`–`(2.28)`) and
2.7 (`\label{prop2.7}`, `(2.31)`–`(2.32)`), the linear proliferation balance identity
`linear_beta_eq`, and concrete joint linear-prototype witnesses for `arXiv:2501.04212v1`.

## Main declarations

- `Papers.arxiv_2501_04212.criticalRadius_sq_lower_bound`,
  `Papers.arxiv_2501_04212.stationaryRadius_sq_lower_bound`: lower bound
  `6 (σ̄ - σ_Q) / f(σ̄) ≤ R_c² ≤ R_s²`.
- `Papers.arxiv_2501_04212.prop2_6`, `Papers.arxiv_2501_04212.prop2_7`: upper and lower bounds
  on `η_s` and `R_s²` (`(2.26)`–`(2.28)` and `(2.31)`–`(2.32)`).
- `Papers.arxiv_2501_04212.linear_beta_eq`: exact identity `(2.26)` for linear `g` with
  `β = 4 σ̃ - 3 σ̄`.
- `Papers.arxiv_2501_04212.prop2_6_linear_witness`,
  `Papers.arxiv_2501_04212.prop2_7_linear_witness`: joint concrete non-vacuity witnesses on the
  linear prototype `(1.2)`.

## Source correspondence

- `main.tex`, Section 2 (`\label{prop2.6}`, `(2.26)`–`(2.28)`, `(2.31)`–`(2.32)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Real Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Lower Bound on `R_c²` and `R_s²` -/

/-- Lower bound `6 (σ̄ - σ_Q) / f(σ̄) ≤ R_c²` on the critical proliferating radius. -/
theorem criticalRadius_sq_lower_bound {f : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) (hQBar : σQ < σBar) :
    6 * (σBar - σQ) / f σBar ≤ (criticalRadius f σ₀ σQ σBar) ^ 2 := by
  set Rc := criticalRadius f σ₀ σQ σBar
  set v₀ := shellSolZero f σ₀ σQ
  have hRc_pos : 0 < Rc := criticalRadius_pos hf h0Q hQBar
  have hRc_val : v₀ Rc = σBar := shellSolZero_criticalRadius hf h0Q hQBar
  have hfBar : 0 < f σBar := hf.pos (h0Q.trans hQBar)
  have h_rhs_le : ∀ α ∈ Icc 0 Rc, zeroVolterraRHS f σ₀ v₀ α ≤ (f σBar / 3) * α := by
    intro α hα
    rw [zeroVolterraRHS_def]
    have hc_u : ContinuousOn (fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (v₀ (α * u))) (Icc 0 1) :=
      (continuousOn_pow 2).mul
        ((contDiff_fExt hf).continuous.comp_continuousOn
          ((continuousOn_shellSolZero hf σQ).comp
            (continuous_const.mul continuous_id).continuousOn fun u hu ↦ mul_nonneg hα.1 hu.1))
    have hin := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hc_u.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((by fun_prop : ContinuousOn (fun u : ℝ ↦ u ^ 2 * f σBar) (Icc 0 1)
        ).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      fun u hu ↦ by
        have hαu_nn : 0 ≤ α * u := mul_nonneg hα.1 hu.1
        have hαu_le : α * u ≤ Rc := (mul_le_of_le_one_right hα.1 hu.2).trans hα.2
        have hge : σ₀ ≤ v₀ (α * u) := h0Q.le.trans (shellSolZero_ge_sigmaHat hf h0Q.le hαu_nn)
        have hle : v₀ (α * u) ≤ σBar :=
          hRc_val ▸ (strictMonoOn_shellSolZero hf h0Q).monotoneOn hαu_nn hRc_pos.le hαu_le
        rw [fExt_eq_of_ge hge]
        exact mul_le_mul_of_nonneg_left
          (hf.strictMonoOn.monotoneOn hge (h0Q.le.trans hQBar.le) hle) (sq_nonneg u)
    rw [intervalIntegral.integral_mul_const, integral_pow] at hin
    have hin' : ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v₀ (α * u)) ≤ f σBar / 3 := by
      norm_num at hin; linarith
    have hmul := mul_le_mul_of_nonneg_left hin' hα.1
    linarith
  have hm := intervalIntegral.integral_mono_on (μ := volume) hRc_pos.le
    (((continuousOn_zeroVolterraRHS_shellSolZero hf σQ).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hRc_pos.le)
    ((by fun_prop : ContinuousOn (fun α : ℝ ↦ (f σBar / 3) * α) (Icc 0 Rc)
      ).intervalIntegrable_of_Icc (μ := volume) hRc_pos.le)
    h_rhs_le
  have heval : ∫ α in (0 : ℝ)..Rc, (f σBar / 3) * α = (f σBar / 6) * Rc ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hv_int := shellSolZero_eq_integral hf σQ hRc_pos.le
  change v₀ Rc = σQ + ∫ α in (0 : ℝ)..Rc, zeroVolterraRHS f σ₀ v₀ α at hv_int
  rw [hRc_val] at hv_int
  have hle_prod : 6 * (σBar - σQ) ≤ f σBar * Rc ^ 2 := by linarith
  exact (div_le_iff₀' hfBar).mpr hle_prod

/-- Lower bound `6 (σ̄ - σ_Q) / f(σ̄) ≤ R_s²` on the two-layer stationary radius when `σ̄ > σ^*`. -/
theorem stationaryRadius_sq_lower_bound {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (h_star : criticalNutrient f g σ₀ σQ < σBar) :
    6 * (σBar - σQ) / f σBar ≤ (stationaryRadius f h g σ₀ σQ σBar ν) ^ 2 := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hQT := hA3.sigmaQ_lt_sigmaTilde
  have hQBar : σQ < σBar :=
    hQT.trans ((sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT).trans h_star)
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have hRs_gt := ((thm2_5 hA1 hA2 hA3 (hQ.trans hQBar)).1 h_star).1
  have hsq_lt : (criticalRadius f σ₀ σQ σBar) ^ 2 < (stationaryRadius f h g σ₀ σQ σBar ν) ^ 2 :=
    sq_lt_sq' (by linarith) hRs_gt
  exact (criticalRadius_sq_lower_bound hA1.isConsumptionRate_f hQ hQBar).trans hsq_lt.le

/-! ### 2. Propositions 2.6 and 2.7 -/

private lemma twoLayer_ratio_comparison_aux {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν x : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (h_star : criticalNutrient f g σ₀ σQ < σBar)
    (hx : x ∈ Ioo σ₀ σQ) :
    let ηx := (σQ - x) / (σBar - x)
    ∃ Rx > criticalRadius f σ₀ σQ σBar,
      twoLayerEta f h σ₀ σQ σBar Rx = ηx ∧
      twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rx <
        (1 / (σBar - x) ^ 3) * (∫ t in σQ..σBar, g t * (t - x) ^ 2) - ν / 3 * ηx ^ 3 ∧
      (1 / 6 : ℝ) * Rx ^ 2 * f σQ * (1 - ηx) ^ 2 * (1 + 2 * ηx) < σBar - σQ := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hQT := hA3.sigmaQ_lt_sigmaTilde
  have hQBar : σQ < σBar :=
    hQT.trans ((sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT).trans h_star)
  set Rc := criticalRadius f σ₀ σQ σBar
  set d := σBar - x
  have hd : 0 < d := sub_pos.mpr (hx.2.trans hQBar)
  set ηx := (σQ - x) / d
  have hη_pos : 0 < ηx := div_pos (sub_pos.mpr hx.2) hd
  have hη_lt : ηx < 1 := (div_lt_one hd).mpr (by linarith)
  obtain ⟨η_cont, _, η_at_Rc, η_tend⟩ := lem2_3_iii hA1 hQ hQBar
  obtain ⟨M, hM_gt, hηM⟩ :=
    ((eventually_gt_atTop Rc).and (η_tend (Ioi_mem_nhds hη_lt))).exists
  obtain ⟨Rx, hRx_mem, hRx_eta⟩ := intermediate_value_Icc hM_gt.le
    (η_cont.mono Icc_subset_Ici_self) ⟨η_at_Rc.symm ▸ hη_pos.le, hηM.le⟩
  have hRx : Rc < Rx := lt_of_le_of_ne hRx_mem.1 fun h ↦ by
    rw [← h, η_at_Rc] at hRx_eta; linarith
  set u := twoLayerScaledProfile f h σ₀ σQ σBar Rx
  let φ : ℝ → ℝ := fun s ↦ d * s + x
  have hφ_eta : φ ηx = σQ := by dsimp [φ, ηx]; field_simp [hd.ne']; ring
  have hφ_one : φ 1 = σBar := by dsimp [φ]; ring
  have hu_eta : u ηx = σQ := by
    rw [← hRx_eta]; exact twoLayerScaledProfile_at_eta hA1 hQ hQBar hRx.le
  have hu_one : u 1 = σBar := twoLayerScaledProfile_at_one hA1 hQ hQBar hRx.le
  have hu_conv : StrictConvexOn ℝ (Icc ηx 1) u := by
    have hconv := (lem2_3_ii hA1 hQ hQBar hRx.le).1
    rwa [hRx_eta] at hconv
  have hu_lt_φ : ∀ s ∈ Ioo ηx 1, u s < φ s := fun s hs ↦ by
    set a := (1 - s) / (1 - ηx)
    set b := (s - ηx) / (1 - ηx)
    have h1η : 0 < 1 - ηx := sub_pos.mpr hη_lt
    have ha : 0 < a := div_pos (sub_pos.mpr hs.2) h1η
    have hb : 0 < b := div_pos (sub_pos.mpr hs.1) h1η
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [h1η.ne']; ring
    have hs_eq : a • ηx + b • (1 : ℝ) = s := by
      simp only [a, b, smul_eq_mul]; field_simp [h1η.ne']; ring
    have hc := hu_conv.2 (left_mem_Icc.mpr hη_lt.le) (right_mem_Icc.mpr hη_lt.le)
      hη_lt.ne ha hb hab
    rw [hs_eq] at hc
    simp only [smul_eq_mul] at hc
    rw [hu_eta, hu_one] at hc
    have h1η_eq : 1 - ηx = (σBar - σQ) / d := by
      have hd' : σBar - x ≠ 0 := hd.ne'
      dsimp [ηx, d]; field_simp [hd']; ring
    have hφ_eq : a * σQ + b * σBar = φ s := by
      dsimp [a, b, φ]; rw [h1η_eq]; dsimp [ηx, d]
      have hdx : σBar - x ≠ 0 := hd.ne'
      have hQBar' : σBar - σQ ≠ 0 := (sub_pos.mpr hQBar).ne'
      field_simp; ring
    exact hc.trans_eq hφ_eq
  have hu_cont : ContinuousOn u (Icc ηx 1) := by
    have hbvp := (lem2_3_existsUnique hA1 hQ hQBar hRx.le).1.continuousOn
    rwa [hRx_eta] at hbvp
  have hu_ge : ∀ s ∈ Icc ηx 1, σ₀ ≤ u s := fun s hs ↦
    hQ.le.trans (twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hRx.le (hRx_eta.symm ▸ hs.1))
  have hφ_ge : ∀ s ∈ Icc ηx 1, σ₀ ≤ φ s := fun s hs ↦ by
    have h1 : σQ ≤ φ s := by
      calc σQ = φ ηx := hφ_eta.symm
        _ ≤ φ s := by dsimp [φ]; nlinarith [hs.1, hd]
    exact hQ.le.trans h1
  have hc_u : ContinuousOn (fun s ↦ g (u s) * s ^ 2) (Icc ηx 1) :=
    (hA2.contDiffOn_g.continuousOn.comp hu_cont hu_ge).mul (continuousOn_id.pow 2)
  have hc_φ : ContinuousOn (fun s ↦ g (φ s) * s ^ 2) (Icc ηx 1) :=
    (hA2.contDiffOn_g.continuousOn.comp (by fun_prop : ContinuousOn φ (Icc ηx 1)) hφ_ge).mul
      (continuousOn_id.pow 2)
  have hu_le_φ : ∀ s ∈ Icc ηx 1, u s ≤ φ s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · rw [hu_eta, hφ_eta]
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · rw [hu_one, hφ_one]
      · exact (hu_lt_φ s ⟨hs_gt, hs_lt⟩).le
  set m := (ηx + 1) / 2
  have hm_mem : m ∈ Ioo ηx 1 := by dsimp [m]; exact ⟨by linarith, by linarith⟩
  have hm_pos : 0 < m := hη_pos.trans hm_mem.1
  have hlt_int : ∫ s in ηx..1, g (u s) * s ^ 2 < ∫ s in ηx..1, g (φ s) * s ^ 2 :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hη_lt hc_u hc_φ
      (fun s hs ↦ mul_le_mul_of_nonneg_right
        (hA2.strictMonoOn_g.monotoneOn (hu_ge s (Ioc_subset_Icc_self hs))
          (hφ_ge s (Ioc_subset_Icc_self hs)) (hu_le_φ s (Ioc_subset_Icc_self hs))) (sq_nonneg s))
      ⟨m, Ioo_subset_Icc_self hm_mem, mul_lt_mul_of_pos_right
        (hA2.strictMonoOn_g (hu_ge m (Ioo_subset_Icc_self hm_mem))
          (hφ_ge m (Ioo_subset_Icc_self hm_mem)) (hu_lt_φ m hm_mem))
        (sq_pos_of_pos hm_pos)⟩
  have hcov := intervalIntegral.mul_integral_comp_mul_add (a := ηx) (b := 1) (c := d) (d := x)
    (f := fun t ↦ g t * (t - x) ^ 2)
  have hcov_lhs : d * ∫ s in ηx..1, g (d * s + x) * (d * s + x - x) ^ 2 =
      d ^ 3 * ∫ s in ηx..1, g (φ s) * s ^ 2 := by
    have hin : ∫ s in ηx..1, g (d * s + x) * (d * s + x - x) ^ 2 =
        d ^ 2 * ∫ s in ηx..1, g (φ s) * s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [φ]; ring
    rw [hin]; ring
  have hcov_bounds : d * ηx + x = σQ ∧ d * 1 + x = σBar := ⟨hφ_eta, hφ_one⟩
  rw [hcov_lhs, hcov_bounds.1, hcov_bounds.2] at hcov
  have hφ_int_eq : ∫ s in ηx..1, g (φ s) * s ^ 2 =
      (1 / d ^ 3) * ∫ t in σQ..σBar, g t * (t - x) ^ 2 := by
    rw [← hcov]; field_simp [hd.ne']
  have hF_lt : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rx <
      (1 / d ^ 3) * (∫ t in σQ..σBar, g t * (t - x) ^ 2) - ν / 3 * ηx ^ 3 := by
    rw [twoLayerGrowthFunc_eq_unit g ν hA1 hQ hQBar hRx.le, hRx_eta, ← hφ_int_eq]
    exact sub_lt_sub_right hlt_int _
  set ρx := twoLayerCoreRadius f h σ₀ σQ σBar Rx
  have hρx := twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hRx.le
  have h_sho := sigmaBar_sub_sigmaHat_gt_sq_mul hA1.isConsumptionRate_f hQ hQBar hρx.1
    (quiescentFlux_nonneg_of hA1 hQ ρx hρx.1)
  have hR_eq : shootRadius f σ₀ σQ σBar ρx (quiescentFlux h σ₀ σQ ρx) = Rx := by
    rw [← twoLayerRadius_def]; exact hρx.2
  have hη_eq : ρx / Rx = ηx := by
    dsimp [ρx]; rw [← hRx_eta, twoLayerEta_def, shootEta_def, twoLayerCoreRadius_def]
  change (1 / 6 : ℝ) *
      (shootRadius f σ₀ σQ σBar ρx (quiescentFlux h σ₀ σQ ρx)) ^ 2 * f σQ *
      (1 - ρx / shootRadius f σ₀ σQ σBar ρx (quiescentFlux h σ₀ σQ ρx)) ^ 2 *
      (1 + 2 * (ρx / shootRadius f σ₀ σQ σBar ρx (quiescentFlux h σ₀ σQ ρx))) <
      σBar - σQ at h_sho
  rw [hR_eq, hη_eq] at h_sho
  exact ⟨Rx, hRx, hRx_eta, hF_lt, h_sho⟩

/-- Proposition 2.6 (`\label{prop2.6}`, `(2.26)`–`(2.28)`): under `(A1)`–`(A3)` and `σ̄ > σ^*`,
if `β ∈ (σ₀, σ_Q)` satisfies the weighted zero-balance `(2.26)` and the quiescent-removal lower
bound `(\ref{nu})`, then `η_s < η_β` (hence `η_s ≤ η_β`) and
`6 (σ̄ - σ_Q) / f(σ̄) ≤ R_s² < 6 (σ̄ - β) / (f(σ_Q) (1 - η_β³))`. -/
theorem prop2_6 {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν β : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (h_star : criticalNutrient f g σ₀ σQ < σBar)
    (hβ : β ∈ Ioo σ₀ σQ) (h26 : ∫ t in β..σBar, g t * (t - β) ^ 2 = 0)
    (hnu : 3 / (σQ - β) ^ 3 * ∫ t in β..σQ, |g t| * (t - β) ^ 2 ≤ ν) :
    let Rs := stationaryRadius f h g σ₀ σQ σBar ν
    let ηs := twoLayerEta f h σ₀ σQ σBar Rs
    let ηβ := (σQ - β) / (σBar - β)
    ηs < ηβ ∧ ηs ≤ ηβ ∧ 6 * (σBar - σQ) / f σBar ≤ Rs ^ 2 ∧
      Rs ^ 2 < 6 * (σBar - β) / (f σQ * (1 - ηβ ^ 3)) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hQT := hA3.sigmaQ_lt_sigmaTilde
  have hQBar : σQ < σBar :=
    hQT.trans ((sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT).trans h_star)
  set Rs := stationaryRadius f h g σ₀ σQ σBar ν
  set ηs := twoLayerEta f h σ₀ σQ σBar Rs
  set d := σBar - β
  have hd : 0 < d := sub_pos.mpr (hβ.2.trans hQBar)
  set ηβ := (σQ - β) / d
  have hηβ_pos : 0 < ηβ := div_pos (sub_pos.mpr hβ.2) hd
  have hηβ_lt : ηβ < 1 := (div_lt_one hd).mpr (by linarith)
  obtain ⟨Rβ, hRβ_gt, hRβ_eta, hF_lt, h_sho⟩ :=
    twoLayer_ratio_comparison_aux hA1 hA2 hA3 h_star hβ
  have h_abs_le : - ∫ t in β..σQ, |g t| * (t - β) ^ 2 ≤ ∫ t in β..σQ, g t * (t - β) ^ 2 := by
    have hc_g : ContinuousOn (fun t ↦ g t * (t - β) ^ 2) (Icc β σQ) :=
      ((hA2.contDiffOn_g.continuousOn.mono fun _ (ht : _ ∈ Icc β σQ) ↦ hβ.1.le.trans ht.1).mul
        ((continuousOn_id.sub continuousOn_const).pow 2))
    have hm := intervalIntegral.integral_mono_on (μ := volume) hβ.2.le
      ((hc_g.abs.neg.congr (fun t _ ↦ by
        rw [Pi.neg_apply, abs_mul, abs_of_nonneg (sq_nonneg (t - β))]; ring)
        ).intervalIntegrable_of_Icc (μ := volume) hβ.2.le)
      (hc_g.intervalIntegrable_of_Icc (μ := volume) hβ.2.le)
      fun t _ ↦ mul_le_mul_of_nonneg_right (neg_abs_le (g t)) (sq_nonneg _)
    simpa [intervalIntegral.integral_neg] using hm
  have h_nu_mul : (1 / d ^ 3) * ∫ t in β..σQ, |g t| * (t - β) ^ 2 ≤ ν / 3 * ηβ ^ 3 := by
    have hcoeff : 0 < ηβ ^ 3 / 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hnu hcoeff.le
    have hlhs : (3 / (σQ - β) ^ 3 * ∫ t in β..σQ, |g t| * (t - β) ^ 2) * (ηβ ^ 3 / 3) =
        (1 / d ^ 3) * ∫ t in β..σQ, |g t| * (t - β) ^ 2 := by
      dsimp [ηβ]; field_simp [hd.ne', (sub_pos.mpr hβ.2).ne']
    linarith
  have h_split : (∫ t in β..σQ, g t * (t - β) ^ 2) + (∫ t in σQ..σBar, g t * (t - β) ^ 2) =
      ∫ t in β..σBar, g t * (t - β) ^ 2 := by
    have hc : ContinuousOn (fun t ↦ g t * (t - β) ^ 2) (Icc β σBar) :=
      (hA2.contDiffOn_g.continuousOn.mono fun _ (ht : _ ∈ Icc β σBar) ↦ hβ.1.le.trans ht.1).mul
        ((continuousOn_id.sub continuousOn_const).pow 2)
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc_right hQBar.le)).intervalIntegrable_of_Icc (μ := volume) hβ.2.le)
      ((hc.mono (Icc_subset_Icc_left hβ.2.le)).intervalIntegrable_of_Icc (μ := volume) hQBar.le)
  have h_rhs_nonpos :
      (1 / d ^ 3) * (∫ t in σQ..σBar, g t * (t - β) ^ 2) - ν / 3 * ηβ ^ 3 ≤ 0 := by
    have h1 : - (ν / 3 * ηβ ^ 3) ≤ (1 / d ^ 3) * ∫ t in β..σQ, g t * (t - β) ^ 2 := by
      have hmul_d : 0 < 1 / d ^ 3 := by positivity
      have h2 := mul_le_mul_of_nonneg_left h_abs_le hmul_d.le
      linarith
    have h2 : (1 / d ^ 3) * ((∫ t in β..σQ, g t * (t - β) ^ 2) +
        ∫ t in σQ..σBar, g t * (t - β) ^ 2) = 0 := by
      rw [h_split, h26, mul_zero]
    rw [mul_add] at h2
    linarith
  dsimp only [d, ηβ] at h_rhs_nonpos
  have hF_neg : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rβ < 0 := hF_lt.trans_le h_rhs_nonpos
  obtain ⟨hRs_gt, hFRs_eq, _⟩ := (thm2_5 hA1 hA2 hA3 (hQ.trans hQBar)).1 h_star
  have hF2_Rs : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rs = 0 := by
    rwa [← tumorGrowthFunc_of_gt hRs_gt]
  have hRs_lt_Rβ : Rs < Rβ := by
    by_contra hle; push Not at hle
    have hanti := (strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar).antitoneOn
      hRβ_gt.le hRs_gt.le hle
    linarith
  have hηs_lt : ηs < ηβ := by
    dsimp only [ηβ, d]
    rw [← hRβ_eta]
    exact strictMonoOn_twoLayerEta hA1 hQ hQBar hRs_gt.le hRβ_gt.le hRs_lt_Rβ
  have hRs_pos : 0 < Rs := (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans hRs_gt
  have hRs_sq_lt : Rs ^ 2 < Rβ ^ 2 := sq_lt_sq' (by linarith) hRs_lt_Rβ
  have h_alg : (1 - ηβ ^ 3) * (1 - ηβ) ≤ (1 - ηβ) ^ 2 * (1 + 2 * ηβ) := by
    have hdiff : (1 - ηβ) ^ 2 * (1 + 2 * ηβ) - (1 - ηβ ^ 3) * (1 - ηβ) = ηβ * (1 - ηβ) ^ 3 := by
      ring
    have hnn : 0 ≤ ηβ * (1 - ηβ) ^ 3 :=
      mul_nonneg hηβ_pos.le (pow_nonneg (sub_nonneg.mpr hηβ_lt.le) 3)
    linarith
  have hfQ_pos : 0 < f σQ := hA1.f_pos hQ
  have h_den_pos : 0 < 1 - ηβ ^ 3 := sub_pos.mpr (pow_lt_one₀ hηβ_pos.le hηβ_lt (by decide))
  have h_1_sub : 1 - ηβ = (σBar - σQ) / d := by dsimp [ηβ]; field_simp [hd.ne']; ring
  have hRβ_sq_lt : Rβ ^ 2 < 6 * d / (f σQ * (1 - ηβ ^ 3)) := by
    have hcoeff : 0 ≤ (1 / 6 : ℝ) * Rβ ^ 2 * f σQ := by positivity
    have hmul := mul_le_mul_of_nonneg_left h_alg hcoeff
    have h1 : (1 / 6 : ℝ) * Rβ ^ 2 * f σQ * (1 - ηβ ^ 3) * ((σBar - σQ) / d) < σBar - σQ := by
      calc (1 / 6 : ℝ) * Rβ ^ 2 * f σQ * (1 - ηβ ^ 3) * ((σBar - σQ) / d)
          = (1 / 6 : ℝ) * Rβ ^ 2 * f σQ * ((1 - ηβ ^ 3) * (1 - ηβ)) := by
            rw [← h_1_sub]; ring
        _ ≤ (1 / 6 : ℝ) * Rβ ^ 2 * f σQ * ((1 - ηβ) ^ 2 * (1 + 2 * ηβ)) := hmul
        _ = (1 / 6 : ℝ) * Rβ ^ 2 * f σQ * (1 - ηβ) ^ 2 * (1 + 2 * ηβ) := by ring
        _ < σBar - σQ := h_sho
    have h2 : Rβ ^ 2 * (f σQ * (1 - ηβ ^ 3)) * (σBar - σQ) < (6 * d) * (σBar - σQ) := by
      have h1' := mul_lt_mul_of_pos_right h1 hd
      have hdiv : ((1 / 6 : ℝ) * Rβ ^ 2 * f σQ * (1 - ηβ ^ 3) * ((σBar - σQ) / d)) * d =
          (1 / 6 : ℝ) * Rβ ^ 2 * (f σQ * (1 - ηβ ^ 3)) * (σBar - σQ) := by
        field_simp [hd.ne']
      linarith
    have h3 : Rβ ^ 2 * (f σQ * (1 - ηβ ^ 3)) < 6 * d :=
      lt_of_mul_lt_mul_right h2 (sub_pos.mpr hQBar).le
    exact (lt_div_iff₀ (mul_pos hfQ_pos h_den_pos)).mpr h3
  exact ⟨hηs_lt, hηs_lt.le, stationaryRadius_sq_lower_bound hA1 hA2 hA3 h_star,
    hRs_sq_lt.trans hRβ_sq_lt⟩

/-- Proposition 2.7 (`\label{prop2.7}`, `(2.31)`–`(2.32)`): under `(A1)`–`(A3)` and `σ̄ > σ^*`,
if `δ ∈ (σ₀, σ_Q)` satisfies `3 / (σ_Q - δ)³ ∫_{σ_Q}^{σ̄} g(t) (t - δ)² dt ≤ ν`, then
`η_s < η_δ` (hence `η_s ≤ η_δ`) and
`6 (σ̄ - σ_Q) / f(σ̄) ≤ R_s² < 6 (σ̄ - δ) / (f(σ_Q) (1 - η_δ²))`. -/
theorem prop2_7 {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν δ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (h_star : criticalNutrient f g σ₀ σQ < σBar)
    (hδ : δ ∈ Ioo σ₀ σQ)
    (hnu : 3 / (σQ - δ) ^ 3 * ∫ t in σQ..σBar, g t * (t - δ) ^ 2 ≤ ν) :
    let Rs := stationaryRadius f h g σ₀ σQ σBar ν
    let ηs := twoLayerEta f h σ₀ σQ σBar Rs
    let ηδ := (σQ - δ) / (σBar - δ)
    ηs < ηδ ∧ ηs ≤ ηδ ∧ 6 * (σBar - σQ) / f σBar ≤ Rs ^ 2 ∧
      Rs ^ 2 < 6 * (σBar - δ) / (f σQ * (1 - ηδ ^ 2)) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hQT := hA3.sigmaQ_lt_sigmaTilde
  have hQBar : σQ < σBar :=
    hQT.trans ((sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT).trans h_star)
  set Rs := stationaryRadius f h g σ₀ σQ σBar ν
  set ηs := twoLayerEta f h σ₀ σQ σBar Rs
  set d := σBar - δ
  have hd : 0 < d := sub_pos.mpr (hδ.2.trans hQBar)
  set ηδ := (σQ - δ) / d
  have hηδ_pos : 0 < ηδ := div_pos (sub_pos.mpr hδ.2) hd
  have hηδ_lt : ηδ < 1 := (div_lt_one hd).mpr (by linarith)
  obtain ⟨Rδ, hRδ_gt, hRδ_eta, hF_lt, h_sho⟩ :=
    twoLayer_ratio_comparison_aux hA1 hA2 hA3 h_star hδ
  have h_rhs_nonpos :
      (1 / d ^ 3) * (∫ t in σQ..σBar, g t * (t - δ) ^ 2) - ν / 3 * ηδ ^ 3 ≤ 0 := by
    have hcoeff : 0 < ηδ ^ 3 / 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hnu hcoeff.le
    have hlhs : (3 / (σQ - δ) ^ 3 * ∫ t in σQ..σBar, g t * (t - δ) ^ 2) * (ηδ ^ 3 / 3) =
        (1 / d ^ 3) * ∫ t in σQ..σBar, g t * (t - δ) ^ 2 := by
      dsimp [ηδ]; field_simp [hd.ne', (sub_pos.mpr hδ.2).ne']
    rw [hlhs, show ν * (ηδ ^ 3 / 3) = ν / 3 * ηδ ^ 3 by ring] at hmul
    linarith
  dsimp only [d, ηδ] at h_rhs_nonpos
  have hF_neg : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rδ < 0 := hF_lt.trans_le h_rhs_nonpos
  obtain ⟨hRs_gt, hFRs_eq, _⟩ := (thm2_5 hA1 hA2 hA3 (hQ.trans hQBar)).1 h_star
  have hF2_Rs : twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rs = 0 := by
    rwa [← tumorGrowthFunc_of_gt hRs_gt]
  have hRs_lt_Rδ : Rs < Rδ := by
    by_contra hle; push Not at hle
    have hanti := (strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar).antitoneOn
      hRδ_gt.le hRs_gt.le hle
    linarith
  have hηs_lt : ηs < ηδ := by
    dsimp only [ηδ, d]
    rw [← hRδ_eta]
    exact strictMonoOn_twoLayerEta hA1 hQ hQBar hRs_gt.le hRδ_gt.le hRs_lt_Rδ
  have hRs_pos : 0 < Rs := (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans hRs_gt
  have hRs_sq_lt : Rs ^ 2 < Rδ ^ 2 := sq_lt_sq' (by linarith) hRs_lt_Rδ
  have h_alg : (1 - ηδ ^ 2) * (1 - ηδ) ≤ (1 - ηδ) ^ 2 * (1 + 2 * ηδ) := by
    have hdiff : (1 - ηδ) ^ 2 * (1 + 2 * ηδ) - (1 - ηδ ^ 2) * (1 - ηδ) = ηδ * (1 - ηδ) ^ 2 := by
      ring
    have hnn : 0 ≤ ηδ * (1 - ηδ) ^ 2 := mul_nonneg hηδ_pos.le (sq_nonneg (1 - ηδ))
    linarith
  have hfQ_pos : 0 < f σQ := hA1.f_pos hQ
  have h_den_pos : 0 < 1 - ηδ ^ 2 := sub_pos.mpr (pow_lt_one₀ hηδ_pos.le hηδ_lt two_ne_zero)
  have h_1_sub : 1 - ηδ = (σBar - σQ) / d := by dsimp [ηδ]; field_simp [hd.ne']; ring
  have hRδ_sq_lt : Rδ ^ 2 < 6 * d / (f σQ * (1 - ηδ ^ 2)) := by
    have hcoeff : 0 ≤ (1 / 6 : ℝ) * Rδ ^ 2 * f σQ := by positivity
    have hmul := mul_le_mul_of_nonneg_left h_alg hcoeff
    have h1 : (1 / 6 : ℝ) * Rδ ^ 2 * f σQ * (1 - ηδ ^ 2) * ((σBar - σQ) / d) < σBar - σQ := by
      calc (1 / 6 : ℝ) * Rδ ^ 2 * f σQ * (1 - ηδ ^ 2) * ((σBar - σQ) / d)
          = (1 / 6 : ℝ) * Rδ ^ 2 * f σQ * ((1 - ηδ ^ 2) * (1 - ηδ)) := by
            rw [← h_1_sub]; ring
        _ ≤ (1 / 6 : ℝ) * Rδ ^ 2 * f σQ * ((1 - ηδ) ^ 2 * (1 + 2 * ηδ)) := hmul
        _ = (1 / 6 : ℝ) * Rδ ^ 2 * f σQ * (1 - ηδ) ^ 2 * (1 + 2 * ηδ) := by ring
        _ < σBar - σQ := h_sho
    have h2 : Rδ ^ 2 * (f σQ * (1 - ηδ ^ 2)) * (σBar - σQ) < (6 * d) * (σBar - σQ) := by
      have h1' := mul_lt_mul_of_pos_right h1 hd
      have hdiv : ((1 / 6 : ℝ) * Rδ ^ 2 * f σQ * (1 - ηδ ^ 2) * ((σBar - σQ) / d)) * d =
          (1 / 6 : ℝ) * Rδ ^ 2 * (f σQ * (1 - ηδ ^ 2)) * (σBar - σQ) := by
        field_simp [hd.ne']
      linarith
    have h3 : Rδ ^ 2 * (f σQ * (1 - ηδ ^ 2)) < 6 * d :=
      lt_of_mul_lt_mul_right h2 (sub_pos.mpr hQBar).le
    exact (lt_div_iff₀ (mul_pos hfQ_pos h_den_pos)).mpr h3
  exact ⟨hηs_lt, hηs_lt.le, stationaryRadius_sq_lower_bound hA1 hA2 hA3 h_star,
    hRs_sq_lt.trans hRδ_sq_lt⟩

/-! ### 3. Linear Proliferation Identity `(2.26)` and Concrete Non-Vacuity Witnesses -/

/-- Exact weighted zero-balance identity `(2.26)` for linear proliferation `g(σ) = μ (σ - σ̃)`
with `β = 4 σ̃ - 3 σ̄` (`main.tex` L1267–1268). -/
theorem linear_beta_eq (μ σTilde σBar : ℝ) :
    let β := 4 * σTilde - 3 * σBar
    ∫ t in β..σBar, linearProliferation μ σTilde t * (t - β) ^ 2 = 0 := by
  intro β
  let G : ℝ → ℝ := fun t ↦ μ * ((t - β) ^ 4 / 4 + (β - σTilde) * (t - β) ^ 3 / 3)
  have hderiv : ∀ t ∈ uIcc β σBar,
      HasDerivAt G (linearProliferation μ σTilde t * (t - β) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - β) ^ 4 / 4) ((t - β) ^ 3) t :=
      ((((hasDerivAt_id' t).sub_const β).pow 4).div_const 4).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ (β - σTilde) * (x - β) ^ 3 / 3)
        ((β - σTilde) * (t - β) ^ 2) t :=
      (((((hasDerivAt_id' t).sub_const β).pow 3).const_mul (β - σTilde)).div_const 3).congr_deriv
        (by ring)
    refine ((h1.add h2).const_mul μ).congr_deriv ?_
    rw [linearProliferation_apply]; ring
  have hcont : Continuous (fun t ↦ linearProliferation μ σTilde t * (t - β) ^ 2) := by
    simp only [linearProliferation_apply]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable β σBar)]
  dsimp [G, β]
  ring

private lemma monotone_sinh : Monotone Real.sinh :=
  monotone_of_deriv_nonneg Real.contDiff_sinh.differentiable_one fun x ↦ by
    rw [(Real.hasDerivAt_sinh x).deriv]
    linarith [Real.one_le_cosh x]

private lemma monotoneOn_cosh_Ici : MonotoneOn Real.cosh (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
    (fun t _ ↦ (Real.hasDerivAt_cosh t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(Real.hasDerivAt_cosh t).deriv]
  exact Real.sinh_nonneg_iff.mpr ht.le

private lemma self_le_sinh {r : ℝ} (hr : 0 ≤ r) : r ≤ Real.sinh r := by
  have hm : Monotone (fun t : ℝ ↦ Real.sinh t - t) :=
    monotone_of_deriv_nonneg (Real.contDiff_sinh.sub contDiff_id).differentiable_one fun t ↦ by
      have hd := (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
  have h0 := hm hr
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

private lemma sinh_le_cosh_one_mul {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Real.sinh r ≤ Real.cosh 1 * r := by
  have hm : MonotoneOn (fun t : ℝ ↦ Real.cosh 1 * t - Real.sinh t) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (by fun_prop : Continuous (fun t : ℝ ↦ Real.cosh 1 * t - Real.sinh t)).continuousOn
      (fun t _ ↦ ((contDiff_const.mul contDiff_id).sub
        Real.contDiff_sinh).differentiable_one t |>.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd := (((hasDerivAt_id' t).const_mul (Real.cosh 1)).fun_sub
      (Real.hasDerivAt_sinh t)).deriv
    simp only [mul_one] at hd
    rw [hd]
    linarith [monotoneOn_cosh_Ici ht.1.le zero_le_one ht.2.le]
  have h0 := hm (left_mem_Icc.mpr zero_le_one) hr hr.1
  simp only [mul_zero, Real.sinh_zero, sub_self] at h0
  linarith

private lemma cosh_sub_one_le_cosh_one_mul_sq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Real.cosh r - 1 ≤ (Real.cosh 1 / 2) * r ^ 2 := by
  have hm : MonotoneOn (fun t : ℝ ↦ (Real.cosh 1 / 2) * t ^ 2 - (Real.cosh t - 1)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (by fun_prop : Continuous
        (fun t : ℝ ↦ (Real.cosh 1 / 2) * t ^ 2 - (Real.cosh t - 1))).continuousOn
      (fun t _ ↦ (((contDiff_const.mul (contDiff_id.pow 2)).sub
        (Real.contDiff_cosh.sub contDiff_const)).differentiable_one t).differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun t ↦ (Real.cosh 1 / 2) * t ^ 2 - (Real.cosh t - 1))
        (Real.cosh 1 * t - Real.sinh t) t :=
      (((((hasDerivAt_id' t).pow 2).const_mul (Real.cosh 1 / 2)).fun_sub
        ((Real.hasDerivAt_cosh t).sub_const 1))).congr_deriv (by norm_num; ring)
    rw [hd.deriv]
    have hs := sinh_le_cosh_one_mul (Ioo_subset_Icc_self ht)
    linarith
  have h0 := hm (left_mem_Icc.mpr zero_le_one) hr hr.1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.cosh_zero, sub_self] at h0
  linarith

private lemma sinh_sub_self_le_cube {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Real.sinh r - r ≤ (Real.cosh 1 / 6) * r ^ 3 := by
  have hm : MonotoneOn (fun t : ℝ ↦ (Real.cosh 1 / 6) * t ^ 3 - (Real.sinh t - t)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (by fun_prop : Continuous
        (fun t : ℝ ↦ (Real.cosh 1 / 6) * t ^ 3 - (Real.sinh t - t))).continuousOn
      (fun t _ ↦ (((contDiff_const.mul (contDiff_id.pow 3)).sub
        (Real.contDiff_sinh.sub contDiff_id)).differentiable_one t).differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun t ↦ (Real.cosh 1 / 6) * t ^ 3 - (Real.sinh t - t))
        ((Real.cosh 1 / 2) * t ^ 2 - (Real.cosh t - 1)) t :=
      (((((hasDerivAt_id' t).pow 3).const_mul (Real.cosh 1 / 6)).fun_sub
        ((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)))).congr_deriv
        (by norm_num; ring)
    rw [hd.deriv]
    have hc := cosh_sub_one_le_cosh_one_mul_sq (Ioo_subset_Icc_self ht)
    linarith
  have h0 := hm (left_mem_Icc.mpr zero_le_one) hr hr.1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.sinh_zero, sub_self] at h0
  linarith

private lemma shellSolZero_linear_eq {σQ r : ℝ} (hQ : 0 < σQ) (hr : 0 < r) :
    shellSolZero (linearConsumption 1 0) 0 σQ r = σQ * Real.sinh r / r := by
  set b := r + 1
  have hb : 0 < b := by linarith
  let w : ℝ → ℝ := fun x ↦ if x = 0 then σQ else σQ * Real.sinh x / x
  have hw_pos : ∀ x > 0, w x = σQ * Real.sinh x / x := fun x hx ↦ ite_eq_right hx.ne'
  have hw_zero : w 0 = σQ := ite_eq_left rfl
  have hw_near : ∀ x ∈ Ioc (0 : ℝ) 1,
      0 ≤ w x - σQ ∧ w x - σQ ≤ (σQ * Real.cosh 1 / 6) * x ^ 2 := by
    intro x hx
    rw [hw_pos x hx.1]
    have h1 := self_le_sinh hx.1.le
    have h2 := sinh_sub_self_le_cube ⟨hx.1.le, hx.2⟩
    have hdiv1 : 0 ≤ (Real.sinh x - x) / x := div_nonneg (by linarith) hx.1.le
    have hdiv2 : (Real.sinh x - x) / x ≤ (Real.cosh 1 / 6) * x ^ 2 := by
      rw [div_le_iff₀ hx.1]; nlinarith
    have heq : σQ * Real.sinh x / x - σQ = σQ * ((Real.sinh x - x) / x) := by
      field_simp [hx.1.ne']
    rw [heq]
    exact ⟨mul_nonneg hQ.le hdiv1, by nlinarith [mul_le_mul_of_nonneg_left hdiv2 hQ.le]⟩
  have h_tend0 : Tendsto w (𝓝[>] 0) (𝓝 σQ) := by
    have hlim : Tendsto (fun x : ℝ ↦ σQ + (σQ * Real.cosh 1 / 6) * x ^ 2) (𝓝[>] 0) (𝓝 σQ) := by
      simpa using ((by fun_prop :
        Continuous (fun x : ℝ ↦ σQ + (σQ * Real.cosh 1 / 6) * x ^ 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
      have h := hw_near x ⟨hx.1, hx.2.le⟩
      linarith
  have h_cont : ContinuousOn w (Ico 0 b) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact (continuousWithinAt_Ioi_iff_Ici.mp
        (by rw [ContinuousWithinAt, hw_zero]; exact h_tend0)).mono Ico_subset_Ici_self
    · have hc : ContinuousAt (fun t : ℝ ↦ σQ * Real.sinh t / t) x :=
        ((continuousAt_const.mul Real.continuous_sinh.continuousAt).div continuousAt_id hx_pos.ne')
      have hev : w =ᶠ[𝓝 x] fun t : ℝ ↦ σQ * Real.sinh t / t :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx_pos) fun t ht ↦ hw_pos t ht
      exact (hc.congr hev.symm).continuousWithinAt
  have h_deriv0 : HasDerivWithinAt w 0 (Ico 0 b) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have h_sl : Tendsto (slope w 0) (𝓝[>] 0) (𝓝 0) := by
      have h_zero : Tendsto (fun x : ℝ ↦ (σQ * Real.cosh 1 / 6) * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((by fun_prop :
          Continuous (fun x : ℝ ↦ (σQ * Real.cosh 1 / 6) * x)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
        rw [slope_def_field, sub_zero, hw_zero]
        exact div_nonneg (hw_near x ⟨hx.1, hx.2.le⟩).1 hx.1.le
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
        rw [slope_def_field, sub_zero, hw_zero]
        exact (div_le_iff₀ hx.1).mpr (by nlinarith [(hw_near x ⟨hx.1, hx.2.le⟩).2])
    have h_sub : Ico (0 : ℝ) b \ {0} ⊆ Ioi 0 :=
      fun _ hy ↦ lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)
    exact h_sl.mono_left (nhdsWithin_mono 0 h_sub)
  have h_c2 : ContDiffOn ℝ 2 w (Ioo 0 b) := by
    have hc_base : ContDiffOn ℝ 2 (fun t : ℝ ↦ σQ * Real.sinh t / t) (Ioo 0 b) :=
      (contDiff_const.mul Real.contDiff_sinh).contDiffOn.div contDiffOn_id
        fun _ ht ↦ ht.1.ne'
    exact hc_base.congr fun t ht ↦ hw_pos t ht.1
  have h_ge : ∀ t ∈ Ico 0 b, 0 ≤ w t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hw_zero]; exact hQ.le
    · rw [hw_pos t ht_pos]
      have h1 := self_le_sinh ht_pos.le
      exact div_nonneg (mul_nonneg hQ.le (ht_pos.le.trans h1)) ht_pos.le
  have h_ode : ∀ t ∈ Ioo 0 b, radialLaplacian w t = linearConsumption 1 0 (w t) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hd1 : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ σQ * Real.sinh s / s)
          (σQ * (x * Real.cosh x - Real.sinh x) / x ^ 2) x := fun x hx ↦
      (((Real.hasDerivAt_sinh x).const_mul σQ).fun_div (hasDerivAt_id' x) hx.ne').congr_deriv
        (by field_simp [hx.ne'])
    have hev_w : w =ᶠ[𝓝 t] fun s : ℝ ↦ σQ * Real.sinh s / s :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun x hx ↦ hw_pos x hx
    have hev_dw : deriv w =ᶠ[𝓝 t] fun x : ℝ ↦ σQ * (x * Real.cosh x - Real.sinh x) / x ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun x hx ↦ by
        have hcon := Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hw_pos y hy
        exact ((hd1 x hx).congr_of_eventuallyEq hcon).deriv
    have hnum : HasDerivAt (fun x : ℝ ↦ σQ * (x * Real.cosh x - Real.sinh x))
        (σQ * (t * Real.sinh t)) t :=
      ((((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
        (Real.hasDerivAt_sinh t)).const_mul σQ).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ σQ * (x * Real.cosh x - Real.sinh x) / x ^ 2)
        (σQ * ((t ^ 2 + 2) * Real.sinh t - 2 * t * Real.cosh t) / t ^ 3) t :=
      (hnum.fun_div ((hasDerivAt_id' t).pow 2) (pow_ne_zero 2 ht0.ne')).congr_deriv
        (by norm_num; field_simp [ht0.ne']; ring)
    have hdw_val : deriv w t = σQ * (t * Real.cosh t - Real.sinh t) / t ^ 2 :=
      ((hd1 t ht0).congr_of_eventuallyEq hev_w).deriv
    have hddw_val : deriv (deriv w) t =
        σQ * ((t ^ 2 + 2) * Real.sinh t - 2 * t * Real.cosh t) / t ^ 3 :=
      (hd2.congr_of_eventuallyEq hev_dw).deriv
    rw [radialLaplacian_def, hdw_val, hddw_val, linearConsumption_apply, hw_pos t ht0]
    field_simp [ht0.ne']; ring
  have hivp : IsProliferatingIVP (linearConsumption 1 0) 0 σQ 0 0 b w :=
    ⟨hb, h_cont, h_c2, h_ge, hw_zero, h_deriv0, h_ode⟩
  have heq := eq_shellSolZero_of_isProliferatingIVP (IsConsumptionRate.linear one_pos) hivp
    ⟨hr.le, lt_add_one r⟩
  rw [← heq, hw_pos r hr]

private lemma exp_one_bounds :
    (271 / 100 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 272 / 100 :=
  ⟨lt_trans (by norm_num) Real.exp_one_gt_d9, lt_trans Real.exp_one_lt_d9 (by norm_num)⟩

private lemma sinh_one_lt_six_fifths : Real.sinh 1 < 6 / 5 := by
  obtain ⟨_, hhi⟩ := exp_one_bounds
  have h_inv : (100 / 272 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, show (100 / 272 : ℝ) = (272 / 100 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by positivity) (Real.exp_pos 1)).mpr hhi
  rw [Real.sinh_eq]
  linarith

private lemma one_lt_sinh_one : 1 < Real.sinh 1 := by
  obtain ⟨hlo, _⟩ := exp_one_bounds
  have h_inv : Real.exp (-1) < 100 / 271 := by
    rw [Real.exp_neg, show (100 / 271 : ℝ) = (271 / 100 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos 1) (by positivity)).mpr hlo
  rw [Real.sinh_eq]
  linarith

private lemma twentyone_twentieths_lt_three_exp_neg_one :
    (21 / 20 : ℝ) < 3 * Real.exp (-1) := by
  obtain ⟨_, hhi⟩ := exp_one_bounds
  have h_inv : (100 / 272 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, show (100 / 272 : ℝ) = (272 / 100 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by positivity) (Real.exp_pos 1)).mpr hhi
  linarith

private lemma criticalNutrient_linear_lt {σBar : ℝ} (hBar : 6 / 5 ≤ σBar) :
    criticalNutrient (linearConsumption 1 0) (linearProliferation 1 (21 / 20)) 0 1 < σBar := by
  set f := linearConsumption 1 0
  set g := linearProliferation 1 (21 / 20)
  have hf : IsConsumptionRate f 0 := IsConsumptionRate.linear one_pos
  have hA2 : ConditionA2 g 0 (21 / 20) := conditionA2_linear one_pos (by norm_num)
  have hQBar : (1 : ℝ) < σBar := lt_of_lt_of_le (by norm_num) hBar
  have hRc_ge : 1 ≤ criticalRadius f 0 1 σBar := by
    have hv1 : shellSolZero f 0 1 1 ≤ shellSolZero f 0 1 (criticalRadius f 0 1 σBar) := by
      rw [shellSolZero_linear_eq one_pos one_pos, shellSolZero_criticalRadius hf one_pos hQBar]
      linarith [sinh_one_lt_six_fifths]
    exact ((strictMonoOn_shellSolZero hf one_pos).le_iff_le (by norm_num : (1 : ℝ) ∈ Ici 0)
      (criticalRadius_pos hf one_pos hQBar).le).mp hv1
  have h_int_le :
      ∫ s in (0 : ℝ)..1, g (shellSolZero f 0 1 s) * s ^ 2 ≤
        criticalGrowthFunc f g 0 1 σBar := by
    have hc1 : ContinuousOn (fun s ↦ g (shellSolZero f 0 1 s) * s ^ 2) (Icc 0 1) :=
      (hA2.contDiffOn_g.continuousOn.comp
        ((continuousOn_shellSolZero hf 1).mono Icc_subset_Ici_self)
        fun s hs ↦ shellSolZero_ge_sigmaHat hf zero_le_one hs.1 |>.trans' zero_le_one).mul
        (continuousOn_id.pow 2)
    have hc2 : ContinuousOn (fun s ↦ g (criticalScaledProfile f 0 1 σBar s) * s ^ 2) (Icc 0 1) :=
      ((hA2.contDiffOn_g.continuousOn.comp
        ((continuousOn_shellSolZero hf 1).comp
          (by fun_prop : Continuous (fun s : ℝ ↦ s * criticalRadius f 0 1 σBar)).continuousOn
          fun s (hs : s ∈ Icc 0 1) ↦ mul_nonneg hs.1 (criticalRadius_pos hf one_pos hQBar).le)
        fun s (hs : s ∈ Icc 0 1) ↦ (zero_le_one.trans (shellSolZero_ge_sigmaHat hf zero_le_one
          (mul_nonneg hs.1 (criticalRadius_pos hf one_pos hQBar).le)))).mul
        (continuousOn_id.pow 2)).congr fun s _ ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, id_eq,
          criticalScaledProfile_def]
    rw [criticalGrowthFunc_def]
    refine intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s hs ↦ ?_
    have hge1 : (0 : ℝ) ≤ shellSolZero f 0 1 s :=
      zero_le_one.trans (shellSolZero_ge_sigmaHat hf zero_le_one hs.1)
    have hge2 : (0 : ℝ) ≤ criticalScaledProfile f 0 1 σBar s := by
      rw [criticalScaledProfile_def]
      exact zero_le_one.trans (shellSolZero_ge_sigmaHat hf zero_le_one
        (mul_nonneg hs.1 (criticalRadius_pos hf one_pos hQBar).le))
    have hle : shellSolZero f 0 1 s ≤ criticalScaledProfile f 0 1 σBar s := by
      rw [criticalScaledProfile_def]
      exact (strictMonoOn_shellSolZero hf one_pos).monotoneOn hs.1
        (mul_nonneg hs.1 (criticalRadius_pos hf one_pos hQBar).le) (by nlinarith [hs.1, hRc_ge])
    exact mul_le_mul_of_nonneg_right (hA2.strictMonoOn_g.monotoneOn hge1 hge2 hle) (sq_nonneg s)
  have h_eval :
      ∫ s in (0 : ℝ)..1, g (shellSolZero f 0 1 s) * s ^ 2 = Real.exp (-1) - 7 / 20 := by
    have hcongr : ∫ s in (0 : ℝ)..1, g (shellSolZero f 0 1 s) * s ^ 2 =
        ∫ s in (0 : ℝ)..1, (s * Real.sinh s - (21 / 20 : ℝ) * s ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      dsimp only [g]
      rw [linearProliferation_apply]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp
      · rw [shellSolZero_linear_eq one_pos hs_pos]
        field_simp [hs_pos.ne']
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t - (7 / 20 : ℝ) * t ^ 3)
          (s * Real.sinh s - (21 / 20 : ℝ) * s ^ 2) s := fun s _ ↦ by
      have hd1 := (hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)
      exact ((hd1.fun_sub (Real.hasDerivAt_sinh s)).fun_sub
        (((hasDerivAt_id' s).pow 3).const_mul (7 / 20 : ℝ))).congr_deriv (by norm_num; ring)
    have hc : Continuous (fun s : ℝ ↦ s * Real.sinh s - (21 / 20 : ℝ) * s ^ 2) := by fun_prop
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 1)]
    have h_exp : Real.cosh 1 - Real.sinh 1 = Real.exp (-1) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [show (1 : ℝ) * Real.cosh 1 - Real.sinh 1 - 7 / 20 * 1 ^ 3 -
        (0 * Real.cosh 0 - Real.sinh 0 - 7 / 20 * 0 ^ 3) = Real.cosh 1 - Real.sinh 1 - 7 / 20 by
      simp]
  have hF_pos : 0 < criticalGrowthFunc f g 0 1 σBar := by
    linarith [twentyone_twentieths_lt_three_exp_neg_one]
  exact (criticalGrowthFunc_pos_iff hf hA2 one_pos (by norm_num) hQBar).mp hF_pos

/-- Joint concrete non-vacuity witness for `prop2_6` on the linear prototype `(1.2)` with
`f(σ) = σ`, `h(σ) = σ / 2`, `g(σ) = σ - 21/20`, `σ₀ = 0`, `σ_Q = 1`, `σ̃ = 21/20`, `σ̄ = 6/5`,
`ν = 1`, and `β = 3/5`. -/
theorem prop2_6_linear_witness :
    let f := linearConsumption 1 0
    let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 (21 / 20)
    let σ₀ : ℝ := 0
    let σQ : ℝ := 1
    let σTilde : ℝ := 21 / 20
    let σBar : ℝ := 6 / 5
    let ν : ℝ := 1
    let β : ℝ := 3 / 5
    let Rs := stationaryRadius f h g σ₀ σQ σBar ν
    let ηs := twoLayerEta f h σ₀ σQ σBar Rs
    let ηβ := (σQ - β) / (σBar - β)
    ConditionA1 f h σ₀ σQ ∧ ConditionA2 g σ₀ σTilde ∧ ConditionA3 g σ₀ σQ σTilde ν ∧
      criticalNutrient f g σ₀ σQ < σBar ∧ β ∈ Ioo σ₀ σQ ∧
      (∫ t in β..σBar, g t * (t - β) ^ 2 = 0) ∧
      3 / (σQ - β) ^ 3 * (∫ t in β..σQ, |g t| * (t - β) ^ 2) ≤ ν ∧
      ηs < ηβ ∧ ηs ≤ ηβ ∧ 6 * (σBar - σQ) / f σBar ≤ Rs ^ 2 ∧
      Rs ^ 2 < 6 * (σBar - β) / (f σQ * (1 - ηβ ^ 3)) := by
  have hA1 : ConditionA1 (linearConsumption 1 0) (linearConsumption (1 / 2) 0) 0 1 :=
    conditionA1_linear (by norm_num) (by norm_num) (by norm_num)
  have hA2 : ConditionA2 (linearProliferation 1 (21 / 20)) 0 (21 / 20) :=
    conditionA2_linear (by norm_num) (by norm_num)
  have hA3 : ConditionA3 (linearProliferation 1 (21 / 20)) 0 1 (21 / 20) 1 :=
    conditionA3_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_star : criticalNutrient (linearConsumption 1 0) (linearProliferation 1 (21 / 20)) 0 1 <
      6 / 5 := criticalNutrient_linear_lt le_rfl
  have hβ : (3 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h26 : ∫ t in (3 / 5 : ℝ)..(6 / 5),
      linearProliferation 1 (21 / 20) t * (t - 3 / 5) ^ 2 = 0 := by
    simpa [show (4 * (21 / 20 : ℝ) - 3 * (6 / 5)) = 3 / 5 by norm_num] using
      linear_beta_eq 1 (21 / 20) (6 / 5)
  have hnu : 3 / ((1 : ℝ) - 3 / 5) ^ 3 *
      ∫ t in (3 / 5 : ℝ)..1, |linearProliferation 1 (21 / 20) t| * (t - 3 / 5) ^ 2 ≤ 1 := by
    have hc_abs : ContinuousOn
        (fun t : ℝ ↦ |linearProliferation 1 (21 / 20) t| * (t - 3 / 5) ^ 2) (Icc (3 / 5) 1) :=
      ((by fun_prop : Continuous fun t : ℝ ↦
        |1 * (t - 21 / 20)| * (t - 3 / 5) ^ 2).continuousOn).congr fun t _ ↦ by
        rw [linearProliferation_apply]
    have hc_ub : ContinuousOn (fun t : ℝ ↦ (9 / 20 : ℝ) * (t - 3 / 5) ^ 2) (Icc (3 / 5) 1) := by
      fun_prop
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (3 / 5 : ℝ) ≤ 1)
      (hc_abs.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      (hc_ub.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      fun t ht ↦ by
        rw [linearProliferation_apply, one_mul]
        have habs : |t - 21 / 20| ≤ 9 / 20 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    have heval : ∫ t in (3 / 5 : ℝ)..1, (9 / 20 : ℝ) * (t - 3 / 5) ^ 2 =
        (9 / 20 : ℝ) * ((1 - 3 / 5 : ℝ) ^ 3 / 3) := by
      have hd : ∀ t ∈ uIcc (3 / 5 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ (9 / 20 : ℝ) * ((x - 3 / 5) ^ 3 / 3))
            ((9 / 20 : ℝ) * (t - 3 / 5) ^ 2) t := fun t _ ↦
        (((((hasDerivAt_id' t).sub_const (3 / 5 : ℝ)).pow 3).div_const 3).const_mul
          (9 / 20 : ℝ)).congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc_ub.intervalIntegrable_of_Icc (μ := volume) (by norm_num)))]
      ring
    rw [heval] at hm
    nlinarith [show (0 : ℝ) ≤ 3 / ((1 : ℝ) - 3 / 5) ^ 3 by norm_num]
  obtain ⟨h1, h2, h3, h4⟩ := prop2_6 hA1 hA2 hA3 h_star hβ h26 hnu
  exact ⟨hA1, hA2, hA3, h_star, hβ, h26, hnu, h1, h2, h3, h4⟩

/-- Joint concrete non-vacuity witness for `prop2_7` on the linear prototype `(1.2)` with
`f(σ) = σ`, `h(σ) = σ / 2`, `g(σ) = σ - 21/20`, `σ₀ = 0`, `σ_Q = 1`, `σ̃ = 21/20`, `σ̄ = 3/2`,
`ν = 6`, and `δ = 1/2` (outside the regime of Proposition 2.6 since `4 σ̃ - 3 σ̄ < σ₀`). -/
theorem prop2_7_linear_witness :
    let f := linearConsumption 1 0
    let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 (21 / 20)
    let σ₀ : ℝ := 0
    let σQ : ℝ := 1
    let σTilde : ℝ := 21 / 20
    let σBar : ℝ := 3 / 2
    let ν : ℝ := 6
    let δ : ℝ := 1 / 2
    let Rs := stationaryRadius f h g σ₀ σQ σBar ν
    let ηs := twoLayerEta f h σ₀ σQ σBar Rs
    let ηδ := (σQ - δ) / (σBar - δ)
    ConditionA1 f h σ₀ σQ ∧ ConditionA2 g σ₀ σTilde ∧ ConditionA3 g σ₀ σQ σTilde ν ∧
      criticalNutrient f g σ₀ σQ < σBar ∧ δ ∈ Ioo σ₀ σQ ∧
      (¬ ∃ β ∈ Ioo σ₀ σQ, ∫ t in β..σBar, g t * (t - β) ^ 2 = 0) ∧
      3 / (σQ - δ) ^ 3 * (∫ t in σQ..σBar, g t * (t - δ) ^ 2) ≤ ν ∧
      ηs < ηδ ∧ ηs ≤ ηδ ∧ 6 * (σBar - σQ) / f σBar ≤ Rs ^ 2 ∧
      Rs ^ 2 < 6 * (σBar - δ) / (f σQ * (1 - ηδ ^ 2)) := by
  have hA1 : ConditionA1 (linearConsumption 1 0) (linearConsumption (1 / 2) 0) 0 1 :=
    conditionA1_linear (by norm_num) (by norm_num) (by norm_num)
  have hA2 : ConditionA2 (linearProliferation 1 (21 / 20)) 0 (21 / 20) :=
    conditionA2_linear (by norm_num) (by norm_num)
  have hA3 : ConditionA3 (linearProliferation 1 (21 / 20)) 0 1 (21 / 20) 6 :=
    conditionA3_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_star : criticalNutrient (linearConsumption 1 0) (linearProliferation 1 (21 / 20)) 0 1 <
      3 / 2 := criticalNutrient_linear_lt (by norm_num)
  have hδ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h_no26 : ¬ ∃ β ∈ Ioo (0 : ℝ) 1,
      ∫ t in β..(3 / 2 : ℝ), linearProliferation 1 (21 / 20) t * (t - β) ^ 2 = 0 := by
    rintro ⟨β, hβ, hint⟩
    let G : ℝ → ℝ := fun t ↦ (t - β) ^ 4 / 4 + (β - 21 / 20) * (t - β) ^ 3 / 3
    have hd : ∀ t ∈ uIcc β (3 / 2 : ℝ),
        HasDerivAt G (linearProliferation 1 (21 / 20) t * (t - β) ^ 2) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x - β) ^ 4 / 4) ((t - β) ^ 3) t :=
        ((((hasDerivAt_id' t).sub_const β).pow 4).div_const 4).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun x : ℝ ↦ (β - 21 / 20) * (x - β) ^ 3 / 3)
          ((β - 21 / 20) * (t - β) ^ 2) t :=
        (((((hasDerivAt_id' t).sub_const β).pow 3).const_mul (β - 21 / 20)).div_const 3
          ).congr_deriv (by norm_num; ring)
      refine (h1.fun_add h2).congr_deriv ?_
      rw [linearProliferation_apply]; ring
    have hc : Continuous (fun t : ℝ ↦ linearProliferation 1 (21 / 20) t * (t - β) ^ 2) := by
      simp only [linearProliferation_apply]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable β (3 / 2))] at hint
    have hval : G (3 / 2) - G β = (3 / 2 - β) ^ 3 * (3 / 10 + β) / 12 := by dsimp [G]; ring
    have hpos : 0 < (3 / 2 - β) ^ 3 * (3 / 10 + β) / 12 := by
      have h1 : 0 < 3 / 2 - β := by linarith [hβ.2]
      have h2 : 0 < 3 / 10 + β := by linarith [hβ.1]
      positivity
    linarith
  have hnu : 3 / ((1 : ℝ) - 1 / 2) ^ 3 *
      ∫ t in (1 : ℝ)..(3 / 2), linearProliferation 1 (21 / 20) t * (t - 1 / 2) ^ 2 ≤ 6 := by
    have hc : ContinuousOn
        (fun t : ℝ ↦ linearProliferation 1 (21 / 20) t * (t - 1 / 2) ^ 2) (Icc 1 (3 / 2)) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 * (t - 21 / 20) * (t - 1 / 2) ^ 2).continuousOn
        ).congr fun t _ ↦ by rw [linearProliferation_apply]
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (hc.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      (intervalIntegrable_const (c := (9 / 20 : ℝ)))
      fun t ht ↦ by
        rw [linearProliferation_apply, one_mul]
        have hg_le : t - 21 / 20 ≤ 9 / 20 := by linarith [ht.2]
        have hsq_le : (t - 1 / 2) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        calc (t - 21 / 20) * (t - 1 / 2) ^ 2
            ≤ (9 / 20) * (t - 1 / 2) ^ 2 := mul_le_mul_of_nonneg_right hg_le (sq_nonneg _)
          _ ≤ (9 / 20) * 1 := by nlinarith
          _ = 9 / 20 := mul_one _
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    nlinarith [show (0 : ℝ) ≤ 3 / ((1 : ℝ) - 1 / 2) ^ 3 by norm_num]
  obtain ⟨h1, h2, h3, h4⟩ := prop2_7 hA1 hA2 hA3 h_star hδ hnu
  exact ⟨hA1, hA2, hA3, h_star, hδ, h_no26, hnu, h1, h2, h3, h4⟩

end Papers.arxiv_2501_04212
