module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.KernelPDETime
public import Papers.arxiv_2505_07353.LyapunovCore

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive and Static Backstepping Target Systems

Establishes a unified `C¹` differentiation and integration-by-parts theorem (`backsteppingT_c1_pde`)
for the Volterra backstepping transformation `z(x, t) = T[u, v](x, t)` and instantiates it to:
1. The adaptive target system `(w, z)` (`adaptiveTarget_c1_pde`, `IFAC_TrafficFlow.tex`,
   eqs. (51)–(54)).
2. The static backstepping target system `(α, β)` (`staticTarget_c1_pde`, eqs. (60)–(63)).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology intervalIntegral

private lemma hasDerivWithinAt_volterra_triangle {K Kx : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle) (hKx : ContinuousOn Kx kernelTriangle)
    (hKd : ∀ p ∈ kernelTriangle,
      HasDerivWithinAt (fun y ↦ K (y, p.2)) (Kx p) (Icc p.2 1) p.1)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ)
      (K (x₀, x₀) * f x₀ + ∫ ξ in (0 : ℝ)..x₀, Kx (x₀, ξ) * f ξ) (Icc (0 : ℝ) 1) x₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨Bf₀, hBf₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨BKx₀, hBKx₀⟩ :=
    BacksteppingKernel.isCompact_backsteppingTriangle.exists_bound_of_continuousOn hKx
  set Bf := max Bf₀ 0 + 1; set BKx := max BKx₀ 0 + 1
  have hBf : ∀ ξ ∈ Icc (0 : ℝ) 1, |f ξ| ≤ Bf := fun ξ hξ ↦
    (Real.norm_eq_abs _ ▸ hBf₀ ξ hξ).trans (by dsimp [Bf]; linarith [le_max_left Bf₀ 0])
  have hBKx : ∀ p ∈ kernelTriangle, |Kx p| ≤ BKx := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hBKx₀ p hp).trans (by dsimp [BKx]; linarith [le_max_left BKx₀ 0])
  have hK_uc :=
    BacksteppingKernel.isCompact_backsteppingTriangle.uniformContinuousOn_of_continuous hK
  have hKx_uc :=
    BacksteppingKernel.isCompact_backsteppingTriangle.uniformContinuousOn_of_continuous hKx
  have hf_uc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  set η₁ := ε / (3 * Bf)
  set η₂ := ε / (6 * (max |K (x₀, x₀)| 0 + 1))
  obtain ⟨δ₁, hδ₁, hK_d⟩ := Metric.uniformContinuousOn_iff.mp hK_uc (ε / (6 * Bf)) (by positivity)
  obtain ⟨δ₂, hδ₂, hKx_d⟩ := Metric.uniformContinuousOn_iff.mp hKx_uc η₁ (by positivity)
  obtain ⟨δ₃, hδ₃, hf_d⟩ := Metric.uniformContinuousOn_iff.mp hf_uc η₂ (by positivity)
  set δ := min (min δ₁ δ₂) (min δ₃ (ε / (3 * (BKx * Bf))))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (by positivity))
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Metric.ball x₀ δ, Metric.ball_mem_nhds x₀ hδ, fun x ⟨hball, hx⟩ ↦ ?_⟩
  change ‖((∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ) - ∫ ξ in (0 : ℝ)..x₀, K (x₀, ξ) * f ξ) -
      (x - x₀) • (K (x₀, x₀) * f x₀ + ∫ ξ in (0 : ℝ)..x₀, Kx (x₀, ξ) * f ξ)‖ ≤ ε * ‖x - x₀‖
  have hdx : |x - x₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hball
  have hdx1 : |x - x₀| < δ₁ := hdx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdx2 : |x - x₀| < δ₂ := hdx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdx3 : |x - x₀| < δ₃ := hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdx4 : |x - x₀| < ε / (3 * (BKx * Bf)) :=
    hdx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmvt : ∀ ξ ∈ Icc (0 : ℝ) (min x x₀),
      |K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ)| ≤ η₁ * |x - x₀| := fun ξ hξ ↦ by
    let φ : ℝ → ℝ := fun y ↦ K (y, ξ) - y * Kx (x₀, ξ)
    have hsub : uIcc x₀ x ⊆ Icc ξ 1 := by
      intro y hy
      rcases le_or_gt x₀ x with hle | hlt
      · rw [uIcc_of_le hle] at hy
        exact ⟨(hξ.2.trans (min_le_right _ _)).trans hy.1, hy.2.trans hx.2⟩
      · rw [uIcc_of_ge hlt.le] at hy
        exact ⟨(hξ.2.trans (min_le_left _ _)).trans hy.1, hy.2.trans hx₀.2⟩
    have hder : ∀ y ∈ uIcc x₀ x, HasDerivWithinAt φ (Kx (y, ξ) - Kx (x₀, ξ)) (uIcc x₀ x) y :=
      fun y hy ↦ by
        have hy_tri : (y, ξ) ∈ kernelTriangle := ⟨hξ.1, (hsub hy).1, (hsub hy).2⟩
        exact (((hKd (y, ξ) hy_tri).mono hsub).sub
          ((hasDerivAt_id y).mul_const (Kx (x₀, ξ))).hasDerivWithinAt).congr_deriv (by ring)
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun y hy ↦ by
        have hy_tri : (y, ξ) ∈ kernelTriangle := ⟨hξ.1, (hsub hy).1, (hsub hy).2⟩
        have hx0_tri : (x₀, ξ) ∈ kernelTriangle := ⟨hξ.1, hξ.2.trans (min_le_right _ _), hx₀.2⟩
        have hdist : dist (y, ξ) (x₀, ξ) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          rw [Real.dist_eq]; exact (abs_sub_left_of_mem_uIcc hy).trans_lt hdx2
        have := hKx_d (y, ξ) hy_tri (x₀, ξ) hx0_tri hdist
        simpa [Real.dist_eq, Real.norm_eq_abs] using this.le)
      (convex_uIcc x₀ x) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    simpa [φ, show (K (x, ξ) - x * Kx (x₀, ξ)) - (K (x₀, ξ) - x₀ * Kx (x₀, ξ)) =
      K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ) by ring] using hm
  have hclose_Kf : ∀ y ∈ Icc (0 : ℝ) 1, |y - x₀| < δ₁ → ∀ ξ ∈ uIcc x₀ x, (y, ξ) ∈ kernelTriangle →
      |K (y, ξ) * f ξ - K (x₀, x₀) * f x₀| ≤ ε / 3 := fun y _ hdy ξ hξ hy_tri ↦ by
    have hξ1 : ξ ∈ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hx₀ hx hξ
    have hdξ : |ξ - x₀| < δ := (abs_sub_left_of_mem_uIcc hξ).trans_lt hdx
    have hd1 : dist (y, ξ) (x₀, x₀) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hdy (hdξ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hK_e := (hK_d (y, ξ) hy_tri (x₀, x₀) ⟨hx₀.1, le_rfl, hx₀.2⟩ hd1).le
    rw [Real.dist_eq] at hK_e
    have hf_e := (hf_d ξ hξ1 x₀ hx₀ (hdξ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
    rw [Real.dist_eq] at hf_e
    have hsplit : K (y, ξ) * f ξ - K (x₀, x₀) * f x₀ =
        (K (y, ξ) - K (x₀, x₀)) * f ξ + K (x₀, x₀) * (f ξ - f x₀) := by ring
    rw [hsplit]
    have ht1 : |(K (y, ξ) - K (x₀, x₀)) * f ξ| ≤ ε / 6 := by
      rw [abs_mul]
      calc _ ≤ (ε / (6 * Bf)) * Bf := mul_le_mul hK_e (hBf ξ hξ1) (abs_nonneg _) (by positivity)
        _ = ε / 6 := by field_simp [show (Bf : ℝ) ≠ 0 by positivity]
    have ht2 : |K (x₀, x₀) * (f ξ - f x₀)| ≤ ε / 6 := by
      rw [abs_mul]
      calc _ ≤ (max |K (x₀, x₀)| 0 + 1) * η₂ :=
            mul_le_mul (by linarith [le_max_left |K (x₀, x₀)| 0]) hf_e
              (abs_nonneg _) (by positivity)
        _ = ε / 6 := by
            dsimp [η₂]; field_simp [show (max |K (x₀, x₀)| 0 + 1 : ℝ) ≠ 0 by positivity]
    linarith [abs_add_le ((K (y, ξ) - K (x₀, x₀)) * f ξ) (K (x₀, x₀) * (f ξ - f x₀))]
  have hi_Kf : ∀ y ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, a ∈ Icc (0 : ℝ) y → b ∈ Icc (0 : ℝ) y →
      IntervalIntegrable (fun ξ ↦ K (y, ξ) * f ξ) volume a b := fun y hy a b ha hb ↦ by
    have hsub : uIcc a b ⊆ Icc (0 : ℝ) y := ordConnected_Icc.uIcc_subset ha hb
    exact ((hK.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦
      ⟨(hsub hξ).1, (hsub hξ).2, hy.2⟩).mul
      (hf.mono (hsub.trans (Icc_subset_Icc_right hy.2)))).intervalIntegrable
  have hi_Kxf : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) x₀ → b ∈ Icc (0 : ℝ) x₀ →
      IntervalIntegrable (fun ξ ↦ Kx (x₀, ξ) * f ξ) volume a b := fun a b ha hb ↦ by
    have hsub : uIcc a b ⊆ Icc (0 : ℝ) x₀ := ordConnected_Icc.uIcc_subset ha hb
    exact ((hKx.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦
      ⟨(hsub hξ).1, (hsub hξ).2, hx₀.2⟩).mul
      (hf.mono (hsub.trans (Icc_subset_Icc_right hx₀.2)))).intervalIntegrable
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  rcases le_or_gt x₀ x with hle | hlt
  · have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hi_Kf x hx 0 x₀ ⟨le_rfl, hx.1⟩ ⟨hx₀.1, hle⟩) (hi_Kf x hx x₀ x ⟨hx₀.1, hle⟩ ⟨hx.1, le_rfl⟩)
    have hsplit : (∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ) - (∫ ξ in (0 : ℝ)..x₀, K (x₀, ξ) * f ξ) -
        (x - x₀) * (K (x₀, x₀) * f x₀ + ∫ ξ in (0 : ℝ)..x₀, Kx (x₀, ξ) * f ξ) =
        (∫ ξ in x₀..x, (K (x, ξ) * f ξ - K (x₀, x₀) * f x₀)) +
        ∫ ξ in (0 : ℝ)..x₀, (K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ)) * f ξ := by
      have hi1 := hi_Kf x hx 0 x₀ ⟨le_rfl, hx.1⟩ ⟨hx₀.1, hle⟩
      have hi2 := hi_Kf x₀ hx₀ 0 x₀ ⟨le_rfl, hx₀.1⟩ ⟨hx₀.1, le_rfl⟩
      have hi3 := hi_Kxf 0 x₀ ⟨le_rfl, hx₀.1⟩ ⟨hx₀.1, le_rfl⟩
      have hi4 := hi_Kf x hx x₀ x ⟨hx₀.1, hle⟩ ⟨hx.1, le_rfl⟩
      rw [← hadj, intervalIntegral.integral_sub hi4 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have hcomb : (∫ ξ in (0 : ℝ)..x₀, K (x, ξ) * f ξ) - (∫ ξ in (0 : ℝ)..x₀, K (x₀, ξ) * f ξ) -
          (x - x₀) * ∫ ξ in (0 : ℝ)..x₀, Kx (x₀, ξ) * f ξ =
          ∫ ξ in (0 : ℝ)..x₀, (K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ)) * f ξ := by
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul _)]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      linarith
    rw [hsplit]
    have ht1 : |∫ ξ in x₀..x, (K (x, ξ) * f ξ - K (x₀, x₀) * f x₀)| ≤ (ε / 3) * |x - x₀| := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3) fun ξ hξ ↦ by
        rw [uIoc_of_le hle] at hξ
        rw [Real.norm_eq_abs]
        exact hclose_Kf x hx hdx1 ξ (by rw [uIcc_of_le hle]; exact ⟨hξ.1.le, hξ.2⟩)
          ⟨hx₀.1.trans hξ.1.le, hξ.2, hx.2⟩
      simpa [Real.norm_eq_abs, mul_comm] using hn
    have ht2 : |∫ ξ in (0 : ℝ)..x₀, (K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ)) * f ξ| ≤
        (ε / 3) * |x - x₀| := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := (ε / 3) * |x - x₀|)
        fun ξ hξ ↦ by
          rw [uIoc_of_le hx₀.1] at hξ
          rw [Real.norm_eq_abs, abs_mul]
          calc _ ≤ (η₁ * |x - x₀|) * Bf :=
                mul_le_mul (hmvt ξ ⟨hξ.1.le, le_min (hξ.2.trans hle) hξ.2⟩)
                  (hBf ξ ⟨hξ.1.le, hξ.2.trans hx₀.2⟩) (abs_nonneg _) (by positivity)
            _ = (ε / 3) * |x - x₀| := by dsimp [η₁]; field_simp [show (Bf : ℝ) ≠ 0 by positivity]
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx₀.1] at hn
      exact hn.trans (mul_le_of_le_one_right (by positivity) hx₀.2)
    calc |(_ + _)| ≤ _ + _ := abs_add_le _ _
      _ ≤ (ε / 3) * |x - x₀| + (ε / 3) * |x - x₀| := add_le_add ht1 ht2
      _ ≤ ε * |x - x₀| := by nlinarith [abs_nonneg (x - x₀)]
  · have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hi_Kf x₀ hx₀ 0 x ⟨le_rfl, hx₀.1⟩ ⟨hx.1, hlt.le⟩)
      (hi_Kf x₀ hx₀ x x₀ ⟨hx.1, hlt.le⟩ ⟨hx₀.1, le_rfl⟩)
    have hadjK := intervalIntegral.integral_add_adjacent_intervals
      (hi_Kxf 0 x ⟨le_rfl, hx₀.1⟩ ⟨hx.1, hlt.le⟩) (hi_Kxf x x₀ ⟨hx.1, hlt.le⟩ ⟨hx₀.1, le_rfl⟩)
    have hsplit : (∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ) - (∫ ξ in (0 : ℝ)..x₀, K (x₀, ξ) * f ξ) -
        (x - x₀) * (K (x₀, x₀) * f x₀ + ∫ ξ in (0 : ℝ)..x₀, Kx (x₀, ξ) * f ξ) =
        (-(∫ ξ in x..x₀, (K (x₀, ξ) * f ξ - K (x₀, x₀) * f x₀)) +
          ∫ ξ in (0 : ℝ)..x, (K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ)) * f ξ) -
        (x - x₀) * ∫ ξ in x..x₀, Kx (x₀, ξ) * f ξ := by
      have hi1 := hi_Kf x hx 0 x ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
      have hi2 := hi_Kf x₀ hx₀ 0 x ⟨le_rfl, hx₀.1⟩ ⟨hx.1, hlt.le⟩
      have hi3 := hi_Kxf 0 x ⟨le_rfl, hx₀.1⟩ ⟨hx.1, hlt.le⟩
      have hi4 := hi_Kf x₀ hx₀ x x₀ ⟨hx.1, hlt.le⟩ ⟨hx₀.1, le_rfl⟩
      rw [← hadj, ← hadjK, intervalIntegral.integral_sub hi4 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have hcomb : (∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ) - (∫ ξ in (0 : ℝ)..x, K (x₀, ξ) * f ξ) -
          (x - x₀) * ∫ ξ in (0 : ℝ)..x, Kx (x₀, ξ) * f ξ =
          ∫ ξ in (0 : ℝ)..x, (K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ)) * f ξ := by
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul _)]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      linarith
    rw [hsplit]
    have ht1 : |-(∫ ξ in x..x₀, (K (x₀, ξ) * f ξ - K (x₀, x₀) * f x₀))| ≤ (ε / 3) * |x - x₀| := by
      rw [abs_neg]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3) fun ξ hξ ↦ by
        rw [uIoc_of_le hlt.le] at hξ
        rw [Real.norm_eq_abs]
        exact hclose_Kf x₀ hx₀ (by simpa using hδ₁) ξ
          (by rw [uIcc_of_ge hlt.le]; exact ⟨hξ.1.le, hξ.2⟩) ⟨hx.1.trans hξ.1.le, hξ.2, hx₀.2⟩
      rw [Real.norm_eq_abs, abs_sub_comm] at hn
      linarith
    have ht2 : |∫ ξ in (0 : ℝ)..x, (K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ)) * f ξ| ≤
        (ε / 3) * |x - x₀| := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := (ε / 3) * |x - x₀|)
        fun ξ hξ ↦ by
          rw [uIoc_of_le hx.1] at hξ
          rw [Real.norm_eq_abs, abs_mul]
          calc _ ≤ (η₁ * |x - x₀|) * Bf :=
                mul_le_mul (hmvt ξ ⟨hξ.1.le, le_min hξ.2 (hξ.2.trans hlt.le)⟩)
                  (hBf ξ ⟨hξ.1.le, hξ.2.trans hx.2⟩) (abs_nonneg _) (by positivity)
            _ = (ε / 3) * |x - x₀| := by dsimp [η₁]; field_simp [show (Bf : ℝ) ≠ 0 by positivity]
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hn
      exact hn.trans (mul_le_of_le_one_right (by positivity) hx.2)
    have ht3 : |(x - x₀) * ∫ ξ in x..x₀, Kx (x₀, ξ) * f ξ| ≤ (ε / 3) * |x - x₀| := by
      rw [abs_mul]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := BKx * Bf) fun ξ hξ ↦ by
        rw [uIoc_of_le hlt.le] at hξ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBKx (x₀, ξ) ⟨hx.1.trans hξ.1.le, hξ.2, hx₀.2⟩)
          (hBf ξ ⟨hx.1.trans hξ.1.le, hξ.2.trans hx₀.2⟩) (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_sub_comm] at hn
      calc |x - x₀| * |∫ ξ in x..x₀, Kx (x₀, ξ) * f ξ|
          ≤ |x - x₀| * (BKx * Bf * |x - x₀|) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
        _ ≤ |x - x₀| * (BKx * Bf * (ε / (3 * (BKx * Bf)))) := by gcongr
        _ = (ε / 3) * |x - x₀| := by
            field_simp [show (BKx : ℝ) ≠ 0 by positivity, show (Bf : ℝ) ≠ 0 by positivity]
    have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c ↦
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [htri (-(∫ ξ in x..x₀, (K (x₀, ξ) * f ξ - K (x₀, x₀) * f x₀)))
      (∫ ξ in (0 : ℝ)..x, (K (x, ξ) - K (x₀, ξ) - (x - x₀) * Kx (x₀, ξ)) * f ξ)
      ((x - x₀) * ∫ ξ in x..x₀, Kx (x₀, ξ) * f ξ)]

private lemma hasDerivWithinAt_strip_volterra_t {K Kt : ℝ × ℝ → ℝ → ℝ} {f fx ft : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ K q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)))
    (hKt : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Kt q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)))
    (hKd : ∀ p ∈ kernelTriangle, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ K p τ) (Kt p t) (Ici (0 : ℝ)) t)
    (hf : IsC1OnStrip f fx ft) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ ∫ ξ in (0 : ℝ)..x, K (x, ξ) τ * f ξ τ)
      (∫ ξ in (0 : ℝ)..x, (Kt (x, ξ) t * f ξ t + K (x, ξ) t * ft ξ t)) (Ici (0 : ℝ)) t := by
  rcases (isC1OnStrip_iff _ _ _).mp hf with ⟨hf0, _, hft0, _⟩
  have hsub_t : Icc (0 : ℝ) (t + 1) ⊆ Ici (0 : ℝ) := fun _ h ↦ h.1
  have hsub_rect : Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) (t + 1) ⊆ spaceTimeStrip :=
    Set.prod_mono (Icc_subset_Icc_right hx.2) hsub_t
  have hmap_tri : MapsTo (fun p : ℝ × ℝ ↦ ((x, p.1), p.2))
      (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) (t + 1)) (kernelTriangle ×ˢ Ici (0 : ℝ)) :=
    fun p hp ↦ ⟨⟨hp.1.1, hp.1.2, hx.2⟩, hp.2.1⟩
  have hK_rect : ContinuousOn (fun p : ℝ × ℝ ↦ K (x, p.1) p.2)
      (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) (t + 1)) :=
    hK.comp ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd) hmap_tri
  have hKt_rect : ContinuousOn (fun p : ℝ × ℝ ↦ Kt (x, p.1) p.2)
      (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) (t + 1)) :=
    hKt.comp ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd) hmap_tri
  have hF : ContinuousOn (Function.uncurry fun ξ τ ↦ K (x, ξ) τ * f ξ τ)
      (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) (t + 1)) := hK_rect.mul (hf0.mono hsub_rect)
  have hFt : ContinuousOn (Function.uncurry fun ξ τ ↦ Kt (x, ξ) τ * f ξ τ + K (x, ξ) τ * ft ξ τ)
      (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) (t + 1)) :=
    (hKt_rect.mul (hf0.mono hsub_rect)).add (hK_rect.mul (hft0.mono hsub_rect))
  have hd : ∀ ξ ∈ Icc (0 : ℝ) x, ∀ s ∈ Icc (0 : ℝ) (t + 1),
      HasDerivWithinAt (fun τ ↦ K (x, ξ) τ * f ξ τ) (Kt (x, ξ) s * f ξ s + K (x, ξ) s * ft ξ s)
        (Icc (0 : ℝ) (t + 1)) s := fun ξ hξ s hs ↦
    ((hKd (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩ s hs.1).mono hsub_t).mul
      ((hf.hasDerivWithinAt_t ⟨hξ.1, hξ.2.trans hx.2⟩ hs.1).mono hsub_t)
  have hrect_d := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF hFt hd
    ⟨le_rfl, hx.1⟩ ⟨ht, by linarith⟩
    (Eventually.of_forall fun _ ↦ ⟨hx.1, le_rfl⟩) (hasDerivWithinAt_const t _ x)
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
  refine (hrect_d.mono_of_mem_nhdsWithin hmem).congr_deriv ?_
  simp only [mul_zero, zero_add]

private lemma continuousOn_strip_volterra {K : ℝ × ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ K q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)))
    (hf : ContinuousOn (Function.uncurry f) spaceTimeStrip) :
    ContinuousOn (Function.uncurry fun x t ↦ ∫ ξ in (0 : ℝ)..x, K (x, ξ) t * f ξ t)
      spaceTimeStrip := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
  dsimp only at hx₀ ht₀
  have hT : 0 ≤ t₀ + 1 := by linarith [mem_Ici.mp ht₀]
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) (t₀ + 1) := ⟨ht₀, le_of_lt (lt_add_one t₀)⟩
  let clampTri' : ℝ × ℝ → ℝ × ℝ := fun p ↦ (clampUnit p.1, max 0 (min (clampUnit p.1) p.2))
  have hc_tri : Continuous clampTri' := by
    unfold clampTri'
    exact (continuous_clampUnit.comp continuous_fst).prodMk
      (continuous_const.max ((continuous_clampUnit.comp continuous_fst).min continuous_snd))
  have hmem_tri : ∀ p : ℝ × ℝ, clampTri' p ∈ kernelTriangle := fun p ↦ by
    simp only [clampTri', BacksteppingKernel.mem_backsteppingTriangle]
    have hx := clampUnit_mem p.1
    exact ⟨le_max_left _ _, max_le hx.1 (min_le_left _ _), hx.2⟩
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun q ξ ↦
    K (clampTri' (q.1, ξ)) (clampIcc 0 (t₀ + 1) q.2) *
      f (clampUnit ξ) (clampIcc 0 (t₀ + 1) q.2)
  have hΦ : Continuous Φ.uncurry := by
    have hKc : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        K (clampTri' (p.1.1, p.2)) (clampIcc 0 (t₀ + 1) p.1.2)) :=
      hK.comp_continuous
        ((hc_tri.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          ((continuous_clampIcc 0 (t₀ + 1)).comp (continuous_snd.comp continuous_fst)))
        fun p ↦ ⟨hmem_tri _, (clampIcc_mem hT _).1⟩
    have hfc : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        f (clampUnit p.2) (clampIcc 0 (t₀ + 1) p.1.2)) :=
      hf.comp_continuous
        ((continuous_clampUnit.comp continuous_snd).prodMk
          ((continuous_clampIcc 0 (t₀ + 1)).comp (continuous_snd.comp continuous_fst)))
        fun p ↦ ⟨clampUnit_mem _, (clampIcc_mem hT _).1⟩
    exact hKc.mul hfc
  have hc_int : Continuous (fun q : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..q.1, Φ q ξ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := (0 : ℝ)) (μ := volume) hΦ continuous_fst
  have hmem_nhds : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t₀ + 1)) ∈ 𝓝[spaceTimeStrip] (x₀, t₀) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨univ ×ˢ Iio (t₀ + 1), (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, lt_add_one t₀⟩,
        fun q ⟨h1, h2⟩ ↦ ⟨h2.1, h2.2, h1.2.le⟩⟩
  refine (hc_int.continuousAt.continuousWithinAt (s := spaceTimeStrip)).congr_of_eventuallyEq
    (Filter.eventually_of_mem hmem_nhds fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hx.1] at hξ
    simp only [Φ, clampTri', clampUnit_of_mem hx, min_eq_right hξ.2, max_eq_right hξ.1,
      clampUnit_of_mem ⟨hξ.1, hξ.2.trans hx.2⟩, clampIcc_of_mem ht]
  · refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hx₀.1] at hξ
    simp only [Φ, clampTri', clampUnit_of_mem hx₀, min_eq_right hξ.2, max_eq_right hξ.1,
      clampUnit_of_mem ⟨hξ.1, hξ.2.trans hx₀.2⟩, clampIcc_of_mem ht₀_mem]

private lemma isC1OnStrip_of_partial_derivs {F Fx Ft : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) spaceTimeStrip)
    (hFx : ContinuousOn (Function.uncurry Fx) spaceTimeStrip)
    (hFt : ContinuousOn (Function.uncurry Ft) spaceTimeStrip)
    (hdx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun y ↦ F y t) (Fx x t) (Icc (0 : ℝ) 1) x)
    (hdt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ F x s) (Ft x t) (Ici (0 : ℝ)) t) :
    IsC1OnStrip F Fx Ft := by
  refine (isC1OnStrip_iff _ _ _).mpr ⟨hF, hFx, hFt, fun x₀ hx₀ t₀ ht₀ ↦ ?_⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hFxc⟩ := Metric.continuousOn_iff.mp hFx (x₀, t₀) ⟨hx₀, ht₀⟩ (ε / 2) (half_pos hε)
  have hFtd := Asymptotics.isLittleO_iff.mp
    (hasDerivWithinAt_iff_isLittleO.mp (hdt x₀ hx₀ t₀ ht₀)) (half_pos hε)
  obtain ⟨u₂, hu₂, hFtd'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hFtd
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hu₂
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Metric.ball (x₀, t₀) (min δ₁ δ₂), Metric.ball_mem_nhds _ (lt_min hδ₁ hδ₂),
      fun ⟨x, t⟩ ⟨hball, ⟨hx, ht⟩⟩ ↦ ?_⟩
  change ‖Function.uncurry F (x, t) - Function.uncurry F (x₀, t₀) -
      (Fx x₀ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft x₀ t₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((x, t) - (x₀, t₀))‖ ≤ ε * ‖(x, t) - (x₀, t₀)‖
  have hd : dist (x, t) (x₀, t₀) < min δ₁ δ₂ := Metric.mem_ball.mp hball
  have hd1 : dist (x, t) (x₀, t₀) < δ₁ := hd.trans_le (min_le_left _ _)
  have hd2 : dist (x, t) (x₀, t₀) < δ₂ := hd.trans_le (min_le_right _ _)
  have hpt_t : |F x₀ t - F x₀ t₀ - (t - t₀) * Ft x₀ t₀| ≤ (ε / 2) * |t - t₀| := by
    have hmem : t ∈ u₂ ∩ Ici (0 : ℝ) :=
      ⟨hball₂ (Metric.mem_ball.mpr ((le_max_right _ _).trans_lt
        (by rwa [Prod.dist_eq] at hd2))), ht⟩
    simpa [Real.norm_eq_abs, smul_eq_mul] using hFtd' hmem
  have hpt_x : |F x t - F x₀ t - (x - x₀) * Fx x₀ t₀| ≤ (ε / 2) * |x - x₀| := by
    let g : ℝ → ℝ := fun y ↦ F y t - y * Fx x₀ t₀
    have hsub : uIcc x₀ x ⊆ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hx₀ hx
    have hg : ∀ y ∈ uIcc x₀ x, HasDerivWithinAt g (Fx y t - Fx x₀ t₀) (uIcc x₀ x) y :=
      fun y hy ↦ (((hdx y (hsub hy) t ht).mono hsub).sub
        ((hasDerivAt_id y).mul_const (Fx x₀ t₀)).hasDerivWithinAt).congr_deriv (by ring)
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg
      (fun y hy ↦ by
        have hdist : dist (y, t) (x₀, t₀) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd1 ⊢
          exact ⟨(abs_sub_left_of_mem_uIcc hy).trans_lt hd1.1, hd1.2⟩
        have := hFxc (y, t) ⟨hsub hy, ht⟩ hdist
        simpa [Real.dist_eq, Real.norm_eq_abs] using this.le)
      (convex_uIcc x₀ x) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    simpa [g, show (F x t - x * Fx x₀ t₀) - (F x₀ t - x₀ * Fx x₀ t₀) =
      F x t - F x₀ t - (x - x₀) * Fx x₀ t₀ by ring] using hm
  rw [Real.norm_eq_abs]
  have hsplit : Function.uncurry F (x, t) - Function.uncurry F (x₀, t₀) -
      (Fx x₀ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft x₀ t₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((x, t) - (x₀, t₀)) =
      (F x t - F x₀ t - (x - x₀) * Fx x₀ t₀) + (F x₀ t - F x₀ t₀ - (t - t₀) * Ft x₀ t₀) := by
    simp [Function.uncurry]; ring
  rw [hsplit]
  have hn1 : |x - x₀| ≤ ‖(x, t) - (x₀, t₀)‖ := by
    simp [Real.norm_eq_abs]
  have hn2 : |t - t₀| ≤ ‖(x, t) - (x₀, t₀)‖ := by
    simp [Real.norm_eq_abs]
  calc |(_ + _)| ≤ _ + _ := abs_add_le _ _
    _ ≤ (ε / 2) * |x - x₀| + (ε / 2) * |t - t₀| := add_le_add hpt_x hpt_t
    _ ≤ (ε / 2) * ‖(x, t) - (x₀, t₀)‖ + (ε / 2) * ‖(x, t) - (x₀, t₀)‖ := by gcongr
    _ = ε * ‖(x, t) - (x₀, t₀)‖ := by ring

/-- Unified `C¹` regularity and backstepping PDE identity for
`z(x, t) = T[u, v](x, t) = v(x, t) - ∫₀ˣ K^u(x, ξ, t) u(ξ, t) dξ - ∫₀ˣ K^v(x, ξ, t) v(ξ, t) dξ`.
Instantiates to both the adaptive target system `(w, z)` (`IFAC_TrafficFlow.tex`, eqs. (51)–(54))
and the static backstepping target system `(α, β)` (eqs. (60)–(63)). -/
theorem backsteppingT_c1_pde {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {u ux ut v vx vt c0 c0x c0t fu fv : ℝ → ℝ → ℝ}
    (hu : IsC1OnStrip u ux ut) (hv : IsC1OnStrip v vx vt) (hc0 : IsC1OnStrip c0 c0x c0t)
    (hfu : ContinuousOn (Function.uncurry fu) spaceTimeStrip)
    (hfv : ContinuousOn (Function.uncurry fv) spaceTimeStrip)
    (hpde_u : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), ut x t = -(lam * ux x t) + fu x t)
    (hpde_v : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      vt x t = mu * vx x t + c0 x t * u x t + fv x t)
    (hbc0 : ∀ t ∈ Ici (0 : ℝ), u 0 t = r * v 0 t) :
    let Ku := fun p t ↦ kernelKu lam mu r (fun s ↦ c0 s t) p
    let Kv := fun p t ↦ kernelKv lam mu r (fun s ↦ c0 s t) p
    let Ku_t := kernelKu_t lam mu r c0 c0t
    let Kv_t := kernelKv_t lam mu r c0 c0t
    let z := fun x t ↦ backsteppingT (fun p ↦ Ku p t) (fun p ↦ Kv p t) (fun ξ ↦ u ξ t)
      (fun ξ ↦ v ξ t) x
    let zt := fun x t ↦ vt x t -
      (∫ ξ in (0 : ℝ)..x, (Ku_t (x, ξ) t * u ξ t + Ku (x, ξ) t * ut ξ t)) -
      ∫ ξ in (0 : ℝ)..x, (Kv_t (x, ξ) t * v ξ t + Kv (x, ξ) t * vt ξ t)
    let zx := fun x t ↦ (1 / mu) * (zt x t +
      (∫ ξ in (0 : ℝ)..x, Ku_t (x, ξ) t * u ξ t) +
      (∫ ξ in (0 : ℝ)..x, Kv_t (x, ξ) t * v ξ t) -
      backsteppingT (fun p ↦ Ku p t) (fun p ↦ Kv p t) (fun ξ ↦ fu ξ t) (fun ξ ↦ fv ξ t) x)
    IsC1OnStrip z zx zt ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      zt x t = mu * zx x t -
        (∫ ξ in (0 : ℝ)..x, Ku_t (x, ξ) t * u ξ t) -
        (∫ ξ in (0 : ℝ)..x, Kv_t (x, ξ) t * v ξ t) +
        backsteppingT (fun p ↦ Ku p t) (fun p ↦ Kv p t) (fun ξ ↦ fu ξ t) (fun ξ ↦ fv ξ t) x) ∧
    (∀ t ∈ Ici (0 : ℝ), u 0 t = r * z 0 t) := by
  intro Ku Kv Ku_t Kv_t z zt zx
  rcases (isC1OnStrip_iff _ _ _).mp hu with ⟨hu0, hux0, hut0, _⟩
  rcases (isC1OnStrip_iff _ _ _).mp hv with ⟨hv0, hvx0, hvt0, _⟩
  rcases (isC1OnStrip_iff _ _ _).mp hc0 with ⟨hc0_c, hc0x_c, hc0t_c, _⟩
  have hK_strip_cont : ∀ (F : (ℝ → ℝ) → ℝ × ℝ → ℝ),
      (∀ c : ℝ → ℝ, ContinuousOn c (Icc 0 1) → ContinuousOn (F c) kernelTriangle) →
      (∀ cBar : ℝ, ∀ c₁ c₂ : ℝ → ℝ, ContinuousOn c₁ (Icc 0 1) → ContinuousOn c₂ (Icc 0 1) →
        (∀ x ∈ Icc (0 : ℝ) 1, |c₁ x| ≤ cBar) → (∀ x ∈ Icc (0 : ℝ) 1, |c₂ x| ≤ cBar) →
        ∀ δ : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, |c₁ x - c₂ x| ≤ δ) →
        ∀ p ∈ kernelTriangle, |F c₁ p - F c₂ p| ≤ kernelLipConst lam mu r cBar * δ) →
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F (fun s ↦ c0 s q.2) q.1)
        (kernelTriangle ×ˢ Ici (0 : ℝ)) := fun F hF_c hF_lip ↦ by
    rintro ⟨p₀, t₀⟩ ⟨hp₀, ht₀⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t₀ + 1) ⊆ spaceTimeStrip :=
      Set.prod_mono Subset.rfl (fun _ h ↦ h.1)
    obtain ⟨Bc₀, hBc₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hc0_c.mono hsub)
    set cBar := max Bc₀ 0 + 1
    set L := kernelLipConst lam mu r cBar
    have hL : 0 < L := kernelLipConst_pos hlam hmu r cBar
    have hc_t0 : ContinuousOn (fun s ↦ c0 s t₀) (Icc 0 1) :=
      hc0_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht₀⟩
    obtain ⟨δ₁, hδ₁, hp_cont⟩ :=
      Metric.continuousOn_iff.mp (hF_c _ hc_t0) p₀ hp₀ (ε / 2) (half_pos hε)
    have huc :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hc0_c.mono hsub)
    obtain ⟨δ₂, hδ₂, hc_uc⟩ :=
      Metric.uniformContinuousOn_iff.mp huc ((ε / 2) / (L + 1)) (by positivity)
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun ⟨p, t⟩ ⟨hp, ht⟩ hd ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have hdp : dist p p₀ < δ₁ := hd.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdt2 : dist t t₀ < δ₂ := hd.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hdt1 : |t - t₀| < 1 := by
      simpa [Real.dist_eq] using hd.2.trans_le (min_le_right _ _)
    have ht_le : t ≤ t₀ + 1 := by linarith [abs_lt.mp hdt1]
    have hc_t : ContinuousOn (fun s ↦ c0 s t) (Icc 0 1) :=
      hc0_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
    have hbd_t : ∀ s ∈ Icc (0 : ℝ) 1, |c0 s t| ≤ cBar := fun s hs ↦
      (Real.norm_eq_abs _ ▸ hBc₀ (s, t) ⟨hs, ht, ht_le⟩).trans
        (by dsimp [cBar]; linarith [le_max_left Bc₀ 0])
    have hbd_0 : ∀ s ∈ Icc (0 : ℝ) 1, |c0 s t₀| ≤ cBar := fun s hs ↦
      (Real.norm_eq_abs _ ▸ hBc₀ (s, t₀) ⟨hs, ht₀, by linarith⟩).trans
        (by dsimp [cBar]; linarith [le_max_left Bc₀ 0])
    have hdiff : ∀ s ∈ Icc (0 : ℝ) 1, |c0 s t - c0 s t₀| ≤ (ε / 2) / (L + 1) := fun s hs ↦ by
      have hd_st : dist (s, t) (s, t₀) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdt2
      have := hc_uc (s, t) ⟨hs, ht, ht_le⟩ (s, t₀) ⟨hs, ht₀, by linarith⟩ hd_st
      simpa [Real.dist_eq] using this.le
    have hlip := hF_lip cBar _ _ hc_t hc_t0 hbd_t hbd_0 _ hdiff p hp
    have h1 : |F (fun s ↦ c0 s t) p - F (fun s ↦ c0 s t₀) p| < ε / 2 :=
      hlip.trans_lt (by
        have hpos : 0 < L + 1 := by positivity
        calc L * ((ε / 2) / (L + 1)) < (L + 1) * ((ε / 2) / (L + 1)) := by gcongr; linarith
          _ = ε / 2 := by field_simp [hpos.ne'])
    have h2 : |F (fun s ↦ c0 s t₀) p - F (fun s ↦ c0 s t₀) p₀| < ε / 2 := by
      simpa [Real.dist_eq] using hp_cont p hp hdp
    rw [Real.dist_eq]
    exact (abs_sub_le _ (F (fun s ↦ c0 s t₀) p) _).trans_lt (by linarith)
  have hKu_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Ku q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)) :=
    hK_strip_cont (kernelKu lam mu r) (fun _ hc ↦ continuousOn_kernelKu hlam hmu r hc)
      (fun _ _ _ h1 h2 b1 b2 _ hd _ hp ↦ kernelKu_sub_le (r := r) hlam hmu h1 h2 b1 b2 hd hp)
  have hKv_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Kv q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)) :=
    hK_strip_cont (kernelKv lam mu r) (fun _ hc ↦ continuousOn_kernelKv hlam hmu r hc)
      (fun _ _ _ h1 h2 b1 b2 _ hd _ hp ↦ kernelKv_sub_le (r := r) hlam hmu h1 h2 b1 b2 hd hp)
  have hKut_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Ku_t q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)) :=
    continuousOn_kernelKu_t hlam hmu hc0_c hc0t_c
  have hKvt_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Kv_t q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)) :=
    continuousOn_kernelKv_t hlam hmu hc0_c hc0t_c
  have hz_c : ContinuousOn (Function.uncurry z) spaceTimeStrip :=
    ((hv0.sub (continuousOn_strip_volterra hKu_c hu0)).sub
      (continuousOn_strip_volterra hKv_c hv0)).congr fun ⟨x, t⟩ _ ↦ by
        simp only [Function.uncurry, Pi.sub_apply, z, backsteppingT_def]
  have hzt_c : ContinuousOn (Function.uncurry zt) spaceTimeStrip := by
    have h1 := continuousOn_strip_volterra hKut_c hu0
    have h2 := continuousOn_strip_volterra hKu_c hut0
    have h3 := continuousOn_strip_volterra hKvt_c hv0
    have h4 := continuousOn_strip_volterra hKv_c hvt0
    refine ((hvt0.sub (h1.add h2)).sub (h3.add h4)).congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    have hi_pair : ∀ (K1 K2 : ℝ × ℝ → ℝ → ℝ) (f1 f2 : ℝ → ℝ → ℝ),
        ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ K1 q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ K2 q.1 q.2) (kernelTriangle ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry f1) spaceTimeStrip →
        ContinuousOn (Function.uncurry f2) spaceTimeStrip →
        (∫ ξ in (0 : ℝ)..x, K1 (x, ξ) t * f1 ξ t) + (∫ ξ in (0 : ℝ)..x, K2 (x, ξ) t * f2 ξ t) =
          ∫ ξ in (0 : ℝ)..x, (K1 (x, ξ) t * f1 ξ t + K2 (x, ξ) t * f2 ξ t) :=
      fun K1 K2 f1 f2 hK1 hK2 hf1 hf2 ↦ (intervalIntegral.integral_add
        (((hK1.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
          fun ξ (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨⟨hξ.1, hξ.2, hx.2⟩, ht⟩).mul
          (hf1.comp (continuousOn_id.prodMk continuousOn_const)
            fun ξ (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨⟨hξ.1, hξ.2.trans hx.2⟩, ht⟩))
          |>.intervalIntegrable_of_Icc hx.1)
        (((hK2.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
          fun ξ (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨⟨hξ.1, hξ.2, hx.2⟩, ht⟩).mul
          (hf2.comp (continuousOn_id.prodMk continuousOn_const)
            fun ξ (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨⟨hξ.1, hξ.2.trans hx.2⟩, ht⟩))
          |>.intervalIntegrable_of_Icc hx.1)).symm
    dsimp only [Function.uncurry, Pi.sub_apply, Pi.add_apply, zt]
    rw [hi_pair Ku_t Ku u ut hKut_c hKu_c hu0 hut0, hi_pair Kv_t Kv v vt hKvt_c hKv_c hv0 hvt0]
  have hTff_c : ContinuousOn (Function.uncurry fun x t ↦
      backsteppingT (fun p ↦ Ku p t) (fun p ↦ Kv p t) (fun ξ ↦ fu ξ t) (fun ξ ↦ fv ξ t) x)
      spaceTimeStrip :=
    ((hfv.sub (continuousOn_strip_volterra hKu_c hfu)).sub
      (continuousOn_strip_volterra hKv_c hfv)).congr fun ⟨x, t⟩ _ ↦ by
        simp only [Function.uncurry, Pi.sub_apply, backsteppingT_def]
  have hzx_c : ContinuousOn (Function.uncurry zx) spaceTimeStrip :=
    continuousOn_const.mul (((hzt_c.add (continuousOn_strip_volterra hKut_c hu0)).add
      (continuousOn_strip_volterra hKvt_c hv0)).sub hTff_c)
  have hdt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ z x s) (zt x t) (Ici (0 : ℝ)) t := fun x hx t ht ↦ by
    have hdv := hv.hasDerivWithinAt_t hx ht
    have hd1 := hasDerivWithinAt_strip_volterra_t hKu_c hKut_c
      (fun p hp s hs ↦ hasDerivWithinAt_kernelKu_t hlam hmu hc0 hp hs) hu hx ht
    have hd2 := hasDerivWithinAt_strip_volterra_t hKv_c hKvt_c
      (fun p hp s hs ↦ hasDerivWithinAt_kernelKv_t hlam hmu hc0 hp hs) hv hx ht
    exact ((hdv.sub hd1).sub hd2).congr (fun s _ ↦ by simp only [z, backsteppingT_def]; rfl)
      (by simp only [z, backsteppingT_def]; rfl)
  have hdx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun y ↦ z y t) (zx x t) (Icc (0 : ℝ) 1) x := fun x hx t ht ↦ by
    have hc_t : ContinuousOn (fun s ↦ c0 s t) (Icc 0 1) :=
      hc0_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
    have hcx_t : ContinuousOn (fun s ↦ c0x s t) (Icc 0 1) :=
      hc0x_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
    have hkpde := isKernelPDESol_kernelKu_kernelKv (r := r) hlam hmu hc_t hcx_t
      (fun s hs ↦ hc0.hasDerivWithinAt_x ht hs)
    rw [isKernelPDESol_iff] at hkpde
    rcases hkpde with ⟨Ku_x, Ku_xi, Kv_x, Kv_xi, hKu_ct, hKv_ct, hKux_ct, hKuxi_ct, hKvx_ct,
      hKvxi_ct, hKu_fd, hKv_fd, hKu_pde, hKv_pde, hKu_diag, hKv_bc0⟩
    have hu_t : ContinuousOn (fun ξ ↦ u ξ t) (Icc 0 1) :=
      hu0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
    have hv_t : ContinuousOn (fun ξ ↦ v ξ t) (Icc 0 1) :=
      hv0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
    have hux_t : ContinuousOn (fun ξ ↦ ux ξ t) (Icc 0 1) :=
      hux0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
    have hvx_t : ContinuousOn (fun ξ ↦ vx ξ t) (Icc 0 1) :=
      hvx0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
    have hKu_dx : ∀ p ∈ kernelTriangle,
        HasDerivWithinAt (fun y ↦ Ku (y, p.2) t) (Ku_x p) (Icc p.2 1) p.1 := fun p hp ↦ by
      let γ : ℝ → ℝ × ℝ := fun y ↦ (y, p.2)
      have hγ : HasDerivWithinAt γ (1, 0) (Icc p.2 1) p.1 :=
        HasDerivWithinAt.prodMk (hasDerivWithinAt_id p.1 (Icc p.2 1))
          (hasDerivWithinAt_const p.1 (Icc p.2 1) p.2)
      have hm : MapsTo γ (Icc p.2 1) kernelTriangle := fun y hy ↦ ⟨hp.1, hy.1, hy.2⟩
      simpa only [γ, Function.comp_def, Ku, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero] using
        (hKu_fd p hp).comp_hasDerivWithinAt p.1 hγ hm
    have hKv_dx : ∀ p ∈ kernelTriangle,
        HasDerivWithinAt (fun y ↦ Kv (y, p.2) t) (Kv_x p) (Icc p.2 1) p.1 := fun p hp ↦ by
      let γ : ℝ → ℝ × ℝ := fun y ↦ (y, p.2)
      have hγ : HasDerivWithinAt γ (1, 0) (Icc p.2 1) p.1 :=
        HasDerivWithinAt.prodMk (hasDerivWithinAt_id p.1 (Icc p.2 1))
          (hasDerivWithinAt_const p.1 (Icc p.2 1) p.2)
      have hm : MapsTo γ (Icc p.2 1) kernelTriangle := fun y hy ↦ ⟨hp.1, hy.1, hy.2⟩
      simpa only [γ, Function.comp_def, Kv, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero] using
        (hKv_fd p hp).comp_hasDerivWithinAt p.1 hγ hm
    have hdz : HasDerivWithinAt (fun y ↦ z y t)
        ((vx x t - (Ku (x, x) t * u x t + ∫ ξ in (0 : ℝ)..x, Ku_x (x, ξ) * u ξ t)) -
          (Kv (x, x) t * v x t + ∫ ξ in (0 : ℝ)..x, Kv_x (x, ξ) * v ξ t)) (Icc (0 : ℝ) 1) x :=
      (((hv.hasDerivWithinAt_x ht hx).sub
        (hasDerivWithinAt_volterra_triangle hKu_ct hKux_ct hKu_dx hu_t hx)).sub
        (hasDerivWithinAt_volterra_triangle hKv_ct hKvx_ct hKv_dx hv_t hx)).congr
        (fun y _ ↦ backsteppingT_def ..) (backsteppingT_def ..)
    refine hdz.congr_deriv ?_
    have hKu_dxi : ∀ ξ ∈ Icc (0 : ℝ) x,
        HasDerivWithinAt (fun s ↦ Ku (x, s) t) (Ku_xi (x, ξ)) (Icc (0 : ℝ) x) ξ := fun ξ hξ ↦ by
      let γ : ℝ → ℝ × ℝ := fun s ↦ (x, s)
      have hγ : HasDerivWithinAt γ (0, 1) (Icc (0 : ℝ) x) ξ :=
        HasDerivWithinAt.prodMk (hasDerivWithinAt_const ξ (Icc 0 x) x)
          (hasDerivWithinAt_id ξ (Icc 0 x))
      have hm : MapsTo γ (Icc 0 x) kernelTriangle := fun s hs ↦ ⟨hs.1, hs.2, hx.2⟩
      simpa only [γ, Function.comp_def, Ku, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add] using
        (hKu_fd (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩).comp_hasDerivWithinAt ξ hγ hm
    have hKv_dxi : ∀ ξ ∈ Icc (0 : ℝ) x,
        HasDerivWithinAt (fun s ↦ Kv (x, s) t) (Kv_xi (x, ξ)) (Icc (0 : ℝ) x) ξ := fun ξ hξ ↦ by
      let γ : ℝ → ℝ × ℝ := fun s ↦ (x, s)
      have hγ : HasDerivWithinAt γ (0, 1) (Icc (0 : ℝ) x) ξ :=
        HasDerivWithinAt.prodMk (hasDerivWithinAt_const ξ (Icc 0 x) x)
          (hasDerivWithinAt_id ξ (Icc 0 x))
      have hm : MapsTo γ (Icc 0 x) kernelTriangle := fun s hs ↦ ⟨hs.1, hs.2, hx.2⟩
      simpa only [γ, Function.comp_def, Kv, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add] using
        (hKv_fd (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩).comp_hasDerivWithinAt ξ hγ hm
    have hibp_u : ∫ ξ in (0 : ℝ)..x, Ku (x, ξ) t * ux ξ t =
        Ku (x, x) t * u x t - Ku (x, 0) t * u 0 t -
          ∫ ξ in (0 : ℝ)..x, Ku_xi (x, ξ) * u ξ t := by
      have hprod_c : ContinuousOn (fun s ↦ Ku (x, s) t * u s t) (Icc 0 x) :=
        (hKu_ct.comp (continuousOn_const.prodMk continuousOn_id)
          fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
          (hu_t.mono (Icc_subset_Icc_right hx.2))
      have hprod : ∀ ξ ∈ Ioo (0 : ℝ) x, HasDerivAt (fun s ↦ Ku (x, s) t * u s t)
          (Ku_xi (x, ξ) * u ξ t + Ku (x, ξ) t * ux ξ t) ξ := fun ξ hξ ↦ by
        have h1 : HasDerivAt (fun s ↦ Ku (x, s) t) (Ku_xi (x, ξ)) ξ :=
          (hKu_dxi ξ (Ioo_subset_Icc_self hξ)).hasDerivAt (Icc_mem_nhds hξ.1 hξ.2)
        have h2 : HasDerivAt (fun s ↦ u s t) (ux ξ t) ξ :=
          (hu.hasDerivWithinAt_x ht ⟨hξ.1.le, hξ.2.le.trans hx.2⟩).hasDerivAt
            (Icc_mem_nhds hξ.1 (hξ.2.trans_le hx.2))
        exact h1.mul h2
      have hi1 : IntervalIntegrable (fun ξ ↦ Ku_xi (x, ξ) * u ξ t) volume 0 x :=
        ((hKuxi_ct.comp (continuousOn_const.prodMk continuousOn_id)
          fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
          (hu_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
      have hi2 : IntervalIntegrable (fun ξ ↦ Ku (x, ξ) t * ux ξ t) volume 0 x :=
        ((hKu_ct.comp (continuousOn_const.prodMk continuousOn_id)
          fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
          (hux_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hprod_c hprod
        (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2] at hftc
      linarith
    have hibp_v : ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * vx ξ t =
        Kv (x, x) t * v x t - Kv (x, 0) t * v 0 t -
          ∫ ξ in (0 : ℝ)..x, Kv_xi (x, ξ) * v ξ t := by
      have hprod_c : ContinuousOn (fun s ↦ Kv (x, s) t * v s t) (Icc 0 x) :=
        (hKv_ct.comp (continuousOn_const.prodMk continuousOn_id)
          fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
          (hv_t.mono (Icc_subset_Icc_right hx.2))
      have hprod : ∀ ξ ∈ Ioo (0 : ℝ) x, HasDerivAt (fun s ↦ Kv (x, s) t * v s t)
          (Kv_xi (x, ξ) * v ξ t + Kv (x, ξ) t * vx ξ t) ξ := fun ξ hξ ↦ by
        have h1 : HasDerivAt (fun s ↦ Kv (x, s) t) (Kv_xi (x, ξ)) ξ :=
          (hKv_dxi ξ (Ioo_subset_Icc_self hξ)).hasDerivAt (Icc_mem_nhds hξ.1 hξ.2)
        have h2 : HasDerivAt (fun s ↦ v s t) (vx ξ t) ξ :=
          (hv.hasDerivWithinAt_x ht ⟨hξ.1.le, hξ.2.le.trans hx.2⟩).hasDerivAt
            (Icc_mem_nhds hξ.1 (hξ.2.trans_le hx.2))
        exact h1.mul h2
      have hi1 : IntervalIntegrable (fun ξ ↦ Kv_xi (x, ξ) * v ξ t) volume 0 x :=
        ((hKvxi_ct.comp (continuousOn_const.prodMk continuousOn_id)
          fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
          (hv_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
      have hi2 : IntervalIntegrable (fun ξ ↦ Kv (x, ξ) t * vx ξ t) volume 0 x :=
        ((hKv_ct.comp (continuousOn_const.prodMk continuousOn_id)
          fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
          (hvx_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hprod_c hprod
        (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2] at hftc
      linarith
    have hhi_u : IntervalIntegrable (fun ξ ↦ Ku_t (x, ξ) t * u ξ t) volume 0 x :=
      ((hKut_c.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨⟨hξ.1, hξ.2, hx.2⟩, ht⟩).mul
        (hu_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_ut : IntervalIntegrable (fun ξ ↦ Ku (x, ξ) t * ut ξ t) volume 0 x :=
      ((hKu_ct.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
        ((hut0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩).mono
          (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_v : IntervalIntegrable (fun ξ ↦ Kv_t (x, ξ) t * v ξ t) volume 0 x :=
      ((hKvt_c.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨⟨hξ.1, hξ.2, hx.2⟩, ht⟩).mul
        (hv_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_vt : IntervalIntegrable (fun ξ ↦ Kv (x, ξ) t * vt ξ t) volume 0 x :=
      ((hKv_ct.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
        ((hvt0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩).mono
          (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_ux : IntervalIntegrable (fun ξ ↦ Ku (x, ξ) t * ux ξ t) volume 0 x :=
      ((hKu_ct.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
        (hux_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_fu : IntervalIntegrable (fun ξ ↦ Ku (x, ξ) t * fu ξ t) volume 0 x :=
      ((hKu_ct.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
        ((hfu.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩).mono
          (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_vx : IntervalIntegrable (fun ξ ↦ Kv (x, ξ) t * vx ξ t) volume 0 x :=
      ((hKv_ct.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
        (hvx_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_cu : IntervalIntegrable (fun ξ ↦ Kv (x, ξ) t * (c0 ξ t * u ξ t)) volume 0 x :=
      ((hKv_ct.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
        ((hc_t.mul hu_t).mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_fv : IntervalIntegrable (fun ξ ↦ Kv (x, ξ) t * fv ξ t) volume 0 x :=
      ((hKv_ct.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
        ((hfv.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩).mono
          (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hhi_Kuxi : IntervalIntegrable (fun ξ ↦ Ku_xi (x, ξ) * u ξ t) volume 0 x :=
      ((hKuxi_ct.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).mul
        (hu_t.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have hsub_ut : ∫ ξ in (0 : ℝ)..x, Ku (x, ξ) t * ut ξ t =
        -(lam * ∫ ξ in (0 : ℝ)..x, Ku (x, ξ) t * ux ξ t) +
          ∫ ξ in (0 : ℝ)..x, Ku (x, ξ) t * fu ξ t := by
      have hneg : IntervalIntegrable (fun ξ ↦ -(lam * (Ku (x, ξ) t * ux ξ t))) volume 0 x :=
        (hhi_ux.const_mul lam).neg
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_add hneg hhi_fu]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      rw [hpde_u ξ ⟨hξ.1, hξ.2.trans hx.2⟩ t ht]; ring
    have hsub_vt : ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * vt ξ t =
        mu * (∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * vx ξ t) +
          (∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * (c0 ξ t * u ξ t)) +
          ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * fv ξ t := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hhi_vx.const_mul mu) hhi_cu,
        ← intervalIntegral.integral_add ((hhi_vx.const_mul mu).add hhi_cu) hhi_fv]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      rw [hpde_v ξ ⟨hξ.1, hξ.2.trans hx.2⟩ t ht]; ring
    have hpde_int_u : mu * ∫ ξ in (0 : ℝ)..x, Ku_x (x, ξ) * u ξ t =
        lam * (∫ ξ in (0 : ℝ)..x, Ku_xi (x, ξ) * u ξ t) +
          ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * (c0 ξ t * u ξ t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hhi_Kuxi.const_mul lam) hhi_cu]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      have h1 : mu * Ku_x (x, ξ) = lam * Ku_xi (x, ξ) + c0 ξ t * Kv (x, ξ) t :=
        hKu_pde (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩
      calc mu * (Ku_x (x, ξ) * u ξ t) = (mu * Ku_x (x, ξ)) * u ξ t := by ring
        _ = (lam * Ku_xi (x, ξ) + c0 ξ t * Kv (x, ξ) t) * u ξ t := by rw [h1]
        _ = lam * (Ku_xi (x, ξ) * u ξ t) + Kv (x, ξ) t * (c0 ξ t * u ξ t) := by ring
    have hpde_int_v : mu * ∫ ξ in (0 : ℝ)..x, Kv_x (x, ξ) * v ξ t =
        -(mu * ∫ ξ in (0 : ℝ)..x, Kv_xi (x, ξ) * v ξ t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      have h1 := hKv_pde (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩
      calc mu * (Kv_x (x, ξ) * v ξ t) = (mu * Kv_x (x, ξ)) * v ξ t := by ring
        _ = -(mu * Kv_xi (x, ξ)) * v ξ t := by rw [h1]
        _ = -(mu * (Kv_xi (x, ξ) * v ξ t)) := by ring
    have hKu_diag' : Ku (x, x) t = -c0 x t / (lam + mu) := hKu_diag x hx
    have hKv_bc0' : Kv (x, 0) t = lam * r / mu * Ku (x, 0) t := hKv_bc0 x hx
    dsimp only [zx, zt]
    rw [backsteppingT_def, intervalIntegral.integral_add hhi_u hhi_ut,
      intervalIntegral.integral_add hhi_v hhi_vt, hsub_ut, hsub_vt, hibp_u, hibp_v,
      hpde_v x hx t ht, hbc0 t ht, hKu_diag', hKv_bc0']
    have hlm_ne : lam + mu ≠ 0 := (add_pos hlam hmu).ne'
    have hmu_ne : mu ≠ 0 := hmu.ne'
    have hkey : mu * (vx x t - (-(c0 x t) / (lam + mu) * u x t +
          ∫ ξ in (0 : ℝ)..x, Ku_x (x, ξ) * u ξ t) -
        (Kv (x, x) t * v x t + ∫ ξ in (0 : ℝ)..x, Kv_x (x, ξ) * v ξ t)) =
      mu * vx x t + c0 x t * u x t + fv x t -
        ((∫ ξ in (0 : ℝ)..x, Ku_t (x, ξ) t * u ξ t) +
          (-(lam * (-(c0 x t) / (lam + mu) * u x t - Ku (x, 0) t * (r * v 0 t) -
            ∫ ξ in (0 : ℝ)..x, Ku_xi (x, ξ) * u ξ t)) +
            ∫ ξ in (0 : ℝ)..x, Ku (x, ξ) t * fu ξ t)) -
        ((∫ ξ in (0 : ℝ)..x, Kv_t (x, ξ) t * v ξ t) +
          (mu * (Kv (x, x) t * v x t - lam * r / mu * Ku (x, 0) t * v 0 t -
            ∫ ξ in (0 : ℝ)..x, Kv_xi (x, ξ) * v ξ t) +
            (∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * (c0 ξ t * u ξ t)) +
            ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * fv ξ t)) +
        (∫ ξ in (0 : ℝ)..x, Ku_t (x, ξ) t * u ξ t) +
        (∫ ξ in (0 : ℝ)..x, Kv_t (x, ξ) t * v ξ t) -
        (fv x t - (∫ ξ in (0 : ℝ)..x, Ku (x, ξ) t * fu ξ t) -
          ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) t * fv ξ t) := by
      have h1 : mu * (-(c0 x t) / (lam + mu)) + lam * (-(c0 x t) / (lam + mu)) = -(c0 x t) := by
        field_simp [hlm_ne]; ring
      have h2 : mu * (lam * r / mu) = lam * r := by field_simp [hmu_ne]
      have h1u : mu * (-(c0 x t) / (lam + mu) * u x t) + lam * (-(c0 x t) / (lam + mu) * u x t) =
          -(c0 x t) * u x t := by
        calc _ = (mu * (-(c0 x t) / (lam + mu)) + lam * (-(c0 x t) / (lam + mu))) * u x t := by
              ring
          _ = -(c0 x t) * u x t := by rw [h1]
      have h2v : mu * (lam * r / mu * Ku (x, 0) t * v 0 t) = lam * r * Ku (x, 0) t * v 0 t := by
        calc _ = (mu * (lam * r / mu)) * (Ku (x, 0) t * v 0 t) := by ring
          _ = lam * r * Ku (x, 0) t * v 0 t := by rw [h2]; ring
      linarith [hpde_int_u, hpde_int_v, h1u, h2v]
    rw [← hkey]; field_simp [hmu_ne]
  refine ⟨isC1OnStrip_of_partial_derivs hz_c hzx_c hzt_c hdx hdt, fun x _ t _ ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [zx]; field_simp [hmu.ne']; ring
  · dsimp only [z]; rw [backsteppingT_def, intervalIntegral.integral_same,
      intervalIntegral.integral_same]; simp [hbc0 t ht]

/-- Adaptive target system `(w, z)` (`IFAC_TrafficFlow.tex`, eqs. (51)–(54)) for a closed-loop
solution `sol : ClosedLoopSol P c KuHat KvHat`. -/
theorem adaptiveTarget_c1_pde {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) :
    let Ku := fun p t ↦ kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) p
    let Kv := fun p t ↦ kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) p
    let Ku_t := kernelKu_t P.lam P.mu P.r sol.cHat sol.cHat_t
    let Kv_t := kernelKv_t P.lam P.mu P.r sol.cHat sol.cHat_t
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    let w := sol.uHat
    let z := fun x t ↦ backsteppingT (fun p ↦ Ku p t) (fun p ↦ Kv p t)
      (fun ξ ↦ sol.uHat ξ t) (fun ξ ↦ sol.vHat ξ t) x
    ∃ zx zt : ℝ → ℝ → ℝ,
      IsC1OnStrip z zx zt ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
        sol.uHat_t x t = -(P.lam * sol.uHat_x x t) + P.rho * e x t * varpiNormSq sol.u sol.v t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
        zt x t = P.mu * zx x t -
          (∫ ξ in (0 : ℝ)..x, Ku_t (x, ξ) t * sol.uHat ξ t) -
          (∫ ξ in (0 : ℝ)..x, Kv_t (x, ξ) t * sol.vHat ξ t) +
          backsteppingT (fun p ↦ Ku p t) (fun p ↦ Kv p t)
            (fun ξ ↦ P.rho * e ξ t * varpiNormSq sol.u sol.v t)
            (fun ξ ↦ sol.cHat ξ t * e ξ t + P.rho * eps ξ t * varpiNormSq sol.u sol.v t) x) ∧
      (∀ t ∈ Ici (0 : ℝ), w 0 t = P.r * z 0 t) ∧
      (∀ t ∈ Ici (0 : ℝ), z 1 t = ∫ ξ in (0 : ℝ)..1,
        ((KuHat (1, ξ) t - Ku (1, ξ) t) * sol.uHat ξ t +
          (KvHat (1, ξ) t - Kv (1, ξ) t) * sol.vHat ξ t)) := by
  intro Ku Kv Ku_t Kv_t e eps w z
  have hu0 := (isC1OnStrip_iff _ _ _).mp sol.hu_c1 |>.1
  have hv0 := (isC1OnStrip_iff _ _ _).mp sol.hv_c1 |>.1
  have huH0 := (isC1OnStrip_iff _ _ _).mp sol.huHat_c1 |>.1
  have hvH0 := (isC1OnStrip_iff _ _ _).mp sol.hvHat_c1 |>.1
  have hcH0 := (isC1OnStrip_iff _ _ _).mp sol.hcHat_c1 |>.1
  have hvarpi_c : ContinuousOn (fun p : ℝ × ℝ ↦ varpiNormSq sol.u sol.v p.2) spaceTimeStrip := by
    have h1 : ContinuousOn (fun t ↦ varpiNormSq sol.u sol.v t) (Ici (0 : ℝ)) := by
      have hu2 := continuousOn_strip_integral (F := fun q ↦ (sol.u q.1 q.2) ^ 2) (hu0.pow 2)
      have hv2 := continuousOn_strip_integral (F := fun q ↦ (sol.v q.1 q.2) ^ 2) (hv0.pow 2)
      exact (hu2.add hv2).congr fun t _ ↦ by
        simp [varpiNormSq_def, spatialL2Sq_def]
    exact h1.comp continuousOn_snd fun _ hp ↦ hp.2
  let fu : ℝ → ℝ → ℝ := fun x t ↦ P.rho * e x t * varpiNormSq sol.u sol.v t
  let fv : ℝ → ℝ → ℝ := fun x t ↦ sol.cHat x t * e x t + P.rho * eps x t * varpiNormSq sol.u sol.v t
  have hfu : ContinuousOn (Function.uncurry fu) spaceTimeStrip :=
    (continuousOn_const.mul (hu0.sub huH0)).mul hvarpi_c
  have hfv : ContinuousOn (Function.uncurry fv) spaceTimeStrip :=
    (hcH0.mul (hu0.sub huH0)).add ((continuousOn_const.mul (hv0.sub hvH0)).mul hvarpi_c)
  obtain ⟨hc1, hpde, hbc0⟩ := backsteppingT_c1_pde P.hlam P.hmu sol.huHat_c1 sol.hvHat_c1
    sol.hcHat_c1 hfu hfv
    (fun x hx t ht ↦ sol.hid_u x hx t ht)
    (fun x hx t ht ↦ by dsimp [fv, e, eps]; linarith [sol.hid_v x hx t ht])
    (fun t ht ↦ sol.hid_bc0 t ht)
  refine ⟨_, _, hc1, fun x hx t ht ↦ sol.hid_u x hx t ht, hpde, hbc0, fun t ht ↦ ?_⟩
  dsimp only [z]
  rw [backsteppingT_def, sol.hid_bc1 t ht, approxControlU_def]
  have hc_t : ContinuousOn (fun s ↦ sol.cHat s t) (Icc 0 1) :=
    hcH0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have huH_t : ContinuousOn (fun ξ ↦ sol.uHat ξ t) (Icc 0 1) :=
    huH0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hvH_t : ContinuousOn (fun ξ ↦ sol.vHat ξ t) (Icc 0 1) :=
    hvH0.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hKu_t : ContinuousOn (fun ξ ↦ Ku (1, ξ) t) (Icc 0 1) :=
    (continuousOn_kernelKu P.hlam P.hmu P.r hc_t).comp
      (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, le_rfl⟩
  have hKv_t : ContinuousOn (fun ξ ↦ Kv (1, ξ) t) (Icc 0 1) :=
    (continuousOn_kernelKv P.hlam P.hmu P.r hc_t).comp
      (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, le_rfl⟩
  have hi1 : IntervalIntegrable (fun ξ ↦ KuHat (1, ξ) t * sol.uHat ξ t +
      KvHat (1, ξ) t * sol.vHat ξ t) volume 0 1 :=
    (((sol.hKuHat_cont t ht).mul huH_t).add
      ((sol.hKvHat_cont t ht).mul hvH_t)).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun ξ ↦ Ku (1, ξ) t * sol.uHat ξ t) volume 0 1 :=
    (hKu_t.mul huH_t).intervalIntegrable_of_Icc zero_le_one
  have hi3 : IntervalIntegrable (fun ξ ↦ Kv (1, ξ) t * sol.vHat ξ t) volume 0 1 :=
    (hKv_t.mul hvH_t).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by ring

/-- Static backstepping target system `(α, β)` (`IFAC_TrafficFlow.tex`, eqs. (60)–(63)) using
the true time-independent kernels `K^u_*, K^v_*` for `c ∈ C¹([0, 1])`. -/
theorem staticTarget_c1_pde {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) :
    let KuS := kernelKu P.lam P.mu P.r c
    let KvS := kernelKv P.lam P.mu P.r c
    let α := sol.u
    let β := fun x t ↦ backsteppingT KuS KvS (fun ξ ↦ sol.u ξ t) (fun ξ ↦ sol.v ξ t) x
    ∃ βx βt : ℝ → ℝ → ℝ,
      IsC1OnStrip β βx βt ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), sol.ut x t = -(P.lam * sol.ux x t)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), βt x t = P.mu * βx x t) ∧
      (∀ t ∈ Ici (0 : ℝ), α 0 t = P.r * β 0 t) ∧
      (∀ t ∈ Ici (0 : ℝ), β 1 t =
        approxControlU KuHat KvHat sol.uHat sol.vHat t -
          (∫ ξ in (0 : ℝ)..1, KuS (1, ξ) * sol.u ξ t) -
          ∫ ξ in (0 : ℝ)..1, KvS (1, ξ) * sol.v ξ t) := by
  intro KuS KvS α β
  have hc_c1 : IsC1OnStrip (fun x _ ↦ c x) (fun x _ ↦ sol.c' x) (fun _ _ ↦ 0) := by
    refine (isC1OnStrip_iff _ _ _).mpr
      ⟨sol.hc_cont.comp continuousOn_fst (fun _ hp ↦ hp.1),
        sol.hc'_cont.comp continuousOn_fst (fun _ hp ↦ hp.1),
        continuousOn_const, fun x hx t _ ↦ ?_⟩
    have h1 : HasFDerivWithinAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        spaceTimeStrip (x, t) := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt
    refine ((sol.hc_deriv x hx).comp_hasFDerivWithinAt (x, t) h1 (fun _ hp ↦ hp.1)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun p ↦ by simp
  obtain ⟨hc1, hpde, hbc0⟩ := backsteppingT_c1_pde (fu := fun _ _ ↦ (0 : ℝ)) (fv := fun _ _ ↦ 0)
    P.hlam P.hmu sol.hu_c1 sol.hv_c1 hc_c1 continuousOn_const continuousOn_const
    (fun x hx t ht ↦ by simpa using sol.hplant_u x hx t ht)
    (fun x hx t ht ↦ by simpa using sol.hplant_v x hx t ht)
    (fun t ht ↦ sol.hplant_bc0 t ht)
  have hzero_Ku_t : ∀ p ∈ kernelTriangle, ∀ t ∈ Ici (0 : ℝ),
      kernelKu_t P.lam P.mu P.r (fun x _ ↦ c x) (fun _ _ ↦ 0) p t = 0 := fun p hp t ht ↦ by
    have hd1 := hasDerivWithinAt_kernelKu_t (r := P.r) P.hlam P.hmu hc_c1 hp ht
    have hd2 : HasDerivWithinAt (fun _ : ℝ ↦ kernelKu P.lam P.mu P.r c p) 0 (Ici 0) t :=
      hasDerivWithinAt_const t (Ici 0) _
    rw [← hd1.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht),
      hd2.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)]
  have hzero_Kv_t : ∀ p ∈ kernelTriangle, ∀ t ∈ Ici (0 : ℝ),
      kernelKv_t P.lam P.mu P.r (fun x _ ↦ c x) (fun _ _ ↦ 0) p t = 0 := fun p hp t ht ↦ by
    have hd1 := hasDerivWithinAt_kernelKv_t (r := P.r) P.hlam P.hmu hc_c1 hp ht
    have hd2 : HasDerivWithinAt (fun _ : ℝ ↦ kernelKv P.lam P.mu P.r c p) 0 (Ici 0) t :=
      hasDerivWithinAt_const t (Ici 0) _
    rw [← hd1.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht),
      hd2.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)]
  refine ⟨_, _, hc1, fun x hx t ht ↦ sol.hplant_u x hx t ht, fun x hx t ht ↦ ?_, hbc0,
    fun t ht ↦ ?_⟩
  · have h := hpde x hx t ht
    have hi1 : ∫ ξ in (0 : ℝ)..x, kernelKu_t P.lam P.mu P.r (fun s _ ↦ c s) (fun _ _ ↦ 0)
        (x, ξ) t * sol.u ξ t = 0 := by
      rw [intervalIntegral.integral_congr fun ξ hξ ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le hx.1] at hξ
      rw [hzero_Ku_t (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩ t ht, zero_mul]
    have hi2 : ∫ ξ in (0 : ℝ)..x, kernelKv_t P.lam P.mu P.r (fun s _ ↦ c s) (fun _ _ ↦ 0)
        (x, ξ) t * sol.v ξ t = 0 := by
      rw [intervalIntegral.integral_congr fun ξ hξ ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le hx.1] at hξ
      rw [hzero_Kv_t (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩ t ht, zero_mul]
    have hT0 : backsteppingT KuS KvS (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) x = 0 := by
      simp [backsteppingT_def]
    rw [hi1, hi2, hT0] at h
    linarith
  · dsimp only [β]
    rw [backsteppingT_def, sol.hplant_bc1 t ht]

end

end

end Papers.arxiv_2505_07353
