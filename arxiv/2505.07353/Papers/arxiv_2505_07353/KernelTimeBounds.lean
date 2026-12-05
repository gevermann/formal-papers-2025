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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 1 and Schur `L¹ → L²` Bounds on Kernel Time Derivatives

Establishes Schur's `L¹ → L²` operator-norm bounds for the time-differentiated backstepping
kernels `K^u_t, K^v_t` (`kernelKu_t_schur_L2_le`, `kernelKv_t_schur_L2_le`) and bundles
**Lemma 1** (`lemma_1_kernel_wellposedness`, `IFAC_TrafficFlow.tex`, lines 177–188).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology intervalIntegral

private lemma triangular_fubini_unit {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) kernelTriangle) :
    ∫ x in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..x, g x ξ =
      ∫ ξ in (0 : ℝ)..1, ∫ x in ξ..1, g x ξ := by
  classical
  let H : ℝ → ℝ → ℝ := fun x ξ ↦ if ξ ≤ x then g x ξ else 0
  obtain ⟨B, hB⟩ :=
    BacksteppingKernel.isCompact_backsteppingTriangle.exists_bound_of_continuousOn hg
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hkt_meas : MeasurableSet kernelTriangle :=
    BacksteppingKernel.isCompact_backsteppingTriangle.isClosed.measurableSet
  have hH_meas : AEStronglyMeasurable H.uncurry
      (volume.restrict (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1)) := by
    have hcont_ind : AEStronglyMeasurable
        (kernelTriangle.indicator (fun p : ℝ × ℝ ↦ g p.1 p.2)) volume :=
      (aestronglyMeasurable_indicator_iff hkt_meas).mpr (hg.aestronglyMeasurable hkt_meas)
    refine hcont_ind.restrict.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with ⟨x, ξ⟩ h
    rw [uIoc_of_le zero_le_one] at h
    simp only [H, Function.uncurry, Set.indicator_apply,
      BacksteppingKernel.mem_backsteppingTriangle]
    by_cases hle : ξ ≤ x
    · simp [hle, h.1.2, h.2.1.le]
    · simp [hle]
  have hfin : volume (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) < ⊤ :=
    (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).trans_lt
      (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
  have hH_int : IntegrableOn H.uncurry (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) volume := by
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas
      (ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc) fun ⟨x, ξ⟩ hm ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hm
    simp only [H, Function.uncurry]
    split_ifs with hle
    · exact (hB (x, ξ) ⟨hm.2.1.le, hle, hm.1.2⟩).trans (le_max_left B 0)
    · simp [hB0]
  have hL : (∫ x in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..1, H x ξ) =
      ∫ x in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..x, g x ξ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hx.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hx.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {ξ : ℝ | ¬ ξ ≠ x} = 0 by simp)] with ξ _ hξ
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : ξ ≤ x
    · simp [hle, hξ.1]
    · simp [hle]
  have hR : (∫ ξ in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, H x ξ) =
      ∫ ξ in (0 : ℝ)..1, ∫ x in ξ..1, g x ξ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun ξ hξ ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hξ
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hξ.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hξ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {x : ℝ | ¬ x ≠ ξ} = 0 by simp)] with x hne hx
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : ξ ≤ x
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hne), hx.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hH_prod : Integrable H.uncurry
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict (uIoc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]; exact hH_int
  have hswap := MeasureTheory.integral_integral_swap (f := H) hH_prod
  simp only [intervalIntegral.integral_of_le zero_le_one, uIoc_of_le zero_le_one] at hL hR hswap ⊢
  rw [← hL, ← hR]; exact hswap

private lemma continuousOn_triangle_integral {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) kernelTriangle) :
    ContinuousOn (fun x ↦ ∫ ξ in (0 : ℝ)..x, g x ξ) (Icc (0 : ℝ) 1) := by
  let clampTri' : ℝ × ℝ → ℝ × ℝ := fun p ↦ (clampUnit p.1, max 0 (min (clampUnit p.1) p.2))
  have hc_tri : Continuous clampTri' := by
    unfold clampTri'
    exact (continuous_clampUnit.comp continuous_fst).prodMk
      (continuous_const.max ((continuous_clampUnit.comp continuous_fst).min continuous_snd))
  have hmem : ∀ p : ℝ × ℝ, clampTri' p ∈ kernelTriangle := fun p ↦ by
    simp only [clampTri', BacksteppingKernel.mem_backsteppingTriangle]
    have hx := clampUnit_mem p.1
    exact ⟨le_max_left _ _, max_le hx.1 (min_le_left _ _), hx.2⟩
  let G : ℝ → ℝ → ℝ := fun x ξ ↦ g (clampTri' (x, ξ)).1 (clampTri' (x, ξ)).2
  have hG : Continuous G.uncurry := hg.comp_continuous hc_tri hmem
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := (0 : ℝ)) (μ := volume) hG continuous_id).continuousOn.congr fun x hx ↦ ?_
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hx.1] at hξ
  simp only [G, clampTri', clampUnit_of_mem hx, min_eq_right hξ.2, max_eq_right hξ.1]

/-- Schur's `L²` bound for a continuous triangular integral operator on `kernelTriangle`. -/
theorem schur_volterra_L2_bound {K : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A)
    (hK : ContinuousOn K kernelTriangle) (hh : ContinuousOn h (Icc (0 : ℝ) 1))
    (hrow : ∀ x ∈ Icc (0 : ℝ) 1, ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| ≤ A)
    (hcol : ∀ ξ ∈ Icc (0 : ℝ) 1, ∫ x in ξ..1, |K (x, ξ)| ≤ B) :
    ∫ x in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..x, K (x, ξ) * h ξ) ^ 2 ≤
      A * B * ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2 := by
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ ξ in (0 : ℝ)..x, K (x, ξ) * h ξ) ^ 2 ≤
        A * ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * (h ξ) ^ 2 := fun x hx ↦ by
    have hKc : ContinuousOn (fun ξ ↦ K (x, ξ)) (Icc 0 x) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
    have hhc : ContinuousOn h (Icc 0 x) := hh.mono (Icc_subset_Icc_right hx.2)
    have habs_le : |∫ ξ in (0 : ℝ)..x, K (x, ξ) * h ξ| ≤
        ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * |h ξ| := by
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hx.1
        (f := fun ξ ↦ K (x, ξ) * h ξ)
      simpa only [Real.norm_eq_abs, abs_mul] using hnorm
    have hsq : (∫ ξ in (0 : ℝ)..x, K (x, ξ) * h ξ) ^ 2 ≤
        (∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * |h ξ|) ^ 2 := by
      rw [← sq_abs (∫ ξ in (0 : ℝ)..x, K (x, ξ) * h ξ)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    have hcs := intervalIntegral_cauchy_schwarz hx.1
      (f := fun ξ ↦ Real.sqrt |K (x, ξ)|) (g := fun ξ ↦ Real.sqrt |K (x, ξ)| * |h ξ|)
      (hKc.abs.sqrt) ((hKc.abs.sqrt).mul hhc.abs)
    have hEq1 : (∫ ξ in (0 : ℝ)..x,
        |Real.sqrt (|K (x, ξ)|)| * |(Real.sqrt (|K (x, ξ)|) * |h ξ|)|) =
        ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * |h ξ| :=
      intervalIntegral.integral_congr fun ξ _ ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_abs, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hEq2 : (∫ ξ in (0 : ℝ)..x, (Real.sqrt |K (x, ξ)|) ^ 2) =
        ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| :=
      intervalIntegral.integral_congr fun ξ _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hEq3 : (∫ ξ in (0 : ℝ)..x, (Real.sqrt |K (x, ξ)| * |h ξ|) ^ 2) =
        ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * (h ξ) ^ 2 :=
      intervalIntegral.integral_congr fun ξ _ ↦ by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hEq1, hEq2, hEq3] at hcs
    have hint_nn : 0 ≤ ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * (h ξ) ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 fun ξ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
    exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow x hx) hint_nn))
  have hcontL : ContinuousOn (fun x ↦ (∫ ξ in (0 : ℝ)..x, K (x, ξ) * h ξ) ^ 2) (Icc 0 1) :=
    (continuousOn_triangle_integral (hK.mul (hh.comp continuousOn_snd fun p hp ↦
      ⟨hp.1, hp.2.1.trans hp.2.2⟩))).pow 2
  have hcontR_tri : ContinuousOn (fun p : ℝ × ℝ ↦ |K p| * (h p.2) ^ 2) kernelTriangle :=
    hK.abs.mul ((hh.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ kernelTriangle) ↦
      ⟨hp.1, hp.2.1.trans hp.2.2⟩).pow 2)
  have hcontR : ContinuousOn (fun x ↦ A * ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * (h ξ) ^ 2) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_triangle_integral hcontR_tri)
  have hstep1 : ∫ x in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..x, K (x, ξ) * h ξ) ^ 2 ≤
      A * ∫ x in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * (h ξ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      (hcontL.intervalIntegrable_of_Icc zero_le_one)
      (hcontR.intervalIntegrable_of_Icc zero_le_one) h1
  have hstep2 : ∫ x in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * (h ξ) ^ 2 ≤
      B * ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2 := by
    rw [triangular_fubini_unit hcontR_tri, ← intervalIntegral.integral_const_mul]
    have hcont_col : ContinuousOn (fun ξ ↦ ∫ x in ξ..1, |K (x, ξ)| * (h ξ) ^ 2) (Icc 0 1) := by
      have h1_c : ContinuousOn (fun ξ ↦ (h ξ) ^ 2 * ∫ x in ξ..1, |K (x, ξ)|) (Icc 0 1) := by
        let clampTri' : ℝ × ℝ → ℝ × ℝ := fun p ↦ (clampUnit p.1, max 0 (min (clampUnit p.1) p.2))
        have hc_tri : Continuous clampTri' := by
          unfold clampTri'
          exact (continuous_clampUnit.comp continuous_fst).prodMk
            (continuous_const.max ((continuous_clampUnit.comp continuous_fst).min continuous_snd))
        have hmem : ∀ p : ℝ × ℝ, clampTri' p ∈ kernelTriangle := fun p ↦ by
          simp only [clampTri', BacksteppingKernel.mem_backsteppingTriangle]
          have hx := clampUnit_mem p.1
          exact ⟨le_max_left _ _, max_le hx.1 (min_le_left _ _), hx.2⟩
        let Φ : ℝ → ℝ → ℝ := fun ξ x ↦ |K (clampTri' (x, ξ))|
        have hΦ : Continuous Φ.uncurry :=
          (hK.abs.comp_continuous hc_tri hmem).comp (continuous_snd.prodMk continuous_fst)
        have hint_c : ContinuousOn (fun ξ ↦ ∫ x in ξ..1, |K (x, ξ)|) (Icc 0 1) := by
          have hc_par := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
            (a₀ := (1 : ℝ)) (μ := volume) hΦ continuous_id).neg
          refine hc_par.continuousOn.congr fun ξ hξ ↦ ?_
          simp only [Pi.neg_apply, id_eq]
          rw [← intervalIntegral.integral_symm 1 ξ]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le hξ.2] at hx
          have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.trans hx.1, hx.2⟩
          simp only [Φ, clampTri', clampUnit_of_mem hx1, min_eq_right hx.1, max_eq_right hξ.1]
        exact (hh.pow 2).mul hint_c
      refine h1_c.congr fun ξ _ ↦ ?_
      dsimp only
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_col.intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul (hh.pow 2)).intervalIntegrable_of_Icc zero_le_one) fun ξ hξ ↦ ?_
    have hmul : ∫ x in ξ..1, |K (x, ξ)| * (h ξ) ^ 2 =
        (h ξ) ^ 2 * ∫ x in ξ..1, |K (x, ξ)| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hmul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hcol ξ hξ) (sq_nonneg _)
  calc _ ≤ A * ∫ x in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..x, |K (x, ξ)| * (h ξ) ^ 2 := hstep1
    _ ≤ A * (B * ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2) := mul_le_mul_of_nonneg_left hstep2 hA
    _ = A * B * ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2 := by ring

private lemma integral_affine_abs_le {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (ha : a ≠ 0) (hcd : c ≤ d)
    (hmaps : MapsTo (fun x ↦ a * x + b) (Icc c d) (Icc 0 1)) :
    ∫ x in c..d, |f (a * x + b)| ≤ (1 / |a|) * ∫ u in (0 : ℝ)..1, |f u| := by
  have hcomp := intervalIntegral.integral_comp_mul_add (f := fun u ↦ |f u|) ha b (a := c) (b := d)
  have hmaps_u : uIcc (a * c + b) (a * d + b) ⊆ Icc (0 : ℝ) 1 := by
    intro u hu
    have hlo := hmaps ⟨le_rfl, hcd⟩
    have hhi := hmaps ⟨hcd, le_rfl⟩
    exact ordConnected_Icc.uIcc_subset hlo hhi hu
  have hsub_le : |(∫ u in (a * c + b)..(a * d + b), |f u|)| ≤ ∫ u in (0 : ℝ)..1, |f u| := by
    rcases le_or_gt (a * c + b) (a * d + b) with hle | hlt
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _)]
      have hlo := hmaps ⟨le_rfl, hcd⟩
      have hhi := hmaps ⟨hcd, le_rfl⟩
      have hint1 : IntervalIntegrable (fun u ↦ |f u|) volume 0 (a * c + b) :=
        (hf.abs.mono (Icc_subset_Icc_right hlo.2)).intervalIntegrable_of_Icc hlo.1
      have hint2 : IntervalIntegrable (fun u ↦ |f u|) volume (a * c + b) (a * d + b) :=
        (hf.abs.mono hmaps_u).intervalIntegrable
      have hint3 : IntervalIntegrable (fun u ↦ |f u|) volume (a * d + b) 1 :=
        (hf.abs.mono (Icc_subset_Icc_left hhi.1)).intervalIntegrable_of_Icc hhi.2
      have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(a * c + b), |f u| :=
        intervalIntegral.integral_nonneg hlo.1 fun _ _ ↦ abs_nonneg _
      have hnn3 : 0 ≤ ∫ u in (a * d + b)..(1 : ℝ), |f u| :=
        intervalIntegral.integral_nonneg hhi.2 fun _ _ ↦ abs_nonneg _
      have hsum1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
      linarith
    · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ abs_nonneg _)]
      have hlo := hmaps ⟨hcd, le_rfl⟩
      have hhi := hmaps ⟨le_rfl, hcd⟩
      have hint1 : IntervalIntegrable (fun u ↦ |f u|) volume 0 (a * d + b) :=
        (hf.abs.mono (Icc_subset_Icc_right hlo.2)).intervalIntegrable_of_Icc hlo.1
      have hint2 : IntervalIntegrable (fun u ↦ |f u|) volume (a * d + b) (a * c + b) :=
        (hf.abs.mono (uIcc_comm (a * c + b) (a * d + b) ▸ hmaps_u)).intervalIntegrable
      have hint3 : IntervalIntegrable (fun u ↦ |f u|) volume (a * c + b) 1 :=
        (hf.abs.mono (Icc_subset_Icc_left hhi.1)).intervalIntegrable_of_Icc hhi.2
      have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(a * d + b), |f u| :=
        intervalIntegral.integral_nonneg hlo.1 fun _ _ ↦ abs_nonneg _
      have hnn3 : 0 ≤ ∫ u in (a * c + b)..(1 : ℝ), |f u| :=
        intervalIntegral.integral_nonneg hhi.2 fun _ _ ↦ abs_nonneg _
      have hsum1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
      linarith
  have hnn : 0 ≤ ∫ x in c..d, |f (a * x + b)| :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ abs_nonneg _
  rw [← abs_of_nonneg hnn, hcomp, smul_eq_mul, abs_mul, abs_inv, one_div]
  exact mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr (abs_nonneg a))

/-- `L¹` bound on `kernelTrace_t` in terms of `∫₀¹ |ĉ_t(s, t)| ds`. -/
theorem kernelTrace_t_L1_le {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_t : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip)
    (hct : ContinuousOn (Function.uncurry cHat_t) spaceTimeStrip)
    (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), |cHat x t| ≤ cBar)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let K0 := lam * |r| / (mu * (lam + mu))
    let M := K0 * max cBar 1
    let Bg := (max cBar 1 / (lam + mu)) * Real.exp M
    let CF := 1 / lam + K0 * Bg * ((lam + mu) / lam)
    ∫ s in (0 : ℝ)..1, |kernelTrace_t lam mu r cHat cHat_t s t| ≤
      Real.exp M * CF * ∫ s in (0 : ℝ)..1, |cHat_t s t| := by
  intro K0 M Bg CF
  have hlm := add_pos hlam hmu
  have hct_slice : ContinuousOn (fun s ↦ cHat_t s t) (Icc 0 1) :=
    hct.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hc_slice : ContinuousOn (fun s ↦ cHat s t) (Icc 0 1) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hgt_c : ContinuousOn (fun s ↦ kernelTrace_t lam mu r cHat cHat_t s t) (Icc 0 1) :=
    (continuousOn_kernelTrace_t hlam hmu hc hct).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hg_bd : ∀ σ ∈ Icc (0 : ℝ) 1, |kernelTrace lam mu r (fun s ↦ cHat s t) σ| ≤ Bg :=
    fun σ hσ ↦ abs_kernelTrace_le_raw hlam hmu hc_slice (fun s hs ↦ hc_bd s hs t ht) hσ
  have hFt_c : ContinuousOn (fun s ↦ kernelVolterraFt lam mu r cHat cHat_t t s) (Icc 0 1) := by
    let g := kernelTrace lam mu r (fun s ↦ cHat s t)
    have hgc := continuousOn_kernelTrace hlam hmu r hc_slice
    have h1 : ContinuousOn (fun s ↦ -(cHat_t (lam * s / (lam + mu)) t) / (lam + mu)) (Icc 0 1) :=
      ((hct_slice.comp (by fun_prop : ContinuousOn (fun s ↦ lam * s / (lam + mu)) (Icc 0 1))
        fun s hs ↦ ⟨div_nonneg (mul_nonneg hlam.le hs.1) hlm.le,
          (div_le_one hlm).mpr (by nlinarith [hs.2])⟩).neg).div_const _
    have h2 : ContinuousOn (fun s ↦ ∫ σ in (0 : ℝ)..s,
        cHat_t (lam * (s - σ) / (lam + mu)) t * g σ) (Icc 0 1) :=
      continuousOn_triangle_integral
        ((hct_slice.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦
            lam * (p.1 - p.2) / (lam + mu)) kernelTriangle) fun p hp ↦
            volterra_arg_mem_unit hlam hmu ⟨hp.1.trans hp.2.1, hp.2.2⟩ ⟨hp.1, hp.2.1⟩).mul
          (hgc.comp continuousOn_snd fun p hp ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩))
    exact (h1.add (continuousOn_const.mul h2)).congr fun s _ ↦ kernelVolterraFt_apply ..
  have hFt_int : ∫ s in (0 : ℝ)..1, |kernelVolterraFt lam mu r cHat cHat_t t s| ≤
      CF * ∫ s in (0 : ℝ)..1, |cHat_t s t| := by
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, |kernelVolterraFt lam mu r cHat cHat_t t s| ≤
        |cHat_t (lam * s / (lam + mu)) t| / (lam + mu) +
          K0 * Bg * ((lam + mu) / lam) * ∫ u in (0 : ℝ)..1, |cHat_t u t| := fun s hs ↦ by
      rw [kernelVolterraFt_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_neg, abs_of_pos hlm]
      · rw [abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (mul_pos hmu hlm),
          show K0 * Bg * ((lam + mu) / lam) * ∫ u in (0 : ℝ)..1, |cHat_t u t| =
            K0 * (Bg * ((lam + mu) / lam) * ∫ u in (0 : ℝ)..1, |cHat_t u t|) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs.1
          (f := fun σ ↦ cHat_t (lam * (s - σ) / (lam + mu)) t *
            kernelTrace lam mu r (fun y ↦ cHat y t) σ)
        rw [Real.norm_eq_abs] at hnorm
        have hle_b : ∫ σ in (0 : ℝ)..s, |cHat_t (lam * (s - σ) / (lam + mu)) t *
            kernelTrace lam mu r (fun y ↦ cHat y t) σ| ≤
            Bg * ∫ σ in (0 : ℝ)..s, |cHat_t (-(lam / (lam + mu)) * σ +
              lam * s / (lam + mu)) t| := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hs.1 ?_ ?_ fun σ hσ ↦ ?_
          · exact (((hct_slice.comp (by fun_prop) fun y hy ↦
              volterra_arg_mem_unit hlam hmu hs hy).mul
              ((continuousOn_kernelTrace hlam hmu r hc_slice).mono
                (Icc_subset_Icc_right hs.2))).abs).intervalIntegrable_of_Icc hs.1
          · exact (continuousOn_const.mul ((hct_slice.comp (by fun_prop) fun y hy ↦ by
              have ha := volterra_arg_mem_unit hlam hmu hs hy
              rwa [show -(lam / (lam + mu)) * y + lam * s / (lam + mu) =
                lam * (s - y) / (lam + mu) by ring]).abs)).intervalIntegrable_of_Icc hs.1
          · rw [abs_mul, show -(lam / (lam + mu)) * σ + lam * s / (lam + mu) =
              lam * (s - σ) / (lam + mu) by ring, mul_comm Bg]
            exact mul_le_mul_of_nonneg_left (hg_bd σ ⟨hσ.1, hσ.2.trans hs.2⟩) (abs_nonneg _)
        have haff := integral_affine_abs_le hct_slice (a := -(lam / (lam + mu)))
          (b := lam * s / (lam + mu)) (by linarith [show 0 < lam / (lam + mu) by positivity])
          hs.1 (fun σ hσ ↦ by
            dsimp only
            rw [show -(lam / (lam + mu)) * σ + lam * s / (lam + mu) =
              lam * (s - σ) / (lam + mu) by ring]
            exact volterra_arg_mem_unit hlam hmu hs hσ)
        have habs_a : 1 / |-(lam / (lam + mu))| = (lam + mu) / lam := by
          rw [abs_neg, abs_of_pos (div_pos hlam hlm), one_div, inv_div]
        rw [habs_a] at haff
        calc _ ≤ _ := hnorm
          _ ≤ _ := hle_b
          _ ≤ Bg * (((lam + mu) / lam) * ∫ u in (0 : ℝ)..1, |cHat_t u t|) :=
              mul_le_mul_of_nonneg_left haff (by positivity)
          _ = Bg * ((lam + mu) / lam) * ∫ u in (0 : ℝ)..1, |cHat_t u t| := by ring
    have hfirst : ∫ s in (0 : ℝ)..1, |cHat_t (lam * s / (lam + mu)) t| / (lam + mu) ≤
        (1 / lam) * ∫ u in (0 : ℝ)..1, |cHat_t u t| := by
      have haff := integral_affine_abs_le hct_slice (a := lam / (lam + mu)) (b := 0)
        (div_pos hlam hlm).ne' zero_le_one fun s hs ↦ by
          dsimp only; rw [add_zero, show lam / (lam + mu) * s = lam * s / (lam + mu) by ring]
          exact ⟨div_nonneg (mul_nonneg hlam.le hs.1) hlm.le,
            (div_le_one hlm).mpr (by nlinarith [hs.2])⟩
      have heq : (∫ s in (0 : ℝ)..1, |cHat_t (lam * s / (lam + mu)) t| / (lam + mu)) =
          (1 / (lam + mu)) * ∫ s in (0 : ℝ)..1, |cHat_t (lam / (lam + mu) * s + 0) t| := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [add_zero, show lam / (lam + mu) * s = lam * s / (lam + mu) by ring]; ring
      rw [abs_of_pos (div_pos hlam hlm), one_div, inv_div] at haff
      rw [heq]
      calc _ ≤ (1 / (lam + mu)) * (((lam + mu) / lam) * ∫ u in (0 : ℝ)..1, |cHat_t u t|) :=
            mul_le_mul_of_nonneg_left haff (by positivity)
        _ = (1 / lam) * ∫ u in (0 : ℝ)..1, |cHat_t u t| := by field_simp [hlm.ne']
    have hL_c : ContinuousOn (fun s ↦ |cHat_t (lam * s / (lam + mu)) t| / (lam + mu)) (Icc 0 1) :=
      ((hct_slice.comp (by fun_prop) fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) ↦
        ⟨div_nonneg (mul_nonneg hlam.le hs.1) hlm.le,
          (div_le_one hlm).mpr (by nlinarith [hs.2])⟩).abs).div_const _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hFt_c.abs.intervalIntegrable_of_Icc zero_le_one)
      ((hL_c.add continuousOn_const).intervalIntegrable_of_Icc zero_le_one) hpt
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hL_c.intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, one_mul] at hmono
    dsimp only [CF]; linarith
  let gt : ℝ → ℝ := fun s ↦ kernelTrace_t lam mu r cHat cHat_t s t
  let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, |gt s|
  have hgt_vol : ∀ s ∈ Icc (0 : ℝ) 1, |gt s| ≤ |kernelVolterraFt lam mu r cHat cHat_t t s| +
      M * G s := fun s hs ↦ by
    have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution (a := 0) (b := 1)
      zero_le_one (continuous_kernelVolterraK_clamp lam mu r hc_slice).continuousOn
      (hFt_c.comp_continuous continuous_clampUnit clampUnit_mem).continuousOn
    have heq : EqOn (volterraNeumannSolution (kernelVolterraK lam mu r ((fun s ↦ cHat s t) ∘
        clampUnit)) 0 ((fun s ↦ kernelVolterraFt lam mu r cHat cHat_t t s) ∘ clampUnit)) gt
        (Icc 0 1) := fun x hx ↦ by
      dsimp only [gt]; rw [kernelTrace_t_def]
      have hiter : ∀ n : ℕ, ∀ y ∈ Icc (0 : ℝ) 1,
          iteratedVolterraOp (kernelVolterraK lam mu r ((fun s ↦ cHat s t) ∘ clampUnit)) 0 n
            ((fun s ↦ kernelVolterraFt lam mu r cHat cHat_t t s) ∘ clampUnit) y =
          iteratedVolterraOp (kernelVolterraK lam mu r (fun s ↦ cHat s t)) 0 n
            (fun s ↦ kernelVolterraFt lam mu r cHat cHat_t t s) y := by
        intro n; induction n with
        | zero => intro y hy; simp [iteratedVolterraOp_zero, clampUnit_of_mem hy]
        | succ n ih =>
            intro y hy
            simp only [iteratedVolterraOp_succ, volterraOp_apply]
            refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
            rw [uIcc_of_le hy.1] at hσ
            have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans hy.2⟩
            simp only [kernelVolterraK_apply, Function.comp_apply,
              clampUnit_of_mem (volterra_arg_mem_unit hlam hmu hy hσ), ih σ hσ1]
      simp only [volterraNeumannSolution_apply]
      congr 1; ext n; exact hiter n x hx
    have h2 := hsol.2 s hs
    rw [heq hs, volterraOp_congr_Icc zero_le_one heq hs, Function.comp_apply,
      clampUnit_of_mem hs] at h2
    have hgt_eq : gt s = kernelVolterraFt lam mu r cHat cHat_t t s +
        volterraOp (kernelVolterraK lam mu r ((fun s ↦ cHat s t) ∘ clampUnit)) 0 gt s := by
      linarith
    rw [hgt_eq]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [volterraOp_apply, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs.1
      (f := fun σ ↦ kernelVolterraK lam mu r ((fun s ↦ cHat s t) ∘ clampUnit) s σ (gt σ))
    refine hnorm.trans ?_
    rw [show M * G s = ∫ σ in (0 : ℝ)..s, M * |gt σ| from
      (intervalIntegral.integral_const_mul M (fun σ ↦ |gt σ|)).symm]
    refine intervalIntegral.integral_mono_on hs.1 ?_ ?_ fun σ hσ ↦ ?_
    · exact (((((continuous_kernelVolterraK_clamp lam mu r hc_slice).comp
        (continuous_const.prodMk continuous_id)).continuousOn).clm_apply
        (hgt_c.mono (Icc_subset_Icc_right hs.2))).norm).intervalIntegrable_of_Icc hs.1
    · exact (continuousOn_const.mul
        (hgt_c.mono (Icc_subset_Icc_right hs.2)).abs).intervalIntegrable_of_Icc hs.1
    · simp only [kernelVolterraK_apply, Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos hlam, abs_of_pos (mul_pos hmu hlm)]
      have hcb := (hc_bd (clampUnit (lam * (s - σ) / (lam + mu))) (clampUnit_mem _) t ht).trans
        (le_max_left cBar 1)
      have hM : lam * |r| / (mu * (lam + mu)) * |cHat (clampUnit _) t| ≤ M :=
        mul_le_mul_of_nonneg_left hcb (by positivity)
      exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  let H : ℝ → ℝ := fun x ↦ Real.exp (-(M * x)) * G x -
    ∫ s in (0 : ℝ)..x, Real.exp (-(M * s)) * |kernelVolterraFt lam mu r cHat cHat_t t s|
  have hfc : ContinuousOn (fun s ↦ Real.exp (-(M * s)) *
      |kernelVolterraFt lam mu r cHat cHat_t t s|) (Icc 0 1) :=
    (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul hFt_c.abs
  have hH_anti : AntitoneOn H (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · have hGc : ContinuousOn G (Icc 0 1) :=
        continuousOn_triangle_integral (g := fun _ s ↦ |gt s|)
          (hgt_c.abs.comp continuousOn_snd fun p hp ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩)
      have hFc : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x,
          Real.exp (-(M * s)) * |kernelVolterraFt lam mu r cHat cHat_t t s|) (Icc 0 1) :=
        continuousOn_triangle_integral
          (g := fun _ s ↦ Real.exp (-(M * s)) * |kernelVolterraFt lam mu r cHat cHat_t t s|)
          (hfc.comp continuousOn_snd fun p hp ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩)
      exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul hGc).sub hFc
    · intro x hx
      rw [interior_Icc] at hx
      have hG_d : HasDerivAt G |gt x| x :=
        intervalIntegral.integral_hasDerivAt_right
          ((hgt_c.abs.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
          ((hgt_c.abs.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (hgt_c.abs.continuousAt (Icc_mem_nhds hx.1 hx.2))
      have hF_d : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y,
          Real.exp (-(M * s)) * |kernelVolterraFt lam mu r cHat cHat_t t s|)
          (Real.exp (-(M * x)) * |kernelVolterraFt lam mu r cHat cHat_t t x|) x :=
        intervalIntegral.integral_hasDerivAt_right
          ((hfc.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
          ((hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (hfc.continuousAt (Icc_mem_nhds hx.1 hx.2))
      have hexp_d : HasDerivAt (fun y ↦ Real.exp (-(M * y)))
          (Real.exp (-(M * x)) * -(M * 1)) x := (((hasDerivAt_id x).const_mul M).neg).exp
      exact ((hexp_d.mul hG_d).sub hF_d).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hG_d : HasDerivAt G |gt x| x :=
        intervalIntegral.integral_hasDerivAt_right
          ((hgt_c.abs.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
          ((hgt_c.abs.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (hgt_c.abs.continuousAt (Icc_mem_nhds hx.1 hx.2))
      have hF_d : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y,
          Real.exp (-(M * s)) * |kernelVolterraFt lam mu r cHat cHat_t t s|)
          (Real.exp (-(M * x)) * |kernelVolterraFt lam mu r cHat cHat_t t x|) x :=
        intervalIntegral.integral_hasDerivAt_right
          ((hfc.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
          ((hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (hfc.continuousAt (Icc_mem_nhds hx.1 hx.2))
      have hexp_d : HasDerivAt (fun y ↦ Real.exp (-(M * y)))
          (Real.exp (-(M * x)) * -(M * 1)) x := (((hasDerivAt_id x).const_mul M).neg).exp
      have hH_d : HasDerivAt H
          (Real.exp (-(M * x)) * -(M * 1) * G x + Real.exp (-(M * x)) * |gt x| -
            Real.exp (-(M * x)) * |kernelVolterraFt lam mu r cHat cHat_t t x|) x :=
        (hexp_d.mul hG_d).sub hF_d
      rw [hH_d.deriv]
      have hpt := hgt_vol x ⟨hx.1.le, hx.2.le⟩
      have hexp_pos : 0 < Real.exp (-(M * x)) := Real.exp_pos _
      nlinarith
  have hH1 : H 1 ≤ H 0 := hH_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hH0 : H 0 = 0 := by simp [H, G]
  have hG1_le : Real.exp (-M) * G 1 ≤ ∫ s in (0 : ℝ)..1,
      |kernelVolterraFt lam mu r cHat cHat_t t s| := by
    have hle1 : Real.exp (-M) * G 1 ≤ ∫ s in (0 : ℝ)..1,
        Real.exp (-(M * s)) * |kernelVolterraFt lam mu r cHat cHat_t t s| := by
      dsimp only [H] at hH1; rw [mul_one] at hH1; linarith
    refine hle1.trans (intervalIntegral.integral_mono_on zero_le_one
      (hfc.intervalIntegrable_of_Icc zero_le_one)
      (hFt_c.abs.intervalIntegrable_of_Icc zero_le_one) fun s hs ↦ ?_)
    have hM0 : 0 ≤ M := by positivity
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hM0 hs.1)))
  calc G 1 = Real.exp M * (Real.exp (-M) * G 1) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp M * ∫ s in (0 : ℝ)..1, |kernelVolterraFt lam mu r cHat cHat_t t s| :=
        mul_le_mul_of_nonneg_left hG1_le (Real.exp_pos M).le
    _ ≤ Real.exp M * (CF * ∫ s in (0 : ℝ)..1, |cHat_t s t|) :=
        mul_le_mul_of_nonneg_left hFt_int (Real.exp_pos M).le
    _ = Real.exp M * CF * ∫ s in (0 : ℝ)..1, |cHat_t s t| := by ring

/-- Explicit Schur `L¹ → L²` operator-norm constant for `K^u_t` and `K^v_t`. -/
def kernelTimeSchurConst (lam mu r cBar : ℝ) : ℝ :=
  let K0 := lam * |r| / (mu * (lam + mu))
  let M := K0 * max cBar 1
  let Bg := (max cBar 1 / (lam + mu)) * Real.exp M
  let CF := 1 / lam + K0 * Bg * ((lam + mu) / lam)
  let Cg := Real.exp M * CF
  max ((lam * |r| / mu) * Cg)
    (max (1 / mu) (1 / lam) + K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg))

theorem kernelTimeSchurConst_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r cBar : ℝ) :
    0 < kernelTimeSchurConst lam mu r cBar := by
  rw [kernelTimeSchurConst]
  have h1 : 0 < max (1 / mu) (1 / lam) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h2 : 0 ≤ lam * |r| / (mu * (lam + mu)) *
      ((max cBar 1 / (lam + mu)) * Real.exp (lam * |r| / (mu * (lam + mu)) * max cBar 1) *
        ((lam + mu) / lam) + max cBar 1 * (Real.exp (lam * |r| / (mu * (lam + mu)) * max cBar 1) *
        (1 / lam + lam * |r| / (mu * (lam + mu)) * ((max cBar 1 / (lam + mu)) *
          Real.exp (lam * |r| / (mu * (lam + mu)) * max cBar 1)) * ((lam + mu) / lam)))) := by
    positivity
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Schur `L¹ → L²` bound for the integral operator with kernel `K^v_t(x, ξ, t)`. -/
theorem kernelKv_t_schur_L2_le {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_t : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip)
    (hct : ContinuousOn (Function.uncurry cHat_t) spaceTimeStrip)
    (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), |cHat x t| ≤ cBar)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..x, kernelKv_t lam mu r cHat cHat_t (x, ξ) t * h ξ) ^ 2 ≤
      (kernelTimeSchurConst lam mu r cBar) ^ 2 * (∫ s in (0 : ℝ)..1, |cHat_t s t|) ^ 2 *
        ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2 := by
  have hI1_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |cHat_t s t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  set C := kernelTimeSchurConst lam mu r cBar
  have hC_pos : 0 < C := kernelTimeSchurConst_pos hlam hmu r cBar
  have hgt_L1 := kernelTrace_t_L1_le (r := r) hlam hmu hc hct hc_bd ht
  have hgt_c : ContinuousOn (fun s ↦ kernelTrace_t lam mu r cHat cHat_t s t) (Icc 0 1) :=
    (continuousOn_kernelTrace_t hlam hmu hc hct).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hKv_c : ContinuousOn (fun p : ℝ × ℝ ↦ kernelKv_t lam mu r cHat cHat_t p t) kernelTriangle :=
    (continuousOn_kernelKv_t hlam hmu hc hct).comp
      (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, ht⟩
  have hCv_le : (lam * |r| / mu) * (Real.exp (lam * |r| / (mu * (lam + mu)) * max cBar 1) *
      (1 / lam + lam * |r| / (mu * (lam + mu)) * (max cBar 1 / (lam + mu) *
        Real.exp (lam * |r| / (mu * (lam + mu)) * max cBar 1)) * ((lam + mu) / lam))) ≤ C :=
    le_max_left _ _
  have hrow : ∀ x ∈ Icc (0 : ℝ) 1, ∫ ξ in (0 : ℝ)..x, |kernelKv_t lam mu r cHat cHat_t (x, ξ) t| ≤
      C * ∫ s in (0 : ℝ)..1, |cHat_t s t| := fun x hx ↦ by
    have heq : (∫ ξ in (0 : ℝ)..x, |kernelKv_t lam mu r cHat cHat_t (x, ξ) t|) =
        (lam * |r| / mu) * ∫ ξ in (0 : ℝ)..x,
          |kernelTrace_t lam mu r cHat cHat_t (-1 * ξ + x) t| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [kernelKv_t_apply, abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hmu]
      ring_nf
    rw [heq]
    have haff := integral_affine_abs_le hgt_c (a := -1) (b := x) (by norm_num) hx.1
      fun ξ hξ ↦ ⟨by linarith [hξ.2], by linarith [hξ.1, hx.2]⟩
    simp only [abs_neg, abs_one, div_one, one_mul] at haff
    calc _ ≤ (lam * |r| / mu) * ∫ s in (0 : ℝ)..1, |kernelTrace_t lam mu r cHat cHat_t s t| :=
          mul_le_mul_of_nonneg_left haff (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hgt_L1 (by positivity)).trans (by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCv_le hI1_nn)
  have hcol : ∀ ξ ∈ Icc (0 : ℝ) 1, ∫ x in ξ..1, |kernelKv_t lam mu r cHat cHat_t (x, ξ) t| ≤
      C * ∫ s in (0 : ℝ)..1, |cHat_t s t| := fun ξ hξ ↦ by
    have heq : (∫ x in ξ..1, |kernelKv_t lam mu r cHat cHat_t (x, ξ) t|) =
        (lam * |r| / mu) * ∫ x in ξ..1, |kernelTrace_t lam mu r cHat cHat_t (x + -ξ) t| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [kernelKv_t_apply, abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hmu]
      ring_nf
    rw [heq]
    have haff := integral_affine_abs_le hgt_c (a := 1) (b := -ξ) one_ne_zero hξ.2
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, hξ.1]⟩
    simp only [abs_one, div_one, one_mul] at haff
    calc _ ≤ (lam * |r| / mu) * ∫ s in (0 : ℝ)..1, |kernelTrace_t lam mu r cHat cHat_t s t| :=
          mul_le_mul_of_nonneg_left haff (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hgt_L1 (by positivity)).trans (by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCv_le hI1_nn)
  have hschur := schur_volterra_L2_bound (mul_nonneg hC_pos.le hI1_nn) hKv_c hh hrow hcol
  exact hschur.trans_eq (by ring)

/-- Schur `L¹ → L²` bound for the integral operator with kernel `K^u_t(x, ξ, t)`. -/
theorem kernelKu_t_schur_L2_le {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_t : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip)
    (hct : ContinuousOn (Function.uncurry cHat_t) spaceTimeStrip)
    (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), |cHat x t| ≤ cBar)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..x, kernelKu_t lam mu r cHat cHat_t (x, ξ) t * h ξ) ^ 2 ≤
      (kernelTimeSchurConst lam mu r cBar) ^ 2 * (∫ s in (0 : ℝ)..1, |cHat_t s t|) ^ 2 *
        ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2 := by
  have hlm := add_pos hlam hmu
  have hI1_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |cHat_t s t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  set K0 := lam * |r| / (mu * (lam + mu))
  set M := K0 * max cBar 1
  set Bg := (max cBar 1 / (lam + mu)) * Real.exp M
  set CF := 1 / lam + K0 * Bg * ((lam + mu) / lam)
  set Cg := Real.exp M * CF
  set C := kernelTimeSchurConst lam mu r cBar
  have hC_pos : 0 < C := kernelTimeSchurConst_pos hlam hmu r cBar
  have hgt_L1 := kernelTrace_t_L1_le (r := r) hlam hmu hc hct hc_bd ht
  have hc_slice : ContinuousOn (fun s ↦ cHat s t) (Icc 0 1) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hct_slice : ContinuousOn (fun s ↦ cHat_t s t) (Icc 0 1) :=
    hct.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hgt_c : ContinuousOn (fun s ↦ kernelTrace_t lam mu r cHat cHat_t s t) (Icc 0 1) :=
    (continuousOn_kernelTrace_t hlam hmu hc hct).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hKu_c : ContinuousOn (fun p : ℝ × ℝ ↦ kernelKu_t lam mu r cHat cHat_t p t) kernelTriangle :=
    (continuousOn_kernelKu_t hlam hmu hc hct).comp
      (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, ht⟩
  have hg_bd : ∀ σ ∈ Icc (0 : ℝ) 1, |kernelTrace lam mu r (fun s ↦ cHat s t) σ| ≤ Bg :=
    fun σ hσ ↦ abs_kernelTrace_le_raw hlam hmu hc_slice (fun s hs ↦ hc_bd s hs t ht) hσ
  have hpt : ∀ p ∈ kernelTriangle, |kernelKu_t lam mu r cHat cHat_t p t| ≤
      |cHat_t ((lam * p.1 + mu * p.2) / (lam + mu)) t| / (lam + mu) +
        K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg) * ∫ s in (0 : ℝ)..1, |cHat_t s t| := by
    intro p hp
    have hp_m := hp; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
    rw [kernelKu_t_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_neg, abs_of_pos hlm]
    · rw [abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (mul_pos hmu hlm),
        show K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg) * ∫ s in (0 : ℝ)..1, |cHat_t s t| =
          K0 * ((Bg * ((lam + mu) / lam) + max cBar 1 * Cg) *
            ∫ s in (0 : ℝ)..1, |cHat_t s t|) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (sub_nonneg.mpr hp.2.1)
        (f := fun σ ↦ cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
            kernelTrace lam mu r (fun s ↦ cHat s t) σ +
          cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
            kernelTrace_t lam mu r cHat cHat_t σ t)
      rw [Real.norm_eq_abs] at hnorm
      have hi1 : ContinuousOn (fun σ ↦ cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
          kernelTrace lam mu r (fun s ↦ cHat s t) σ) (Icc 0 (p.1 - p.2)) :=
        (hct_slice.comp (by fun_prop) fun σ hσ ↦ char_slice_mem_unit hlam hmu hp_m hσ).mul
          ((continuousOn_kernelTrace hlam hmu r hc_slice).mono
            (Icc_subset_Icc_right (by linarith [hp.1, hp.2.2])))
      have hi2 : ContinuousOn (fun σ ↦ cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
          kernelTrace_t lam mu r cHat cHat_t σ t) (Icc 0 (p.1 - p.2)) :=
        (hc_slice.comp (by fun_prop) fun σ hσ ↦ char_slice_mem_unit hlam hmu hp_m hσ).mul
          (hgt_c.mono (Icc_subset_Icc_right (by linarith [hp.1, hp.2.2])))
      have hA_c : ContinuousOn (fun σ ↦ Bg * |cHat_t (-(lam / (lam + mu)) * σ +
          (lam * p.1 + mu * p.2) / (lam + mu)) t|) (Icc 0 (p.1 - p.2)) :=
        continuousOn_const.mul ((hct_slice.comp (by fun_prop) fun σ hσ ↦ by
          have ha := char_slice_mem_unit hlam hmu hp_m hσ
          rwa [show -(lam / (lam + mu)) * σ + (lam * p.1 + mu * p.2) / (lam + mu) =
            (lam * p.1 + mu * p.2 - lam * σ) / (lam + mu) by ring]).abs)
      have hB_c : ContinuousOn (fun σ ↦ max cBar 1 * |kernelTrace_t lam mu r cHat cHat_t σ t|)
          (Icc 0 (p.1 - p.2)) :=
        continuousOn_const.mul (hgt_c.mono (Icc_subset_Icc_right (by linarith [hp.1, hp.2.2]))).abs
      have htri_int : ∫ σ in (0 : ℝ)..(p.1 - p.2), |cHat_t ((lam * p.1 + mu * p.2 - lam * σ) /
            (lam + mu)) t * kernelTrace lam mu r (fun s ↦ cHat s t) σ +
          cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
            kernelTrace_t lam mu r cHat cHat_t σ t| ≤
          (∫ σ in (0 : ℝ)..(p.1 - p.2), Bg * |cHat_t (-(lam / (lam + mu)) * σ +
            (lam * p.1 + mu * p.2) / (lam + mu)) t|) +
          ∫ σ in (0 : ℝ)..(p.1 - p.2), max cBar 1 * |kernelTrace_t lam mu r cHat cHat_t σ t| := by
        rw [← intervalIntegral.integral_add (hA_c.intervalIntegrable_of_Icc (sub_nonneg.mpr hp.2.1))
          (hB_c.intervalIntegrable_of_Icc (sub_nonneg.mpr hp.2.1))]
        refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hp.2.1)
          ((hi1.add hi2).abs.intervalIntegrable_of_Icc (sub_nonneg.mpr hp.2.1))
          ((hA_c.add hB_c).intervalIntegrable_of_Icc (sub_nonneg.mpr hp.2.1)) fun σ hσ ↦ ?_
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, mul_comm Bg, show -(lam / (lam + mu)) * σ +
              (lam * p.1 + mu * p.2) / (lam + mu) =
              (lam * p.1 + mu * p.2 - lam * σ) / (lam + mu) by ring]
          exact mul_le_mul_of_nonneg_left
            (hg_bd σ ⟨hσ.1, hσ.2.trans (by linarith [hp.1, hp.2.2])⟩) (abs_nonneg _)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((hc_bd _ (char_slice_mem_unit hlam hmu hp_m hσ) t ht).trans (le_max_left cBar 1))
            (abs_nonneg _)
      have ha1 := integral_affine_abs_le hct_slice (a := -(lam / (lam + mu)))
        (b := (lam * p.1 + mu * p.2) / (lam + mu))
        (by linarith [show 0 < lam / (lam + mu) by positivity]) (sub_nonneg.mpr hp.2.1)
        fun σ hσ ↦ by
          dsimp only
          rw [show -(lam / (lam + mu)) * σ + (lam * p.1 + mu * p.2) / (lam + mu) =
            (lam * p.1 + mu * p.2 - lam * σ) / (lam + mu) by ring]
          exact char_slice_mem_unit hlam hmu hp_m hσ
      rw [abs_neg, abs_of_pos (div_pos hlam hlm), one_div, inv_div] at ha1
      have ha2 : ∫ σ in (0 : ℝ)..(p.1 - p.2), |kernelTrace_t lam mu r cHat cHat_t σ t| ≤
          ∫ σ in (0 : ℝ)..1, |kernelTrace_t lam mu r cHat cHat_t σ t| := by
        have hlen : p.1 - p.2 ≤ 1 := by linarith [hp.1, hp.2.2]
        have hi_a : IntervalIntegrable (fun σ ↦ |kernelTrace_t lam mu r cHat cHat_t σ t|)
            volume 0 (p.1 - p.2) :=
          (hgt_c.abs.mono (Icc_subset_Icc_right hlen)).intervalIntegrable_of_Icc
            (sub_nonneg.mpr hp.2.1)
        have hi_b : IntervalIntegrable (fun σ ↦ |kernelTrace_t lam mu r cHat cHat_t σ t|)
            volume (p.1 - p.2) 1 :=
          (hgt_c.abs.mono (Icc_subset_Icc_left (sub_nonneg.mpr hp.2.1))).intervalIntegrable_of_Icc
            hlen
        have hnn_b : 0 ≤ ∫ σ in (p.1 - p.2)..1, |kernelTrace_t lam mu r cHat cHat_t σ t| :=
          intervalIntegral.integral_nonneg hlen fun _ _ ↦ abs_nonneg _
        have hadj := intervalIntegral.integral_add_adjacent_intervals hi_a hi_b
        linarith
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at htri_int
      have h1_bd := mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ Bg)
      have h2_bd := mul_le_mul_of_nonneg_left (ha2.trans hgt_L1) (by positivity : 0 ≤ max cBar 1)
      calc _ ≤ _ := hnorm.trans htri_int
        _ ≤ Bg * (((lam + mu) / lam) * ∫ s in (0 : ℝ)..1, |cHat_t s t|) +
            max cBar 1 * (Cg * ∫ s in (0 : ℝ)..1, |cHat_t s t|) := add_le_add h1_bd h2_bd
        _ = (Bg * ((lam + mu) / lam) + max cBar 1 * Cg) *
            ∫ s in (0 : ℝ)..1, |cHat_t s t| := by ring
  have hCu_le : max (1 / mu) (1 / lam) + K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg) ≤ C :=
    le_max_right _ _
  have hrow : ∀ x ∈ Icc (0 : ℝ) 1, ∫ ξ in (0 : ℝ)..x, |kernelKu_t lam mu r cHat cHat_t (x, ξ) t| ≤
      C * ∫ s in (0 : ℝ)..1, |cHat_t s t| := fun x hx ↦ by
    have hK_x : ContinuousOn (fun ξ ↦ |kernelKu_t lam mu r cHat cHat_t (x, ξ) t|) (Icc 0 x) :=
      (hKu_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦ ⟨hξ.1, hξ.2, hx.2⟩).abs
    have hL_x : ContinuousOn (fun ξ ↦ |cHat_t ((lam * x + mu * ξ) / (lam + mu)) t| / (lam + mu))
        (Icc 0 x) :=
      ((hct_slice.comp (by fun_prop) fun (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) x) ↦
        char_arg_mem_unit hlam hmu ⟨hξ.1, hξ.2, hx.2⟩).abs).div_const _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hx.1
      (hK_x.intervalIntegrable_of_Icc hx.1)
      ((hL_x.add continuousOn_const).intervalIntegrable_of_Icc hx.1) fun ξ hξ ↦
      hpt (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hL_x.intervalIntegrable_of_Icc hx.1)
      (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have haff := integral_affine_abs_le hct_slice (a := mu / (lam + mu))
      (b := lam * x / (lam + mu)) (div_pos hmu hlm).ne' hx.1 fun ξ hξ ↦ by
        dsimp only
        rw [show mu / (lam + mu) * ξ + lam * x / (lam + mu) = (lam * x + mu * ξ) / (lam + mu) by
          ring]
        exact char_arg_mem_unit hlam hmu ⟨hξ.1, hξ.2, hx.2⟩
    rw [abs_of_pos (div_pos hmu hlm), one_div, inv_div] at haff
    have h1 : ∫ ξ in (0 : ℝ)..x, |cHat_t ((lam * x + mu * ξ) / (lam + mu)) t| / (lam + mu) ≤
        (1 / mu) * ∫ s in (0 : ℝ)..1, |cHat_t s t| := by
      have heq : (∫ ξ in (0 : ℝ)..x, |cHat_t ((lam * x + mu * ξ) / (lam + mu)) t| / (lam + mu)) =
          (1 / (lam + mu)) * ∫ ξ in (0 : ℝ)..x,
            |cHat_t (mu / (lam + mu) * ξ + lam * x / (lam + mu)) t| := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by
          rw [show mu / (lam + mu) * ξ + lam * x / (lam + mu) =
            (lam * x + mu * ξ) / (lam + mu) by ring]; ring
      rw [heq]
      calc _ ≤ (1 / (lam + mu)) * (((lam + mu) / mu) * ∫ s in (0 : ℝ)..1, |cHat_t s t|) :=
            mul_le_mul_of_nonneg_left haff (by positivity)
        _ = (1 / mu) * ∫ s in (0 : ℝ)..1, |cHat_t s t| := by field_simp [hlm.ne']
    have h2 : x * (K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg) *
        ∫ s in (0 : ℝ)..1, |cHat_t s t|) ≤
        K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg) * ∫ s in (0 : ℝ)..1, |cHat_t s t| :=
      mul_le_of_le_one_left (by positivity) hx.2
    have hmax : (1 / mu) * ∫ s in (0 : ℝ)..1, |cHat_t s t| ≤
        max (1 / mu) (1 / lam) * ∫ s in (0 : ℝ)..1, |cHat_t s t| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hI1_nn
    calc _ ≤ _ := hmono
      _ ≤ (max (1 / mu) (1 / lam) + K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg)) *
            ∫ s in (0 : ℝ)..1, |cHat_t s t| := by linarith
      _ ≤ C * ∫ s in (0 : ℝ)..1, |cHat_t s t| := mul_le_mul_of_nonneg_right hCu_le hI1_nn
  have hcol : ∀ ξ ∈ Icc (0 : ℝ) 1, ∫ x in ξ..1, |kernelKu_t lam mu r cHat cHat_t (x, ξ) t| ≤
      C * ∫ s in (0 : ℝ)..1, |cHat_t s t| := fun ξ hξ ↦ by
    have hK_ξ : ContinuousOn (fun x ↦ |kernelKu_t lam mu r cHat cHat_t (x, ξ) t|) (Icc ξ 1) :=
      (hKu_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun (x : ℝ) (hx : x ∈ Icc ξ 1) ↦ ⟨hξ.1, hx.1, hx.2⟩).abs
    have hL_ξ : ContinuousOn (fun x ↦ |cHat_t ((lam * x + mu * ξ) / (lam + mu)) t| / (lam + mu))
        (Icc ξ 1) :=
      ((hct_slice.comp (by fun_prop) fun (x : ℝ) (hx : x ∈ Icc ξ 1) ↦
        char_arg_mem_unit hlam hmu ⟨hξ.1, hx.1, hx.2⟩).abs).div_const _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hξ.2
      (hK_ξ.intervalIntegrable_of_Icc hξ.2)
      ((hL_ξ.add continuousOn_const).intervalIntegrable_of_Icc hξ.2) fun x hx ↦
      hpt (x, ξ) ⟨hξ.1, hx.1, hx.2⟩
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hL_ξ.intervalIntegrable_of_Icc hξ.2)
      (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have haff := integral_affine_abs_le hct_slice (a := lam / (lam + mu))
      (b := mu * ξ / (lam + mu)) (div_pos hlam hlm).ne' hξ.2 fun x hx ↦ by
        dsimp only
        rw [show lam / (lam + mu) * x + mu * ξ / (lam + mu) = (lam * x + mu * ξ) / (lam + mu) by
          ring]
        exact char_arg_mem_unit hlam hmu ⟨hξ.1, hx.1, hx.2⟩
    rw [abs_of_pos (div_pos hlam hlm), one_div, inv_div] at haff
    have h1 : ∫ x in ξ..1, |cHat_t ((lam * x + mu * ξ) / (lam + mu)) t| / (lam + mu) ≤
        (1 / lam) * ∫ s in (0 : ℝ)..1, |cHat_t s t| := by
      have heq : (∫ x in ξ..1, |cHat_t ((lam * x + mu * ξ) / (lam + mu)) t| / (lam + mu)) =
          (1 / (lam + mu)) * ∫ x in ξ..1,
            |cHat_t (lam / (lam + mu) * x + mu * ξ / (lam + mu)) t| := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          rw [show lam / (lam + mu) * x + mu * ξ / (lam + mu) =
            (lam * x + mu * ξ) / (lam + mu) by ring]; ring
      rw [heq]
      calc _ ≤ (1 / (lam + mu)) * (((lam + mu) / lam) * ∫ s in (0 : ℝ)..1, |cHat_t s t|) :=
            mul_le_mul_of_nonneg_left haff (by positivity)
        _ = (1 / lam) * ∫ s in (0 : ℝ)..1, |cHat_t s t| := by field_simp [hlm.ne']
    have h2 : (1 - ξ) * (K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg) *
        ∫ s in (0 : ℝ)..1, |cHat_t s t|) ≤
        K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg) * ∫ s in (0 : ℝ)..1, |cHat_t s t| :=
      mul_le_of_le_one_left (by positivity) (by linarith [hξ.1])
    have hmax : (1 / lam) * ∫ s in (0 : ℝ)..1, |cHat_t s t| ≤
        max (1 / mu) (1 / lam) * ∫ s in (0 : ℝ)..1, |cHat_t s t| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hI1_nn
    calc _ ≤ _ := hmono
      _ ≤ (max (1 / mu) (1 / lam) + K0 * (Bg * ((lam + mu) / lam) + max cBar 1 * Cg)) *
            ∫ s in (0 : ℝ)..1, |cHat_t s t| := by linarith
      _ ≤ C * ∫ s in (0 : ℝ)..1, |cHat_t s t| := mul_le_mul_of_nonneg_right hCu_le hI1_nn
  have hschur := schur_volterra_L2_bound (mul_nonneg hC_pos.le hI1_nn) hKu_c hh hrow hcol
  exact hschur.trans_eq (by ring)

/-- **Lemma 1** (`IFAC_TrafficFlow.tex`, lines 177–188):
For `λ, μ > 0`, `r ∈ ℝ`, `c̄ ≥ 0`, and any `C¹` parameter trajectory `ĉ` with `|ĉ(x, t)| ≤ c̄`,
the kernel PDE `\eqref{eq:kernel_1}`–`\eqref{eq:kernel_4}` admits a unique `C¹(𝒯)` solution
`(K^u, K^v)` at every `t ≥ 0`, uniformly bounded by `K̄ = kernelBoundKBar λ μ r c̄`, differentiable
in time with derivatives `(K^u_t, K^v_t)` satisfying `L¹ → L²` Schur operator bounds controlled
by `ĉ_t`. -/
theorem lemma_1_kernel_wellposedness {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_x cHat_t : ℝ → ℝ → ℝ}
    (hc1 : IsC1OnStrip cHat cHat_x cHat_t)
    (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), |cHat x t| ≤ cBar) :
    let Ku := fun p t ↦ kernelKu lam mu r (fun s ↦ cHat s t) p
    let Kv := fun p t ↦ kernelKv lam mu r (fun s ↦ cHat s t) p
    let Ku_t := kernelKu_t lam mu r cHat cHat_t
    let Kv_t := kernelKv_t lam mu r cHat cHat_t
    (∀ t ∈ Ici (0 : ℝ), IsKernelPDESol lam mu r (fun s ↦ cHat s t) (fun p ↦ Ku p t)
      (fun p ↦ Kv p t)) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ Ku' Kv', IsKernelPDESol lam mu r (fun s ↦ cHat s t) Ku' Kv' →
      EqOn Ku' (fun p ↦ Ku p t) kernelTriangle ∧ EqOn Kv' (fun p ↦ Kv p t) kernelTriangle) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ p ∈ kernelTriangle,
      |Ku p t| ≤ kernelBoundKBar lam mu r cBar ∧ |Kv p t| ≤ kernelBoundKBar lam mu r cBar) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ p ∈ kernelTriangle,
      HasDerivWithinAt (fun τ ↦ Ku p τ) (Ku_t p t) (Ici 0) t ∧
      HasDerivWithinAt (fun τ ↦ Kv p τ) (Kv_t p t) (Ici 0) t) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ h : ℝ → ℝ, ContinuousOn h (Icc (0 : ℝ) 1) →
      (∫ x in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..x, Ku_t (x, ξ) t * h ξ) ^ 2 ≤
        (kernelTimeSchurConst lam mu r cBar) ^ 2 * (∫ s in (0 : ℝ)..1, |cHat_t s t|) ^ 2 *
          ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2) ∧
      (∫ x in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..x, Kv_t (x, ξ) t * h ξ) ^ 2 ≤
        (kernelTimeSchurConst lam mu r cBar) ^ 2 * (∫ s in (0 : ℝ)..1, |cHat_t s t|) ^ 2 *
          ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2)) := by
  have hc_cont := (isC1OnStrip_iff _ _ _).mp hc1 |>.1
  have hcx_cont := (isC1OnStrip_iff _ _ _).mp hc1 |>.2.1
  have hct_cont := (isC1OnStrip_iff _ _ _).mp hc1 |>.2.2.1
  refine ⟨fun t ht ↦ ?_, fun t ht Ku' Kv' hsol ↦ ?_, fun t ht p hp ↦ ?_,
    fun t ht p hp ↦ ⟨hasDerivWithinAt_kernelKu_t hlam hmu hc1 hp ht,
      hasDerivWithinAt_kernelKv_t hlam hmu hc1 hp ht⟩,
    fun t ht h hh ↦ ⟨kernelKu_t_schur_L2_le hlam hmu hc_cont hct_cont hc_bd ht hh,
      kernelKv_t_schur_L2_le hlam hmu hc_cont hct_cont hc_bd ht hh⟩⟩
  · exact isKernelPDESol_kernelKu_kernelKv (r := r) hlam hmu
      (hc_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩)
      (hcx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩)
      (fun x hx ↦ hc1.hasDerivWithinAt_x ht hx)
  · exact hsol.eqOn hlam hmu
      (hc_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩)
  · have hc_t : ContinuousOn (fun s ↦ cHat s t) (Icc 0 1) :=
      hc_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
    exact ⟨abs_kernelKu_le hlam hmu hc_t (fun s hs ↦ hc_bd s hs t ht) hp,
      abs_kernelKv_le hlam hmu hc_t (fun s hs ↦ hc_bd s hs t ht) hp⟩

end

end

end Papers.arxiv_2505_07353
