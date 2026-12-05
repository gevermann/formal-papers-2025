module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hötten, Jenny Niebsch, Ronny Ramlau,
   Walter Zulehner, "Heat Conduction with Phase Change in Permafrost Modules of Vegetation
   Models", arXiv:2504.02475, https://arxiv.org/abs/2504.02475. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_02475.EnthalpyModel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time Discretization of the Weak Enthalpy Model

Formalization of Section 3.1 (`\subsection{Time discretization}`) of David Hötten,
Jenny Niebsch, Ronny Ramlau, and Walter Zulehner, *"Heat Conduction with Phase Change in
Permafrost Modules of Vegetation Models"* (`arXiv:2504.02475v1`).

## Main declarations

- `timeCutoff`, `timeCutoff_of_le_left`, `timeCutoff_of_ge_right`,
  `timeCutoff_of_mem_left_ramp`, `timeCutoff_of_mem_plateau`, `timeCutoff_of_mem_right_ramp`,
  `continuous_timeCutoff`, `timeCutoff_mem_Icc`, `hasDerivAt_timeCutoff_left_ramp`,
  `hasDerivAt_timeCutoff_plateau`, `hasDerivAt_timeCutoff_right_ramp`,
  `hasDerivAt_timeCutoff_outside`: trapezoidal time-cutoff function `χ_ε(t)` (`fig:aux_funct`),
  its piecewise affine formulas, continuity, bounds, and interior derivatives.
- `weak_timeCutoff_identity`, `weak_time_restricted_identity`, `IsTimeDiscreteStep`: the
  `ε`-step weak test identity (`eq:weak_AltTestFnc`), its `ε → 0⁺` limit
  (`eq:time_restricted_weak`), and the `θ`-method time-discrete problem (`lines 233–244`).

## Source correspondence

- Time discretization (`\subsection{Time discretization}`, `fig:aux_funct`,
  `eq:weak_AltTestFnc`, `eq:time_restricted_weak`, `Time Discrete Problem`):
  `main.tex` (lines 184–244).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02475

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval

/-! ### 1. Auxiliary Trapezoidal Time Cutoff `χ_ε` -/

/-- Auxiliary trapezoidal time-cutoff function `χ_ε(t)` (`fig:aux_funct`, lines 189–191):
`χ_ε(t) = min(1, max(t - t₁, 0) / ε, max(t₂ - t, 0) / ε)`. -/
noncomputable def timeCutoff (t₁ t₂ ε t : ℝ) : ℝ :=
  min 1 (min (max (t - t₁) 0 / ε) (max (t₂ - t) 0 / ε))

/-- Definitional unfolding of `timeCutoff`. -/
theorem timeCutoff_def (t₁ t₂ ε t : ℝ) :
    timeCutoff t₁ t₂ ε t = min 1 (min (max (t - t₁) 0 / ε) (max (t₂ - t) 0 / ε)) := rfl

/-- To the left of `t₁` (`t ≤ t₁`), `timeCutoff t₁ t₂ ε t = 0` whenever `0 < ε`. -/
theorem timeCutoff_of_le_left {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (ht : t ≤ t₁) :
    timeCutoff t₁ t₂ ε t = 0 := by
  have h1 : max (t - t₁) 0 / ε = 0 := by rw [max_eq_right (sub_nonpos.mpr ht), zero_div]
  rw [timeCutoff_def, h1, min_eq_left (div_nonneg (le_max_right _ _) hε.le),
    min_eq_right zero_le_one]

/-- At `t = 0`, `timeCutoff t₁ t₂ ε 0 = 0` whenever `0 < ε` and `0 ≤ t₁`. -/
theorem timeCutoff_zero {t₁ t₂ ε : ℝ} (hε : 0 < ε) (ht₁ : 0 ≤ t₁) :
    timeCutoff t₁ t₂ ε 0 = 0 := timeCutoff_of_le_left hε ht₁

/-- To the right of `t₂` (`t₂ ≤ t`), `timeCutoff t₁ t₂ ε t = 0` whenever `0 < ε`. -/
theorem timeCutoff_of_ge_right {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (ht : t₂ ≤ t) :
    timeCutoff t₁ t₂ ε t = 0 := by
  have h2 : max (t₂ - t) 0 / ε = 0 := by rw [max_eq_right (sub_nonpos.mpr ht), zero_div]
  rw [timeCutoff_def, h2, min_eq_right (div_nonneg (le_max_right _ _) hε.le),
    min_eq_right zero_le_one]

/-- At `t = T`, `timeCutoff t₁ t₂ ε T = 0` whenever `0 < ε` and `t₂ ≤ T`. -/
theorem timeCutoff_T {t₁ t₂ ε T : ℝ} (hε : 0 < ε) (ht₂ : t₂ ≤ T) :
    timeCutoff t₁ t₂ ε T = 0 := timeCutoff_of_ge_right hε ht₂

/-- On the left ramp `[t₁, t₁ + ε]`, `timeCutoff t₁ t₂ ε t = (t - t₁) / ε` when `0 < ε` and
`ε < (t₂ - t₁) / 2`. -/
theorem timeCutoff_of_mem_left_ramp {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (ht : t ∈ Icc t₁ (t₁ + ε)) :
    timeCutoff t₁ t₂ ε t = (t - t₁) / ε := by
  rw [timeCutoff_def, max_eq_left (sub_nonneg.mpr ht.1), max_eq_left (by linarith [ht.2]),
    min_eq_left (div_le_div_of_nonneg_right (by linarith [ht.2]) hε.le),
    min_eq_right ((div_le_one hε).mpr (by linarith [ht.2]))]

/-- On the plateau `[t₁ + ε, t₂ - ε]`, `timeCutoff t₁ t₂ ε t = 1` whenever `0 < ε`. -/
theorem timeCutoff_of_mem_plateau {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc (t₁ + ε) (t₂ - ε)) :
    timeCutoff t₁ t₂ ε t = 1 := by
  rw [timeCutoff_def, min_eq_left (le_min
    ((one_le_div hε).mpr (le_max_of_le_left (by linarith [ht.1])))
    ((one_le_div hε).mpr (le_max_of_le_left (by linarith [ht.2]))))]

/-- On the right ramp `[t₂ - ε, t₂]`, `timeCutoff t₁ t₂ ε t = (t₂ - t) / ε` when `0 < ε` and
`ε < (t₂ - t₁) / 2`. -/
theorem timeCutoff_of_mem_right_ramp {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (ht : t ∈ Icc (t₂ - ε) t₂) :
    timeCutoff t₁ t₂ ε t = (t₂ - t) / ε := by
  rw [timeCutoff_def, max_eq_left (by linarith [ht.1]), max_eq_left (sub_nonneg.mpr ht.2),
    min_eq_right (div_le_div_of_nonneg_right (by linarith [ht.1]) hε.le),
    min_eq_right ((div_le_one hε).mpr (by linarith [ht.1]))]

/-- Global continuity of `timeCutoff t₁ t₂ ε` on `ℝ`. -/
theorem continuous_timeCutoff (t₁ t₂ ε : ℝ) : Continuous (timeCutoff t₁ t₂ ε) := by
  unfold timeCutoff; fun_prop

/-- Pointwise `[0, 1]` bounds for `timeCutoff t₁ t₂ ε` when `0 < ε`. -/
theorem timeCutoff_mem_Icc {t₁ t₂ ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    timeCutoff t₁ t₂ ε t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_min (div_nonneg (le_max_right _ _) hε.le)
    (div_nonneg (le_max_right _ _) hε.le)), min_le_left _ _⟩

/-- Derivative `1 / ε` of `timeCutoff t₁ t₂ ε` on the open left ramp `(t₁, t₁ + ε)`. -/
theorem hasDerivAt_timeCutoff_left_ramp {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (ht : t ∈ Ioo t₁ (t₁ + ε)) :
    HasDerivAt (timeCutoff t₁ t₂ ε) (1 / ε) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s - t₁) / ε) (1 / ε) t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const t₁).div_const ε
  exact hd.congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      timeCutoff_of_mem_left_ramp hε hε' (Ioo_subset_Icc_self hs)

/-- Derivative `0` of `timeCutoff t₁ t₂ ε` on the open plateau `(t₁ + ε, t₂ - ε)`. -/
theorem hasDerivAt_timeCutoff_plateau {t₁ t₂ ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Ioo (t₁ + ε) (t₂ - ε)) :
    HasDerivAt (timeCutoff t₁ t₂ ε) 0 t :=
  (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      timeCutoff_of_mem_plateau hε (Ioo_subset_Icc_self hs)

/-- Derivative `- (1 / ε)` of `timeCutoff t₁ t₂ ε` on the open right ramp `(t₂ - ε, t₂)`. -/
theorem hasDerivAt_timeCutoff_right_ramp {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (ht : t ∈ Ioo (t₂ - ε) t₂) :
    HasDerivAt (timeCutoff t₁ t₂ ε) (-(1 / ε)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ (t₂ - s) / ε) (-(1 / ε)) t := by
    simpa [one_div, neg_div] using ((hasDerivAt_const t t₂).sub (hasDerivAt_id t)).div_const ε
  exact hd.congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      timeCutoff_of_mem_right_ramp hε hε' (Ioo_subset_Icc_self hs)

/-- Derivative `0` of `timeCutoff t₁ t₂ ε` outside `[t₁, t₂]`. -/
theorem hasDerivAt_timeCutoff_outside {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (ht : t < t₁ ∨ t₂ < t) :
    HasDerivAt (timeCutoff t₁ t₂ ε) 0 t := by
  rcases ht with hlt | hgt
  · exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) fun _ hs ↦
        timeCutoff_of_le_left hε hs.le
  · exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) fun _ hs ↦
        timeCutoff_of_ge_right hε hs.le

/-! ### 2. Time-Restricted Weak Identity and Time-Discrete Problem -/

private lemma cont_intervalIntegrable {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

private noncomputable def cutoffSlopeApprox (t₁ t₂ ε δ s : ℝ) : ℝ :=
  (1 / ε) * (timeCutoff t₁ (t₁ + ε) δ s - timeCutoff (t₂ - ε) t₂ δ s)

private lemma continuous_cutoffSlopeApprox (t₁ t₂ ε δ : ℝ) :
    Continuous (cutoffSlopeApprox t₁ t₂ ε δ) := by
  unfold cutoffSlopeApprox
  exact continuous_const.mul ((continuous_timeCutoff _ _ _).sub (continuous_timeCutoff _ _ _))

private noncomputable def smoothTimeCutoff (t₁ t₂ ε δ t : ℝ) : ℝ :=
  ∫ s in t₁..t, cutoffSlopeApprox t₁ t₂ ε δ s

private lemma hasDerivAt_smoothTimeCutoff (t₁ t₂ ε δ t : ℝ) :
    HasDerivAt (smoothTimeCutoff t₁ t₂ ε δ) (cutoffSlopeApprox t₁ t₂ ε δ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (cont_intervalIntegrable (continuous_cutoffSlopeApprox t₁ t₂ ε δ) t₁ t)
    ((continuous_cutoffSlopeApprox t₁ t₂ ε δ).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_cutoffSlopeApprox t₁ t₂ ε δ).continuousAt

private lemma contDiff_smoothTimeCutoff (t₁ t₂ ε δ : ℝ) :
    ContDiff ℝ 1 (smoothTimeCutoff t₁ t₂ ε δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothTimeCutoff t₁ t₂ ε δ t).differentiableAt, ?_⟩
  convert continuous_cutoffSlopeApprox t₁ t₂ ε δ using 1
  ext t; exact (hasDerivAt_smoothTimeCutoff t₁ t₂ ε δ t).deriv

private lemma smoothTimeCutoff_of_le_left {t₁ t₂ ε δ t : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (hδ : 0 < δ) (ht : t ≤ t₁) :
    smoothTimeCutoff t₁ t₂ ε δ t = 0 := by
  rw [smoothTimeCutoff, intervalIntegral.integral_symm]
  have hz : ∀ s ∈ uIcc t t₁, cutoffSlopeApprox t₁ t₂ ε δ s = 0 := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    unfold cutoffSlopeApprox
    rw [timeCutoff_of_le_left hδ hs.2, timeCutoff_of_le_left hδ (by linarith [hs.2]),
      sub_zero, mul_zero]
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero, neg_zero]

private lemma smoothTimeCutoff_of_ge_right {t₁ t₂ ε δ t : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (hδ : 0 < δ) (ht : t₂ ≤ t) :
    smoothTimeCutoff t₁ t₂ ε δ t = 0 := by
  have hc := continuous_cutoffSlopeApprox t₁ t₂ ε δ
  have hmid : (∫ s in t₁..t₂, cutoffSlopeApprox t₁ t₂ ε δ s) = 0 := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (cont_intervalIntegrable hc t₁ (t₁ + ε)) (cont_intervalIntegrable hc (t₁ + ε) (t₂ - ε))
    have h23 := intervalIntegral.integral_add_adjacent_intervals
      (cont_intervalIntegrable hc t₁ (t₂ - ε)) (cont_intervalIntegrable hc (t₂ - ε) t₂)
    have h1 : (∫ s in t₁..(t₁ + ε), cutoffSlopeApprox t₁ t₂ ε δ s) =
        (1 / ε) * ∫ s in t₁..(t₁ + ε), timeCutoff t₁ (t₁ + ε) δ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs
      unfold cutoffSlopeApprox
      rw [timeCutoff_of_le_left (t₁ := t₂ - ε) (t₂ := t₂) hδ (by linarith [hs.2]), sub_zero]
    have h2 : (∫ s in (t₁ + ε)..(t₂ - ε), cutoffSlopeApprox t₁ t₂ ε δ s) = 0 := by
      have hz : ∀ s ∈ uIcc (t₁ + ε) (t₂ - ε), cutoffSlopeApprox t₁ t₂ ε δ s = 0 := by
        intro s hs
        rw [uIcc_of_le (by linarith)] at hs
        unfold cutoffSlopeApprox
        rw [timeCutoff_of_ge_right hδ hs.1, timeCutoff_of_le_left hδ hs.2, sub_self, mul_zero]
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    have h3 : (∫ s in (t₂ - ε)..t₂, cutoffSlopeApprox t₁ t₂ ε δ s) =
        -((1 / ε) * ∫ s in t₁..(t₁ + ε), timeCutoff t₁ (t₁ + ε) δ s) := by
      have heq : (∫ s in (t₂ - ε)..t₂, cutoffSlopeApprox t₁ t₂ ε δ s) =
          -((1 / ε) * ∫ s in (t₂ - ε)..t₂, timeCutoff (t₂ - ε) t₂ δ s) := by
        rw [← neg_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith)] at hs
        unfold cutoffSlopeApprox
        rw [timeCutoff_of_ge_right hδ (by linarith [hs.1]), zero_sub]
        ring
      rw [heq]
      congr 2
      have hshift := intervalIntegral.integral_comp_add_right
        (fun u ↦ timeCutoff (t₂ - ε) t₂ δ u) (t₂ - ε - t₁) (a := t₁) (b := t₁ + ε)
      have ha : t₁ + (t₂ - ε - t₁) = t₂ - ε := by ring
      have hb : t₁ + ε + (t₂ - ε - t₁) = t₂ := by ring
      rw [ha, hb] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      unfold timeCutoff
      congr 2 <;> ring_nf
    linarith
  rw [smoothTimeCutoff,
    ← intervalIntegral.integral_add_adjacent_intervals (cont_intervalIntegrable hc t₁ t₂)
      (cont_intervalIntegrable hc t₂ t), hmid, zero_add]
  have hz : ∀ s ∈ uIcc t₂ t, cutoffSlopeApprox t₁ t₂ ε δ s = 0 := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    unfold cutoffSlopeApprox
    rw [timeCutoff_of_ge_right hδ (by linarith [hs.1]), timeCutoff_of_ge_right hδ hs.1,
      sub_self, mul_zero]
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]

private lemma norm_cutoffSlopeApprox_le {t₁ t₂ ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (s : ℝ) :
    ‖cutoffSlopeApprox t₁ t₂ ε δ s‖ ≤ 1 / ε := by
  have ha := timeCutoff_mem_Icc (t₁ := t₁) (t₂ := t₁ + ε) hδ s
  have hb := timeCutoff_mem_Icc (t₁ := t₂ - ε) (t₂ := t₂) hδ s
  unfold cutoffSlopeApprox
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
  refine mul_le_of_le_one_right (one_div_pos.mpr hε).le ?_
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma norm_smoothTimeCutoff_le {t₁ t₂ ε δ : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (hδ : 0 < δ) (t : ℝ) :
    ‖smoothTimeCutoff t₁ t₂ ε δ t‖ ≤ 1 := by
  have hc := continuous_cutoffSlopeApprox t₁ t₂ ε δ
  rcases le_total t t₁ with ht1 | ht1
  · rw [smoothTimeCutoff_of_le_left hε hε' hδ ht1, norm_zero]
    exact zero_le_one
  · rcases le_total t₂ t with ht2 | ht2
    · rw [smoothTimeCutoff_of_ge_right hε hε' hδ ht2, norm_zero]
      exact zero_le_one
    · rcases le_total t (t₁ + ε) with hL | hL
      · have hbound : ‖smoothTimeCutoff t₁ t₂ ε δ t‖ ≤ (1 / ε) * |t - t₁| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
            norm_cutoffSlopeApprox_le hε hδ s
        rw [abs_of_nonneg (sub_nonneg.mpr ht1)] at hbound
        exact hbound.trans (by rw [one_div_mul_eq_div, div_le_one hε]; linarith)
      · rcases le_total (t₂ - ε) t with hR | hR
        · have hsub : smoothTimeCutoff t₁ t₂ ε δ t =
              - ∫ s in t..t₂, cutoffSlopeApprox t₁ t₂ ε δ s := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (cont_intervalIntegrable hc t₁ t) (cont_intervalIntegrable hc t t₂)
            have hz := smoothTimeCutoff_of_ge_right hε hε' hδ (le_refl t₂)
            change smoothTimeCutoff t₁ t₂ ε δ t + _ = smoothTimeCutoff t₁ t₂ ε δ t₂ at hadd
            linarith
          rw [hsub, norm_neg]
          have hbound : ‖∫ s in t..t₂, cutoffSlopeApprox t₁ t₂ ε δ s‖ ≤ (1 / ε) * |t₂ - t| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
              norm_cutoffSlopeApprox_le hε hδ s
          rw [abs_of_nonneg (sub_nonneg.mpr ht2)] at hbound
          exact hbound.trans (by rw [one_div_mul_eq_div, div_le_one hε]; linarith)
        · have heq : smoothTimeCutoff t₁ t₂ ε δ t = smoothTimeCutoff t₁ t₂ ε δ (t₁ + ε) := by
            rw [smoothTimeCutoff, smoothTimeCutoff,
              ← intervalIntegral.integral_add_adjacent_intervals
                (cont_intervalIntegrable hc t₁ (t₁ + ε)) (cont_intervalIntegrable hc (t₁ + ε) t)]
            have hz : ∀ s ∈ uIcc (t₁ + ε) t, cutoffSlopeApprox t₁ t₂ ε δ s = 0 := by
              intro s hs
              rw [uIcc_of_le hL] at hs
              unfold cutoffSlopeApprox
              rw [timeCutoff_of_ge_right hδ hs.1, timeCutoff_of_le_left hδ (hs.2.trans hR),
                sub_self, mul_zero]
            rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero, add_zero]
          rw [heq]
          have hbound : ‖smoothTimeCutoff t₁ t₂ ε δ (t₁ + ε)‖ ≤ (1 / ε) * |(t₁ + ε) - t₁| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
              norm_cutoffSlopeApprox_le hε hδ s
          rw [add_sub_cancel_left, abs_of_pos hε, one_div_mul_cancel hε.ne'] at hbound
          exact hbound

private noncomputable def cutoffSlopeLimit (t₁ t₂ ε s : ℝ) : ℝ :=
  (1 / ε) * ((Ioo t₁ (t₁ + ε)).indicator (fun _ ↦ (1 : ℝ)) s -
    (Ioo (t₂ - ε) t₂).indicator (fun _ ↦ (1 : ℝ)) s)

private lemma tendsto_cutoffSlopeApprox {t₁ t₂ ε s : ℝ} (hε' : ε < (t₂ - t₁) / 2)
    (hs1 : s ≠ t₁) (hs3 : s ≠ t₂ - ε) :
    Tendsto (fun δ ↦ cutoffSlopeApprox t₁ t₂ ε δ s) (nhdsWithin 0 (Ioi 0))
      (nhds (cutoffSlopeLimit t₁ t₂ ε s)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hL : s ∈ Ioo t₁ (t₁ + ε)
  · filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hL.1) (sub_pos.mpr hL.2))] with δ hδ
    unfold cutoffSlopeApprox cutoffSlopeLimit
    rw [timeCutoff_of_mem_plateau hδ.1
        ⟨by linarith [(lt_min_iff.mp hδ.2).1], by linarith [(lt_min_iff.mp hδ.2).2]⟩,
      timeCutoff_of_le_left hδ.1 (by linarith [hL.2]),
      indicator_of_mem hL, indicator_of_notMem (fun h ↦ by linarith [h.1, hL.2])]
  · by_cases hR : s ∈ Ioo (t₂ - ε) t₂
    · filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hR.1) (sub_pos.mpr hR.2))] with δ hδ
      unfold cutoffSlopeApprox cutoffSlopeLimit
      rw [timeCutoff_of_ge_right hδ.1 (by linarith [hR.1]),
        timeCutoff_of_mem_plateau hδ.1
          ⟨by linarith [(lt_min_iff.mp hδ.2).1], by linarith [(lt_min_iff.mp hδ.2).2]⟩,
        indicator_of_notMem hL, indicator_of_mem hR]
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have houtL : s ≤ t₁ ∨ t₁ + ε ≤ s := by
        simp only [mem_Ioo, not_and_or, not_lt] at hL
        exact hL.imp (fun h ↦ (lt_of_le_of_ne h hs1).le) id
      have houtR : s ≤ t₂ - ε ∨ t₂ ≤ s := by
        simp only [mem_Ioo, not_and_or, not_lt] at hR
        exact hR.imp (fun h ↦ (lt_of_le_of_ne h hs3).le) id
      unfold cutoffSlopeApprox cutoffSlopeLimit
      rw [houtL.elim (timeCutoff_of_le_left hδ) (timeCutoff_of_ge_right hδ),
        houtR.elim (timeCutoff_of_le_left hδ) (timeCutoff_of_ge_right hδ),
        indicator_of_notMem hL, indicator_of_notMem hR]

private lemma ae_tendsto_cutoffSlopeApprox {t₁ t₂ ε : ℝ} (hε' : ε < (t₂ - t₁) / 2)
    (S : Set ℝ) :
    ∀ᵐ s ∂(volume.restrict S), Tendsto (fun δ ↦ cutoffSlopeApprox t₁ t₂ ε δ s)
      (nhdsWithin 0 (Ioi 0)) (nhds (cutoffSlopeLimit t₁ t₂ ε s)) := by
  have hfin : ({t₁, t₁ + ε, t₂ - ε, t₂} : Set ℝ).Finite := by simp
  have hnull : volume.restrict S {t₁, t₁ + ε, t₂ - ε, t₂} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (hfin.measure_zero volume).le)
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) hnull
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hs ⊢
  by_contra hnot
  push Not at hnot
  exact hs (tendsto_cutoffSlopeApprox hε' hnot.1 hnot.2.2.1)

private lemma intervalIntegrable_indicator_Ioo (c d a b : ℝ) :
    IntervalIntegrable ((Ioo c d).indicator (fun _ ↦ (1 : ℝ))) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioo

private lemma integral_indicator_Ioo_eq_zero {a b c d : ℝ} (hab : a ≤ b) (hdisj : b ≤ c ∨ d ≤ a) :
    (∫ s in a..b, (Ioo c d).indicator (fun _ ↦ (1 : ℝ)) s) = 0 := by
  refine intervalIntegral.integral_zero_ae ?_
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton b)
  simp only [mem_ofPred_eq, not_imp, uIoc_of_le hab, mem_Ioc] at hs
  have hmem : s ∈ Ioo c d := by
    by_contra hnot; exact hs.2 (indicator_of_notMem hnot _)
  rcases hdisj with hbc | hda
  · linarith [hmem.1, hs.1.2]
  · linarith [hmem.2, hs.1.1]

private lemma integral_indicator_Ioo_eq_sub {a b c d : ℝ} (hab : a ≤ b) (hca : c ≤ a)
    (hbd : b ≤ d) :
    (∫ s in a..b, (Ioo c d).indicator (fun _ ↦ (1 : ℝ)) s) = b - a := by
  have hcongr : (∫ s in a..b, (Ioo c d).indicator (fun _ ↦ (1 : ℝ)) s) = ∫ _ in a..b, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton b)
    simp only [mem_ofPred_eq, not_imp, uIoc_of_le hab, mem_Ioc] at hs
    have hnot : s ∉ Ioo c d := fun hm ↦ hs.2 (indicator_of_mem hm _)
    simp only [mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2
    · linarith [hs.1.1]
    · exact le_antisymm hs.1.2 (hbd.trans h2)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma integral_cutoffSlopeLimit_eq {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2) :
    (∫ s in t₁..t, cutoffSlopeLimit t₁ t₂ ε s) = timeCutoff t₁ t₂ ε t := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (cutoffSlopeLimit t₁ t₂ ε) volume a b := fun a b ↦
    ((intervalIntegrable_indicator_Ioo t₁ (t₁ + ε) a b).sub
      (intervalIntegrable_indicator_Ioo (t₂ - ε) t₂ a b)).const_mul _
  have heval : ∀ a b : ℝ, a ≤ b →
      (∫ s in a..b, cutoffSlopeLimit t₁ t₂ ε s) =
        (1 / ε) * ((∫ s in a..b, (Ioo t₁ (t₁ + ε)).indicator (fun _ ↦ (1 : ℝ)) s) -
          (∫ s in a..b, (Ioo (t₂ - ε) t₂).indicator (fun _ ↦ (1 : ℝ)) s)) := by
    intro a b _
    unfold cutoffSlopeLimit
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_indicator_Ioo _ _ _ _)
        (intervalIntegrable_indicator_Ioo _ _ _ _)]
  rcases le_total t t₁ with ht | ht
  · rw [timeCutoff_of_le_left hε ht, intervalIntegral.integral_symm, heval t t₁ ht,
      integral_indicator_Ioo_eq_zero ht (Or.inl le_rfl),
      integral_indicator_Ioo_eq_zero ht (Or.inl (by linarith)), sub_self, mul_zero, neg_zero]
  · rcases le_total t (t₁ + ε) with hL | hL
    · rw [timeCutoff_of_mem_left_ramp hε hε' ⟨ht, hL⟩, heval t₁ t ht,
        integral_indicator_Ioo_eq_sub ht le_rfl hL,
        integral_indicator_Ioo_eq_zero ht (Or.inl (by linarith)), sub_zero]
      ring
    · have hseg1 : (∫ s in t₁..(t₁ + ε), cutoffSlopeLimit t₁ t₂ ε s) = 1 := by
        rw [heval t₁ (t₁ + ε) (by linarith),
          integral_indicator_Ioo_eq_sub (by linarith) le_rfl le_rfl,
          integral_indicator_Ioo_eq_zero (by linarith) (Or.inl (by linarith))]
        field_simp [hε.ne']; ring
      rcases le_total t (t₂ - ε) with hM | hM
      · rw [timeCutoff_of_mem_plateau hε ⟨hL, hM⟩,
          ← intervalIntegral.integral_add_adjacent_intervals (hint t₁ (t₁ + ε)) (hint (t₁ + ε) t),
          hseg1, heval (t₁ + ε) t hL,
          integral_indicator_Ioo_eq_zero hL (Or.inr le_rfl),
          integral_indicator_Ioo_eq_zero hL (Or.inl hM), sub_self, mul_zero, add_zero]
      · have hseg2 : (∫ s in (t₁ + ε)..(t₂ - ε), cutoffSlopeLimit t₁ t₂ ε s) = 0 := by
          rw [heval (t₁ + ε) (t₂ - ε) (by linarith),
            integral_indicator_Ioo_eq_zero (by linarith) (Or.inr le_rfl),
            integral_indicator_Ioo_eq_zero (by linarith) (Or.inl le_rfl), sub_self, mul_zero]
        rcases le_total t t₂ with hR | hR
        · rw [timeCutoff_of_mem_right_ramp hε hε' ⟨hM, hR⟩,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint t₁ (t₁ + ε)) (hint (t₁ + ε) t),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint (t₁ + ε) (t₂ - ε)) (hint (t₂ - ε) t),
            hseg1, hseg2, heval (t₂ - ε) t hM,
            integral_indicator_Ioo_eq_zero hM (Or.inr (by linarith)),
            integral_indicator_Ioo_eq_sub hM le_rfl hR]
          field_simp [hε.ne']; ring
        · have hseg3 : (∫ s in (t₂ - ε)..t₂, cutoffSlopeLimit t₁ t₂ ε s) = -1 := by
            rw [heval (t₂ - ε) t₂ (by linarith),
              integral_indicator_Ioo_eq_zero (by linarith) (Or.inr (by linarith)),
              integral_indicator_Ioo_eq_sub (by linarith) le_rfl le_rfl]
            field_simp [hε.ne']; ring
          rw [timeCutoff_of_ge_right hε hR,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint t₁ (t₁ + ε)) (hint (t₁ + ε) t),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint (t₁ + ε) (t₂ - ε)) (hint (t₂ - ε) t),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint (t₂ - ε) t₂) (hint t₂ t),
            hseg1, hseg2, hseg3, heval t₂ t hR,
            integral_indicator_Ioo_eq_zero hR (Or.inr (by linarith)),
            integral_indicator_Ioo_eq_zero hR (Or.inr le_rfl), sub_self, mul_zero]
          ring

private lemma tendsto_smoothTimeCutoff {t₁ t₂ ε : ℝ} (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (t : ℝ) :
    Tendsto (fun δ ↦ smoothTimeCutoff t₁ t₂ ε δ t) (nhdsWithin 0 (Ioi 0))
      (nhds (timeCutoff t₁ t₂ ε t)) := by
  rw [← integral_cutoffSlopeLimit_eq hε hε']
  rcases le_total t₁ t with ht | ht
  · have h1 : (fun δ ↦ smoothTimeCutoff t₁ t₂ ε δ t) =
        fun δ ↦ ∫ s in Ioc t₁ t, cutoffSlopeApprox t₁ t₂ ε δ s :=
      funext fun δ ↦ intervalIntegral.integral_of_le ht
    rw [h1, intervalIntegral.integral_of_le ht]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1 / ε)
      (Eventually.of_forall fun δ ↦ (continuous_cutoffSlopeApprox t₁ t₂ ε δ).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun δ hδ ↦
        Eventually.of_forall fun s ↦ norm_cutoffSlopeApprox_le hε hδ s)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_tendsto_cutoffSlopeApprox hε' _)
  · have h1 : (fun δ ↦ smoothTimeCutoff t₁ t₂ ε δ t) =
        fun δ ↦ - ∫ s in Ioc t t₁, cutoffSlopeApprox t₁ t₂ ε δ s :=
      funext fun δ ↦ by
        rw [smoothTimeCutoff, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    rw [h1, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    exact Filter.Tendsto.neg <|
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1 / ε)
        (Eventually.of_forall fun δ ↦ (continuous_cutoffSlopeApprox t₁ t₂ ε δ).aestronglyMeasurable)
        (eventually_nhdsWithin_of_forall fun δ hδ ↦
          Eventually.of_forall fun s ↦ norm_cutoffSlopeApprox_le hε hδ s)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (ae_tendsto_cutoffSlopeApprox hε' _)

/-- The `ε`-step weak test identity (`eq:weak_AltTestFnc`, lines 207–210): testing a weak
enthalpy solution `(e, u)` against the separated space-time function `φ(x) χ_ε(t)` yields
the difference of `ε`-averaged enthalpy inner products at `t₁` and `t₂` on the left-hand side. -/
theorem weak_timeCutoff_identity (data : SoilThermalData) {e u : ℝ × ℝ → ℝ}
    (hsol : IsWeakEnthalpySolution data e u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    {t₁ t₂ ε : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ data.T) (hε : 0 < ε) (hε' : ε < (t₂ - t₁) / 2)
    (hE_int_x : ∀ t ∈ Icc 0 data.T, IntervalIntegrable (fun x ↦ e (x, t) * φ x) volume 0 data.D)
    (hK_int_x : ∀ t ∈ Icc 0 data.T,
      IntervalIntegrable
        (fun x ↦ soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x)
        volume 0 data.D)
    (hE_int_t : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..data.D, e (x, t) * φ x)
      volume 0 data.T)
    (hK_int_t : IntervalIntegrable
      (fun t ↦ ∫ x in (0 : ℝ)..data.D,
        soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x)
      volume 0 data.T) :
    (1 / ε) * (∫ t in t₁..(t₁ + ε), ∫ x in (0 : ℝ)..data.D, e (x, t) * φ x) -
        (1 / ε) * (∫ t in (t₂ - ε)..t₂, ∫ x in (0 : ℝ)..data.D, e (x, t) * φ x) =
      ∫ t in (0 : ℝ)..data.T, timeCutoff t₁ t₂ ε t *
        ∫ x in (0 : ℝ)..data.D,
          soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x := by
  obtain ⟨_, _, hweak⟩ := hsol
  let E : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..data.D, e (x, t) * φ x
  let K : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..data.D,
    soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x
  have hstep : ∀ δ : ℝ, 0 < δ →
      ∫ t in (0 : ℝ)..data.T,
        (cutoffSlopeApprox t₁ t₂ ε δ t * E t - smoothTimeCutoff t₁ t₂ ε δ t * K t) = 0 := by
    intro δ hδ
    let Φ : ℝ × ℝ → ℝ := fun p ↦ φ p.1 * smoothTimeCutoff t₁ t₂ ε δ p.2
    have hΦ1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ φ p.1) := ContDiff.comp hφ contDiff_fst
    have hΦ2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ smoothTimeCutoff t₁ t₂ ε δ p.2) :=
      ContDiff.comp (contDiff_smoothTimeCutoff t₁ t₂ ε δ) contDiff_snd
    have hΦ_cd : ContDiff ℝ 1 Φ :=
      (ContinuousLinearMap.mul ℝ ℝ).isBoundedBilinearMap.contDiff.comp (hΦ1.prodMk hΦ2)
    have hΦT : ∀ x : ℝ, Φ (x, data.T) = 0 := fun x ↦ by
      simp [Φ, smoothTimeCutoff_of_ge_right hε hε' hδ ht₂]
    have hΦ0 : ∀ t : ℝ, Φ (0, t) = 0 := fun t ↦ by simp [Φ, hφ0]
    have hw := hweak Φ hΦ_cd hΦT hΦ0
    have hinit : (∫ x in (0 : ℝ)..data.D, data.e₀ x * Φ (x, 0)) = 0 := by
      simp [Φ, smoothTimeCutoff_of_le_left hε hε' hδ ht₁]
    rw [hinit, neg_zero] at hw
    have hcongr_t :
        (∫ t in (0 : ℝ)..data.T,
          (cutoffSlopeApprox t₁ t₂ ε δ t * E t - smoothTimeCutoff t₁ t₂ ε δ t * K t)) =
          ∫ t in (0 : ℝ)..data.T, ∫ x in (0 : ℝ)..data.D,
            (e (x, t) * deriv (fun τ ↦ Φ (x, τ)) t -
              soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x *
                deriv (fun ξ ↦ Φ (ξ, t)) x) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le data.hT.le] at ht
      have hφ_diff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
      have hcongr_x :
          (∫ x in (0 : ℝ)..data.D,
            (e (x, t) * deriv (fun τ ↦ Φ (x, τ)) t -
              soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x *
                deriv (fun ξ ↦ Φ (ξ, t)) x)) =
            ∫ x in (0 : ℝ)..data.D,
              (cutoffSlopeApprox t₁ t₂ ε δ t * (e (x, t) * φ x) -
                smoothTimeCutoff t₁ t₂ ε δ t *
                  (soilThermalCond data (u (x, t)) x *
                    deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hdt : deriv (fun τ ↦ Φ (x, τ)) t = φ x * cutoffSlopeApprox t₁ t₂ ε δ t :=
          ((hasDerivAt_smoothTimeCutoff t₁ t₂ ε δ t).const_mul (φ x)).deriv
        have hdx : deriv (fun ξ ↦ Φ (ξ, t)) x = deriv φ x * smoothTimeCutoff t₁ t₂ ε δ t :=
          ((hφ_diff x).hasDerivAt.mul_const (smoothTimeCutoff t₁ t₂ ε δ t)).deriv
        rw [hdt, hdx]; ring
      rw [hcongr_x,
        intervalIntegral.integral_sub ((hE_int_x t ht).const_mul _) ((hK_int_x t ht).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hcongr_t, hw]
  let F : ℝ → ℝ → ℝ := fun δ t ↦
    cutoffSlopeApprox t₁ t₂ ε δ t * E t - smoothTimeCutoff t₁ t₂ ε δ t * K t
  let Flim : ℝ → ℝ := fun t ↦ cutoffSlopeLimit t₁ t₂ ε t * E t - timeCutoff t₁ t₂ ε t * K t
  let bound : ℝ → ℝ := fun t ↦ (1 / ε) * ‖E t‖ + ‖K t‖
  have hE_int : IntegrableOn E (Ioc 0 data.T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le data.hT.le).mp hE_int_t
  have hK_int : IntegrableOn K (Ioc 0 data.T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le data.hT.le).mp hK_int_t
  have hlim_int : Tendsto (fun δ ↦ ∫ t in (0 : ℝ)..data.T, F δ t)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in (0 : ℝ)..data.T, Flim t)) := by
    simp_rw [intervalIntegral.integral_of_le data.hT.le]
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun δ ↦
        ((continuous_cutoffSlopeApprox t₁ t₂ ε δ).aestronglyMeasurable.mul
          hE_int.aestronglyMeasurable).sub
        ((contDiff_smoothTimeCutoff t₁ t₂ ε δ).continuous.aestronglyMeasurable.mul
          hK_int.aestronglyMeasurable))
      (eventually_nhdsWithin_of_forall fun δ hδ ↦ Eventually.of_forall fun t ↦ by
        have hδ0 : 0 < δ := hδ
        have hsm := mul_le_mul_of_nonneg_right
          (norm_smoothTimeCutoff_le hε hε' hδ0 t) (norm_nonneg (K t))
        rw [one_mul] at hsm
        calc ‖F δ t‖
            ≤ ‖cutoffSlopeApprox t₁ t₂ ε δ t‖ * ‖E t‖ +
                ‖smoothTimeCutoff t₁ t₂ ε δ t‖ * ‖K t‖ :=
              (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ bound t := add_le_add
              (mul_le_mul_of_nonneg_right (norm_cutoffSlopeApprox_le hε hδ0 t) (norm_nonneg _))
              hsm)
      ((hE_int.norm.const_mul (1 / ε)).add hK_int.norm) (?_)
    filter_upwards [ae_tendsto_cutoffSlopeApprox hε' (Ioc 0 data.T)] with t ht
    exact (ht.mul tendsto_const_nhds).sub
      ((tendsto_smoothTimeCutoff hε hε' t).mul tendsto_const_nhds)
  have hFlim_zero : (∫ t in (0 : ℝ)..data.T, Flim t) = 0 :=
    tendsto_nhds_unique hlim_int
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun δ hδ ↦ (hstep δ hδ).symm))
  have hm_const : Measurable (fun _ : ℝ ↦ (1 : ℝ)) := measurable_const
  have h1_int : IntervalIntegrable (fun t ↦ cutoffSlopeLimit t₁ t₂ ε t * E t) volume 0 data.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le data.hT.le]
    refine hE_int.bdd_mul (c := 1 / ε) ?_ (Eventually.of_forall fun t ↦ ?_)
    · unfold cutoffSlopeLimit
      exact (((hm_const.indicator measurableSet_Ioo).sub
        (hm_const.indicator measurableSet_Ioo)).const_mul _).aestronglyMeasurable
    · unfold cutoffSlopeLimit
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
      refine mul_le_of_le_one_right (one_div_pos.mpr hε).le ?_
      have hi1 : (Ioo t₁ (t₁ + ε)).indicator (fun _ ↦ (1 : ℝ)) t ∈ Icc (0 : ℝ) 1 := by
        by_cases h : t ∈ Ioo t₁ (t₁ + ε) <;> simp [h]
      have hi2 : (Ioo (t₂ - ε) t₂).indicator (fun _ ↦ (1 : ℝ)) t ∈ Icc (0 : ℝ) 1 := by
        by_cases h : t ∈ Ioo (t₂ - ε) t₂ <;> simp [h]
      rw [abs_le]; constructor <;> linarith [hi1.1, hi1.2, hi2.1, hi2.2]
  have h2_int : IntervalIntegrable (fun t ↦ timeCutoff t₁ t₂ ε t * K t) volume 0 data.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le data.hT.le]
    exact hK_int.bdd_mul (c := 1) (continuous_timeCutoff t₁ t₂ ε).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        have hm := timeCutoff_mem_Icc (t₁ := t₁) (t₂ := t₂) hε t
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
  rw [intervalIntegral.integral_sub h1_int h2_int, sub_eq_zero] at hFlim_zero
  have hind_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ data.T →
      (∫ t in (0 : ℝ)..data.T, (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t * E t) =
        ∫ t in a..b, E t := by
    intro a b ha hab hb
    rw [intervalIntegral.integral_of_le data.hT.le, intervalIntegral.integral_of_le hab]
    have hae : (fun t ↦ (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t * E t) = (Ioo a b).indicator E := by
      ext t; by_cases h : t ∈ Ioo a b <;> simp [h]
    have hsub : Ioo a b ⊆ Ioc 0 data.T := fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
    rw [hae, MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hsplit_lim :
      (∫ t in (0 : ℝ)..data.T, cutoffSlopeLimit t₁ t₂ ε t * E t) =
        (1 / ε) * (∫ t in t₁..(t₁ + ε), E t) - (1 / ε) * (∫ t in (t₂ - ε)..t₂, E t) := by
    have h_eq : (fun t ↦ cutoffSlopeLimit t₁ t₂ ε t * E t) =
        fun t ↦ (1 / ε) * ((Ioo t₁ (t₁ + ε)).indicator (fun _ ↦ (1 : ℝ)) t * E t -
          (Ioo (t₂ - ε) t₂).indicator (fun _ ↦ (1 : ℝ)) t * E t) := by
      ext t; unfold cutoffSlopeLimit; ring
    have hiL : IntervalIntegrable
        (fun t ↦ (Ioo t₁ (t₁ + ε)).indicator (fun _ ↦ (1 : ℝ)) t * E t) volume 0 data.T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le data.hT.le]
      exact hE_int.bdd_mul (c := 1) (hm_const.indicator measurableSet_Ioo).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by by_cases h : t ∈ Ioo t₁ (t₁ + ε) <;> simp [h])
    have hiR : IntervalIntegrable
        (fun t ↦ (Ioo (t₂ - ε) t₂).indicator (fun _ ↦ (1 : ℝ)) t * E t) volume 0 data.T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le data.hT.le]
      exact hE_int.bdd_mul (c := 1) (hm_const.indicator measurableSet_Ioo).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by by_cases h : t ∈ Ioo (t₂ - ε) t₂ <;> simp [h])
    rw [h_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hiL hiR,
      hind_int t₁ (t₁ + ε) ht₁ (by linarith) (by linarith),
      hind_int (t₂ - ε) t₂ (by linarith) (by linarith) ht₂]
    ring
  rw [← hsplit_lim]
  exact hFlim_zero

private lemma tendsto_one_div_mul_integral_right {g : ℝ → ℝ} {a : ℝ} (hg : ContinuousAt g a)
    (hint : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), IntervalIntegrable g volume a (a + ε)) :
    Tendsto (fun ε : ℝ ↦ (1 / ε) * ∫ t in a..(a + ε), g t) (nhdsWithin 0 (Ioi 0)) (nhds (g a)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hg (δ / 2) (half_pos hδ)
  obtain ⟨S, hS_mem, hS_int⟩ := Filter.eventually_iff_exists_mem.mp hint
  obtain ⟨η', hη', hsub⟩ := Metric.mem_nhdsWithin_iff.mp hS_mem
  refine ⟨min η η', lt_min hη hη', fun {ε} hε_pos hε_dist ↦ ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_lt : ε < min η η' := by rwa [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_dist
  have hε_η' : dist ε 0 < η' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hint_g : IntervalIntegrable g volume a (a + ε) := hS_int ε (hsub ⟨hε_η', hε0⟩)
  have hconst : (1 / ε) * (∫ _ in a..(a + ε), g a) = g a := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]; field_simp [hε0.ne']
  have hdiff : (1 / ε) * (∫ t in a..(a + ε), g t) - g a =
      (1 / ε) * ∫ t in a..(a + ε), (g t - g a) := by
    conv_lhs => rw [← hconst, ← mul_sub,
      ← intervalIntegral.integral_sub hint_g intervalIntegrable_const]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hε0)]
  have hnorm : ‖∫ t in a..(a + ε), (g t - g a)‖ ≤ (δ / 2) * |(a + ε) - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le (by linarith)] at ht
    have hdist : dist t a < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, min_le_left η η']
    exact (hcont hdist).le
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hε0] at hnorm
  calc (1 / ε) * |∫ t in a..(a + ε), (g t - g a)|
      ≤ (1 / ε) * ((δ / 2) * ε) := mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hε0).le
    _ = δ / 2 := by field_simp [hε0.ne']
    _ < δ := half_lt_self hδ

private lemma tendsto_one_div_mul_integral_left {g : ℝ → ℝ} {b : ℝ} (hg : ContinuousAt g b)
    (hint : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), IntervalIntegrable g volume (b - ε) b) :
    Tendsto (fun ε : ℝ ↦ (1 / ε) * ∫ t in (b - ε)..b, g t) (nhdsWithin 0 (Ioi 0)) (nhds (g b)) := by
  let g' : ℝ → ℝ := fun s ↦ g (2 * b - s)
  have heq : 2 * b - b = b := by ring
  have hg' : ContinuousAt g' b := by
    change ContinuousAt (g ∘ fun s : ℝ ↦ 2 * b - s) b
    exact (heq.symm ▸ hg).comp (continuous_const.sub continuous_id).continuousAt
  have hint' : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), IntervalIntegrable g' volume b (b + ε) := by
    refine hint.mono fun ε hε ↦ ?_
    have hcomp := (hε.comp_sub_left (2 * b)).symm
    have ha : 2 * b - (b - ε) = b + ε := by ring
    rwa [ha, heq] at hcomp
  have hres := tendsto_one_div_mul_integral_right hg' hint'
  have heq_fn : (fun ε : ℝ ↦ (1 / ε) * ∫ t in b..(b + ε), g' t) =
      fun ε : ℝ ↦ (1 / ε) * ∫ t in (b - ε)..b, g t := by
    ext ε; congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left (f := g) (2 * b) (a := b) (b := b + ε)
    have ha : 2 * b - (b + ε) = b - ε := by ring
    rwa [ha, heq] at hcomp
  rw [heq_fn] at hres
  have hgb : g' b = g b := by simp [g', two_mul]
  rwa [hgb] at hres

/-- Time-restricted weak enthalpy identity (`eq:time_restricted_weak`, lines 212–217): passing
to the limit `ε → 0⁺` in `weak_timeCutoff_identity` at continuity points `t₁ < t₂` of
`t ↦ ∫ x in 0..D, e(x, t) φ(x)` yields the balance of spatial enthalpy inner products over
`[t₁, t₂]`. -/
theorem weak_time_restricted_identity (data : SoilThermalData) {e u : ℝ × ℝ → ℝ}
    (hsol : IsWeakEnthalpySolution data e u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ data.T)
    (hE_int_x : ∀ t ∈ Icc 0 data.T, IntervalIntegrable (fun x ↦ e (x, t) * φ x) volume 0 data.D)
    (hK_int_x : ∀ t ∈ Icc 0 data.T,
      IntervalIntegrable
        (fun x ↦ soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x)
        volume 0 data.D)
    (hE_int_t : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..data.D, e (x, t) * φ x)
      volume 0 data.T)
    (hK_int_t : IntervalIntegrable
      (fun t ↦ ∫ x in (0 : ℝ)..data.D,
        soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x)
      volume 0 data.T)
    (hcont₁ : ContinuousAt (fun t ↦ ∫ x in (0 : ℝ)..data.D, e (x, t) * φ x) t₁)
    (hcont₂ : ContinuousAt (fun t ↦ ∫ x in (0 : ℝ)..data.D, e (x, t) * φ x) t₂) :
    (∫ x in (0 : ℝ)..data.D, e (x, t₁) * φ x) - (∫ x in (0 : ℝ)..data.D, e (x, t₂) * φ x) =
      ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..data.D,
        soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x := by
  let E : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..data.D, e (x, t) * φ x
  let K : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..data.D,
    soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x * deriv φ x
  have hintR : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), IntervalIntegrable E volume t₁ (t₁ + ε) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht₁₂)] with ε hε
    exact hE_int_t.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le data.hT.le]; exact (⟨ht₁, ht₁₂.le.trans ht₂⟩ : t₁ ∈ Icc 0 data.T))
      (by rw [uIcc_of_le data.hT.le]
          exact (⟨by linarith [hε.1], by linarith [hε.2]⟩ : t₁ + ε ∈ Icc 0 data.T)))
  have hintL : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), IntervalIntegrable E volume (t₂ - ε) t₂ := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht₁₂)] with ε hε
    exact hE_int_t.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le data.hT.le]
          exact (⟨by linarith [hε.2], by linarith [hε.1]⟩ : t₂ - ε ∈ Icc 0 data.T))
      (by rw [uIcc_of_le data.hT.le]; exact (⟨ht₁.trans ht₁₂.le, ht₂⟩ : t₂ ∈ Icc 0 data.T)))
  have hlhs : Tendsto
      (fun ε : ℝ ↦ (1 / ε) * (∫ t in t₁..(t₁ + ε), E t) - (1 / ε) * (∫ t in (t₂ - ε)..t₂, E t))
      (nhdsWithin 0 (Ioi 0)) (nhds (E t₁ - E t₂)) :=
    (tendsto_one_div_mul_integral_right hcont₁ hintR).sub
      (tendsto_one_div_mul_integral_left hcont₂ hintL)
  have hK_int : IntegrableOn K (Ioc 0 data.T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le data.hT.le).mp hK_int_t
  have hrhs_lim :
      (∫ t in (0 : ℝ)..data.T, (Ioo t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) t * K t) =
        ∫ t in t₁..t₂, K t := by
    rw [intervalIntegral.integral_of_le data.hT.le, intervalIntegral.integral_of_le ht₁₂.le]
    have hae : (fun t ↦ (Ioo t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) t * K t) =
        (Ioo t₁ t₂).indicator K := by
      ext t; by_cases h : t ∈ Ioo t₁ t₂ <;> simp [h]
    have hsub : Ioo t₁ t₂ ⊆ Ioc 0 data.T := fun x hx ↦ ⟨ht₁.trans_lt hx.1, hx.2.le.trans ht₂⟩
    rw [hae, MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hrhs : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..data.T, timeCutoff t₁ t₂ ε t * K t)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in t₁..t₂, K t)) := by
    rw [← hrhs_lim]
    simp_rw [intervalIntegral.integral_of_le data.hT.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖K t‖)
      (Eventually.of_forall fun ε ↦
        (continuous_timeCutoff t₁ t₂ ε).aestronglyMeasurable.mul hK_int.aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ Eventually.of_forall fun t ↦ by
        rw [norm_mul]
        have hm := timeCutoff_mem_Icc (t₁ := t₁) (t₂ := t₂) hε t
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hm.2)
      hK_int.norm (?_)
    have hfin : ({t₁, t₂} : Set ℝ).Finite := by simp
    have hnull : volume.restrict (Ioc 0 data.T) {t₁, t₂} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (hfin.measure_zero volume).le)
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at ht ⊢
    by_contra hnot
    push Not at hnot
    apply ht
    refine Tendsto.mul ?_ tendsto_const_nhds
    by_cases hmem : t ∈ Ioo t₁ t₂
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2))] with ε hε
      rw [indicator_of_mem hmem, timeCutoff_of_mem_plateau hε.1
        ⟨by linarith [(lt_min_iff.mp hε.2).1], by linarith [(lt_min_iff.mp hε.2).2]⟩]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [indicator_of_notMem hmem]
      simp only [mem_Ioo, not_and_or, not_lt] at hmem
      rcases hmem with hle | hge
      · exact (timeCutoff_of_le_left hε hle).symm
      · exact (timeCutoff_of_ge_right hε hge).symm
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      (1 / ε) * (∫ t in t₁..(t₁ + ε), E t) - (1 / ε) * (∫ t in (t₂ - ε)..t₂, E t) =
        ∫ t in (0 : ℝ)..data.T, timeCutoff t₁ t₂ ε t * K t := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr ht₁₂))] with ε hε
    exact weak_timeCutoff_identity data hsol hφ hφ0 ht₁ ht₂ hε.1 hε.2
      hE_int_x hK_int_x hE_int_t hK_int_t
  exact tendsto_nhds_unique (hlhs.congr' hev) hrhs

/-- Time-discrete stepping problem (`lines 233–244`): given `θ ∈ [0, 1]`, step size `Δt > 0`,
and previous state `(e_prev, u_prev)`, `(e_next, u_next)` solves the semi-discrete `θ`-step if
`u_prev(0) = s_prev`, `u_prev = β(e_prev, ·)` a.e. on `(0, D)`, `u_next(0) = s_next`,
`u_next = β(e_next, ·)` a.e. on `(0, D)`, and the weak spatial variational equation holds for
every `C¹` test function `φ` with `φ(0) = 0`. -/
def IsTimeDiscreteStep (data : SoilThermalData) (θ Δt s_prev s_next : ℝ)
    (e_prev u_prev e_next u_next : ℝ → ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ 1 ∧ 0 < Δt ∧
    u_prev 0 = s_prev ∧
    (∀ᵐ x ∂(volume.restrict (Ioo 0 data.D)),
      u_prev x = soilEnthalpyTemp data (e_prev x) x) ∧
    u_next 0 = s_next ∧
    (∀ᵐ x ∂(volume.restrict (Ioo 0 data.D)),
      u_next x = soilEnthalpyTemp data (e_next x) x) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 →
      (∫ x in (0 : ℝ)..data.D, ((e_next x - e_prev x) / Δt) * φ x) =
        - ∫ x in (0 : ℝ)..data.D,
          ((1 - θ) * soilThermalCond data (u_prev x) x * deriv u_prev x +
            θ * soilThermalCond data (u_next x) x * deriv u_next x) * deriv φ x


end Papers.arxiv_2504_02475
