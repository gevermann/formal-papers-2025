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

public import Papers.arxiv_2501_04212.QuiescentVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interface Flux `Φ(ρ)`, Positivity `Φ'(ρ) > 0`, and Lemma 2.1(iii)

This module proves Lemma 2.1(iii) for the quiescent-core interface flux `Φ(ρ) = V_r(ρ, ρ)`:
integral formula `(2.4)`, upper bound `(2.3-)` (`0 < Φ(ρ) < (1 / 3) h(σ_Q) ρ`), right derivative
`Φ'(0⁺) = h(σ_Q) / 3`, the exact derivative identity `Φ'(ρ) = -(2 / ρ) Φ(ρ) + h(σ_Q) + Ψ(ρ)`,
strict positivity `Φ'(ρ) > 0` via the strong maximum principle on `w = V_r + V_ρ`, `C¹([0, +∞))`
regularity, and strict monotonicity on `[0, +∞)` from Junde Wu, Hao Xu, and Yuehong Zhuang,
*Analysis of a nonlinear free boundary problem modeling the radial growth of two-layer tumors*
(`arXiv:2501.04212`).

## Main declarations

- `Papers.arxiv_2501_04212.quiescentFlux_eq_integral`, `quiescentFlux_pos`,
  `quiescentFlux_lt`: integral formula `(2.4)`, positivity, and `(2.3-)`.
- `Papers.arxiv_2501_04212.hasDerivWithinAt_quiescentFlux_zero`,
  `hasDerivAt_quiescentFlux`, `deriv_quiescentFlux_pos`: `Φ'(0⁺) = h(σ_Q) / 3` and `Φ'(ρ) > 0`.
- `Papers.arxiv_2501_04212.contDiffOn_quiescentFlux`, `strictMonoOn_quiescentFlux`:
  `Φ ∈ C¹([0, +∞))` and strict increase on `[0, +∞)` (`\label{lem2.1}` part (iii)).

## Source correspondence

- `main.tex`, Section 2 (`\label{lem2.1}` part (iii), and lines 443–473, 523–524).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Integral Representation, Bounds, Continuity, and Right Derivative at Zero -/

/-- Integral representation `(2.4)` of the interface flux `Φ(ρ)` for `ρ > 0`. -/
theorem quiescentFlux_eq_integral {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    quiescentFlux h σ₀ σQ ρ =
      (1 / ρ ^ 2) * ∫ s in (0 : ℝ)..ρ, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s) := by
  rw [quiescentFlux_def, ite_eq_left hρ]
  exact deriv_quiescentProfile_eq_integral hA1 hQ hρ ρ (right_mem_Ioc.mpr hρ)

/-- Positivity `Φ(ρ) > 0` for all `ρ > 0`. -/
theorem quiescentFlux_pos {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    0 < quiescentFlux h σ₀ σQ ρ := by
  rw [quiescentFlux_def, ite_eq_left hρ]
  exact deriv_quiescentProfile_pos hA1 hQ hρ ρ (right_mem_Ioc.mpr hρ)

/-- Upper bound `(2.3-)`: `Φ(ρ) < (1 / 3) h(σ_Q) ρ` for all `ρ > 0`. -/
theorem quiescentFlux_lt {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    quiescentFlux h σ₀ σQ ρ < (1 / 3 : ℝ) * h σQ * ρ := by
  rw [quiescentFlux_eq_integral hA1 hQ hρ]
  have hc1 : ContinuousOn (fun s ↦ s ^ 2 * h σQ) (Icc 0 ρ) := by fun_prop
  have hc2 : ContinuousOn (fun s ↦ s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s)) (Icc 0 ρ) :=
    (continuousOn_id.pow 2).mul (hA1.contDiffOn_h.continuousOn.comp
      (contDiffOn_two_quiescentProfile hA1 hQ hρ).continuousOn
      fun s hs ↦ (quiescentProfile_gt_sigma0 hA1 hQ hρ s hs).le)
  have hpos : 0 < ∫ s in (0 : ℝ)..ρ,
      (s ^ 2 * h σQ - s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s)) :=
    intervalIntegral.integral_pos hρ (hc1.fun_sub hc2)
      (fun s hs ↦ by
        have hV := quiescentProfile_le_sigmaQ hA1 hQ hρ s (Ioc_subset_Icc_self hs)
        have hVs := (quiescentProfile_gt_sigma0 hA1 hQ hρ s (Ioc_subset_Icc_self hs)).le
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (hA1.strictMonoOn_h.monotoneOn hVs hQ.le hV) (sq_nonneg s)))
      ⟨ρ / 2, ⟨(half_pos hρ).le, half_le_self hρ.le⟩, by
        have hV := quiescentProfile_lt_sigmaQ hA1 hQ hρ (ρ / 2)
          ⟨(half_pos hρ).le, half_lt_self hρ⟩
        have hVs := (quiescentProfile_gt_sigma0 hA1 hQ hρ (ρ / 2)
          ⟨(half_pos hρ).le, half_le_self hρ.le⟩).le
        rw [← mul_sub]; exact mul_pos (sq_pos_of_pos (half_pos hρ))
          (sub_pos.mpr (hA1.strictMonoOn_h hVs hQ.le hV))⟩
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hρ.le)
    (hc2.intervalIntegrable_of_Icc hρ.le),
    intervalIntegral.integral_mul_const, integral_pow] at hpos
  have hint_lt : ∫ s in (0 : ℝ)..ρ, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s) <
      ρ ^ 3 / 3 * h σQ := by linarith
  calc (1 / ρ ^ 2) * ∫ s in (0 : ℝ)..ρ, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s)
      < (1 / ρ ^ 2) * (ρ ^ 3 / 3 * h σQ) := mul_lt_mul_of_pos_left hint_lt (by positivity)
    _ = (1 / 3 : ℝ) * h σQ * ρ := by field_simp [hρ.ne']

/-- Nonpositivity `Ψ(ρ) ≤ 0` for all `ρ > 0`. -/
theorem quiescentFluxPsi_nonpos {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    quiescentFluxPsi h σ₀ σQ ρ ≤ 0 := by
  rw [quiescentFluxPsi_def]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have hi : ∫ s in (0 : ℝ)..ρ,
      s ^ 2 * derivWithin h (Ici σ₀) (quiescentProfile h σ₀ σQ ρ s) *
        quiescentRhoDeriv h σ₀ σQ ρ s ≤ ∫ _ in (0 : ℝ)..ρ, (0 : ℝ) := by
    refine intervalIntegral.integral_mono_on hρ.le ?_ continuousOn_const.intervalIntegrable
      fun s hs ↦ ?_
    · exact (((continuousOn_id.pow 2).mul ((continuousOn_derivWithin_h hA1).comp
        (contDiffOn_two_quiescentProfile hA1 hQ hρ).continuousOn
        fun s hs ↦ (quiescentProfile_gt_sigma0 hA1 hQ hρ s hs).le)).mul
        (continuousOn_quiescentRhoDeriv_r hA1 hQ hρ hρ.le)).intervalIntegrable_of_Icc hρ.le
    · have h1 := derivWithin_h_nonneg hA1 (quiescentProfile_gt_sigma0 hA1 hQ hρ s hs).le
      have h2 := (quiescentRhoDeriv_neg hA1 hQ hρ hs.1).le
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg s) h1) h2
  simpa using hi

/-- Global continuity of `Φ` on `ℝ`. -/
theorem continuous_quiescentFlux {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    Continuous (quiescentFlux h σ₀ σQ) := by
  rw [continuous_iff_continuousAt]; intro ρ
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · exact continuousAt_const.congr (Eventually.mono (Iio_mem_nhds hneg) fun τ hτ ↦
      (quiescentFlux_of_nonpos hτ.le).symm)
  · rw [Metric.continuousAt_iff]; intro ε hε
    let M : ℝ := (1 / 3 : ℝ) * h σQ + 1
    have hM : 0 < M := by dsimp [M]; linarith [hA1.h_pos hQ]
    refine ⟨ε / M, div_pos hε hM, fun τ hτ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hτ
    rw [Real.dist_eq, quiescentFlux_zero, sub_zero]
    rcases le_or_gt τ 0 with hle | hgt
    · rw [quiescentFlux_of_nonpos hle, abs_zero]; exact hε
    · rw [abs_of_pos (quiescentFlux_pos hA1 hQ hgt)]
      calc quiescentFlux h σ₀ σQ τ < (1 / 3 : ℝ) * h σQ * τ := quiescentFlux_lt hA1 hQ hgt
        _ < M * τ := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hgt
        _ < M * (ε / M) := mul_lt_mul_of_pos_left (by simpa [abs_of_pos hgt] using hτ) hM
        _ = ε := mul_div_cancel₀ _ hM.ne'
  · exact (continuousOn_quiescentFlux_pos hA1 hQ).continuousAt (Ioi_mem_nhds hpos)

/-- Continuity of `Φ` on `[0, +∞)`. -/
theorem continuousOn_quiescentFlux {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    ContinuousOn (quiescentFlux h σ₀ σQ) (Ici 0) :=
  (continuous_quiescentFlux hA1 hQ).continuousOn

/-- Right derivative of `Φ` at `0`: `Φ'(0⁺) = h(σ_Q) / 3`. -/
theorem hasDerivWithinAt_quiescentFlux_zero {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    HasDerivWithinAt (quiescentFlux h σ₀ σQ) (h σQ / 3) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ_h, hδ_h, hball_h⟩ := Metric.continuousWithinAt_iff.mp
    ((hA1.contDiffOn_h.continuousOn σQ hQ.le).mono (Ici_subset_Ici.mpr le_rfl)) (3 * ε)
    (by positivity)
  let M : ℝ := h σQ / 6 + 1
  have hM : 0 < M := by dsimp [M]; linarith [hA1.h_pos hQ]
  refine ⟨Real.sqrt (δ_h / M), Real.sqrt_pos.mpr (div_pos hδ_h hM), fun ρ hρ hρ_dist ↦ ?_⟩
  have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρ.2)
  have hρ_sq : ρ ^ 2 < δ_h / M := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos] at hρ_dist
    have h1 := pow_lt_pow_left₀ hρ_dist hρ_pos.le two_ne_zero
    rwa [Real.sq_sqrt (div_pos hδ_h hM).le] at h1
  have ha_lb : σQ - ρ ^ 2 / 6 * h σQ ≤ quiescentShootParam h σ₀ σQ ρ := by
    let a₀ := quiescentShootParam h σ₀ σQ ρ
    have ha₀ := (quiescentShootParam_spec hA1 hQ hρ_pos).1
    have hV_eq := quiescentIVP_integral_eq_nonneg hA1 hρ_pos.le (a := a₀)
    rw [(quiescentShootParam_spec hA1 hQ hρ_pos).2] at hV_eq
    have hcont := continuousOn_radialVolterraKernel hρ_pos.le (hExt_cont_prod hA1)
      (continuousOn_quiescentIVP hA1 hρ_pos.le (a := a₀))
    have hc_r : ContinuousOn (fun τ : ℝ ↦ τ * ((1 / 3 : ℝ) * h σQ)) (Icc 0 ρ) := by fun_prop
    have hc1 : ContinuousOn (fun u : ℝ ↦ u ^ 2 * h σQ) (Icc 0 1) := by fun_prop
    have hint_le : ∫ τ in (0 : ℝ)..ρ, τ * ∫ u in (0 : ℝ)..1,
          u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a₀ (τ * u)) ≤ ρ ^ 2 / 6 * h σQ := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) hρ_pos.le
        (hcont.intervalIntegrable_of_Icc hρ_pos.le) (hc_r.intervalIntegrable_of_Icc hρ_pos.le)
        fun τ hτ ↦ mul_le_mul_of_nonneg_left (by
          rw [show (1 / 3 : ℝ) * h σQ = ∫ u in (0 : ℝ)..1, u ^ 2 * h σQ by
            rw [intervalIntegral.integral_mul_const, integral_pow]; ring]
          have hc2 := (continuousOn_id.pow 2).mul (continuousOn_unit_slice hτ le_rfl
            (hExt_cont_prod hA1) (continuousOn_quiescentIVP hA1 hρ_pos.le (a := a₀)))
          refine intervalIntegral.integral_mono_on zero_le_one
            (hc2.intervalIntegrable_of_Icc zero_le_one) (hc1.intervalIntegrable_of_Icc zero_le_one)
            fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
          have hmem : τ * u ∈ Icc 0 ρ :=
            ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans hτ.2⟩
          have hV_le := quiescentProfile_le_sigmaQ hA1 hQ hρ_pos (τ * u) hmem
          have hV_ge := (quiescentProfile_gt_sigma0 hA1 hQ hρ_pos (τ * u) hmem).le
          rw [quiescentProfile_def, ite_eq_left hρ_pos] at hV_le hV_ge
          rw [hExt_eq_h hV_ge]
          exact hA1.strictMonoOn_h.monotoneOn hV_ge hQ.le hV_le) hτ.1
      refine hm.trans_eq ?_
      rw [intervalIntegral.integral_mul_const (μ := volume), integral_id]; ring
    linarith
  have hc_V : ContinuousOn (fun s ↦ s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s)) (Icc 0 ρ) :=
    (continuousOn_id.pow 2).mul (hA1.contDiffOn_h.continuousOn.comp
      (contDiffOn_two_quiescentProfile hA1 hQ hρ_pos).continuousOn
      fun s hs ↦ (quiescentProfile_gt_sigma0 hA1 hQ hρ_pos s hs).le)
  have hc_low : ContinuousOn (fun s : ℝ ↦ s ^ 2 * (h σQ - 3 * ε)) (Icc 0 ρ) := by fun_prop
  have hlow : ρ ^ 3 / 3 * (h σQ - 3 * ε) <
      ∫ s in (0 : ℝ)..ρ, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s) := by
    rw [show ρ ^ 3 / 3 * (h σQ - 3 * ε) = ∫ s in (0 : ℝ)..ρ, s ^ 2 * (h σQ - 3 * ε) by
      rw [intervalIntegral.integral_mul_const, integral_pow]; ring]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hρ_pos
      hc_low hc_V (fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg s))
      ⟨ρ / 2, ⟨(half_pos hρ_pos).le, half_le_self hρ_pos.le⟩, ?_⟩
    · have hs' : s ∈ Icc 0 ρ := Ioc_subset_Icc_self hs
      have hVs := (quiescentProfile_gt_sigma0 hA1 hQ hρ_pos s hs').le
      have hV_le := quiescentProfile_le_sigmaQ hA1 hQ hρ_pos s hs'
      have hV_ge : σQ - ρ ^ 2 / 6 * h σQ ≤ quiescentProfile h σ₀ σQ ρ s := by
        have hm := (strictMonoOn_quiescentProfile_r hA1 hQ hρ_pos).monotoneOn
          (left_mem_Icc.mpr hρ_pos.le) hs' hs'.1
        rw [quiescentProfile_def, ite_eq_left hρ_pos, quiescentIVP_zero] at hm
        exact ha_lb.trans hm
      have h_dist : dist (quiescentProfile h σ₀ σQ ρ s) σQ < δ_h := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hV_le), neg_sub]
        calc σQ - quiescentProfile h σ₀ σQ ρ s ≤ ρ ^ 2 / 6 * h σQ := by linarith
          _ < M * ρ ^ 2 := by dsimp [M]; nlinarith [sq_pos_of_pos hρ_pos]
          _ < M * (δ_h / M) := mul_lt_mul_of_pos_left hρ_sq hM
          _ = δ_h := mul_div_cancel₀ _ hM.ne'
      have hh := hball_h hVs h_dist
      rw [Real.dist_eq] at hh; linarith [(abs_lt.mp hh).1]
    · have hhalf : ρ / 2 ∈ Icc 0 ρ := ⟨(half_pos hρ_pos).le, half_le_self hρ_pos.le⟩
      have hVs := (quiescentProfile_gt_sigma0 hA1 hQ hρ_pos (ρ / 2) hhalf).le
      have hV_le := quiescentProfile_le_sigmaQ hA1 hQ hρ_pos (ρ / 2) hhalf
      have hV_ge : σQ - ρ ^ 2 / 6 * h σQ ≤ quiescentProfile h σ₀ σQ ρ (ρ / 2) := by
        have hm := (strictMonoOn_quiescentProfile_r hA1 hQ hρ_pos).monotoneOn
          (left_mem_Icc.mpr hρ_pos.le) hhalf hhalf.1
        rw [quiescentProfile_def, ite_eq_left hρ_pos, quiescentIVP_zero] at hm
        exact ha_lb.trans hm
      have h_dist : dist (quiescentProfile h σ₀ σQ ρ (ρ / 2)) σQ < δ_h := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hV_le), neg_sub]
        calc σQ - quiescentProfile h σ₀ σQ ρ (ρ / 2) ≤ ρ ^ 2 / 6 * h σQ := by linarith
          _ < M * ρ ^ 2 := by dsimp [M]; nlinarith [sq_pos_of_pos hρ_pos]
          _ < M * (δ_h / M) := mul_lt_mul_of_pos_left hρ_sq hM
          _ = δ_h := mul_div_cancel₀ _ hM.ne'
      have hh := hball_h hVs h_dist
      rw [Real.dist_eq] at hh
      exact mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hh).1])
        (sq_pos_of_pos (half_pos hρ_pos))
  have hsl : slope (quiescentFlux h σ₀ σQ) 0 ρ = quiescentFlux h σ₀ σQ ρ / ρ := by
    rw [slope_def_field, quiescentFlux_zero, sub_zero, sub_zero]
  have hub : quiescentFlux h σ₀ σQ ρ / ρ < h σQ / 3 := by
    rw [div_lt_iff₀ hρ_pos]
    calc quiescentFlux h σ₀ σQ ρ < (1 / 3 : ℝ) * h σQ * ρ := quiescentFlux_lt hA1 hQ hρ_pos
      _ = h σQ / 3 * ρ := by ring
  have hlb : h σQ / 3 - ε < quiescentFlux h σ₀ σQ ρ / ρ := by
    rw [quiescentFlux_eq_integral hA1 hQ hρ_pos]
    calc h σQ / 3 - ε
        = (1 / ρ ^ 2 * (ρ ^ 3 / 3 * (h σQ - 3 * ε))) / ρ := by field_simp [hρ_pos.ne']
      _ < (1 / ρ ^ 2 * ∫ s in (0 : ℝ)..ρ, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s)) / ρ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlow (by positivity)) hρ_pos
  rw [Real.dist_eq, hsl]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### 2. Derivative Formula `(2.3)`/`(2.3-)` and Positivity `Φ'(ρ) > 0` -/

/-- Exact derivative formula `(2.3)`/`(2.3-)` for `Φ(ρ)`:
`Φ'(ρ) = -(2 / ρ) Φ(ρ) + h(σ_Q) + Ψ(ρ)` for all `ρ > 0`. -/
theorem hasDerivAt_quiescentFlux {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    HasDerivAt (quiescentFlux h σ₀ σQ)
      (-(2 / ρ) * quiescentFlux h σ₀ σQ ρ + h σQ + quiescentFluxPsi h σ₀ σQ ρ) ρ := by
  let a := quiescentShootParam h σ₀ σQ; let a₀ := a ρ
  have ha₀ := (quiescentShootParam_spec hA1 hQ hρ).1
  let I : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s)
  let a'₀ := -deriv (quiescentProfile h σ₀ σQ ρ) ρ / quiescentVar h σ₀ a₀ ρ
  let J : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..ρ,
    s ^ 2 * ((h (quiescentIVP h σ₀ (a τ) s) - h (quiescentIVP h σ₀ a₀ s)) / (a τ - a₀))
  let J₀ := ∫ s in (0 : ℝ)..ρ,
    s ^ 2 * derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s) * quiescentVar h σ₀ a₀ s
  have hPsi_eq : ρ ^ 2 * quiescentFluxPsi h σ₀ σQ ρ = a'₀ * J₀ := by
    rw [quiescentFluxPsi_def, ← mul_assoc, mul_one_div_cancel (sq_pos_of_pos hρ).ne', one_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [quiescentProfile_def, ite_eq_left hρ, quiescentRhoDeriv_eq hA1 hQ hρ]
    dsimp [a, a₀, a'₀]; ring
  let T := 2 * ρ; have hT : 0 ≤ T := by positivity
  obtain ⟨Mh, hMh0, hMh, hlip⟩ := hExt_lipschitz hA1
  obtain ⟨C, hC0, hC⟩ := quiescentIVP_lipschitz_a hA1 hT
  have hTerm1 : Tendsto (fun τ ↦ (∫ s in ρ..τ, s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s)) /
      (τ - ρ)) (𝓝[≠] ρ) (𝓝 (ρ ^ 2 * h σQ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let B_h := h (quiescentIVP h σ₀ σQ T) + 1
    have hB_h : 0 < B_h := by linarith [hA1.h_nonneg (hQ.le.trans (quiescentIVP_ge_init hA1 T))]
    obtain ⟨δ_w, hδ_w, hball_w⟩ := Metric.continuousOn_iff.mp
      (continuousOn_quiescentIVP hA1 hT (a := a₀)) ρ ⟨hρ.le, by linarith⟩
      (ε / (6 * (ρ ^ 2 * Mh + 1))) (by positivity)
    let δ_sq := min 1 (ε / (6 * (2 * ρ + 1) * B_h))
    let δ_a1 := ε / (6 * (ρ ^ 2 * Mh * C + 1))
    obtain ⟨δ_a, hδ_a, hball_a⟩ := Metric.continuousAt_iff.mp
      (continuousAt_quiescentShootParam hA1 hQ hρ) δ_a1 (by positivity)
    refine ⟨min (ρ / 2) (min δ_w (min δ_sq δ_a)),
      lt_min (half_pos hρ) (lt_min hδ_w (lt_min (lt_min one_pos (by positivity)) hδ_a)),
      fun τ hτ_ne hτ_dist ↦ ?_⟩
    have hτ_abs : -(ρ / 2) < τ - ρ ∧ τ - ρ < ρ / 2 := by
      have h1 : |τ - ρ| < ρ / 2 := by
        simpa [Real.dist_eq] using hτ_dist.trans_le (min_le_left _ _)
      exact abs_lt.mp h1
    have hτ_pos : 0 < τ := by linarith
    have haτ := (quiescentShootParam_spec hA1 hQ hτ_pos).1
    have hcont_τ : ContinuousOn (fun s ↦ s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s))
        (Icc 0 T) := (continuousOn_id.pow 2).mul ((hExt_continuous hA1).comp_continuousOn
      (continuousOn_quiescentIVP hA1 hT))
    have hσQ_eq : ρ ^ 2 * h σQ =
        (∫ _ in ρ..τ, ρ ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a₀ ρ)) / (τ - ρ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, (quiescentShootParam_spec hA1 hQ hρ).2,
        hExt_eq_h hQ.le, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hτ_ne)]
    have h_uIcc_T : [[ρ, τ]] ⊆ Icc 0 T := fun s hs ↦ by
      rw [mem_uIcc] at hs
      rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
    have hi_sub : IntervalIntegrable (fun s ↦ s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s))
        volume ρ τ := (hcont_τ.mono h_uIcc_T).intervalIntegrable
    rw [Real.dist_eq, hσQ_eq, ← sub_div, ← intervalIntegral.integral_sub hi_sub
      intervalIntegrable_const, abs_div]
    have hbd : ∀ s ∈ [[ρ, τ]],
        ‖s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) -
          ρ ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a₀ ρ)‖ ≤ ε / 2 := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := h_uIcc_T hs
      rw [mem_uIcc] at hs; rw [Real.norm_eq_abs]
      have hs_dist : |s - ρ| ≤ |τ - ρ| := by
        rw [abs_le]; rcases le_total ρ τ with hle | hle
        · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨by linarith, by linarith⟩
          · have hsrw : s = ρ := le_antisymm h2 (hle.trans h1)
            rw [hsrw, sub_self]; exact ⟨by linarith [abs_nonneg (τ - ρ)], abs_nonneg _⟩
        · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hsrw : s = ρ := le_antisymm (h2.trans hle) h1
            rw [hsrw, sub_self]; exact ⟨by linarith [abs_nonneg (τ - ρ)], abs_nonneg _⟩
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; exact ⟨by linarith, by linarith⟩
      have h1_sq : |s - ρ| < δ_sq := by
        have h1 : |τ - ρ| < δ_sq := by
          simpa [Real.dist_eq] using
            hτ_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        exact hs_dist.trans_lt h1
      have h2_sq : |s + ρ| ≤ 2 * ρ + 1 := by
        have := abs_lt.mp (h1_sq.trans_le (min_le_left _ _))
        rw [abs_le]; constructor <;> linarith [hsT.1]
      have h3_sq : hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) ≤ B_h := by
        have hW1 := (quiescentIVP_strictMono_a hA1 hsT.1 haτ.2).le.trans
          (quiescentIVP_monotone_r hA1 hsT.1 hT hsT.2 (a := σQ))
        have h4 := hExt_monotone hA1 hW1
        rw [hExt_eq_h (hQ.le.trans (quiescentIVP_ge_init hA1 T))] at h4; linarith
      have hs_sq : |s ^ 2 - ρ ^ 2| * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) ≤ ε / 6 := by
        calc |s ^ 2 - ρ ^ 2| * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s)
            = |s - ρ| * |s + ρ| * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) := by
              rw [show s ^ 2 - ρ ^ 2 = (s - ρ) * (s + ρ) by ring, abs_mul]
          _ ≤ (ε / (6 * (2 * ρ + 1) * B_h)) * (2 * ρ + 1) * B_h :=
              mul_le_mul (mul_le_mul (h1_sq.le.trans (min_le_right _ _)) h2_sq (abs_nonneg _)
                (by positivity)) h3_sq (hExt_nonneg hA1 _) (by positivity)
          _ = ε / 6 := by field_simp [show 2 * ρ + 1 ≠ 0 by positivity, hB_h.ne']
      have ha_d : |a τ - a₀| < δ_a1 := by
        simpa [Real.dist_eq, a, a₀] using hball_a (hτ_dist.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have hW_a : ρ ^ 2 * |hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) -
          hExt h σ₀ (quiescentIVP h σ₀ a₀ s)| ≤ ε / 6 := by
        calc ρ ^ 2 * |hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) -
                hExt h σ₀ (quiescentIVP h σ₀ a₀ s)|
            ≤ ρ ^ 2 * (Mh * (C * |a τ - a₀|)) := mul_le_mul_of_nonneg_left
              ((hlip _ _).trans (mul_le_mul_of_nonneg_left (hC (a τ) a₀ s hsT) hMh0)) (sq_nonneg ρ)
          _ ≤ ρ ^ 2 * (Mh * (C * δ_a1)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_d.le hC0.le) hMh0)
              (sq_nonneg ρ)
          _ = ε / 6 * ((ρ ^ 2 * Mh * C) / (ρ ^ 2 * Mh * C + 1)) := by
              dsimp [δ_a1]; field_simp [show ρ ^ 2 * Mh * C + 1 ≠ 0 by positivity]
          _ ≤ ε / 6 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr
              (by linarith)) (by positivity)
          _ = ε / 6 := mul_one _
      have hw_d : |s - ρ| < δ_w := by
        have h1 : |τ - ρ| < δ_w := by
          simpa [Real.dist_eq] using hτ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        exact hs_dist.trans_lt h1
      have h2w := hball_w s hsT (by simpa [Real.dist_eq] using hw_d); rw [Real.dist_eq] at h2w
      have hW_s : ρ ^ 2 * |hExt h σ₀ (quiescentIVP h σ₀ a₀ s) -
          hExt h σ₀ (quiescentIVP h σ₀ a₀ ρ)| ≤ ε / 6 := by
        calc ρ ^ 2 * |hExt h σ₀ (quiescentIVP h σ₀ a₀ s) -
                hExt h σ₀ (quiescentIVP h σ₀ a₀ ρ)|
            ≤ ρ ^ 2 * (Mh * |quiescentIVP h σ₀ a₀ s - quiescentIVP h σ₀ a₀ ρ|) :=
              mul_le_mul_of_nonneg_left (hlip _ _) (sq_nonneg ρ)
          _ ≤ ρ ^ 2 * (Mh * (ε / (6 * (ρ ^ 2 * Mh + 1)))) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2w.le hMh0) (sq_nonneg ρ)
          _ = ε / 6 * ((ρ ^ 2 * Mh) / (ρ ^ 2 * Mh + 1)) := by
              field_simp [show ρ ^ 2 * Mh + 1 ≠ 0 by positivity]
          _ ≤ ε / 6 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr
              (by linarith)) (by positivity)
          _ = ε / 6 := mul_one _
      calc |s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) -
              ρ ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a₀ ρ)|
          = |(s ^ 2 - ρ ^ 2) * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) +
              ρ ^ 2 * ((hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) -
                hExt h σ₀ (quiescentIVP h σ₀ a₀ s)) +
                (hExt h σ₀ (quiescentIVP h σ₀ a₀ s) -
                  hExt h σ₀ (quiescentIVP h σ₀ a₀ ρ)))| := by ring_nf
        _ ≤ |(s ^ 2 - ρ ^ 2) * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s)| +
              |ρ ^ 2 * ((hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) -
                  hExt h σ₀ (quiescentIVP h σ₀ a₀ s)) +
                  (hExt h σ₀ (quiescentIVP h σ₀ a₀ s) -
                    hExt h σ₀ (quiescentIVP h σ₀ a₀ ρ)))| := abs_add_le _ _
        _ ≤ |s ^ 2 - ρ ^ 2| * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) +
              (ρ ^ 2 * |hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) -
                  hExt h σ₀ (quiescentIVP h σ₀ a₀ s)| +
                ρ ^ 2 * |hExt h σ₀ (quiescentIVP h σ₀ a₀ s) -
                  hExt h σ₀ (quiescentIVP h σ₀ a₀ ρ)|) := by
            refine add_le_add ?_ ?_
            · rw [abs_mul, abs_of_nonneg (hExt_nonneg hA1 _)]
            · rw [abs_mul, abs_of_nonneg (sq_nonneg ρ), ← mul_add]
              exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg ρ)
        _ ≤ ε / 6 + (ε / 6 + ε / 6) := add_le_add hs_sq (add_le_add hW_a hW_s)
        _ = ε / 2 := by ring
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hbd s (uIoc_subset_uIcc hs)
    rw [Real.norm_eq_abs] at hint_norm
    have hmul_lt : (ε / 2) * |τ - ρ| < ε * |τ - ρ| :=
      mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.mpr (sub_ne_zero.mpr hτ_ne))
    exact (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hτ_ne))).mpr
      (hint_norm.trans_lt (by simpa [mul_comm] using hmul_lt))
  have hTerm2 : Tendsto J (𝓝[≠] ρ) (𝓝 J₀) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let ε₀ := ε / (2 * (ρ ^ 3 + 1) * (C + Mh + 1)); have hε₀ : 0 < ε₀ := by positivity
    let K := Icc σ₀ (σQ + C * 1 + 1)
    have hunif_h := isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuousOn_derivWithin_h hA1).mono fun _ (hx : _ ∈ K) ↦ hx.1)
    obtain ⟨δ_h, hδ_h, hdist_h⟩ := Metric.uniformContinuousOn_iff.mp hunif_h ε₀ hε₀
    obtain ⟨δ_Y, hδ_Y, hball_Y⟩ := hasDerivAt_quiescentIVP_a_uniform hA1 ha₀.1 hρ.le hε₀
    obtain ⟨δ_a, hδ_a, hball_a⟩ := Metric.continuousAt_iff.mp
      (continuousAt_quiescentShootParam hA1 hQ hρ) (min 1 (min (δ_h / (C + 1)) δ_Y))
      (by positivity)
    refine ⟨min (ρ / 2) δ_a, lt_min (half_pos hρ) hδ_a, fun τ hτ_ne hτ_dist ↦ ?_⟩
    have hτ_pos : 0 < τ := by
      have := abs_lt.mp (by simpa [Real.dist_eq] using hτ_dist.trans_le (min_le_left _ _)); linarith
    have haτ := (quiescentShootParam_spec hA1 hQ hτ_pos).1
    have ha_ne : a τ ≠ a₀ := fun heq ↦
      hτ_ne ((strictAntiOn_quiescentShootParam hA1 hQ).injOn hτ_pos hρ heq)
    have ha_d : |a τ - a₀| < min 1 (min (δ_h / (C + 1)) δ_Y) := by
      simpa [Real.dist_eq, a, a₀] using hball_a (hτ_dist.trans_le (min_le_right _ _))
    have hc_τ : ContinuousOn (fun s ↦ s ^ 2 * ((h (quiescentIVP h σ₀ (a τ) s) -
        h (quiescentIVP h σ₀ a₀ s)) / (a τ - a₀))) (Icc 0 ρ) :=
      ((continuousOn_id.pow 2).mul (((hA1.contDiffOn_h.continuousOn.comp
        (continuousOn_quiescentIVP hA1 hρ.le) fun s _ ↦ haτ.1.le.trans
          (quiescentIVP_ge_init hA1 s)).fun_sub (hA1.contDiffOn_h.continuousOn.comp
        (continuousOn_quiescentIVP hA1 hρ.le) fun s _ ↦ ha₀.1.le.trans
          (quiescentIVP_ge_init hA1 s))).div_const _))
    have hc_0 : ContinuousOn (fun s ↦ s ^ 2 * derivWithin h (Ici σ₀)
        (quiescentIVP h σ₀ a₀ s) * quiescentVar h σ₀ a₀ s) (Icc 0 ρ) :=
      ((continuousOn_id.pow 2).mul ((continuousOn_derivWithin_h hA1).comp
        (continuousOn_quiescentIVP hA1 hρ.le) fun s _ ↦ ha₀.1.le.trans
          (quiescentIVP_ge_init hA1 s))).mul (continuousOn_quiescentVar hA1 ha₀.1.le hρ.le)
    rw [Real.dist_eq]; dsimp [J, J₀]
    rw [← intervalIntegral.integral_sub (hc_τ.intervalIntegrable_of_Icc hρ.le)
      (hc_0.intervalIntegrable_of_Icc hρ.le)]
    have hbd : ∀ s ∈ Icc 0 ρ, |s ^ 2 * ((h (quiescentIVP h σ₀ (a τ) s) -
          h (quiescentIVP h σ₀ a₀ s)) / (a τ - a₀)) -
          s ^ 2 * derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s) *
            quiescentVar h σ₀ a₀ s| ≤ ρ ^ 2 * ((C + Mh) * ε₀) := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (by linarith)⟩
      have hW_ne : quiescentIVP h σ₀ (a τ) s ≠ quiescentIVP h σ₀ a₀ s := by
        rcases lt_or_gt_of_ne ha_ne with h1 | h1
        · exact (quiescentIVP_strictMono_a hA1 hs.1 h1).ne
        · exact (quiescentIVP_strictMono_a hA1 hs.1 h1).ne'
      have hx₀_gt : σ₀ < min (quiescentIVP h σ₀ a₀ s) (quiescentIVP h σ₀ (a τ) s) := lt_min
        (lt_of_lt_of_le ha₀.1 (quiescentIVP_ge_init hA1 s))
        (lt_of_lt_of_le haτ.1 (quiescentIVP_ge_init hA1 s))
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ :
          ∃ ξ ∈ Icc (min (quiescentIVP h σ₀ a₀ s) (quiescentIVP h σ₀ (a τ) s))
            (max (quiescentIVP h σ₀ a₀ s) (quiescentIVP h σ₀ (a τ) s)),
            h (quiescentIVP h σ₀ (a τ) s) - h (quiescentIVP h σ₀ a₀ s) =
              derivWithin h (Ici σ₀) ξ *
                (quiescentIVP h σ₀ (a τ) s - quiescentIVP h σ₀ a₀ s) := by
        let x₀ := min (quiescentIVP h σ₀ a₀ s) (quiescentIVP h σ₀ (a τ) s)
        let x₁ := max (quiescentIVP h σ₀ a₀ s) (quiescentIVP h σ₀ (a τ) s)
        have hlt : x₀ < x₁ := by
          rcases lt_or_gt_of_ne hW_ne.symm with h1 | h1 <;> simp [x₀, x₁, h1.le, h1]
        obtain ⟨ξ, hξ_oo, hξ_slope⟩ := exists_hasDerivAt_eq_slope h (derivWithin h (Ici σ₀)) hlt
          (fun y hy ↦ (hA1.contDiffOn_h.continuousOn.continuousWithinAt
            (hx₀_gt.le.trans hy.1)).mono (fun z hz ↦ hx₀_gt.le.trans hz.1))
          (fun y hy ↦ hasDerivAt_h_of_gt hA1 (hx₀_gt.trans hy.1))
        refine ⟨ξ, Ioo_subset_Icc_self hξ_oo, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_slope
        rcases le_total (quiescentIVP h σ₀ a₀ s) (quiescentIVP h σ₀ (a τ) s) with hle | hle
        · simp only [x₀, x₁, min_eq_left hle, max_eq_right hle] at hξ_slope; linarith
        · simp only [x₀, x₁, min_eq_right hle, max_eq_left hle] at hξ_slope; linarith
      have hW₀_le : quiescentIVP h σ₀ a₀ s ≤ σQ := by
        have h1 := quiescentIVP_monotone_r hA1 hs.1 hρ.le hs.2 (a := a₀)
        rwa [(quiescentShootParam_spec hA1 hQ hρ).2] at h1
      have hW₀K : quiescentIVP h σ₀ a₀ s ∈ K :=
        ⟨ha₀.1.le.trans (quiescentIVP_ge_init hA1 s), by linarith⟩
      have hWτK : quiescentIVP h σ₀ (a τ) s ∈ K := ⟨haτ.1.le.trans (quiescentIVP_ge_init hA1 s), by
        have h1 := (hC (a τ) a₀ s hsT).trans (mul_le_mul_of_nonneg_left
          (ha_d.le.trans (min_le_left _ _)) hC0.le)
        linarith [(abs_le.mp h1).2]⟩
      have hW_diff : |quiescentIVP h σ₀ (a τ) s - quiescentIVP h σ₀ a₀ s| < δ_h := by
        have h1 := ha_d.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : C * (δ_h / (C + 1)) < δ_h := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
        exact (hC (a τ) a₀ s hsT).trans_lt ((mul_lt_mul_of_pos_left h1 hC0).trans h2)
      have hξK : ξ ∈ K := ⟨le_trans (le_min hW₀K.1 hWτK.1) hξ_mem.1,
        hξ_mem.2.trans (max_le hW₀K.2 hWτK.2)⟩
      have hξ_dist : |ξ - quiescentIVP h σ₀ a₀ s| < δ_h := by
        have hle1 : |ξ - quiescentIVP h σ₀ a₀ s| ≤
            |quiescentIVP h σ₀ (a τ) s - quiescentIVP h σ₀ a₀ s| := by
          rw [abs_le]
          rcases le_total (quiescentIVP h σ₀ a₀ s) (quiescentIVP h σ₀ (a τ) s) with hle | hle
          · simp only [min_eq_left hle, max_eq_right hle] at hξ_mem
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
          · simp only [min_eq_right hle, max_eq_left hle] at hξ_mem
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
        exact hle1.trans_lt hW_diff
      have hhd : |derivWithin h (Ici σ₀) ξ - derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s)| <
          ε₀ := by
        simpa [Real.dist_eq] using
          hdist_h _ hξK _ hW₀K (by simpa [Real.dist_eq] using hξ_dist)
      let q_s := (quiescentIVP h σ₀ (a τ) s - quiescentIVP h σ₀ a₀ s) / (a τ - a₀)
      have hq_bd : |q_s| ≤ C := by
        dsimp [q_s]; rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ha_ne))]
        exact hC (a τ) a₀ s hsT
      have hq_Y : |q_s - quiescentVar h σ₀ a₀ s| < ε₀ := hball_Y (a τ)
        (abs_pos.mpr (sub_ne_zero.mpr ha_ne))
        (ha_d.trans_le ((min_le_right _ _).trans (min_le_right _ _))) s hs
      have hh0 : |derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s)| ≤ Mh :=
        hMh _ (ha₀.1.le.trans (quiescentIVP_ge_init hA1 s))
      have heq : s ^ 2 * ((h (quiescentIVP h σ₀ (a τ) s) - h (quiescentIVP h σ₀ a₀ s)) /
            (a τ - a₀)) -
          s ^ 2 * derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s) * quiescentVar h σ₀ a₀ s =
          s ^ 2 * ((derivWithin h (Ici σ₀) ξ -
            derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s)) * q_s +
            derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s) *
              (q_s - quiescentVar h σ₀ a₀ s)) := by
        rw [hξ_eq]; dsimp [q_s]; ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg s)]
      have hs2 : s ^ 2 ≤ ρ ^ 2 := by nlinarith [hs.1, hs.2]
      have h_in : |(derivWithin h (Ici σ₀) ξ -
            derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s)) * q_s +
            derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s) * (q_s - quiescentVar h σ₀ a₀ s)| ≤
          (C + Mh) * ε₀ := by
        calc |(derivWithin h (Ici σ₀) ξ -
                derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s)) * q_s +
                derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s) * (q_s - quiescentVar h σ₀ a₀ s)|
            ≤ |(derivWithin h (Ici σ₀) ξ -
                  derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s)) * q_s| +
                |derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s) *
                  (q_s - quiescentVar h σ₀ a₀ s)| := abs_add_le _ _
          _ = |derivWithin h (Ici σ₀) ξ -
                  derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s)| * |q_s| +
                |derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ s)| *
                  |q_s - quiescentVar h σ₀ a₀ s| := by rw [abs_mul, abs_mul]
          _ ≤ ε₀ * C + Mh * ε₀ := add_le_add (mul_le_mul hhd.le hq_bd (abs_nonneg _) hε₀.le)
              (mul_le_mul hh0 hq_Y.le (abs_nonneg _) hMh0)
          _ = (C + Mh) * ε₀ := by ring
      exact mul_le_mul hs2 h_in (abs_nonneg _) (sq_nonneg ρ)
    have hint_le : |∫ s in (0 : ℝ)..ρ, _| ≤ ρ * (ρ ^ 2 * ((C + Mh) * ε₀)) :=
      (intervalIntegral.abs_integral_le_integral_abs hρ.le).trans
        ((intervalIntegral.integral_mono_on hρ.le
          ((hc_τ.fun_sub hc_0).abs.intervalIntegrable_of_Icc hρ.le)
          continuousOn_const.intervalIntegrable hbd).trans_eq
            (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
    calc |∫ s in (0 : ℝ)..ρ, _| ≤ ρ * (ρ ^ 2 * ((C + Mh) * ε₀)) := hint_le
      _ < ε := by
        dsimp [ε₀]
        have h1 : ρ * (ρ ^ 2 * (C + Mh)) < 2 * (ρ ^ 3 + 1) * (C + Mh + 1) := by
          have h3 : ρ ^ 3 * (C + Mh) ≤ (ρ ^ 3 + 1) * (C + Mh + 1) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          have hp : 0 < (ρ ^ 3 + 1) * (C + Mh + 1) := by positivity
          linarith [show ρ * (ρ ^ 2 * (C + Mh)) = ρ ^ 3 * (C + Mh) by ring]
        calc ρ * (ρ ^ 2 * ((C + Mh) * ε₀))
            = (ρ * (ρ ^ 2 * (C + Mh))) * ε / (2 * (ρ ^ 3 + 1) * (C + Mh + 1)) := by
              dsimp [ε₀]; ring
          _ < ε := by
              rw [div_lt_iff₀ (by positivity)]
              calc (ρ * (ρ ^ 2 * (C + Mh))) * ε
                  < (2 * (ρ ^ 3 + 1) * (C + Mh + 1)) * ε := mul_lt_mul_of_pos_right h1 hε
                _ = ε * (2 * (ρ ^ 3 + 1) * (C + Mh + 1)) := by ring
  have hI_deriv : HasDerivAt I (ρ ^ 2 * h σQ + ρ ^ 2 * quiescentFluxPsi h σ₀ σQ ρ) ρ := by
    rw [hasDerivAt_iff_tendsto_slope, hPsi_eq]
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_quiescentShootParam hA1 hQ hρ)).mul
      hTerm2
    refine (hTerm1.add hsl).congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (half_lt_self hρ) (by linarith : ρ < 2 * ρ)] with τ hτ hτ_ne
    have hτ_pos : 0 < τ := by linarith [hτ.1]
    have haτ := (quiescentShootParam_spec hA1 hQ hτ_pos).1
    have hcont_τ : ContinuousOn (fun s ↦ s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s))
        (Icc 0 T) := (continuousOn_id.pow 2).mul ((hExt_continuous hA1).comp_continuousOn
      (continuousOn_quiescentIVP hA1 hT))
    have hcont_ρ : ContinuousOn (fun s ↦ s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a₀ s))
        (Icc 0 T) := (continuousOn_id.pow 2).mul ((hExt_continuous hA1).comp_continuousOn
      (continuousOn_quiescentIVP hA1 hT))
    have h_uIcc_T : [[ρ, τ]] ⊆ Icc 0 T := fun s hs ↦ by
      rw [mem_uIcc] at hs
      rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_τ.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hρ.le)
      ((hcont_τ.mono h_uIcc_T).intervalIntegrable)
    have hJ : ∫ s in (0 : ℝ)..ρ, s ^ 2 * (hExt h σ₀ (quiescentIVP h σ₀ (a τ) s) -
          hExt h σ₀ (quiescentIVP h σ₀ a₀ s)) = (a τ - a₀) * J τ := by
      dsimp [J]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hρ.le] at hs
      rw [hExt_eq_h (haτ.1.le.trans (quiescentIVP_ge_init hA1 s)),
        hExt_eq_h (ha₀.1.le.trans (quiescentIVP_ge_init hA1 s))]
      have ha_ne : a τ ≠ a₀ := fun heq ↦
        hτ_ne ((strictAntiOn_quiescentShootParam hA1 hQ).injOn hτ_pos hρ heq)
      have hdiff : a τ - a₀ ≠ 0 := sub_ne_zero.mpr ha_ne
      dsimp [a, a₀] at hdiff ⊢
      rw [mul_left_comm (quiescentShootParam h σ₀ σQ τ - quiescentShootParam h σ₀ σQ ρ)
        (s ^ 2), mul_div_cancel₀ _ hdiff]
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hcont_τ.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hρ.le)
      ((hcont_ρ.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hρ.le)
    rw [slope_def_field, slope_def_field]; dsimp [I]
    have h_eq2 : (∫ s in (0 : ℝ)..ρ, s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s)) -
        ∫ s in (0 : ℝ)..ρ, s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a₀ s) = (a τ - a₀) * J τ := by
      rw [← hsub, ← hJ]; refine intervalIntegral.integral_congr fun s _ ↦ by ring
    have hnum : (∫ s in (0 : ℝ)..τ, s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s)) -
        ∫ s in (0 : ℝ)..ρ, s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a ρ) s) =
        (∫ s in ρ..τ, s ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ (a τ) s)) + (a τ - a₀) * J τ := by
      dsimp [a₀] at h_eq2 ⊢; linarith [hadj, h_eq2]
    rw [hnum, add_div]; dsimp [a, a₀]; ring
  have hzpow : HasDerivAt (fun τ : ℝ ↦ τ ^ (-2 : ℤ)) ((-2 : ℤ) * ρ ^ ((-2 : ℤ) - 1)) ρ :=
    hasDerivAt_zpow (-2) ρ (Or.inl hρ.ne')
  have hev : quiescentFlux h σ₀ σQ =ᶠ[𝓝 ρ] (fun τ : ℝ ↦ τ ^ (-2 : ℤ)) * I := by
    filter_upwards [Ioi_mem_nhds hρ] with τ hτ
    have hτ' : 0 < τ := hτ
    dsimp [Pi.mul_apply]
    rw [quiescentFlux_eq_integral hA1 hQ hτ', zpow_neg, zpow_two, one_div, sq]
    refine congr_arg ((τ * τ)⁻¹ * ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le hτ'.le] at hs; rw [quiescentProfile_def, ite_eq_left hτ',
      hExt_eq_h ((quiescentShootParam_spec hA1 hQ hτ').1.1.le.trans (quiescentIVP_ge_init hA1 s))]
  have hprod := (hzpow.mul hI_deriv).congr_of_eventuallyEq hev
  refine hprod.congr_deriv ?_
  have hIρ : I ρ = ρ ^ 2 * quiescentFlux h σ₀ σQ ρ := by
    rw [quiescentFlux_eq_integral hA1 hQ hρ, ← mul_assoc,
      mul_one_div_cancel (sq_pos_of_pos hρ).ne', one_mul]
    dsimp [I, a, a₀]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [quiescentProfile_def, ite_eq_left hρ,
      hExt_eq_h (ha₀.1.le.trans (quiescentIVP_ge_init hA1 s))]
  rw [hIρ]; norm_num; field_simp [hρ.ne']; ring

/-- Positivity `Φ'(ρ) > 0` for all `ρ > 0`. -/
theorem deriv_quiescentFlux_pos {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    0 < deriv (quiescentFlux h σ₀ σQ) ρ := by
  let V := quiescentProfile h σ₀ σQ ρ
  let Vρ := quiescentRhoDeriv h σ₀ σQ ρ
  let w : ℝ → ℝ := fun s ↦ deriv V s + Vρ s
  have hV_c2 : ContDiff ℝ 2 V := contDiff_two_quiescentProfile hA1 hQ hρ
  have hV_bvp := quiescentProfile_isQuiescentBVP hA1 hQ hρ
  have hw_deriv_V : ∀ s ∈ Ioc 0 ρ, HasDerivAt (deriv V) (h (V s) - 2 / s * deriv V s) s := by
    intro s hs
    have hd : HasDerivAt (deriv V) (deriv (deriv V) s) s :=
      (hV_c2.differentiable_deriv_two s).hasDerivAt
    have hode : radialLaplacian V s = h (V s) := by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hL : Tendsto (fun x ↦ radialLaplacian V x) (𝓝[<] s) (𝓝 (radialLaplacian V s)) := by
          have hc2 : Continuous (deriv (deriv V)) :=
            ((contDiff_succ_iff_deriv (n := 1)).mp hV_c2).2.2.continuous_deriv_one
          have hc1 : Continuous (deriv V) := hV_c2.continuous_deriv (by decide)
          have hcl : ContinuousAt (fun x ↦ deriv (deriv V) x + 2 / x * deriv V x) s :=
            hc2.continuousAt.add ((continuousAt_const.div continuousAt_id hs.1.ne').mul
              hc1.continuousAt)
          exact hcl.tendsto.mono_left nhdsWithin_le_nhds
        have hR : Tendsto (fun x ↦ h (V x)) (𝓝[<] s) (𝓝 (h (V s))) := by
          have hc : ContinuousAt (fun x ↦ h (V x)) s := by
            have hmem : Ici σ₀ ∈ 𝓝 (V s) := mem_nhds_iff.mpr
              ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi,
                quiescentProfile_gt_sigma0 hA1 hQ hρ s (right_mem_Icc.mpr hρ.le)⟩
            exact (hA1.contDiffOn_h.continuousOn.continuousAt hmem).comp
              hV_c2.continuous.continuousAt
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (hL.congr' (mem_of_superset (Ioo_mem_nhdsLT hs.1) fun x hx ↦
          hV_bvp.ode x hx)) hR
      · exact hV_bvp.ode s ⟨hs.1, hlt⟩
    rw [radialLaplacian_def] at hode
    exact hd.congr_deriv (by linarith)
  have hVρ_deriv : ∀ s > 0, HasDerivAt Vρ ((1 / s ^ 2) * ∫ t in (0 : ℝ)..s,
      t ^ 2 * derivWithin h (Ici σ₀) (V t) * Vρ t) s := by
    intro s hs; let a₀ := quiescentShootParam h σ₀ σQ ρ
    let c := -deriv V ρ / quiescentVar h σ₀ a₀ ρ
    have heq : Vρ = fun x ↦ c * quiescentVar h σ₀ a₀ x := by
      ext x; exact quiescentRhoDeriv_eq hA1 hQ hρ
    rw [heq]
    have hd := (quiescentVar_deriv_sq_eq hA1
      (quiescentShootParam_spec hA1 hQ hρ).1.1.le hs).const_mul c
    refine hd.congr_deriv ?_
    have hmul : c * ∫ t in (0 : ℝ)..s,
          t ^ 2 * derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ t) * quiescentVar h σ₀ a₀ t =
        ∫ t in (0 : ℝ)..s,
          c * (t ^ 2 * derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a₀ t) *
            quiescentVar h σ₀ a₀ t) :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [← mul_assoc, mul_comm c (1 / s ^ 2), mul_assoc, hmul]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [V]; rw [quiescentProfile_def, ite_eq_left hρ]; dsimp [a₀, c]; ring
  have hw_cont : ContinuousOn w (Icc 0 ρ) :=
    (hV_c2.continuous_deriv (by decide)).continuousOn.add
      (continuousOn_quiescentRhoDeriv_r hA1 hQ hρ hρ.le)
  have hw_deriv_Ioc : ∀ s ∈ Ioc 0 ρ, HasDerivAt w
      ((h (V s) - 2 / s * deriv V s) + (1 / s ^ 2) * ∫ t in (0 : ℝ)..s,
        t ^ 2 * derivWithin h (Ici σ₀) (V t) * Vρ t) s :=
    fun s hs ↦ (hw_deriv_V s hs).add (hVρ_deriv s hs.1)
  have hw_at_rho : HasDerivAt w
      (-(2 / ρ) * quiescentFlux h σ₀ σQ ρ + h σQ + quiescentFluxPsi h σ₀ σQ ρ) ρ := by
    have h1 := hw_deriv_Ioc ρ (right_mem_Ioc.mpr hρ)
    have hVρ_eq : V ρ = σQ := quiescentProfile_at_rho hA1 hQ hρ
    have hdV_eq : deriv V ρ = quiescentFlux h σ₀ σQ ρ := by
      dsimp [V]; rw [quiescentFlux_def, ite_eq_left hρ]
    have hPsi_eq' : (1 / ρ ^ 2) * ∫ t in (0 : ℝ)..ρ, t ^ 2 * derivWithin h (Ici σ₀) (V t) * Vρ t =
        quiescentFluxPsi h σ₀ σQ ρ := by
      rw [quiescentFluxPsi_def]
    rw [hVρ_eq, hdV_eq, hPsi_eq'] at h1
    exact h1.congr_deriv (by ring)
  rw [(hasDerivAt_quiescentFlux hA1 hQ hρ).deriv, ← hw_at_rho.deriv]
  let k : ℝ → ℝ := fun t ↦ t ^ 2 * derivWithin h (Ici σ₀) (V t) * Vρ t
  have hk_cont : ContinuousOn k (Icc 0 (ρ + 1)) :=
    ((continuousOn_id.pow 2).mul ((continuousOn_derivWithin_h hA1).comp
      hV_c2.continuous.continuousOn fun t _ ↦ by
        dsimp [V]; rw [quiescentProfile_def, ite_eq_left hρ]
        exact (quiescentShootParam_spec hA1 hQ hρ).1.1.le.trans (quiescentIVP_ge_init hA1 t))).mul
      (continuousOn_quiescentRhoDeriv_r hA1 hQ hρ (by positivity))
  let g : ℝ → ℝ := fun s ↦ s ^ 2 * h (V s) - 2 * s * deriv V s + ∫ t in (0 : ℝ)..s, k t
  have hg_eq : ∀ s ∈ Ioc 0 ρ, g s = s ^ 2 * deriv w s := fun s hs ↦ by
    rw [(hw_deriv_Ioc s hs).deriv]; dsimp [g, k]; field_simp [hs.1.ne']
  have hg_deriv : ∀ s ∈ Ioc 0 ρ,
      HasDerivAt g (s ^ 2 * derivWithin h (Ici σ₀) (V s) * w s + 2 * deriv V s) s := by
    intro s hs
    have hV_gt : σ₀ < V s := quiescentProfile_gt_sigma0 hA1 hQ hρ s (Ioc_subset_Icc_self hs)
    have hd1 : HasDerivAt (fun x ↦ x ^ 2 * h (V x))
        (2 * s * h (V s) + s ^ 2 * (derivWithin h (Ici σ₀) (V s) * deriv V s)) s := by
      have hm := (hasDerivAt_pow 2 s).mul
        ((hasDerivAt_h_of_gt hA1 hV_gt).comp s (hV_c2.differentiable (by decide) s).hasDerivAt)
      exact hm.congr_deriv (by dsimp [Function.comp_def]; ring)
    have hd2 : HasDerivAt (fun x ↦ -2 * x * deriv V x)
        (-2 * deriv V s + (-2 * s) * (h (V s) - 2 / s * deriv V s)) s := by
      have hm := (hasDerivAt_id s).mul (hw_deriv_V s hs)
      have hm2 := hm.const_mul (-2 : ℝ)
      refine (hm2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        dsimp [Pi.mul_apply]; ring)).congr_deriv ?_
      dsimp [id]; ring
    have hd3 : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, k t) (k s) s := by
      have hmem : Icc 0 (ρ + 1) ∈ 𝓝 s := Icc_mem_nhds hs.1 (by linarith [hs.2])
      have hsm : StronglyMeasurableAtFilter k (𝓝 s) volume := by
        obtain ⟨S, hS, hms⟩ := hk_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
        rw [nhdsWithin_eq_nhds.mpr hmem] at hS; exact ⟨S, hS, hms⟩
      exact intervalIntegral.integral_hasDerivAt_right
        ((hk_cont.mono (Icc_subset_Icc_right (by linarith [hs.2]))).intervalIntegrable_of_Icc
          hs.1.le) hsm (hk_cont.continuousAt hmem)
    have hsum := (hd1.add hd2).add hd3
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp [g, Pi.add_apply]; ring)).congr_deriv ?_
    dsimp [k, w]; field_simp [hs.1.ne']; ring
  have hw0 : w 0 < 0 := by
    dsimp [w]; rw [deriv_quiescentProfile_zero hA1 hρ, zero_add]
    exact quiescentRhoDeriv_neg hA1 hQ hρ le_rfl
  have hwρ : w ρ = 0 := by
    dsimp [w, V, Vρ]; rw [quiescentRhoDeriv_at_rho hA1 hQ hρ]; ring
  have hw_nonpos : ∀ s ∈ Icc 0 ρ, w s ≤ 0 := by
    by_contra hnot; push Not at hnot
    obtain ⟨x, hx, hwx⟩ := hnot
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hw_cont
    have hs₀_pos_val : 0 < w s₀ := hwx.trans_le (hmax hx)
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by
      rw [← h0] at hs₀_pos_val; linarith
    have hs₀_lt : s₀ < ρ := lt_of_le_of_ne hs₀.2 fun h1 ↦ by
      rw [h1, hwρ] at hs₀_pos_val; linarith
    have hdw₀ : deriv w s₀ = 0 := by
      have hd := hw_deriv_Ioc s₀ ⟨hs₀_pos, hs₀_lt.le⟩
      have heq0 := (hmax.isLocalMax (Icc_mem_nhds hs₀_pos hs₀_lt)).hasDerivAt_eq_zero hd
      rw [← hd.deriv] at heq0; exact heq0
    have hg0 : g s₀ = 0 := by rw [hg_eq s₀ ⟨hs₀_pos, hs₀_lt.le⟩, hdw₀, mul_zero]
    have hdg_pos : 0 < deriv g s₀ := by
      rw [(hg_deriv s₀ ⟨hs₀_pos, hs₀_lt.le⟩).deriv]
      have h1 := mul_nonneg (mul_nonneg (sq_nonneg s₀)
        (derivWithin_h_nonneg hA1 (quiescentProfile_gt_sigma0 hA1 hQ hρ s₀ hs₀).le))
        hs₀_pos_val.le
      have h2 := deriv_quiescentProfile_pos hA1 hQ hρ s₀ ⟨hs₀_pos, hs₀_lt.le⟩
      linarith
    have hsl_lim : Tendsto (slope g s₀) (𝓝[>] s₀) (𝓝 (deriv g s₀)) := by
      have hd := hg_deriv s₀ ⟨hs₀_pos, hs₀_lt.le⟩
      rw [hd.deriv]
      exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono s₀ fun _ (hx : s₀ < _) ↦ ne_of_gt hx)
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl_lim (deriv g s₀) hdg_pos
    let s₁ := min ((s₀ + ρ) / 2) (s₀ + δ / 2)
    have hs₀₁ : s₀ < s₁ := lt_min (by linarith) (by linarith)
    have hs₁ρ : s₁ < ρ := (min_le_left _ _).trans_lt (by linarith)
    have hw_strict : StrictMonoOn w (Icc s₀ s₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc s₀ s₁)
        (hw_cont.mono (Icc_subset_Icc hs₀_pos.le hs₁ρ.le)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hsl : 0 < slope g s₀ s := by
        have hd_s : dist s s₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
          linarith [hs.2.trans_le (min_le_right _ _)]
        have hh := hball hs.1 hd_s; rw [Real.dist_eq] at hh; linarith [(abs_lt.mp hh).1]
      rw [slope_def_field, hg0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1)] at hsl
      have hs_mem : s ∈ Ioc 0 ρ := ⟨hs₀_pos.trans hs.1, hs.2.le.trans hs₁ρ.le⟩
      rw [hg_eq s hs_mem] at hsl
      exact pos_of_mul_pos_right hsl (sq_nonneg s)
    have hlt := hw_strict (left_mem_Icc.mpr hs₀₁.le) (right_mem_Icc.mpr hs₀₁.le) hs₀₁
    exact hlt.not_ge (hmax ⟨hs₀_pos.le.trans hs₀₁.le, hs₁ρ.le⟩)
  by_contra hnot; push Not at hnot
  have hdw_nn : 0 ≤ deriv w ρ := by
    have hlim : Tendsto (slope w ρ) (𝓝[<] ρ) (𝓝 (deriv w ρ)) := by
      rw [hw_at_rho.deriv]
      exact (hasDerivAt_iff_tendsto_slope.mp hw_at_rho).mono_left
        (nhdsWithin_mono ρ fun _ (hx : _ < ρ) ↦ ne_of_lt hx)
    refine ge_of_tendsto hlim ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (by linarith : 0 < ρ)] with s hs_pos hs_lt
    rw [slope_def_field, hwρ, sub_zero]
    exact div_nonneg_of_nonpos (hw_nonpos s ⟨hs_pos.le, hs_lt.le⟩) (sub_neg.mpr hs_lt).le
  have hdw_eq0 : deriv w ρ = 0 := le_antisymm hnot hdw_nn
  have hgρ : g ρ = 0 := by rw [hg_eq ρ (right_mem_Ioc.mpr hρ), hdw_eq0, mul_zero]
  have hdg_pos : 0 < deriv g ρ := by
    rw [(hg_deriv ρ (right_mem_Ioc.mpr hρ)).deriv, hwρ, mul_zero, zero_add]
    exact mul_pos zero_lt_two (deriv_quiescentProfile_pos hA1 hQ hρ ρ (right_mem_Ioc.mpr hρ))
  have hsl_lim : Tendsto (slope g ρ) (𝓝[<] ρ) (𝓝 (deriv g ρ)) := by
    have hd := hg_deriv ρ (right_mem_Ioc.mpr hρ)
    rw [hd.deriv]
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono ρ fun _ (hx : _ < ρ) ↦ ne_of_lt hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl_lim (deriv g ρ) hdg_pos
  let s₁ := max (ρ / 2) (ρ - δ / 2)
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (half_pos hρ) (le_max_left _ _)
  have hs₁_lt : s₁ < ρ := max_lt (half_lt_self hρ) (by linarith)
  have hw_anti : StrictAntiOn w (Icc s₁ ρ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc s₁ ρ)
      (hw_cont.mono (Icc_subset_Icc hs₁_pos.le le_rfl)) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hsl : 0 < slope g ρ s := by
      have hd_s : dist s ρ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
        linarith [(le_max_right (ρ / 2) (ρ - δ / 2)).trans_lt hs.1]
      have hh := hball hs.2 hd_s; rw [Real.dist_eq] at hh; linarith [(abs_lt.mp hh).1]
    rw [slope_def_field, hgρ, sub_zero, div_pos_iff] at hsl
    have hs_mem : s ∈ Ioc 0 ρ := ⟨hs₁_pos.trans hs.1, hs.2.le⟩
    rw [hg_eq s hs_mem] at hsl
    rcases hsl with ⟨_, hlt⟩ | ⟨hneg_g, _⟩
    · exact absurd hlt (sub_neg.mpr hs.2).not_gt
    · exact neg_of_mul_neg_right hneg_g (sq_nonneg s)
  have hlt := hw_anti (left_mem_Icc.mpr hs₁_lt.le) (right_mem_Icc.mpr hs₁_lt.le) hs₁_lt
  rw [hwρ] at hlt
  exact hlt.not_ge (hw_nonpos s₁ ⟨hs₁_pos.le, hs₁_lt.le⟩)

/-! ### 3. `C¹` Regularity and Strict Monotonicity of `Φ` on `[0, +∞)` -/

/-- `C¹` regularity of `Φ` on `(0, +∞)`. -/
theorem contDiffOn_one_quiescentFlux {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    ContDiffOn ℝ 1 (quiescentFlux h σ₀ σQ) (Ioi 0) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun ρ hρ ↦
    (hasDerivAt_quiescentFlux hA1 hQ hρ).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  have hdeq : EqOn (deriv (quiescentFlux h σ₀ σQ))
      (fun ρ ↦ -(2 / ρ) * quiescentFlux h σ₀ σQ ρ + h σQ + quiescentFluxPsi h σ₀ σQ ρ)
      (Ioi 0) := fun ρ (hρ : 0 < ρ) ↦ (hasDerivAt_quiescentFlux hA1 hQ hρ).deriv
  refine ContinuousOn.congr ?_ hdeq
  refine (((continuousOn_const.div continuousOn_id fun ρ (hρ : 0 < ρ) ↦ hρ.ne').neg.mul
    (continuousOn_quiescentFlux_pos hA1 hQ)).add continuousOn_const).add ?_
  have hψ_cont : ContinuousOn (quiescentFluxPsi h σ₀ σQ) (Ioi 0) := by
    intro ρ₀ (hρ₀ : 0 < ρ₀)
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let T := 2 * ρ₀; have hT : 0 ≤ T := by positivity
    let F : ℝ → ℝ → ℝ := fun τ s ↦
      s ^ 2 * derivWithin h (Ici σ₀) (quiescentProfile h σ₀ σQ τ s) *
        quiescentRhoDeriv h σ₀ σQ τ s
    have hF_c : ContinuousOn (Function.uncurry F) (Icc (ρ₀ / 2) T ×ˢ Icc 0 T) := by
      have hm : ∀ p ∈ Icc (ρ₀ / 2) T ×ˢ Icc 0 T, p ∈ Ioi 0 ×ˢ Ici 0 := fun p hp ↦
        ⟨lt_of_lt_of_le (half_pos hρ₀) hp.1.1, hp.2.1⟩
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
          p.2 ^ 2 * derivWithin h (Ici σ₀) (quiescentProfile h σ₀ σQ p.1 p.2))
          (Icc (ρ₀ / 2) T ×ˢ Icc 0 T) :=
        (continuousOn_snd.pow 2).mul ((continuousOn_derivWithin_h hA1).comp
          ((continuousOn_quiescentProfile_pair hA1 hQ).mono hm) fun p hp ↦ by
            have hρ1 : 0 < p.1 := (hm p hp).1
            rw [quiescentProfile_def, ite_eq_left hρ1]
            exact (quiescentShootParam_spec hA1 hQ hρ1).1.1.le.trans (quiescentIVP_ge_init hA1 _))
      exact h1.mul ((continuous_quiescentRhoDeriv_pair hA1 hQ).mono hm)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_c
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
      (hM (ρ₀, 0) ⟨⟨(half_le_self hρ₀.le), by linarith⟩, ⟨le_rfl, hT⟩⟩)
    let η := ε * ρ₀ ^ 2 / 4; have hη : 0 < η := by positivity
    have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_c
    obtain ⟨δu, hδu, hdu⟩ := Metric.uniformContinuousOn_iff.mp hunif (η / (2 * (T + 1)))
      (by positivity)
    let δ1 := min (ρ₀ / 2) (min δu (η / (2 * (M + 1))))
    have hδ1 : 0 < δ1 := lt_min (half_pos hρ₀) (lt_min hδu (by positivity))
    obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuousAt_iff.mp
      (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0)).div
        (continuousOn_id.pow 2)
        fun x (hx : 0 < x) ↦ (sq_pos_of_pos hx).ne').continuousAt (Ioi_mem_nhds hρ₀))
      (ε / (2 * (T * M + 1))) (by positivity)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun τ hτ hτ_dist ↦ ?_⟩
    have hτ_1 : dist τ ρ₀ < δ1 := hτ_dist.trans_le (min_le_left _ _)
    have hτ_2 : dist τ ρ₀ < δ2 := hτ_dist.trans_le (min_le_right _ _)
    have hτ_abs := abs_lt.mp (by simpa [Real.dist_eq] using hτ_1.trans_le (min_le_left _ _))
    have hτ_mem : τ ∈ Icc (ρ₀ / 2) T := ⟨by linarith, by linarith⟩
    have hFτ : ContinuousOn (F τ) (Icc 0 T) := fun s hs ↦
      (hF_c (τ, s) ⟨hτ_mem, hs⟩).comp (Continuous.continuousWithinAt (Continuous.prodMk_right τ))
        fun x hx ↦ ⟨hτ_mem, hx⟩
    have hFρ : ContinuousOn (F ρ₀) (Icc 0 T) := fun s hs ↦
      (hF_c (ρ₀, s) ⟨⟨half_le_self hρ₀.le, by linarith⟩, hs⟩).comp
        (Continuous.continuousWithinAt (Continuous.prodMk_right ρ₀))
        fun x hx ↦ ⟨⟨half_le_self hρ₀.le, by linarith⟩, hx⟩
    have hint_diff : |(∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s| < η := by
      have hadj : (∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F τ s =
          ∫ s in ρ₀..τ, F τ s := by
        have h_uIcc_T : [[ρ₀, τ]] ⊆ Icc 0 T := fun s hs ↦ by
          rw [mem_uIcc] at hs
          rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩
        have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hFτ.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hρ₀.le)
          ((hFτ.mono h_uIcc_T).intervalIntegrable)
        exact sub_eq_iff_eq_add'.mpr hi.symm
      have h1 : |(∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F τ s| ≤ η / 2 := by
        rw [hadj]
        have hbd : ∀ s ∈ Ι ρ₀ τ, ‖F τ s‖ ≤ M := fun s hs ↦ by
          have hs' := uIoc_subset_uIcc hs
          rw [mem_uIcc] at hs'
          refine hM (τ, s) ⟨hτ_mem, ?_⟩
          rcases hs' with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := F τ) (a := ρ₀)
          (b := τ) hbd
        rw [Real.norm_eq_abs] at hnorm
        have hτ_M : |τ - ρ₀| ≤ η / (2 * (M + 1)) := by
          simpa [Real.dist_eq] using
            (hτ_1.le.trans (min_le_right _ _)).trans (min_le_right _ _)
        calc |∫ s in ρ₀..τ, F τ s| ≤ M * |τ - ρ₀| := hnorm
          _ ≤ M * (η / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hτ_M hM_nn
          _ = η / 2 * (M / (M + 1)) := by field_simp [show M + 1 ≠ 0 by positivity]
          _ ≤ η / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr
              (by linarith)) (by positivity)
          _ = η / 2 := mul_one _
      have h2 : |(∫ s in (0 : ℝ)..ρ₀, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s| < η / 2 := by
        have hsub : (∫ s in (0 : ℝ)..ρ₀, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s =
            ∫ s in (0 : ℝ)..ρ₀, (F τ s - F ρ₀ s) :=
          (intervalIntegral.integral_sub
            ((hFτ.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hρ₀.le)
            ((hFρ.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
              hρ₀.le)).symm
        rw [hsub]
        have hbd : ∀ s ∈ Icc 0 ρ₀, |F τ s - F ρ₀ s| ≤ η / (2 * (T + 1)) := fun s hs ↦ by
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (by linarith)⟩
          have hd : dist (τ, s) (ρ₀, s) < δu := by
            have h1 : dist (τ, s) (ρ₀, s) = dist τ ρ₀ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            rw [h1]
            exact hτ_1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          exact (hdu (τ, s) ⟨hτ_mem, hsT⟩ (ρ₀, s) ⟨⟨half_le_self hρ₀.le, by linarith⟩, hsT⟩
            hd).le
        have hint : |∫ s in (0 : ℝ)..ρ₀, F τ s - F ρ₀ s| ≤ ρ₀ * (η / (2 * (T + 1))) :=
          (intervalIntegral.abs_integral_le_integral_abs hρ₀.le).trans
            ((intervalIntegral.integral_mono_on hρ₀.le
              (((hFτ.mono (Icc_subset_Icc_right (by linarith))).fun_sub
                (hFρ.mono (Icc_subset_Icc_right (by linarith)))).abs.intervalIntegrable_of_Icc
                hρ₀.le)
              continuousOn_const.intervalIntegrable hbd).trans_eq
                (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
        calc |∫ s in (0 : ℝ)..ρ₀, F τ s - F ρ₀ s| ≤ ρ₀ * (η / (2 * (T + 1))) := hint
          _ < (T + 1) * (η / (2 * (T + 1))) :=
              mul_lt_mul_of_pos_right (by dsimp [T]; linarith) (by positivity)
          _ = η / 2 := by field_simp [show T + 1 ≠ 0 by positivity]
      have hsplit : (∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s =
          ((∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F τ s) +
            ((∫ s in (0 : ℝ)..ρ₀, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s) := by ring
      calc |(∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s|
          = |((∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F τ s) +
              ((∫ s in (0 : ℝ)..ρ₀, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s)| := by rw [hsplit]
        _ ≤ |(∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F τ s| +
              |(∫ s in (0 : ℝ)..ρ₀, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s| := abs_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt h1 h2
        _ = η := add_halves _
    have hI_bd : |∫ s in (0 : ℝ)..τ, F τ s| ≤ T * M := by
      have hτ_nn : 0 ≤ τ := le_trans (half_pos hρ₀).le hτ_mem.1
      have hbd : ∀ s ∈ Ι (0 : ℝ) τ, ‖F τ s‖ ≤ M := fun s hs ↦ by
        rw [uIoc_of_le hτ_nn] at hs
        exact hM (τ, s) ⟨hτ_mem, ⟨hs.1.le, hs.2.trans hτ_mem.2⟩⟩
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := F τ) (a := 0) (b := τ)
        hbd
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ_nn), sub_zero] at hnorm
      exact hnorm.trans (by rw [mul_comm T M]; exact mul_le_mul_of_nonneg_left hτ_mem.2 hM_nn)
    have h2_bd : |(1 / τ ^ 2 : ℝ) - 1 / ρ₀ ^ 2| < ε / (2 * (T * M + 1)) := by
      simpa [Real.dist_eq] using hb2 hτ_2
    have htermA : |(1 / τ ^ 2 - 1 / ρ₀ ^ 2) * ∫ s in (0 : ℝ)..τ, F τ s| < ε / 2 := by
      rw [abs_mul]
      calc |1 / τ ^ 2 - 1 / ρ₀ ^ 2| * |∫ s in (0 : ℝ)..τ, F τ s|
          ≤ |1 / τ ^ 2 - 1 / ρ₀ ^ 2| * (T * M) := mul_le_mul_of_nonneg_left hI_bd (abs_nonneg _)
        _ ≤ |1 / τ ^ 2 - 1 / ρ₀ ^ 2| * (T * M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (2 * (T * M + 1))) * (T * M + 1) := by
            refine mul_lt_mul_of_pos_right h2_bd (by positivity)
        _ = ε / 2 := by field_simp [show T * M + 1 ≠ 0 by positivity]
    have htermB : |(1 / ρ₀ ^ 2) *
        ((∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s)| < ε / 2 := by
      rw [abs_mul, abs_of_pos (div_pos one_pos (sq_pos_of_pos hρ₀))]
      calc (1 / ρ₀ ^ 2) * |(∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s|
          < (1 / ρ₀ ^ 2) * η := mul_lt_mul_of_pos_left hint_diff (by positivity)
        _ = ε / 4 := by dsimp [η]; field_simp [hρ₀.ne']
        _ < ε / 2 := by linarith
    rw [Real.dist_eq, quiescentFluxPsi_def, quiescentFluxPsi_def]
    have hsplit2 : ((1 / τ ^ 2) * ∫ s in (0 : ℝ)..τ, F τ s) -
          (1 / ρ₀ ^ 2) * ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s =
        (1 / τ ^ 2 - 1 / ρ₀ ^ 2) * (∫ s in (0 : ℝ)..τ, F τ s) +
          (1 / ρ₀ ^ 2) * ((∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s) := by ring
    change |((1 / τ ^ 2) * ∫ s in (0 : ℝ)..τ, F τ s) -
      (1 / ρ₀ ^ 2) * ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s| < ε
    calc |((1 / τ ^ 2) * ∫ s in (0 : ℝ)..τ, F τ s) -
          (1 / ρ₀ ^ 2) * ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s|
        = |(1 / τ ^ 2 - 1 / ρ₀ ^ 2) * (∫ s in (0 : ℝ)..τ, F τ s) +
            (1 / ρ₀ ^ 2) * ((∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s)| := by
          rw [hsplit2]
      _ ≤ |(1 / τ ^ 2 - 1 / ρ₀ ^ 2) * ∫ s in (0 : ℝ)..τ, F τ s| +
            |(1 / ρ₀ ^ 2) * ((∫ s in (0 : ℝ)..τ, F τ s) - ∫ s in (0 : ℝ)..ρ₀, F ρ₀ s)| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add htermA htermB
      _ = ε := add_halves _
  exact hψ_cont

/-- `C¹` regularity of `Φ` on `[0, +∞)`. -/
theorem contDiffOn_quiescentFlux {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    ContDiffOn ℝ 1 (quiescentFlux h σ₀ σQ) (Ici 0) := by
  let Φ' : ℝ → ℝ := fun ρ ↦ if 0 < ρ then deriv (quiescentFlux h σ₀ σQ) ρ else h σQ / 3
  have hderiv : ∀ ρ ∈ Ici (0 : ℝ), HasDerivWithinAt (quiescentFlux h σ₀ σQ) (Φ' ρ) (Ici 0) ρ := by
    intro ρ hρ
    rcases eq_or_lt_of_le hρ with rfl | hpos
    · simpa [Φ'] using hasDerivWithinAt_quiescentFlux_zero hA1 hQ
    · have hda := (hasDerivAt_quiescentFlux hA1 hQ hpos).hasDerivWithinAt (s := Ici 0)
      rw [← (hasDerivAt_quiescentFlux hA1 hQ hpos).deriv] at hda
      simpa [Φ', hpos] using hda
  have hcont_d : ContinuousOn Φ' (Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨ρ, (hρ : 0 ≤ ρ)⟩ ↦ ?_
    rcases eq_or_lt_of_le hρ with rfl | hpos
    · rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨Mh, hMh0, hMh, _⟩ := hExt_lipschitz hA1
      let BY := 2 * Real.exp (2 * (Mh * 1 + 1) * 1)
      have hBY : 0 < BY := by positivity
      have hΨ_bd : ∀ τ ∈ Ioo (0 : ℝ) 1,
          |quiescentFluxPsi h σ₀ σQ τ| ≤ (1 / 3 : ℝ) * Mh * BY * quiescentFlux h σ₀ σQ τ := by
        intro τ hτ
        let aτ := quiescentShootParam h σ₀ σQ τ
        have haτ := (quiescentShootParam_spec hA1 hQ hτ.1).1
        rw [quiescentFluxPsi_def, abs_mul, abs_of_pos (div_pos one_pos (sq_pos_of_pos hτ.1))]
        have hYτ : 1 ≤ quiescentVar h σ₀ aτ τ := quiescentVar_ge_one hA1 haτ.1.le hτ.1.le
        have hVρ_bd : ∀ s ∈ Icc 0 τ,
            |quiescentRhoDeriv h σ₀ σQ τ s| ≤ quiescentFlux h σ₀ σQ τ * BY := by
          intro s hs; rw [quiescentRhoDeriv_eq hA1 hQ hτ.1, abs_mul, abs_div, abs_neg]
          rw [show deriv (quiescentProfile h σ₀ σQ τ) τ = quiescentFlux h σ₀ σQ τ by
            rw [quiescentFlux_def, ite_eq_left hτ.1],
            abs_of_pos (quiescentFlux_pos hA1 hQ hτ.1), abs_of_pos (zero_lt_one.trans_le hYτ)]
          have h1 : quiescentFlux h σ₀ σQ τ / quiescentVar h σ₀ aτ τ ≤ quiescentFlux h σ₀ σQ τ :=
            div_le_self (quiescentFlux_pos hA1 hQ hτ.1).le hYτ
          have h2 : |quiescentVar h σ₀ aτ s| ≤ BY :=
            quiescentVar_abs_le hA1 haτ.1.le zero_le_one hMh0 hMh s ⟨hs.1, hs.2.trans hτ.2.le⟩
          exact mul_le_mul h1 h2 (abs_nonneg _) (quiescentFlux_pos hA1 hQ hτ.1).le
        have hfc : ContinuousOn (fun s ↦ s ^ 2 * derivWithin h (Ici σ₀)
            (quiescentProfile h σ₀ σQ τ s) * quiescentRhoDeriv h σ₀ σQ τ s) (Icc 0 τ) :=
          ((continuousOn_id.pow 2).mul ((continuousOn_derivWithin_h hA1).comp
            (contDiffOn_two_quiescentProfile hA1 hQ hτ.1).continuousOn
            fun s hs ↦ (quiescentProfile_gt_sigma0 hA1 hQ hτ.1 s hs).le)).mul
            (continuousOn_quiescentRhoDeriv_r hA1 hQ hτ.1 hτ.1.le)
        have hmono : ∫ s in (0 : ℝ)..τ, |s ^ 2 * derivWithin h (Ici σ₀)
              (quiescentProfile h σ₀ σQ τ s) * quiescentRhoDeriv h σ₀ σQ τ s| ≤
            τ ^ 3 / 3 * (Mh * (quiescentFlux h σ₀ σQ τ * BY)) := by
          have hc_rhs : ContinuousOn (fun s : ℝ ↦ s ^ 2 * (Mh * (quiescentFlux h σ₀ σQ τ * BY)))
              (Icc 0 τ) := by fun_prop
          have hrhs_eq : ∫ s in (0 : ℝ)..τ, s ^ 2 * (Mh * (quiescentFlux h σ₀ σQ τ * BY)) =
              τ ^ 3 / 3 * (Mh * (quiescentFlux h σ₀ σQ τ * BY)) := by
            rw [intervalIntegral.integral_mul_const, integral_pow]; ring
          refine (intervalIntegral.integral_mono_on hτ.1.le
            (hfc.abs.intervalIntegrable_of_Icc hτ.1.le)
            (hc_rhs.intervalIntegrable_of_Icc hτ.1.le) fun s hs ↦ ?_).trans_eq hrhs_eq
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
          have h1 := hMh _ (quiescentProfile_gt_sigma0 hA1 hQ hτ.1 s hs).le
          have h2 := hVρ_bd s hs
          calc s ^ 2 * |derivWithin h (Ici σ₀) (quiescentProfile h σ₀ σQ τ s)| *
                  |quiescentRhoDeriv h σ₀ σQ τ s|
              ≤ s ^ 2 * Mh * (quiescentFlux h σ₀ σQ τ * BY) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg s)) h2 (abs_nonneg _)
                  (by positivity)
            _ = s ^ 2 * (Mh * (quiescentFlux h σ₀ σQ τ * BY)) := by ring
        have hint := (intervalIntegral.abs_integral_le_integral_abs hτ.1.le).trans hmono
        calc (1 / τ ^ 2) * |∫ s in (0 : ℝ)..τ, _|
            ≤ (1 / τ ^ 2) * (τ ^ 3 / 3 * (Mh * (quiescentFlux h σ₀ σQ τ * BY))) :=
              mul_le_mul_of_nonneg_left hint (by positivity)
          _ = (1 / 3 : ℝ) * Mh * BY * quiescentFlux h σ₀ σQ τ * τ := by
              field_simp [hτ.1.ne']
          _ ≤ (1 / 3 : ℝ) * Mh * BY * quiescentFlux h σ₀ σQ τ * 1 :=
              mul_le_mul_of_nonneg_left hτ.2.le (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                hMh0) hBY.le) (quiescentFlux_pos hA1 hQ hτ.1).le)
          _ = (1 / 3 : ℝ) * Mh * BY * quiescentFlux h σ₀ σQ τ := mul_one _
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_quiescentFlux_zero hA1 hQ))
        (ε / 4) (by positivity)
      let C₁ := (1 / 3 : ℝ) * Mh * BY * (1 / 3 * h σQ + 1) + 1
      have hC₁ : 0 < C₁ := by
        dsimp [C₁]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) hMh0)
          (mul_nonneg hBY.le (by linarith [hA1.h_pos hQ] : 0 ≤ 1 / 3 * h σQ + 1))]
      refine ⟨min 1 (min δ₁ (ε / (2 * C₁))), lt_min one_pos (lt_min hδ₁ (by positivity)),
        fun ⟨τ, (hτ : 0 ≤ τ)⟩ hτ_dist ↦ ?_⟩
      change dist (Φ' τ) (Φ' 0) < ε
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · simp [Φ', hε]
      · have hτ_lt1 : τ < 1 := by
          have h1 : |τ - 0| < 1 := by
            simpa [Subtype.dist_eq, Real.dist_eq] using hτ_dist.trans_le (min_le_left _ _)
          rwa [sub_zero, abs_of_pos hτ_pos] at h1
        have hτ_d1 : dist τ 0 < δ₁ := by
          simpa [Subtype.dist_eq] using
            hτ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hτ_dC : τ < ε / (2 * C₁) := by
          have h1 : |τ - 0| < ε / (2 * C₁) := by
            simpa [Subtype.dist_eq, Real.dist_eq] using
              hτ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          rwa [sub_zero, abs_of_pos hτ_pos] at h1
        have h_sl := hb₁ ⟨hτ_pos.le, hτ_pos.ne'⟩ hτ_d1
        rw [Real.dist_eq, slope_def_field, quiescentFlux_zero, sub_zero, sub_zero] at h_sl
        have hΦ'_eq : Φ' τ = h σQ - 2 * (quiescentFlux h σ₀ σQ τ / τ) +
            quiescentFluxPsi h σ₀ σQ τ := by
          dsimp [Φ']; rw [ite_eq_left hτ_pos, (hasDerivAt_quiescentFlux hA1 hQ hτ_pos).deriv]; ring
        have hΦ'_0 : Φ' 0 = h σQ / 3 := by dsimp [Φ']; simp
        rw [Real.dist_eq, hΦ'_eq, hΦ'_0]
        have heq : h σQ - 2 * (quiescentFlux h σ₀ σQ τ / τ) + quiescentFluxPsi h σ₀ σQ τ -
            h σQ / 3 = -2 * (quiescentFlux h σ₀ σQ τ / τ - h σQ / 3) +
              quiescentFluxPsi h σ₀ σQ τ := by ring
        rw [heq]
        have hΨ_lt : |quiescentFluxPsi h σ₀ σQ τ| < ε / 2 := by
          have hMB_nn : 0 ≤ (1 / 3 : ℝ) * Mh * BY :=
            mul_nonneg (mul_nonneg (by norm_num) hMh0) hBY.le
          calc |quiescentFluxPsi h σ₀ σQ τ|
              ≤ (1 / 3 : ℝ) * Mh * BY * quiescentFlux h σ₀ σQ τ := hΨ_bd τ ⟨hτ_pos, hτ_lt1⟩
            _ ≤ (1 / 3 : ℝ) * Mh * BY * ((1 / 3 : ℝ) * h σQ * τ) :=
                mul_le_mul_of_nonneg_left (quiescentFlux_lt hA1 hQ hτ_pos).le hMB_nn
            _ = (1 / 3 * Mh * BY * (1 / 3 * h σQ)) * τ := by ring
            _ < C₁ * τ := by
                refine mul_lt_mul_of_pos_right ?_ hτ_pos
                dsimp [C₁]; linarith
            _ < C₁ * (ε / (2 * C₁)) := mul_lt_mul_of_pos_left hτ_dC hC₁
            _ = ε / 2 := by field_simp [hC₁.ne']
        calc |-2 * (quiescentFlux h σ₀ σQ τ / τ - h σQ / 3) + quiescentFluxPsi h σ₀ σQ τ|
            ≤ |-2 * (quiescentFlux h σ₀ σQ τ / τ - h σQ / 3)| +
                |quiescentFluxPsi h σ₀ σQ τ| := abs_add_le _ _
          _ = 2 * |quiescentFlux h σ₀ σQ τ / τ - h σQ / 3| + |quiescentFluxPsi h σ₀ σQ τ| := by
              rw [abs_mul, abs_neg, abs_of_pos two_pos]
          _ < 2 * (ε / 4) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left h_sl two_pos) hΨ_lt
          _ = ε := by ring
    · have hΦc := (contDiffOn_one_quiescentFlux hA1 hQ).continuousOn_derivWithin
        (uniqueDiffOn_Ioi 0) le_rfl
      have hΦc' : ContinuousAt Φ' ρ := by
        have hmem : Ioi (0 : ℝ) ∈ 𝓝 ρ := Ioi_mem_nhds hpos
        refine ((hΦc ρ hpos).continuousAt hmem).congr ?_
        filter_upwards [hmem] with τ hτ
        have hτ' : 0 < τ := hτ
        dsimp [Φ']; rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hτ'), ite_eq_left hτ']
      change ContinuousAt (Φ' ∘ Subtype.val) ⟨ρ, hρ⟩
      exact hΦc'.comp continuousAt_subtype_val
  have hdeq : EqOn (derivWithin (quiescentFlux h σ₀ σQ) (Ici 0)) Φ' (Ici 0) := fun ρ hρ ↦
    (hderiv ρ hρ).derivWithin ((uniqueDiffOn_Ici 0) ρ hρ)
  exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
    ⟨fun ρ hρ ↦ (hderiv ρ hρ).differentiableWithinAt, hcont_d.congr hdeq⟩

/-- Lemma 2.1(iii): `Φ(ρ)` is strictly increasing on `[0, +∞)`. -/
theorem strictMonoOn_quiescentFlux {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    StrictMonoOn (quiescentFlux h σ₀ σQ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_quiescentFlux hA1 hQ) fun ρ hρ ↦ ?_
  rw [interior_Ici] at hρ; exact deriv_quiescentFlux_pos hA1 hQ hρ

end Papers.arxiv_2501_04212
