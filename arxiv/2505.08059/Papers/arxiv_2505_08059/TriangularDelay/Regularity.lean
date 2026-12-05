module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2505_08059.TriangularDelay.Geometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Monotonicity, Continuity, and $C^1$ Regularity of Triangular Average Travel Time

Formalization of strict monotonicity, global continuity, $C^1$ differentiability, and strict
positivity of the derivative of the triangular-demand average travel time $T_{\mathrm{avg}}(q_p)$
on $(C, \infty)$ (Section 3.5 of Hammerl, Seshadri, Rasmussen, and Nielsen, `arXiv:2505.08059`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_08059.strictMonoOn_triAvgTravelTime`
- `Papers.arxiv_2505_08059.monotoneOn_triAvgTravelTime`
- `Papers.arxiv_2505_08059.monotone_triAvgTravelTime`
- `Papers.arxiv_2505_08059.contDiffOn_triAvgTravelTime`
- `Papers.arxiv_2505_08059.continuous_triAvgTravelTime`
- `Papers.arxiv_2505_08059.deriv_triAvgTravelTime_pos`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2505_08059

section TriangularQueueRegularity

private lemma triVirtualQueue_onset_eq_sq_div {a b C q t : ℝ} (haC : a < C) (hCq : C < q)
    (ht : t ∈ Set.Icc (triQueueOnset a C q) 2) :
    triVirtualQueue a b C q t = ((q - a) * t - 2 * (C - a)) ^ 2 / (4 * (q - a)) := by
  have hqa : q - a ≠ 0 := by linarith
  rw [triVirtualQueue_onset_to_two haC hCq ht, triQueueOnset_def, triQueueAlpha_def]
  field_simp [hqa]; ring

private lemma triQueueOnset_strictAntiOn {a C : ℝ} (haC : a < C) :
    StrictAntiOn (triQueueOnset a C) (Set.Ioi C) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  rw [triQueueOnset_def, triQueueOnset_def, triQueueAlpha_def, triQueueAlpha_def]
  exact div_lt_div_of_pos_left (sub_pos.mpr haC) (by linarith [hq₁.out]) (by linarith)

private lemma triDissipationSlackTrue_strictMonoOn {a b C : ℝ} (haC : a < C) (hbC : b < C) :
    StrictMonoOn (triDissipationSlackTrue a b C) (Set.Ioi C) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hC₁ : C < q₁ := hq₁
  have hC₂ : C < q₂ := hq₂
  let r₁ : ℝ → ℝ := fun q ↦ triQueuePeakExcess C q / triQueueAlpha a q
  let r₂ : ℝ → ℝ := fun q ↦ triQueuePeakExcess C q / triQueueBeta b q
  have hr₁_eq : ∀ q, C < q → r₁ q = 2 - 2 * (C - a) / (q - a) := fun q hq ↦ by
    simp only [r₁, triQueuePeakExcess_def, triQueueAlpha_def]
    field_simp [show q - a ≠ 0 by linarith]; ring
  have hr₂_eq : ∀ q, C < q → r₂ q = 3 - 3 * (C - b) / (q - b) := fun q hq ↦ by
    simp only [r₂, triQueuePeakExcess_def, triQueueBeta_def]
    field_simp [show q - b ≠ 0 by linarith]; ring
  have hr₁_lt : r₁ q₁ < r₁ q₂ := by
    rw [hr₁_eq q₁ hC₁, hr₁_eq q₂ hC₂]
    linarith [div_lt_div_of_pos_left (by linarith : 0 < 2 * (C - a))
      (by linarith : 0 < q₁ - a) (by linarith : q₁ - a < q₂ - a)]
  have hr₂_lt : r₂ q₁ < r₂ q₂ := by
    rw [hr₂_eq q₁ hC₁, hr₂_eq q₂ hC₂]
    linarith [div_lt_div_of_pos_left (by linarith : 0 < 3 * (C - b))
      (by linarith : 0 < q₁ - b) (by linarith : q₁ - b < q₂ - b)]
  have hr₁_pos : 0 < r₁ q₁ :=
    div_pos (sub_pos.mpr hC₁) (triQueueAlpha_pos (haC.trans hC₁))
  have hr₂_pos : 0 < r₂ q₁ :=
    div_pos (sub_pos.mpr hC₁) (triQueueBeta_pos (hbC.trans hC₁))
  have hrad_eq : ∀ q, C < q →
      2 * triMaxQueueLen a b C q / triQueueBeta b q = r₂ q ^ 2 + r₁ q * r₂ q := fun q hq ↦ by
    have hα := (triQueueAlpha_pos (haC.trans hq)).ne'
    have hβ := (triQueueBeta_pos (hbC.trans hq)).ne'
    simp only [r₁, r₂, triMaxQueueLen_def]; field_simp [hα, hβ]; ring
  have hrad1_nn : 0 ≤ 2 * triMaxQueueLen a b C q₁ / triQueueBeta b q₁ := by
    have hα := triQueueAlpha_pos (haC.trans hC₁)
    have hβ := triQueueBeta_pos (hbC.trans hC₁)
    have hH : 0 < triQueuePeakExcess C q₁ := sub_pos.mpr hC₁
    rw [triMaxQueueLen_def]; positivity
  have hrad_lt : 2 * triMaxQueueLen a b C q₁ / triQueueBeta b q₁ <
      2 * triMaxQueueLen a b C q₂ / triQueueBeta b q₂ := by
    rw [hrad_eq q₁ hC₁, hrad_eq q₂ hC₂]
    nlinarith only [hr₁_pos, hr₂_pos, hr₁_lt, hr₂_lt]
  have hsqrt_lt := Real.sqrt_lt_sqrt hrad1_nn hrad_lt
  rw [triDissipationSlackTrue_def, triDissipationSlackTrue_def]
  change r₂ q₁ + Real.sqrt (2 * triMaxQueueLen a b C q₁ / triQueueBeta b q₁) <
    r₂ q₂ + Real.sqrt (2 * triMaxQueueLen a b C q₂ / triQueueBeta b q₂)
  linarith

private lemma triVirtualQueue_nonneg_of_Icc {a b C qp t : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp)
    (ht : t ∈ Set.Icc (triQueueOnset a C qp) (2 + triDissipationSlackTrue a b C qp)) :
    0 ≤ triVirtualQueue a b C qp t := by
  rcases le_or_gt t 2 with ht2 | h2t
  · rw [triVirtualQueue_onset_to_two haC hCqp ⟨ht.1, ht2⟩]
    have hα := triQueueAlpha_pos (haC.trans hCqp); positivity
  · rcases eq_or_lt_of_le (show t - 2 ≤ triDissipationSlackTrue a b C qp by linarith [ht.2]) with
      heq | hlt
    · rw [show t = 2 + triDissipationSlackTrue a b C qp by linarith]
      exact (triVirtualQueue_dissipationTrue_eq_zero haC hCqp hbqp).ge
    · rw [show t = 2 + (t - 2) by ring]
      exact (triVirtualQueue_two_add_pos_of_lt_slack haC hCqp hbqp (by linarith) hlt).le

private lemma triVirtualQueue_sub_ratio_eq {a b C q₁ q₂ u : ℝ} (haC : a < C) (hC₁ : C < q₁)
    (h12 : q₁ < q₂) (hu₁ : u ∈ Set.Icc (triQueueOnset a C q₁) 2)
    (hA₁ : triCumArrivals a b q₁ 5 ≠ 0) (hA₂ : triCumArrivals a b q₂ 5 ≠ 0) :
    triVirtualQueue a b C q₂ u / triCumArrivals a b q₂ 5 -
        triVirtualQueue a b C q₁ u / triCumArrivals a b q₁ 5 =
      (20 * (C - a) * (q₂ - q₁) * ((q₁ - a) * (q₂ - a) * u - (C - a) * ((q₁ - a) + (q₂ - a))) +
        2 * ((7 / 2 : ℝ) * a + (3 / 2) * b) * (q₂ - q₁) *
          ((q₁ - a) * (q₂ - a) * u ^ 2 - 4 * (C - a) ^ 2)) /
        (8 * (q₁ - a) * (q₂ - a) * triCumArrivals a b q₁ 5 * triCumArrivals a b q₂ 5) := by
  have hC₂ : C < q₂ := hC₁.trans h12
  have hu₂ : u ∈ Set.Icc (triQueueOnset a C q₂) 2 :=
    ⟨(triQueueOnset_strictAntiOn haC hC₁ hC₂ h12).le.trans hu₁.1, hu₁.2⟩
  rw [triVirtualQueue_onset_eq_sq_div haC hC₁ hu₁, triVirtualQueue_onset_eq_sq_div haC hC₂ hu₂]
  have hA₁_eq : triCumArrivals a b q₁ 5 =
      (5 * (q₁ - a) + 2 * ((7 / 2 : ℝ) * a + (3 / 2) * b)) / 2 := by
    rw [triCumArrivals_five_eq]; ring
  have hA₂_eq : triCumArrivals a b q₂ 5 =
      (5 * (q₂ - a) + 2 * ((7 / 2 : ℝ) * a + (3 / 2) * b)) / 2 := by
    rw [triCumArrivals_five_eq]; ring
  have hqa₁ : q₁ - a ≠ 0 := by linarith
  have hqa₂ : q₂ - a ≠ 0 := by linarith
  calc ((q₂ - a) * u - 2 * (C - a)) ^ 2 / (4 * (q₂ - a)) / triCumArrivals a b q₂ 5 -
        ((q₁ - a) * u - 2 * (C - a)) ^ 2 / (4 * (q₁ - a)) / triCumArrivals a b q₁ 5
      = (((q₂ - a) * u - 2 * (C - a)) ^ 2 * (q₁ - a) * (2 * triCumArrivals a b q₁ 5) -
          ((q₁ - a) * u - 2 * (C - a)) ^ 2 * (q₂ - a) * (2 * triCumArrivals a b q₂ 5)) /
          (8 * (q₁ - a) * (q₂ - a) * triCumArrivals a b q₁ 5 * triCumArrivals a b q₂ 5) := by
        field_simp [hqa₁, hqa₂, hA₁, hA₂]; ring
    _ = (20 * (C - a) * (q₂ - q₁) *
            ((q₁ - a) * (q₂ - a) * u - (C - a) * ((q₁ - a) + (q₂ - a))) +
          2 * ((7 / 2 : ℝ) * a + (3 / 2) * b) * (q₂ - q₁) *
            ((q₁ - a) * (q₂ - a) * u ^ 2 - 4 * (C - a) ^ 2)) /
          (8 * (q₁ - a) * (q₂ - a) * triCumArrivals a b q₁ 5 * triCumArrivals a b q₂ 5) := by
        rw [hA₁_eq, hA₂_eq]; ring

private lemma triVirtualQueue_div_ratio_lt {a b C q₁ q₂ t : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbC : b < C) (hC₁ : C < q₁) (h12 : q₁ < q₂)
    (ht : t ∈ Set.Icc (triQueueOnset a C q₁) (2 + triDissipationSlackTrue a b C q₁)) :
    triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5 <
      triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 := by
  have hC₂ : C < q₂ := hC₁.trans h12
  have hb₁ : b < q₁ := hbC.trans hC₁
  have hb₂ : b < q₂ := hbC.trans hC₂
  have hA₁ : 0 < triCumArrivals a b q₁ 5 := by rw [triCumArrivals_five_eq]; linarith
  have hA₂ : 0 < triCumArrivals a b q₂ 5 := by rw [triCumArrivals_five_eq]; linarith
  have h_le2 : ∀ u ∈ Set.Icc (triQueueOnset a C q₁) 2,
      triVirtualQueue a b C q₁ u / triCumArrivals a b q₁ 5 <
        triVirtualQueue a b C q₂ u / triCumArrivals a b q₂ 5 := by
    intro u hu
    rw [← sub_pos, triVirtualQueue_sub_ratio_eq haC hC₁ h12 hu hA₁.ne' hA₂.ne']
    have hqa₁ : 0 < q₁ - a := by linarith
    have hqa₂ : 0 < q₂ - a := by linarith
    have hc : 0 < C - a := sub_pos.mpr haC
    have hu_ge : 2 * (C - a) ≤ (q₁ - a) * u := by
      have h1 := hu.1; rw [triQueueOnset_def, triQueueAlpha_def] at h1
      have h2 := (div_le_iff₀ (show 0 < (q₁ - a) / 2 by linarith)).mp h1; linarith
    have hu_pos : 0 < u := lt_of_lt_of_le (triQueueOnset_mem_Ioo haC hC₁).1 hu.1
    have hu_gt : 2 * (C - a) < (q₂ - a) * u := by nlinarith only [hu_ge, hu_pos, h12]
    have h1 : 0 < (q₁ - a) * (q₂ - a) * u - (C - a) * ((q₁ - a) + (q₂ - a)) := by
      nlinarith only [hu_ge, h12, hc, hqa₂]
    have h2 : 0 < (q₁ - a) * (q₂ - a) * u ^ 2 - 4 * (C - a) ^ 2 := by
      have hprod := mul_lt_mul' hu_ge hu_gt (by positivity) (by positivity)
      linarith [show ((q₁ - a) * u) * ((q₂ - a) * u) = (q₁ - a) * (q₂ - a) * u ^ 2 by ring,
        show (2 * (C - a)) * (2 * (C - a)) = 4 * (C - a) ^ 2 by ring]
    have hM : 0 ≤ (7 / 2 : ℝ) * a + (3 / 2) * b := by linarith
    have hnum : 0 < 20 * (C - a) * (q₂ - q₁) *
        ((q₁ - a) * (q₂ - a) * u - (C - a) * ((q₁ - a) + (q₂ - a))) +
        2 * ((7 / 2 : ℝ) * a + (3 / 2) * b) * (q₂ - q₁) *
          ((q₁ - a) * (q₂ - a) * u ^ 2 - 4 * (C - a) ^ 2) := by
      have ht1 : 0 < 20 * (C - a) * (q₂ - q₁) *
          ((q₁ - a) * (q₂ - a) * u - (C - a) * ((q₁ - a) + (q₂ - a))) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hc) (sub_pos.mpr h12)) h1
      have ht2 : 0 ≤ 2 * ((7 / 2 : ℝ) * a + (3 / 2) * b) * (q₂ - q₁) *
          ((q₁ - a) * (q₂ - a) * u ^ 2 - 4 * (C - a) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) (sub_pos.mpr h12).le) h2.le
      linarith
    exact div_pos hnum (by positivity)
  rcases le_or_gt t 2 with ht2 | h2t
  · exact h_le2 t ⟨ht.1, ht2⟩
  · rw [div_lt_div_iff₀ hA₁ hA₂]
    let s := t - 2
    let s₁ := triDissipationSlackTrue a b C q₁
    have hs_pos : 0 < s := by simp only [s]; linarith
    have hs_le : s ≤ s₁ := by simp only [s, s₁]; linarith [ht.2]
    have hs₁_pos : 0 < s₁ := triDissipationSlackTrue_pos haC hC₁ hb₁
    let f : ℝ → ℝ := fun σ ↦
      (triQueueAtTwo a C q₂ + triQueuePeakExcess C q₂ * σ - (triQueueBeta b q₂ / 2) * σ ^ 2) *
          triCumArrivals a b q₁ 5 -
        (triQueueAtTwo a C q₁ + triQueuePeakExcess C q₁ * σ - (triQueueBeta b q₁ / 2) * σ ^ 2) *
          triCumArrivals a b q₂ 5
    have hf_eq : ∀ σ, 0 ≤ σ → f σ =
        triVirtualQueue a b C q₂ (2 + σ) * triCumArrivals a b q₁ 5 -
          triVirtualQueue a b C q₁ (2 + σ) * triCumArrivals a b q₂ 5 := by
      intro σ hσ
      have hα₁ := (triQueueAlpha_pos (haC.trans hC₁)).ne'
      have hα₂ := (triQueueAlpha_pos (haC.trans hC₂)).ne'
      have hβ₁ := (triQueueBeta_pos hb₁).ne'
      have hβ₂ := (triQueueBeta_pos hb₂).ne'
      simp only [f]
      rw [triVirtualQueue_two_add_eq_complete_square haC hC₁ hb₁ hσ,
        triVirtualQueue_two_add_eq_complete_square haC hC₂ hb₂ hσ,
        triQueueAtTwo_def, triQueueAtTwo_def, triMaxQueueLen_def, triMaxQueueLen_def]
      field_simp [hα₁, hα₂, hβ₁, hβ₂]; ring
    have hf0 : 0 < f 0 := by
      rw [hf_eq 0 le_rfl, add_zero, sub_pos, ← div_lt_div_iff₀ hA₁ hA₂]
      exact h_le2 2 ⟨(triQueueOnset_mem_Ioo haC hC₁).2.le, le_rfl⟩
    have hf1 : 0 < f s₁ := by
      rw [hf_eq s₁ hs₁_pos.le]
      have h0 : triVirtualQueue a b C q₁ (2 + s₁) = 0 :=
        triVirtualQueue_dissipationTrue_eq_zero haC hC₁ hb₁
      have hs₁_lt : s₁ < triDissipationSlackTrue a b C q₂ :=
        triDissipationSlackTrue_strictMonoOn haC hbC hC₁ hC₂ h12
      have hpos2 : 0 < triVirtualQueue a b C q₂ (2 + s₁) :=
        triVirtualQueue_two_add_pos_of_lt_slack haC hC₂ hb₂ hs₁_pos.le hs₁_lt
      rw [h0, zero_mul, sub_zero]; exact mul_pos hpos2 hA₁
    have hcoeff : 0 ≤ (q₂ - q₁) * (a / 6 + (2 / 3 : ℝ) * b) :=
      mul_nonneg (sub_pos.mpr h12).le (by linarith)
    have hconc : f s = (1 - s / s₁) * f 0 + (s / s₁) * f s₁ +
        ((q₂ - q₁) * (a / 6 + (2 / 3 : ℝ) * b)) * s * (s₁ - s) := by
      simp only [f]
      rw [triQueueBeta_def, triQueueBeta_def, triCumArrivals_five_eq, triCumArrivals_five_eq]
      field_simp [hs₁_pos.ne']; ring
    have hrem : 0 ≤ ((q₂ - q₁) * (a / 6 + (2 / 3 : ℝ) * b)) * s * (s₁ - s) :=
      mul_nonneg (mul_nonneg hcoeff hs_pos.le) (sub_nonneg.mpr hs_le)
    have hθ1 : 0 ≤ 1 - s / s₁ := sub_nonneg.mpr ((div_le_one hs₁_pos).mpr hs_le)
    have hθ2 : 0 < s / s₁ := div_pos hs_pos hs₁_pos
    have hfs : 0 < f s := by nlinarith only [hθ1, hθ2, hf0, hf1, hrem, hconc]
    have hft := hf_eq s hs_pos.le
    rw [show 2 + s = t by simp only [s]; ring] at hft; linarith

private lemma avgTravelTime_sub_ge_onset_to_two {a b C q₁ q₂ : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbC : b < C) (hC₁ : C < q₁) (h12 : q₁ < q₂) :
    60 * ∫ t in (triQueueOnset a C q₁)..2,
        (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
          triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5) ≤
      triAvgTravelTime a b C q₂ - triAvgTravelTime a b C q₁ := by
  have hC₂ : C < q₂ := hC₁.trans h12
  have hb₁ : b < q₁ := hbC.trans hC₁
  have hb₂ : b < q₂ := hbC.trans hC₂
  have hA₂ : 0 < triCumArrivals a b q₂ 5 := by rw [triCumArrivals_five_eq]; linarith
  rw [triAvgTravelTime_def a b C q₁, ite_eq_right (not_le.mpr hC₁),
    triAvgTravelTime_def a b C q₂, ite_eq_right (not_le.mpr hC₂)]
  have hs₁ := triDissipationSlackTrue_pos haC hC₁ hb₁
  have hs₂ := triDissipationSlackTrue_pos haC hC₂ hb₂
  have ht0_lt := triQueueOnset_strictAntiOn haC hC₁ hC₂ h12
  have hs_lt := triDissipationSlackTrue_strictMonoOn haC hbC hC₁ hC₂ h12
  have ht0₁ := triQueueOnset_mem_Ioo haC hC₁
  have ht0₂ := triQueueOnset_mem_Ioo haC hC₂
  have hQ₁_int : triQueueDelayTrue a b C q₁ (triDissipationSlackTrue a b C q₁) /
      triCumArrivals a b q₁ 5 =
      ∫ t in (triQueueOnset a C q₁)..(2 + triDissipationSlackTrue a b C q₁),
        triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5 := by
    rw [← integral_triVirtualQueue_eq_triQueueDelayTrue haC hC₁ hs₁.le,
      intervalIntegral.integral_div]
  have hQ₂_int : triQueueDelayTrue a b C q₂ (triDissipationSlackTrue a b C q₂) /
      triCumArrivals a b q₂ 5 =
      ∫ t in (triQueueOnset a C q₂)..(2 + triDissipationSlackTrue a b C q₂),
        triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 := by
    rw [← integral_triVirtualQueue_eq_triQueueDelayTrue haC hC₂ hs₂.le,
      intervalIntegral.integral_div]
  have hsub1 : (∫ t in (triQueueOnset a C q₂)..(2 + triDissipationSlackTrue a b C q₁),
      triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5) +
      (∫ t in (2 + triDissipationSlackTrue a b C q₁)..(2 + triDissipationSlackTrue a b C q₂),
        triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5) =
      ∫ t in (triQueueOnset a C q₂)..(2 + triDissipationSlackTrue a b C q₂),
        triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 :=
    intervalIntegral.integral_add_adjacent_intervals
      (((continuous_triVirtualQueue a b C q₂).div_const _).intervalIntegrable _ _)
      (((continuous_triVirtualQueue a b C q₂).div_const _).intervalIntegrable _ _)
  have hsub2 : (∫ t in (triQueueOnset a C q₂)..(triQueueOnset a C q₁),
      triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5) +
      (∫ t in (triQueueOnset a C q₁)..(2 + triDissipationSlackTrue a b C q₁),
        triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5) =
      ∫ t in (triQueueOnset a C q₂)..(2 + triDissipationSlackTrue a b C q₁),
        triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 :=
    intervalIntegral.integral_add_adjacent_intervals
      (((continuous_triVirtualQueue a b C q₂).div_const _).intervalIntegrable _ _)
      (((continuous_triVirtualQueue a b C q₂).div_const _).intervalIntegrable _ _)
  have houter1 : 0 ≤ ∫ t in (triQueueOnset a C q₂)..(triQueueOnset a C q₁),
      triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 :=
    intervalIntegral.integral_nonneg ht0_lt.le fun t ht ↦
      div_nonneg (triVirtualQueue_nonneg_of_Icc haC hC₂ hb₂
        ⟨ht.1, ht.2.trans (by linarith [ht0₁.2, hs₂])⟩) hA₂.le
  have houter2 : 0 ≤ ∫ t in (2 + triDissipationSlackTrue a b C q₁)..
      (2 + triDissipationSlackTrue a b C q₂),
      triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
      div_nonneg (triVirtualQueue_nonneg_of_Icc haC hC₂ hb₂
        ⟨by linarith [ht0₂.2, hs₁, ht.1], ht.2⟩) hA₂.le
  have hsub_mid : ∫ t in (triQueueOnset a C q₁)..(2 + triDissipationSlackTrue a b C q₁),
      (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
        triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5) =
      (∫ t in (triQueueOnset a C q₁)..(2 + triDissipationSlackTrue a b C q₁),
        triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5) -
      (∫ t in (triQueueOnset a C q₁)..(2 + triDissipationSlackTrue a b C q₁),
        triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5) :=
    intervalIntegral.integral_sub
      (((continuous_triVirtualQueue a b C q₂).div_const _).intervalIntegrable _ _)
      (((continuous_triVirtualQueue a b C q₁).div_const _).intervalIntegrable _ _)
  have hdiff_cont : Continuous (fun t ↦ triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
      triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5) :=
    ((continuous_triVirtualQueue a b C q₂).div_const _).sub
      ((continuous_triVirtualQueue a b C q₁).div_const _)
  have hsplit_2 : (∫ t in (triQueueOnset a C q₁)..2,
      (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
        triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5)) +
      (∫ t in 2..(2 + triDissipationSlackTrue a b C q₁),
        (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
          triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5)) =
      ∫ t in (triQueueOnset a C q₁)..(2 + triDissipationSlackTrue a b C q₁),
        (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
          triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hdiff_cont.intervalIntegrable _ _) (hdiff_cont.intervalIntegrable _ _)
  have htail_nn : 0 ≤ ∫ t in 2..(2 + triDissipationSlackTrue a b C q₁),
      (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
        triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5) :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ sub_nonneg.mpr
      (triVirtualQueue_div_ratio_lt ha0 haC hb0 hbC hC₁ h12 ⟨ht0₁.2.le.trans ht.1, ht.2⟩).le
  rw [mul_div_assoc, mul_div_assoc]
  linarith

/-- Strict monotonicity of `triAvgTravelTime a b C` on `[C, ∞)` whenever `0 ≤ a < C` and
`0 ≤ b < C`. -/
theorem strictMonoOn_triAvgTravelTime {a b C : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbC : b < C) : StrictMonoOn (triAvgTravelTime a b C) (Set.Ici C) := by
  intro q₁ hq₁ q₂ hq₂ h12
  rcases eq_or_lt_of_le hq₁ with rfl | hC₁
  · have hA₂ : 0 < triCumArrivals a b q₂ 5 := by rw [triCumArrivals_five_eq]; linarith
    have hd₂ := triQueueDelayTrue_dissipation_pos haC h12 (hbC.trans h12)
    rw [triAvgTravelTime_def a b C C, ite_eq_left le_rfl,
      triAvgTravelTime_def a b C q₂, ite_eq_right (not_le.mpr h12)]
    linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 60) hd₂) hA₂]
  · have hC₂ : C < q₂ := hC₁.trans h12
    have ht0₁ := triQueueOnset_mem_Ioo haC hC₁
    have hdiff_cont : Continuous (fun t ↦ triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
        triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5) :=
      ((continuous_triVirtualQueue a b C q₂).div_const _).sub
        ((continuous_triVirtualQueue a b C q₁).div_const _)
    have hpos_int : 0 < ∫ t in (triQueueOnset a C q₁)..2,
        (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
          triVirtualQueue a b C q₁ t / triCumArrivals a b q₁ 5) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hdiff_cont.intervalIntegrable _ _)
        (fun t ht ↦ sub_pos.mpr (triVirtualQueue_div_ratio_lt ha0 haC hb0 hbC hC₁ h12
          ⟨ht.1.le, ht.2.le.trans
            (by linarith [triDissipationSlackTrue_pos haC hC₁ (hbC.trans hC₁)])⟩))
        ht0₁.2
    linarith [avgTravelTime_sub_ge_onset_to_two ha0 haC hb0 hbC hC₁ h12]

/-- Monotonicity of `triAvgTravelTime a b C` on `[C, ∞)` whenever `0 ≤ a < C` and `0 ≤ b < C`. -/
theorem monotoneOn_triAvgTravelTime {a b C : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbC : b < C) : MonotoneOn (triAvgTravelTime a b C) (Set.Ici C) :=
  (strictMonoOn_triAvgTravelTime ha0 haC hb0 hbC).monotoneOn

/-- Global monotonicity of `triAvgTravelTime a b C` on `ℝ` whenever `0 ≤ a < C` and `0 ≤ b < C`. -/
theorem monotone_triAvgTravelTime {a b C : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbC : b < C) : Monotone (triAvgTravelTime a b C) := by
  intro q₁ q₂ h12
  rcases le_or_gt q₂ C with hq2 | hC2
  · have hq1 : q₁ ≤ C := h12.trans hq2
    rw [triAvgTravelTime_def a b C q₁, ite_eq_left hq1,
      triAvgTravelTime_def a b C q₂, ite_eq_left hq2]
  · rcases le_or_gt q₁ C with hq1 | hC1
    · have hC_le := monotoneOn_triAvgTravelTime ha0 haC hb0 hbC le_rfl hC2.le hC2.le
      rw [triAvgTravelTime_def a b C q₁, ite_eq_left hq1]
      rwa [triAvgTravelTime_def a b C C, ite_eq_left le_rfl] at hC_le
    · exact monotoneOn_triAvgTravelTime ha0 haC hb0 hbC hC1.le hC2.le h12

private def triAvgBranch (a b C qp : ℝ) : ℝ :=
  5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
    (a + (5 / 2 : ℝ) * qp + (3 / 2 : ℝ) * b)

private lemma triAvgTravelTime_eq_branch_Ici {a b C q : ℝ} (hq : C ≤ q) :
    triAvgTravelTime a b C q = triAvgBranch a b C q := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · rw [triAvgTravelTime_def a b C C, ite_eq_left le_rfl, triAvgBranch]
    simp only [triQueueDelayTrue_def, triDissipationSlackTrue_def, triMaxQueueLen_def,
      triQueueAtTwo_def, triQueuePeakExcess_def, triQueueOnset_def, triQueueAlpha_def]
    by_cases hqa : C - a = 0
    · simp [hqa]
    · have h2 : 2 - (C - a) / ((C - a) / 2) = 0 := by field_simp [hqa]; ring
      simp [h2]
  · rw [triAvgTravelTime_def a b C q, ite_eq_right (not_le.mpr hlt),
      triCumArrivals_five_eq, triAvgBranch]

/-- $C^1$ regularity of `triAvgTravelTime a b C` on `(C, ∞)` whenever `0 ≤ a < C` and
`0 ≤ b < C`. -/
theorem contDiffOn_triAvgTravelTime {a b C : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbC : b < C) : ContDiffOn ℝ 1 (triAvgTravelTime a b C) (Set.Ioi C) := by
  have hα_ne : ∀ q ∈ Set.Ioi C, triQueueAlpha a q ≠ 0 :=
    fun q hq ↦ (triQueueAlpha_pos (haC.trans hq)).ne'
  have hβ_ne : ∀ q ∈ Set.Ioi C, triQueueBeta b q ≠ 0 :=
    fun q hq ↦ (triQueueBeta_pos (hbC.trans hq)).ne'
  have hA_ne : ∀ q ∈ Set.Ioi C, a + (5 / 2 : ℝ) * q + (3 / 2 : ℝ) * b ≠ 0 :=
    fun q hq ↦ ne_of_gt (by linarith [hq.out])
  have hc_α : ContDiffOn ℝ 1 (fun q ↦ triQueueAlpha a q) (Set.Ioi C) := by
    simp only [triQueueAlpha_apply]; fun_prop
  have hc_β : ContDiffOn ℝ 1 (fun q ↦ triQueueBeta b q) (Set.Ioi C) := by
    simp only [triQueueBeta_apply]; fun_prop
  have hc_H : ContDiffOn ℝ 1 (fun q ↦ triQueuePeakExcess C q) (Set.Ioi C) := by
    simp only [triQueuePeakExcess_apply]; fun_prop
  have hc_t0 : ContDiffOn ℝ 1 (fun q ↦ triQueueOnset a C q) (Set.Ioi C) := by
    simp only [triQueueOnset_apply]; exact contDiffOn_const.div hc_α hα_ne
  have hc_L2 : ContDiffOn ℝ 1 (fun q ↦ triMaxQueueLen a b C q) (Set.Ioi C) := by
    simp only [triMaxQueueLen_apply]
    exact ((hc_H.pow 2).div_const 2).mul
      ((contDiffOn_const.div hc_α hα_ne).add (contDiffOn_const.div hc_β hβ_ne))
  have hc_Q2 : ContDiffOn ℝ 1 (fun q ↦ triQueueAtTwo a C q) (Set.Ioi C) := by
    simp only [triQueueAtTwo_apply]
    exact (hc_H.pow 2).div (contDiffOn_const.mul hc_α) fun q hq ↦ by
      linarith [triQueueAlpha_pos (haC.trans hq)]
  have hrad_ne : ∀ q ∈ Set.Ioi C, 2 * triMaxQueueLen a b C q / triQueueBeta b q ≠ 0 := by
    intro q hq
    have hα := triQueueAlpha_pos (haC.trans hq)
    have hβ := triQueueBeta_pos (hbC.trans hq)
    have hH : 0 < triQueuePeakExcess C q := sub_pos.mpr hq
    rw [triMaxQueueLen_def]; positivity
  have hc_s1 : ContDiffOn ℝ 1 (fun q ↦ triDissipationSlackTrue a b C q) (Set.Ioi C) := by
    simp only [triDissipationSlackTrue_apply]
    exact (hc_H.div hc_β hβ_ne).add
      (((contDiffOn_const.mul hc_L2).div hc_β hβ_ne).sqrt hrad_ne)
  have hc_branch : ContDiffOn ℝ 1 (triAvgBranch a b C) (Set.Ioi C) := by
    unfold triAvgBranch
    simp only [triQueueDelayTrue_apply]
    refine contDiffOn_const.add ((contDiffOn_const.mul ?_).div (by fun_prop) hA_ne)
    exact ((((hc_α.div_const 6).mul ((contDiffOn_const.sub hc_t0).pow 3)).add
      (hc_Q2.mul hc_s1)).add ((hc_H.div_const 2).mul (hc_s1.pow 2))).sub
      ((hc_β.div_const 6).mul (hc_s1.pow 3))
  exact hc_branch.congr fun q hq ↦ triAvgTravelTime_eq_branch_Ici hq.le

/-- Global continuity of `triAvgTravelTime a b C` whenever `0 ≤ a < C` and `0 ≤ b < C`. -/
theorem continuous_triAvgTravelTime {a b C : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbC : b < C) : Continuous (triAvgTravelTime a b C) := by
  rw [continuous_iff_continuousAt]
  intro q
  rcases lt_trichotomy q C with hlt | heq | hgt
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (5 : ℝ)) q).congr
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun u hu ↦ by
        rw [triAvgTravelTime_def a b C u, ite_eq_left hu.le])
  · subst heq
    have hleft : ContinuousWithinAt (triAvgTravelTime a b q) (Set.Iic q) q :=
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (5 : ℝ)) (Set.Iic q) q).congr
        (fun u hu ↦ by rw [triAvgTravelTime_def a b q u, ite_eq_left hu.out])
        (by rw [triAvgTravelTime_def a b q q, ite_eq_left le_rfl])
    have hcont_br : ContinuousAt (triAvgBranch a b q) q := by
      unfold triAvgBranch
      simp only [triQueueDelayTrue_apply, triDissipationSlackTrue_apply, triMaxQueueLen_apply,
        triQueueAtTwo_apply, triQueueOnset_apply, triQueuePeakExcess_apply, triQueueAlpha_apply,
        triQueueBeta_apply]
      fun_prop (disch := linarith)
    have hright : ContinuousWithinAt (triAvgTravelTime a b q) (Set.Ici q) q :=
      hcont_br.continuousWithinAt.congr (fun u hu ↦ triAvgTravelTime_eq_branch_Ici hu)
        (triAvgTravelTime_eq_branch_Ici le_rfl)
    have hu := hleft.union hright
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
  · exact (contDiffOn_triAvgTravelTime ha0 haC hb0 hbC).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hgt)

/-- Strictly positive derivative `0 < deriv (triAvgTravelTime a b C) q` on `(C, ∞)` whenever
`0 ≤ a < C` and `0 ≤ b < C`. -/
theorem deriv_triAvgTravelTime_pos {a b C q : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbC : b < C) (hq : C < q) :
    0 < deriv (triAvgTravelTime a b C) q := by
  have hd : HasDerivAt (triAvgTravelTime a b C) (deriv (triAvgTravelTime a b C) q) q :=
    (((contDiffOn_triAvgTravelTime ha0 haC hb0 hbC).differentiableOn one_ne_zero q hq
      ).differentiableAt (isOpen_Ioi.mem_nhds hq)).hasDerivAt
  have htend : Tendsto (slope (triAvgTravelTime a b C) q) (𝓝[>] q)
      (𝓝 (deriv (triAvgTravelTime a b C) q)) :=
    hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE q)
  have hu₁_pos : 0 < q - a := by linarith
  have hc_pos : 0 < C - a := sub_pos.mpr haC
  have hM_nn : 0 ≤ (7 / 2 : ℝ) * a + (3 / 2) * b := by linarith
  have huc : 0 < (q - a) - (C - a) := by linarith
  have ht0 := triQueueOnset_mem_Ioo haC hq
  let t₀ := triQueueOnset a C q; let m := (t₀ + 2) / 2
  have hm_lt : m < 2 := by simp only [m, t₀]; linarith [ht0.2]
  have hm_ge : t₀ ≤ m := by simp only [m, t₀]; linarith [ht0.2]
  have hA₁ : 0 < triCumArrivals a b q 5 := by rw [triCumArrivals_five_eq]; linarith
  have hA₁_hi : 0 < triCumArrivals a b (q + 1) 5 := by rw [triCumArrivals_five_eq]; linarith
  let δ₀ : ℝ := (20 * (C - a) * (q - a) * (q - C)) /
    (8 * (q - a) * (q - a + 1) * triCumArrivals a b q 5 * triCumArrivals a b (q + 1) 5)
  have hδ₀ : 0 < δ₀ := by simp only [δ₀]; positivity
  let δ : ℝ := 60 * ((2 - m) * δ₀)
  have hδ : 0 < δ := mul_pos (by norm_num) (mul_pos (sub_pos.mpr hm_lt) hδ₀)
  have hev : ∀ᶠ q₂ in 𝓝[>] q, δ ≤ slope (triAvgTravelTime a b C) q q₂ := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : q < q + 1)] with q₂ hq₂
    have h12 : q < q₂ := hq₂.1
    have hC₂ : C < q₂ := hq.trans h12
    have hA₂ : 0 < triCumArrivals a b q₂ 5 := by rw [triCumArrivals_five_eq]; linarith
    have hdiff_cont : Continuous (fun t ↦ triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
        triVirtualQueue a b C q t / triCumArrivals a b q 5) :=
      ((continuous_triVirtualQueue a b C q₂).div_const _).sub
        ((continuous_triVirtualQueue a b C q).div_const _)
    have hsplit : (∫ t in t₀..m, (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
        triVirtualQueue a b C q t / triCumArrivals a b q 5)) +
        (∫ t in m..2, (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
          triVirtualQueue a b C q t / triCumArrivals a b q 5)) =
        ∫ t in t₀..2, (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
          triVirtualQueue a b C q t / triCumArrivals a b q 5) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hdiff_cont.intervalIntegrable _ _) (hdiff_cont.intervalIntegrable _ _)
    have hleft_nn : 0 ≤ ∫ t in t₀..m, (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
        triVirtualQueue a b C q t / triCumArrivals a b q 5) :=
      intervalIntegral.integral_nonneg hm_ge fun t ht ↦ sub_nonneg.mpr
        (triVirtualQueue_div_ratio_lt ha0 haC hb0 hbC hq h12 ⟨ht.1, ht.2.trans (by
          linarith [hm_lt, triDissipationSlackTrue_pos haC hq (hbC.trans hq)])⟩).le
    have hm_low : ∀ t ∈ Set.Icc m 2, (q₂ - q) * δ₀ ≤
        triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
          triVirtualQueue a b C q t / triCumArrivals a b q 5 := by
      intro t ht
      have ht₁ : t ∈ Set.Icc t₀ 2 := ⟨hm_ge.trans ht.1, ht.2⟩
      rw [triVirtualQueue_sub_ratio_eq haC hq h12 ht₁ hA₁.ne' hA₂.ne']
      have hqa₂ : 0 < q₂ - a := by linarith
      have ht0_eq : (q - a) * t₀ = 2 * (C - a) := by
        simp only [t₀, triQueueOnset_def, triQueueAlpha_def]
        field_simp [hu₁_pos.ne']
      have hut_ge : (C - a) + (q - a) ≤ (q - a) * t := by
        have hmul := mul_le_mul_of_nonneg_left ht.1 hu₁_pos.le
        simp only [m] at hmul; linarith only [hmul, ht0_eq]
      have h1_step : (q - a) * (q - C) ≤
          (q - a) * (q₂ - a) * t - (C - a) * ((q - a) + (q₂ - a)) := by
        have hmul1 : ((C - a) + (q - a)) * (q₂ - a) ≤ (q - a) * t * (q₂ - a) :=
          mul_le_mul_of_nonneg_right hut_ge hqa₂.le
        have hid1 : ((C - a) + (q - a)) * (q₂ - a) - (C - a) * ((q - a) + (q₂ - a)) =
            (q - a) * (q₂ - C) := by ring
        have hmul2 : (q - a) * (q - C) ≤ (q - a) * (q₂ - C) :=
          mul_le_mul_of_nonneg_left (by linarith) hu₁_pos.le
        linarith only [hmul1, hid1, hmul2,
          show (q - a) * t * (q₂ - a) = (q - a) * (q₂ - a) * t by ring]
      have ht_pos : 0 < t := lt_of_lt_of_le (by simp only [m]; linarith [ht0.1]) ht.1
      have hqt1 : 2 * (C - a) ≤ (q - a) * t := by linarith only [hut_ge, huc]
      have hqt2 : 2 * (C - a) ≤ (q₂ - a) * t :=
        hqt1.trans (mul_le_mul_of_nonneg_right (by linarith) ht_pos.le)
      have h2_step : 0 ≤ (q - a) * (q₂ - a) * t ^ 2 - 4 * (C - a) ^ 2 := by
        have hprod := mul_le_mul hqt1 hqt2 (by positivity) (by positivity)
        linarith only [hprod,
          show ((q - a) * t) * ((q₂ - a) * t) = (q - a) * (q₂ - a) * t ^ 2 by ring,
          show (2 * (C - a)) * (2 * (C - a)) = 4 * (C - a) ^ 2 by ring]
      have hnum_ge : (q₂ - q) * (20 * (C - a) * (q - a) * (q - C)) ≤
          20 * (C - a) * (q₂ - q) * ((q - a) * (q₂ - a) * t - (C - a) * ((q - a) + (q₂ - a))) +
            2 * ((7 / 2 : ℝ) * a + (3 / 2) * b) * (q₂ - q) *
              ((q - a) * (q₂ - a) * t ^ 2 - 4 * (C - a) ^ 2) := by
        have ht1 : (q₂ - q) * (20 * (C - a) * (q - a) * (q - C)) ≤
            20 * (C - a) * (q₂ - q) *
              ((q - a) * (q₂ - a) * t - (C - a) * ((q - a) + (q₂ - a))) := by
          have := mul_le_mul_of_nonneg_left h1_step
            (by positivity : 0 ≤ 20 * (C - a) * (q₂ - q))
          linarith only [this, show 20 * (C - a) * (q₂ - q) * ((q - a) * (q - C)) =
            (q₂ - q) * (20 * (C - a) * (q - a) * (q - C)) by ring]
        have ht2 : 0 ≤ 2 * ((7 / 2 : ℝ) * a + (3 / 2) * b) * (q₂ - q) *
            ((q - a) * (q₂ - a) * t ^ 2 - 4 * (C - a) ^ 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_nn) (sub_pos.mpr h12).le) h2_step
        linarith only [ht1, ht2]
      have hden_le : 8 * (q - a) * (q₂ - a) * triCumArrivals a b q 5 * triCumArrivals a b q₂ 5 ≤
          8 * (q - a) * (q - a + 1) * triCumArrivals a b q 5 * triCumArrivals a b (q + 1) 5 := by
        have hu2_le : q₂ - a ≤ q - a + 1 := by linarith [hq₂.2]
        have hA2_le : triCumArrivals a b q₂ 5 ≤ triCumArrivals a b (q + 1) 5 := by
          rw [triCumArrivals_five_eq, triCumArrivals_five_eq]; linarith [hq₂.2]
        have hp1 : 8 * (q - a) * (q₂ - a) ≤ 8 * (q - a) * (q - a + 1) :=
          mul_le_mul_of_nonneg_left hu2_le (by positivity)
        have hp2 : 8 * (q - a) * (q₂ - a) * triCumArrivals a b q 5 ≤
            8 * (q - a) * (q - a + 1) * triCumArrivals a b q 5 :=
          mul_le_mul_of_nonneg_right hp1 hA₁.le
        exact mul_le_mul hp2 hA2_le hA₂.le (by positivity)
      have hstep1 : ((q₂ - q) * (20 * (C - a) * (q - a) * (q - C))) /
          (8 * (q - a) * (q₂ - a) * triCumArrivals a b q 5 * triCumArrivals a b q₂ 5) ≤
          (20 * (C - a) * (q₂ - q) * ((q - a) * (q₂ - a) * t - (C - a) * ((q - a) + (q₂ - a))) +
            2 * ((7 / 2 : ℝ) * a + (3 / 2) * b) * (q₂ - q) *
              ((q - a) * (q₂ - a) * t ^ 2 - 4 * (C - a) ^ 2)) /
            (8 * (q - a) * (q₂ - a) * triCumArrivals a b q 5 * triCumArrivals a b q₂ 5) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)
      have hstep2 : (q₂ - q) * δ₀ ≤ ((q₂ - q) * (20 * (C - a) * (q - a) * (q - C))) /
          (8 * (q - a) * (q₂ - a) * triCumArrivals a b q 5 * triCumArrivals a b q₂ 5) := by
        rw [show (q₂ - q) * δ₀ = ((q₂ - q) * (20 * (C - a) * (q - a) * (q - C))) /
            (8 * (q - a) * (q - a + 1) * triCumArrivals a b q 5 * triCumArrivals a b (q + 1) 5) by
            simp only [δ₀]; ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      exact hstep2.trans hstep1
    have hm_int : (2 - m) * ((q₂ - q) * δ₀) ≤
        ∫ t in m..2, (triVirtualQueue a b C q₂ t / triCumArrivals a b q₂ 5 -
          triVirtualQueue a b C q t / triCumArrivals a b q 5) := by
      have hconst := intervalIntegral.integral_const ((q₂ - q) * δ₀) (a := m) (b := 2)
      rw [smul_eq_mul] at hconst; rw [← hconst]
      exact intervalIntegral.integral_mono_on hm_lt.le intervalIntegrable_const
        (hdiff_cont.intervalIntegrable _ _) hm_low
    have hmain := avgTravelTime_sub_ge_onset_to_two ha0 haC hb0 hbC hq h12
    have hmul_sub : (q₂ - q) * δ ≤ triAvgTravelTime a b C q₂ - triAvgTravelTime a b C q := by
      simp only [δ]; linarith only [hmain, hsplit, hleft_nn, hm_int]
    rw [slope_def_field]
    exact (le_div_iff₀ (sub_pos.mpr h12)).mpr (mul_comm δ (q₂ - q) ▸ hmul_sub)
  exact lt_of_lt_of_le hδ (ge_of_tendsto htend hev)

end TriangularQueueRegularity

end Papers.arxiv_2505_08059

end
