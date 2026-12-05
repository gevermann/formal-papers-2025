module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.SecondOrderGreen
public import Papers.arxiv_2501_11652.ReflectionGreen
public import Papers.arxiv_2501_11652.PeriodicPiecewise
public import Papers.arxiv_2501_11652.ConstantSignUnit
public import Papers.arxiv_2501_11652.ConstantSignUnitMin

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2501_11652.ReflectionGreenSign

/-!
# Constant-Sign Regions of `\overline{H}_{m, M}` for `T ∈ (0, 1]`

Formalization of Lemma 5.19 and the complete positive and negative
constant-sign parameter regions of `\overline{H}_{m, M}` for `T ∈ (0, 1]` (Section 5.3 of
`arXiv:2501.11652v2`, `Artigo-reflection-piecewise-periodico-v2.tex`, lines 1842–1968). Verified
under standard Lean axioms.

## Formalization Notes and boundary notes

- Lines 1889–1910: the open curve `-m < M < (1/2) m (-1 + cot(m T))` characterizes uniform strict
  positivity `∃ c > 0, c ≤ \overline{H}_{m, M}` (pointwise positivity holds up to `M ≤
  (1/2) m (-1 + cot(m T))`, where `inf = qBarZeroLeft = 0`); symmetrically,
  `-(1/2) m (1 + cot(m T)) < M < -m` characterizes uniform strict negativity.
- Lines 1945–1946: the negative boundary curve prints `M > 0` on `M = -(1/2) m (1 + cot(m T))`
  and `m = \pi / (4 T)` on `M < 0`, swapping the signs relative to Lemma 5.9
  (`neg_boundary_curve_sign_discrepancy`).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

public section

private lemma mem_Icc_zero {T : ℝ} (hT : 0 < T) : (0 : ℝ) ∈ Icc (-T) T :=
  ⟨by linarith, hT.le⟩

private lemma sin_neg_of_Ioo_neg {x : ℝ} (hx1 : -(Real.pi / 4) < x) (hx2 : x < 0) :
    Real.sin x < 0 := by
  rw [← neg_pos, ← Real.sin_neg]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private lemma nonEigenvalue_of_mem_Ioo {T m : ℝ} (hT : 0 < T)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) :
    ∀ k : ℤ, m ≠ k * Real.pi / T := by
  refine (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mpr ⟨hm, ?_⟩
  rcases lt_or_gt_of_ne hm with hm0 | hm0
  · exact (sin_neg_of_Ioo_neg hmT.1 (mul_neg_of_neg_of_pos hm0 hT)).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hm0 hT)
      (by linarith [hmT.2, Real.pi_pos])).ne'

private lemma neg_mem_Ioo_pi_div_four {T m : ℝ}
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    (-m) * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
  rw [neg_mul]; exact ⟨by linarith [hmT.2], by linarith [hmT.1]⟩

private lemma upper_bound_neg_param {T m : ℝ} (hsin : Real.sin (m * T) ≠ 0) :
    (1 / 2) * (-m) * (-1 + Real.cot ((-m) * T)) = (1 / 2) * m * (1 + Real.cot (m * T)) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, neg_mul, Real.cos_neg, Real.sin_neg]
  field_simp [hsin]; ring

/-! ### 1. Sign change outside `[-π/4, π/4]` and boundary limits at `m = 0` -/

/-- If `m * T ∉ [-π/4, π/4]`, then `reflPieceGreen T m M` changes sign on `(0, s)` for
`s ∈ (-T, T) \ {0}` (and hence on `(-T, T) × (-T, T)`). -/
theorem reflPieceGreen_changes_sign_of_not_mem_Icc {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0)
    (hmT : m * T ∉ Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    (∃ s₁ ∈ Ioo (-T) T, s₁ ≠ 0 ∧ 0 < reflPieceGreen T m M 0 s₁) ∧
      (∃ s₂ ∈ Ioo (-T) T, s₂ ≠ 0 ∧ reflPieceGreen T m M 0 s₂ < 0) := by
  have ⟨hm_ne, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have h0s : ∀ s, reflPieceGreen T m M 0 s = (m / (m + M)) * reflGreen T m 0 s := fun s ↦ by
    rw [reflPieceGreen_of_le_one hT hT1 hm hmM (mem_Icc_zero hT)]; field_simp [hmM]; ring
  have ⟨⟨s₁, hs₁, h10, hpos⟩, ⟨s₂, hs₂, h20, hneg⟩⟩ :
      (∃ s₁ ∈ Ioo (-T) T, s₁ ≠ 0 ∧ 0 < reflGreen T m 0 s₁) ∧
        (∃ s₂ ∈ Ioo (-T) T, s₂ ≠ 0 ∧ reflGreen T m 0 s₂ < 0) := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hmT
    rcases hmT with hlt | hgt
    · obtain ⟨⟨a, ha, hp⟩, ⟨b, hb, hn⟩⟩ :=
        reflGreen_zero_changes_sign_of_lt_neg_pi_div_four hT hlt hsin
      exact ⟨⟨a, ⟨ha.1, ha.2.trans hT⟩, ha.2.ne, hp⟩, ⟨b, ⟨hb.1, hb.2.trans hT⟩, hb.2.ne, hn⟩⟩
    · obtain ⟨⟨a, ha, hp⟩, ⟨b, hb, hn⟩⟩ :=
        reflGreen_zero_changes_sign_of_gt_pi_div_four hT hgt hsin
      exact ⟨⟨a, ⟨(neg_lt_zero.mpr hT).trans ha.1, ha.2⟩, ha.1.ne', hp⟩,
        ⟨b, ⟨(neg_lt_zero.mpr hT).trans hb.1, hb.2⟩, hb.1.ne', hn⟩⟩
  rcases lt_or_gt_of_ne (div_ne_zero hm_ne hmM) with hq | hq
  · exact ⟨⟨s₂, hs₂, h20, by rw [h0s]; exact mul_pos_of_neg_of_neg hq hneg⟩,
      ⟨s₁, hs₁, h10, by rw [h0s]; exact mul_neg_of_neg_of_pos hq hpos⟩⟩
  · exact ⟨⟨s₁, hs₁, h10, by rw [h0s]; exact mul_pos hq hpos⟩,
      ⟨s₂, hs₂, h20, by rw [h0s]; exact mul_neg_of_pos_of_neg hq hneg⟩⟩

/-- Vanishing of `\overline{H}_{m, M}` at `(0, 0⁺)` when `m * T = π/4` and at `(0, 0⁻)` when
`m * T = -π/4`. -/
theorem reflPieceGreen_zero_at_pi_div_four {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM : m + M ≠ 0) :
    (m * T = Real.pi / 4 → reflPieceGreen T m M 0 0 = 0 ∧
      Tendsto (reflPieceGreen T m M 0) (𝓝[>] 0) (𝓝 0)) ∧
    (m * T = -(Real.pi / 4) →
      Tendsto (reflPieceGreen T m M 0) (𝓝[<] 0) (𝓝 0)) := by
  refine ⟨fun hmT ↦ ?_, fun hmT ↦ ?_⟩
  · have hsin : Real.sin (m * T) ≠ 0 := by rw [hmT, Real.sin_pi_div_four]; positivity
    have hm := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mpr
      ⟨left_ne_zero_of_mul (by rw [hmT]; positivity : m * T ≠ 0), hsin⟩
    have hU : reflGreenUpper T m 0 0 = 0 := by
      rw [reflGreenUpper_def]; simp [hmT, Real.cos_pi_div_four, Real.sin_pi_div_four]
    refine ⟨?_, by simpa [hU] using tendsto_reflPieceGreen_snd_zero_right hT hT1 hm hmM⟩
    rw [reflPieceGreen_of_le_one hT hT1 hm hmM (mem_Icc_zero hT), reflGreen_of_le le_rfl, hU]
    ring
  · have hsin : Real.sin (m * T) ≠ 0 := by
      rw [hmT, Real.sin_neg, Real.sin_pi_div_four]; exact neg_ne_zero.mpr (by positivity)
    have hm := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mpr
      ⟨fun h ↦ by rw [h, zero_mul] at hmT; linarith [Real.pi_pos], hsin⟩
    have hL : reflGreenLower T m 0 0 = 0 := by
      rw [reflGreenLower_def]; simp [hmT, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simpa [hL] using tendsto_reflPieceGreen_snd_zero_left hT hT1 hm hmM

/-- Continuity limit of the positive upper curve at `m = 0`:
`(1 / 2) * m * (-1 + cot (m * T)) → 1 / (2 * T)` as `m → 0` (`m ≠ 0`). -/
theorem tendsto_pos_upper_bound_zero {T : ℝ} (hT : 0 < T) :
    Tendsto (fun m ↦ (1 / 2) * m * (-1 + Real.cot (m * T))) (𝓝[≠] 0) (𝓝 (1 / (2 * T))) := by
  have hslope : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, Real.cos_zero, Real.sin_zero, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
  have hinv : Tendsto (fun u : ℝ ↦ u / Real.sin u) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [inv_div, inv_one] using hslope.inv₀ one_ne_zero
  have hmulT0 : Tendsto (fun m : ℝ ↦ m * T) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.mul_const T).tendsto 0
  have hmulT : Tendsto (fun m : ℝ ↦ m * T) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hmulT0.mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ hm ↦ mul_ne_zero hm hT.ne'⟩
  have hc : Tendsto (fun m : ℝ ↦ Real.cos (m * T)) (𝓝[≠] 0) (𝓝 1) :=
    (show Tendsto (fun m : ℝ ↦ Real.cos (m * T)) (𝓝 0) (𝓝 1) by
      simpa [Function.comp_def] using
        (Real.continuous_cos.comp (continuous_id.mul_const T)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hm0 : Tendsto (fun m : ℝ ↦ (1 / 2 : ℝ) * m) (𝓝[≠] 0) (𝓝 0) :=
    (show Tendsto (fun m : ℝ ↦ (1 / 2 : ℝ) * m) (𝓝 0) (𝓝 0) by
      simpa using (continuous_const_mul (1 / 2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine (by simpa using (((tendsto_const_nhds (x := 1 / (2 * T))).mul
    (hinv.comp hmulT)).mul hc).sub hm0 :
      Tendsto (fun m ↦ (1 / (2 * T)) * ((m * T) / Real.sin (m * T)) * Real.cos (m * T) -
        (1 / 2) * m) (𝓝[≠] 0) (𝓝 (1 / (2 * T)))).congr' ?_
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (neg_lt_zero.mpr (div_pos Real.pi_pos hT)) (div_pos Real.pi_pos hT)))
    self_mem_nhdsWithin] with m hm
  have hsin : Real.sin (m * T) ≠ 0 := by
    rcases lt_or_gt_of_ne hm.2 with hm0 | hm0
    · rw [← neg_ne_zero, ← Real.sin_neg]
      exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hm0, hT])
        (by nlinarith [(lt_div_iff₀ hT).mp (by linarith [hm.1.1] : -m < Real.pi / T)])).ne'
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hm0 hT)
        (by nlinarith [(lt_div_iff₀ hT).mp hm.1.2])).ne'
  rw [Real.cot_eq_cos_div_sin]; field_simp [hT.ne', hsin]; ring

/-- Continuity limit of the negative lower curve at `m = 0`:
`-(1 / 2) * m * (1 + cot (m * T)) → -(1 / (2 * T))` as `m → 0` (`m ≠ 0`). -/
theorem tendsto_neg_lower_bound_zero {T : ℝ} (hT : 0 < T) :
    Tendsto (fun m ↦ -(1 / 2) * m * (1 + Real.cot (m * T))) (𝓝[≠] 0) (𝓝 (-(1 / (2 * T)))) := by
  have hcomp0 : Tendsto (fun m : ℝ ↦ -m) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hcomp : Tendsto (fun m : ℝ ↦ -m) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcomp0.mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ hm ↦ neg_ne_zero.mpr hm⟩
  refine (((tendsto_pos_upper_bound_zero hT).neg).comp hcomp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m _
  simp only [Function.comp_apply, neg_mul, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg]
  ring

/-- Zero-curve characterizations:
`qBarZeroLeft T m M = 0 ↔ M = (1 / 2) * m * (-1 + cot (m * T))` (for `m * T ∈ (-π/4, π/4) \ {0}`),
and `qBarZeroRight T m M = 0 ↔ m * T = π / 4` (for `m * T ∈ (-π/4, π/4] \ {0}`). -/
theorem qBarZero_eq_zero_iff {T m M : ℝ} (hT : 0 < T) (hm : m ≠ 0) (hmM : m + M ≠ 0) :
    (m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) →
      (qBarZeroLeft T m M = 0 ↔ M = (1 / 2) * m * (-1 + Real.cot (m * T)))) ∧
    (m * T ∈ Ioc (-(Real.pi / 4)) (Real.pi / 4) →
      (qBarZeroRight T m M = 0 ↔ m * T = Real.pi / 4)) := by
  refine ⟨fun hmT ↦ ?_, fun hmT ↦ ?_⟩
  · have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp
      (nonEigenvalue_of_mem_Ioo hT hmT hm)).2
    rw [qBarZeroLeft_eq_div hmM hsin, div_eq_zero_iff, sub_eq_zero, or_iff_left hmM, eq_comm]
  · rcases eq_or_lt_of_le hmT.2 with hmEq | hmLt
    · simp [hmEq, qBarZeroRight_def, Real.cos_pi_div_four, Real.sin_pi_div_four]
    · have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp
        (nonEigenvalue_of_mem_Ioo hT ⟨hmT.1, hmLt⟩ hm)).2
      rw [qBarZeroRight_eq_div hmM hsin, div_eq_zero_iff, or_iff_left hmM]
      have hpos := (neg_lt_pos_upper_bound hT ⟨hmT.1, hmLt⟩ hm).1
      exact ⟨fun h ↦ absurd h hpos.ne', fun h ↦ absurd h hmLt.ne⟩

/-! ### 2. Constant-sign region characterizations and counterexamples (L1889–1965) -/

private lemma mem_nhdsWithin_Ioi_compl_finite (v : ℝ) {F : Set ℝ} (hF : F.Finite) :
    {w : ℝ | w ∉ F} ∈ 𝓝[>] v := by
  have hmem : (F \ {v})ᶜ ∈ 𝓝 v := (hF.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
    fun h ↦ h.2 rfl
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_, hmem, fun w hw hF' ↦ hw.1 ⟨hF', hw.2.ne'⟩⟩

private lemma tendsto_reflGreen_snd_right_eq (T m a s : ℝ) :
    Tendsto (reflGreen T m a) (𝓝[>] s) (𝓝 (reflGreen T m a s)) := by
  rcases lt_or_ge s a with hsa | has
  · rw [reflGreen_of_lt hsa]
    exact (((continuous_reflGreenLower T m).comp
      ((continuous_const (y := a)).prodMk continuous_id)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi s))).congr'
      (Eventually.mono (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsa))
        fun _ hy ↦ (reflGreen_of_lt hy).symm)
  · rw [reflGreen_of_le has]
    exact (((continuous_reflGreenUpper T m).comp
      ((continuous_const (y := a)).prodMk continuous_id)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi s))).congr'
      (Eventually.mono self_mem_nhdsWithin fun _ (hy : s < _) ↦
        (reflGreen_of_le (has.trans hy.le)).symm)

private lemma tendsto_reflPieceGreen_T_left {T m M u : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hu : u ∈ Icc (-T) T) :
    Tendsto (fun w ↦ reflPieceGreen T m M (if u = T then w else u) w) (𝓝[<] T)
      (𝓝 (reflPieceGreen T m M u T)) := by
  have hc0 : Continuous (fun w ↦ reflGreenUpper T m 0 w) :=
    (continuous_reflGreenUpper T m).comp₂ continuous_const continuous_id
  by_cases huT : u = T
  · rw [huT]
    have hcd : Continuous (fun w ↦ reflGreenUpper T m w w) :=
      (continuous_reflGreenUpper T m).comp₂ continuous_id continuous_id
    have hc : Continuous (fun w ↦ reflGreenUpper T m w w -
        (M / (m + M)) * reflGreenUpper T m 0 w) :=
      hcd.sub (continuous_const.mul hc0)
    rw [reflPieceGreen_of_le_one hT hT1 hm hmM ⟨by linarith, le_rfl⟩,
      reflGreen_of_le le_rfl, reflGreen_of_le hT.le]
    refine (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))).congr' ?_
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT))
      self_mem_nhdsWithin] with w hw
    simp only [↓reduceIte]
    rw [reflPieceGreen_of_le_one hT hT1 hm hmM ⟨(neg_nonpos.mpr hT.le).trans hw.1.le, hw.2.le⟩,
      reflGreen_of_le le_rfl, reflGreen_of_le hw.1.le]
  · have hcu : Continuous (fun w ↦ reflGreenUpper T m u w) :=
      (continuous_reflGreenUpper T m).comp₂ continuous_const continuous_id
    have hc : Continuous (fun w ↦ reflGreenUpper T m u w -
        (M / (m + M)) * reflGreenUpper T m 0 w) :=
      hcu.sub (continuous_const.mul hc0)
    rw [reflPieceGreen_of_le_one hT hT1 hm hmM hu, reflGreen_of_le hu.2, reflGreen_of_le hT.le]
    refine (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))).congr' ?_
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (max_lt (hu.2.lt_of_ne huT) hT))) self_mem_nhdsWithin] with w hw
    simp only [huT, ↓reduceIte]
    rw [reflPieceGreen_of_le_one hT hT1 hm hmM hu,
      reflGreen_of_le ((le_max_left _ _).trans_lt hw.1).le,
      reflGreen_of_le ((le_max_right _ _).trans_lt hw.1).le]

private lemma reflPieceGreen_mul_le_of_off_breakSet {T m M σ c : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0)
    (hle : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      σ * reflPieceGreen T m M t s ≤ c) :
    ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, σ * reflPieceGreen T m M t s ≤ c := by
  have hfin : ∀ u : ℝ, (reflBreakSetAt T u).Finite := fun u ↦
    ((Set.finite_range (fun k : PieceIndex T ↦ (k.1 : ℝ))).subset
      (fun _ hx ↦ let ⟨k, hk⟩ := mem_reflBreakSet.mp hx; ⟨k, hk.symm⟩)).union
      ((Set.finite_singleton u).union (Set.finite_singleton (-u)))
  have h_right : ∀ u ∈ Icc (-T) T, ∀ v : ℝ, Tendsto (fun s ↦ σ * reflPieceGreen T m M u s)
      (𝓝[>] v) (𝓝 (σ * reflPieceGreen T m M u v)) := fun u hu v ↦ by
    rw [reflPieceGreen_of_le_one hT hT1 hm hmM hu]
    exact (((tendsto_reflGreen_snd_right_eq T m u v).sub
      ((tendsto_const_nhds (x := M / (m + M))).mul
        (tendsto_reflGreen_snd_right_eq T m 0 v))).const_mul σ).congr
      fun s ↦ by rw [reflPieceGreen_of_le_one hT hT1 hm hmM hu]
  have hltT : ∀ u ∈ Icc (-T) T, ∀ v ∈ Ico (-T) T, σ * reflPieceGreen T m M u v ≤ c :=
    fun u hu v hv ↦ le_of_tendsto (h_right u hu v) (by
      filter_upwards
        [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv.2)),
          mem_nhdsWithin_Ioi_compl_finite v (hfin u)] with w hw hwF
      exact hle u hu w ⟨hv.1.trans hw.1.le, hw.2.le⟩ hwF)
  intro u hu v hv
  rcases eq_or_lt_of_le hv.2 with hvT | hvT
  · rw [hvT]
    refine le_of_tendsto ((tendsto_reflPieceGreen_T_left hT hT1 hm hmM hu).const_mul σ) ?_
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT))
      self_mem_nhdsWithin] with w hw
    split_ifs with huT
    · exact hltT w ⟨(neg_nonpos.mpr hT.le).trans hw.1.le, hw.2.le⟩ w
        ⟨(neg_nonpos.mpr hT.le).trans hw.1.le, hw.2⟩
    · exact hltT u hu w ⟨(neg_nonpos.mpr hT.le).trans hw.1.le, hw.2⟩
  · exact hltT u hu v ⟨hv.1, hvT⟩

private lemma neg_mem_reflBreakSetAt_iff {T t s : ℝ} :
    -s ∈ reflBreakSetAt T (-t) ↔ s ∈ reflBreakSetAt T t := by
  simp only [mem_reflBreakSetAt, neg_eq_iff_eq_neg]
  constructor <;> rintro (⟨k, hk⟩ | h | h) <;>
    first | exact Or.inl ⟨pieceIndexNeg T k, by simp; linarith⟩ |
            exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))

private lemma neg_nonEigenvalue {T m : ℝ} (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) :
    ∀ k : ℤ, -m ≠ k * Real.pi / T := fun k heq ↦
  hm (-k) (by rw [Int.cast_neg, neg_mul, neg_div, ← heq, neg_neg])

private lemma mem_reflBreakSetAt_zero_iff {T s : ℝ} (hT1 : T ≤ 1) (hs : s ∈ Ioo (-T) T) :
    s ∈ reflBreakSetAt T 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact mem_reflBreakSetAt.mpr (Or.inr (Or.inl rfl))⟩
  rcases mem_reflBreakSetAt.mp h with ⟨k, rfl⟩ | h | h
  · have : (-1 : ℤ) < k.1 := by exact_mod_cast (by linarith [hs.1, hT1] : (-1 : ℝ) < k.1)
    have : k.1 < (1 : ℤ) := by exact_mod_cast (by linarith [hs.2, hT1] : (k.1 : ℝ) < 1)
    have hk0 : k.1 = 0 := by omega
    simp [hk0]
  · exact h
  · linarith

private lemma qBarZeroLeft_eq_neg_one_of_eq_neg_pi_div_four {T m M : ℝ}
    (hmT : m * T = -(Real.pi / 4)) (hmM : m + M ≠ 0) : qBarZeroLeft T m M = -1 := by
  rw [qBarZeroLeft_def, hmT, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hmM]; ring

/-- Complete characterization of uniform strict positivity of `\overline{H}_{m, M}` on
`[-T, T] × [-T, T]` for `0 < T ≤ 1`:
- `(∃ c > 0, ∀ t s ∈ [-T, T], c ≤ H(t, s))`
- `↔ (∃ c > 0, ∀ t s ∈ [-T, T], s ∉ D_t → c ≤ H(t, s))`
- `↔ (m * T ∈ (-π/4, π/4) ∧ -m < M ∧ M < (1 / 2) * m * (-1 + cot (m * T)))`.
(At `M = (1 / 2) * m * (-1 + cot (m * T))`, `H > 0` holds pointwise while `inf H = 0`; see
`reflPieceGreen_pointwise_pos_iff_of_le_one`.) -/
theorem reflPieceGreen_pos_iff_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    ((∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, c ≤ reflPieceGreen T m M t s) ↔
      (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
        c ≤ reflPieceGreen T m M t s)) ∧
    ((∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
        c ≤ reflPieceGreen T m M t s) ↔
      m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) ∧ -m < M ∧
        M < (1 / 2) * m * (-1 + Real.cot (m * T))) := by
  have ⟨hm_ne, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have h12 : (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
        c ≤ reflPieceGreen T m M t s) ↔
      (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
        c ≤ reflPieceGreen T m M t s) :=
    ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun t ht s hs _ ↦ h t ht s hs⟩, fun ⟨c, hc, h⟩ ↦
      ⟨c, hc, fun t ht s hs ↦ by
        have := reflPieceGreen_mul_le_of_off_breakSet (σ := -1) (c := -c) hT hT1 hm hmM
          (fun u hu v hv hns ↦ by linarith [h u hu v hv hns]) t ht s hs
        linarith⟩⟩
  refine ⟨h12, ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun ⟨hmT, hlow, hupp⟩ ↦ ?_⟩⟩
  · have hmM_pos : 0 < m + M := add_pos_of_reflPieceGreen_pos hT hm
      ((isUnit_det_pieceMatrix_reflGreen_iff_of_le_one hT hT1 hm).mpr hmM)
      fun t ht s hs hns ↦ hc.trans_le (h t ht s hs hns)
    have hmT_Icc : m * T ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) := by
      by_contra hnot
      obtain ⟨_, ⟨s₂, hs₂, hs₂0, hneg⟩⟩ :=
        reflPieceGreen_changes_sign_of_not_mem_Icc hT hT1 hm hmM hnot
      linarith [h 0 (mem_Icc_zero hT) s₂ (Ioo_subset_Icc_self hs₂)
        ((mem_reflBreakSetAt_zero_iff hT1 hs₂).not.mpr hs₂0)]
    have hne_pi : m * T ≠ Real.pi / 4 := fun heq ↦ by
      have hle : c ≤ 0 := ge_of_tendsto ((reflPieceGreen_zero_at_pi_div_four hT hT1 hmM).1 heq).2
        (by filter_upwards [inter_mem self_mem_nhdsWithin
              (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT))] with s hs
            exact h 0 (mem_Icc_zero hT) s ⟨(neg_nonpos.mpr hT.le).trans hs.1.le, hs.2.le⟩
              ((mem_reflBreakSetAt_zero_iff hT1 ⟨(neg_lt_zero.mpr hT).trans hs.1, hs.2⟩).not.mpr
                hs.1.ne'))
      linarith
    have hne_npi : m * T ≠ -(Real.pi / 4) := fun heq ↦ by
      have hle : c ≤ 0 := ge_of_tendsto ((reflPieceGreen_zero_at_pi_div_four hT hT1 hmM).2 heq)
        (by filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds
              (Ioi_mem_nhds (neg_lt_zero.mpr hT))) self_mem_nhdsWithin] with s hs
            exact h 0 (mem_Icc_zero hT) s ⟨hs.1.le, hs.2.le.trans hT.le⟩
              ((mem_reflBreakSetAt_zero_iff hT1 ⟨hs.1, hs.2.trans hT⟩).not.mpr hs.2.ne))
      linarith
    obtain ⟨c', hc', h'⟩ := h12.mpr ⟨c, hc, h⟩
    have hqL : c' ≤ qBarZeroLeft T m M := ge_of_tendsto (tendsto_qBar_zero_left hT hT1 hm hmM) (by
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hT)))
        self_mem_nhdsWithin] with s hs
      rw [qBar_eq_reflPieceGreen_diag hT.le]
      exact h' s ⟨hs.1.le, hs.2.le.trans hT.le⟩ s ⟨hs.1.le, hs.2.le.trans hT.le⟩)
    rw [qBarZeroLeft_eq_div hmM hsin] at hqL
    have hnum : 0 < (1 / 2) * m * (-1 + Real.cot (m * T)) - M := by
      linarith [(lt_div_iff₀ hmM_pos).mp (hc'.trans_le hqL)]
    exact ⟨⟨hmT_Icc.1.lt_of_ne' hne_npi, hmT_Icc.2.lt_of_ne hne_pi⟩, by linarith, by linarith⟩
  · obtain ⟨c, hc, hq⟩ := (qBar_pos_of_le_upper_bound hT hT1 hmT hm_ne hlow hupp.le).2 hupp
    exact ⟨c, hc, fun t ht s hs _ ↦
      (hq s hs).trans (qBar_le_reflPieceGreen_of_le_one hT hT1 hmT hm_ne hmM ht hs)⟩

/-- Pointwise strict positivity of `\overline{H}_{m, M}` on `[-T, T] × [-T, T]` for `0 < T ≤ 1`:
holds up to and including the right endpoint `M ≤ (1 / 2) * m * (-1 + cot (m * T))`. -/
theorem reflPieceGreen_pointwise_pos_iff_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M t s) ↔
      m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) ∧ -m < M ∧
        M ≤ (1 / 2) * m * (-1 + Real.cot (m * T)) := by
  have ⟨hm_ne, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  refine ⟨fun h ↦ ?_, fun ⟨hmT, hlow, hupp⟩ t ht s hs ↦ ?_⟩
  · have hmM_pos : 0 < m + M := add_pos_of_reflPieceGreen_pos hT hm
      ((isUnit_det_pieceMatrix_reflGreen_iff_of_le_one hT hT1 hm).mpr hmM)
      fun t ht s hs _ ↦ h t ht s hs
    have hmT_Icc : m * T ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) := by
      by_contra hnot
      obtain ⟨_, ⟨s₂, hs₂, _, hneg⟩⟩ :=
        reflPieceGreen_changes_sign_of_not_mem_Icc hT hT1 hm hmM hnot
      linarith [h 0 (mem_Icc_zero hT) s₂ (Ioo_subset_Icc_self hs₂)]
    have hne_pi : m * T ≠ Real.pi / 4 := fun heq ↦ by
      linarith [((reflPieceGreen_zero_at_pi_div_four hT hT1 hmM).1 heq).1,
        h 0 (mem_Icc_zero hT) 0 (mem_Icc_zero hT)]
    have hne_npi : m * T ≠ -(Real.pi / 4) := fun heq ↦ by
      have hqL := qBarZeroLeft_eq_neg_one_of_eq_neg_pi_div_four heq hmM
      obtain ⟨s, hs_q, hs_oo⟩ := ((tendsto_qBar_zero_left hT hT1 hm hmM).eventually
        (Iio_mem_nhds (by linarith : qBarZeroLeft T m M < 0))).and
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hT)))
          self_mem_nhdsWithin) |>.exists
      rw [qBar_eq_reflPieceGreen_diag hT.le] at hs_q
      linarith [h s ⟨hs_oo.1.le, hs_oo.2.le.trans hT.le⟩ s
        ⟨hs_oo.1.le, hs_oo.2.le.trans hT.le⟩]
    have hqL_nn : 0 ≤ qBarZeroLeft T m M := ge_of_tendsto (tendsto_qBar_zero_left hT hT1 hm hmM) (by
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hT)))
        self_mem_nhdsWithin] with s hs
      rw [qBar_eq_reflPieceGreen_diag hT.le]
      exact (h s ⟨hs.1.le, hs.2.le.trans hT.le⟩ s ⟨hs.1.le, hs.2.le.trans hT.le⟩).le)
    rw [qBarZeroLeft_eq_div hmM hsin] at hqL_nn
    have hnum : 0 ≤ (1 / 2) * m * (-1 + Real.cot (m * T)) - M := by
      linarith [(div_nonneg_iff.mp hqL_nn).resolve_right (fun ⟨_, hneg⟩ ↦
        absurd hneg (not_le.mpr hmM_pos))]
    exact ⟨⟨hmT_Icc.1.lt_of_ne' hne_npi, hmT_Icc.2.lt_of_ne hne_pi⟩, by linarith, by linarith⟩
  · exact ((qBar_pos_of_le_upper_bound hT hT1 hmT hm_ne hlow hupp).1 s hs).trans_le
      (qBar_le_reflPieceGreen_of_le_one hT hT1 hmT hm_ne hmM ht hs)

/-- Complete characterization of uniform strict negativity of `\overline{H}_{m, M}` on
`[-T, T] × [-T, T]` for `0 < T ≤ 1`:
- `(∃ c < 0, ∀ t s ∈ [-T, T], H(t, s) ≤ c)`
- `↔ (∃ c < 0, ∀ t s ∈ [-T, T], s ≠ t → H(t, s) ≤ c)`
- `↔ (∃ c < 0, ∀ t s ∈ [-T, T], s ∉ D_t → H(t, s) ≤ c)`
- `↔ (m * T ∈ (-π/4, π/4) ∧ -(1 / 2) * m * (1 + cot (m * T)) < M ∧ M < -m)`. -/
theorem reflPieceGreen_neg_iff_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    ((∃ c : ℝ, c < 0 ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, reflPieceGreen T m M t s ≤ c) ↔
      (∃ c : ℝ, c < 0 ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ≠ t →
        reflPieceGreen T m M t s ≤ c)) ∧
    ((∃ c : ℝ, c < 0 ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ≠ t →
        reflPieceGreen T m M t s ≤ c) ↔
      (∃ c : ℝ, c < 0 ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
        reflPieceGreen T m M t s ≤ c)) ∧
    ((∃ c : ℝ, c < 0 ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
        reflPieceGreen T m M t s ≤ c) ↔
      m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) ∧
        -(1 / 2) * m * (1 + Real.cot (m * T)) < M ∧ M < -m) := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hm' := neg_nonEigenvalue hm
  have hmM' : -m + -M ≠ 0 := by intro h; exact hmM (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun t ht s hs _ ↦ h t ht s hs⟩, fun ⟨c, hc, h⟩ ↦
      ⟨c, hc, fun t ht s hs ↦ by
        simpa only [one_mul] using reflPieceGreen_mul_le_of_off_breakSet (σ := 1) (c := c)
          hT hT1 hm hmM (fun u hu v hv hns ↦ by
            simpa only [one_mul] using h u hu v hv fun hvu ↦
              hns (mem_reflBreakSetAt.mpr (Or.inr (Or.inl hvu)))) t ht s hs⟩⟩
  · exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun t ht s hs hns ↦ h t ht s hs
        fun hst ↦ hns (mem_reflBreakSetAt.mpr (Or.inr (Or.inl hst)))⟩,
      fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun t ht s hs _ ↦ by
        simpa only [one_mul] using reflPieceGreen_mul_le_of_off_breakSet (σ := 1) (c := c)
          hT hT1 hm hmM (fun u hu v hv hns ↦ by
            simpa only [one_mul] using h u hu v hv hns) t ht s hs⟩⟩
  · have hsym : (∃ c : ℝ, c < 0 ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
          s ∉ reflBreakSetAt T t → reflPieceGreen T m M t s ≤ c) ↔
        (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
          s ∉ reflBreakSetAt T t → c ≤ reflPieceGreen T (-m) (-M) t s) := by
      refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨-c, neg_pos.mpr hc, fun t ht s hs hns ↦ ?_⟩,
          fun ⟨c, hc, h⟩ ↦ ⟨-c, neg_lt_zero.mpr hc, fun t ht s hs hns ↦ ?_⟩⟩
      · have hmem : -s ∉ reflBreakSetAt T (-t) := neg_mem_reflBreakSetAt_iff.not.mpr hns
        have := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hmem
        rw [reflPieceGreen_neg_param hT.le hmem, neg_neg, neg_neg] at this; linarith
      · have hmem : -s ∉ reflBreakSetAt T (-t) := neg_mem_reflBreakSetAt_iff.not.mpr hns
        have := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hmem
        rw [reflPieceGreen_neg_param hT.le hns]; linarith
    rw [hsym, (reflPieceGreen_pos_iff_of_le_one hT hT1 hm' hmM').2, upper_bound_neg_param hsin]
    constructor <;> rintro ⟨hA, hB, hC⟩
    · exact ⟨⟨by linarith [neg_mul m T ▸ hA.2], by linarith [neg_mul m T ▸ hA.1]⟩,
        by linarith, by linarith⟩
    · exact ⟨neg_mem_Ioo_pi_div_four hA, by linarith, by linarith⟩

/-- Pointwise strict negativity of `\overline{H}_{m, M}` and `\overline{H}_{m, M}(t^+, t)` on
`[-T, T] × [-T, T]` for `0 < T ≤ 1`: includes the left endpoint `m * T = -π/4, 0 < M < -m`
(where `H(0, 0⁻) = 0`), while `M = -(1/2) * m * (1 + cot (m * T))` has
`reflPieceGreenLowerAt T m M 0 = 0`. -/
theorem reflPieceGreen_pointwise_neg_iff_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      reflPieceGreen T m M t s < 0 ∧ reflPieceGreenLowerAt T m M t < 0) ↔
      m * T ∈ Ico (-(Real.pi / 4)) (Real.pi / 4) ∧
        -(1 / 2) * m * (1 + Real.cot (m * T)) < M ∧ M < -m := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hlower_eq : ∀ t ∈ Icc (-T) T, reflPieceGreenLowerAt T m M t =
      reflGreenLower T m t t - (M / (m + M)) * reflGreen T m 0 t := fun t ht ↦ by
    have h1 := reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt (T := T) (M := M) hsin t
    have h2 := reflGreenLower_sub_reflGreenUpper_diag (T := T) hsin t
    have h3 := qBar_eq_of_le_one hT hT1 hm hmM ht
    rw [qBar_def] at h3; linarith
  have hlower_zero : reflPieceGreenLowerAt T m M 0 =
      ((1 / 2) * m * (1 + Real.cot (m * T)) + M) / (m + M) := by
    rw [hlower_eq 0 (mem_Icc_zero hT), reflGreen_of_le le_rfl, reflGreenLower_def,
      reflGreenUpper_def, Real.cot_eq_cos_div_sin]
    simp only [add_zero, abs_zero, sub_zero]; field_simp [hmM, hsin]; ring
  refine ⟨fun h ↦ ?_, fun ⟨hmT, hlow, hupp⟩ t ht s hs ↦ ?_⟩
  · have hmM_neg : m + M < 0 := add_neg_of_reflPieceGreen_neg hT hm
      ((isUnit_det_pieceMatrix_reflGreen_iff_of_le_one hT hT1 hm).mpr hmM)
      fun t ht s hs _ ↦ (h t ht s hs).1
    have hmT_Icc : m * T ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) := by
      by_contra hnot
      obtain ⟨⟨s₁, hs₁, _, hpos⟩, _⟩ :=
        reflPieceGreen_changes_sign_of_not_mem_Icc hT hT1 hm hmM hnot
      linarith [(h 0 (mem_Icc_zero hT) s₁ (Ioo_subset_Icc_self hs₁)).1]
    have hne_pi : m * T ≠ Real.pi / 4 := fun heq ↦ by
      linarith [((reflPieceGreen_zero_at_pi_div_four hT hT1 hmM).1 heq).1,
        (h 0 (mem_Icc_zero hT) 0 (mem_Icc_zero hT)).1]
    have h0 := (h 0 (mem_Icc_zero hT) 0 (mem_Icc_zero hT)).2
    rw [hlower_zero] at h0
    have hnum : 0 < (1 / 2) * m * (1 + Real.cot (m * T)) + M := by
      rcases div_neg_iff.mp h0 with ⟨hnum, _⟩ | ⟨_, hpos⟩
      · exact hnum
      · exact absurd hpos (not_lt.mpr hmM_neg.le)
    exact ⟨⟨hmT_Icc.1, hmT_Icc.2.lt_of_ne hne_pi⟩, by linarith, by linarith⟩
  · rcases eq_or_lt_of_le hmT.1 with heq | hgt
    · have hm'T : m * T = -(Real.pi / 4) := heq.symm
      have hmM_neg : m + M < 0 := by linarith
      have hM_pos : 0 < M := by
        rw [hm'T, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
          Real.sin_pi_div_four] at hlow
        have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
        have hsum0 : 1 + Real.sqrt 2 / 2 / -(Real.sqrt 2 / 2) = 0 := by field_simp; ring
        rw [hsum0, mul_zero] at hlow; exact hlow
      have hG_np : ∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, reflGreen T m u v ≤ 0 :=
        fun u hu v hv ↦ reflGreen_nonpos_of_eq_neg_pi_div_four hT hm'T hu hv
      have hGU0 : reflGreenUpper T m 0 0 = -1 := by
        rw [reflGreenUpper_def]
        simp only [add_zero, abs_zero, sub_zero, hm'T, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; ring
      have hG0_neg : ∀ v ∈ Icc (-T) T, v ≠ 0 → reflGreen T m 0 v < 0 := fun v hv hv0 ↦ by
        refine (hG_np 0 (mem_Icc_zero hT) v hv).lt_of_ne fun h0 ↦ ?_
        rw [reflGreen_eq_zero_iff_off_diag_of_eq_neg_pi_div_four hT hm'T
          (mem_Icc_zero hT) hv hv0, Prod.mk.injEq] at h0
        linarith [h0.1]
      have hcoef : M / (m + M) < 0 := div_neg_of_pos_of_neg hM_pos hmM_neg
      refine ⟨?_, ?_⟩
      · by_cases hs0 : s = 0
        · subst hs0
          rw [reflPieceGreen_of_le_one hT hT1 hm hmM ht, reflGreen_of_le le_rfl, hGU0]
          nlinarith [hG_np t ht 0 (mem_Icc_zero hT)]
        · rw [reflPieceGreen_of_le_one hT hT1 hm hmM ht]
          linarith [hG_np t ht s hs, mul_neg_of_pos_of_neg (neg_pos.mpr hcoef) (hG0_neg s hs hs0)]
      · rw [hlower_eq t ht]
        by_cases ht0 : t = 0
        · subst ht0; rw [reflGreen_of_le le_rfl, hGU0, show reflGreenLower T m 0 0 = 0 from by
            linarith [reflGreenLower_sub_reflGreenUpper_diag (T := T) hsin 0]]
          linarith
        · linarith [reflGreenLower_nonpos_of_eq_neg_pi_div_four hT hm'T ht ht le_rfl,
            mul_neg_of_pos_of_neg (neg_pos.mpr hcoef) (hG0_neg t ht ht0)]
    · have hiff := reflPieceGreen_neg_iff_of_le_one hT hT1 hm hmM
      obtain ⟨c, hc, hle⟩ := (hiff.1.trans (hiff.2.1.trans hiff.2.2)).mpr ⟨⟨hgt, hmT.2⟩, hlow, hupp⟩
      refine ⟨(hle t ht s hs).trans_lt hc, ?_⟩
      by_cases ht0 : t = 0
      · subst ht0; rw [hlower_zero]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)
      · have hT_mem : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
        have hlower_T : reflPieceGreenLowerAt T m M T < 0 := by
          have hc1 : Continuous (fun w ↦ reflGreenLower T m T w -
              (M / (m + M)) * reflGreenUpper T m 0 w) := by
            simp only [reflGreenLower_def, reflGreenUpper_def]; fun_prop
          have hlim : Tendsto (fun w ↦ reflPieceGreen T m M T w) (𝓝[<] T)
              (𝓝 (reflPieceGreenLowerAt T m M T)) := by
            rw [hlower_eq T hT_mem, reflGreen_of_le hT.le]
            refine (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
            filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT))
              self_mem_nhdsWithin] with w hw
            rw [reflPieceGreen_of_le_one hT hT1 hm hmM hT_mem, reflGreen_of_lt hw.2,
              reflGreen_of_le hw.1.le]
          exact (le_of_tendsto hlim (by
            filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT))
              self_mem_nhdsWithin] with w hw
            exact hle T hT_mem w ⟨(neg_nonpos.mpr hT.le).trans hw.1.le, hw.2.le⟩)).trans_lt hc
        have hlower_negT : reflPieceGreenLowerAt T m M (-T) = reflPieceGreenLowerAt T m M T := by
          rw [hlower_eq (-T) ⟨le_rfl, by linarith⟩, hlower_eq T hT_mem]
          have hL_eq : reflGreenLower T m (-T) (-T) = reflGreenLower T m T T := by
            rw [reflGreenLower_def, reflGreenLower_def, show (-T : ℝ) + -T = -(T + T) by ring,
              abs_neg, show T + -T - -T = T by ring, show T + T - T = T by ring]
          rw [hL_eq, reflGreen_period_snd (T := T) (m := m) (t := 0) ⟨neg_lt_zero.mpr hT, hT⟩]
        rcases eq_or_lt_of_le ht.1 with ht_negT | ht_gt
        · rwa [← ht_negT, hlower_negT]
        · rcases eq_or_lt_of_le ht.2 with ht_T | ht_lt
          · rwa [ht_T]
          · have htD : t ∉ reflBreakSet T := fun ⟨k, hk⟩ ↦ by
              have : (-1 : ℤ) < k.1 := by exact_mod_cast (by linarith [ht_gt, hT1] : (-1 : ℝ) < k.1)
              have : k.1 < (1 : ℤ) := by exact_mod_cast (by linarith [ht_lt, hT1] : (k.1 : ℝ) < 1)
              have hk0 : k.1 = 0 := by omega
              apply ht0; simp [hk, hk0]
            exact (le_of_tendsto (tendsto_reflPieceGreen_snd_left hT.le htD) (by
              filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht_gt))
                self_mem_nhdsWithin] with w hw
              exact hle t ht w ⟨hw.1.le, hw.2.le.trans ht.2⟩)).trans_lt hc

/-- Convenience positive-region corollary for `0 < T ≤ 1`. -/
theorem reflPieceGreen_pos_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0)
    (hlow : -m < M) (hupp : M < (1 / 2) * m * (-1 + Real.cot (m * T))) :
    (∀ k : ℤ, m ≠ k * Real.pi / T) ∧ m + M ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, c ≤ reflPieceGreen T m M t s := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  have hmM : m + M ≠ 0 := by linarith
  have hiff := reflPieceGreen_pos_iff_of_le_one hT hT1 hm_ne hmM
  exact ⟨hm_ne, hmM, (hiff.1.trans hiff.2).mpr ⟨hmT, hlow, hupp⟩⟩

/-- Convenience negative-region corollary for `0 < T ≤ 1`. -/
theorem reflPieceGreen_neg_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0)
    (hlow : -(1 / 2) * m * (1 + Real.cot (m * T)) < M) (hupp : M < -m) :
    (∀ k : ℤ, m ≠ k * Real.pi / T) ∧ m + M ≠ 0 ∧
      ∃ c : ℝ, c < 0 ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, reflPieceGreen T m M t s ≤ c := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  have hmM : m + M ≠ 0 := by linarith
  have hiff := reflPieceGreen_neg_iff_of_le_one hT hT1 hm_ne hmM
  exact ⟨hm_ne, hmM, (hiff.1.trans (hiff.2.1.trans hiff.2.2)).mpr ⟨hmT, hlow, hupp⟩⟩

/-- Negative-region boundary sign counterexample:
1. For every `T > 0`, `m ≠ 0` with `m * T ∈ (-π/4, π/4)`, `-(1 / 2) * m * (1 + cot(m * T)) < 0`,
   so no `M > 0` lies on the negated curve `M = -(1 / 2) * m * (1 + cot(m * T))`.
2. At `T = 1, m = π/4, M = -(π/2)` (`M < 0`, `m + M < 0`), `H(0, 0) = 0` yet `H` takes strictly
   positive values on `(-1, 1)^2`; the symmetric negative boundary is instead `m = -π / (4 * T)`
   with `0 < M < -m` (witnessed at `T = 1, m = -π/4, M = π/8`). -/
theorem neg_boundary_curve_sign_discrepancy :
    (∀ {T m : ℝ}, 0 < T → m ≠ 0 → m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) →
      -(1 / 2) * m * (1 + Real.cot (m * T)) < 0) ∧
    (reflPieceGreen 1 (Real.pi / 4) (-(Real.pi / 2)) 0 0 = 0 ∧
      ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ s ∈ Ioo (-1 : ℝ) 1,
        0 < reflPieceGreen 1 (Real.pi / 4) (-(Real.pi / 2)) t s) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      reflPieceGreen 1 (-(Real.pi / 4)) (Real.pi / 8) t s < 0) ∧
    Tendsto (reflPieceGreen 1 (-(Real.pi / 4)) (Real.pi / 8) 0) (𝓝[<] 0) (𝓝 0) := by
  have hsin_pi : Real.sin ((Real.pi / 4) * 1) ≠ 0 := by
    rw [mul_one, Real.sin_pi_div_four]; exact ne_of_gt (by positivity)
  have hsin_npi : Real.sin ((-(Real.pi / 4)) * 1) ≠ 0 := by
    rw [mul_one, Real.sin_neg, Real.sin_pi_div_four]; exact neg_ne_zero.mpr (by positivity)
  have hm_pos : ∀ k : ℤ, (Real.pi / 4 : ℝ) ≠ k * Real.pi / 1 :=
    (nonEigenvalue_iff_ne_zero_and_sin_ne_zero zero_lt_one).mpr ⟨by positivity, hsin_pi⟩
  have hm_neg : ∀ k : ℤ, -(Real.pi / 4 : ℝ) ≠ k * Real.pi / 1 :=
    (nonEigenvalue_iff_ne_zero_and_sin_ne_zero zero_lt_one).mpr
      ⟨by linarith [Real.pi_pos], hsin_npi⟩
  refine ⟨fun {T m} hT hm hmT ↦ ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp
      (nonEigenvalue_of_mem_Ioo hT hmT hm)).2
    have hpos := (neg_lt_pos_upper_bound hT (neg_mem_Ioo_pi_div_four hmT) (neg_ne_zero.mpr hm)).1
    rw [upper_bound_neg_param hsin] at hpos; linarith
  · exact ((reflPieceGreen_zero_at_pi_div_four zero_lt_one le_rfl
      (by linarith [Real.pi_pos] : Real.pi / 4 + -(Real.pi / 2) ≠ 0)).1 (mul_one _)).1
  · have hmM' : -(Real.pi / 4) + Real.pi / 2 ≠ 0 := by linarith [Real.pi_pos]
    have hqL := qBarZeroLeft_eq_neg_one_of_eq_neg_pi_div_four
      (M := Real.pi / 2) (mul_one _) hmM'
    obtain ⟨s, hs_q, hs_oo⟩ := ((tendsto_qBar_zero_left zero_lt_one le_rfl hm_neg hmM').eventually
      (Iio_mem_nhds (by linarith : qBarZeroLeft 1 (-(Real.pi / 4)) (Real.pi / 2) < 0))).and
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
        self_mem_nhdsWithin) |>.exists
    simp only [mem_Ioi, mem_Iio] at hs_oo
    obtain ⟨t, ht_neg, ht_oo⟩ := ((tendsto_reflPieceGreen_fst_left_eq_qBar zero_lt_one.le
      (-(Real.pi / 4)) (Real.pi / 2) s).eventually (Iio_mem_nhds hs_q)).and
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs_oo.1))
        self_mem_nhdsWithin) |>.exists
    simp only [mem_Ioi, mem_Iio] at ht_oo
    have hns : s ∉ reflBreakSetAt 1 t := by
      intro h
      rcases mem_reflBreakSetAt.mp h with ⟨k, hk⟩ | h | h
      · have : (-1 : ℤ) < k.1 := by exact_mod_cast (hk ▸ hs_oo.1 : (-1 : ℝ) < k.1)
        have : k.1 < (0 : ℤ) := by exact_mod_cast (hk ▸ hs_oo.2 : (k.1 : ℝ) < 0)
        omega
      · linarith [ht_oo.2]
      · linarith [ht_oo.1, hs_oo.2]
    refine ⟨-t, ⟨by linarith, by linarith⟩, -s, ⟨by linarith, by linarith⟩, ?_⟩
    have hsym := reflPieceGreen_neg_param (T := 1) (m := -(Real.pi / 4)) (M := Real.pi / 2)
      zero_lt_one.le hns
    simp only [neg_neg] at hsym; linarith
  · have hlow : -(1 / 2) * (-(Real.pi / 4)) * (1 + Real.cot (-(Real.pi / 4) * 1)) <
        Real.pi / 8 := by
      rw [mul_one, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      have : Real.sqrt 2 ≠ 0 := by positivity
      have h1 : 1 + Real.sqrt 2 / 2 / -(Real.sqrt 2 / 2) = 0 := by field_simp; ring
      rw [h1, mul_zero]; positivity
    exact fun t ht s hs ↦ ((reflPieceGreen_pointwise_neg_iff_of_le_one zero_lt_one le_rfl hm_neg
      (by linarith [Real.pi_pos] : -(Real.pi / 4) + Real.pi / 8 ≠ 0)).mpr
      ⟨⟨by rw [mul_one], by rw [mul_one]; linarith [Real.pi_pos]⟩, hlow,
        by linarith [Real.pi_pos]⟩ t ht s hs).1
  · exact (reflPieceGreen_zero_at_pi_div_four zero_lt_one le_rfl
      (by linarith [Real.pi_pos] : -(Real.pi / 4) + Real.pi / 8 ≠ 0)).2 (mul_one _)

end

end Papers.arxiv_2501_11652
