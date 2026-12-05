/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2511_04870.Characterization
public import Papers.arxiv_2511_04870.Quantitative

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Recovery of the Maa--Pearl--Bartoszyński Theorem, Corollary 1, Example 1, and Remark 4 ($l_p$)

Recovery of the classical Maa--Pearl--Bartoszyński characterization for homogeneous,
translation-invariant distances on $\mathbb{R}^k$ (Theorem 1, `\label{thm:maa}`), its monotone
transformation extension (Corollary 1, `\label{thm::corollary_1}`), the $\|\cdot\|_p^p$-distance
characterization (Example 1), and the general $l_p$ Lipschitz Kolmogorov rate (Remark 4).

## Main declarations

- `homogeneous_symm`, `homogeneous_sub_zero`, `homogeneous_smul_zero`, `homogeneous_norm_bounds`,
  `hBallVolume_homogeneous`, `isHLebesgueDiffAt_homogeneous`, `isGenDist_monotoneComp`,
  `isVolumeRegular_monotoneComp`, `isHLebesgueDiffAt_monotoneComp`: geometry, volume scaling,
  regularity, and differentiability for homogeneous distances and monotone compositions.
- `monotone_homogeneous_characterization`: Corollary 1 (`\label{thm::corollary_1}`).
- `maa_pearl_bartoszynski_theorem`: Theorem 1 (`\label{thm:maa}`) from `(R1)` and `(R2)`.
- `piLpLebesgue`, `piLp_dist_rpow_eq_sum`, `isGenDist_piLp_rpow`, `isVolumeRegular_piLp_rpow`,
  `isHLebesgueDiffAt_piLp_rpow`, `lp_power_characterization`, `piLp_lipschitz_kolmogorov_rate`:
  Lebesgue measure on `PiLp q (fun _ : Fin k ↦ ℝ)`, Example 1 (`‖·‖_p^p`), and Remark 4 ($l_p$).

## Source correspondence

- `main.tex` (`arXiv:2511.04870`):
  - Section 1, Theorem 1 (`\label{thm:maa}`, lines 109--126): `maa_pearl_bartoszynski_theorem`
  - Section 2, Corollary 1 (`\label{thm::corollary_1}`, lines 391--418):
    `monotone_homogeneous_characterization`
  - Section 2, Remark 4 (lines 585--595): `piLp_lipschitz_kolmogorov_rate`
  - Section 3, Example 1 (lines 603--605): `piLpLebesgue`, `piLp_dist_rpow_eq_sum`,
    `lp_power_characterization`

## Formalization notes

None.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2511_04870

section HomogeneousDistanceGeometry

section MonotoneCompGeneral

/-- A continuous strictly increasing function `γ` on `[0, ∞)` with `γ 0 = 0` composed with a
continuous nonnegative `(D1)` distance `d` yields a continuous generalized distance function. -/
theorem isGenDist_monotoneComp {E : Type*} [TopologicalSpace E] {d : E → E → ℝ}
    (hc : Continuous (Function.uncurry d)) (hnn : ∀ x y : E, 0 ≤ d x y)
    (hD1 : ∀ x y : E, d x y = 0 ↔ x = y) {γ : ℝ → ℝ} (hγ0 : γ 0 = 0)
    (hγ_cont : ContinuousOn γ (Ici 0)) (hγ_mono : StrictMonoOn γ (Ici 0)) :
    IsGenDist (fun x y ↦ γ (d x y)) ∧ Continuous (Function.uncurry fun x y : E ↦ γ (d x y)) := by
  refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, hγ_cont.comp_continuous hc fun p ↦ hnn p.1 p.2⟩
  · by_cases h0 : d x y = 0
    · dsimp only; rw [h0, hγ0]
    · exact (hγ0 ▸ hγ_mono (le_refl 0) (hnn x y) (lt_of_le_of_ne (hnn x y) (Ne.symm h0))).le
  · refine ⟨fun hxy ↦ ?_, fun hxy ↦ by subst hxy; simp [(hD1 x x).mpr rfl, hγ0]⟩
    by_contra hne
    have hpos : 0 < d x y := lt_of_le_of_ne (hnn x y) (Ne.symm (mt (hD1 x y).mp hne))
    have hlt : 0 < γ (d x y) := hγ0 ▸ hγ_mono (le_refl 0) hpos.le hpos
    linarith

private lemma monotoneComp_hBall_preimage {E : Type*} {d : E → E → ℝ}
    (hnn : ∀ x y : E, 0 ≤ d x y) {γ : ℝ → ℝ} (hγ0 : γ 0 = 0)
    (hγ_cont : ContinuousOn γ (Ici 0)) (hγ_mono : StrictMonoOn γ (Ici 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ t ∈ Ioo 0 δ₀, ∃ r ∈ Ioo 0 (min η 1), γ r = t ∧
      ∀ x : E, hBall (fun u v ↦ γ (d u v)) x t = hBall d x r := by
  let b := min η 1
  have hb_pos : 0 < b := lt_min hη zero_lt_one
  refine ⟨γ b, hγ0 ▸ hγ_mono (le_refl 0) hb_pos.le hb_pos, fun t ht ↦ ?_⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hb_pos.le
    (hγ_cont.mono Icc_subset_Ici_self) ⟨by rw [hγ0]; exact ht.1.le, ht.2.le⟩
  have hr_pos : 0 < r :=
    lt_of_le_of_ne hr_mem.1 fun h0 ↦ by rw [← h0, hγ0] at hr_eq; linarith [ht.1]
  have hr_lt : r < b := lt_of_le_of_ne hr_mem.2 fun hb ↦ by rw [hb] at hr_eq; linarith [ht.2]
  refine ⟨r, ⟨hr_pos, hr_lt⟩, hr_eq, fun x ↦ ?_⟩
  ext y; rw [mem_hBall, mem_hBall, ← hr_eq]; exact hγ_mono.lt_iff_lt (hnn x y) hr_mem.1

end MonotoneCompGeneral

section AlgebraicAndNormBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homogeneous, translation-invariant distance function `(D2)` is symmetric. -/
theorem homogeneous_symm {d : E → E → ℝ}
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y) (x y : E) :
    d x y = d y x := by
  have h := hD2 (-1) x y (x + y)
  have hx : (-1 : ℝ) • x + (x + y) = y := by simp [neg_add_cancel_left]
  have hy : (-1 : ℝ) • y + (x + y) = x := by rw [neg_one_smul, add_comm x y, neg_add_cancel_left]
  rw [hx, hy, abs_neg, abs_one, one_mul] at h; exact h.symm

/-- A homogeneous, translation-invariant distance function `(D2)` satisfies `d x y = d (x - y) 0`.
-/
theorem homogeneous_sub_zero {d : E → E → ℝ}
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y) (x y : E) :
    d x y = d (x - y) 0 := by simpa [sub_eq_add_neg] using (hD2 1 x y (-y)).symm

/-- A homogeneous, translation-invariant distance function `(D2)` satisfies
`d (a • v) 0 = |a| * d v 0`. -/
theorem homogeneous_smul_zero {d : E → E → ℝ}
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y) (a : ℝ) (v : E) :
    d (a • v) 0 = |a| * d v 0 := by simpa using hD2 a v 0 0

/-- On a nontrivial finite-dimensional normed space, a continuous nonnegative distance satisfying
`(D1)` and `(D2)` is uniformly equivalent to the norm `‖·‖`. -/
theorem homogeneous_norm_bounds [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E)
    {d : E → E → ℝ} (hc : Continuous (Function.uncurry d)) (hnn : ∀ x y : E, 0 ≤ d x y)
    (hD1 : ∀ x y : E, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ v : E, m * ‖v‖ ≤ d v 0 ∧ d v 0 ≤ M * ‖v‖ := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let u₀ : E := ‖w‖⁻¹ • w
  have hu₀ : u₀ ∈ Metric.sphere (0 : E) 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hcont : Continuous fun v : E ↦ d v 0 := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨v_min, hv_min_mem, hv_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn ⟨u₀, hu₀⟩ hcont.continuousOn
  obtain ⟨v_max, hv_max_mem, hv_max⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨u₀, hu₀⟩ hcont.continuousOn
  have hv_min_ne : v_min ≠ 0 := fun h0 ↦ by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv_min_mem; norm_num at hv_min_mem
  have hm_pos : 0 < d v_min 0 :=
    lt_of_le_of_ne (hnn v_min 0) (Ne.symm (mt (hD1 v_min 0).mp hv_min_ne))
  refine ⟨d v_min 0, d v_max 0, hm_pos, hv_min hv_max_mem, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [(hD1 0 0).mpr rfl]
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_norm]
  have hdv : d v 0 = ‖v‖ * d u 0 := by
    conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hv_norm]]
    rw [homogeneous_smul_zero hD2, abs_of_nonneg (norm_nonneg v)]
  rw [hdv]
  exact ⟨(mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hv_min hu_mem) (norm_nonneg v)),
    (mul_le_mul_of_nonneg_left (hv_max hu_mem) (norm_nonneg v)).trans_eq (mul_comm _ _)⟩

private lemma homogeneous_ball_subset {d : E → E → ℝ}
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hbounds : ∀ v : E, m * ‖v‖ ≤ d v 0 ∧ d v 0 ≤ M * ‖v‖) (x : E) {r : ℝ} :
    Metric.ball x (r / M) ⊆ hBall d x r ∧ hBall d x r ⊆ Metric.ball x (r / m) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
    rw [mem_hBall, homogeneous_symm hD2, homogeneous_sub_zero hD2]
    calc d (y - x) 0 ≤ M * ‖y - x‖ := (hbounds (y - x)).2
      _ = M * ‖x - y‖ := by rw [norm_sub_rev]
      _ < M * (r / M) := mul_lt_mul_of_pos_left hy hM
      _ = r := mul_div_cancel₀ r hM.ne'
  · rw [mem_hBall, homogeneous_sub_zero hD2] at hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, lt_div_iff₀ hm, mul_comm]
    exact lt_of_le_of_lt (hbounds (x - y)).1 hy

private lemma hBall_homogeneous_translate {d : E → E → ℝ}
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y) (x : E) (r : ℝ) :
    (x + ·) ⁻¹' hBall d x r = hBall d 0 r := by
  ext y; have h1 := hD2 1 0 y x
  simp only [mem_preimage, mem_hBall, one_smul, zero_add, abs_one, one_mul, add_comm y x] at h1 ⊢
  rw [h1]

private lemma hBall_homogeneous_smul {d : E → E → ℝ}
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y) {r : ℝ}
    (hr : 0 < r) : hBall d 0 r = r • hBall d 0 1 := by
  ext y; rw [mem_hBall, mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_hBall]
  have h1 := hD2 r⁻¹ 0 y 0; simp only [smul_zero, add_zero, abs_inv, abs_of_pos hr] at h1
  rw [h1, inv_mul_lt_iff₀ hr, mul_one]

end AlgebraicAndNormBounds

section MeasureAndDifferentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Haar measure and volume scaling of `d`-balls under `(D1)` and `(D2)`. -/
theorem hBallVolume_homogeneous {μ : Measure E} [μ.IsAddHaarMeasure] {d : E → E → ℝ}
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    (x : E) {r : ℝ} (hr : 0 < r) :
    μ (hBall d x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (hBall d 0 1) ∧
      hBallVolume μ d x r = r ^ Module.finrank ℝ E * hBallVolume μ d 0 1 := by
  have hm : μ (hBall d x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (hBall d 0 1) := by
    have htr : μ (hBall d 0 r) = μ (hBall d x r) := by
      rw [← hBall_homogeneous_translate hD2 x r, measure_preimage_add]
    rw [← htr, hBall_homogeneous_smul hD2 hr, Measure.addHaar_smul_of_nonneg μ hr.le]
  exact ⟨hm, by
    rw [hBallVolume_def, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]; rfl⟩

omit [BorelSpace E] in
private lemma hBall_unit_pos_lt_top {μ : Measure E} [μ.IsAddHaarMeasure]
    (hdim : 1 ≤ Module.finrank ℝ E) {d : E → E → ℝ} (hc : Continuous (Function.uncurry d))
    (hnn : ∀ x y : E, 0 ≤ d x y) (hD1 : ∀ x y : E, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y) :
    0 < μ (hBall d 0 1) ∧ μ (hBall d 0 1) < ⊤ := by
  obtain ⟨m, M, hm, hle, hbounds⟩ := homogeneous_norm_bounds hdim hc hnn hD1 hD2
  obtain ⟨hsub1, hsub2⟩ := homogeneous_ball_subset hD2 hm (lt_of_lt_of_le hm hle) hbounds 0 (r := 1)
  exact ⟨lt_of_lt_of_le (Metric.measure_ball_pos μ 0 (div_pos zero_lt_one (lt_of_lt_of_le hm hle)))
      (measure_mono hsub1),
    lt_of_le_of_lt (measure_mono hsub2) Metric.isBounded_ball.measure_lt_top⟩

/-- Any locally integrable function on a finite-dimensional real normed space with Haar measure `μ`
is a.e. `d`-Lebesgue differentiable for every continuous nonnegative `(D1)`--`(D2)` distance `d`. -/
theorem isHLebesgueDiffAt_homogeneous {μ : Measure E} [μ.IsAddHaarMeasure] {d : E → E → ℝ}
    (hc : Continuous (Function.uncurry d)) (hnn : ∀ x y : E, 0 ≤ d x y)
    (hD1 : ∀ x y : E, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    {f : E → ℝ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ d f x := by
  by_cases hdim : 1 ≤ Module.finrank ℝ E
  · obtain ⟨m, M, hm, hle, hbounds⟩ := homogeneous_norm_bounds hdim hc hnn hD1 hD2
    have hM : 0 < M := lt_of_lt_of_le hm hle
    have hω_pos : 0 < (μ (Metric.ball (0 : E) 1)).toReal := ENNReal.toReal_pos
      (Metric.measure_ball_pos μ 0 zero_lt_one).ne' Metric.isBounded_ball.measure_lt_top.ne
    have hball_set (x : E) (s : ℝ) : hBall (fun a b : E ↦ dist a b) x s = Metric.ball x s := by
      ext y; simp [mem_hBall, Metric.mem_ball, dist_comm]
    have hball_vol (x : E) {s : ℝ} (hs : 0 < s) : hBallVolume μ (fun a b ↦ dist a b) x s =
        s ^ Module.finrank ℝ E * (μ (Metric.ball (0 : E) 1)).toReal := by
      rw [hBallVolume_def, hball_set, Measure.addHaar_ball_of_pos μ x hs, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
    filter_upwards [lebesgue_diff_of_doubling_metric (Y := E) (μ := μ) hf] with x hx
    rw [isHLebesgueDiffAt_iff] at hx ⊢
    have hscale : Tendsto (fun r : ℝ ↦ r / m) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by
        simpa [zero_div] using
          ((continuous_id.div_const m).tendsto 0).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with r hr; exact div_pos hr hm⟩
    have hlim := (hx.comp hscale).const_mul ((M / m) ^ Module.finrank ℝ E)
    simp only [Function.comp_def, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦
        div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hBallVolume_nonneg _ _ _ _)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨hsub1, hsub2⟩ := homogeneous_ball_subset hD2 hm hM hbounds x (r := r)
    have hint_m : IntegrableOn (fun y ↦ |f y - f x|) (Metric.ball x (r / m)) μ :=
      ((hf.integrableOn_isCompact (isCompact_closedBall x (r / m))).mono_set
        Metric.ball_subset_closedBall).sub
        (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne) |>.abs
    have hnum_le : ∫ y in hBall d x r, |f y - f x| ∂μ ≤
        ∫ y in hBall (fun a b ↦ dist a b) x (r / m), |f y - f x| ∂μ := by
      rw [hball_set]; exact setIntegral_mono_set hint_m
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (Filter.Eventually.of_forall hsub2)
    have hpos_M : 0 < (μ (Metric.ball x (r / M))).toReal := ENNReal.toReal_pos
      (Metric.measure_ball_pos μ x (div_pos hr hM)).ne' Metric.isBounded_ball.measure_lt_top.ne
    have hden_ge : (μ (Metric.ball x (r / M))).toReal ≤ hBallVolume μ d x r := by
      obtain ⟨_, hunit_fin⟩ := hBall_unit_pos_lt_top (μ := μ) hdim hc hnn hD1 hD2
      have hfin_d : μ (hBall d x r) < ⊤ := by
        rw [(hBallVolume_homogeneous (μ := μ) hD2 x hr).1]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit_fin
      exact ENNReal.toReal_mono hfin_d.ne (measure_mono hsub1)
    have hratio : hBallVolume μ (fun a b ↦ dist a b) x (r / m) /
        (μ (Metric.ball x (r / M))).toReal = (M / m) ^ Module.finrank ℝ E := by
      rw [hball_vol x (div_pos hr hm), Measure.addHaar_ball_of_pos μ x (div_pos hr hM),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (div_pos hr hM).le _),
        mul_div_mul_right _ _ hω_pos.ne', ← div_pow]
      congr 1; field_simp [hm.ne', hM.ne']
    have hvol_m_pos : 0 < hBallVolume μ (fun a b ↦ dist a b) x (r / m) := by
      rw [hball_vol x (div_pos hr hm)]; positivity
    calc (∫ y in hBall d x r, |f y - f x| ∂μ) / hBallVolume μ d x r
        ≤ (∫ y in hBall (fun a b ↦ dist a b) x (r / m), |f y - f x| ∂μ) /
            (μ (Metric.ball x (r / M))).toReal :=
          div_le_div₀ (integral_nonneg fun _ ↦ abs_nonneg _) hnum_le hpos_M hden_ge
      _ = (M / m) ^ Module.finrank ℝ E *
            ((∫ y in hBall (fun a b ↦ dist a b) x (r / m), |f y - f x| ∂μ) /
              hBallVolume μ (fun a b ↦ dist a b) x (r / m)) := by
          rw [← hratio]; field_simp [hpos_M.ne', hvol_m_pos.ne']
  · have hzero : Module.finrank ℝ E = 0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.mp hzero
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [isHLebesgueDiffAt_iff]
    rw [show (fun t : ℝ ↦ (∫ y in hBall d x t, |f y - f x| ∂μ) / hBallVolume μ d x t) = fun _ ↦ 0
      from funext fun t ↦ by
        simp [show (fun y : E ↦ |f y - f x|) = fun _ ↦ 0
          from funext fun y ↦ by simp [Subsingleton.elim y x]]]
    exact tendsto_const_nhds

/-- On a space of dimension `≥ 1` with Haar measure `μ`, any continuous strictly monotone
transformation `γ` (`γ 0 = 0`) of a continuous nonnegative `(D1)`--`(D2)` distance `d` is
volume-regular at `0` with unit asymptotic volume ratio `δ = 1`. -/
theorem isVolumeRegular_monotoneComp {μ : Measure E} [μ.IsAddHaarMeasure]
    (hdim : 1 ≤ Module.finrank ℝ E) {d : E → E → ℝ} (hc : Continuous (Function.uncurry d))
    (hnn : ∀ x y : E, 0 ≤ d x y) (hD1 : ∀ x y : E, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    {γ : ℝ → ℝ} (hγ0 : γ 0 = 0) (hγ_cont : ContinuousOn γ (Ici 0))
    (hγ_mono : StrictMonoOn γ (Ici 0)) :
    IsVolumeRegular μ (fun x y ↦ γ (d x y)) (fun _ _ ↦ 1) 0 := by
  let h : E → E → ℝ := fun x y ↦ γ (d x y)
  obtain ⟨hgd, hcont_h⟩ := isGenDist_monotoneComp hc hnn hD1 hγ0 hγ_cont hγ_mono
  obtain ⟨δ₀, hδ₀, hpre⟩ := monotoneComp_hBall_preimage hnn hγ0 hγ_cont hγ_mono zero_lt_one
  obtain ⟨hunit_pos, hunit_fin⟩ := hBall_unit_pos_lt_top (μ := μ) hdim hc hnn hD1 hD2
  have hω_pos : 0 < hBallVolume μ d 0 1 := ENNReal.toReal_pos hunit_pos.ne' hunit_fin.ne
  rw [isVolumeRegular_iff]
  refine ⟨hgd, δ₀, 1, 1, hδ₀, zero_lt_one, zero_lt_one,
    fun x t _ ↦ ((hcont_h.comp (continuous_const.prodMk continuous_id)).measurable)
      measurableSet_Iio, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨r, hr, _, hball⟩ := hpre t ht
    rw [hball, (hBallVolume_homogeneous (μ := μ) hD2 0 hr.1).1]
    exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr.1 _)).ne' hunit_pos.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit_fin⟩
  · filter_upwards with x
    refine ⟨?_, zero_lt_one, fun t ht ↦ ?_⟩
    · rw [Metric.tendsto_nhds]; intro ε hε
      let η : ℝ := (ε / (2 * hBallVolume μ d 0 1)) ^ (1 / (Module.finrank ℝ E : ℝ))
      have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hε (mul_pos two_pos hω_pos)) _
      obtain ⟨δ₁, hδ₁, hpre₁⟩ := monotoneComp_hBall_preimage hnn hγ0 hγ_cont hγ_mono hη_pos
      filter_upwards [Ioo_mem_nhdsGT hδ₁] with t ht
      obtain ⟨r, hr, _, hball⟩ := hpre₁ t ht
      have hpow_le : r ^ Module.finrank ℝ E ≤ ε / (2 * hBallVolume μ d 0 1) := by
        calc r ^ Module.finrank ℝ E ≤ η ^ Module.finrank ℝ E :=
              pow_le_pow_left₀ hr.1.le (hr.2.le.trans (min_le_left _ _)) _
          _ = η ^ (Module.finrank ℝ E : ℝ) := (Real.rpow_natCast η _).symm
          _ = ε / (2 * hBallVolume μ d 0 1) := by
              have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := by positivity
              dsimp [η]; rw [← Real.rpow_mul (div_pos hε (mul_pos two_pos hω_pos)).le,
                one_div_mul_cancel hdim_ne, Real.rpow_one]
      have hvol_lt : hBallVolume μ h x t < ε := by
        rw [hBallVolume_def, hball, ← hBallVolume_def,
          (hBallVolume_homogeneous (μ := μ) hD2 x hr.1).2]
        calc r ^ Module.finrank ℝ E * hBallVolume μ d 0 1
            ≤ (ε / (2 * hBallVolume μ d 0 1)) * hBallVolume μ d 0 1 :=
              mul_le_mul_of_nonneg_right hpow_le hω_pos.le
          _ = ε / 2 := by field_simp [hω_pos.ne']
          _ < ε := half_lt_self hε
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hBallVolume_nonneg _ _ _ _)]
    · obtain ⟨r, hr, _, hball⟩ := hpre t ht
      have hmx : μ (hBall h x t) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (hBall d 0 1) := by
        rw [hball, (hBallVolume_homogeneous (μ := μ) hD2 x hr.1).1]
      have hm0 : μ (hBall h 0 t) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (hBall d 0 1) := by
        rw [hball, (hBallVolume_homogeneous (μ := μ) hD2 0 hr.1).1]
      have hpos_x : 0 < μ (hBall h x t) := by
        rw [hmx]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr.1 _)).ne' hunit_pos.ne'
      have hfin_x : μ (hBall h x t) < ⊤ := by
        rw [hmx]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit_fin
      have hvol_eq : hBallVolume μ h x t = hBallVolume μ h 0 t := by
        simp [hBallVolume_def, hmx, hm0]
      have hvol_pos : 0 < hBallVolume μ h 0 t := by
        rw [← hvol_eq]; exact ENNReal.toReal_pos hpos_x.ne' hfin_x.ne
      have hrat : volumeRatio μ (fun x y ↦ γ (d x y)) x 0 t = 1 := by
        change volumeRatio μ h x 0 t = 1; rw [volumeRatio_def, hvol_eq, div_self hvol_pos.ne']
      refine ⟨hpos_x, hfin_x, ?_, ?_⟩ <;> rw [hrat] <;> norm_num

/-- A.e. Lebesgue differentiability with respect to `γ ∘ d` follows from a.e. `d`-Lebesgue
differentiability via local monotonicity of `γ`. -/
theorem isHLebesgueDiffAt_monotoneComp {μ : Measure E} [μ.IsAddHaarMeasure] {d : E → E → ℝ}
    (hc : Continuous (Function.uncurry d)) (hnn : ∀ x y : E, 0 ≤ d x y)
    (hD1 : ∀ x y : E, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    {γ : ℝ → ℝ} (hγ0 : γ 0 = 0) (hγ_cont : ContinuousOn γ (Ici 0))
    (hγ_mono : StrictMonoOn γ (Ici 0)) {f : E → ℝ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ (fun x y ↦ γ (d x y)) f x := by
  filter_upwards [isHLebesgueDiffAt_homogeneous (μ := μ) hc hnn hD1 hD2 hf] with x hx
  rw [isHLebesgueDiffAt_iff, Metric.tendsto_nhds] at hx ⊢
  intro ε hε
  obtain ⟨η, hη, hη_bound⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (hx ε hε)
  obtain ⟨δ₀, hδ₀, hpre⟩ := monotoneComp_hBall_preimage hnn hγ0 hγ_cont hγ_mono hη
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
  obtain ⟨r, hr, _, hball⟩ := hpre t ht
  have h1 : (∫ y in hBall (fun x y ↦ γ (d x y)) x t, |f y - f x| ∂μ) /
      hBallVolume μ (fun x y ↦ γ (d x y)) x t =
      (∫ y in hBall d x r, |f y - f x| ∂μ) / hBallVolume μ d x r := by
    simp only [hBallVolume_def]; rw [hball]
  rw [h1]; exact hη_bound ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩

end MeasureAndDifferentiation

end HomogeneousDistanceGeometry

section CorollaryOne

private lemma subsingleton_probDensity_ae_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [Subsingleton E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {f g : E → ℝ} (hf : IsProbDensity μ f) (hg : IsProbDensity μ g) :
    f =ᵐ[μ] g := by
  have huniv_pos : 0 < μ (Set.univ : Set E) := isOpen_univ.measure_pos μ ⟨0, mem_univ 0⟩
  have huniv_fin : μ (Set.univ : Set E) < ⊤ := by
    rw [show (Set.univ : Set E) = {(0 : E)} by ext x; simp [Subsingleton.elim x 0]]
    exact isCompact_singleton.measure_lt_top
  have huniv_real_pos : 0 < (μ (Set.univ : Set E)).toReal :=
    ENNReal.toReal_pos huniv_pos.ne' huniv_fin.ne
  have hconst (u : E → ℝ) : ∫ x, u x ∂μ = (μ (Set.univ : Set E)).toReal * u 0 := by
    conv_lhs => rw [show u = fun _ ↦ u 0 from funext fun x ↦ by rw [Subsingleton.elim x 0]]
    rw [integral_const, Measure.real, smul_eq_mul]
  have hfg0 : f 0 = g 0 := mul_left_cancel₀ huniv_real_pos.ne'
    (by rw [← hconst f, ← hconst g, hf.2.2.2, hg.2.2.2])
  exact Filter.Eventually.of_forall fun x ↦ by rw [Subsingleton.elim x 0, hfg0]

private theorem monotone_homogeneous_characterization_haar {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → E} {f g : E → ℝ}
    (hX₁ : HasDensityLaw P μ X₁ f) (hX₂ : HasDensityLaw P μ X₂ f) (hX₃ : HasDensityLaw P μ X₃ f)
    (hY₁ : HasDensityLaw P μ Y₁ g) (hY₂ : HasDensityLaw P μ Y₂ g) (hY₃ : HasDensityLaw P μ Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun y ↦ g y ^ 2) μ)
    {d : E → E → ℝ} (hc : Continuous (Function.uncurry d)) (hnn : ∀ x y : E, 0 ≤ d x y)
    (hD1 : ∀ x y : E, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    {γ : ℝ → ℝ} (hγ0 : γ 0 = 0) (hγ_cont : ContinuousOn γ (Ici 0))
    (hγ_mono : StrictMonoOn γ (Ici 0))
    (hf_osc : HasUnifBoundedCenteredOsc μ (fun x y ↦ γ (d x y)) f)
    (hg_osc : HasUnifBoundedCenteredOsc μ (fun x y ↦ γ (d x y)) g) :
    f =ᵐ[μ] g ↔
      (IdentDistrib (fun u ↦ γ (d (X₁ u) (X₂ u))) (fun u ↦ γ (d (Y₁ u) (Y₂ u))) P P ∧
        IdentDistrib (fun u ↦ γ (d (Y₁ u) (Y₂ u))) (fun u ↦ γ (d (X₃ u) (Y₃ u))) P P) := by
  have hh_meas : Measurable (Function.uncurry fun x y : E ↦ γ (d x y)) :=
    (isGenDist_monotoneComp hc hnn hD1 hγ0 hγ_cont hγ_mono).2.measurable
  by_cases hdim : 1 ≤ Module.finrank ℝ E
  · have hreg := isVolumeRegular_monotoneComp (μ := μ) hdim hc hnn hD1 hD2 hγ0 hγ_cont hγ_mono
    have hf_diff := isHLebesgueDiffAt_monotoneComp (μ := μ) hc hnn hD1 hD2 hγ0 hγ_cont hγ_mono
      hX₁.1.2.2.1.locallyIntegrable
    have hg_diff := isHLebesgueDiffAt_monotoneComp (μ := μ) hc hnn hD1 hD2 hγ0 hγ_cont hγ_mono
      hY₁.1.2.2.1.locallyIntegrable
    exact main_characterization hh_meas hreg hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3
      hf_diff hg_diff hf_osc hg_osc (by simpa using hX₁.1.2.2.1) (by simpa using hY₁.1.2.2.1)
      (by simpa using hf2) (by simpa using hg2)
  · have hzero : Module.finrank ℝ E = 0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.mp hzero
    exact ⟨dist_identDistrib_of_ae_eq hh_meas hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3,
      fun _ ↦ subsingleton_probDensity_ae_eq hX₁.1 hY₁.1⟩

/-- **Corollary 1** (`\label{thm::corollary_1}`): Extension of the Maa--Pearl--Bartoszyński
characterization to continuous strictly monotone transformations `h(x, y) := γ(d(x, y))` of any
continuous nonnegative homogeneous translation-invariant distance `d` on `EuclideanSpace ℝ (Fin k)`
for densities `f, g ∈ L²(volume)` with uniformly bounded centered oscillations with respect to `h`.
-/
theorem monotone_homogeneous_characterization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : ℕ) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → EuclideanSpace ℝ (Fin k)}
    {f g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX₁ : HasDensityLaw P volume X₁ f) (hX₂ : HasDensityLaw P volume X₂ f)
    (hX₃ : HasDensityLaw P volume X₃ f) (hY₁ : HasDensityLaw P volume Y₁ g)
    (hY₂ : HasDensityLaw P volume Y₂ g) (hY₃ : HasDensityLaw P volume Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf2 : Integrable (fun x ↦ f x ^ 2) volume) (hg2 : Integrable (fun y ↦ g y ^ 2) volume)
    {d : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hc : Continuous (Function.uncurry d)) (hnn : ∀ x y, 0 ≤ d x y)
    (hD1 : ∀ x y, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : EuclideanSpace ℝ (Fin k)), d (a • x + b) (a • y + b) = |a| * d x y)
    {γ : ℝ → ℝ} (hγ0 : γ 0 = 0) (hγ_cont : ContinuousOn γ (Ici 0))
    (hγ_mono : StrictMonoOn γ (Ici 0))
    (hf_osc : HasUnifBoundedCenteredOsc volume (fun x y ↦ γ (d x y)) f)
    (hg_osc : HasUnifBoundedCenteredOsc volume (fun x y ↦ γ (d x y)) g) :
    f =ᵐ[volume] g ↔
      (IdentDistrib (fun u ↦ γ (d (X₁ u) (X₂ u))) (fun u ↦ γ (d (Y₁ u) (Y₂ u))) P P ∧
        IdentDistrib (fun u ↦ γ (d (Y₁ u) (Y₂ u))) (fun u ↦ γ (d (X₃ u) (Y₃ u))) P P) :=
  monotone_homogeneous_characterization_haar hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3 hf2 hg2
    hc hnn hD1 hD2 hγ0 hγ_cont hγ_mono hf_osc hg_osc

end CorollaryOne

section L2Helpers

private lemma l2_norm_sq_eq {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ}
    (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
    dsimp only; rw [Real.inner_apply, hx, ← sq])

private lemma cauchy_schwarz_l2 {E : Type*} [MeasurableSpace E] {μ : Measure E} {u v : E → ℝ}
    (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ) :
    Integrable (fun x ↦ u x * v x) μ ∧
      |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have hu_mem : MemLp u 2 μ := (memLp_two_iff_integrable_sq hu_meas).mpr hu2
  have hv_mem : MemLp v 2 μ := (memLp_two_iff_integrable_sq hv_meas).mpr hv2
  let U : Lp ℝ 2 μ := hu_mem.toLp u
  let V : Lp ℝ 2 μ := hv_mem.toLp v
  have huv_eq : (fun x ↦ ⟪U x, V x⟫_ℝ) =ᵐ[μ] fun x ↦ u x * v x :=
    (hu_mem.coeFn_toLp.and hv_mem.coeFn_toLp).mono fun x ⟨hx, hy⟩ ↦ by
      dsimp only [U, V]; rw [Real.inner_apply, hx, hy, mul_comm]
  refine ⟨(L2.integrable_inner U V).congr huv_eq, ?_⟩
  have hcs := abs_real_inner_le_norm U V
  rw [L2.inner_def, integral_congr_ae huv_eq, ← Real.sqrt_sq (norm_nonneg U), l2_norm_sq_eq hu_mem,
    ← Real.sqrt_sq (norm_nonneg V), l2_norm_sq_eq hv_mem] at hcs
  exact hcs

end L2Helpers

section TheoremOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def crossConv (μ : Measure E) (p q : E → ℝ) (y : E) : ℝ :=
  ∫ x, q (x + y) * p x ∂μ

private lemma prob_d_lt_eq_integral_crossConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure E} [μ.IsAddHaarMeasure] {d : E → E → ℝ} (hc : Continuous (Function.uncurry d))
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    {X Y : Ω → E} (hXY : IndepFun X Y P) {p q : E → ℝ}
    (hX : HasDensityLaw P μ X p) (hY : HasDensityLaw P μ Y q) (r : ℝ) :
    IntegrableOn (crossConv μ p q) (hBall d 0 r) μ ∧
      (P {ω | d (X ω) (Y ω) < r}).toReal = ∫ y in hBall d 0 r, crossConv μ p q y ∂μ := by
  have hd_meas : Measurable (Function.uncurry d) := hc.measurable
  have hball_meas : MeasurableSet (hBall d 0 r) :=
    (hd_meas.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
  let F : E → E → ℝ := fun x y ↦
    ((Set.univ : Set E) ×ˢ hBall d 0 r).indicator
      (fun z : E × E ↦ q (z.1 + z.2) * p z.1) (x, y)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    (((hY.1.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_add μ μ)).mul
      (hX.1.1.comp_fst (μ := μ)))).indicator (MeasurableSet.univ.prod hball_meas)
  have hF_eq (x : E) : F x = (hBall d 0 r).indicator (fun y ↦ p x * q (x + y)) := by
    ext y; by_cases hy : y ∈ hBall d 0 r <;> simp [F, hy, mul_comm]
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine (integrable_prod_iff hF_meas).mpr ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · change Integrable (F x) μ; rw [hF_eq x, integrable_indicator_iff hball_meas]
      exact ((hY.1.2.2.1.comp_add_left x).const_mul (p x)).integrableOn
    · refine hX.1.2.2.1.mono' (hF_meas.norm.integral_prod_right') ?_
      filter_upwards with x
      change ‖∫ y, ‖F x y‖ ∂μ‖ ≤ p x
      have hle : ∫ y in hBall d 0 r, q (x + y) ∂μ ≤ 1 :=
        (setIntegral_le_integral (hY.1.2.2.1.comp_add_left x)
          (Filter.Eventually.of_forall fun _ ↦ hY.1.2.1 _) (s := hBall d 0 r)).trans_eq
          (by rw [integral_add_left_eq_self q x, hY.1.2.2.2])
      have hnorm : (fun y ↦ ‖F x y‖) = (hBall d 0 r).indicator (fun y ↦ p x * q (x + y)) := by
        ext y; by_cases hy : y ∈ hBall d 0 r
        · simp [F, hy, Real.norm_eq_abs, abs_of_nonneg (hX.1.2.1 x),
            abs_of_nonneg (hY.1.2.1 (x + y)), mul_comm]
        · simp [F, hy]
      rw [hnorm, integral_indicator hball_meas, integral_const_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hX.1.2.1 x) (integral_nonneg fun _ ↦ hY.1.2.1 _))]
      exact (mul_le_mul_of_nonneg_left hle (hX.1.2.1 x)).trans_eq (mul_one _)
  have hrhs_ind : (fun y ↦ ∫ x, F x y ∂μ) = (hBall d 0 r).indicator (crossConv μ p q) := by
    ext y; by_cases hy : y ∈ hBall d 0 r
    · rw [show (fun x ↦ F x y) = fun x ↦ q (x + y) * p x from funext fun x ↦ by simp [F, hy],
        Set.indicator_of_mem hy, crossConv]
    · rw [show (fun x ↦ F x y) = fun _ ↦ 0 from funext fun x ↦ by simp [F, hy],
        Set.indicator_of_notMem hy, integral_zero]
  have hcross_int : IntegrableOn (crossConv μ p q) (hBall d 0 r) μ := by
    rw [← integrable_indicator_iff hball_meas, ← hrhs_ind]; exact hF_int.integral_prod_right
  have hlhs : ∫ x, ∫ y, F x y ∂μ ∂μ = ∫ x, p x * ∫ z in hBall d x r, q z ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hF_eq x, integral_indicator hball_meas, integral_const_mul]
    congr 1
    have hball_eq : (hBall d 0 r).indicator (fun y ↦ q (x + y)) =
        fun y ↦ (hBall d x r).indicator q (x + y) := by
      ext y
      have hiff : x + y ∈ hBall d x r ↔ y ∈ hBall d 0 r := by
        rw [← hBall_homogeneous_translate hD2 x r, mem_preimage]
      by_cases hy : y ∈ hBall d 0 r
      · simp [hy, hiff.mpr hy]
      · simp [hy, mt hiff.mp hy]
    rw [← integral_indicator hball_meas, hball_eq, integral_add_left_eq_self]
    exact integral_indicator
      ((hd_meas.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio)
  have hpq_int : Integrable (fun x ↦ p x * ∫ z in hBall d x r, q z ∂μ) μ := by
    refine hX.1.2.2.1.mono' (aestronglyMeasurable_mul_ballIntegral hd_meas hX.1.1 hY.1.1 r) ?_
    filter_upwards with x
    have hle : ∫ z in hBall d x r, q z ∂μ ≤ 1 := by
      have h1 := setIntegral_le_integral hY.1.2.2.1 (Filter.Eventually.of_forall hY.1.2.1)
        (s := hBall d x r)
      rwa [hY.1.2.2.2] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hX.1.2.1 x)
      (integral_nonneg fun z ↦ hY.1.2.1 z))]
    exact (mul_le_mul_of_nonneg_left hle (hX.1.2.1 x)).trans_eq (mul_one _)
  have hprob := prob_h_lt_eq_integral hd_meas hXY hX hY r
    (Filter.Eventually.of_forall fun _ ↦ hY.1.2.2.1.integrableOn) hpq_int
  refine ⟨hcross_int, hprob.trans (hlhs.symm.trans ((integral_integral_swap hF_int).trans ?_))⟩
  rw [hrhs_ind, integral_indicator hball_meas]

private lemma tendsto_l2_translate_zero {μ : Measure E} [μ.IsAddHaarMeasure] {p : E → ℝ}
    (hp_meas : AEStronglyMeasurable p μ) (hp2 : Integrable (fun x ↦ p x ^ 2) μ) :
    Tendsto (fun y : E ↦ ∫ x, (p (x + y) - p x) ^ 2 ∂μ) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hp_mem : MemLp p (ENNReal.ofReal 2) μ := by
    rw [show (ENNReal.ofReal (2 : ℝ) : ℝ≥0∞) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hp_meas).mpr hp2
  have hε16 : 0 < ε / 16 := by positivity
  obtain ⟨φ, hφ_supp, hφ_int_le, hφ_cont, hφ_mem⟩ :=
    hp_mem.exists_hasCompactSupport_integral_rpow_sub_le two_pos hε16
  have hp_mem2 : MemLp p 2 μ := by
    simpa [show (ENNReal.ofReal (2 : ℝ) : ℝ≥0∞) = 2 by norm_num] using hp_mem
  have hφ_mem2 : MemLp φ 2 μ := by
    simpa [show (ENNReal.ofReal (2 : ℝ) : ℝ≥0∞) = 2 by norm_num] using hφ_mem
  let U : Lp ℝ 2 μ := hp_mem2.toLp p
  let Φ : Lp ℝ 2 μ := hφ_mem2.toLp φ
  have hUΦ_le : ‖U - Φ‖ ≤ Real.sqrt ε / 4 := by
    have hsq : ‖U - Φ‖ ^ 2 ≤ (Real.sqrt ε / 4) ^ 2 := by
      rw [show U - Φ = (hp_mem2.sub hφ_mem2).toLp (p - φ) from
          (MemLp.toLp_sub hp_mem2 hφ_mem2).symm,
        l2_norm_sq_eq (hp_mem2.sub hφ_mem2)]
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at hφ_int_le
      calc ∫ x, (p - φ) x ^ 2 ∂μ ≤ ε / 16 := hφ_int_le
        _ = (Real.sqrt ε / 4) ^ 2 := by rw [div_pow, Real.sq_sqrt hε.le]; norm_num
    nlinarith [norm_nonneg (U - Φ), Real.sqrt_nonneg ε]
  obtain ⟨R, _, hR_sub⟩ := (IsCompact.isBounded hφ_supp).subset_closedBall_lt 0 (0 : E)
  have hφ_zero (x : E) (hx : R < ‖x‖) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have := hR_sub hmem; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
  let K : Set E := Metric.closedBall (0 : E) (R + 1)
  let volK : ℝ := (μ K).toReal
  have hvolK_nn : 0 ≤ volK := ENNReal.toReal_nonneg
  let η : ℝ := Real.sqrt (ε / (16 * (volK + 1)))
  have huc := (isCompact_closedBall (0 : E) (R + 2)).uniformContinuousOn_of_continuous
    hφ_cont.continuousOn
  obtain ⟨δ₀, hδ₀, huc_bound⟩ :=
    Metric.uniformContinuousOn_iff.mp huc η (Real.sqrt_pos.mpr (by positivity))
  refine Metric.mem_nhds_iff.mpr ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hy_lt_δ₀ : ‖y‖ < δ₀ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_le_one : ‖y‖ ≤ 1 := (lt_of_lt_of_le hy (min_le_right _ _)).le
  have hmp := measurePreserving_add_right μ y
  let U_y : Lp ℝ 2 μ := (hp_mem2.comp_measurePreserving hmp).toLp (p ∘ fun x ↦ x + y)
  let Φ_y : Lp ℝ 2 μ := (hφ_mem2.comp_measurePreserving hmp).toLp (φ ∘ fun x ↦ x + y)
  have htrans : ‖U_y - Φ_y‖ = ‖U - Φ‖ := by
    simp only [Lp.norm_def]; congr 1
    have h1 : (⇑(U_y - Φ_y) : E → ℝ) =ᵐ[μ] fun x ↦ (p - φ) (x + y) :=
      (Lp.coeFn_sub U_y Φ_y).trans (((hp_mem2.comp_measurePreserving hmp).coeFn_toLp.and
        (hφ_mem2.comp_measurePreserving hmp).coeFn_toLp).mono fun x ⟨hx, hy'⟩ ↦ by
        dsimp only [Pi.sub_apply, U_y, Φ_y]
        rw [hx, hy']
        rfl)
    have h2 : (⇑(U - Φ) : E → ℝ) =ᵐ[μ] (p - φ) :=
      (Lp.coeFn_sub U Φ).trans ((hp_mem2.coeFn_toLp.and hφ_mem2.coeFn_toLp).mono
        fun x ⟨hx, hy'⟩ ↦ by
          dsimp only [Pi.sub_apply, U, Φ]
          rw [hx, hy'])
    rw [eLpNorm_congr_ae h1, eLpNorm_congr_ae h2]
    exact eLpNorm_comp_measurePreserving (hp_mem2.sub hφ_mem2).aestronglyMeasurable hmp
  have hφ_diff_bound (x : E) : (φ (x + y) - φ x) ^ 2 ≤ K.indicator (fun _ ↦ η ^ 2) x := by
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      rw [Metric.mem_closedBall, dist_zero_right] at hxK
      have hφ_lt := huc_bound (x + y)
        (by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_add_le x y).trans (by linarith))
        x (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
        (by simpa [dist_eq_norm] using hy_lt_δ₀)
      rw [Real.dist_eq] at hφ_lt
      calc (φ (x + y) - φ x) ^ 2 = |φ (x + y) - φ x| ^ 2 := (sq_abs _).symm
        _ ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hφ_lt.le 2
    · rw [Set.indicator_of_notMem hxK]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK
      have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_sub_le (x + y) y
      rw [hφ_zero x (by linarith), hφ_zero (x + y) (by linarith), sub_self, sq, zero_mul]
  have hind_int : Integrable (K.indicator (fun _ ↦ η ^ 2)) μ :=
    (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hΦ_diff_le : ‖Φ_y - Φ‖ ≤ Real.sqrt ε / 4 := by
    have hmem_diff := (hφ_mem2.comp_measurePreserving hmp).sub hφ_mem2
    have hsub_Φ : Φ_y - Φ = hmem_diff.toLp ((φ ∘ fun x ↦ x + y) - φ) :=
      (MemLp.toLp_sub (hφ_mem2.comp_measurePreserving hmp) hφ_mem2).symm
    have hsq_eq : ‖Φ_y - Φ‖ ^ 2 = ∫ x, (φ (x + y) - φ x) ^ 2 ∂μ := by
      rw [hsub_Φ, l2_norm_sq_eq hmem_diff]
      rfl
    have hvk1 : volK + 1 ≠ 0 := by positivity
    have hsq_le : ‖Φ_y - Φ‖ ^ 2 ≤ (Real.sqrt ε / 4) ^ 2 := by
      rw [hsq_eq]
      calc ∫ x, (φ (x + y) - φ x) ^ 2 ∂μ ≤ ∫ x, K.indicator (fun _ ↦ η ^ 2) x ∂μ :=
            integral_mono hmem_diff.integrable_sq hind_int hφ_diff_bound
        _ = η ^ 2 * volK := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real,
              smul_eq_mul, mul_comm]
        _ = (ε / 16) * (volK / (volK + 1)) := by
            rw [show η ^ 2 = ε / (16 * (volK + 1)) from Real.sq_sqrt (by positivity)]; field_simp
        _ ≤ (ε / 16) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            (by positivity)
        _ = (Real.sqrt ε / 4) ^ 2 := by rw [mul_one, div_pow, Real.sq_sqrt hε.le]; norm_num
    nlinarith [norm_nonneg (Φ_y - Φ), Real.sqrt_nonneg ε]
  have htri : ‖U_y - U‖ ≤ 3 / 4 * Real.sqrt ε := by
    calc ‖U_y - U‖ ≤ ‖U_y - Φ_y‖ + ‖Φ_y - Φ‖ + ‖Φ - U‖ := by
          have := norm_add_le (U_y - Φ_y) (Φ_y - Φ)
          have := norm_add_le (U_y - Φ_y + (Φ_y - Φ)) (Φ - U)
          simpa [sub_add_sub_cancel] using this.trans (by gcongr)
      _ = ‖U - Φ‖ + ‖Φ_y - Φ‖ + ‖U - Φ‖ := by rw [htrans, norm_sub_rev Φ U]
      _ ≤ Real.sqrt ε / 4 + Real.sqrt ε / 4 + Real.sqrt ε / 4 := by gcongr
      _ = 3 / 4 * Real.sqrt ε := by ring
  have hsq_lt : ∫ x, (p (x + y) - p x) ^ 2 ∂μ < ε := by
    have hmem_p := (hp_mem2.comp_measurePreserving hmp).sub hp_mem2
    have hsub_U : U_y - U = hmem_p.toLp ((p ∘ fun x ↦ x + y) - p) :=
      (MemLp.toLp_sub (hp_mem2.comp_measurePreserving hmp) hp_mem2).symm
    have hsq_eq : ∫ x, (p (x + y) - p x) ^ 2 ∂μ = ‖U_y - U‖ ^ 2 := by
      rw [hsub_U, l2_norm_sq_eq hmem_p]
      rfl
    rw [hsq_eq]
    calc ‖U_y - U‖ ^ 2 ≤ (3 / 4 * Real.sqrt ε) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = 9 / 16 * ε := by rw [mul_pow, Real.sq_sqrt hε.le]; norm_num
      _ < ε := by linarith
  change dist (∫ x, (p (x + y) - p x) ^ 2 ∂μ) 0 < ε
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma continuousAt_crossConv_self_zero {μ : Measure E} [μ.IsAddHaarMeasure] {p : E → ℝ}
    (hp_meas : AEStronglyMeasurable p μ) (hp2 : Integrable (fun x ↦ p x ^ 2) μ) :
    Tendsto (crossConv μ p p) (𝓝 0) (𝓝 (∫ x, p x ^ 2 ∂μ)) := by
  let M : ℝ := Real.sqrt (∫ x, p x ^ 2 ∂μ)
  have hlim_bound : Tendsto (fun y : E ↦ M * Real.sqrt (∫ x, (p (x + y) - p x) ^ 2 ∂μ))
      (𝓝 0) (𝓝 0) := by
    simpa [M] using ((tendsto_l2_translate_zero (μ := μ) hp_meas hp2).sqrt).const_mul M
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_bound
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun y ↦ ?_)
  let ps : E → ℝ := fun x ↦ p (x + y)
  have hps_meas : AEStronglyMeasurable ps μ :=
    hp_meas.comp_quasiMeasurePreserving (measurePreserving_add_right μ y).quasiMeasurePreserving
  have hps2 := hp2.comp_add_right y
  have hdiff_meas : AEStronglyMeasurable (fun x ↦ p (x + y) - p x) μ := hps_meas.sub hp_meas
  have hdiff2 : Integrable (fun x ↦ (p (x + y) - p x) ^ 2) μ := by
    have hp_mem : MemLp p 2 μ := (memLp_two_iff_integrable_sq hp_meas).mpr hp2
    exact ((hp_mem.comp_measurePreserving
      (measurePreserving_add_right μ y)).sub hp_mem).integrable_sq
  have hpy_p := (cauchy_schwarz_l2 hps_meas hp_meas hps2 hp2).1
  have hpp : Integrable (fun x ↦ p x * p x) μ :=
    hp2.congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hsub : crossConv μ p p y - ∫ x, p x ^ 2 ∂μ = ∫ x, (p (x + y) - p x) * p x ∂μ := by
    rw [crossConv, show (fun x ↦ p x ^ 2) = fun x ↦ p x * p x by ext x; ring,
      ← integral_sub hpy_p hpp]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [Real.norm_eq_abs, hsub, mul_comm M]
  exact (cauchy_schwarz_l2 hdiff_meas hp_meas hdiff2 hp2).2

private lemma tendsto_ballAvg_of_lebesguePoint {μ : Measure E} [μ.IsAddHaarMeasure]
    (hdim : 1 ≤ Module.finrank ℝ E) {d : E → E → ℝ} (hc : Continuous (Function.uncurry d))
    (hnn : ∀ x y : E, 0 ≤ d x y) (hD1 : ∀ x y : E, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    {u : E → ℝ} (hu_int : ∀ r : ℝ, 0 < r → IntegrableOn u (hBall d 0 r) μ)
    (hu_leb : Tendsto (fun r ↦ (∫ y in hBall d 0 r, |u y - u 0| ∂μ) / hBallVolume μ d 0 r)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ (∫ y in hBall d 0 r, u y ∂μ) / hBallVolume μ d 0 r) (𝓝[>] 0) (𝓝 (u 0)) := by
  obtain ⟨hunit_pos, hunit_fin⟩ := hBall_unit_pos_lt_top (μ := μ) hdim hc hnn hD1 hD2
  have hω_pos : 0 < hBallVolume μ d 0 1 := ENNReal.toReal_pos hunit_pos.ne' hunit_fin.ne
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu_leb (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hball_fin : μ (hBall d 0 r) < ⊤ := by
    rw [(hBallVolume_homogeneous (μ := μ) hD2 0 hr).1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit_fin
  have hΦ_pos : 0 < hBallVolume μ d 0 r := by
    rw [(hBallVolume_homogeneous (μ := μ) hD2 0 hr).2]; exact mul_pos (pow_pos hr _) hω_pos
  have hsub : (∫ y in hBall d 0 r, u y ∂μ) / hBallVolume μ d 0 r - u 0 =
      (∫ y in hBall d 0 r, (u y - u 0) ∂μ) / hBallVolume μ d 0 r := by
    rw [integral_sub (hu_int r hr) (integrableOn_const hball_fin.ne),
      setIntegral_const, Measure.real, smul_eq_mul, mul_comm, ← hBallVolume_def]
    field_simp [hΦ_pos.ne']
  rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hΦ_pos]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hΦ_pos.le

private lemma tendsto_ballAvg_crossConv_self {μ : Measure E} [μ.IsAddHaarMeasure]
    (hdim : 1 ≤ Module.finrank ℝ E) {d : E → E → ℝ} (hc : Continuous (Function.uncurry d))
    (hnn : ∀ x y : E, 0 ≤ d x y) (hD1 : ∀ x y : E, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : E), d (a • x + b) (a • y + b) = |a| * d x y)
    {p : E → ℝ} (hp_meas : AEStronglyMeasurable p μ) (hp2 : Integrable (fun x ↦ p x ^ 2) μ)
    (hcc_int : ∀ r : ℝ, 0 < r → IntegrableOn (crossConv μ p p) (hBall d 0 r) μ) :
    Tendsto (fun r ↦ (∫ y in hBall d 0 r, crossConv μ p p y ∂μ) / hBallVolume μ d 0 r)
      (𝓝[>] 0) (𝓝 (∫ x, p x ^ 2 ∂μ)) := by
  have h0 : crossConv μ p p 0 = ∫ x, p x ^ 2 ∂μ := by simp [crossConv, sq]
  rw [← h0]
  refine tendsto_ballAvg_of_lebesguePoint (μ := μ) hdim hc hnn hD1 hD2 hcc_int ?_
  obtain ⟨m, M, hm, hle, hbounds⟩ := homogeneous_norm_bounds hdim hc hnn hD1 hD2
  obtain ⟨hunit_pos, hunit_fin⟩ := hBall_unit_pos_lt_top (μ := μ) hdim hc hnn hD1 hD2
  have hω_pos : 0 < hBallVolume μ d 0 1 := ENNReal.toReal_pos hunit_pos.ne' hunit_fin.ne
  have hcont := continuousAt_crossConv_self_zero (μ := μ) hp_meas hp2
  rw [← h0, Metric.tendsto_nhds] at hcont; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.mem_nhds_iff.mp (hcont (ε / 2) (half_pos hε))
  refine (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨m * δ, mul_pos hm hδ, fun r hr ↦ ?_⟩
  have hball_meas : MeasurableSet (hBall d 0 r) :=
    ((hc.comp (continuous_const.prodMk continuous_id)).measurable) measurableSet_Iio
  have hball_fin : μ (hBall d 0 r) < ⊤ := by
    rw [(hBallVolume_homogeneous (μ := μ) hD2 0 hr.1).1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit_fin
  have hΦ_pos : 0 < hBallVolume μ d 0 r := by
    rw [(hBallVolume_homogeneous (μ := μ) hD2 0 hr.1).2]; exact mul_pos (pow_pos hr.1 _) hω_pos
  have hint_le : ∫ y in hBall d 0 r, |crossConv μ p p y - crossConv μ p p 0| ∂μ ≤
      (ε / 2) * hBallVolume μ d 0 r := by
    calc ∫ y in hBall d 0 r, |crossConv μ p p y - crossConv μ p p 0| ∂μ
        ≤ ∫ _ in hBall d 0 r, (ε / 2) ∂μ := by
          refine setIntegral_mono_on ((hcc_int r hr.1).sub (integrableOn_const hball_fin.ne)).norm
            (integrableOn_const hball_fin.ne) hball_meas fun y hy ↦ ?_
          have hsub2 :=
            (homogeneous_ball_subset hD2 hm (lt_of_lt_of_le hm hle) hbounds 0 (r := r)).2 hy
          rw [Metric.mem_ball, dist_zero_right] at hsub2
          exact (hδ_bound (by
            rw [Metric.mem_ball, dist_zero_right]
            exact hsub2.trans ((div_lt_iff₀ hm).mpr (by rw [mul_comm]; exact hr.2)))).le
      _ = (ε / 2) * hBallVolume μ d 0 r := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm, ← hBallVolume_def]
  change dist ((∫ y in hBall d 0 r, |crossConv μ p p y - crossConv μ p p 0| ∂μ) /
    hBallVolume μ d 0 r) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    hΦ_pos.le), div_lt_iff₀ hΦ_pos]
  exact hint_le.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hΦ_pos)

/-- **Theorem 1** (`\label{thm:maa}`): Classical Maa--Pearl--Bartoszyński theorem on
`EuclideanSpace ℝ (Fin k)` equipped with Lebesgue measure `volume` for any continuous nonnegative
homogeneous translation-invariant distance `d` satisfying `(D1)` and `(D2)` under `(R1)` and
`(R2)`. -/
theorem maa_pearl_bartoszynski_theorem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : ℕ) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → EuclideanSpace ℝ (Fin k)}
    {f_X f_Y : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX₁ : HasDensityLaw P volume X₁ f_X) (hX₂ : HasDensityLaw P volume X₂ f_X)
    (hX₃ : HasDensityLaw P volume X₃ f_X) (hY₁ : HasDensityLaw P volume Y₁ f_Y)
    (hY₂ : HasDensityLaw P volume Y₂ f_Y) (hY₃ : HasDensityLaw P volume Y₃ f_Y)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    {d : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hc : Continuous (Function.uncurry d)) (hnn : ∀ x y, 0 ≤ d x y)
    (hD1 : ∀ x y, d x y = 0 ↔ x = y)
    (hD2 : ∀ (a : ℝ) (x y b : EuclideanSpace ℝ (Fin k)), d (a • x + b) (a • y + b) = |a| * d x y)
    (hfX2 : Integrable (fun x ↦ f_X x ^ 2) volume)
    (hfY2 : Integrable (fun y ↦ f_Y y ^ 2) volume)
    (hR2 : Tendsto (fun r ↦ (∫ y in hBall d 0 r,
        |(∫ x, f_Y (x + y) * f_X x ∂volume) - (∫ x, f_Y x * f_X x ∂volume)| ∂volume) /
        hBallVolume volume d 0 r) (𝓝[>] 0) (𝓝 0)) :
    f_X =ᵐ[volume] f_Y ↔
      (IdentDistrib (fun u ↦ d (X₁ u) (X₂ u)) (fun u ↦ d (Y₁ u) (Y₂ u)) P P ∧
        IdentDistrib (fun u ↦ d (Y₁ u) (Y₂ u)) (fun u ↦ d (X₃ u) (Y₃ u)) P P) := by
  refine ⟨dist_identDistrib_of_ae_eq hc.measurable hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3,
    fun hdist ↦ ?_⟩
  by_cases hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k))
  · have hcc_xx : ∀ r : ℝ, 0 < r → IntegrableOn (crossConv volume f_X f_X) (hBall d 0 r) volume :=
      fun r _ ↦ (prob_d_lt_eq_integral_crossConv hc hD2 hX12 hX₁ hX₂ r).1
    have hcc_yy : ∀ r : ℝ, 0 < r → IntegrableOn (crossConv volume f_Y f_Y) (hBall d 0 r) volume :=
      fun r _ ↦ (prob_d_lt_eq_integral_crossConv hc hD2 hY12 hY₁ hY₂ r).1
    have hcc_xy : ∀ r : ℝ, 0 < r → IntegrableOn (crossConv volume f_X f_Y) (hBall d 0 r) volume :=
      fun r _ ↦ (prob_d_lt_eq_integral_crossConv hc hD2 hXY3 hX₃ hY₃ r).1
    have hlim_xx := tendsto_ballAvg_crossConv_self (μ := volume) hdim hc hnn hD1 hD2
      hX₁.1.1 hfX2 hcc_xx
    have hlim_yy := tendsto_ballAvg_crossConv_self (μ := volume) hdim hc hnn hD1 hD2
      hY₁.1.1 hfY2 hcc_yy
    have hlim_xy := tendsto_ballAvg_of_lebesguePoint (μ := volume) hdim hc hnn hD1 hD2
      hcc_xy (by simpa [crossConv] using hR2)
    let comb : ℝ → ℝ := fun r ↦
      (∫ y in hBall d 0 r, crossConv volume f_X f_X y ∂volume) / hBallVolume volume d 0 r +
      (∫ y in hBall d 0 r, crossConv volume f_Y f_Y y ∂volume) / hBallVolume volume d 0 r -
      2 * ((∫ y in hBall d 0 r, crossConv volume f_X f_Y y ∂volume) / hBallVolume volume d 0 r)
    have hcomb_zero : ∀ᶠ r in 𝓝[>] 0, comb r = 0 := by
      filter_upwards [self_mem_nhdsWithin] with r _
      have h1 := (prob_d_lt_eq_integral_crossConv hc hD2 hX12 hX₁ hX₂ r).2
      have h2 := (prob_d_lt_eq_integral_crossConv hc hD2 hY12 hY₁ hY₂ r).2
      have h3 := (prob_d_lt_eq_integral_crossConv hc hD2 hXY3 hX₃ hY₃ r).2
      have hP12 : P {u | d (X₁ u) (X₂ u) < r} = P {u | d (Y₁ u) (Y₂ u) < r} :=
        hdist.1.measure_mem_eq measurableSet_Iio
      have hP23 : P {u | d (Y₁ u) (Y₂ u) < r} = P {u | d (X₃ u) (Y₃ u) < r} :=
        hdist.2.measure_mem_eq measurableSet_Iio
      dsimp only [comb]; rw [← h1, ← h2, ← h3, hP12, hP23]; ring
    have hsum_zero : (∫ x, f_X x ^ 2 ∂volume) + (∫ x, f_Y x ^ 2 ∂volume) -
        2 * crossConv volume f_X f_Y 0 = 0 :=
      tendsto_nhds_unique ((hlim_xx.add hlim_yy).sub (hlim_xy.const_mul 2))
        (tendsto_const_nhds.congr' (hcomb_zero.mono fun _ h ↦ h.symm))
    have hxy_int := (cauchy_schwarz_l2 hY₁.1.1 hX₁.1.1 hfY2 hfX2).1
    have hdiff_sq_int : Integrable (fun x ↦ (f_X x - f_Y x) ^ 2) volume :=
      ((memLp_two_iff_integrable_sq hX₁.1.1).mpr hfX2).sub
        ((memLp_two_iff_integrable_sq hY₁.1.1).mpr hfY2) |>.integrable_sq
    have hsum_sq_int : Integrable (fun x ↦ f_X x ^ 2 + f_Y x ^ 2) volume := hfX2.add hfY2
    have hdiff_sq_eq : ∫ x, (f_X x - f_Y x) ^ 2 ∂volume =
        (∫ x, f_X x ^ 2 ∂volume) + (∫ x, f_Y x ^ 2 ∂volume) - 2 * crossConv volume f_X f_Y 0 := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ show (f_X x - f_Y x) ^ 2 =
            (f_X x ^ 2 + f_Y x ^ 2) - 2 * (f_Y x * f_X x) by ring),
        integral_sub hsum_sq_int (hxy_int.const_mul 2), integral_add hfX2 hfY2,
        integral_const_mul]
      simp [crossConv]
    have hae_zero : (fun x ↦ (f_X x - f_Y x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hdiff_sq_int).mp (hdiff_sq_eq.trans hsum_zero)
    filter_upwards [hae_zero] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · have hzero : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = 0 := by omega
    have : Subsingleton (EuclideanSpace ℝ (Fin k)) := Module.finrank_zero_iff.mp hzero
    exact subsingleton_probDensity_ae_eq hX₁.1 hY₁.1

end TheoremOne

section ExampleOneAndRemarkFour

/-- Canonical Lebesgue measure on `PiLp q (fun _ : Fin k ↦ ℝ)` transported from `volume` on
`Fin k → ℝ` via `WithLp.equiv`. -/
@[expose] noncomputable def piLpLebesgue (q : ℝ≥0∞) (k : ℕ) :
    Measure (PiLp q (fun _ : Fin k ↦ ℝ)) :=
  Measure.map (WithLp.equiv q (Fin k → ℝ)).symm volume

/-- Definitional unfolding of `piLpLebesgue`. -/
theorem piLpLebesgue_def (q : ℝ≥0∞) (k : ℕ) :
    piLpLebesgue q k = Measure.map (WithLp.equiv q (Fin k → ℝ)).symm volume := rfl

instance instIsAddHaarMeasurePiLpLebesgue (q : ℝ≥0∞) [Fact (1 ≤ q)] (k : ℕ) :
    (piLpLebesgue q k).IsAddHaarMeasure := by
  let e := (PiLp.continuousLinearEquiv q ℝ (fun _ : Fin k ↦ ℝ)).symm
  have he : ⇑(WithLp.equiv q (Fin k → ℝ)).symm = ⇑e := rfl
  rw [piLpLebesgue_def, he]
  exact e.isAddHaarMeasure_map volume

private lemma finrank_piLp_fin (q : ℝ≥0∞) (k : ℕ) :
    Module.finrank ℝ (PiLp q (fun _ : Fin k ↦ ℝ)) = k := by
  simpa using (PiLp.continuousLinearEquiv q ℝ (fun _ : Fin k ↦ ℝ)).toLinearEquiv.finrank_eq

/-- For `1 ≤ q < ∞`, the `q`-th power of the `PiLp q` distance expands component-wise as
`∑ i : Fin k, |x i - y i| ^ q.toReal`. -/
theorem piLp_dist_rpow_eq_sum {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {k : ℕ}
    (x y : PiLp q (fun _ : Fin k ↦ ℝ)) :
    (dist x y) ^ q.toReal = ∑ i : Fin k, |x i - y i| ^ q.toReal := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [PiLp.dist_eq_sum hq_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq]

private lemma piLp_dist_D2 (q : ℝ≥0∞) [Fact (1 ≤ q)] {k : ℕ} (a : ℝ)
    (x y b : PiLp q (fun _ : Fin k ↦ ℝ)) :
    dist (a • x + b) (a • y + b) = |a| * dist x y := by
  rw [dist_add_right, dist_smul₀, Real.norm_eq_abs]

private lemma rpow_pos_continuous_strictMono {p : ℝ} (hp : 0 < p) :
    (0 : ℝ) ^ p = 0 ∧ ContinuousOn (fun r : ℝ ↦ r ^ p) (Ici 0) ∧
      StrictMonoOn (fun r : ℝ ↦ r ^ p) (Ici 0) :=
  ⟨Real.zero_rpow hp.ne', (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).continuousOn,
    Real.strictMonoOn_rpow_Ici_of_exponent_pos hp⟩

/-- For any `1 ≤ q ≤ ∞` and `p > 0`, `(x, y) ↦ (dist x y) ^ p` on `PiLp q (fun _ : Fin k ↦ ℝ)`
is a continuous generalized distance function (Section 3, Example 1). -/
theorem isGenDist_piLp_rpow {q : ℝ≥0∞} [Fact (1 ≤ q)] {k : ℕ} {p : ℝ} (hp : 0 < p) :
    IsGenDist (fun x y : PiLp q (fun _ : Fin k ↦ ℝ) ↦ (dist x y) ^ p) ∧
      Continuous (Function.uncurry fun x y : PiLp q (fun _ : Fin k ↦ ℝ) ↦ (dist x y) ^ p) := by
  obtain ⟨h0, hcont, hmono⟩ := rpow_pos_continuous_strictMono hp
  exact isGenDist_monotoneComp continuous_dist (fun _ _ ↦ dist_nonneg)
    (fun _ _ ↦ dist_eq_zero) h0 hcont hmono

/-- For `1 ≤ k`, `(x, y) ↦ (dist x y) ^ p` on `PiLp q (fun _ : Fin k ↦ ℝ)` is volume-regular
with respect to `piLpLebesgue q k` at `0` with unit asymptotic volume ratio `δ = 1`
(Section 3, Example 1). -/
theorem isVolumeRegular_piLp_rpow {q : ℝ≥0∞} [Fact (1 ≤ q)] {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ} (hp : 0 < p) :
    IsVolumeRegular (piLpLebesgue q k)
      (fun x y : PiLp q (fun _ : Fin k ↦ ℝ) ↦ (dist x y) ^ p) (fun _ _ ↦ 1) 0 := by
  obtain ⟨h0, hcont, hmono⟩ := rpow_pos_continuous_strictMono hp
  have hdim : 1 ≤ Module.finrank ℝ (PiLp q (fun _ : Fin k ↦ ℝ)) := by rwa [finrank_piLp_fin]
  exact isVolumeRegular_monotoneComp (μ := piLpLebesgue q k) hdim continuous_dist
    (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero) (piLp_dist_D2 q) h0 hcont hmono

/-- Any `piLpLebesgue q k`-integrable function is a.e. Lebesgue differentiable with respect to
`(x, y) ↦ (dist x y) ^ p` (Section 3, Example 1). -/
theorem isHLebesgueDiffAt_piLp_rpow {q : ℝ≥0∞} [Fact (1 ≤ q)] {k : ℕ} {p : ℝ} (hp : 0 < p)
    {f : PiLp q (fun _ : Fin k ↦ ℝ) → ℝ} (hf : Integrable f (piLpLebesgue q k)) :
    ∀ᵐ x ∂(piLpLebesgue q k),
      IsHLebesgueDiffAt (piLpLebesgue q k)
        (fun x y : PiLp q (fun _ : Fin k ↦ ℝ) ↦ (dist x y) ^ p) f x := by
  obtain ⟨h0, hcont, hmono⟩ := rpow_pos_continuous_strictMono hp
  exact isHLebesgueDiffAt_monotoneComp (μ := piLpLebesgue q k) continuous_dist
    (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero) (piLp_dist_D2 q)
    h0 hcont hmono hf.locallyIntegrable

/-- **Section 3, Example 1** (`‖·‖_q^p`-induced distance): On `PiLp q (fun _ : Fin k ↦ ℝ)`
(`1 ≤ q ≤ ∞`, `p > 0`) equipped with `piLpLebesgue q k`, equality of interpoint
`(dist x y) ^ p`-distance distributions characterizes `f =ᵐ g` for `f, g ∈ L²` with uniformly
bounded centered oscillations. -/
theorem lp_power_characterization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (k : ℕ) {p : ℝ} (hp : 0 < p)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → PiLp q (fun _ : Fin k ↦ ℝ)}
    {f g : PiLp q (fun _ : Fin k ↦ ℝ) → ℝ}
    (hX₁ : HasDensityLaw P (piLpLebesgue q k) X₁ f)
    (hX₂ : HasDensityLaw P (piLpLebesgue q k) X₂ f)
    (hX₃ : HasDensityLaw P (piLpLebesgue q k) X₃ f)
    (hY₁ : HasDensityLaw P (piLpLebesgue q k) Y₁ g)
    (hY₂ : HasDensityLaw P (piLpLebesgue q k) Y₂ g)
    (hY₃ : HasDensityLaw P (piLpLebesgue q k) Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf2 : Integrable (fun x ↦ f x ^ 2) (piLpLebesgue q k))
    (hg2 : Integrable (fun y ↦ g y ^ 2) (piLpLebesgue q k))
    (hf_osc : HasUnifBoundedCenteredOsc (piLpLebesgue q k) (fun x y ↦ (dist x y) ^ p) f)
    (hg_osc : HasUnifBoundedCenteredOsc (piLpLebesgue q k) (fun x y ↦ (dist x y) ^ p) g) :
    f =ᵐ[piLpLebesgue q k] g ↔
      (IdentDistrib (fun u ↦ (dist (X₁ u) (X₂ u)) ^ p)
          (fun u ↦ (dist (Y₁ u) (Y₂ u)) ^ p) P P ∧
        IdentDistrib (fun u ↦ (dist (Y₁ u) (Y₂ u)) ^ p)
          (fun u ↦ (dist (X₃ u) (Y₃ u)) ^ p) P P) := by
  obtain ⟨h0, hcont, hmono⟩ := rpow_pos_continuous_strictMono hp
  exact monotone_homogeneous_characterization_haar hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3
    hf2 hg2 continuous_dist (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero)
    (piLp_dist_D2 q) h0 hcont hmono hf_osc hg_osc

/-- **Section 2, Remark 4** (general $l_p$-norm): On `PiLp q (fun _ : Fin k ↦ ℝ)` (`1 ≤ q ≤ ∞`,
`1 ≤ k`) equipped with `piLpLebesgue q k` and `l_q`-metric `dist`, Lipschitz continuous densities
`f, g ∈ L²` satisfy `‖f - g‖_{L^2}^2 ≤ C_dim Δ_K(∞)^{1 / (k + 1)}` with a uniform constant
`C_dim > 0` depending only on `(q, k, L_f, L_g)`. -/
theorem piLp_lipschitz_kolmogorov_rate.{u} (q : ℝ≥0∞) [Fact (1 ≤ q)] (k : ℕ) (hk : 1 ≤ k)
    (L_f L_g : ℝ≥0) :
    ∃ C_dim > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
        {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → PiLp q (fun _ : Fin k ↦ ℝ)}
        {f g : PiLp q (fun _ : Fin k ↦ ℝ) → ℝ},
        HasDensityLaw P (piLpLebesgue q k) X₁ f →
        HasDensityLaw P (piLpLebesgue q k) X₂ f →
        HasDensityLaw P (piLpLebesgue q k) X₃ f →
        HasDensityLaw P (piLpLebesgue q k) Y₁ g →
        HasDensityLaw P (piLpLebesgue q k) Y₂ g →
        HasDensityLaw P (piLpLebesgue q k) Y₃ g →
        IndepFun X₁ X₂ P → IndepFun Y₂ Y₃ P → IndepFun X₃ Y₁ P →
        Integrable (fun x ↦ f x ^ 2) (piLpLebesgue q k) →
        Integrable (fun x ↦ g x ^ 2) (piLpLebesgue q k) →
        LipschitzWith L_f f → LipschitzWith L_g g →
        ∫ x, (f x - g x) ^ 2 ∂(piLpLebesgue q k) ≤
          C_dim *
            (globalKolmogorovDiscrepancy P (fun x y ↦ dist x y) X₁ X₂ X₃ Y₁ Y₂ Y₃) ^
              (1 / (k + 1 : ℝ)) := by
  let μ := piLpLebesgue q k
  let d : PiLp q (fun _ : Fin k ↦ ℝ) → PiLp q (fun _ : Fin k ↦ ℝ) → ℝ := fun x y ↦ dist x y
  have hball_eq (x : PiLp q (fun _ : Fin k ↦ ℝ)) (t : ℝ) : hBall d x t = Metric.ball x t := by
    ext y; simp [hBall_def, d, Metric.mem_ball, dist_comm]
  have hdim : Module.finrank ℝ (PiLp q (fun _ : Fin k ↦ ℝ)) = k := finrank_piLp_fin q k
  have hdim_pos : 1 ≤ Module.finrank ℝ (PiLp q (fun _ : Fin k ↦ ℝ)) := by omega
  have : Nontrivial (PiLp q (fun _ : Fin k ↦ ℝ)) := Module.finrank_pos_iff.mp hdim_pos
  let ω := (μ (Metric.ball (0 : PiLp q (fun _ : Fin k ↦ ℝ)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (Metric.measure_ball_pos μ 0 zero_lt_one).ne' Metric.isBounded_ball.measure_lt_top.ne
  have hAhl : IsAhlforsRegularDist μ d (k : ℝ) := by
    rw [isAhlforsRegularDist_iff]
    refine ⟨⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero⟩, Nat.cast_pos.mpr hk,
      ω, ω, 1, hω_pos, hω_pos, zero_lt_one, fun x t _ ↦ ⟨?_, fun ht ↦ ?_⟩⟩
    · rw [hball_eq]; exact Metric.isOpen_ball.measurableSet
    · have hm : μ (hBall d x t) = ENNReal.ofReal (ω * t ^ (k : ℝ)) := by
        rw [hball_eq, Measure.addHaar_ball_of_pos μ x ht.1, hdim, Real.rpow_natCast,
          ENNReal.ofReal_mul hω_pos.le,
          ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne, mul_comm]
      rw [hm]; exact ⟨le_rfl, le_rfl⟩
  have hhold : ∀ {u : PiLp q (fun _ : Fin k ↦ ℝ) → ℝ} {L : ℝ≥0},
      LipschitzWith L u → IsHHolderContinuous d u 1 ((L : ℝ) + 1) := fun {u L} hL x y ↦ by
    rw [Real.rpow_one]
    calc |u x - u y| = dist (u x) (u y) := (Real.dist_eq _ _).symm
      _ ≤ (L : ℝ) * dist x y := hL.dist_le_mul x y
      _ ≤ ((L : ℝ) + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨C_dim, hC_dim_pos, hrate⟩ :=
    ahlfors_holder_kolmogorov_rate.{u, 0} continuous_dist.measurable (fun x y ↦ dist_comm x y)
      (hAhl.isVolumeRegular 0) zero_lt_one
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩) hAhl zero_lt_one
      (by positivity : (0 : ℝ) < (L_f : ℝ) + 1) (by positivity : (0 : ℝ) < (L_g : ℝ) + 1)
  refine ⟨C_dim, hC_dim_pos, ?_⟩
  intro Ω _ P X₁ X₂ X₃ Y₁ Y₂ Y₃ f g hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1
    hf2 hg2 hf_lip hg_lip
  exact hrate hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1
    (by simpa using hf2) (by simpa using hg2) (hhold hf_lip) (hhold hg_lip)

end ExampleOneAndRemarkFour

end Papers.arxiv_2511_04870
