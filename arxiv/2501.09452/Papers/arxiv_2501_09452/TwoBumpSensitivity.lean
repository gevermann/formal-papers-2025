/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09452.UnidimensionalControl

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Two-Bump Sensitivity, Tent Variations, and Tube Clamping Helpers

Provides the analytic building blocks for the two-bump variational proof of Theorem 1 in
Section 3.2 of L. Bayón, P. Fortuny Ayuso, P. J. García-Nieto, J. A. Otero, P. M. Suárez, and
C. Tasis, *Mid-term bio-economic optimization of multi-species fisheries* (`arXiv:2501.09452`,
*Applied Mathematical Modelling* 66 (2019), 548–561), under standard Lean axioms:

- Finite-exception measurability and bounded interval integrability (`ae_notMem_finset_real`,
  `aemeasurable_of_continuousOn_sdiff_finset`, `integrableOn_of_continuousOn_sdiff_bounded`).
- Nonnegative compactly supported tent bump functions (`tentBump`) and uniform tube clamping
  (`clampTube`, `exists_radius_tube_subset_open`, `tube_deriv_bounds`,
  `isPiecewiseC1On_of_diff_integral`).
- Linear sensitivity ODE representation, weighted tent mean-value estimates, integration by parts
  for the first variation (`two_bump_ibp_ineq`), and regularity of `unidimCoordinationFun`
  profiles (`unidimCoordinationFun_eq_of_deriv`, `unidimCoordinationFun_profiles`).

## Main declarations

- `Papers.arxiv_2501_09452.tentBump`, `Papers.arxiv_2501_09452.clampTube`,
  `Papers.arxiv_2501_09452.exists_radius_tube_subset_open`,
  `Papers.arxiv_2501_09452.tube_deriv_bounds`,
  `Papers.arxiv_2501_09452.isPiecewiseC1On_of_diff_integral`.
- `Papers.arxiv_2501_09452.abs_mul_le_of_unit`,
  `Papers.arxiv_2501_09452.abs_sub_le_of_mem_uIcc`,
  `Papers.arxiv_2501_09452.linearSensitivity_integral_eq`,
  `Papers.arxiv_2501_09452.intervalIntegrable_box_comp`,
  `Papers.arxiv_2501_09452.intervalIntegral_pos_of_tent`,
  `Papers.arxiv_2501_09452.mvt_quot_tendsto_zero`,
  `Papers.arxiv_2501_09452.two_bump_ibp_ineq`.
- `Papers.arxiv_2501_09452.unidimCoordinationFun_eq_of_deriv`,
  `Papers.arxiv_2501_09452.unidimCoordinationFun_profiles`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Section 3.2:
  variational sensitivity and integration-by-parts infrastructure supporting Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter
open scoped Topology

section AnalyticHelpers

/-- Any finite subset of `ℝ` has Lebesgue measure zero (`∀ᵐ t ∂volume, t ∉ F`). -/
lemma ae_notMem_finset_real (F : Finset ℝ) : ∀ᵐ t ∂volume, t ∉ (F : Set ℝ) := by
  rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using F.finite_toSet.measure_zero volume

/-- A function continuous on `Ioo 0 T \ F` for finite `F` is a.e. measurable on `Icc 0 T`. -/
lemma aemeasurable_of_continuousOn_sdiff_finset {g : ℝ → ℝ} {T : ℝ} {F : Finset ℝ}
    (hg : ContinuousOn g (Ioo 0 T \ (F : Set ℝ))) :
    AEMeasurable g (volume.restrict (Icc 0 T)) := by
  let S : Set ℝ := Ioo 0 T \ (F : Set ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.diff F.finite_toSet.measurableSet
  have hg_sub : AEMeasurable g (volume.restrict S) :=
    (hg.aestronglyMeasurable hS_meas).aemeasurable
  have hdiff_null : volume (Icc 0 T \ S) = 0 := by
    have hsub : Icc 0 T \ S ⊆ ({0, T} : Set ℝ) ∪ (F : Set ℝ) := by
      intro t ⟨htI, htS⟩
      by_cases h0 : t = 0
      · exact Or.inl (Or.inl h0)
      · by_cases hT : t = T
        · exact Or.inl (Or.inr hT)
        · exact Or.inr (by
            by_contra hn
            exact htS ⟨⟨htI.1.lt_of_ne' h0, htI.2.lt_of_ne hT⟩, hn⟩)
    exact measure_mono_null hsub
      (((Set.Finite.insert 0 (Set.finite_singleton T)).union F.finite_toSet).measure_zero volume)
  rw [AEMeasurable] at hg_sub ⊢
  obtain ⟨g', hg'_m, hg'_ae⟩ := hg_sub
  refine ⟨g', hg'_m, ?_⟩
  rw [EventuallyEq, ae_iff]
  have hnull : volume {x ∈ Icc 0 T | g x ≠ g' x} ≤
      volume (Icc 0 T \ S) + volume {x ∈ S | g x ≠ g' x} := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro x ⟨hxI, hne⟩
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨hxS, hne⟩
    · exact Or.inl ⟨hxI, hxS⟩
  have h2 : volume {x ∈ S | g x ≠ g' x} = 0 := by
    rw [EventuallyEq, ae_restrict_iff' hS_meas, ae_iff] at hg'_ae
    convert hg'_ae using 2; ext x; simp
  rw [hdiff_null, h2, zero_add] at hnull
  rw [Measure.restrict_apply' measurableSet_Icc,
    show {a | ¬g a = g' a} ∩ Icc 0 T = {x ∈ Icc 0 T | g x ≠ g' x} by ext x; simp [and_comm]]
  exact le_antisymm hnull zero_le

/-- A bounded function continuous on `Ioo 0 T \ F` for finite `F` is integrable on `Icc 0 T`. -/
lemma integrableOn_of_continuousOn_sdiff_bounded {g : ℝ → ℝ} {T M : ℝ} {F : Finset ℝ}
    (hg : ContinuousOn g (Ioo 0 T \ (F : Set ℝ)))
    (hb : ∀ t ∈ Ioo 0 T \ (F : Set ℝ), |g t| ≤ M) :
    IntegrableOn g (Icc 0 T) := by
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (aemeasurable_of_continuousOn_sdiff_finset hg).aestronglyMeasurable (max M 0) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_notMem_finset_real (insert 0 (insert T F))] with t ht htI
  have ht0 : t ∈ Ioo 0 T \ (F : Set ℝ) :=
    ⟨⟨htI.1.lt_of_ne' fun h ↦ ht (by simp [h]), htI.2.lt_of_ne fun h ↦ ht (by simp [h])⟩,
      fun h ↦ ht (by simp [h])⟩
  exact (Real.norm_eq_abs _).le.trans ((hb t ht0).trans (le_max_left _ _))

/-- Unit-height tent bump supported on `[t₀ - δ, t₀ + δ]`. -/
noncomputable def tentBump (t₀ δ t : ℝ) : ℝ := max 0 (1 - |t - t₀| / δ)

lemma tentBump_def (t₀ δ : ℝ) : tentBump t₀ δ = fun t ↦ max 0 (1 - |t - t₀| / δ) := rfl

@[simp, grind =] lemma tentBump_apply (t₀ δ t : ℝ) :
    tentBump t₀ δ t = max 0 (1 - |t - t₀| / δ) := rfl

/-- Continuity of `tentBump t₀ δ`. -/
lemma continuous_tentBump (t₀ δ : ℝ) : Continuous (tentBump t₀ δ) :=
  continuous_const.max
    (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const δ))

/-- At its center `t₀`, `tentBump t₀ δ t₀ = 1`. -/
lemma tentBump_center (t₀ δ : ℝ) : tentBump t₀ δ t₀ = 1 := by
  simp [tentBump_apply]

/-- Bounds `0 ≤ tentBump t₀ δ t ≤ 1` when `0 < δ`. -/
lemma tentBump_bounds (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ tentBump t₀ δ t ∧ tentBump t₀ δ t ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  linarith [div_nonneg (abs_nonneg (t - t₀)) hδ.le]

/-- `tentBump t₀ δ` vanishes outside `[t₀ - δ, t₀ + δ]`. -/
lemma tentBump_eq_zero_of_notMem (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : t ∉ Icc (t₀ - δ) (t₀ + δ)) : tentBump t₀ δ t = 0 := by
  rw [tentBump_apply, max_eq_left_iff, sub_nonpos, one_le_div hδ, le_abs]
  by_contra hcon; push Not at hcon
  exact ht ⟨by linarith [hcon.2], by linarith [hcon.1]⟩

/-- Tube clamping projection onto `[x_star t - r_x, x_star t + r_x]`. -/
noncomputable def clampTube (x_star : ℝ → ℝ) (r_x t y : ℝ) : ℝ :=
  min (x_star t + r_x) (max (x_star t - r_x) y)

lemma clampTube_def (x_star : ℝ → ℝ) (r_x : ℝ) :
    clampTube x_star r_x = fun t y ↦ min (x_star t + r_x) (max (x_star t - r_x) y) := rfl

@[simp, grind =] lemma clampTube_apply (x_star : ℝ → ℝ) (r_x t y : ℝ) :
    clampTube x_star r_x t y = min (x_star t + r_x) (max (x_star t - r_x) y) := rfl

/-- Joint continuity of `(t, y) ↦ clampTube x_star r_x t y` on `Icc 0 T ×ˢ univ`. -/
lemma clampTube_continuous (x_star : ℝ → ℝ) (r_x T : ℝ) (hx : ContinuousOn x_star (Icc 0 T)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ clampTube x_star r_x q.1 q.2) (Icc 0 T ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ x_star q.1) (Icc 0 T ×ˢ univ) :=
    hx.comp (continuousOn_fst : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ) (Icc 0 T ×ˢ univ))
      fun _ hq ↦ hq.1
  exact ContinuousOn.inf (h1.add continuousOn_const)
    (ContinuousOn.sup (h1.sub continuousOn_const) continuousOn_snd)

/-- `clampTube` always lands in `[x_star t - r_x, x_star t + r_x]` when `0 ≤ r_x`. -/
lemma clampTube_mem {x_star : ℝ → ℝ} {r_x : ℝ} (hr : 0 ≤ r_x) (t y : ℝ) :
    clampTube x_star r_x t y ∈ Icc (x_star t - r_x) (x_star t + r_x) :=
  ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

/-- `clampTube` acts as the identity inside `[x_star t - r_x, x_star t + r_x]`. -/
lemma clampTube_eq_self {x_star : ℝ → ℝ} {r_x t y : ℝ}
    (hy : y ∈ Icc (x_star t - r_x) (x_star t + r_x)) :
    clampTube x_star r_x t y = y := by
  rw [clampTube_apply, max_eq_right hy.1, min_eq_right hy.2]

/-- `clampTube x_star r_x t` is `1`-Lipschitz in `y`. -/
lemma clampTube_lipschitz (x_star : ℝ → ℝ) (r_x t y₁ y₂ : ℝ) :
    |clampTube x_star r_x t y₁ - clampTube x_star r_x t y₂| ≤ |y₁ - y₂| := by
  let a := x_star t - r_x; let b := x_star t + r_x
  change |min b (max a y₁) - min b (max a y₂)| ≤ |y₁ - y₂|
  have hstep : ∀ u v : ℝ, |min b u - min b v| ≤ |u - v| := fun u v ↦ by
    rcases le_total b u with hu | hu <;> rcases le_total b v with hv | hv
    · simp [min_eq_left hu, min_eq_left hv]
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (sub_nonneg.mpr hv)]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (sub_nonpos.mpr hu)]
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · rw [min_eq_right hu, min_eq_right hv]
  have hmax : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := fun u v ↦ by
    rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (sub_nonneg.mpr hu)]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (sub_nonpos.mpr hv)]
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · simp [max_eq_left hu, max_eq_left hv]
  exact (hstep _ _).trans (hmax y₁ y₂)

/-- Existence of a uniform radius `r_x > 0` keeping the `r_x`-tube around `x_star` on `[0, T]`
inside an open set `U_x`. -/
lemma exists_radius_tube_subset_open {T : ℝ} {U_x : Set ℝ} {x_star : ℝ → ℝ}
    (hU : IsOpen U_x) (hx : ContinuousOn x_star (Icc 0 T))
    (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x) :
    ∃ r_x > 0, ∀ t ∈ Icc 0 T, Icc (x_star t - r_x) (x_star t + r_x) ⊆ U_x := by
  have hcomp : IsCompact (x_star '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hx
  have hsub : x_star '' Icc 0 T ⊆ U_x := by rintro _ ⟨t, ht, rfl⟩; exact hx_mem t ht
  obtain ⟨r, hr, hth⟩ := hcomp.exists_thickening_subset_open hU hsub
  refine ⟨r / 2, half_pos hr, fun t ht y hy ↦ hth ?_⟩
  refine Metric.mem_thickening_iff.mpr ⟨x_star t, ⟨t, ht, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- A curve differing from a piecewise-`C¹` curve by a primitive of a continuous function on
`[0, T]` is piecewise-`C¹`. -/
lemma isPiecewiseC1On_of_diff_integral {x_star x h_diff : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx_pw : TauCeti.IsPiecewiseC1On x_star 0 T) (hh_cont : ContinuousOn h_diff (Icc 0 T))
    (hdiff : ∀ t ∈ Icc 0 T, x t - x_star t = ∫ s in (0 : ℝ)..t, h_diff s) :
    TauCeti.IsPiecewiseC1On x 0 T := by
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, h_diff s
  have hH_cd : ContDiffOn ℝ 1 H (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := fun j ↦ if j = 0 then H else h_diff)
      (fun _ _ ↦ rfl) (fun j hj ↦ ?_) (fun j hj t ht ↦ ?_)
    · have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · simpa only [↓reduceIte] using uIcc_of_le hT ▸
          intervalIntegral.continuousOn_primitive_interval
            (uIcc_of_le hT ▸ hh_cont.integrableOn_Icc)
      · simpa only [Nat.one_ne_zero, ↓reduceIte] using hh_cont
    · have hj0 : j = 0 := by omega
      subst hj0
      simpa only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] using
        hasDerivAt_integral_of_open hT (uIcc_of_le hT ▸ hh_cont).intervalIntegrable
          isOpen_Ioo Subset.rfl (hh_cont.mono Ioo_subset_Icc_self) ht
  refine (hx_pw.add (TauCeti.IsPiecewiseC1On.of_contDiffOn hH_cd)).congr fun t ht ↦ ?_
  dsimp only [H]; linarith [hdiff t (uIcc_of_le hT ▸ ht)]

/-- Product bound `|c * ψ t| ≤ |c|` when `0 ≤ ψ t ≤ 1`. -/
lemma abs_mul_le_of_unit (c : ℝ) {ψ : ℝ → ℝ}
    (hψ : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) (t : ℝ) : |c * ψ t| ≤ |c| := by
  rw [abs_mul, abs_of_nonneg (hψ t).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hψ t).2

/-- Chord distance bound `|y - a| ≤ |b - a|` for `y ∈ uIcc a b`. -/
lemma abs_sub_le_of_mem_uIcc {a b y : ℝ} (hy : y ∈ uIcc a b) : |y - a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · have hy' := uIcc_of_le h ▸ hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy'.1), abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hy'.2]
  · have hy' := uIcc_of_ge h ▸ hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy'.2), abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hy'.1]

/-- Integral representation of the linear sensitivity ODE `y' = df_x * y + c * ψ` with `y 0 = 0`.
-/
lemma linearSensitivity_integral_eq {T c : ℝ} (hT : 0 ≤ T) {df_x ψ : ℝ → ℝ}
    (hdf_x : ContinuousOn df_x (Icc 0 T)) (hψ : Continuous ψ) :
    let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)
    let y : ℝ → ℝ := fun t ↦ c * μ t * ∫ s in (0 : ℝ)..t, (μ s)⁻¹ * ψ s
    ContinuousOn y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, y t = ∫ s in (0 : ℝ)..t, (df_x s * y s + c * ψ s) := by
  intro μ y
  have hμ : ContinuousOn μ (Icc 0 T) := continuousOn_exp_integral hT hdf_x
  have hψp : ContinuousOn (fun u ↦ (μ u)⁻¹ * ψ u) (Icc 0 T) :=
    (hμ.inv₀ fun _ _ ↦ (Real.exp_pos _).ne').mul hψ.continuousOn
  have hyc : ContinuousOn y (Icc 0 T) := (continuousOn_const.mul hμ).mul
    (uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval'
      (uIcc_of_le hT ▸ hψp).intervalIntegrable left_mem_uIcc)
  refine ⟨hyc, fun t ht ↦ ?_⟩
  have hdrv : ∀ s ∈ Ioo (min 0 t) (max 0 t) \ ((∅ : Finset ℝ) : Set ℝ),
      HasDerivAt y (df_x s * y s + c * ψ s) s := fun s hs ↦ by
    rw [min_eq_left ht.1, max_eq_right ht.1] at hs
    have hs0 : s ∈ Ioo 0 T \ ((∅ : Finset ℝ) : Set ℝ) := ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, by simp⟩
    have hd1 := hasDerivAt_integral_Ioo hT (uIcc_of_le hT ▸ hdf_x).intervalIntegrable
      (hdf_x.mono (sdiff_subset.trans Ioo_subset_Icc_self)) hs0
    have hd2 := hasDerivAt_integral_Ioo hT (uIcc_of_le hT ▸ hψp).intervalIntegrable
      (hψp.mono (sdiff_subset.trans Ioo_subset_Icc_self)) hs0
    convert (hd1.exp.const_mul c).fun_mul hd2 using 1
    dsimp only [y, μ]; linear_combination -(c * ψ s) * mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (uIcc_of_le ht.1 ▸ hyc.mono (Icc_subset_Icc_right ht.2)) hdrv
    (uIcc_of_le ht.1 ▸ ((hdf_x.mul hyc).add (continuousOn_const.mul hψ.continuousOn)).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hy0 : y 0 = 0 := by simp [y]
  linarith

/-- Uniform bound on a continuous function over the compact tube around `x_star` crossed with
`[hMin, hMax]`. -/
lemma tube_deriv_bounds {T hMin hMax r_x : ℝ} {U_x : Set ℝ} {x_star : ℝ → ℝ}
    (hx_cont : ContinuousOn x_star (Icc 0 T))
    (hTube_sub : ∀ t ∈ Icc 0 T, Icc (x_star t - r_x) (x_star t + r_x) ⊆ U_x)
    {g : ℝ → ℝ → ℝ → ℝ} (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax)) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x),
      ∀ v ∈ Icc hMin hMax, |g t y v| ≤ M := by
  let K0 : Set ((ℝ × ℝ) × ℝ) := (Icc 0 T ×ˢ Icc (-r_x) r_x) ×ˢ Icc hMin hMax
  have hfst : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) K0 :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hmap : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, x_star q.1.1 + q.1.2, q.2)) K0 :=
    hfst.prodMk (((hx_cont.comp hfst fun _ hq ↦ hq.1.1).add
      (continuous_snd.comp continuous_fst).continuousOn).prodMk continuousOn_snd)
  obtain ⟨M₀, hM₀⟩ := (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image_of_continuousOn
    hmap).exists_bound_of_continuousOn (hg.mono <| by
      rintro _ ⟨⟨⟨t, z⟩, v⟩, ⟨⟨ht, hz⟩, hv⟩, rfl⟩
      exact ⟨ht, hTube_sub t ht ⟨by linarith [hz.1], by linarith [hz.2]⟩, hv⟩)
  exact ⟨max M₀ 0, le_max_right _ _, fun t ht y hy v hv ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ (t, y, v) ⟨((t, y - x_star t), v),
      ⟨⟨ht, by linarith [hy.1], by linarith [hy.2]⟩, hv⟩, by simp⟩).trans (le_max_left _ _)⟩

/-- Piecewise continuity and interval integrability of `t ↦ F_i t (x t) (u t)` inside the tube. -/
lemma intervalIntegrable_box_comp {T hMin hMax r_x : ℝ} (hT : 0 ≤ T) {U_x : Set ℝ}
    {F_i : ℝ → ℝ → ℝ → ℝ} {x_star x u : ℝ → ℝ} {F_u : Finset ℝ}
    (hTube_sub : ∀ t ∈ Icc 0 T, Icc (x_star t - r_x) (x_star t + r_x) ⊆ U_x)
    (hF : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_i p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hx_star : ContinuousOn x_star (Icc 0 T)) (hx : ContinuousOn x (Icc 0 T))
    (hx_in : ∀ t ∈ Icc 0 T, x t ∈ Icc (x_star t - r_x) (x_star t + r_x))
    (hu : ContinuousOn u (Icc 0 T \ (F_u : Set ℝ))) (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ Icc hMin hMax) :
    ContinuousOn (fun t ↦ F_i t (x t) (u t)) (Ioo 0 T \ (F_u : Set ℝ)) ∧
      IntervalIntegrable (fun t ↦ F_i t (x t) (u t)) volume 0 T := by
  have hc : ContinuousOn (fun t ↦ F_i t (x t) (u t)) (Ioo 0 T \ (F_u : Set ℝ)) :=
    hF.comp ((continuousOn_id.mono (sdiff_subset.trans Ioo_subset_Icc_self)).prodMk
      ((hx.mono (sdiff_subset.trans Ioo_subset_Icc_self)).prodMk
        (hu.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)))) fun t ht ↦
      ⟨Ioo_subset_Icc_self ht.1, hTube_sub t (Ioo_subset_Icc_self ht.1)
        (hx_in t (Ioo_subset_Icc_self ht.1)), hu_mem t (Ioo_subset_Icc_self ht.1)⟩
  obtain ⟨B₀, -, hB₀⟩ := tube_deriv_bounds hx_star hTube_sub hF
  exact ⟨hc, (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (integrableOn_of_continuousOn_sdiff_bounded hc (M := B₀) fun t ht ↦
      hB₀ t (Ioo_subset_Icc_self ht.1) (x t) (hx_in t (Ioo_subset_Icc_self ht.1))
        (u t) (hu_mem t (Ioo_subset_Icc_self ht.1)))⟩

/-- Strict positivity of `∫₀ᵀ μ_inv s * tentBump t₀ δ s ds` when `[t₀ - δ, t₀ + δ] ⊆ [0, T]`. -/
lemma intervalIntegral_pos_of_tent {T t₀ δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    {μ_inv : ℝ → ℝ} (hμ_inv : ContinuousOn μ_inv (Icc 0 T)) (hpos : ∀ s, 0 < μ_inv s)
    (hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc 0 T) :
    0 < ∫ s in (0 : ℝ)..T, μ_inv s * tentBump t₀ δ s := by
  have hc := hμ_inv.mul (continuous_tentBump t₀ δ).continuousOn
  have hp := intervalIntegral.integral_pos (by linarith) (hc.mono hsub)
    (fun s _ ↦ mul_nonneg (hpos s).le (tentBump_bounds t₀ hδ s).1)
    ⟨t₀, ⟨by linarith, by linarith⟩, mul_pos (hpos t₀) (by simp)⟩
  exact hp.trans_le (intervalIntegral.integral_mono_interval (hsub ⟨by linarith, by linarith⟩).1
    (by linarith) (hsub ⟨by linarith, by linarith⟩).2 ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun s _ ↦ mul_nonneg (hpos s).le (tentBump_bounds t₀ hδ s).1))
    (uIcc_of_le hT ▸ hc).intervalIntegrable)

/-- Mean-value remainder quotient `((g(aₙ, bₙ) - g(a*, bₙ)) - (aₙ - a*) dg(a*, b*)) / εₙ → 0`. -/
lemma mvt_quot_tendsto_zero {a_star b_star : ℝ} {a_seq b_seq ε_seq : ℕ → ℝ}
    {S : Set ℝ} {g dg : ℝ → ℝ → ℝ} {A_bnd : ℝ} (hA : 0 ≤ A_bnd) (hε_pos : ∀ n, 0 < ε_seq n)
    (ha_t : Tendsto a_seq atTop (𝓝 a_star)) (hb_t : Tendsto b_seq atTop (𝓝 b_star))
    (ha_b : ∀ n, |a_seq n - a_star| ≤ A_bnd * ε_seq n) {S_comp : Set (ℝ × ℝ)}
    (huc : UniformContinuousOn (fun q : ℝ × ℝ ↦ dg q.1 q.2) S_comp)
    (hseg : ∀ n, uIcc a_star (a_seq n) ⊆ S)
    (hdrv : ∀ n, ∀ y ∈ S, HasDerivAt (fun z ↦ g z (b_seq n)) (dg y (b_seq n)) y)
    (hp_mem : (a_star, b_star) ∈ S_comp)
    (hp_seq : ∀ n, ∀ y ∈ uIcc a_star (a_seq n), (y, b_seq n) ∈ S_comp) :
    Tendsto (fun n ↦ ((g (a_seq n) (b_seq n) - g a_star (b_seq n)) -
      (a_seq n - a_star) * dg a_star b_star) / ε_seq n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ξ hξ; let η := ξ / (A_bnd + 1)
  obtain ⟨ρ, hρ, huc'⟩ := Metric.uniformContinuousOn_iff.mp huc η (div_pos hξ (by positivity))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha_t ρ hρ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hb_t ρ hρ
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩; have hε := hε_pos n
  have hmvt := (convex_uIcc a_star (a_seq n)).norm_image_sub_le_of_norm_hasDerivWithin_le'
    (f := fun y ↦ g y (b_seq n)) (f' := fun y ↦ dg y (b_seq n)) (φ := dg a_star b_star) (C := η)
    (fun y hy ↦ (hdrv n y (hseg n hy)).hasDerivWithinAt) (fun y hy ↦ by
      have hda := Real.dist_eq (a_seq n) a_star ▸ hN₁ n (le_of_max_le_left hn)
      have hd : dist (y, b_seq n) (a_star, b_star) < ρ := by
        rw [Prod.dist_eq, Real.dist_eq]
        exact max_lt ((abs_sub_le_of_mem_uIcc hy).trans_lt hda) (hN₂ n (le_of_max_le_right hn))
      simpa only [Real.norm_eq_abs, Real.dist_eq] using
        (huc' (y, b_seq n) (hp_seq n y hy) (a_star, b_star) hp_mem hd).le)
    left_mem_uIcc right_mem_uIcc
  simp only [smul_eq_mul, Real.norm_eq_abs] at hmvt
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hε, div_lt_iff₀ hε]
  refine (hmvt.trans (mul_le_mul_of_nonneg_left (ha_b n) (by positivity))).trans_lt ?_
  rw [show η * (A_bnd * ε_seq n) = (ξ * A_bnd / (A_bnd + 1)) * ε_seq n by dsimp only [η]; ring]
  exact mul_lt_mul_of_pos_right (by rw [div_lt_iff₀ (by positivity)]; nlinarith [hξ]) hε

private lemma abs_integral_weighted_tent_sub_le {T t₀ δ γ B : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    {Φ μ_inv : ℝ → ℝ} (hμ_inv : ContinuousOn μ_inv (Icc 0 T)) (hpos : ∀ t, 0 < μ_inv t)
    (hΦ_ii : IntervalIntegrable (fun t ↦ Φ t * μ_inv t * tentBump t₀ δ t) volume 0 T)
    (hball : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), dist (Φ t) B < γ) :
    (B - γ) * (∫ t in (0 : ℝ)..T, μ_inv t * tentBump t₀ δ t) ≤
      (∫ t in (0 : ℝ)..T, Φ t * μ_inv t * tentBump t₀ δ t) ∧
    (∫ t in (0 : ℝ)..T, Φ t * μ_inv t * tentBump t₀ δ t) ≤
      (B + γ) * (∫ t in (0 : ℝ)..T, μ_inv t * tentBump t₀ δ t) := by
  have hb : IntervalIntegrable (fun t ↦ μ_inv t * tentBump t₀ δ t) volume 0 T :=
    (uIcc_of_le hT ▸ (hμ_inv.mul (continuous_tentBump t₀ δ).continuousOn)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine ⟨intervalIntegral.integral_mono_on hT (hb.const_mul _) hΦ_ii fun t _ ↦ ?_,
    intervalIntegral.integral_mono_on hT hΦ_ii (hb.const_mul _) fun t _ ↦ ?_⟩ <;>
  · by_cases ht : t ∈ Icc (t₀ - δ) (t₀ + δ)
    · have hd := Real.dist_eq (Φ t) B ▸ hball t ht
      nlinarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2,
        mul_nonneg (hpos t).le (tentBump_bounds t₀ hδ t).1]
    · rw [tentBump_eq_zero_of_notMem t₀ hδ ht, mul_zero, mul_zero, mul_zero]

/-- Integration-by-parts reduction turning the two-bump linear first-variation inequality into
`coordinationFun t₁ - γ ≤ coordinationFun t₂ + γ`. -/
lemma two_bump_ibp_ineq {T t₁ t₂ δ γ M_F : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hM_F : 0 ≤ M_F)
    {dF_u dF_x df_x : ℝ → ℝ} {F_u : Finset ℝ}
    (hμ_cont : ContinuousOn (fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)) (Icc 0 T))
    (hdF_x_cont : ContinuousOn dF_x (Icc 0 T \ (F_u : Set ℝ)))
    (hdF_u_cont : ContinuousOn dF_u (Icc 0 T \ (F_u : Set ℝ)))
    (hdF_x_bdd : ∀ t ∈ Icc 0 T, |dF_x t| ≤ M_F) (hdF_u_bdd : ∀ t ∈ Icc 0 T, |dF_u t| ≤ M_F)
    (hI₁_sub : Icc (t₁ - δ) (t₁ + δ) ⊆ Icc 0 T) (hI₂_sub : Icc (t₂ - δ) (t₂ + δ) ⊆ Icc 0 T)
    (hball₁ : ∀ t ∈ Icc (t₁ - δ) (t₁ + δ), dist (coordinationFun dF_u dF_x df_x t)
      (coordinationFun dF_u dF_x df_x t₁) < γ)
    (hball₂ : ∀ t ∈ Icc (t₂ - δ) (t₂ + δ), dist (coordinationFun dF_u dF_x df_x t)
      (coordinationFun dF_u dF_x df_x t₂) < γ)
    (hle : let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)
      let μ_inv : ℝ → ℝ := fun t ↦ (μ t)⁻¹
      let r : ℝ := (∫ s in (0 : ℝ)..T, μ_inv s * tentBump t₁ δ s) /
        (∫ s in (0 : ℝ)..T, μ_inv s * tentBump t₂ δ s)
      let y₁ : ℝ → ℝ := fun t ↦ -μ t * ∫ s in (0 : ℝ)..t, μ_inv s * tentBump t₁ δ s
      let y₂ : ℝ → ℝ := fun t ↦ μ t * ∫ s in (0 : ℝ)..t, μ_inv s * tentBump t₂ δ s
      (∫ t in (0 : ℝ)..T, dF_x t * (y₁ t + r * y₂ t) +
        dF_u t * (tentBump t₁ δ t - r * tentBump t₂ δ t)) ≤ 0) :
    coordinationFun dF_u dF_x df_x t₁ - γ ≤ coordinationFun dF_u dF_x df_x t₂ + γ := by
  let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)
  let μ_inv : ℝ → ℝ := fun t ↦ (μ t)⁻¹
  let ψ₁ := tentBump t₁ δ; let ψ₂ := tentBump t₂ δ
  let A₁ := ∫ s in (0 : ℝ)..T, μ_inv s * ψ₁ s; let A₂ := ∫ s in (0 : ℝ)..T, μ_inv s * ψ₂ s
  let r := A₁ / A₂; let Φ := coordinationFun dF_u dF_x df_x
  let y₁ : ℝ → ℝ := fun t ↦ -μ t * ∫ s in (0 : ℝ)..t, μ_inv s * ψ₁ s
  let y₂ : ℝ → ℝ := fun t ↦ μ t * ∫ s in (0 : ℝ)..t, μ_inv s * ψ₂ s
  have hμ_inv_cont : ContinuousOn μ_inv (Icc 0 T) := hμ_cont.inv₀ fun _ _ ↦ (Real.exp_pos _).ne'
  have hμ_inv_pos : ∀ s, 0 < μ_inv s := fun s ↦ inv_pos.mpr (Real.exp_pos _)
  have hA₁_pos : 0 < A₁ := intervalIntegral_pos_of_tent hT.le hδ hμ_inv_cont hμ_inv_pos hI₁_sub
  have hA₂_pos : 0 < A₂ := intervalIntegral_pos_of_tent hT.le hδ hμ_inv_cont hμ_inv_pos hI₂_sub
  have hdF_x_int : IntegrableOn dF_x (Icc 0 T) := integrableOn_of_continuousOn_sdiff_bounded
    (hdF_x_cont.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self))
    fun t ht ↦ hdF_x_bdd t (Ioo_subset_Icc_self ht.1)
  have hdF_u_int : IntervalIntegrable dF_u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (integrableOn_of_continuousOn_sdiff_bounded
        (hdF_u_cont.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self))
        fun t ht ↦ hdF_u_bdd t (Ioo_subset_Icc_self ht.1))
  let I_fn : ℝ → ℝ := fun t ↦ ∫ v in (0 : ℝ)..t, dF_x v * μ v
  have hIμ_ii : IntervalIntegrable (fun t ↦ dF_x t * μ t) volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hdF_x_int).mul_continuousOn
      (uIcc_of_le hT.le ▸ hμ_cont)
  have hI_cont : ContinuousOn I_fn (Icc 0 T) := uIcc_of_le hT.le ▸
    intervalIntegral.continuousOn_primitive_interval' hIμ_ii left_mem_uIcc
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, μ_inv s * (ψ₁ s - r * ψ₂ s)
  have hψ_diff_c : ContinuousOn (fun s ↦ ψ₁ s - r * ψ₂ s) (Icc 0 T) :=
    ((continuous_tentBump t₁ δ).sub (continuous_const.mul (continuous_tentBump t₂ δ))).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 T) := uIcc_of_le hT.le ▸
    intervalIntegral.continuousOn_primitive_interval'
      (uIcc_of_le hT.le ▸ (hμ_inv_cont.mul hψ_diff_c)).intervalIntegrable left_mem_uIcc
  have hψ_ii : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ μ_inv s * ψ₁ s) volume 0 t ∧
      IntervalIntegrable (fun s ↦ μ_inv s * (r * ψ₂ s)) volume 0 t := fun t ht ↦
    ⟨(uIcc_of_le ht.1 ▸ (hμ_inv_cont.mul (continuous_tentBump t₁ δ).continuousOn).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable,
     (uIcc_of_le ht.1 ▸ (hμ_inv_cont.mul
      (continuousOn_const.mul (continuous_tentBump t₂ δ).continuousOn)).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable⟩
  have hy_eq_g : ∀ t ∈ Icc 0 T, y₁ t + r * y₂ t = -μ t * g t := fun t ht ↦ by
    have hg_eq : g t = (∫ s in (0 : ℝ)..t, μ_inv s * ψ₁ s) -
        r * ∫ s in (0 : ℝ)..t, μ_inv s * ψ₂ s := by
      dsimp only [g]
      rw [show (fun s ↦ μ_inv s * (ψ₁ s - r * ψ₂ s)) =
          fun s ↦ μ_inv s * ψ₁ s - μ_inv s * (r * ψ₂ s) by funext s; ring,
        intervalIntegral.integral_sub (hψ_ii t ht).1 (hψ_ii t ht).2,
        ← intervalIntegral.integral_const_mul]
      exact congrArg (_ - ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    dsimp only [y₁, y₂]; rw [hg_eq]; ring
  have hg_T : g T = 0 := by
    have htT := hψ_ii T (right_mem_Icc.mpr hT.le); dsimp only [g]
    rw [show (fun s ↦ μ_inv s * (ψ₁ s - r * ψ₂ s)) =
        fun s ↦ μ_inv s * ψ₁ s - μ_inv s * (r * ψ₂ s) by funext s; ring,
      intervalIntegral.integral_sub htT.1 htT.2,
      show (∫ s in (0 : ℝ)..T, μ_inv s * (r * ψ₂ s)) = r * ∫ s in (0 : ℝ)..T, μ_inv s * ψ₂ s by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    dsimp only [r, A₁, A₂]; rw [div_mul_cancel₀ _ hA₂_pos.ne', sub_self]
  have hIg2_ii : IntervalIntegrable (fun t ↦ I_fn t * (μ_inv t * (ψ₁ t - r * ψ₂ t))) volume 0 T :=
    (uIcc_of_le hT.le ▸ (hI_cont.mul (hμ_inv_cont.mul hψ_diff_c))).intervalIntegrable
  have hIg_ibp : (∫ t in (0 : ℝ)..T, dF_x t * μ t * g t) +
      ∫ t in (0 : ℝ)..T, I_fn t * (μ_inv t * (ψ₁ t - r * ψ₂ t)) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      (uIcc_of_le hT.le ▸ (hI_cont.mul hg_cont)) (F := F_u) (fun t ht ↦ by
        rw [min_eq_left hT.le, max_eq_right hT.le] at ht
        exact (hasDerivAt_integral_Ioo hT.le hIμ_ii
          ((hdF_x_cont.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)).mul
            (hμ_cont.mono (sdiff_subset.trans Ioo_subset_Icc_self))) ht).fun_mul
          (hasDerivAt_integral_Ioo hT.le (uIcc_of_le hT.le ▸
            (hμ_inv_cont.mul hψ_diff_c)).intervalIntegrable
            ((hμ_inv_cont.mul hψ_diff_c).mono (sdiff_subset.trans Ioo_subset_Icc_self)) ht))
      ((hIμ_ii.mul_continuousOn (uIcc_of_le hT.le ▸ hg_cont)).add hIg2_ii)
    have h0 : I_fn 0 * g 0 = 0 := by simp [I_fn, g]
    have hT0 : I_fn T * g T = 0 := by rw [hg_T, mul_zero]
    have hadd := intervalIntegral.integral_add
      (hIμ_ii.mul_continuousOn (uIcc_of_le hT.le ▸ hg_cont)) hIg2_ii
    dsimp only [Pi.mul_apply] at hftc; linarith
  have h1 : IntervalIntegrable (fun t ↦ dF_x t * (y₁ t + r * y₂ t)) volume 0 T :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hdF_x_int).mul_continuousOn
      (uIcc_of_le hT.le ▸ (hμ_cont.neg.mul hg_cont))).congr (by
        rw [uIoc_of_le hT.le]; intro t ht
        change dF_x t * (-μ t * g t) = dF_x t * (y₁ t + r * y₂ t)
        rw [hy_eq_g t (Ioc_subset_Icc_self ht)])
  have h2 : IntervalIntegrable (fun t ↦ dF_u t * (ψ₁ t - r * ψ₂ t)) volume 0 T :=
    hdF_u_int.mul_continuousOn (uIcc_of_le hT.le ▸ hψ_diff_c)
  have hcongr : (∫ t in (0 : ℝ)..T, dF_x t * (y₁ t + r * y₂ t)) =
      -∫ t in (0 : ℝ)..T, dF_x t * μ t * g t := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [hy_eq_g t (uIcc_of_le hT.le ▸ ht)]; ring
  have hint1_eq : (∫ t in (0 : ℝ)..T, dF_x t * (y₁ t + r * y₂ t)) =
      ∫ t in (0 : ℝ)..T, I_fn t * (μ_inv t * (ψ₁ t - r * ψ₂ t)) := by linarith
  have hΦ_int_le : (∫ t in (0 : ℝ)..T, Φ t * μ_inv t * (ψ₁ t - r * ψ₂ t)) ≤ 0 := by
    rw [show (∫ t in (0 : ℝ)..T, Φ t * μ_inv t * (ψ₁ t - r * ψ₂ t)) =
        ∫ t in (0 : ℝ)..T, dF_x t * (y₁ t + r * y₂ t) + dF_u t * (ψ₁ t - r * ψ₂ t) from by
      rw [intervalIntegral.integral_add h1 h2, hint1_eq, ← intervalIntegral.integral_add hIg2_ii h2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hcancel : μ t * μ_inv t = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
      simp only [Φ, coordinationFun_apply]; dsimp only [I_fn, μ_inv, μ]
      linear_combination (dF_u t * (ψ₁ t - r * ψ₂ t)) * hcancel]
    exact hle
  have hΦ_cont : ContinuousOn Φ (Icc 0 T \ (F_u : Set ℝ)) :=
    (hdF_u_cont.mul (hμ_cont.mono sdiff_subset)).add (hI_cont.mono sdiff_subset)
  have hΦ_ii0 : IntervalIntegrable Φ volume 0 T := by
    obtain ⟨B_I, hB_I⟩ := isCompact_Icc.exists_bound_of_continuousOn hI_cont
    obtain ⟨B_μ, hB_μ⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ_cont
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (integrableOn_of_continuousOn_sdiff_bounded
        (hΦ_cont.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self))
        (M := M_F * max B_μ 0 + max B_I 0) fun t ht ↦ ?_)
    have htI := Ioo_subset_Icc_self ht.1
    have hμ_b : |μ t| ≤ max B_μ 0 := by
      simpa only [Real.norm_eq_abs] using (hB_μ t htI).trans (le_max_left _ _)
    have hI_b : |I_fn t| ≤ max B_I 0 := by
      simpa only [Real.norm_eq_abs] using (hB_I t htI).trans (le_max_left _ _)
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_mul (dF_u t) (μ t)).symm ▸ mul_le_mul (hdF_u_bdd t htI) hμ_b (abs_nonneg _) hM_F)
      hI_b)
  have h1_int := (hΦ_ii0.mul_continuousOn (uIcc_of_le hT.le ▸ hμ_inv_cont)).mul_continuousOn
    (uIcc_of_le hT.le ▸ (continuous_tentBump t₁ δ).continuousOn (s := Icc 0 T))
  have h2_int := (hΦ_ii0.mul_continuousOn (uIcc_of_le hT.le ▸ hμ_inv_cont)).mul_continuousOn
    (uIcc_of_le hT.le ▸ (continuous_tentBump t₂ δ).continuousOn (s := Icc 0 T))
  have h1_ge := (abs_integral_weighted_tent_sub_le hT.le hδ hμ_inv_cont hμ_inv_pos h1_int hball₁).1
  have h2_le := (abs_integral_weighted_tent_sub_le hT.le hδ hμ_inv_cont hμ_inv_pos h2_int hball₂).2
  have hsplit_Φ : (∫ t in (0 : ℝ)..T, Φ t * μ_inv t * (ψ₁ t - r * ψ₂ t)) =
      (∫ t in (0 : ℝ)..T, Φ t * μ_inv t * ψ₁ t) -
        r * ∫ t in (0 : ℝ)..T, Φ t * μ_inv t * ψ₂ t := by
    rw [show (fun t ↦ Φ t * μ_inv t * (ψ₁ t - r * ψ₂ t)) =
        fun t ↦ Φ t * μ_inv t * ψ₁ t - r * (Φ t * μ_inv t * ψ₂ t) by funext t; ring,
      intervalIntegral.integral_sub h1_int (h2_int.const_mul r),
      intervalIntegral.integral_const_mul]
  rw [hsplit_Φ] at hΦ_int_le
  have hrmul := mul_le_mul_of_nonneg_left h2_le (div_pos hA₁_pos hA₂_pos).le
  have hrA : r * ((Φ t₂ + γ) * A₂) = (Φ t₂ + γ) * A₁ := by
    dsimp only [r]; field_simp [hA₂_pos.ne']
  exact le_of_mul_le_mul_right (h1_ge.trans (by linarith)) hA₁_pos

/-- Expresses `unidimCoordinationFun` via explicit partial-derivative functions on `[0, T]`. -/
lemma unidimCoordinationFun_eq_of_deriv {T hMin hMax : ℝ} {U_x : Set ℝ}
    {drift df_x_fun : ℝ → ℝ → ℝ}
    (hdrift_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, HasDerivAt (drift t) (df_x_fun t y) y)
    {F_i dF_x_fun dF_u_fun : ℝ → ℝ → ℝ → ℝ}
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun z ↦ F_i t z v) (dF_x_fun t y v) y)
    (hFu_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun w ↦ F_i t y w) (dF_u_fun t y v) v)
    {x_star u_star : ℝ → ℝ} (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x)
    (hu_mem : ∀ t ∈ Icc 0 T, u_star t ∈ Icc hMin hMax) {t : ℝ} (ht : t ∈ Icc 0 T) :
    unidimCoordinationFun F_i (fun τ y v ↦ drift τ y - v) x_star u_star t =
      coordinationFun (fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ))
        (fun v ↦ dF_x_fun v (x_star v) (u_star v))
        (fun z ↦ df_x_fun z (x_star z)) t := by
  have hdu := (hFu_deriv t ht (x_star t) (hx_mem t ht) (u_star t) (hu_mem t ht)).deriv
  have hdx_eq : ∀ v ∈ uIcc 0 t, deriv (fun y ↦ F_i v y (u_star v)) (x_star v) =
      dF_x_fun v (x_star v) (u_star v) := fun v hv ↦
    have hvI : v ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hv)
    (hFx_deriv v hvI (x_star v) (hx_mem v hvI) (u_star v) (hu_mem v hvI)).deriv
  have hdf_eq : ∀ z ∈ uIcc 0 t, deriv (fun y ↦ drift z y - u_star z) (x_star z) =
      df_x_fun z (x_star z) := fun z hz ↦
    have hzI : z ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hz)
    ((hdrift_deriv z hzI (x_star z) (hx_mem z hzI)).sub_const _).deriv
  simp only [unidimCoordinationFun_apply, coordinationFun_apply, hdu]
  rw [intervalIntegral.integral_congr hdf_eq]; congr 1
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  have hv_t : v ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hv
  rw [hdx_eq v hv, intervalIntegral.integral_congr fun z hz ↦ hdf_eq z
    (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right hv_t.2 (uIcc_of_le hv_t.1 ▸ hz))]

/-- Uniform tube bounds, piecewise continuity, and boundedness of `coordinationFun` along
`(x_star, u_star)`. -/
lemma unidimCoordinationFun_profiles {T hMin hMax : ℝ} (hT : 0 < T) {U_x : Set ℝ}
    (hU : IsOpen U_x) {df_x_fun : ℝ → ℝ → ℝ}
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df_x_fun q.1 q.2) (Icc 0 T ×ˢ U_x))
    {dF_x_fun dF_u_fun : ℝ → ℝ → ℝ → ℝ}
    (hdFx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hdFu_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    {x_star u_star : ℝ → ℝ} (hx_pw : TauCeti.IsPiecewiseC1On x_star 0 T)
    (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x) (hu_mem : ∀ t ∈ Icc 0 T, u_star t ∈ Icc hMin hMax)
    {F_u : Finset ℝ} (hu_cont : ContinuousOn u_star (Icc 0 T \ (F_u : Set ℝ))) :
    let dF_u := fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ)
    let dF_x := fun v ↦ dF_x_fun v (x_star v) (u_star v)
    let df_x := fun z ↦ df_x_fun z (x_star z)
    let Φ := coordinationFun dF_u dF_x df_x
    ∃ r_x L M_F : ℝ, 0 < r_x ∧ 0 ≤ L ∧ 0 ≤ M_F ∧
      (∀ t ∈ Icc 0 T, Icc (x_star t - r_x) (x_star t + r_x) ⊆ U_x) ∧
      (∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), |df_x_fun t y| ≤ L) ∧
      (∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), ∀ v ∈ Icc hMin hMax,
        |dF_x_fun t y v| ≤ M_F ∧ |dF_u_fun t y v| ≤ M_F) ∧
      ContinuousOn (fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)) (Icc 0 T) ∧
      ContinuousOn dF_x (Icc 0 T \ (F_u : Set ℝ)) ∧
      ContinuousOn dF_u (Icc 0 T \ (F_u : Set ℝ)) ∧
      ContinuousOn Φ (Icc 0 T \ (F_u : Set ℝ)) ∧
      ∃ B_Φ : ℝ, ∀ t ∈ Icc 0 T, |Φ t| ≤ B_Φ := by
  intro dF_u dF_x df_x Φ
  have hx_cont : ContinuousOn x_star (Icc 0 T) := uIcc_of_le hT.le ▸ hx_pw.continuousOn
  obtain ⟨r_x, hr_pos, hTube_sub⟩ := exists_radius_tube_subset_open hU hx_cont hx_mem
  obtain ⟨L, hL_nn, hL_bnd0⟩ := tube_deriv_bounds (hMin := 0) (hMax := 0)
    (g := fun t y _ ↦ df_x_fun t y) hx_cont hTube_sub
    (hdf_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      fun p (hp : p ∈ Icc 0 T ×ˢ U_x ×ˢ Icc (0 : ℝ) 0) ↦ ⟨hp.1, hp.2.1⟩)
  have hL_bnd : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), |df_x_fun t y| ≤ L :=
    fun t ht y hy ↦ hL_bnd0 t ht y hy 0 ⟨le_rfl, le_rfl⟩
  obtain ⟨M_Fx, hM_Fx_nn, hM_Fx⟩ := tube_deriv_bounds hx_cont hTube_sub hdFx_cont
  obtain ⟨M_Fu, hM_Fu_nn, hM_Fu⟩ := tube_deriv_bounds hx_cont hTube_sub hdFu_cont
  let M_F : ℝ := max M_Fx M_Fu
  have hdf_x_cont : ContinuousOn df_x (Icc 0 T) :=
    hdf_cont.comp (continuousOn_id.prodMk hx_cont) fun t ht ↦ ⟨ht, hx_mem t ht⟩
  let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)
  have hμ_cont : ContinuousOn μ (Icc 0 T) := continuousOn_exp_integral hT.le hdf_x_cont
  have hdF_x_cont : ContinuousOn dF_x (Icc 0 T \ (F_u : Set ℝ)) :=
    hdFx_cont.comp (continuousOn_id.prodMk ((hx_cont.mono sdiff_subset).prodMk hu_cont))
      fun t ht ↦ ⟨ht.1, hx_mem t ht.1, hu_mem t ht.1⟩
  have hdF_u_cont : ContinuousOn dF_u (Icc 0 T \ (F_u : Set ℝ)) :=
    hdFu_cont.comp (continuousOn_id.prodMk ((hx_cont.mono sdiff_subset).prodMk hu_cont))
      fun t ht ↦ ⟨ht.1, hx_mem t ht.1, hu_mem t ht.1⟩
  have hdF_x_int : IntegrableOn dF_x (Icc 0 T) := integrableOn_of_continuousOn_sdiff_bounded
    (hdF_x_cont.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)) fun t ht ↦
      hM_Fx t (Ioo_subset_Icc_self ht.1) (x_star t) ⟨by linarith, by linarith⟩
        (u_star t) (hu_mem t (Ioo_subset_Icc_self ht.1))
  let I_fn : ℝ → ℝ := fun t ↦ ∫ v in (0 : ℝ)..t, dF_x v * μ v
  have hI_cont : ContinuousOn I_fn (Icc 0 T) := uIcc_of_le hT.le ▸
    intervalIntegral.continuousOn_primitive_interval'
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hdF_x_int).mul_continuousOn
        (uIcc_of_le hT.le ▸ hμ_cont)) left_mem_uIcc
  have hΦ_cont : ContinuousOn Φ (Icc 0 T \ (F_u : Set ℝ)) :=
    (hdF_u_cont.mul (hμ_cont.mono sdiff_subset)).add (hI_cont.mono sdiff_subset)
  obtain ⟨B_I, hB_I⟩ := isCompact_Icc.exists_bound_of_continuousOn hI_cont
  obtain ⟨B_μ, hB_μ⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ_cont
  refine ⟨r_x, L, M_F, hr_pos, hL_nn, le_max_of_le_left hM_Fx_nn, hTube_sub, hL_bnd,
    fun t ht y hy v hv ↦ ⟨(hM_Fx t ht y hy v hv).trans (le_max_left _ _),
      (hM_Fu t ht y hy v hv).trans (le_max_right _ _)⟩,
    hμ_cont, hdF_x_cont, hdF_u_cont, hΦ_cont, M_Fu * max B_μ 0 + max B_I 0, fun t ht ↦ ?_⟩
  have hμ_b : |μ t| ≤ max B_μ 0 := by
    simpa only [Real.norm_eq_abs] using (hB_μ t ht).trans (le_max_left _ _)
  have hI_b : |I_fn t| ≤ max B_I 0 := by
    simpa only [Real.norm_eq_abs] using (hB_I t ht).trans (le_max_left _ _)
  have hu_b := hM_Fu t ht (x_star t) ⟨by linarith, by linarith⟩ (u_star t) (hu_mem t ht)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_mul (dF_u t) (μ t)).symm ▸ mul_le_mul hu_b hμ_b (abs_nonneg _) hM_Fu_nn) hI_b)

end AnalyticHelpers

end Papers.arxiv_2501_09452
