module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20065.Basic
public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity

/-!
# BMA Pole Localization for Starlike Mappings

This module formalizes Propositions 4.10 and 4.15 in Section 4 of Hugo Arbeláez, Martin Chuaqui,
Rodrigo Hernández, and Willy Sierra, *On the localization of the poles of the best Möbius
approximations of $f$* (`arXiv:2510.20065`), directly on the canonical `PaperLib` classes
`Complex.IsStarlikeOfOrder 0` and `Complex.IsStarlikeOfOrder (1 / 2)`, with equality
characterized via `Complex.rotatedKoebeFun` and the rotated order-`1/2` slit extremals.

## Main declarations

* `Papers.«arxiv-2510.20065».isStarlikeOfOrder_iff_re_mul_deriv_div_gt`,
  `Papers.«arxiv-2510.20065».isStarlikeOfOrder_zero_iff_re_pos`,
  `Papers.«arxiv-2510.20065».isStarlikeOfOrder_half_iff_re_pos`: bridges between
  `Complex.IsStarlikeOfOrder` and the pointwise condition `μ < (z * deriv f z / f z).re` away
  from the origin.
* `Papers.«arxiv-2510.20065».exists_eq_exp_mul_of_norm_deriv_eq_one_sub_norm_sq_div`: Schwarz–Pick
  rigidity lemma extracting a rotation `z ↦ exp (I * θ) * z` from equality at an interior point.
* `Papers.«arxiv-2510.20065».prop_4_10_starlike`,
  `Papers.«arxiv-2510.20065».prop_4_10_starlike_eq_iff`: sharp bound
  `(1 - ‖z‖ ^ 2) / (2 + ‖z‖) ≤ ‖bmaPole f z - z‖` for `Complex.IsStarlikeOfOrder 0` and rigidity
  characterization via `Complex.rotatedKoebeFun`.
* `Papers.«arxiv-2510.20065».prop_4_15_starlike_half`,
  `Papers.«arxiv-2510.20065».prop_4_15_starlike_half_eq_iff`: sharp bound
  `1 - ‖z‖ ≤ ‖bmaPole f z - z‖` for `Complex.IsStarlikeOfOrder (1 / 2)` and rigidity.

## Source correspondence

Corresponds to `BMA-Polos_1.tex` (Section 4, lines 463–494 and
551–576):

* Proposition 4.10 (`\label{Starlike}`, `\label{Prstarlike}`): `prop_4_10_starlike`,
  `prop_4_10_starlike_eq_iff`.
* Proposition 4.15 (`\label{star1}`): `prop_4_15_starlike_half`, `prop_4_15_starlike_half_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology Filter

/-! ### Bridges to `Complex.IsStarlikeOfOrder` -/

section Bridges

/-- For `μ < 1`, a function `f` belongs to `Complex.IsStarlikeOfOrder μ` if and only if it is
normalized analytic (`Complex.IsNormalizedAnalytic`), vanishes nowhere on
`Metric.ball (0 : ℂ) 1 \ {0}`, and satisfies `μ < (z * deriv f z / f z).re` for all nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isStarlikeOfOrder_iff_re_mul_deriv_div_gt {μ : ℝ} (hμ : μ < 1) {f : ℂ → ℂ} :
    Complex.IsStarlikeOfOrder μ f ↔
      Complex.IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → μ < (z * deriv f z / f z).re := by
  constructor
  · intro hf
    have hfA : Complex.IsNormalizedAnalytic f :=
      Complex.isNormalizedHolomorphicOn_ball_iff.mp hf.1
    refine ⟨hfA, fun z hz hz0 ↦ ?_, fun z hz hz0 ↦ ?_⟩
    · rw [hfA.eq_mul_dslope z]
      exact mul_ne_zero hz0 (hf.2.1 z hz)
    · have hfz : f z ≠ 0 := by
        rw [hfA.eq_mul_dslope z]
        exact mul_ne_zero hz0 (hf.2.1 z hz)
      rw [← Complex.logDerivNormalized_eq_mul_deriv_div
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0 hfz]
      exact hf.2.2 z hz
  · rintro ⟨hfA, _, hre⟩
    exact hfA.isStarlikeOfOrder_of_re_mul_deriv_div_gt hμ fun z hz hz0 _ ↦ hre z hz hz0

/-- Characterization of `Complex.IsStarlikeOfOrder 0` in terms of `0 < (z * deriv f z / f z).re`
on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem isStarlikeOfOrder_zero_iff_re_pos {f : ℂ → ℂ} :
    Complex.IsStarlikeOfOrder 0 f ↔
      Complex.IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv f z / f z).re :=
  isStarlikeOfOrder_iff_re_mul_deriv_div_gt zero_lt_one

/-- Characterization of `Complex.IsStarlikeOfOrder (1 / 2)` in terms of
`0 < (2 * z * deriv f z / f z - 1).re` on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem isStarlikeOfOrder_half_iff_re_pos {f : ℂ → ℂ} :
    Complex.IsStarlikeOfOrder (1 / 2) f ↔
      Complex.IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (2 * z * deriv f z / f z - 1).re := by
  rw [isStarlikeOfOrder_iff_re_mul_deriv_div_gt (by norm_num : (1 / 2 : ℝ) < 1)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₃_congr fun z _ _ ↦ ?_
  have hre : (2 * z * deriv f z / f z - 1).re = 2 * (z * deriv f z / f z).re - 1 := by
    have h2eq : (2 : ℂ) * z * deriv f z / f z - 1 =
        ((2 : ℝ) : ℂ) * (z * deriv f z / f z) - 1 := by
      norm_num; ring
    rw [h2eq, sub_re, one_re, Complex.re_ofReal_mul]
  rw [hre]
  constructor <;> intro h <;> linarith

end Bridges

/-! ### Schwarz–Pick rigidity and analytic helpers -/

section Helpers

/-- **Schwarz–Pick rigidity**: if a Schwarz map `w` (`Complex.IsSchwarzMap w`) attains equality in
the Schwarz–Pick derivative bound at an interior point `z₀ ∈ Metric.ball (0 : ℂ) 1`, then `w` is a
rotation `z ↦ exp (I * θ) * z` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_eq_exp_mul_of_norm_deriv_eq_one_sub_norm_sq_div {w : ℂ → ℂ}
    (hw : Complex.IsSchwarzMap w) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (heq : ‖deriv w z₀‖ = (1 - ‖w z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2)) :
    ∃ θ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, w z = Complex.exp (Complex.I * (θ : ℂ)) * z := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hwz₀_lt : ‖w z₀‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hz₀)
  have hden_z : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have hden_w : 0 < 1 - ‖w z₀‖ ^ 2 := by nlinarith [norm_nonneg (w z₀)]
  obtain ⟨hg_diff, hg_maps, hg0⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate
      hw.differentiableOn hw.mapsTo hz₀_lt
  have hg_closed : MapsTo (TauCeti.schwarzPickConjugate w z₀)
      (Metric.ball (0 : ℂ) 1) (Metric.closedBall (TauCeti.schwarzPickConjugate w z₀ 0) 1) := by
    rw [hg0]
    exact fun ξ hξ ↦ ball_subset_closedBall (hg_maps hξ)
  have hw_at : HasDerivAt w (deriv w z₀) z₀ :=
    (hw.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
  have hp_outer : (1 : ℂ) - starRingEnd ℂ (w z₀) * w z₀ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hwz₀_lt.le hwz₀_lt
  have hdg0_deriv := (TauCeti.hasDerivAt_schwarzPickConjugate_zero hp_outer hw_at).deriv
  have hdslope_g0 : ‖dslope (TauCeti.schwarzPickConjugate w z₀) 0 0‖ = 1 / 1 := by
    rw [dslope_same, hdg0_deriv, norm_div, norm_mul,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz₀_lt.le,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hwz₀_lt.le,
      heq, div_one, div_mul_cancel₀ _ hden_z.ne', div_self hden_w.ne']
  have hg_aff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg_diff hg_closed
    (mem_ball_self zero_lt_one) hdslope_g0
  have hneg_z₀ : -z₀ ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz₀
  have hg_neg : TauCeti.schwarzPickConjugate w z₀ (-z₀) = -w z₀ := by
    rw [TauCeti.schwarzPickConjugate_def]
    simp [hw.map_zero]
  have haff_neg := hg_aff hneg_z₀
  rw [hg_neg, hg0] at haff_neg
  simp only [zero_add, sub_zero, smul_eq_mul] at haff_neg
  have hwz₀_eq : w z₀ = dslope (TauCeti.schwarzPickConjugate w z₀) 0 0 * z₀ := by
    linear_combination -haff_neg
  have hnorm_wz₀ : ‖w z₀‖ = ‖z₀‖ := by
    have hd1 : ‖dslope (TauCeti.schwarzPickConjugate w z₀) 0 0‖ = 1 := by simpa using hdslope_g0
    rw [hwz₀_eq, norm_mul, hd1, one_mul]
  have hw_closed : MapsTo w (Metric.ball (0 : ℂ) 1) (Metric.closedBall (w 0) 1) := by
    rw [hw.map_zero]
    exact fun z hz ↦ ball_subset_closedBall (hw.mapsTo hz)
  have hdslope_w : ‖dslope w 0 z₀‖ = 1 / 1 := by
    rw [div_one]
    by_cases hz0 : z₀ = 0
    · subst hz0
      rw [dslope_same, heq]
      simp [hw.map_zero]
    · rw [dslope_of_ne w hz0, slope_def_field, hw.map_zero, sub_zero, sub_zero, norm_div,
        hnorm_wz₀, div_self (norm_ne_zero_iff.mpr hz0)]
  have hw_aff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hw.differentiableOn hw_closed
    hz₀ hdslope_w
  set C : ℂ := dslope w 0 z₀
  have hC_norm : ‖C‖ = 1 := by simpa [C] using hdslope_w
  refine ⟨Complex.arg C, fun z hz ↦ ?_⟩
  have hz_eq := hw_aff hz
  dsimp only at hz_eq
  rw [hw.map_zero, zero_add, sub_zero, smul_eq_mul, mul_comm] at hz_eq
  have hC_exp : Complex.exp (Complex.I * (Complex.arg C : ℂ)) = C := by
    have h := Complex.norm_mul_exp_arg_mul_I C
    rw [hC_norm, ofReal_one, one_mul, mul_comm] at h
    exact h
  rw [hC_exp]
  exact hz_eq

private lemma one_sub_mul_mem_slitPlane {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - c * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hcz : (c * z).re ≤ ‖c * z‖ := Complex.re_le_norm _
  rw [norm_mul] at hcz
  have h1 : ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
  simp only [sub_re, one_re]
  linarith

private lemma hasDerivAt_one_sub_mul (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z :=
  ((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul c)).congr_deriv (by ring)

private lemma isConst_of_deriv_eq_zero_off_zero {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hH_off : ∀ u ∈ Metric.ball (0 : ℂ) 1, u ≠ 0 → deriv H u = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : H z = H 0 := by
  have hcont : ContinuousAt (deriv H) 0 :=
    (hH_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).deriv
      |>.differentiableAt.continuousAt
  let seq : ℕ → ℂ := fun n ↦ ((1 / (((n + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ)
  have hlim : Tendsto seq atTop (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hev : ∀ᶠ n in atTop, deriv H (seq n) = 0 := Filter.Eventually.of_forall fun n ↦ by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hmem : seq n ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_lt_one hn_pos]
      exact lt_add_of_pos_left 1 (by positivity)
    exact hH_off (seq n) hmem (Complex.ofReal_ne_zero.mpr (by positivity))
  have hd0 : deriv H 0 = 0 := tendsto_nhds_unique (hcont.tendsto.comp hlim)
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hH_diff (fun u hu ↦ by by_cases hu0 : u = 0 <;> [exact hu0 ▸ hd0; exact hH_off u hu hu0])
    hz (mem_ball_self zero_lt_one)

private lemma eq_at_zero_of_mul_eqOn_ball {g₁ g₂ : ℂ → ℂ}
    (hg₁ : DifferentiableAt ℂ g₁ 0) (hg₂ : DifferentiableAt ℂ g₂ 0)
    (heq : ∀ u ∈ Metric.ball (0 : ℂ) 1, u * g₁ u = u * g₂ u) : g₁ 0 = g₂ 0 := by
  have hev : (fun u : ℂ ↦ u * g₁ u) =ᶠ[𝓝 (0 : ℂ)] (fun u : ℂ ↦ u * g₂ u) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with u hu; exact heq u hu
  have hd₁ : HasDerivAt (fun u : ℂ ↦ u * g₁ u) (1 * g₁ 0 + (0 : ℂ) * deriv g₁ 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).fun_mul hg₁.hasDerivAt
  have hd₂ : HasDerivAt (fun u : ℂ ↦ u * g₂ u) (1 * g₂ 0 + (0 : ℂ) * deriv g₂ 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).fun_mul hg₂.hasDerivAt
  simpa using hd₁.unique (hd₂.congr_of_eventuallyEq hev)

end Helpers

/-! ### Proposition 4.10: Normalized Starlike Mappings (`Complex.IsStarlikeOfOrder 0`) -/

section Prop410

private lemma starlike_schwarz_rep {f : ℂ → ℂ} (hf : Complex.IsStarlikeOfOrder 0 f) :
    ∃ w : ℂ → ℂ, Complex.IsSchwarzMap w ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z / dslope f 0 z = (1 + w z) / (1 - w z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        z * preSchwarzian f z = 2 * (z * deriv w z + w z + w z ^ 2) / (1 - w z ^ 2)) := by
  have hf_sch : Complex.IsSchlicht f := hf.isSchlicht le_rfl
  have hfA : Complex.IsNormalizedAnalytic f := hf_sch.isNormalizedAnalytic
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)
  have hg_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball (0 : ℂ) 1) :=
    hfA.differentiableOn_dslope
  have hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦
    hf_sch.dslope_ne_zero hz
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  have hp_car : Complex.IsNormalizedCaratheodory p := by
    simpa [p] using hf.isNormalizedCaratheodory
  obtain ⟨w, hw_diff, hw0, hw_norm, hp_eq⟩ :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mp hp_car
  have hw_maps : MapsTo w (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ mem_ball_zero_iff.mpr ((hw_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))
  have hp_diff : DifferentiableOn ℂ p (Metric.ball (0 : ℂ) 1) :=
    Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self zero_lt_one)
      hfA.differentiableOn hg_ne
  have hquo_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z / dslope f 0 z = (1 + w z) / (1 - w z) :=
    fun z hz ↦ by
      rw [← hf_sch.logDerivNormalized_eq_deriv_div_dslope hz]
      exact hp_eq z hz
  refine ⟨w, Complex.isSchwarzMap_iff.mpr ⟨hw_diff, hw_maps, hw0⟩, hquo_eq, fun u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp [hw0]
  · have hwu_lt : ‖w u‖ < 1 := mem_ball_zero_iff.mp (hw_maps hu)
    have h1wu : 1 - w u ≠ 0 := (isUnit_one_sub_of_norm_lt_one hwu_lt).ne_zero
    have h1pwu : 1 + w u ≠ 0 := by
      have h := (isUnit_one_sub_of_norm_lt_one (x := -w u) (by simpa using hwu_lt)).ne_zero
      simpa [sub_neg_eq_add] using h
    have h1wsq : 1 - w u ^ 2 ≠ 0 := by
      rw [show 1 - w u ^ 2 = (1 - w u) * (1 + w u) by ring]
      exact mul_ne_zero h1wu h1pwu
    have hfu_ne : f u ≠ 0 := by
      rw [hfA.eq_mul_dslope u]; exact mul_ne_zero hu0 (hg_ne u hu)
    have hp_u : u * deriv f u = f u * p u := by
      dsimp [p]
      rw [hf_sch.logDerivNormalized_eq_mul_deriv_div hu hu0]
      field_simp [hfu_ne]
    have hev : (fun ξ : ℂ ↦ ξ * deriv f ξ) =ᶠ[𝓝 u] (fun ξ : ℂ ↦ f ξ * p ξ) := by
      filter_upwards [isOpen_ball.mem_nhds hu, isOpen_ne.mem_nhds hu0] with ξ hξ hξ0
      have hfξ_ne : f ξ ≠ 0 := by
        rw [hfA.eq_mul_dslope ξ]; exact mul_ne_zero hξ0 (hg_ne ξ hξ)
      dsimp [p]
      rw [hf_sch.logDerivNormalized_eq_mul_deriv_div hξ hξ0]
      field_simp [hfξ_ne]
    have hd_lhs : HasDerivAt (fun ξ : ℂ ↦ ξ * deriv f ξ)
        (1 * deriv f u + u * iteratedDeriv 2 f u) u := by
      have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f u) u := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hf_an u hu).deriv.differentiableAt.hasDerivAt
      exact (hasDerivAt_id u).fun_mul hd2
    have hd_rhs : HasDerivAt (fun ξ : ℂ ↦ f ξ * p ξ) (deriv f u * p u + f u * deriv p u) u :=
      (hf_an u hu).differentiableAt.hasDerivAt.fun_mul
        (hp_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have hderiv_eq : deriv f u + u * iteratedDeriv 2 f u = deriv f u * p u + f u * deriv p u := by
      simpa using hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
    have hdp_eq : deriv p u = 2 * deriv w u / (1 - w u) ^ 2 := by
      have hev_p : p =ᶠ[𝓝 u] fun ξ : ℂ ↦ (1 + w ξ) / (1 - w ξ) := by
        filter_upwards [isOpen_ball.mem_nhds hu] with ξ hξ; exact hp_eq ξ hξ
      rw [hev_p.deriv_eq]
      have hw_at := (hw_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
      have hnum : HasDerivAt (fun ξ : ℂ ↦ 1 + w ξ) (deriv w u) u := by
        simpa using (hasDerivAt_const u (1 : ℂ)).fun_add hw_at
      have hden : HasDerivAt (fun ξ : ℂ ↦ 1 - w ξ) (-deriv w u) u := by
        simpa using (hasDerivAt_const u (1 : ℂ)).fun_sub hw_at
      rw [(hnum.fun_div hden h1wu).deriv]; ring
    have hpu_val : p u = (1 + w u) / (1 - w u) := hp_eq u hu
    have hp_ne : p u ≠ 0 := by rw [hpu_val]; exact div_ne_zero h1pwu h1wu
    have hfu_val : f u = u * deriv f u / p u := by
      field_simp [hp_ne, hfu_ne] at hp_u ⊢; linear_combination -hp_u
    have hdf_ne : deriv f u ≠ 0 := hf.deriv_ne_zero le_rfl hu
    have hdiv_df := congrArg (· / deriv f u) hderiv_eq
    rw [add_div, div_self hdf_ne, mul_div_assoc, ← preSchwarzian_apply,
      add_div, hfu_val, hpu_val, hdp_eq] at hdiv_df
    have hmul_eq : (1 + u * preSchwarzian f u) * deriv f u =
        deriv f u * ((1 + w u) / (1 - w u) +
          (u / ((1 + w u) / (1 - w u))) * (2 * deriv w u / (1 - w u) ^ 2)) := by
      have hdiv_df' : 1 + u * preSchwarzian f u =
          deriv f u * ((1 + w u) / (1 - w u)) / deriv f u +
          (u * deriv f u / ((1 + w u) / (1 - w u))) *
            (2 * deriv w u / (1 - w u) ^ 2) / deriv f u := hdiv_df
      rw [hdiv_df']
      field_simp [hdf_ne, h1wu, h1pwu]
    have h1 : u * preSchwarzian f u =
        (1 + w u) / (1 - w u) +
          (u / ((1 + w u) / (1 - w u))) * (2 * deriv w u / (1 - w u) ^ 2) - 1 := by
      have h2 := mul_left_cancel₀ hdf_ne (by linear_combination hmul_eq :
        deriv f u * (1 + u * preSchwarzian f u) = deriv f u * ((1 + w u) / (1 - w u) +
          (u / ((1 + w u) / (1 - w u))) * (2 * deriv w u / (1 - w u) ^ 2)))
      linear_combination h2
    rw [h1]; field_simp [h1wu, h1pwu, h1wsq]; ring

private lemma starlike_pole_lower_bound_and_eq {f w : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder 0 f) (hw : Complex.IsSchwarzMap w)
    (hpre_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * preSchwarzian f z = 2 * (z * deriv w z + w z + w z ^ 2) / (1 - w z ^ 2))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    (1 - ‖z‖ ^ 2) / (2 + ‖z‖) ≤ ‖bmaPole f z - z‖ ∧
      (‖bmaPole f z - z‖ = (1 - ‖z‖ ^ 2) / (2 + ‖z‖) →
        ‖deriv w z‖ = (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) := by
  have hfA := (hf.isSchlicht le_rfl).isNormalizedAnalytic
  have hd1 : ∀ u ∈ Metric.ball (0 : ℂ) 1, deriv f u ≠ 0 := fun u hu ↦ hf.deriv_ne_zero le_rfl hu
  set w₀ : ℂ → ℂ := dslope w 0
  have hw₀_norm : ‖w₀ z‖ ≤ 1 := hw.norm_dslope_le_one hz
  have hw_fac : ∀ u : ℂ, w u = u * w₀ u := fun u ↦ by
    have h := sub_smul_dslope w 0 u
    rw [sub_zero, smul_eq_mul, hw.map_zero, sub_zero] at h
    exact h.symm
  have hwz_lt : ‖w z‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hz)
  have h1wsq : 1 - w z ^ 2 ≠ 0 := by
    have hsq_lt : ‖w z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (w z)]
    exact (isUnit_one_sub_of_norm_lt_one hsq_lt).ne_zero
  have hP_ne : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hd1 z hz)
  have hP_formula : preSchwarzian f z =
      2 * (deriv w z + w₀ z * (1 + w z)) / (1 - w z ^ 2) := by
    by_cases hz0 : z = 0
    · subst hz0
      have hpre_at : DifferentiableAt ℂ (preSchwarzian f) 0 := by
        have han : AnalyticAt ℂ f 0 := hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)
        have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]; exact han.deriv.deriv.differentiableAt
        exact hd2.div han.deriv.differentiableAt (hd1 0 hz)
      have hrhs_at : DifferentiableAt ℂ
          (fun u : ℂ ↦ 2 * (deriv w u + w₀ u * (1 + w u)) / (1 - w u ^ 2)) 0 := by
        have hdw_at : DifferentiableAt ℂ (deriv w) 0 :=
          (hw.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)).deriv.differentiableAt
        have hw₀_at : DifferentiableAt ℂ w₀ 0 :=
          ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz)).mpr
            hw.differentiableOn).differentiableAt (isOpen_ball.mem_nhds hz)
        have hw_at : DifferentiableAt ℂ w 0 :=
          hw.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        exact ((differentiableAt_const (2 : ℂ)).fun_mul
          (hdw_at.fun_add (hw₀_at.fun_mul
            ((differentiableAt_const (1 : ℂ)).fun_add hw_at)))).fun_div
          ((differentiableAt_const (1 : ℂ)).fun_sub (hw_at.fun_pow 2)) h1wsq
      exact eq_at_zero_of_mul_eqOn_ball hpre_at hrhs_at fun u hu ↦ by
        rw [hpre_eq u hu, hw_fac u]; ring
    · apply mul_left_cancel₀ hz0; rw [hpre_eq z hz, hw_fac z]; ring
  have hden_ne : deriv w z + w₀ z * (1 + w z) ≠ 0 := fun h0 ↦ by
    apply hP_ne; rw [hP_formula, h0, mul_zero, zero_div]
  have hpole_sub : bmaPole f z - z = (1 - w z ^ 2) / (deriv w z + w₀ z * (1 + w z)) := by
    rw [bmaPole_eq_add_two_div_preSchwarzian, add_sub_cancel_left, hP_formula]
    field_simp [h1wsq, hden_ne]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1w_pos : 0 < 1 - ‖w z‖ := by linarith
  have h1pw_pos : 0 < 1 + ‖w z‖ := by linarith [norm_nonneg (w z)]
  have h1wsq_pos : 0 < 1 - ‖w z‖ ^ 2 := by nlinarith [norm_nonneg (w z)]
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hw.differentiableOn hw.mapsTo hz
  rw [div_le_div_iff₀ h1wsq_pos h1z_pos, one_mul] at hsp
  have hdw_le : ‖deriv w z‖ ≤ (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) := (le_div_iff₀ h1z_pos).mpr hsp
  have h2_bound : ‖w₀ z * (1 + w z)‖ ≤ ‖w₀ z‖ * (1 + ‖w z‖) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le 1 (w z)).trans_eq (by rw [norm_one])) (norm_nonneg _)
  have hden_le : ‖deriv w z + w₀ z * (1 + w z)‖ ≤
      (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖) :=
    (norm_add_le _ _).trans (add_le_add hdw_le h2_bound)
  have hnum_ge : 1 - ‖w z‖ ^ 2 ≤ ‖1 - w z ^ 2‖ := by
    calc 1 - ‖w z‖ ^ 2 = ‖(1 : ℂ)‖ - ‖w z ^ 2‖ := by rw [norm_one, norm_pow]
      _ ≤ ‖1 - w z ^ 2‖ := norm_sub_norm_le 1 _
  have hden_pos : 0 < ‖deriv w z + w₀ z * (1 + w z)‖ := norm_pos_iff.mpr hden_ne
  have hD_pos : 0 < (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖) :=
    lt_of_lt_of_le hden_pos hden_le
  have hstep1 : (1 - ‖w z‖ ^ 2) / ((1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖)) ≤
      ‖1 - w z ^ 2‖ / ‖deriv w z + w₀ z * (1 + w z)‖ :=
    div_le_div₀ (norm_nonneg _) hnum_ge hden_pos hden_le
  have hwz_norm : ‖w z‖ = ‖z‖ * ‖w₀ z‖ := by rw [hw_fac, norm_mul]
  have hD2_pos : 0 < (1 - ‖w z‖) + (1 - ‖z‖ ^ 2) * ‖w₀ z‖ := by nlinarith [norm_nonneg (w₀ z)]
  have hstep2 : (1 - ‖z‖ ^ 2) / (2 + ‖z‖) ≤
      (1 - ‖w z‖ ^ 2) / ((1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖)) := by
    have hsimp : (1 - ‖w z‖ ^ 2) / ((1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖)) =
        (1 - ‖z‖ ^ 2) * (1 - ‖w z‖) / ((1 - ‖w z‖) + (1 - ‖z‖ ^ 2) * ‖w₀ z‖) := by
      have hid1 : 1 - ‖w z‖ ^ 2 = (1 - ‖w z‖) * (1 + ‖w z‖) := by ring
      rw [hid1]; field_simp [h1z_pos.ne', h1pw_pos.ne', hD_pos.ne', hD2_pos.ne']
    rw [hsimp, div_le_div_iff₀ (by linarith [norm_nonneg z]) hD2_pos]
    have hdiff : (1 - ‖z‖ ^ 2) * (1 - ‖w z‖) * (2 + ‖z‖) -
        (1 - ‖z‖ ^ 2) * ((1 - ‖w z‖) + (1 - ‖z‖ ^ 2) * ‖w₀ z‖) =
        (1 - ‖z‖ ^ 2) * (1 + ‖z‖) * (1 - ‖w₀ z‖) := by
      rw [hwz_norm]; ring
    have hnn : 0 ≤ (1 - ‖z‖ ^ 2) * (1 + ‖z‖) * (1 - ‖w₀ z‖) :=
      mul_nonneg (mul_nonneg h1z_pos.le (by linarith [norm_nonneg z])) (sub_nonneg.mpr hw₀_norm)
    linarith
  rw [hpole_sub, norm_div]
  refine ⟨hstep2.trans hstep1, fun heq ↦ ?_⟩
  have hstep1_eq : (1 - ‖w z‖ ^ 2) / ((1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖)) =
      ‖1 - w z ^ 2‖ / ‖deriv w z + w₀ z * (1 + w z)‖ := by linarith
  have hden_eq : ‖deriv w z + w₀ z * (1 + w z)‖ =
      (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖) := by
    have hcross : (1 - ‖w z‖ ^ 2) * ‖deriv w z + w₀ z * (1 + w z)‖ =
        ‖1 - w z ^ 2‖ * ((1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖)) :=
      (div_eq_div_iff hD_pos.ne' hden_pos.ne').mp hstep1_eq
    have hnum_le_mul : (1 - ‖w z‖ ^ 2) * ((1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖)) ≤
        ‖1 - w z ^ 2‖ * ((1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖)) :=
      mul_le_mul_of_nonneg_right hnum_ge hD_pos.le
    have hden_ge : (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖w₀ z‖ * (1 + ‖w z‖) ≤
        ‖deriv w z + w₀ z * (1 + w z)‖ := by
      nlinarith [h1wsq_pos]
    exact le_antisymm hden_le hden_ge
  have htri : ‖deriv w z + w₀ z * (1 + w z)‖ ≤ ‖deriv w z‖ + ‖w₀ z * (1 + w z)‖ := norm_add_le _ _
  linarith

/-- **Proposition 4.10**: for any normalized starlike mapping `f` (`Complex.IsStarlikeOfOrder 0 f`)
and `z ∈ Metric.ball (0 : ℂ) 1` with `f''(z) ≠ 0`,
`(1 - ‖z‖ ^ 2) / (2 + ‖z‖) ≤ ‖bmaPole f z - z‖`. -/
theorem prop_4_10_starlike {f : ℂ → ℂ} (hf : Complex.IsStarlikeOfOrder 0 f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    (1 - ‖z‖ ^ 2) / (2 + ‖z‖) ≤ ‖bmaPole f z - z‖ := by
  obtain ⟨w, hw, _, hpre_eq⟩ := starlike_schwarz_rep hf
  exact (starlike_pole_lower_bound_and_eq hf hw hpre_eq hz h2).1

/-- **Equality case in Proposition 4.10**: for a normalized starlike mapping
`f ∈ Complex.IsStarlikeOfOrder 0`, equality `‖bmaPole f z₀ - z₀‖ = (1 - ‖z₀‖ ^ 2) / (2 + ‖z₀‖)`
holds at some `z₀ ∈ Metric.ball (0 : ℂ) 1` with `f''(z₀) ≠ 0` if and only if `f` agrees on
`Metric.ball (0 : ℂ) 1` with a Koebe rotation `Complex.rotatedKoebeFun θ`. -/
theorem prop_4_10_starlike_eq_iff {f : ℂ → ℂ} (hf : Complex.IsStarlikeOfOrder 0 f) :
    (∃ z₀ ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z₀ ≠ 0 ∧
        ‖bmaPole f z₀ - z₀‖ = (1 - ‖z₀‖ ^ 2) / (2 + ‖z₀‖)) ↔
      ∃ θ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.rotatedKoebeFun θ z := by
  constructor
  · rintro ⟨z₀, hz₀, h2, heq⟩
    obtain ⟨w, hw, hp_eq, hpre_eq⟩ := starlike_schwarz_rep hf
    have hdw_eq := (starlike_pole_lower_bound_and_eq hf hw hpre_eq hz₀ h2).2 heq
    obtain ⟨θ, hw_rot⟩ := exists_eq_exp_mul_of_norm_deriv_eq_one_sub_norm_sq_div hw hz₀ hdw_eq
    refine ⟨θ, fun z hz ↦ ?_⟩
    set c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [Complex.norm_exp_ofReal_mul_I]
    have hf_sch := hf.isSchlicht le_rfl
    have hfA := hf_sch.isNormalizedAnalytic
    set g : ℂ → ℂ := dslope f 0
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := hfA.differentiableOn_dslope
    let H : ℂ → ℂ := fun u ↦ g u * (1 - c * u) ^ 2
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) :=
      hg_diff.mul (((differentiableOn_const 1).sub (differentiableOn_id.const_mul c)).pow 2)
    have hH_const : H z = H 0 := by
      refine isConst_of_deriv_eq_zero_off_zero hH_diff (fun v hv hv0 ↦ ?_) hz
      have h1cv : 1 - c * v ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane (by simp [hc_norm]) hv)
      have hfv : deriv f v = g v + v * deriv g v := by
        have hev : f = fun ξ ↦ ξ * g ξ := funext hfA.eq_mul_dslope
        conv_lhs => rw [hev]
        simpa using ((hasDerivAt_id v).fun_mul
          (hg_diff.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt).deriv
      have hpv : deriv f v / g v = (1 + c * v) / (1 - c * v) := by
        rw [hp_eq v hv, hw_rot v hv]; dsimp [c]; rw [mul_comm Complex.I (θ : ℂ)]
      have hdg : deriv g v = 2 * c * g v / (1 - c * v) := by
        have hmul := (div_eq_iff (hf_sch.dslope_ne_zero hv)).mp hpv
        rw [hfv] at hmul
        have hmul' : (g v + v * deriv g v) * (1 - c * v) = (1 + c * v) * g v := by
          rw [hmul]; field_simp [h1cv]; ring
        have hmul'' : v * (deriv g v * (1 - c * v)) = v * (2 * c * g v) := by
          linear_combination hmul'
        have hmul''' : deriv g v * (1 - c * v) = 2 * c * g v := mul_left_cancel₀ hv0 hmul''
        exact (eq_div_iff h1cv).mpr hmul'''
      have hd_H : HasDerivAt H
          (deriv g v * (1 - c * v) ^ 2 + g v * (2 * (1 - c * v) ^ 1 * (-c))) v :=
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt.fun_mul
          ((hasDerivAt_one_sub_mul c v).fun_pow 2)
      rw [hd_H.deriv, hdg]; field_simp [h1cv]; ring
    have hH0 : H 0 = 1 := by
      dsimp only [H, g]
      rw [hfA.dslope_zero]
      simp
    rw [hH0] at hH_const
    have h1cz : 1 - c * z ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane (by simp [hc_norm]) hz)
    have hgz : g z = 1 / (1 - c * z) ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 h1cz) hH_const
    rw [hfA.eq_mul_dslope z]
    change z * g z = Complex.rotatedKoebeFun θ z
    rw [hgz, mul_one_div, Complex.rotatedKoebeFun_apply]
  · rintro ⟨θ, hf_rot⟩
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hev : f =ᶠ[𝓝 (0 : ℂ)] Complex.rotatedKoebeFun θ := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz; exact hf_rot z hz
    have hd0 : deriv f 0 = 1 := by
      rw [hev.deriv_eq]; exact (Complex.isSchlicht_rotatedKoebeFun θ).deriv_zero
    have hd2_0 : iteratedDeriv 2 f 0 = 4 * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [hev.iteratedDeriv_eq 2]
      have hk := Complex.iteratedDeriv_two_rotatedKoebeFun_zero θ
      linear_combination 2 * hk
    have hexp_norm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    refine ⟨0, h0_mem, by rw [hd2_0]; exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _), ?_⟩
    rw [bmaPole_apply, hd0, hd2_0]
    simp only [zero_add, sub_zero, norm_zero, sq, mul_zero, add_zero, norm_div,
      Complex.norm_ofNat, norm_mul, hexp_norm, mul_one]
    norm_num

end Prop410

/-! ### Proposition 4.15: Starlike Functions of Order `1 / 2` -/

section Prop415

private lemma starlike_half_schwarz_rep {f : ℂ → ℂ} (hf : Complex.IsStarlikeOfOrder (1 / 2) f) :
    ∃ w : ℂ → ℂ, Complex.IsSchwarzMap w ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z * (1 - w z) = dslope f 0 z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        z * preSchwarzian f z = (w z + z * deriv w z) / (1 - w z)) := by
  have hf_sch : Complex.IsSchlicht f := hf.isSchlicht (by norm_num)
  have hfA : Complex.IsNormalizedAnalytic f := hf_sch.isNormalizedAnalytic
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)
  have hg_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball (0 : ℂ) 1) :=
    hfA.differentiableOn_dslope
  have hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦
    hf_sch.dslope_ne_zero hz
  have hp_car : Complex.IsNormalizedCaratheodory
      (fun z ↦ (Complex.logDerivNormalized f z - ((1 / 2 : ℝ) : ℂ)) / ((1 - 1 / 2 : ℝ) : ℂ)) :=
    hf.isNormalizedCaratheodory
  obtain ⟨w, hw_diff, hw0, hw_norm, hp_eq⟩ :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mp hp_car
  have hw_maps : MapsTo w (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ mem_ball_zero_iff.mpr ((hw_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))
  have hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z * (1 - w z) = dslope f 0 z := fun z hz ↦ by
    have h1wz : 1 - w z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hw_maps hz))).ne_zero
    have hpz := hp_eq z hz
    rw [hf_sch.logDerivNormalized_eq_deriv_div_dslope hz] at hpz
    have hpz' : 2 * (deriv f z / dslope f 0 z) - 1 = (1 + w z) / (1 - w z) := by
      push_cast at hpz; convert hpz using 1; ring
    have hquo_eq : 2 * deriv f z / dslope f 0 z = 2 / (1 - w z) := by
      rw [show 2 * deriv f z / dslope f 0 z = (1 + w z) / (1 - w z) + 1 by linear_combination hpz']
      field_simp [h1wz]; ring
    linear_combination (1 / 2 : ℂ) * (div_eq_div_iff (hg_ne z hz) h1wz).mp hquo_eq
  refine ⟨w, Complex.isSchwarzMap_iff.mpr ⟨hw_diff, hw_maps, hw0⟩, hrel, fun z hz ↦ ?_⟩
  have h1wz : 1 - w z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hw_maps hz))).ne_zero
  have hev_f : f = fun ξ ↦ ξ * dslope f 0 ξ := funext hfA.eq_mul_dslope
  have hdf_eq : deriv f z = dslope f 0 z + z * deriv (dslope f 0) z := by
    conv_lhs => rw [hev_f]
    simpa using ((hasDerivAt_id z).fun_mul
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
  have hzg : z * deriv (dslope f 0) z * (1 - w z) = dslope f 0 z * w z := by
    have h1 := hrel z hz; rw [hdf_eq] at h1; linear_combination h1
  have hev_rel : (fun ξ : ℂ ↦ deriv f ξ * (1 - w ξ)) =ᶠ[𝓝 z] dslope f 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with ξ hξ; exact hrel ξ hξ
  have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hf_an z hz).deriv.differentiableAt.hasDerivAt
  have hd_w : HasDerivAt (fun ξ : ℂ ↦ 1 - w ξ) (-deriv w z) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub
      (hw_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd_eq : iteratedDeriv 2 f z * (1 - w z) - deriv f z * deriv w z = deriv (dslope f 0) z := by
    have h := (hd2.fun_mul hd_w).unique
      ((hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.congr_of_eventuallyEq
        hev_rel)
    linear_combination h
  have hd2_eq : z * iteratedDeriv 2 f z * (1 - w z) ^ 2 = dslope f 0 z * (w z + z * deriv w z) := by
    calc z * iteratedDeriv 2 f z * (1 - w z) ^ 2
        = z * (iteratedDeriv 2 f z * (1 - w z) - deriv f z * deriv w z) * (1 - w z) +
            (deriv f z * (1 - w z)) * (z * deriv w z) := by ring
      _ = dslope f 0 z * w z + dslope f 0 z * (z * deriv w z) := by rw [hd_eq, hrel z hz, ← hzg]
      _ = dslope f 0 z * (w z + z * deriv w z) := by ring
  rw [preSchwarzian_apply, ← mul_div_assoc,
    div_eq_div_iff (hf.deriv_ne_zero (by norm_num) hz) h1wz]
  have hgoal : z * iteratedDeriv 2 f z * (1 - w z) * (1 - w z) =
      (w z + z * deriv w z) * deriv f z * (1 - w z) := by
    linear_combination hd2_eq - (w z + z * deriv w z) * hrel z hz
  exact mul_right_cancel₀ h1wz hgoal

private lemma starlike_half_pole_lower_bound_and_eq {f w : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder (1 / 2) f) (hw : Complex.IsSchwarzMap w)
    (hpre_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * preSchwarzian f z = (w z + z * deriv w z) / (1 - w z))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    1 - ‖z‖ ≤ ‖bmaPole f z - z‖ ∧
      (‖bmaPole f z - z‖ = 1 - ‖z‖ →
        ‖deriv w z‖ = (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) := by
  have hfA := (hf.isSchlicht (by norm_num)).isNormalizedAnalytic
  have hd1 : ∀ u ∈ Metric.ball (0 : ℂ) 1, deriv f u ≠ 0 :=
    fun u hu ↦ hf.deriv_ne_zero (by norm_num) hu
  set w₀ : ℂ → ℂ := dslope w 0
  have hw₀_norm : ‖w₀ z‖ ≤ 1 := hw.norm_dslope_le_one hz
  have hw_fac : ∀ u : ℂ, w u = u * w₀ u := fun u ↦ by
    have h := sub_smul_dslope w 0 u
    rw [sub_zero, smul_eq_mul, hw.map_zero, sub_zero] at h
    exact h.symm
  have hwz_lt : ‖w z‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hz)
  have h1wz : 1 - w z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hwz_lt).ne_zero
  have hP_ne : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hd1 z hz)
  have hP_formula : preSchwarzian f z = (w₀ z + deriv w z) / (1 - w z) := by
    by_cases hz0 : z = 0
    · subst hz0
      have hpre_at : DifferentiableAt ℂ (preSchwarzian f) 0 := by
        have han : AnalyticAt ℂ f 0 := hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)
        have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]; exact han.deriv.deriv.differentiableAt
        exact hd2.div han.deriv.differentiableAt (hd1 0 hz)
      have hrhs_at : DifferentiableAt ℂ (fun u : ℂ ↦ (w₀ u + deriv w u) / (1 - w u)) 0 := by
        have hdw_at : DifferentiableAt ℂ (deriv w) 0 :=
          (hw.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)).deriv.differentiableAt
        have hw₀_at : DifferentiableAt ℂ w₀ 0 :=
          ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz)).mpr
            hw.differentiableOn).differentiableAt (isOpen_ball.mem_nhds hz)
        have hw_at : DifferentiableAt ℂ w 0 :=
          hw.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        exact (hw₀_at.fun_add hdw_at).fun_div ((differentiableAt_const (1 : ℂ)).fun_sub hw_at) h1wz
      exact eq_at_zero_of_mul_eqOn_ball hpre_at hrhs_at fun u hu ↦ by
        rw [hpre_eq u hu, hw_fac u]; ring
    · apply mul_left_cancel₀ hz0; rw [hpre_eq z hz, hw_fac z]; ring
  have hden_ne : w₀ z + deriv w z ≠ 0 := fun h0 ↦ by
    apply hP_ne; rw [hP_formula, h0, zero_div]
  have hpole_sub : bmaPole f z - z = 2 * (1 - w z) / (w₀ z + deriv w z) := by
    rw [bmaPole_eq_add_two_div_preSchwarzian, add_sub_cancel_left, hP_formula]
    field_simp [h1wz, hden_ne]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1w_pos : 0 < 1 - ‖w z‖ := by linarith
  have h1pw_pos : 0 < 1 + ‖w z‖ := by linarith [norm_nonneg (w z)]
  have h1wsq_pos : 0 < 1 - ‖w z‖ ^ 2 := by nlinarith [norm_nonneg (w z)]
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hw.differentiableOn hw.mapsTo hz
  rw [div_le_div_iff₀ h1wsq_pos h1z_pos, one_mul] at hsp
  have hdw_le : ‖deriv w z‖ ≤ (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) := (le_div_iff₀ h1z_pos).mpr hsp
  have hden_le : ‖w₀ z + deriv w z‖ ≤ 1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) :=
    (norm_add_le _ _).trans (add_le_add hw₀_norm hdw_le)
  have hnum_ge : 2 * (1 - ‖w z‖) ≤ ‖2 * (1 - w z)‖ := by
    rw [norm_mul, Complex.norm_ofNat]
    have h1 : 1 - ‖w z‖ = ‖(1 : ℂ)‖ - ‖w z‖ := by rw [norm_one]
    linarith [norm_sub_norm_le 1 (w z)]
  have hden_pos : 0 < ‖w₀ z + deriv w z‖ := norm_pos_iff.mpr hden_ne
  have hD_pos : 0 < 1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) := lt_of_lt_of_le hden_pos hden_le
  have hstep1 : 2 * (1 - ‖w z‖) / (1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ≤
      ‖2 * (1 - w z)‖ / ‖w₀ z + deriv w z‖ :=
    div_le_div₀ (norm_nonneg _) hnum_ge hden_pos hden_le
  have hD2_pos : 0 < (1 - ‖z‖ ^ 2) + (1 - ‖w z‖ ^ 2) := by linarith
  have hstep2 : (1 - ‖z‖ ^ 2) / (1 + ‖w z‖) ≤
      2 * (1 - ‖w z‖) / (1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) := by
    have hsimp : 2 * (1 - ‖w z‖) / (1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) =
        2 * (1 - ‖w z‖) * (1 - ‖z‖ ^ 2) / ((1 - ‖z‖ ^ 2) + (1 - ‖w z‖ ^ 2)) := by
      field_simp [h1z_pos.ne', hD_pos.ne', hD2_pos.ne']
    rw [hsimp, div_le_div_iff₀ h1pw_pos hD2_pos]
    have hsq_le : 1 - ‖z‖ ^ 2 ≤ 1 - ‖w z‖ ^ 2 := by
      nlinarith [hw.norm_le_norm hz, norm_nonneg (w z)]
    have hid : 2 * (1 - ‖w z‖) * (1 - ‖z‖ ^ 2) * (1 + ‖w z‖) =
        (1 - ‖z‖ ^ 2) * (2 * (1 - ‖w z‖ ^ 2)) := by ring
    nlinarith
  have hstep3 : 1 - ‖z‖ ≤ (1 - ‖z‖ ^ 2) / (1 + ‖w z‖) := by
    have h1pz_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hid : 1 - ‖z‖ = (1 - ‖z‖ ^ 2) / (1 + ‖z‖) := by field_simp [h1pz_pos.ne']; ring
    rw [hid]
    exact div_le_div_of_nonneg_left h1z_pos.le h1pw_pos (by linarith [hw.norm_le_norm hz])
  rw [hpole_sub, norm_div]
  refine ⟨hstep3.trans (hstep2.trans hstep1), fun heq ↦ ?_⟩
  have hstep1_eq : 2 * (1 - ‖w z‖) / (1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) =
      ‖2 * (1 - w z)‖ / ‖w₀ z + deriv w z‖ := by linarith
  have hden_eq : ‖w₀ z + deriv w z‖ = 1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
    have hcross : 2 * (1 - ‖w z‖) * ‖w₀ z + deriv w z‖ =
        ‖2 * (1 - w z)‖ * (1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) :=
      (div_eq_div_iff hD_pos.ne' hden_pos.ne').mp hstep1_eq
    have hnum_le_mul : 2 * (1 - ‖w z‖) * (1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ≤
        ‖2 * (1 - w z)‖ * (1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right hnum_ge hD_pos.le
    have hden_ge : 1 + (1 - ‖w z‖ ^ 2) / (1 - ‖z‖ ^ 2) ≤ ‖w₀ z + deriv w z‖ := by
      nlinarith [h1w_pos]
    exact le_antisymm hden_le hden_ge
  have htri : ‖w₀ z + deriv w z‖ ≤ ‖w₀ z‖ + ‖deriv w z‖ := norm_add_le _ _
  linarith

/-- **Proposition 4.15**: for any normalized starlike mapping `f` of order `1/2`
(`Complex.IsStarlikeOfOrder (1 / 2) f`) and `z ∈ Metric.ball (0 : ℂ) 1` with `f''(z) ≠ 0`,
`1 - ‖z‖ ≤ ‖bmaPole f z - z‖`. -/
theorem prop_4_15_starlike_half {f : ℂ → ℂ} (hf : Complex.IsStarlikeOfOrder (1 / 2) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    1 - ‖z‖ ≤ ‖bmaPole f z - z‖ := by
  obtain ⟨w, hw, _, hpre_eq⟩ := starlike_half_schwarz_rep hf
  exact (starlike_half_pole_lower_bound_and_eq hf hw hpre_eq hz h2).1

/-- **Equality case in Proposition 4.15**: for `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`, equality
`‖bmaPole f z₀ - z₀‖ = 1 - ‖z₀‖` holds at some `z₀ ∈ Metric.ball (0 : ℂ) 1` with `f''(z₀) ≠ 0`
if and only if `f(z) = z / (1 - exp (I * θ) * z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem prop_4_15_starlike_half_eq_iff {f : ℂ → ℂ} (hf : Complex.IsStarlikeOfOrder (1 / 2) f) :
    (∃ z₀ ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z₀ ≠ 0 ∧
        ‖bmaPole f z₀ - z₀‖ = 1 - ‖z₀‖) ↔
      ∃ θ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f z = z / (1 - Complex.exp (Complex.I * (θ : ℂ)) * z) := by
  constructor
  · rintro ⟨z₀, hz₀, h2, heq⟩
    obtain ⟨w, hw, hrel, hpre_eq⟩ := starlike_half_schwarz_rep hf
    have hdw_eq := (starlike_half_pole_lower_bound_and_eq hf hw hpre_eq hz₀ h2).2 heq
    obtain ⟨θ, hw_rot⟩ := exists_eq_exp_mul_of_norm_deriv_eq_one_sub_norm_sq_div hw hz₀ hdw_eq
    refine ⟨θ, fun z hz ↦ ?_⟩
    set c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hfA := (hf.isSchlicht (by norm_num)).isNormalizedAnalytic
    set g : ℂ → ℂ := dslope f 0
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := hfA.differentiableOn_dslope
    let H : ℂ → ℂ := fun u ↦ g u * (1 - c * u)
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) :=
      hg_diff.mul ((differentiableOn_const 1).sub (differentiableOn_id.const_mul c))
    have hH_const : H z = H 0 := by
      refine isConst_of_deriv_eq_zero_off_zero hH_diff (fun v hv hv0 ↦ ?_) hz
      have hfv : deriv f v = g v + v * deriv g v := by
        rw [show f = fun ξ ↦ ξ * g ξ from funext hfA.eq_mul_dslope]
        simpa using ((hasDerivAt_id v).fun_mul
          (hg_diff.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt).deriv
      have hrel_v := hrel v hv
      rw [hw_rot v hv, hfv] at hrel_v
      have hdg : deriv g v * (1 - c * v) = c * g v :=
        mul_left_cancel₀ hv0 (by linear_combination hrel_v)
      have hd_H : HasDerivAt H (deriv g v * (1 - c * v) + g v * (-c)) v :=
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt.fun_mul
          (hasDerivAt_one_sub_mul c v)
      rw [hd_H.deriv]; linear_combination hdg
    have hH0 : H 0 = 1 := by dsimp only [H, g]; rw [hfA.dslope_zero]; simp
    rw [hH0] at hH_const
    have h1cz : 1 - c * z ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane (by simp [hc_norm]) hz)
    have hgz : g z = 1 / (1 - c * z) := eq_div_of_mul_eq h1cz hH_const
    rw [hfA.eq_mul_dslope z]; change z * g z = _; rw [hgz, mul_one_div]
  · rintro ⟨θ, hf_rot⟩
    set c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hderiv_ev : deriv f =ᶠ[𝓝 (0 : ℂ)] fun u ↦ 1 / (1 - c * u) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with u hu
      have h1cu : 1 - c * u ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane (by simp [hc_norm]) hu)
      have hev_u : f =ᶠ[𝓝 u] fun ξ ↦ ξ / (1 - c * ξ) := by
        filter_upwards [isOpen_ball.mem_nhds hu] with ξ hξ; exact hf_rot ξ hξ
      have hd_q : HasDerivAt (fun ξ : ℂ ↦ ξ / (1 - c * ξ))
          ((1 * (1 - c * u) - u * (-c)) / (1 - c * u) ^ 2) u :=
        (hasDerivAt_id u).fun_div (hasDerivAt_one_sub_mul c u) h1cu
      rw [hev_u.deriv_eq, hd_q.deriv]; field_simp [h1cu]; ring
    have hd0 : deriv f 0 = 1 := by rw [hderiv_ev.self_of_nhds]; simp
    have hd2_0 : iteratedDeriv 2 f 0 = 2 * c := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq,
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div
          ((hasDerivAt_one_sub_mul c 0).fun_pow 2) (by simp)).deriv]
      simp
    refine ⟨0, mem_ball_self zero_lt_one,
      by rw [hd2_0]; exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _), ?_⟩
    rw [bmaPole_apply, hd0, hd2_0]
    simp only [zero_add, sub_zero, norm_zero, norm_div, Complex.norm_ofNat, norm_mul, hc_norm,
      mul_one, div_self (two_ne_zero' ℝ)]

end Prop415

end Papers.arxiv_2510_20065
