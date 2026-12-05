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
public import Papers.arxiv_2510_20065.StarlikeMappings
public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# BMA Pole Localization for Noshiro–Warschawski Mappings

This module formalizes Proposition 4.16 in Section 4 of Hugo Arbeláez, Martin Chuaqui, Rodrigo
Hernández, and Willy Sierra, *On the localization of the poles of the best Möbius approximations
of $f$* (`arXiv:2510.20065`), on the canonical `PaperLib` class `Complex.IsNoshiroWarschawski`.

## Main declarations

* `Papers.«arxiv-2510.20065».prop_4_16_noshiro_warschawski`: sharp lower bound
  `1 - ‖z‖ ^ 2 ≤ ‖bmaPole f z - z‖` for every `f` satisfying `Complex.IsNoshiroWarschawski f`.
* `Papers.«arxiv-2510.20065».prop_4_16_noshiro_warschawski_eq_iff`: rigidity characterization
  showing equality occurs if and only if `f` agrees on `Metric.ball (0 : ℂ) 1` with the
  slit-logarithm extremal `z ↦ -2 * exp (-I * θ) * log (1 - exp (I * θ) * z) - z`.

## Source correspondence

Corresponds to `BMA-Polos_1.tex` (Section 4, lines 577–595):

* Proposition 4.16 (`\label{N}`, `\label{N2}`): `prop_4_16_noshiro_warschawski`,
  `prop_4_16_noshiro_warschawski_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology

/-! ### Private analytic helpers -/

section Helpers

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

private lemma hasDerivAt_one_add_mul (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 + c * w) c z :=
  ((hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_id z).const_mul c)).congr_deriv (by ring)

end Helpers

/-! ### Proposition 4.16: Noshiro–Warschawski Mappings (`Complex.IsNoshiroWarschawski`) -/

section Prop416

private lemma noshiro_warschawski_schwarz_rep {f : ℂ → ℂ} (hf : Complex.IsNoshiroWarschawski f) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∃ w : ℂ → ℂ, Complex.IsSchwarzMap w ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = (1 + w z) / (1 - w z)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian f z = 2 * deriv w z / (1 - w z ^ 2)) := by
  have hf_nw := Complex.isNoshiroWarschawski_iff.mp hf
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz h0 ↦ by
    have hp := hf_nw.2.re_pos hz; rw [h0, zero_re] at hp; exact lt_irrefl 0 hp
  obtain ⟨w, hw_diff, hw0, hw_norm, hdf_eq⟩ :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mp hf_nw.2
  have hw_maps : MapsTo w (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ mem_ball_zero_iff.mpr ((hw_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))
  refine ⟨hd_ne, w, Complex.isSchwarzMap_iff.mpr ⟨hw_diff, hw_maps, hw0⟩, hdf_eq, fun z hz ↦ ?_⟩
  have hwz_lt : ‖w z‖ < 1 := mem_ball_zero_iff.mp (hw_maps hz)
  have h1wz : 1 - w z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hwz_lt).ne_zero
  have h1pwz : 1 + w z ≠ 0 := by
    have h := (isUnit_one_sub_of_norm_lt_one (x := -w z) (by simpa using hwz_lt)).ne_zero
    simpa [sub_neg_eq_add] using h
  have h1wsq : 1 - w z ^ 2 ≠ 0 := by
    rw [show 1 - w z ^ 2 = (1 - w z) * (1 + w z) by ring]; exact mul_ne_zero h1wz h1pwz
  have hev : deriv f =ᶠ[𝓝 z] fun u ↦ (1 + w u) / (1 - w u) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with u hu; exact hdf_eq u hu
  have hd2 : iteratedDeriv 2 f z = 2 * deriv w z / (1 - w z) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hw_at := (hw_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hnum : HasDerivAt (fun u : ℂ ↦ 1 + w u) (deriv w z) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_add hw_at
    have hden : HasDerivAt (fun u : ℂ ↦ 1 - w u) (-deriv w z) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub hw_at
    rw [(hnum.fun_div hden h1wz).deriv]; ring
  rw [preSchwarzian_apply, hd2, hdf_eq z hz]; field_simp [h1wz, h1pwz, h1wsq]; ring

/-- **Proposition 4.16**: for any function `f` in the Noshiro–Warschawski class
`Complex.IsNoshiroWarschawski` and `z ∈ Metric.ball (0 : ℂ) 1` with `f''(z) ≠ 0`,
`1 - ‖z‖ ^ 2 ≤ ‖bmaPole f z - z‖`. -/
theorem prop_4_16_noshiro_warschawski {f : ℂ → ℂ} (hf : Complex.IsNoshiroWarschawski f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    1 - ‖z‖ ^ 2 ≤ ‖bmaPole f z - z‖ := by
  obtain ⟨hd_ne, w, hw, _, hpre_eq⟩ := noshiro_warschawski_schwarz_rep hf
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hwz_lt : ‖w z‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hz)
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1wsq_pos : 0 < 1 - ‖w z‖ ^ 2 := by nlinarith [norm_nonneg (w z)]
  have hP_ne : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hd_ne z hz)
  have hdw_ne : deriv w z ≠ 0 := fun h0 ↦ by
    apply hP_ne; rw [hpre_eq z hz, h0, mul_zero, zero_div]
  have hpole_sub : bmaPole f z - z = (1 - w z ^ 2) / deriv w z := by
    rw [bmaPole_eq_add_two_div_preSchwarzian, add_sub_cancel_left, hpre_eq z hz]
    have h1wsq : 1 - w z ^ 2 ≠ 0 := by
      have hsq_lt : ‖w z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (w z)]
      exact (isUnit_one_sub_of_norm_lt_one hsq_lt).ne_zero
    field_simp [h1wsq, hdw_ne]
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hw.differentiableOn hw.mapsTo hz
  rw [div_le_div_iff₀ h1wsq_pos h1z_pos, one_mul] at hsp
  have hnum_ge : 1 - ‖w z‖ ^ 2 ≤ ‖1 - w z ^ 2‖ := by
    calc 1 - ‖w z‖ ^ 2 = ‖(1 : ℂ)‖ - ‖w z ^ 2‖ := by rw [norm_one, norm_pow]
      _ ≤ ‖1 - w z ^ 2‖ := norm_sub_norm_le 1 _
  rw [hpole_sub, norm_div, le_div_iff₀ (norm_pos_iff.mpr hdw_ne)]
  linarith

/-- **Equality case in Proposition 4.16**: for `f ∈ Complex.IsNoshiroWarschawski`, equality
`‖bmaPole f z₀ - z₀‖ = 1 - ‖z₀‖ ^ 2` holds at some `z₀ ∈ Metric.ball (0 : ℂ) 1` with `f''(z₀) ≠ 0`
if and only if `f(z) = -2 * exp (-I * θ) * log (1 - exp (I * θ) * z) - z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem prop_4_16_noshiro_warschawski_eq_iff {f : ℂ → ℂ} (hf : Complex.IsNoshiroWarschawski f) :
    (∃ z₀ ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z₀ ≠ 0 ∧
        ‖bmaPole f z₀ - z₀‖ = 1 - ‖z₀‖ ^ 2) ↔
      ∃ θ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f z = -2 * Complex.exp (-Complex.I * (θ : ℂ)) *
          Complex.log (1 - Complex.exp (Complex.I * (θ : ℂ)) * z) - z := by
  have hf_nw := Complex.isNoshiroWarschawski_iff.mp hf
  constructor
  · rintro ⟨z₀, hz₀, h2, heq⟩
    obtain ⟨hd_ne, w, hw, hdf_eq, hpre_eq⟩ := noshiro_warschawski_schwarz_rep hf
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    have hwz₀_lt : ‖w z₀‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hz₀)
    have h1z_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
    have h1wsq_pos : 0 < 1 - ‖w z₀‖ ^ 2 := by nlinarith [norm_nonneg (w z₀)]
    have hP_ne : preSchwarzian f z₀ ≠ 0 := div_ne_zero h2 (hd_ne z₀ hz₀)
    have hdw_ne : deriv w z₀ ≠ 0 := fun h0 ↦ by
      apply hP_ne; rw [hpre_eq z₀ hz₀, h0, mul_zero, zero_div]
    have hpole_sub : bmaPole f z₀ - z₀ = (1 - w z₀ ^ 2) / deriv w z₀ := by
      rw [bmaPole_eq_add_two_div_preSchwarzian, add_sub_cancel_left, hpre_eq z₀ hz₀]
      have h1wsq : 1 - w z₀ ^ 2 ≠ 0 := by
        have hsq_lt : ‖w z₀ ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (w z₀)]
        exact (isUnit_one_sub_of_norm_lt_one hsq_lt).ne_zero
      field_simp [h1wsq, hdw_ne]
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hw.differentiableOn hw.mapsTo hz₀
    rw [div_le_div_iff₀ h1wsq_pos h1z_pos, one_mul] at hsp
    have hdw_le : ‖deriv w z₀‖ ≤ (1 - ‖w z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) := (le_div_iff₀ h1z_pos).mpr hsp
    have hnum_ge : 1 - ‖w z₀‖ ^ 2 ≤ ‖1 - w z₀ ^ 2‖ := by
      calc 1 - ‖w z₀‖ ^ 2 = ‖(1 : ℂ)‖ - ‖w z₀ ^ 2‖ := by rw [norm_one, norm_pow]
        _ ≤ ‖1 - w z₀ ^ 2‖ := norm_sub_norm_le 1 _
    rw [hpole_sub, norm_div] at heq
    have hdw_pos : 0 < ‖deriv w z₀‖ := norm_pos_iff.mpr hdw_ne
    have hge1 : (1 - ‖w z₀‖ ^ 2) / ‖deriv w z₀‖ ≤ 1 - ‖z₀‖ ^ 2 := by
      rw [← heq]; exact div_le_div_of_nonneg_right hnum_ge hdw_pos.le
    have hdw_ge : (1 - ‖w z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) ≤ ‖deriv w z₀‖ :=
      (div_le_iff₀ h1z_pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hdw_pos).mp hge1)
    have hdw_eq : ‖deriv w z₀‖ = (1 - ‖w z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) := le_antisymm hdw_le hdw_ge
    obtain ⟨θ, hw_rot⟩ := exists_eq_exp_mul_of_norm_deriv_eq_one_sub_norm_sq_div hw hz₀ hdw_eq
    refine ⟨θ, fun z hz ↦ ?_⟩
    set c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    set cinv : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hcc : cinv * c = 1 := by dsimp [cinv, c]; rw [← Complex.exp_add]; simp
    let G : ℂ → ℂ := fun u ↦ -2 * cinv * Complex.log (1 - c * u) - u
    have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := fun u hu ↦ by
      have hslit := one_sub_mul_mem_slitPlane hc_norm.le hu
      have hlog := (Complex.differentiableAt_log hslit).comp u
        (hasDerivAt_one_sub_mul c u).differentiableAt
      exact (((differentiableAt_const (-2 * cinv)).fun_mul hlog).fun_sub
        differentiableAt_id).differentiableWithinAt
    have hFG_diff : DifferentiableOn ℂ (fun u ↦ f u - G u) (Metric.ball (0 : ℂ) 1) :=
      hf_nw.1.differentiableOn.sub hG_diff
    have hFG_deriv : ∀ u ∈ Metric.ball (0 : ℂ) 1, deriv (fun ξ ↦ f ξ - G ξ) u = 0 := fun u hu ↦ by
      have hslit := one_sub_mul_mem_slitPlane hc_norm.le hu
      have h1cu : 1 - c * u ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hd_log := (Complex.hasDerivAt_log hslit).comp u (hasDerivAt_one_sub_mul c u)
      have hd_G : HasDerivAt G (-2 * cinv * ((1 - c * u)⁻¹ * (-c)) - 1) u :=
        (hd_log.const_mul (-2 * cinv)).fun_sub (hasDerivAt_id u)
      have hd_f : HasDerivAt f (deriv f u) u :=
        (hf_nw.1.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
      rw [(hd_f.fun_sub hd_G).deriv, hdf_eq u hu, hw_rot u hu]
      have hG_val : -2 * cinv * ((1 - c * u)⁻¹ * (-c)) - 1 = (1 + c * u) / (1 - c * u) := by
        calc -2 * cinv * ((1 - c * u)⁻¹ * (-c)) - 1
            = 2 * (cinv * c) / (1 - c * u) - 1 := by ring
          _ = 2 * 1 / (1 - c * u) - 1 := by rw [hcc]
          _ = (1 + c * u) / (1 - c * u) := by field_simp [h1cu]; ring
      rw [hG_val, sub_self]
    have hFG_const : f z - G z = f 0 - G 0 := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hFG_diff hFG_deriv hz (mem_ball_self zero_lt_one)
    have hG0 : G 0 = 0 := by simp [G]
    rw [hf_nw.1.map_zero, hG0, sub_zero] at hFG_const
    exact sub_eq_zero.mp hFG_const
  · rintro ⟨θ, hf_rot⟩
    set c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    set cinv : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hcc : cinv * c = 1 := by dsimp [cinv, c]; rw [← Complex.exp_add]; simp
    have hderiv_ev : deriv f =ᶠ[𝓝 (0 : ℂ)] fun u ↦ (1 + c * u) / (1 - c * u) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with u hu
      have hslit := one_sub_mul_mem_slitPlane hc_norm.le hu
      have h1cu : 1 - c * u ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hev_u : f =ᶠ[𝓝 u] fun ξ ↦ -2 * cinv * Complex.log (1 - c * ξ) - ξ := by
        filter_upwards [isOpen_ball.mem_nhds hu] with ξ hξ; exact hf_rot ξ hξ
      have hd_log := (Complex.hasDerivAt_log hslit).comp u (hasDerivAt_one_sub_mul c u)
      have hd_G : HasDerivAt (fun ξ : ℂ ↦ -2 * cinv * Complex.log (1 - c * ξ) - ξ)
          (-2 * cinv * ((1 - c * u)⁻¹ * (-c)) - 1) u := by
        simpa [Function.comp_def] using (hd_log.const_mul (-2 * cinv)).fun_sub (hasDerivAt_id u)
      rw [hev_u.deriv_eq, hd_G.deriv]
      calc -2 * cinv * ((1 - c * u)⁻¹ * (-c)) - 1
          = 2 * (cinv * c) / (1 - c * u) - 1 := by ring
        _ = 2 * 1 / (1 - c * u) - 1 := by rw [hcc]
        _ = (1 + c * u) / (1 - c * u) := by field_simp [h1cu]; ring
    have hd0 : deriv f 0 = 1 := by simpa using hderiv_ev.self_of_nhds
    have hd2_0 : iteratedDeriv 2 f 0 = 2 * c := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq,
        ((hasDerivAt_one_add_mul c 0).fun_div (hasDerivAt_one_sub_mul c 0) (by simp)).deriv]
      simp; ring
    refine ⟨0, mem_ball_self zero_lt_one,
      by rw [hd2_0]; exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _), ?_⟩
    rw [bmaPole_apply, hd0, hd2_0]
    simp only [zero_add, sub_zero, norm_zero, sq, mul_zero, norm_div, Complex.norm_ofNat,
      norm_mul, hc_norm, mul_one, div_self (two_ne_zero' ℝ)]

end Prop416

end Papers.arxiv_2510_20065
