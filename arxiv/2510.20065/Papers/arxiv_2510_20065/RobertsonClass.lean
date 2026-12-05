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
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# BMA Pole Localization for the Robertson Class $S_\alpha$

This module formalizes Theorem 4.8 and Remark 4.9 in Section 4 of Hugo Arbeláez, Martin Chuaqui,
Rodrigo Hernández, and Willy Sierra, *On the localization of the poles of the best Möbius
approximations of $f$* (`arXiv:2510.20065`), using `Complex.IsSubordinate`, `Complex.IsSchwarzMap`,
`Complex.IsNormalizedAnalytic`, and `Complex.IsConvexAnalytic`.

## Main declarations

* `Papers.«arxiv-2510.20065».IsRobertson`,
  `Papers.«arxiv-2510.20065».isRobertson_iff`,
  `Papers.«arxiv-2510.20065».isRobertson_iff_isSubordinate`: the Robertson class $S_\alpha$ and its
  subordination equivalence `(Rob)`.
* `Papers.«arxiv-2510.20065».robertsonExtremalFun`,
  `Papers.«arxiv-2510.20065».robertsonExtremalFun_def`,
  `Papers.«arxiv-2510.20065».theorem_4_8_robertson`,
  `Papers.«arxiv-2510.20065».theorem_4_8_robertson_sharp`,
  `Papers.«arxiv-2510.20065».remark_4_9_robertson_zero`: sharp BMA pole bound for $S_\alpha$
  (`|α| < π / 2`) and specialization `α = 0` to `Complex.IsConvexAnalytic`.
* `Papers.«arxiv-2510.20065».robertsonPrintedExtremalFun`,
  `Papers.«arxiv-2510.20065».robertsonPrintedExtremalFun_def`,
  `Papers.«arxiv-2510.20065».robertsonPrintedExtremalFun_counterexample`: counterexample to the
  printed extremal exponent $\lambda = e^{2i\alpha}$ in the proof of Theorem 4.8.

## Source correspondence

Corresponds to `BMA-Polos_1.tex` (Section 4, lines 431–461):

* Equation `(Rob)`, Theorem 4.8 (`\label{Rob1}`), and Remark 4.9:
  `IsRobertson`, `isRobertson_iff_isSubordinate`, `robertsonExtremalFun`,
  `theorem_4_8_robertson`, `theorem_4_8_robertson_sharp`, `remark_4_9_robertson_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology
open scoped ComplexConjugate

/-! ### Private analytic and trigonometric helpers -/

section Helpers

private lemma re_one_add_div_one_sub_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hden_ne : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one hw).ne_zero
  have hden_pos : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  rw [div_re, normSq_eq_norm_sq, ← add_div]
  refine div_pos ?_ hden_pos
  simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, zero_add, zero_sub]
  have hnsq : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
  have hw_sq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hexp : (1 + w.re) * (1 - w.re) + w.im * -w.im = 1 - ‖w‖ ^ 2 := by
    rw [← hnsq]; ring
  linarith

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

private lemma exp_I_mul_ofReal (α : ℝ) :
    Complex.exp (Complex.I * (α : ℂ)) =
      (Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  ring

private lemma exp_neg_I_mul_ofReal (α : ℝ) :
    Complex.exp (-Complex.I * (α : ℂ)) =
      (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) := by
  have harg : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma preSchwarzian_differentiableAt_zero {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f) :
    DifferentiableAt ℂ (preSchwarzian f) 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have han : AnalyticAt ℂ f 0 := hf.analyticAt h0
  have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact han.deriv.deriv.differentiableAt
  exact hd2.div han.deriv.differentiableAt (hf.2 0 h0)

private lemma deriv_one_add_id_mul_preSchwarzian_zero {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) :
    deriv (fun u : ℂ ↦ 1 + u * preSchwarzian f u) 0 = preSchwarzian f 0 := by
  have htot : HasDerivAt (fun u : ℂ ↦ 1 + u * preSchwarzian f u)
      (0 + (1 * preSchwarzian f 0 + (0 : ℂ) * deriv (preSchwarzian f) 0)) 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add
      ((hasDerivAt_id (0 : ℂ)).fun_mul (preSchwarzian_differentiableAt_zero hf).hasDerivAt)
  rw [htot.deriv]
  ring

end Helpers

/-! ### Robertson class `S_α` (Theorem 4.8 and Remark 4.9) -/

section Robertson

/-- The Robertson class `S_α` (`|α| < π / 2`): locally univalent normalized analytic functions
on `Metric.ball (0 : ℂ) 1` satisfying `0 < (exp (I * α) * (1 + z * preSchwarzian f z)).re`. -/
def IsRobertson (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsLocallyUnivalentOnDisc f ∧ Complex.IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (Complex.exp (Complex.I * (α : ℂ)) * (1 + z * preSchwarzian f z)).re

/-- Definitional characterization of `IsRobertson`. -/
@[simp, grind =]
theorem isRobertson_iff {α : ℝ} {f : ℂ → ℂ} :
    IsRobertson α f ↔
      IsLocallyUnivalentOnDisc f ∧ Complex.IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          0 < (Complex.exp (Complex.I * (α : ℂ)) * (1 + z * preSchwarzian f z)).re :=
  Iff.rfl

private lemma robertson_phase_identities {α : ℝ} (hα : |α| < Real.pi / 2) :
    0 < Real.cos α ∧
      1 + Complex.exp (-2 * Complex.I * (α : ℂ)) ≠ 0 ∧
      ‖1 + Complex.exp (-2 * Complex.I * (α : ℂ))‖ =
        ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖ ∧
      ‖1 - Complex.exp (-2 * Complex.I * (α : ℂ))‖ =
        ‖1 - Complex.exp (2 * Complex.I * (α : ℂ))‖ ∧
      ‖1 - Complex.exp (-2 * Complex.I * (α : ℂ))‖ ≤ 2 := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (abs_lt.mp hα)
  have hfac_plus : 1 + Complex.exp (-2 * Complex.I * (α : ℂ)) =
      Complex.exp (-Complex.I * (α : ℂ)) * ((2 * Real.cos α : ℝ) : ℂ) := by
    have h1 : Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (α : ℂ)) =
        Complex.exp (-2 * Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc 1 + Complex.exp (-2 * Complex.I * (α : ℂ))
        = Complex.exp (-Complex.I * (α : ℂ)) *
            (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (-Complex.I * (α : ℂ))) := by
          rw [mul_add, h1, h2]
      _ = Complex.exp (-Complex.I * (α : ℂ)) * ((2 * Real.cos α : ℝ) : ℂ) := by
          rw [exp_I_mul_ofReal, exp_neg_I_mul_ofReal]; push_cast; ring
  have hplus_ne : 1 + Complex.exp (-2 * Complex.I * (α : ℂ)) ≠ 0 := by
    rw [hfac_plus]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (by linarith))
  have hexp_neg : ‖Complex.exp (-2 * Complex.I * (α : ℂ))‖ = 1 := by
    rw [show -2 * Complex.I * (α : ℂ) = ((-2 * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hexp_pos : ‖Complex.exp (2 * Complex.I * (α : ℂ))‖ = 1 := by
    rw [show 2 * Complex.I * (α : ℂ) = ((2 * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hplus_norm : ‖1 + Complex.exp (-2 * Complex.I * (α : ℂ))‖ =
      ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖ := by
    have hmul : 1 + Complex.exp (2 * Complex.I * (α : ℂ)) =
        Complex.exp (2 * Complex.I * (α : ℂ)) * (1 + Complex.exp (-2 * Complex.I * (α : ℂ))) := by
      rw [mul_add, mul_one, ← Complex.exp_add,
        show 2 * Complex.I * (α : ℂ) + -2 * Complex.I * (α : ℂ) = 0 by ring,
        Complex.exp_zero, add_comm]
    rw [hmul, norm_mul, hexp_pos, one_mul]
  have hminus_norm : ‖1 - Complex.exp (-2 * Complex.I * (α : ℂ))‖ =
      ‖1 - Complex.exp (2 * Complex.I * (α : ℂ))‖ := by
    have hmul : -Complex.exp (2 * Complex.I * (α : ℂ)) *
        (1 - Complex.exp (-2 * Complex.I * (α : ℂ))) =
        1 - Complex.exp (2 * Complex.I * (α : ℂ)) := by
      rw [mul_sub, mul_one, neg_mul, ← Complex.exp_add,
        show 2 * Complex.I * (α : ℂ) + -2 * Complex.I * (α : ℂ) = 0 by ring, Complex.exp_zero]
      ring
    rw [← hmul, norm_mul, norm_neg, hexp_pos, one_mul]
  have hminus_le : ‖1 - Complex.exp (-2 * Complex.I * (α : ℂ))‖ ≤ 2 := by
    calc ‖1 - Complex.exp (-2 * Complex.I * (α : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-2 * Complex.I * (α : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hexp_neg]; norm_num
  exact ⟨hcos, hplus_ne, hplus_norm, hminus_norm, hminus_le⟩

/-- **Subordination characterization of the Robertson class `S_α` (equation `(Rob)`)**: for
`|α| < π / 2` and a normalized locally univalent holomorphic function `f`, `IsRobertson α f`
holds if and only if `z ↦ exp (I * α) * (1 + z * preSchwarzian f z)` is subordinate to
`z ↦ (exp (I * α) + exp (-I * α) * z) / (1 - z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem isRobertson_iff_isSubordinate {α : ℝ} (hα : |α| < Real.pi / 2) {f : ℂ → ℂ}
    (hlu : IsLocallyUnivalentOnDisc f) (hf_norm : Complex.IsNormalizedAnalytic f) :
    IsRobertson α f ↔
      Complex.IsSubordinate
        (fun z ↦ Complex.exp (Complex.I * (α : ℂ)) * (1 + z * preSchwarzian f z))
        (fun z ↦ (Complex.exp (Complex.I * (α : ℂ)) +
          Complex.exp (-Complex.I * (α : ℂ)) * z) / (1 - z)) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (abs_lt.mp hα)
  constructor
  · intro hf
    have hpre_diff : DifferentiableOn ℂ (preSchwarzian f) (Metric.ball (0 : ℂ) 1) := by
      intro u hu
      have han : AnalyticAt ℂ f u := hlu.analyticAt hu
      have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) u := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; exact han.deriv.deriv.differentiableAt
      exact (hd2.div han.deriv.differentiableAt (hlu.2 u hu)).differentiableWithinAt
    let G : ℂ → ℂ := fun u ↦ Complex.exp (Complex.I * (α : ℂ)) * (1 + u * preSchwarzian f u)
    let F : ℂ → ℂ := fun u ↦ (G u - Complex.I * (Real.sin α : ℂ)) / (Real.cos α : ℂ)
    have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
      (((differentiableOn_const _).mul ((differentiableOn_const 1).add
        (differentiableOn_id.mul hpre_diff))).sub (differentiableOn_const _)).div_const _
    have hF0 : F 0 = 1 := by
      dsimp [F, G]; simp only [zero_mul, add_zero, mul_one]; rw [exp_I_mul_ofReal]
      have hcos_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
      field_simp [hcos_ne]; ring
    have hF_car : Complex.IsNormalizedCaratheodory F := by
      rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
      refine ⟨⟨hF_diff, fun u hu ↦ ?_⟩, hF0⟩
      dsimp [F]
      rw [div_ofReal_re, sub_re]
      simp only [mul_re, I_re, zero_mul, I_im, ofReal_re, ofReal_im, mul_zero, sub_self, sub_zero]
      exact div_nonneg (hf.2.2 u hu).le hcos.le
    obtain ⟨w, hw_diff, hw0, hw_norm, hF_eq⟩ :=
      Complex.isNormalizedCaratheodory_iff_exists_schwarz.mp hF_car
    have hw_maps : MapsTo w (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
      fun u hu ↦ mem_ball_zero_iff.mpr ((hw_norm u hu).trans_lt (mem_ball_zero_iff.mp hu))
    refine Complex.isSubordinate_iff.mpr ⟨w, Complex.isSchwarzMap_iff.mpr ⟨hw_diff, hw_maps, hw0⟩,
      fun u hu ↦ ?_⟩
    have h1wu_ne : 1 - w u ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hw_maps hu))).ne_zero
    have hFu := hF_eq u hu
    have hcos_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
    have hGu : G u = (Real.cos α : ℂ) * ((1 + w u) / (1 - w u)) + Complex.I * (Real.sin α : ℂ) :=
      by linear_combination (div_eq_iff hcos_ne).mp hFu
    rw [Function.comp_apply]
    change G u = _
    rw [hGu, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
    field_simp [h1wu_ne]; ring
  · intro hsub_all
    obtain ⟨w, hw, hsub⟩ := Complex.isSubordinate_iff.mp hsub_all
    refine ⟨hlu, hf_norm, fun z hz ↦ ?_⟩
    have hwz_lt : ‖w z‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hz)
    have h1wz_ne : 1 - w z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hwz_lt).ne_zero
    have hsub_z := hsub hz
    rw [Function.comp_apply] at hsub_z
    dsimp only at hsub_z
    have hid : (Complex.exp (Complex.I * (α : ℂ)) +
        Complex.exp (-Complex.I * (α : ℂ)) * w z) / (1 - w z) =
        (Real.cos α : ℂ) * ((1 + w z) / (1 - w z)) + Complex.I * (Real.sin α : ℂ) := by
      rw [exp_I_mul_ofReal, exp_neg_I_mul_ofReal]; field_simp [h1wz_ne]; ring
    rw [hsub_z, hid, add_re]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, one_mul, sub_self,
      add_zero]
    exact mul_pos hcos (re_one_add_div_one_sub_pos hwz_lt)

/-- The Robertson extremal family `z ↦ ((1 - z) ^ (-λ) - 1) / λ` with `λ = exp (-2 * I * α)`. -/
noncomputable def robertsonExtremalFun (α : ℝ) (z : ℂ) : ℂ :=
  let lam := Complex.exp (-2 * Complex.I * (α : ℂ))
  ((1 - z) ^ (-lam) - 1) / lam

/-- Definitional formula for `robertsonExtremalFun`. -/
theorem robertsonExtremalFun_def (α : ℝ) :
    robertsonExtremalFun α = fun z ↦
      let lam := Complex.exp (-2 * Complex.I * (α : ℂ))
      ((1 - z) ^ (-lam) - 1) / lam :=
  rfl

/-- The function with the exponent sign `λ = exp (2 * I * α)` printed in the proof of Theorem 4.8
in `BMA-Polos_1.tex`. -/
noncomputable def robertsonPrintedExtremalFun (α : ℝ) (z : ℂ) : ℂ :=
  let lam := Complex.exp (2 * Complex.I * (α : ℂ))
  ((1 - z) ^ (-lam) - 1) / lam

/-- Definitional formula for `robertsonPrintedExtremalFun`. -/
theorem robertsonPrintedExtremalFun_def (α : ℝ) :
    robertsonPrintedExtremalFun α = fun z ↦
      let lam := Complex.exp (2 * Complex.I * (α : ℂ))
      ((1 - z) ^ (-lam) - 1) / lam :=
  rfl

/-- **Theorem 4.8**: if `|α| < π / 2` and `f ∈ S_α`, then
`(2 - ‖1 - exp (2 * I * α)‖ * ‖z‖) / ‖1 + exp (2 * I * α)‖ ≤ ‖bmaPole f z‖` for all
`z ∈ Metric.ball (0 : ℂ) 1` with `f''(z) ≠ 0`. -/
theorem theorem_4_8_robertson {α : ℝ} (hα : |α| < Real.pi / 2) {f : ℂ → ℂ}
    (hf : IsRobertson α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    (2 - ‖1 - Complex.exp (2 * Complex.I * (α : ℂ))‖ * ‖z‖) /
        ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖ ≤ ‖bmaPole f z‖ := by
  obtain ⟨_, hplus_ne, hplus_norm, hminus_norm, hminus_le⟩ := robertson_phase_identities hα
  obtain ⟨w, hw, hrob_sub⟩ := Complex.isSubordinate_iff.mp
    ((isRobertson_iff_isSubordinate hα hf.1 hf.2.1).mp hf)
  have hdw0 : ‖deriv w 0‖ ≤ 1 := by
    simpa [dslope_same] using hw.norm_dslope_le_one (mem_ball_self zero_lt_one)
  set lam : ℂ := Complex.exp (-2 * Complex.I * (α : ℂ))
  have hexp_pos_ne : Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hsub : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      1 + u * preSchwarzian f u = (1 + lam * w u) / (1 - w u) := by
    intro u hu
    have h1wu_ne : 1 - w u ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hw.mapsTo hu))).ne_zero
    have hlam_eq : Complex.exp (Complex.I * (α : ℂ)) * lam =
        Complex.exp (-Complex.I * (α : ℂ)) := by
      dsimp [lam]; rw [← Complex.exp_add]; congr 1; ring
    have hsu := hrob_sub hu
    rw [Function.comp_apply] at hsu
    dsimp only at hsu
    apply mul_left_cancel₀ hexp_pos_ne
    rw [hsu, ← mul_div_assoc, mul_add, mul_one, ← mul_assoc, hlam_eq]
  have hP_ne : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hf.1.2 z hz)
  have hden_pos : 0 < ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖ := by
    rw [← hplus_norm]; exact norm_pos_iff.mpr hplus_ne
  by_cases hz0 : z = 0
  · subst hz0
    have hw_at : HasDerivAt w (deriv w 0) 0 :=
      (hw.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hR_deriv : deriv (fun u : ℂ ↦ (1 + lam * w u) / (1 - w u)) 0 =
        (1 + lam) * deriv w 0 := by
      have hnum : HasDerivAt (fun u : ℂ ↦ 1 + lam * w u) (lam * deriv w 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add (hw_at.const_mul lam)
      have hden : HasDerivAt (fun u : ℂ ↦ 1 - w u) (-deriv w 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub hw_at
      have hq := hnum.fun_div hden (by simp [hw.map_zero])
      rw [hq.deriv, hw.map_zero]; ring
    have hev : (fun u : ℂ ↦ 1 + u * preSchwarzian f u) =ᶠ[𝓝 (0 : ℂ)]
        fun u ↦ (1 + lam * w u) / (1 - w u) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu; exact hsub u hu
    have hP0_eq : preSchwarzian f 0 = (1 + lam) * deriv w 0 := by
      rw [← deriv_one_add_id_mul_preSchwarzian_zero hf.1, hev.deriv_eq, hR_deriv]
    have hP0_norm : ‖preSchwarzian f 0‖ ≤ ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖ := by
      rw [hP0_eq, norm_mul, hplus_norm]; nlinarith [norm_nonneg (deriv w 0)]
    rw [bmaPole_eq_add_two_div_preSchwarzian]
    simp only [zero_add, norm_zero, mul_zero, sub_zero, norm_div, Complex.norm_ofNat]
    rw [div_le_div_iff₀ hden_pos (norm_pos_iff.mpr hP_ne)]
    nlinarith
  · have hsub_z := hsub z hz
    have h1wz_ne : 1 - w z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hw.mapsTo hz))).ne_zero
    have hwz_ne : w z ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero, sub_zero, div_one] at hsub_z
      have hprod : z * preSchwarzian f z = 0 := by linear_combination hsub_z
      exact (mul_eq_zero.mp hprod).elim hz0 hP_ne
    have hzp : z * preSchwarzian f z = (1 + lam) * w z / (1 - w z) := by
      have h1 : z * preSchwarzian f z = (1 + lam * w z) / (1 - w z) - 1 := by
        linear_combination hsub_z
      rw [h1]; field_simp [h1wz_ne]; ring
    have htwo_div : 2 / preSchwarzian f z = 2 * z * (1 - w z) / ((1 + lam) * w z) := by
      have hmul : preSchwarzian f z * (2 * z * (1 - w z) / ((1 + lam) * w z)) = 2 := by
        calc preSchwarzian f z * (2 * z * (1 - w z) / ((1 + lam) * w z))
            = (z * preSchwarzian f z) * (2 * (1 - w z) / ((1 + lam) * w z)) := by ring
          _ = ((1 + lam) * w z / (1 - w z)) * (2 * (1 - w z) / ((1 + lam) * w z)) := by rw [hzp]
          _ = 2 := by field_simp [h1wz_ne, hplus_ne, hwz_ne]
      exact (eq_div_of_mul_eq hP_ne (by rw [mul_comm]; exact hmul)).symm
    have hpole_eq : bmaPole f z = (z / w z) * ((2 - (1 - lam) * w z) / (1 + lam)) := by
      rw [bmaPole_eq_add_two_div_preSchwarzian, htwo_div]; field_simp [hplus_ne, hwz_ne]; ring
    rw [hpole_eq, norm_mul, norm_div, norm_div, hplus_norm]
    have hzw_ge : 1 ≤ ‖z‖ / ‖w z‖ :=
      (one_le_div (norm_pos_iff.mpr hwz_ne)).mpr (hw.norm_le_norm hz)
    have hnum_ge : 2 - ‖1 - Complex.exp (2 * Complex.I * (α : ℂ))‖ * ‖z‖ ≤
        ‖2 - (1 - lam) * w z‖ := by
      rw [← hminus_norm]
      calc 2 - ‖1 - lam‖ * ‖z‖ ≤ 2 - ‖1 - lam‖ * ‖w z‖ := by
            nlinarith [norm_nonneg (1 - lam), hw.norm_le_norm hz]
        _ = ‖(2 : ℂ)‖ - ‖(1 - lam) * w z‖ := by rw [Complex.norm_ofNat, norm_mul]
        _ ≤ ‖2 - (1 - lam) * w z‖ := norm_sub_norm_le 2 _
    have hnum_nonneg : 0 ≤ 2 - ‖1 - Complex.exp (2 * Complex.I * (α : ℂ))‖ * ‖z‖ := by
      rw [← hminus_norm]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    calc (2 - ‖1 - Complex.exp (2 * Complex.I * (α : ℂ))‖ * ‖z‖) /
            ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖
        = 1 * ((2 - ‖1 - Complex.exp (2 * Complex.I * (α : ℂ))‖ * ‖z‖) /
            ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖) := (one_mul _).symm
      _ ≤ (‖z‖ / ‖w z‖) *
            (‖2 - (1 - lam) * w z‖ / ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖) :=
          mul_le_mul hzw_ge (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
            (div_nonneg hnum_nonneg hden_pos.le) (by positivity)

private lemma robertson_family_props {lam : ℂ} (hlam : lam ≠ 0) :
    let g : ℂ → ℂ := fun z ↦ ((1 - z) ^ (-lam) - 1) / lam
    IsLocallyUnivalentOnDisc g ∧ Complex.IsNormalizedAnalytic g ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian g z = (1 + lam) / (1 - z) := by
  intro g
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := fun z hz ↦ by
    simpa using one_sub_mul_mem_slitPlane (c := 1) (by simp) hz
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hslit z hz)
  have hev_g : ∀ z ∈ Metric.ball (0 : ℂ) 1, g =ᶠ[𝓝 z]
      fun w ↦ (Complex.exp ((-lam) * Complex.log (1 - w)) - 1) / lam := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [g, Complex.cpow_def_of_ne_zero (h1z_ne w hw), mul_comm]
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv g z = Complex.exp ((-lam - 1) * Complex.log (1 - z)) := by
    intro z hz
    have h1sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using hasDerivAt_one_sub_mul 1 z
    have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
      (Complex.hasDerivAt_log (hslit z hz)).comp z h1sub
    have htot := (((hlog.const_mul (-lam)).cexp).sub_const 1).div_const lam
    rw [(hev_g z hz).deriv_eq, htot.deriv]
    have hinv : (1 - z)⁻¹ = Complex.exp (-Complex.log (1 - z)) := by
      rw [Complex.exp_neg, Complex.exp_log (h1z_ne z hz)]
    calc (Complex.exp ((-lam) * Complex.log (1 - z)) * ((-lam) * ((1 - z)⁻¹ * (-1)))) / lam
        = Complex.exp ((-lam) * Complex.log (1 - z)) * (1 - z)⁻¹ := by
          field_simp [hlam, h1z_ne z hz]
      _ = Complex.exp ((-lam) * Complex.log (1 - z) + -Complex.log (1 - z)) := by
          rw [hinv, ← Complex.exp_add]
      _ = Complex.exp ((-lam - 1) * Complex.log (1 - z)) := by congr 1; ring
  have hdiff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have h1sub : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) z := by
      simpa using (hasDerivAt_one_sub_mul 1 z).differentiableAt
    have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - w)) z :=
      (Complex.differentiableAt_log (hslit z hz)).comp z h1sub
    exact ((hev_g z hz).differentiableAt_iff.mpr
      (((hlog.const_mul (-lam)).cexp.sub_const 1).div_const lam)).differentiableWithinAt
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z ≠ 0 := fun z hz ↦ by
    rw [hderiv_eq z hz]; exact Complex.exp_ne_zero _
  have hpre : ∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian g z = (1 + lam) / (1 - z) := by
    intro z hz
    have h1sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using hasDerivAt_one_sub_mul 1 z
    have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
      (Complex.hasDerivAt_log (hslit z hz)).comp z h1sub
    have hev : deriv g =ᶠ[𝓝 z] fun w ↦ Complex.exp ((-lam - 1) * Complex.log (1 - w)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact hderiv_eq w hw
    have hd2 : iteratedDeriv 2 g z =
        Complex.exp ((-lam - 1) * Complex.log (1 - z)) * ((-lam - 1) * ((1 - z)⁻¹ * (-1))) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
      exact ((hlog.const_mul (-lam - 1)).cexp).deriv
    rw [preSchwarzian_apply, hd2, hderiv_eq z hz]
    field_simp [Complex.exp_ne_zero _, h1z_ne z hz]; ring
  exact ⟨⟨hdiff, hd1⟩,
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨hdiff, by simp [g], by rw [hderiv_eq 0 (mem_ball_self zero_lt_one)]; simp⟩,
    hpre⟩

/-- **Sharpness of Theorem 4.8**: for `|α| < π / 2`, `robertsonExtremalFun α` lies in `S_α`
and attains equality in Theorem 4.8 at every radius `r ∈ [0, 1)`. -/
theorem theorem_4_8_robertson_sharp {α r : ℝ} (hα : |α| < Real.pi / 2)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsRobertson α (robertsonExtremalFun α) ∧
      ∃ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ = r ∧
        iteratedDeriv 2 (robertsonExtremalFun α) z ≠ 0 ∧
        ‖bmaPole (robertsonExtremalFun α) z‖ =
          (2 - ‖1 - Complex.exp (2 * Complex.I * (α : ℂ))‖ * ‖z‖) /
            ‖1 + Complex.exp (2 * Complex.I * (α : ℂ))‖ := by
  obtain ⟨hcos, hplus_ne, hplus_norm, hminus_norm, hminus_le⟩ := robertson_phase_identities hα
  set lam : ℂ := Complex.exp (-2 * Complex.I * (α : ℂ))
  obtain ⟨hlu, hnorm, hpre_eq⟩ := robertson_family_props (lam := lam) (Complex.exp_ne_zero _)
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (by simpa using one_sub_mul_mem_slitPlane (c := 1) (by simp) hz)
  have hrob : IsRobertson α (robertsonExtremalFun α) := by
    refine ⟨hlu, hnorm, fun z hz ↦ ?_⟩
    have hpre_z : preSchwarzian (robertsonExtremalFun α) z = (1 + lam) / (1 - z) :=
      hpre_eq z hz
    rw [hpre_z]
    have hcurv : Complex.exp (Complex.I * (α : ℂ)) * (1 + z * ((1 + lam) / (1 - z))) =
        (Real.cos α : ℂ) * ((1 + z) / (1 - z)) + Complex.I * (Real.sin α : ℂ) := by
      have hlam_eq : Complex.exp (Complex.I * (α : ℂ)) * lam =
          Complex.exp (-Complex.I * (α : ℂ)) := by
        dsimp [lam]; rw [← Complex.exp_add]; congr 1; ring
      have h1 : Complex.exp (Complex.I * (α : ℂ)) * (1 + z * ((1 + lam) / (1 - z))) =
          (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (-Complex.I * (α : ℂ)) * z) /
            (1 - z) := by
        rw [← hlam_eq]; field_simp [h1z_ne z hz]; ring
      rw [h1, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]; field_simp [h1z_ne z hz]; ring
    rw [hcurv, add_re]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, one_mul, sub_self,
      add_zero]
    exact mul_pos hcos (re_one_add_div_one_sub_pos (mem_ball_zero_iff.mp hz))
  refine ⟨hrob, ?_⟩
  let u : ℂ := if 1 - lam = 0 then 1 else ((‖1 - lam‖ : ℝ) : ℂ) / (1 - lam)
  have hu_norm : ‖u‖ = 1 := by
    by_cases h0 : 1 - lam = 0
    · simp [u, h0]
    · simp only [u, ite_eq_right_iff.mpr (fun h ↦ absurd h h0), norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  have hu_mul : (1 - lam) * u = ((‖1 - lam‖ : ℝ) : ℂ) := by
    by_cases h0 : 1 - lam = 0
    · simp [u, h0]
    · simp only [u, ite_eq_right_iff.mpr (fun h ↦ absurd h h0), mul_div_cancel₀ _ h0]
  let z : ℂ := (r : ℂ) * u
  have hz_norm : ‖z‖ = r := by
    dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hu_norm, mul_one]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; exact hr1
  have hpre_z : preSchwarzian (robertsonExtremalFun α) z = (1 + lam) / (1 - z) := hpre_eq z hz_mem
  have hp_ne : preSchwarzian (robertsonExtremalFun α) z ≠ 0 := by
    rw [hpre_z]; exact div_ne_zero hplus_ne (h1z_ne z hz_mem)
  have h2_ne : iteratedDeriv 2 (robertsonExtremalFun α) z ≠ 0 := fun h2 ↦ by
    apply hp_ne; rw [preSchwarzian_apply, h2, zero_div]
  have hpole_eq : bmaPole (robertsonExtremalFun α) z = (2 - (1 - lam) * z) / (1 + lam) := by
    rw [bmaPole_eq_add_two_div_preSchwarzian, hpre_z]
    field_simp [hplus_ne, h1z_ne z hz_mem]; ring
  refine ⟨z, hz_mem, hz_norm, h2_ne, ?_⟩
  rw [hpole_eq, norm_div, hplus_norm, hz_norm, ← hminus_norm]
  have hnum_eq : 2 - (1 - lam) * z = ((2 - ‖1 - lam‖ * r : ℝ) : ℂ) := by
    dsimp [z]; rw [← mul_assoc, mul_comm (1 - lam) (r : ℂ), mul_assoc, hu_mul]; push_cast; ring
  rw [hnum_eq, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]

/-- **Remark 4.9 (convex special case `α = 0`)**: `IsRobertson 0 f` implies `IsConvexOnDisc f`,
`Complex.IsConvexAnalytic f`, and `1 ≤ ‖bmaPole f z‖` for all `z ∈ Metric.ball (0 : ℂ) 1` with
`f''(z) ≠ 0`. -/
theorem remark_4_9_robertson_zero {f : ℂ → ℂ} (hf : IsRobertson 0 f) :
    IsConvexOnDisc f ∧ Complex.IsConvexAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 → 1 ≤ ‖bmaPole f z‖ := by
  have hcurv : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * preSchwarzian f z).re := fun z hz ↦ by
    simpa using hf.2.2 z hz
  refine ⟨⟨hf.1, hcurv⟩, ?_, fun z hz h2 ↦ ?_⟩
  · refine Complex.isConvexAnalytic_iff.mpr ⟨hf.2.1, hf.1.2, fun z hz ↦ ?_⟩
    have hid2 : deriv (deriv f) z = iteratedDeriv 2 f z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hid2, mul_div_assoc, ← preSchwarzian_apply]
    exact hcurv z hz
  · have h := theorem_4_8_robertson (by simp [Real.pi_pos]) hf hz h2
    have hnum : (1 : ℂ) - Complex.exp (2 * Complex.I * (0 : ℝ)) = 0 := by simp
    have hden : (1 : ℂ) + Complex.exp (2 * Complex.I * (0 : ℝ)) = 2 := by
      simp only [ofReal_zero, mul_zero, Complex.exp_zero]; norm_num
    rw [hnum, hden, norm_zero, Complex.norm_ofNat] at h
    linarith

/-- **Counterexample to the printed extremal exponent in Theorem 4.8 (`BMA-Polos_1.tex`, lines
453–455)**: for $\alpha = \pi/4$, the printed function `robertsonPrintedExtremalFun (π / 4)` with
$\lambda = e^{2i\alpha} = i$ fails `IsRobertson (π / 4)` at $z_0 = (1 + i)/2 \in \mathbb{D}$, where
$\mathrm{Re}(e^{i\pi/4}(1 + z_0 f''(z_0)/f'(z_0))) = -\sqrt{2}/2 < 0$. -/
theorem robertsonPrintedExtremalFun_counterexample :
    let α := Real.pi / 4
    let f := robertsonPrintedExtremalFun α
    let z₀ : ℂ := (1 + Complex.I) / 2
    |α| < Real.pi / 2 ∧ z₀ ∈ Metric.ball (0 : ℂ) 1 ∧
      (Complex.exp (Complex.I * (α : ℂ)) * (1 + z₀ * preSchwarzian f z₀)).re =
        -Real.sqrt 2 / 2 ∧ ¬ IsRobertson α f := by
  intro α f z₀
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_abs : |α| < Real.pi / 2 := by
    rw [abs_of_pos hα_pos]; dsimp [α]; linarith [Real.pi_pos]
  have hz₀_norm_sq : ‖z₀‖ ^ 2 = 1 / 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [z₀, div_re, div_im, add_re, add_im, one_re, one_im, I_re, I_im, re_ofNat,
      im_ofNat]
    norm_num
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [hz₀_norm_sq]; norm_num)
  set lam : ℂ := Complex.exp (2 * Complex.I * (α : ℂ))
  have hlam_val : lam = Complex.I := by
    dsimp [lam, α]
    have harg : 2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  obtain ⟨_, _, hpre_eq⟩ := robertson_family_props (lam := lam) (Complex.exp_ne_zero _)
  have h1z₀_ne : 1 - z₀ ≠ 0 := by
    intro h0
    have hz1 : z₀ = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, norm_one] at hz₀_norm_sq; norm_num at hz₀_norm_sq
  have hpre_z₀ : preSchwarzian f z₀ = (1 + Complex.I) / (1 - z₀) := by
    have h1 := hpre_eq z₀ hz₀_mem
    change preSchwarzian f z₀ = (1 + lam) / (1 - z₀) at h1
    rwa [hlam_val] at h1
  have hcurv_z₀ : 1 + z₀ * preSchwarzian f z₀ = Complex.I := by
    rw [hpre_z₀]
    have h1I : 1 - Complex.I ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    have hden : 1 - z₀ = (1 - Complex.I) / 2 := by
      dsimp [z₀]
      ring
    rw [hden]
    dsimp [z₀]
    field_simp [h1I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hexp_α : Complex.exp (Complex.I * (α : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [exp_I_mul_ofReal]
    dsimp [α]
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hval : (Complex.exp (Complex.I * (α : ℂ)) * (1 + z₀ * preSchwarzian f z₀)).re =
      -Real.sqrt 2 / 2 := by
    rw [hcurv_z₀, hexp_α]
    have hmul : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) * Complex.I =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (-1 + Complex.I) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hmul, mul_re, ofReal_re, ofReal_im]
    simp only [add_re, neg_re, one_re, I_re, add_im, neg_im, one_im, I_im]
    ring
  refine ⟨hα_abs, hz₀_mem, hval, fun hrob ↦ ?_⟩
  have hpos := hrob.2.2 z₀ hz₀_mem
  rw [hval] at hpos
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  linarith

end Robertson

end Papers.arxiv_2510_20065
