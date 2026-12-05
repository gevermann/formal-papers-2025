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
public import Papers.arxiv_2510_20065.ConvexSubclasses
public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# BMA Pole Localization for Janowski Convex Mappings

This module formalizes Theorem 4.6 and Remark 4.7 in Section 4 of Hugo Arbeláez, Martin Chuaqui,
Rodrigo Hernández, and Willy Sierra, *On the localization of the poles of the best Möbius
approximations of $f$* (`arXiv:2510.20065`), using `Complex.IsSubordinate`, `Complex.IsSchwarzMap`,
`Complex.IsNormalizedAnalytic`, and `Complex.IsConvexOfOrder`.

## Main declarations

* `Papers.«arxiv-2510.20065».IsJanowskiConvex`,
  `Papers.«arxiv-2510.20065».isJanowskiConvex_iff`: Janowski convex class defined by subordination
  of `1 + z * preSchwarzian f z` to `(1 + A * z) / (1 + B * z)`.
* `Papers.«arxiv-2510.20065».janowskiExtremalFun`,
  `Papers.«arxiv-2510.20065».janowskiExtremalFun_def`,
  `Papers.«arxiv-2510.20065».janowskiExtremalFun_isNormalizedAnalytic`: three-branch Janowski
  extremal function.
* `Papers.«arxiv-2510.20065».theorem_4_6_janowski`,
  `Papers.«arxiv-2510.20065».theorem_4_6_janowski_sharp`: sharp lower bound
  `(2 - |A + B| * ‖z‖) / (A - B) ≤ ‖bmaPole f z‖` for `-1 ≤ B < A ≤ 1`.
* `Papers.«arxiv-2510.20065».remark_4_7_janowski_convex`,
  `Papers.«arxiv-2510.20065».remark_4_7_janowski_convex_order`,
  `Papers.«arxiv-2510.20065».remark_4_7_janowski_isConvexOfOrder`: special cases `A = 1, B = -1`
  (convex), `A = 1, B = -1 + 2 * α` (Remark 4.7 bound), and `A = 1 - 2 * α, B = -1`
  (`Complex.IsConvexOfOrder α`).

## Source correspondence

Corresponds to `BMA-Polos_1.tex` (Section 4, lines 386–430):

* Equation `(F)`, Theorem 4.6 (`\label{Jano}`, `\label{G}`), and Remark 4.7:
  `IsJanowskiConvex`, `janowskiExtremalFun`, `theorem_4_6_janowski`, `theorem_4_6_janowski_sharp`,
  `remark_4_7_janowski_convex`, `remark_4_7_janowski_convex_order`,
  `remark_4_7_janowski_isConvexOfOrder`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology
open scoped ComplexConjugate

/-! ### Private analytic helpers -/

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

private lemma one_add_mul_mem_slitPlane {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + c * z ∈ Complex.slitPlane := by
  have h := one_sub_mul_mem_slitPlane (c := -c) (by simpa using hc) hz
  simpa [neg_mul, sub_neg_eq_add] using h

private lemma hasDerivAt_one_add_mul (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 + c * w) c z :=
  ((hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_id z).const_mul c)).congr_deriv (by ring)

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

/-! ### Janowski convex functions (Theorem 4.6 and Remark 4.7) -/

section Janowski

/-- A locally univalent holomorphic function `f` on `Metric.ball (0 : ℂ) 1` is Janowski convex
with parameters `(A, B)` if `1 + z * preSchwarzian f z` is subordinate (`Complex.IsSubordinate`)
to `z ↦ (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z)` on `Metric.ball (0 : ℂ) 1`. -/
def IsJanowskiConvex (A B : ℝ) (f : ℂ → ℂ) : Prop :=
  IsLocallyUnivalentOnDisc f ∧
    Complex.IsSubordinate
      (fun z ↦ 1 + z * preSchwarzian f z)
      (fun z ↦ (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z))

/-- Definitional characterization of `IsJanowskiConvex`. -/
@[simp, grind =]
theorem isJanowskiConvex_iff {A B : ℝ} {f : ℂ → ℂ} :
    IsJanowskiConvex A B f ↔
      IsLocallyUnivalentOnDisc f ∧
        Complex.IsSubordinate
          (fun z ↦ 1 + z * preSchwarzian f z)
          (fun z ↦ (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z)) :=
  Iff.rfl

/-- The three-branch extremal function in Theorem 4.6 for Janowski convex functions with
parameters `-1 ≤ B < A ≤ 1`. -/
noncomputable def janowskiExtremalFun (A B : ℝ) (z : ℂ) : ℂ :=
  if A ≠ 0 ∧ B ≠ 0 then
    ((1 : ℂ) / (A : ℂ)) * (((1 + (B : ℂ) * z) ^ ((A / B : ℝ) : ℂ)) - 1)
  else if A = 0 then
    ((1 : ℂ) / (B : ℂ)) * Complex.log (1 + (B : ℂ) * z)
  else
    ((1 : ℂ) / (A : ℂ)) * (Complex.exp ((A : ℂ) * z) - 1)

/-- Definitional formula for `janowskiExtremalFun`. -/
theorem janowskiExtremalFun_def (A B : ℝ) :
    janowskiExtremalFun A B = fun z ↦
      if A ≠ 0 ∧ B ≠ 0 then
        ((1 : ℂ) / (A : ℂ)) * (((1 + (B : ℂ) * z) ^ ((A / B : ℝ) : ℂ)) - 1)
      else if A = 0 then
        ((1 : ℂ) / (B : ℂ)) * Complex.log (1 + (B : ℂ) * z)
      else
        ((1 : ℂ) / (A : ℂ)) * (Complex.exp ((A : ℂ) * z) - 1) :=
  rfl

/-- **Theorem 4.6**: if `-1 ≤ B < A ≤ 1` and `f` is Janowski convex with parameters `(A, B)`, then
`(2 - |A + B| * ‖z‖) / (A - B) ≤ ‖bmaPole f z‖` for all `z ∈ Metric.ball (0 : ℂ) 1` with
`f''(z) ≠ 0`. -/
theorem theorem_4_6_janowski {A B : ℝ} (hB1 : -1 ≤ B) (hBA : B < A) (hA1 : A ≤ 1)
    {f : ℂ → ℂ} (hf : IsJanowskiConvex A B f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    (2 - |A + B| * ‖z‖) / (A - B) ≤ ‖bmaPole f z‖ := by
  have hAB_pos : 0 < A - B := by linarith
  have hAB_ne : ((A - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAB_pos.ne'
  obtain ⟨hlu, hsub_all⟩ := hf
  obtain ⟨w, hw, hsub⟩ := Complex.isSubordinate_iff.mp hsub_all
  have hdw0 : ‖deriv w 0‖ ≤ 1 := by
    simpa [dslope_same] using hw.norm_dslope_le_one (mem_ball_self zero_lt_one)
  have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB1, by linarith⟩
  have hAB_sum_abs : |A + B| ≤ 2 := by
    calc |A + B| ≤ |A| + |B| := abs_add_le A B
      _ ≤ 1 + 1 := add_le_add (abs_le.mpr ⟨by linarith, hA1⟩) hB_abs
      _ = 2 := by norm_num
  have hP_ne : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hlu.2 z hz)
  have hden_w : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 + (B : ℂ) * w u ≠ 0 := by
    intro u hu
    have hwu_lt : ‖w u‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hu)
    have hnorm_lt : ‖-(B : ℂ) * w u‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg (w u)]
    simpa [neg_mul, sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hnorm_lt).ne_zero
  by_cases hz0 : z = 0
  · subst hz0
    have hw_at : HasDerivAt w (deriv w 0) 0 :=
      (hw.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hH_deriv :
        deriv (fun u : ℂ ↦ (1 + (A : ℂ) * w u) / (1 + (B : ℂ) * w u)) 0 =
          ((A - B : ℝ) : ℂ) * deriv w 0 := by
      have hnum : HasDerivAt (fun u : ℂ ↦ 1 + (A : ℂ) * w u) ((A : ℂ) * deriv w 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add (hw_at.const_mul (A : ℂ))
      have hden : HasDerivAt (fun u : ℂ ↦ 1 + (B : ℂ) * w u) ((B : ℂ) * deriv w 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add (hw_at.const_mul (B : ℂ))
      have hq := hnum.fun_div hden (hden_w 0 hz)
      rw [hq.deriv, hw.map_zero]
      push_cast
      ring
    have hev : (fun u : ℂ ↦ 1 + u * preSchwarzian f u) =ᶠ[𝓝 (0 : ℂ)]
        fun u ↦ (1 + (A : ℂ) * w u) / (1 + (B : ℂ) * w u) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      exact hsub hu
    have hP0_eq : preSchwarzian f 0 = ((A - B : ℝ) : ℂ) * deriv w 0 := by
      rw [← deriv_one_add_id_mul_preSchwarzian_zero hlu, hev.deriv_eq, hH_deriv]
    have hP0_norm : ‖preSchwarzian f 0‖ ≤ A - B := by
      rw [hP0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hAB_pos.le]
      nlinarith [norm_nonneg (deriv w 0)]
    rw [bmaPole_eq_add_two_div_preSchwarzian]
    simp only [zero_add, norm_zero, mul_zero, sub_zero, norm_div, Complex.norm_ofNat]
    rw [div_le_div_iff₀ hAB_pos (norm_pos_iff.mpr hP_ne)]
    nlinarith
  · have hsub_z : 1 + z * preSchwarzian f z = (1 + (A : ℂ) * w z) / (1 + (B : ℂ) * w z) :=
      hsub hz
    have hden_z := hden_w z hz
    have hwz_ne : w z ≠ 0 := by
      intro h0
      rw [h0] at hsub_z
      simp only [mul_zero, add_zero, div_one] at hsub_z
      have hprod : z * preSchwarzian f z = 0 := by linear_combination hsub_z
      exact (mul_eq_zero.mp hprod).elim hz0 hP_ne
    have hzp : z * preSchwarzian f z = ((A - B : ℝ) : ℂ) * w z / (1 + (B : ℂ) * w z) := by
      have h1 : z * preSchwarzian f z = (1 + (A : ℂ) * w z) / (1 + (B : ℂ) * w z) - 1 := by
        linear_combination hsub_z
      rw [h1]
      push_cast
      rw [div_sub_one hden_z]
      ring
    have htwo_div : 2 / preSchwarzian f z =
        2 * z * (1 + (B : ℂ) * w z) / (((A - B : ℝ) : ℂ) * w z) := by
      have hden_z' : 1 + w z * (B : ℂ) ≠ 0 := by rwa [mul_comm]
      have hmul : preSchwarzian f z *
          (2 * z * (1 + (B : ℂ) * w z) / (((A - B : ℝ) : ℂ) * w z)) = 2 := by
        calc preSchwarzian f z * (2 * z * (1 + (B : ℂ) * w z) / (((A - B : ℝ) : ℂ) * w z))
            = (z * preSchwarzian f z) *
                (2 * (1 + (B : ℂ) * w z) / (((A - B : ℝ) : ℂ) * w z)) := by ring
          _ = (((A - B : ℝ) : ℂ) * w z / (1 + (B : ℂ) * w z)) *
                (2 * (1 + (B : ℂ) * w z) / (((A - B : ℝ) : ℂ) * w z)) := by rw [hzp]
          _ = 2 := by field_simp [hden_z, hden_z', hAB_ne, hwz_ne]
      exact (eq_div_of_mul_eq hP_ne (by rw [mul_comm]; exact hmul)).symm
    have hpole_eq : bmaPole f z =
        (z / w z) * ((2 + ((A + B : ℝ) : ℂ) * w z) / ((A - B : ℝ) : ℂ)) := by
      rw [bmaPole_eq_add_two_div_preSchwarzian, htwo_div]
      push_cast at hAB_ne ⊢
      field_simp [hAB_ne, hwz_ne]
      ring
    rw [hpole_eq, norm_mul, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hAB_pos.le]
    have hzw_ge : 1 ≤ ‖z‖ / ‖w z‖ :=
      (one_le_div (norm_pos_iff.mpr hwz_ne)).mpr (hw.norm_le_norm hz)
    have hnum_ge : 2 - |A + B| * ‖z‖ ≤ ‖2 + ((A + B : ℝ) : ℂ) * w z‖ := by
      calc 2 - |A + B| * ‖z‖ ≤ 2 - |A + B| * ‖w z‖ := by
            nlinarith [abs_nonneg (A + B), hw.norm_le_norm hz]
        _ = ‖(2 : ℂ)‖ - ‖-(((A + B : ℝ) : ℂ) * w z)‖ := by
            rw [Complex.norm_ofNat, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖(2 : ℂ) - -(((A + B : ℝ) : ℂ) * w z)‖ := norm_sub_norm_le (2 : ℂ) _
        _ = ‖2 + ((A + B : ℝ) : ℂ) * w z‖ := by rw [sub_neg_eq_add]
    have hnum_nonneg : 0 ≤ 2 - |A + B| * ‖z‖ := by
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z, abs_nonneg (A + B)]
    calc (2 - |A + B| * ‖z‖) / (A - B)
        = 1 * ((2 - |A + B| * ‖z‖) / (A - B)) := (one_mul _).symm
      _ ≤ (‖z‖ / ‖w z‖) * (‖2 + ((A + B : ℝ) : ℂ) * w z‖ / (A - B)) :=
          mul_le_mul hzw_ge (div_le_div_of_nonneg_right hnum_ge hAB_pos.le)
            (div_nonneg hnum_nonneg hAB_pos.le) (by positivity)

private lemma janowskiExtremalFun_properties {A B : ℝ} (hB1 : -1 ≤ B) (hBA : B < A) (hA1 : A ≤ 1) :
    Complex.IsNormalizedAnalytic (janowskiExtremalFun A B) ∧
      IsJanowskiConvex A B (janowskiExtremalFun A B) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv 2 (janowskiExtremalFun A B) z ≠ 0 ∧
          bmaPole (janowskiExtremalFun A B) z =
            (2 + ((A + B : ℝ) : ℂ) * z) / ((A - B : ℝ) : ℂ)) := by
  have hAB_pos : 0 < A - B := by linarith
  have hAB_ne : ((A - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAB_pos.ne'
  have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB1, by linarith⟩
  have hden_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (B : ℂ) * z ∈ Complex.slitPlane := fun z hz ↦
    one_add_mul_mem_slitPlane (c := (B : ℂ)) (by simpa [Real.norm_eq_abs] using hB_abs) hz
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (B : ℂ) * z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hden_slit z hz)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hcore : DifferentiableOn ℂ (janowskiExtremalFun A B) (Metric.ball (0 : ℂ) 1) ∧
      janowskiExtremalFun A B 0 = 0 ∧ deriv (janowskiExtremalFun A B) 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (janowskiExtremalFun A B) z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian (janowskiExtremalFun A B) z = ((A - B : ℝ) : ℂ) / (1 + (B : ℂ) * z)) := by
    by_cases hAB0 : A ≠ 0 ∧ B ≠ 0
    · have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAB0.1
      have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAB0.2
      have hev_fn : ∀ z ∈ Metric.ball (0 : ℂ) 1, janowskiExtremalFun A B =ᶠ[𝓝 z]
          fun w ↦ ((1 : ℂ) / (A : ℂ)) *
            (Complex.exp (((A / B : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * w)) - 1) := by
        intro z hz
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        simp only [janowskiExtremalFun, ite_eq_left_iff.mpr (fun h ↦ absurd hAB0 h)]
        rw [Complex.cpow_def_of_ne_zero (hden_ne w hw), mul_comm (Complex.log _)]
      have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          deriv (janowskiExtremalFun A B) z =
            Complex.exp (((A / B - 1 : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * z)) := by
        intro z hz
        have hlog := (Complex.hasDerivAt_log (hden_slit z hz)).comp z
          (hasDerivAt_one_add_mul (B : ℂ) z)
        have htot : HasDerivAt (fun w : ℂ ↦ ((1 : ℂ) / (A : ℂ)) *
            (Complex.exp (((A / B : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * w)) - 1))
            (((1 : ℂ) / (A : ℂ)) *
              (Complex.exp (((A / B : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * z)) *
                (((A / B : ℝ) : ℂ) * ((1 + (B : ℂ) * z)⁻¹ * (B : ℂ))))) z := by
          simpa [Function.comp_def] using
            (((hlog.const_mul (((A / B : ℝ) : ℂ))).cexp).sub_const 1).const_mul
              ((1 : ℂ) / (A : ℂ))
        rw [(hev_fn z hz).deriv_eq, htot.deriv]
        have hinv : (1 + (B : ℂ) * z)⁻¹ = Complex.exp (-Complex.log (1 + (B : ℂ) * z)) := by
          rw [Complex.exp_neg, Complex.exp_log (hden_ne z hz)]
        calc ((1 : ℂ) / (A : ℂ)) *
              (Complex.exp (((A / B : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * z)) *
                (((A / B : ℝ) : ℂ) * ((1 + (B : ℂ) * z)⁻¹ * (B : ℂ))))
            = Complex.exp (((A / B : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * z)) *
                (1 + (B : ℂ) * z)⁻¹ := by
              push_cast at hAc hBc ⊢; field_simp [hAc, hBc, hden_ne z hz]
          _ = Complex.exp (((A / B : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * z) +
                -Complex.log (1 + (B : ℂ) * z)) := by rw [hinv, ← Complex.exp_add]
          _ = Complex.exp (((A / B - 1 : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * z)) := by
              congr 1; push_cast; ring
      refine ⟨fun z hz ↦ ?_, ?_, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · have hlog := (Complex.differentiableAt_log (hden_slit z hz)).comp z
          (hasDerivAt_one_add_mul (B : ℂ) z).differentiableAt
        exact ((hev_fn z hz).differentiableAt_iff.mpr
          (((hlog.const_mul _).cexp.sub_const 1).const_mul _)).differentiableWithinAt
      · simp [janowskiExtremalFun, hAB0]
      · rw [hderiv_eq 0 h0_mem]; simp
      · rw [hderiv_eq z hz]; exact Complex.exp_ne_zero _
      · have hlog := (Complex.hasDerivAt_log (hden_slit z hz)).comp z
          (hasDerivAt_one_add_mul (B : ℂ) z)
        have hev : deriv (janowskiExtremalFun A B) =ᶠ[𝓝 z]
            fun w ↦ Complex.exp (((A / B - 1 : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * w)) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact hderiv_eq w hw
        have hd2 : iteratedDeriv 2 (janowskiExtremalFun A B) z =
            Complex.exp (((A / B - 1 : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * z)) *
              (((A / B - 1 : ℝ) : ℂ) * ((1 + (B : ℂ) * z)⁻¹ * (B : ℂ))) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
          exact ((hlog.const_mul (((A / B - 1 : ℝ) : ℂ))).cexp).deriv
        rw [preSchwarzian_apply, hd2, hderiv_eq z hz]
        have hexp_ne : Complex.exp (((A / B - 1 : ℝ) : ℂ) * Complex.log (1 + (B : ℂ) * z)) ≠ 0 :=
          Complex.exp_ne_zero _
        push_cast at hBc ⊢
        field_simp [hexp_ne, hBc, hden_ne z hz]
    · by_cases hA0 : A = 0
      · have hB0 : B ≠ 0 := by linarith
        have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB0
        have heq : janowskiExtremalFun A B =
            fun w ↦ ((1 : ℂ) / (B : ℂ)) * Complex.log (1 + (B : ℂ) * w) := by
          ext w; simp [janowskiExtremalFun, hA0]
        have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
            deriv (janowskiExtremalFun A B) z = (1 + (B : ℂ) * z)⁻¹ := by
          intro z hz
          have hlog := (Complex.hasDerivAt_log (hden_slit z hz)).comp z
            (hasDerivAt_one_add_mul (B : ℂ) z)
          have htot : HasDerivAt (fun w : ℂ ↦ ((1 : ℂ) / (B : ℂ)) * Complex.log (1 + (B : ℂ) * w))
              (((1 : ℂ) / (B : ℂ)) * ((1 + (B : ℂ) * z)⁻¹ * (B : ℂ))) z := by
            simpa [Function.comp_def] using hlog.const_mul ((1 : ℂ) / (B : ℂ))
          rw [heq, htot.deriv]
          field_simp [hBc, hden_ne z hz]
        refine ⟨fun z hz ↦ ?_, ?_, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · rw [heq]
          exact (((Complex.differentiableAt_log (hden_slit z hz)).comp z
            (hasDerivAt_one_add_mul (B : ℂ) z).differentiableAt).const_mul _).differentiableWithinAt
        · simp [janowskiExtremalFun, hA0]
        · rw [hderiv_eq 0 h0_mem]; simp
        · rw [hderiv_eq z hz]; exact inv_ne_zero (hden_ne z hz)
        · have hev : deriv (janowskiExtremalFun A B) =ᶠ[𝓝 z] fun w ↦ (1 + (B : ℂ) * w)⁻¹ := by
            filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact hderiv_eq w hw
          have hd2 : iteratedDeriv 2 (janowskiExtremalFun A B) z =
              -(B : ℂ) / (1 + (B : ℂ) * z) ^ 2 := by
            rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
              ((hasDerivAt_one_add_mul (B : ℂ) z).fun_inv (hden_ne z hz)).deriv]
          rw [preSchwarzian_apply, hd2, hderiv_eq z hz, hA0]
          push_cast; field_simp [hden_ne z hz]; ring
      · have hB0 : B = 0 := by tauto
        have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA0
        have heq : janowskiExtremalFun A B =
            fun w ↦ ((1 : ℂ) / (A : ℂ)) * (Complex.exp ((A : ℂ) * w) - 1) := by
          ext w; simp [janowskiExtremalFun, hA0, hB0]
        have hderiv_eq : ∀ z : ℂ,
            deriv (janowskiExtremalFun A B) z = Complex.exp ((A : ℂ) * z) := by
          intro z
          have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp ((A : ℂ) * w))
              (Complex.exp ((A : ℂ) * z) * (A : ℂ)) z := by
            simpa using ((hasDerivAt_id z).const_mul (A : ℂ)).cexp
          rw [heq, ((hexp.sub_const 1).const_mul ((1 : ℂ) / (A : ℂ))).deriv]
          field_simp [hAc]
        refine ⟨fun z _ ↦ ?_, ?_, ?_, fun z _ ↦ ?_, fun z _ ↦ ?_⟩
        · rw [heq]
          exact (((differentiableAt_id.const_mul (A : ℂ)).cexp.sub_const 1).const_mul
            _).differentiableWithinAt
        · simp [janowskiExtremalFun, hA0, hB0]
        · rw [hderiv_eq 0]; simp
        · rw [hderiv_eq z]; exact Complex.exp_ne_zero _
        · have hd2 : iteratedDeriv 2 (janowskiExtremalFun A B) z =
              Complex.exp ((A : ℂ) * z) * (A : ℂ) := by
            rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (janowskiExtremalFun A B) =
              fun w ↦ Complex.exp ((A : ℂ) * w) from funext hderiv_eq]
            have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp ((A : ℂ) * w))
                (Complex.exp ((A : ℂ) * z) * (A : ℂ)) z := by
              simpa using ((hasDerivAt_id z).const_mul (A : ℂ)).cexp
            exact hexp.deriv
          rw [preSchwarzian_apply, hd2, hderiv_eq z, hB0]
          push_cast; field_simp [Complex.exp_ne_zero _]; ring
  obtain ⟨hdiff, h0, hd0, hd1, hpre_eq⟩ := hcore
  refine ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, hd0⟩,
    ⟨⟨hdiff, hd1⟩, Complex.isSubordinate_iff.mpr ⟨id, Complex.isSchwarzMap_id, fun z hz ↦ ?_⟩⟩,
    fun z hz ↦ ?_⟩
  · dsimp only
    rw [Function.comp_apply, id_eq, hpre_eq z hz]
    have hden' : 1 + z * (B : ℂ) ≠ 0 := by rw [mul_comm]; exact hden_ne z hz
    push_cast; field_simp [hden_ne z hz, hden']; ring
  · have hp_ne : preSchwarzian (janowskiExtremalFun A B) z ≠ 0 := by
      rw [hpre_eq z hz]; exact div_ne_zero hAB_ne (hden_ne z hz)
    have h2_ne : iteratedDeriv 2 (janowskiExtremalFun A B) z ≠ 0 := fun h2 ↦ by
      apply hp_ne; rw [preSchwarzian_apply, h2, zero_div]
    refine ⟨h2_ne, ?_⟩
    rw [bmaPole_eq_add_two_div_preSchwarzian, hpre_eq z hz]
    push_cast at hAB_ne ⊢; field_simp [hAB_ne, hden_ne z hz]; ring

/-- For `-1 ≤ B < A ≤ 1`, `janowskiExtremalFun A B` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem janowskiExtremalFun_isNormalizedAnalytic {A B : ℝ} (hB1 : -1 ≤ B) (hBA : B < A)
    (hA1 : A ≤ 1) : Complex.IsNormalizedAnalytic (janowskiExtremalFun A B) :=
  (janowskiExtremalFun_properties hB1 hBA hA1).1

/-- **Sharpness of Theorem 4.6**: for `-1 ≤ B < A ≤ 1`, `janowskiExtremalFun A B` is Janowski
convex and attains equality `(2 - |A + B| * ‖z‖) / (A - B)` at every radius `r ∈ [0, 1)`. -/
theorem theorem_4_6_janowski_sharp {A B r : ℝ} (hB1 : -1 ≤ B) (hBA : B < A) (hA1 : A ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsJanowskiConvex A B (janowskiExtremalFun A B) ∧
      ∃ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ = r ∧
        iteratedDeriv 2 (janowskiExtremalFun A B) z ≠ 0 ∧
        ‖bmaPole (janowskiExtremalFun A B) z‖ = (2 - |A + B| * ‖z‖) / (A - B) := by
  have hAB_pos : 0 < A - B := by linarith
  have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB1, by linarith⟩
  have hAB_sum_abs : |A + B| ≤ 2 := by
    calc |A + B| ≤ |A| + |B| := abs_add_le A B
      _ ≤ 1 + 1 := add_le_add (abs_le.mpr ⟨by linarith, hA1⟩) hB_abs
      _ = 2 := by norm_num
  obtain ⟨_, hjan, hprop⟩ := janowskiExtremalFun_properties hB1 hBA hA1
  refine ⟨hjan, ?_⟩
  by_cases hs : 0 ≤ A + B
  · have hz : ((-r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonpos (by linarith)]; linarith
    obtain ⟨h2, hpole⟩ := hprop _ hz
    refine ⟨((-r : ℝ) : ℂ), hz, ?_, h2, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
    · rw [hpole, norm_div, Complex.norm_real, Real.norm_of_nonneg hAB_pos.le,
        Complex.norm_real, Real.norm_of_nonpos (by linarith), abs_of_nonneg hs]
      have hreal : 2 + ((A + B : ℝ) : ℂ) * ((-r : ℝ) : ℂ) = ((2 - (A + B) * r : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
      ring
  · push Not at hs
    have hz : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
    obtain ⟨h2, hpole⟩ := hprop _ hz
    refine ⟨((r : ℝ) : ℂ), hz, ?_, h2, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    · rw [hpole, norm_div, Complex.norm_real, Real.norm_of_nonneg hAB_pos.le,
        Complex.norm_real, Real.norm_of_nonneg hr0, abs_of_neg hs]
      have hreal : 2 + ((A + B : ℝ) : ℂ) * ((r : ℝ) : ℂ) = ((2 + (A + B) * r : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
      ring

/-- **Remark 4.7 (convex special case `A = 1, B = -1`)**: a Janowski convex function with
`A = 1, B = -1` is convex on `Metric.ball (0 : ℂ) 1` and satisfies `1 ≤ ‖bmaPole f z‖`
whenever `f''(z) ≠ 0`. -/
theorem remark_4_7_janowski_convex {f : ℂ → ℂ} (hf : IsJanowskiConvex 1 (-1) f) :
    IsConvexOnDisc f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 → 1 ≤ ‖bmaPole f z‖ := by
  obtain ⟨hlu, hsub_all⟩ := hf
  obtain ⟨w, hw, hsub⟩ := Complex.isSubordinate_iff.mp hsub_all
  refine ⟨⟨hlu, fun z hz ↦ ?_⟩, fun z hz h2 ↦ ?_⟩
  · have hsub_z := hsub hz
    simp only [Function.comp_apply, ofReal_one, one_mul, ofReal_neg, neg_mul,
      ← sub_eq_add_neg] at hsub_z
    rw [hsub_z]
    exact re_one_add_div_one_sub_pos (mem_ball_zero_iff.mp (hw.mapsTo hz))
  · have hf' : IsJanowskiConvex 1 (-1) f := ⟨hlu, Complex.isSubordinate_iff.mpr ⟨w, hw, hsub⟩⟩
    have h := theorem_4_6_janowski (by norm_num) (by norm_num) le_rfl hf' hz h2
    norm_num at h
    exact h

/-- **Remark 4.7 (`A = 1, B = -1 + 2 * α`)**: for `0 ≤ α < 1`, `IsJanowskiConvex 1 (-1 + 2 * α) f`
implies convexity on `Metric.ball (0 : ℂ) 1` (`IsConvexOnDisc f`) and recovers
`(1 - α * ‖z‖) / (1 - α) ≤ ‖bmaPole f z‖` from Theorem 4.6. -/
theorem remark_4_7_janowski_convex_order {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {f : ℂ → ℂ}
    (hf : IsJanowskiConvex 1 (-1 + 2 * α) f) :
    IsConvexOnDisc f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 →
        (1 - α * ‖z‖) / (1 - α) ≤ ‖bmaPole f z‖ := by
  have h1α_pos : 0 < 1 - α := by linarith
  obtain ⟨hlu, hsub_all⟩ := hf
  obtain ⟨w, hw, hsub⟩ := Complex.isSubordinate_iff.mp hsub_all
  refine ⟨⟨hlu, fun z hz ↦ ?_⟩, fun z hz h2 ↦ ?_⟩
  · have hsub_z := hsub hz
    simp only [Function.comp_apply, ofReal_one, one_mul] at hsub_z
    rw [hsub_z]
    have hB_abs : |-1 + 2 * α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hden_ne : 1 + ((-1 + 2 * α : ℝ) : ℂ) * w z ≠ 0 := by
      have hnorm_lt : ‖-((-1 + 2 * α : ℝ) : ℂ) * w z‖ < 1 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [mem_ball_zero_iff.mp (hw.mapsTo hz), norm_nonneg (w z)]
      have hne := (isUnit_one_sub_of_norm_lt_one hnorm_lt).ne_zero
      rwa [neg_mul, sub_neg_eq_add] at hne
    rw [div_re, normSq_eq_norm_sq, ← add_div]
    refine div_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr hden_ne))
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im,
      zero_mul, sub_zero, zero_add]
    have hnsq : (w z).re * (w z).re + (w z).im * (w z).im = ‖w z‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
    have hwz_lt : ‖w z‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hz)
    have hre_bnd : -‖w z‖ ≤ (w z).re := by
      linarith [neg_le_abs (w z).re, Complex.abs_re_le_norm (w z)]
    have hfactor : 0 < (1 - ‖w z‖) * (1 - (2 * α - 1) * ‖w z‖) := by
      refine mul_pos (by linarith) ?_
      have h1 : (2 * α - 1) * ‖w z‖ ≤ ‖w z‖ := by nlinarith [norm_nonneg (w z)]
      linarith
    have hexp : (1 + (w z).re) * (1 + (-1 + 2 * α) * (w z).re) +
        (w z).im * ((-1 + 2 * α) * (w z).im) =
        1 + (2 * α) * (w z).re + (2 * α - 1) * ‖w z‖ ^ 2 := by
      rw [← hnsq]; ring
    have hlow : (1 - ‖w z‖) * (1 - (2 * α - 1) * ‖w z‖) ≤
        1 + (2 * α) * (w z).re + (2 * α - 1) * ‖w z‖ ^ 2 := by
      nlinarith [norm_nonneg (w z)]
    linarith
  · have hf' : IsJanowskiConvex 1 (-1 + 2 * α) f :=
      ⟨hlu, Complex.isSubordinate_iff.mpr ⟨w, hw, hsub⟩⟩
    have h := theorem_4_6_janowski (by linarith) (by linarith) le_rfl hf' hz h2
    have habs : |1 + (-1 + 2 * α)| = 2 * α := by
      rw [show 1 + (-1 + 2 * α) = 2 * α by ring, abs_of_nonneg (by linarith)]
    have hid : (2 - |1 + (-1 + 2 * α)| * ‖z‖) / (1 - (-1 + 2 * α)) =
        (1 - α * ‖z‖) / (1 - α) := by
      rw [habs, div_eq_div_iff (by linarith) h1α_pos.ne']
      ring
    rwa [hid] at h

/-- **Remark 4.7 (`A = 1 - 2 * α, B = -1`, `Complex.IsConvexOfOrder α` specialization)**: if `f`
is normalized analytic (`Complex.IsNormalizedAnalytic f`) and `IsJanowskiConvex (1 - 2 * α) (-1) f`
for `0 ≤ α < 1`, then `f` belongs to `Complex.IsConvexOfOrder α` and satisfies
`(1 - α * ‖z‖) / (1 - α) ≤ ‖bmaPole f z‖`. -/
theorem remark_4_7_janowski_isConvexOfOrder {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {f : ℂ → ℂ}
    (hf_norm : Complex.IsNormalizedAnalytic f) (hf : IsJanowskiConvex (1 - 2 * α) (-1) f) :
    Complex.IsConvexOfOrder α f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 →
        (1 - α * ‖z‖) / (1 - α) ≤ ‖bmaPole f z‖ := by
  have h1α_pos : 0 < 1 - α := by linarith
  obtain ⟨hlu, hsub_all⟩ := hf
  obtain ⟨w, hw, hsub⟩ := Complex.isSubordinate_iff.mp hsub_all
  have hcurv : ∀ z ∈ Metric.ball (0 : ℂ) 1, α ≤ (1 + z * preSchwarzian f z).re := fun z hz ↦ by
    have hsub_z := hsub hz
    simp only [Function.comp_apply, ofReal_neg, neg_mul, ← sub_eq_add_neg,
      ofReal_one, one_mul] at hsub_z
    have h1wz : 1 - w z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hw.mapsTo hz))).ne_zero
    have hid : (1 + ((1 - 2 * α : ℝ) : ℂ) * w z) / (1 - w z) =
        (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + w z) / (1 - w z)) := by
      push_cast; field_simp [h1wz]; ring
    rw [hsub_z, hid, add_re, ofReal_re, Complex.re_ofReal_mul]
    have hpos := re_one_add_div_one_sub_pos (mem_ball_zero_iff.mp (hw.mapsTo hz))
    nlinarith
  refine ⟨(isConvexOfOrder_iff_re_ge hα1).mpr ⟨hf_norm, hlu, hcurv⟩, fun z hz h2 ↦ ?_⟩
  have hf' : IsJanowskiConvex (1 - 2 * α) (-1) f :=
    ⟨hlu, Complex.isSubordinate_iff.mpr ⟨w, hw, hsub⟩⟩
  have h := theorem_4_6_janowski le_rfl (by linarith) (by linarith) hf' hz h2
  have habs : |1 - 2 * α + -1| = 2 * α := by
    rw [show 1 - 2 * α + -1 = -(2 * α) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have hid : (2 - |1 - 2 * α + -1| * ‖z‖) / (1 - 2 * α - -1) =
      (1 - α * ‖z‖) / (1 - α) := by
    rw [habs, div_eq_div_iff (by linarith) h1α_pos.ne']
    ring
  rwa [hid] at h

end Janowski

end Papers.arxiv_2510_20065
