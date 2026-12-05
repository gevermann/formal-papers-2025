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
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# BMA Pole Localization for Convex Subclasses of Analytic Functions

This module formalizes the convex-order results in Section 4 of Hugo Arbeláez, Martin Chuaqui,
Rodrigo Hernández, and Willy Sierra, *On the localization of the poles of the best Möbius
approximations of $f$* (`arXiv:2510.20065`), bridging the curvature condition
`α ≤ (1 + z * preSchwarzian f z).re` (`α < 1`) to the canonical class `Complex.IsConvexOfOrder`
and establishing Theorems 4.1, Example 4.2, Theorem 4.3, Corollary 4.4, and Remark 4.5 (including
the Ozaki and Umezawa subclasses).

## Main declarations

* `Papers.«arxiv-2510.20065».isConvexOfOrder_iff_re_ge`: equivalence between
  `Complex.IsConvexOfOrder α f` (`α < 1`) and normalized local univalence with
  `α ≤ (1 + z * preSchwarzian f z).re`.
* `Papers.«arxiv-2510.20065».IsOzakiCloseToConvex`, `Papers.«arxiv-2510.20065».IsUmezawaConvex`:
  the Ozaki class $\mathcal{F}_0(\lambda)$ and Umezawa's class of functions convex of negative
  order, together with their inclusions into `Complex.IsConvexOfOrder`.
* `Papers.«arxiv-2510.20065».theorem_4_1`, `Papers.«arxiv-2510.20065».theorem_4_1_isConvexOfOrder`,
  `Papers.«arxiv-2510.20065».example42Fun`, `Papers.«arxiv-2510.20065».example_4_2`: lower
  bound `1 + t ≤ ‖bmaPole f z‖` implies convexity of order `t / (2 + t)`, and extremal
  counterexample to the converse.
* `Papers.«arxiv-2510.20065».theorem_4_3_convex_order_of_re_ge`,
  `Papers.«arxiv-2510.20065».theorem_4_3_convex_order`,
  `Papers.«arxiv-2510.20065».theorem_4_3_convex_order_sharp`,
  `Papers.«arxiv-2510.20065».corollary_4_4_convex_order`,
  `Papers.«arxiv-2510.20065».corollary_4_4_convex_order_sharp`,
  `Papers.«arxiv-2510.20065».remark_4_5_real_order`,
  `Papers.«arxiv-2510.20065».remark_4_5_ozaki`,
  `Papers.«arxiv-2510.20065».remark_4_5_umezawa`: sharp BMA pole localization for convex
  functions of real order `α < 1`, including the Ozaki and Umezawa classes.

## Source correspondence

Corresponds to `BMA-Polos_1.tex` (Section 4, lines 302–385):

* Theorem 4.1 and Example 4.2 (`\label{B}`): `theorem_4_1`, `theorem_4_1_isConvexOfOrder`,
  `example42Fun`, `example_4_2`.
* Theorem 4.3 (`\label{C}`), Corollary 4.4 (`\label{alpha1}`), and Remark 4.5 (`\label{alpha2}`,
  `\label{U}`): `theorem_4_3_convex_order_of_re_ge`, `theorem_4_3_convex_order`,
  `theorem_4_3_convex_order_sharp`, `corollary_4_4_convex_order`,
  `corollary_4_4_convex_order_sharp`, `remark_4_5_real_order`, `remark_4_5_ozaki`,
  `remark_4_5_umezawa`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology
open scoped ComplexConjugate

/-! ### Bridges to `Complex.IsConvexOfOrder` and subclass definitions -/

section SubclassBridges

/-- For `α < 1`, a function belongs to the canonical class `Complex.IsConvexOfOrder α` if and only
if it is normalized analytic, locally univalent on `Metric.ball (0 : ℂ) 1`, and satisfies the
nonstrict curvature inequality `α ≤ (1 + z * preSchwarzian f z).re`. -/
theorem isConvexOfOrder_iff_re_ge {α : ℝ} (hα : α < 1) {f : ℂ → ℂ} :
    Complex.IsConvexOfOrder α f ↔
      Complex.IsNormalizedAnalytic f ∧ IsLocallyUnivalentOnDisc f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α ≤ (1 + z * preSchwarzian f z).re := by
  constructor
  · intro hf
    refine ⟨hf.isNormalizedAnalytic, ⟨hf.isNormalizedAnalytic.differentiableOn,
      fun _ hz ↦ hf.deriv_ne_zero hz⟩, fun z hz ↦ ?_⟩
    rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one, ← mul_div_assoc]
    exact (hf.re_one_add_mul_deriv_div_gt hz).le
  · rintro ⟨hf_norm, hlu, hge⟩
    refine Complex.isConvexOfOrder_iff.mpr ⟨hf_norm, hlu.2, fun z hz ↦ ?_⟩
    have h1α_pos : 0 < 1 - α := by linarith
    have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α_pos.ne'
    have hpre_diff : DifferentiableOn ℂ (preSchwarzian f) (Metric.ball (0 : ℂ) 1) := by
      intro u hu
      have han : AnalyticAt ℂ f u := hlu.analyticAt hu
      have hd1 : DifferentiableAt ℂ (deriv f) u := han.deriv.differentiableAt
      have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) u := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact han.deriv.deriv.differentiableAt
      exact (hd2.div hd1 (hlu.2 u hu)).differentiableWithinAt
    let F : ℂ → ℂ := fun u ↦ (1 + u * preSchwarzian f u - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
    have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
      (((differentiableOn_const 1).add (differentiableOn_id.mul hpre_diff)).sub
        (differentiableOn_const _)).div_const _
    have hF_car : Complex.IsNormalizedCaratheodory F := by
      rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
      refine ⟨⟨hF_diff, fun u hu ↦ ?_⟩, ?_⟩
      · dsimp [F]
        rw [div_ofReal_re, sub_re, ofReal_re]
        exact div_nonneg (sub_nonneg.mpr (hge u hu)) h1α_pos.le
      · dsimp [F]
        simp only [zero_mul, add_zero]
        push_cast at h1α_ne ⊢
        field_simp [h1α_ne]
    have hpos := hF_car.re_pos hz
    dsimp [F] at hpos
    rw [div_ofReal_re, sub_re, ofReal_re, div_pos_iff_of_pos_right h1α_pos] at hpos
    have hpos' : α < (1 + z * preSchwarzian f z).re := by
      rw [preSchwarzian_apply]
      linarith
    rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one, ← mul_div_assoc] at hpos'
    exact hpos'

/-- The Ozaki class `ℱ₀(λ)` (`1/2 ≤ λ ≤ 1`): normalized locally univalent holomorphic functions on
`Metric.ball (0 : ℂ) 1` satisfying `1 / 2 - λ ≤ (1 + z * preSchwarzian f z).re`. -/
def IsOzakiCloseToConvex (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ IsLocallyUnivalentOnDisc f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 - lam ≤ (1 + z * preSchwarzian f z).re

/-- Definitional characterization of `IsOzakiCloseToConvex`. -/
@[simp, grind =]
theorem isOzakiCloseToConvex_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsOzakiCloseToConvex lam f ↔
      Complex.IsNormalizedAnalytic f ∧ IsLocallyUnivalentOnDisc f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 - lam ≤ (1 + z * preSchwarzian f z).re :=
  Iff.rfl

/-- Every function in the Ozaki class `IsOzakiCloseToConvex lam` (`1 / 2 ≤ lam`) belongs to
`Complex.IsConvexOfOrder (1 / 2 - lam)`. -/
theorem IsOzakiCloseToConvex.isConvexOfOrder {lam : ℝ} (hlam : 1 / 2 ≤ lam) {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) : Complex.IsConvexOfOrder (1 / 2 - lam) f :=
  (isConvexOfOrder_iff_re_ge (by linarith)).mpr hf

/-- The Umezawa class (`c > 3/2`): normalized locally univalent holomorphic functions on
`Metric.ball (0 : ℂ) 1` satisfying `-c / (2 * c - 3) ≤ (1 + z * preSchwarzian f z).re`. -/
def IsUmezawaConvex (c : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ IsLocallyUnivalentOnDisc f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, -c / (2 * c - 3) ≤ (1 + z * preSchwarzian f z).re

/-- Definitional characterization of `IsUmezawaConvex`. -/
@[simp, grind =]
theorem isUmezawaConvex_iff {c : ℝ} {f : ℂ → ℂ} :
    IsUmezawaConvex c f ↔
      Complex.IsNormalizedAnalytic f ∧ IsLocallyUnivalentOnDisc f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, -c / (2 * c - 3) ≤ (1 + z * preSchwarzian f z).re :=
  Iff.rfl

/-- Every function in the Umezawa class `IsUmezawaConvex c` (`c > 3/2`) belongs to
`Complex.IsConvexOfOrder (-c / (2 * c - 3))`. -/
theorem IsUmezawaConvex.isConvexOfOrder {c : ℝ} (hc : 3 / 2 < c) {f : ℂ → ℂ}
    (hf : IsUmezawaConvex c f) : Complex.IsConvexOfOrder (-c / (2 * c - 3)) f :=
  (isConvexOfOrder_iff_re_ge (by rw [div_lt_one (by linarith)]; linarith)).mpr hf

end SubclassBridges

/-! ### Private Cayley and slit-plane helpers -/

section Helpers

private lemma re_one_add_div_one_sub_ge {h : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hh : ‖h‖ ≤ r) : (1 - r) / (1 + r) ≤ ((1 + h) / (1 - h)).re := by
  have hh1 : ‖h‖ < 1 := hh.trans_lt hr1
  have hden_ne : 1 - h ≠ 0 := (isUnit_one_sub_of_norm_lt_one hh1).ne_zero
  have hden_pos : 0 < ‖1 - h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have hre : ((1 + h) / (1 - h)).re = (1 - ‖h‖ ^ 2) / ‖1 - h‖ ^ 2 := by
    rw [div_re, normSq_eq_norm_sq, ← add_div]
    congr 1
    simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, zero_add, zero_sub]
    have hnsq : h.re * h.re + h.im * h.im = ‖h‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
    nlinarith
  have hnorm_le : ‖1 - h‖ ≤ 1 + r := by
    calc ‖1 - h‖ ≤ ‖(1 : ℂ)‖ + ‖h‖ := norm_sub_le 1 h
      _ = 1 + ‖h‖ := by simp
      _ ≤ 1 + r := by linarith
  have hnorm_sq_le : ‖1 - h‖ ^ 2 ≤ (1 + r) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hnum_ge : 1 - r ^ 2 ≤ 1 - ‖h‖ ^ 2 := by
    nlinarith [norm_nonneg h]
  have h1r_pos : 0 < 1 + r := by linarith
  have hid : (1 - r) / (1 + r) = (1 - r ^ 2) / (1 + r) ^ 2 := by
    field_simp [h1r_pos.ne']
    ring
  rw [hre, hid, div_le_div_iff₀ (sq_pos_of_pos h1r_pos) hden_pos]
  exact mul_le_mul hnum_ge hnorm_sq_le (sq_nonneg _) (by nlinarith [norm_nonneg h])

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_re : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [sub_re, one_re]
  linarith

private lemma hasDerivAt_one_sub (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z :=
  ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (by ring)

end Helpers

/-! ### Theorem 4.1 and Example 4.2 -/

section Theorem41AndExample42

/-- **Theorem 4.1**: if `f` is locally univalent on `Metric.ball (0 : ℂ) 1` and satisfies
`1 + t ≤ ‖bmaPole f z‖` (`t ≥ 0`) at every point where `f''(z) ≠ 0`, then
`t / (2 + t) ≤ (1 + z * preSchwarzian f z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem theorem_4_1 {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 → 1 + t ≤ ‖bmaPole f z‖) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, t / (2 + t) ≤ (1 + z * preSchwarzian f z).re := by
  intro z hz
  have h2t_pos : 0 < 2 + t := by linarith
  by_cases h2 : iteratedDeriv 2 f z = 0
  · rw [preSchwarzian_apply, h2, zero_div, mul_zero, add_zero, one_re, div_le_one h2t_pos]
    linarith
  · have h1t_pos : 0 < 1 + t := by linarith
    have hpole_ge : 1 + t ≤ ‖bmaPole f z‖ := hP z hz h2
    have hpole_pos : 0 < ‖bmaPole f z‖ := lt_of_lt_of_le h1t_pos hpole_ge
    set P : ℂ := preSchwarzian f z
    have hP_ne : P ≠ 0 := div_ne_zero h2 (hf.2 z hz)
    have hpole_eq : bmaPole f z = (2 + z * P) / P := by
      rw [bmaPole_eq_add_two_div_preSchwarzian]
      change z + 2 / P = (2 + z * P) / P
      field_simp [hP_ne]
      ring
    have hden_ne : 2 + z * P ≠ 0 := by
      intro h0
      rw [hpole_eq, h0, zero_div, norm_zero] at hpole_pos
      exact lt_irrefl 0 hpole_pos
    set h : ℂ := z * P / (2 + z * P)
    have h1h_ne : 1 - h ≠ 0 := by
      dsimp [h]
      intro h0
      have hmul : (1 - z * P / (2 + z * P)) * (2 + z * P) = 0 := by rw [h0, zero_mul]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hden_ne] at hmul
      norm_num at hmul
    have hcayley : 1 + z * P = (1 + h) / (1 - h) := by
      dsimp [h]
      field_simp [hden_ne, h1h_ne]
      ring
    have hh_norm : ‖h‖ ≤ ‖z‖ / (1 + t) := by
      have hnorm_pole : ‖bmaPole f z‖ = ‖2 + z * P‖ / ‖P‖ := by
        rw [hpole_eq, norm_div]
      have hratio : ‖P‖ / ‖2 + z * P‖ ≤ 1 / (1 + t) := by
        rw [div_le_div_iff₀ (norm_pos_iff.mpr hden_ne) h1t_pos, one_mul, mul_comm ‖P‖ (1 + t)]
        have hmul : (1 + t) * ‖P‖ ≤ ‖bmaPole f z‖ * ‖P‖ :=
          mul_le_mul_of_nonneg_right hpole_ge (norm_nonneg P)
        rwa [hnorm_pole, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hP_ne)] at hmul
      calc ‖h‖ = ‖z‖ * (‖P‖ / ‖2 + z * P‖) := by
            dsimp [h]
            rw [norm_div, norm_mul, mul_div_assoc]
        _ ≤ ‖z‖ * (1 / (1 + t)) := mul_le_mul_of_nonneg_left hratio (norm_nonneg z)
        _ = ‖z‖ / (1 + t) := mul_one_div _ _
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hh_lt1 : ‖h‖ < 1 := by
        calc ‖h‖ ≤ ‖z‖ / (1 + 0) := hh_norm
          _ = ‖z‖ := by simp
          _ < 1 := mem_ball_zero_iff.mp hz
      have hge := re_one_add_div_one_sub_ge (r := ‖h‖) (norm_nonneg h) hh_lt1 le_rfl
      have hnonneg : 0 ≤ (1 - ‖h‖) / (1 + ‖h‖) :=
        div_nonneg (by linarith) (by linarith [norm_nonneg h])
      rw [hcayley]
      simpa using hnonneg.trans hge
    · have hnorm_le : ‖h‖ ≤ 1 / (1 + t) :=
        hh_norm.trans (div_le_div_of_nonneg_right (mem_ball_zero_iff.mp hz).le h1t_pos.le)
      have hlt_one : 1 / (1 + t) < 1 := by
        rw [div_lt_one h1t_pos]
        linarith
      have hge := re_one_add_div_one_sub_ge (r := 1 / (1 + t)) (by positivity) hlt_one hnorm_le
      have hconst : (1 - 1 / (1 + t)) / (1 + 1 / (1 + t)) = t / (2 + t) := by
        field_simp [h1t_pos.ne', h2t_pos.ne']
        ring
      rw [hcayley]
      linarith

/-- **Theorem 4.1 (normalized form)**: when `f` also satisfies `Complex.IsNormalizedAnalytic f`,
the bound `1 + t ≤ ‖bmaPole f z‖` (`t ≥ 0`) places `f` in `Complex.IsConvexOfOrder (t / (2 + t))`.
-/
theorem theorem_4_1_isConvexOfOrder {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hf_norm : Complex.IsNormalizedAnalytic f) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 → 1 + t ≤ ‖bmaPole f z‖) :
    Complex.IsConvexOfOrder (t / (2 + t)) f := by
  have hlt : t / (2 + t) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact (isConvexOfOrder_iff_re_ge hlt).mpr ⟨hf_norm, hf, theorem_4_1 hf ht hP⟩

/-- The extremal function `f_α` in Example 4.2 satisfying
`1 + z * preSchwarzian f_α z = (1 + (1 - 2 * α) * z) / (1 - z)` and `f_α(0) = 0, f_α'(0) = 1`. -/
noncomputable def example42Fun (α : ℝ) (z : ℂ) : ℂ :=
  if α = 1 / 2 then -Complex.log (1 - z)
  else ((1 - z) ^ ((-(1 - 2 * α) : ℝ) : ℂ) - 1) / ((1 - 2 * α : ℝ) : ℂ)

/-- Definitional formula for `example42Fun`. -/
theorem example42Fun_def (α : ℝ) :
    example42Fun α = fun z ↦
      if α = 1 / 2 then -Complex.log (1 - z)
      else ((1 - z) ^ ((-(1 - 2 * α) : ℝ) : ℂ) - 1) / ((1 - 2 * α : ℝ) : ℂ) :=
  rfl

private lemma deriv_example42Fun_eq (α : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (example42Fun α) z =
      Complex.exp (((-2 * (1 - α) : ℝ) : ℂ) * Complex.log (1 - z)) := by
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane hz
  have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((-1) / (1 - z)) z :=
    ((Complex.hasDerivAt_log hslit).comp z (hasDerivAt_one_sub z)).congr_deriv (by ring)
  by_cases hhalf : α = 1 / 2
  · have heq : example42Fun α = fun w ↦ -Complex.log (1 - w) := by
      ext w
      simp [example42Fun, hhalf]
    rw [heq, hlog.fun_neg.deriv, hhalf]
    have hexp : Complex.exp (((-2 * (1 - (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.log (1 - z)) =
        (1 - z)⁻¹ := by
      rw [show ((-2 * (1 - (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.log (1 - z) = -Complex.log (1 - z) by
        push_cast; ring, Complex.exp_neg, Complex.exp_log h1z_ne]
    rw [hexp]
    ring
  · have hc_ne : ((1 - 2 * α : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by intro h0; apply hhalf; linarith)
    have hev : example42Fun α =ᶠ[𝓝 z]
        fun w ↦ (Complex.exp (((-(1 - 2 * α) : ℝ) : ℂ) * Complex.log (1 - w)) - 1) /
          ((1 - 2 * α : ℝ) : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hw_ne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw)
      simp only [example42Fun, ite_eq_right_iff.mpr (fun h ↦ absurd h hhalf),
        Complex.cpow_def_of_ne_zero hw_ne, mul_comm]
    rw [hev.deriv_eq,
      (((hlog.const_mul (((-(1 - 2 * α) : ℝ) : ℂ))).cexp.sub_const 1).div_const _).deriv]
    have hinv : (1 - z)⁻¹ = Complex.exp (-Complex.log (1 - z)) := by
      rw [Complex.exp_neg, Complex.exp_log h1z_ne]
    calc (Complex.exp (((-(1 - 2 * α) : ℝ) : ℂ) * Complex.log (1 - z)) *
            (((-(1 - 2 * α) : ℝ) : ℂ) * ((-1) / (1 - z)))) / ((1 - 2 * α : ℝ) : ℂ)
        = Complex.exp (((-(1 - 2 * α) : ℝ) : ℂ) * Complex.log (1 - z)) * (1 - z)⁻¹ := by
          push_cast at hc_ne ⊢; field_simp [hc_ne, h1z_ne]
      _ = Complex.exp (((-(1 - 2 * α) : ℝ) : ℂ) * Complex.log (1 - z)) *
            Complex.exp (-Complex.log (1 - z)) := by rw [hinv]
      _ = Complex.exp (((-2 * (1 - α) : ℝ) : ℂ) * Complex.log (1 - z)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma example42Fun_properties (α : ℝ) :
    IsLocallyUnivalentOnDisc (example42Fun α) ∧ example42Fun α 0 = 0 ∧
      deriv (example42Fun α) 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian (example42Fun α) z = ((2 * (1 - α) : ℝ) : ℂ) / (1 - z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * preSchwarzian (example42Fun α) z =
          (1 + ((1 - 2 * α : ℝ) : ℂ) * z) / (1 - z)) := by
  have hdiff : DifferentiableOn ℂ (example42Fun α) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - w)) z :=
      (Complex.differentiableAt_log (one_sub_mem_slitPlane hz)).comp z
        (hasDerivAt_one_sub z).differentiableAt
    by_cases hhalf : α = 1 / 2
    · have heq : example42Fun α = fun w ↦ -Complex.log (1 - w) := by
        ext w; simp [example42Fun, hhalf]
      rw [heq]; exact hlog.neg.differentiableWithinAt
    · have hev : example42Fun α =ᶠ[𝓝 z]
          fun w ↦ (Complex.exp (((-(1 - 2 * α) : ℝ) : ℂ) * Complex.log (1 - w)) - 1) /
            ((1 - 2 * α : ℝ) : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        have hw_ne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw)
        simp only [example42Fun, ite_eq_right_iff.mpr (fun h ↦ absurd h hhalf),
          Complex.cpow_def_of_ne_zero hw_ne, mul_comm]
      exact (hev.differentiableAt_iff.mpr
        (((hlog.const_mul _).cexp.sub_const 1).div_const _)).differentiableWithinAt
  have hlu : IsLocallyUnivalentOnDisc (example42Fun α) := ⟨hdiff, fun z hz ↦ by
    rw [deriv_example42Fun_eq α hz]; exact Complex.exp_ne_zero _⟩
  have h0 : example42Fun α 0 = 0 := by
    by_cases hhalf : α = 1 / 2 <;> simp [example42Fun, hhalf]
  have hd0 : deriv (example42Fun α) 0 = 1 := by
    rw [deriv_example42Fun_eq α (mem_ball_self zero_lt_one)]; simp
  have hpre : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      preSchwarzian (example42Fun α) z = ((2 * (1 - α) : ℝ) : ℂ) / (1 - z) := by
    intro z hz
    have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane hz
    have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((-1) / (1 - z)) z :=
      ((Complex.hasDerivAt_log hslit).comp z (hasDerivAt_one_sub z)).congr_deriv (by ring)
    have hev : deriv (example42Fun α) =ᶠ[𝓝 z]
        fun w ↦ Complex.exp (((-2 * (1 - α) : ℝ) : ℂ) * Complex.log (1 - w)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact deriv_example42Fun_eq α hw
    have hd2 : iteratedDeriv 2 (example42Fun α) z =
        Complex.exp (((-2 * (1 - α) : ℝ) : ℂ) * Complex.log (1 - z)) *
          (((-2 * (1 - α) : ℝ) : ℂ) * ((-1) / (1 - z))) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
      exact ((hlog.const_mul (((-2 * (1 - α) : ℝ) : ℂ))).cexp).deriv
    rw [preSchwarzian_apply, hd2, deriv_example42Fun_eq α hz]
    push_cast; field_simp [Complex.exp_ne_zero _, h1z_ne]
  refine ⟨hlu, h0, hd0, hpre, fun z hz ↦ ?_⟩
  have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  rw [hpre z hz]; push_cast; field_simp [h1z_ne]; ring

private lemma bmaPole_example42Fun {α : ℝ} (hα : α < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv 2 (example42Fun α) z ≠ 0 ∧
      bmaPole (example42Fun α) z = (1 - (α : ℂ) * z) / ((1 - α : ℝ) : ℂ) := by
  obtain ⟨_, _, _, hpre, _⟩ := example42Fun_properties α
  have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hp_val := hpre z hz
  have hp_ne : preSchwarzian (example42Fun α) z ≠ 0 := by
    rw [hp_val]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) h1z_ne
  refine ⟨fun h2 ↦ hp_ne (by rw [preSchwarzian_apply, h2, zero_div]), ?_⟩
  rw [bmaPole_eq_add_two_div_preSchwarzian, hp_val]
  push_cast at h1α_ne ⊢; field_simp [h1α_ne, h1z_ne]; ring

/-- **Example 4.2**: for `t ≥ 0` and `α = t / (2 + t)`, `example42Fun α` belongs to
`Complex.IsConvexOfOrder α` with `bmaPole f z = (1 - α * z) / (1 - α)` and
`1 ≤ ‖bmaPole f z‖ ≤ (1 + α) / (1 - α) = 1 + t` for all `z ∈ Metric.ball (0 : ℂ) 1`. When
`t > 0`, `1 + t ≤ ‖bmaPole f z‖` fails (for instance at `z = 0`), showing that the converse of
Theorem 4.1 is false. -/
theorem example_4_2 {t : ℝ} (ht : 0 ≤ t) :
    let α := t / (2 + t)
    Complex.IsConvexOfOrder α (example42Fun α) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 ≤ ‖bmaPole (example42Fun α) z‖ ∧ ‖bmaPole (example42Fun α) z‖ ≤ 1 + t) ∧
      (0 < t → ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + t ≤ ‖bmaPole (example42Fun α) z‖) := by
  intro α
  have h2t_pos : 0 < 2 + t := by linarith
  have hα0 : 0 ≤ α := div_nonneg ht h2t_pos.le
  have hα1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one h2t_pos]
    linarith
  have h1α_pos : 0 < 1 - α := by linarith
  have hratio : (1 + α) / (1 - α) = 1 + t := by
    dsimp [α]
    field_simp [h2t_pos.ne']
    ring
  obtain ⟨hlu, h0, hd0, _, hcurv⟩ := example42Fun_properties α
  have hconv : Complex.IsConvexOfOrder α (example42Fun α) := by
    refine (isConvexOfOrder_iff_re_ge hα1).mpr
      ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hlu.1, h0, hd0⟩, hlu, fun z hz ↦ ?_⟩
    rw [hcurv z hz]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
    have h1z_pos : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1z_ne)
    have hid : ((1 + ((1 - 2 * α : ℝ) : ℂ) * z) / (1 - z)).re - α =
        (1 - α) * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
      have hnsq1 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg, sq]
      have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]
      rw [div_re, normSq_eq_norm_sq]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re,
        one_im, zero_mul, sub_zero, zero_add, zero_sub]
      rw [eq_div_iff h1z_pos.ne']
      rw [sub_mul, add_mul, div_mul_cancel₀ _ h1z_pos.ne', div_mul_cancel₀ _ h1z_pos.ne']
      rw [hnsq1, hnsq]
      ring
    have hdiff_nonneg : 0 ≤ ((1 + ((1 - 2 * α : ℝ) : ℂ) * z) / (1 - z)).re - α := by
      rw [hid]
      exact div_nonneg (mul_nonneg h1α_pos.le (by nlinarith [norm_nonneg z])) h1z_pos.le
    linarith
  refine ⟨hconv, fun z hz ↦ ?_, fun ht_pos hall ↦ ?_⟩
  · obtain ⟨_, hpole⟩ := bmaPole_example42Fun hα1 hz
    rw [hpole, norm_div, Complex.norm_real, Real.norm_of_nonneg h1α_pos.le]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hlow : 1 - α ≤ ‖1 - (α : ℂ) * z‖ := by
      calc 1 - α ≤ 1 - α * ‖z‖ := by nlinarith
        _ = ‖(1 : ℂ)‖ - ‖(α : ℂ) * z‖ := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
        _ ≤ ‖1 - (α : ℂ) * z‖ := norm_sub_norm_le 1 ((α : ℂ) * z)
    have hhigh : ‖1 - (α : ℂ) * z‖ ≤ 1 + α := by
      calc ‖1 - (α : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(α : ℂ) * z‖ := norm_sub_le 1 ((α : ℂ) * z)
        _ = 1 + α * ‖z‖ := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
        _ ≤ 1 + α := by nlinarith
    refine ⟨(one_le_div h1α_pos).mpr hlow, ?_⟩
    rw [← hratio]
    exact div_le_div_of_nonneg_right hhigh h1α_pos.le
  · have hzero := hall 0 (mem_ball_self zero_lt_one)
    obtain ⟨_, hpole0⟩ := bmaPole_example42Fun hα1 (mem_ball_self zero_lt_one)
    rw [hpole0] at hzero
    simp only [mul_zero, sub_zero, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg h1α_pos.le] at hzero
    have hval : 1 / (1 - α) = (2 + t) / 2 := by
      dsimp [α]
      field_simp [h2t_pos.ne']
      ring
    linarith

end Theorem41AndExample42

/-! ### Theorem 4.3, Corollary 4.4, and Remark 4.5: Convex Functions of Order `α` -/

section ConvexOrder

/-- **General unnormalized form of Theorem 4.3 (Remark 4.5)**: if `α < 1` and `f` is locally
univalent on `Metric.ball (0 : ℂ) 1` with `α ≤ (1 + z * preSchwarzian f z).re` for all
`z ∈ Metric.ball (0 : ℂ) 1`, then `1 / (1 - α) ≤ ‖bmaPole f z + (α / (1 - α)) * z‖` whenever
`f''(z) ≠ 0`. -/
theorem theorem_4_3_convex_order_of_re_ge {α : ℝ} (hα : α < 1) {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, α ≤ (1 + z * preSchwarzian f z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    1 / (1 - α) ≤ ‖bmaPole f z + ((α / (1 - α) : ℝ) : ℂ) * z‖ := by
  have h1α_pos : 0 < 1 - α := by linarith
  have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α_pos.ne'
  let F : ℂ → ℂ := fun u ↦ 1 + (u / ((1 - α : ℝ) : ℂ)) * preSchwarzian f u
  have hpre_diff : DifferentiableOn ℂ (preSchwarzian f) (Metric.ball (0 : ℂ) 1) := by
    intro u hu
    have han : AnalyticAt ℂ f u := hf.analyticAt hu
    have hd1 : DifferentiableAt ℂ (deriv f) u := han.deriv.differentiableAt
    have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact han.deriv.deriv.differentiableAt
    exact (hd2.div hd1 (hf.2 u hu)).differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const 1).add ((differentiableOn_id.div_const _).mul hpre_diff)
  have hF_car : Complex.IsNormalizedCaratheodory F := by
    rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
    refine ⟨⟨hF_diff, fun u hu ↦ ?_⟩, by simp [F]⟩
    have hre_u := hre u hu
    have hF_re : (F u).re = ((1 + u * preSchwarzian f u).re - α) / (1 - α) := by
      have hF_eq' : F u = (1 + u * preSchwarzian f u - (α : ℂ)) / ((1 - α : ℝ) : ℂ) := by
        dsimp [F]
        push_cast at h1α_ne ⊢
        field_simp [h1α_ne]
        ring
      rw [hF_eq', div_ofReal_re, sub_re, ofReal_re]
    rw [hF_re]
    exact div_nonneg (by linarith) h1α_pos.le
  obtain ⟨w, hw_diff, hw0, hw_norm, hF_eq⟩ :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mp hF_car
  have hw_maps : MapsTo w (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun u hu ↦ mem_ball_zero_iff.mpr ((hw_norm u hu).trans_lt (mem_ball_zero_iff.mp hu))
  have hP_ne : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hf.2 z hz)
  by_cases hz0 : z = 0
  · subst hz0
    have hw_closed0 : MapsTo w (Metric.ball (0 : ℂ) 1) (Metric.closedBall (w 0) 1) := by
      rw [hw0]
      exact fun u hu ↦ ball_subset_closedBall (hw_maps hu)
    have hdw0 : ‖deriv w 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hw_diff hw_closed0 zero_lt_one
    have hF_deriv0 : deriv F 0 = preSchwarzian f 0 / ((1 - α : ℝ) : ℂ) := by
      have hp0 : DifferentiableAt ℂ (preSchwarzian f) 0 :=
        hpre_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hdiv_at : HasDerivAt (fun u : ℂ ↦ u / ((1 - α : ℝ) : ℂ))
          (1 / ((1 - α : ℝ) : ℂ)) 0 := (hasDerivAt_id (0 : ℂ)).div_const _
      have htot : HasDerivAt F
          (0 + ((1 / ((1 - α : ℝ) : ℂ)) * preSchwarzian f 0 +
            ((0 : ℂ) / ((1 - α : ℝ) : ℂ)) * deriv (preSchwarzian f) 0)) 0 :=
        (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add (hdiv_at.mul hp0.hasDerivAt)
      rw [htot.deriv]
      ring
    have hw_deriv0 : deriv F 0 = 2 * deriv w 0 := by
      have hev : F =ᶠ[𝓝 (0 : ℂ)] fun u ↦ (1 + w u) / (1 - w u) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with u hu
        exact hF_eq u hu
      rw [hev.deriv_eq]
      have hw_at : HasDerivAt w (deriv w 0) 0 :=
        (hw_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hnum : HasDerivAt (fun u : ℂ ↦ 1 + w u) (deriv w 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add hw_at
      have hden : HasDerivAt (fun u : ℂ ↦ 1 - w u) (-deriv w 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub hw_at
      have hq := hnum.fun_div hden (by simp [hw0])
      rw [hq.deriv, hw0]
      ring
    have hP0_eq : preSchwarzian f 0 = 2 * ((1 - α : ℝ) : ℂ) * deriv w 0 := by
      rw [hF_deriv0] at hw_deriv0
      have h1 := (div_eq_iff h1α_ne).mp hw_deriv0
      linear_combination h1
    have hP0_norm : ‖preSchwarzian f 0‖ ≤ 2 * (1 - α) := by
      rw [hP0_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg h1α_pos.le]
      nlinarith [norm_nonneg (deriv w 0)]
    rw [bmaPole_eq_add_two_div_preSchwarzian]
    simp only [zero_add, mul_zero, add_zero, norm_div, Complex.norm_ofNat]
    rw [le_div_iff₀ (norm_pos_iff.mpr hP_ne), div_mul_eq_mul_div, div_le_iff₀ h1α_pos]
    linarith
  · have hwz_lt : ‖w z‖ < 1 := (hw_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
    have h1wz_ne : 1 - w z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hwz_lt).ne_zero
    have hFz := hF_eq z hz
    dsimp [F] at hFz
    have hwz_ne : w z ≠ 0 := by
      intro h0
      rw [h0, add_zero, sub_zero, div_one] at hFz
      have hprod : (z / ((1 - α : ℝ) : ℂ)) * (iteratedDeriv 2 f z / deriv f z) = 0 := by
        linear_combination hFz
      rcases mul_eq_zero.mp hprod with hq | hp
      · exact hz0 ((div_eq_zero_iff.mp hq).resolve_right h1α_ne)
      · exact hP_ne hp
    have htwo_div : 2 / (iteratedDeriv 2 f z / deriv f z) =
        (z / ((1 - α : ℝ) : ℂ)) * ((1 - w z) / w z) := by
      have hsub : (z / ((1 - α : ℝ) : ℂ)) * (iteratedDeriv 2 f z / deriv f z) =
          2 * w z / (1 - w z) := by
        calc (z / ((1 - α : ℝ) : ℂ)) * (iteratedDeriv 2 f z / deriv f z)
            = (1 + w z) / (1 - w z) - 1 := by linear_combination hFz
          _ = 2 * w z / (1 - w z) := by field_simp [h1wz_ne]; ring
      have hmul : (iteratedDeriv 2 f z / deriv f z) *
          ((z / ((1 - α : ℝ) : ℂ)) * ((1 - w z) / w z)) = 2 := by
        calc (iteratedDeriv 2 f z / deriv f z) *
              ((z / ((1 - α : ℝ) : ℂ)) * ((1 - w z) / w z))
            = ((z / ((1 - α : ℝ) : ℂ)) * (iteratedDeriv 2 f z / deriv f z)) *
                ((1 - w z) / w z) := by ring
          _ = (2 * w z / (1 - w z)) * ((1 - w z) / w z) := by rw [hsub]
          _ = 2 := by field_simp [h1wz_ne, hwz_ne]
      rw [preSchwarzian_apply] at hP_ne
      exact (eq_div_of_mul_eq hP_ne (by rw [mul_comm]; exact hmul)).symm
    have hid : bmaPole f z + ((α / (1 - α) : ℝ) : ℂ) * z =
        (z / w z) * (1 / ((1 - α : ℝ) : ℂ)) := by
      rw [bmaPole_eq_add_two_div_preSchwarzian]
      simp only [preSchwarzian_apply]
      rw [htwo_div]
      push_cast at h1α_ne ⊢
      field_simp [h1α_ne, hwz_ne]
      ring
    rw [hid, norm_mul, norm_div, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg h1α_pos.le]
    have hzw_ge : 1 ≤ ‖z‖ / ‖w z‖ :=
      (one_le_div (norm_pos_iff.mpr hwz_ne)).mpr (hw_norm z hz)
    calc 1 / (1 - α) = 1 * (1 / (1 - α)) := (one_mul _).symm
      _ ≤ (‖z‖ / ‖w z‖) * (1 / (1 - α)) :=
          mul_le_mul_of_nonneg_right hzw_ge (by positivity)

/-- **Theorem 4.3**: for `f` convex of order `α` (`Complex.IsConvexOfOrder α f`),
`1 / (1 - α) ≤ ‖bmaPole f z + (α / (1 - α)) * z‖` for all `z ∈ Metric.ball (0 : ℂ) 1` with
`f''(z) ≠ 0`. -/
theorem theorem_4_3_convex_order {α : ℝ} {f : ℂ → ℂ}
    (hf : Complex.IsConvexOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    1 / (1 - α) ≤ ‖bmaPole f z + ((α / (1 - α) : ℝ) : ℂ) * z‖ := by
  have ⟨_, hlu, hre⟩ := (isConvexOfOrder_iff_re_ge hf.lt_one).mp hf
  exact theorem_4_3_convex_order_of_re_ge hf.lt_one hlu hre hz h2

/-- **Sharpness of Theorem 4.3**: for `α ∈ [0, 1)`, `example42Fun α` belongs to
`Complex.IsConvexOfOrder α` and attains equality `‖bmaPole f z + (α / (1 - α)) * z‖ = 1 / (1 - α)`
at every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem theorem_4_3_convex_order_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Complex.IsConvexOfOrder α (example42Fun α) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖bmaPole (example42Fun α) z + ((α / (1 - α) : ℝ) : ℂ) * z‖ = 1 / (1 - α) := by
  have h1α_pos : 0 < 1 - α := by linarith
  have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α_pos.ne'
  set t : ℝ := 2 * α / (1 - α)
  have ht : 0 ≤ t := div_nonneg (by linarith) h1α_pos.le
  have hα_eq : t / (2 + t) = α := by
    dsimp [t]
    field_simp [h1α_pos.ne']
    ring
  obtain ⟨hconv, _, _⟩ := example_4_2 ht
  rw [hα_eq] at hconv
  refine ⟨hconv, fun z hz ↦ ?_⟩
  obtain ⟨_, hpole⟩ := bmaPole_example42Fun hα1 hz
  rw [hpole]
  have hid : (1 - (α : ℂ) * z) / ((1 - α : ℝ) : ℂ) + ((α / (1 - α) : ℝ) : ℂ) * z =
      1 / ((1 - α : ℝ) : ℂ) := by
    push_cast at h1α_ne ⊢
    field_simp [h1α_ne]
    ring
  rw [hid, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg h1α_pos.le]

/-- **Remark 4.5 (general real order `α < 1`)**: if `f` is convex of real order `α`
(`Complex.IsConvexOfOrder α f`), then `(1 - |α| * ‖z‖) / (1 - α) ≤ ‖bmaPole f z‖` for all
`z ∈ Metric.ball (0 : ℂ) 1` with `f''(z) ≠ 0`. -/
theorem remark_4_5_real_order {α : ℝ} {f : ℂ → ℂ} (hf : Complex.IsConvexOfOrder α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z ≠ 0) :
    (1 - |α| * ‖z‖) / (1 - α) ≤ ‖bmaPole f z‖ := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hf.lt_one
  have hge := theorem_4_3_convex_order hf hz h2
  have htri : ‖bmaPole f z + ((α / (1 - α) : ℝ) : ℂ) * z‖ ≤
      ‖bmaPole f z‖ + (|α| / (1 - α)) * ‖z‖ := by
    calc ‖bmaPole f z + ((α / (1 - α) : ℝ) : ℂ) * z‖
        ≤ ‖bmaPole f z‖ + ‖((α / (1 - α) : ℝ) : ℂ) * z‖ := norm_add_le _ _
      _ = ‖bmaPole f z‖ + |α / (1 - α)| * ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖bmaPole f z‖ + (|α| / (1 - α)) * ‖z‖ := by
          rw [abs_div, abs_of_pos h1α_pos]
  have hid : (1 - |α| * ‖z‖) / (1 - α) = 1 / (1 - α) - (|α| / (1 - α)) * ‖z‖ := by
    field_simp [h1α_pos.ne']
  rw [hid]
  linarith

/-- **Corollary 4.4**: if `0 ≤ α` and `f` belongs to `Complex.IsConvexOfOrder α`, then
`(1 - α * ‖z‖) / (1 - α) ≤ ‖bmaPole f z‖` for all `z ∈ Metric.ball (0 : ℂ) 1` with
`f''(z) ≠ 0`. -/
theorem corollary_4_4_convex_order {α : ℝ} (hα0 : 0 ≤ α) {f : ℂ → ℂ}
    (hf : Complex.IsConvexOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    (1 - α * ‖z‖) / (1 - α) ≤ ‖bmaPole f z‖ := by
  have h := remark_4_5_real_order hf hz h2
  rwa [abs_of_nonneg hα0] at h

/-- **Sharpness of Corollary 4.4**: for `α ∈ [0, 1)` and `0 ≤ r < 1`, `example42Fun α` attains
equality `‖bmaPole f r‖ = (1 - α * ‖(r : ℂ)‖) / (1 - α)`. -/
theorem corollary_4_4_convex_order_sharp {α r : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖bmaPole (example42Fun α) (r : ℂ)‖ = (1 - α * ‖(r : ℂ)‖) / (1 - α) := by
  have h1α_pos : 0 < 1 - α := by linarith
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  obtain ⟨_, hpole⟩ := bmaPole_example42Fun hα1 hz
  rw [hpole, norm_div, Complex.norm_real, Real.norm_of_nonneg h1α_pos.le]
  have hreal : 1 - (α : ℂ) * (r : ℂ) = ((1 - α * r : ℝ) : ℂ) := by
    push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by nlinarith),
    Complex.norm_real, Real.norm_of_nonneg hr0]

/-- **Remark 4.5 (i) (Ozaki class)**: for `1/2 ≤ λ` and `f ∈ ℱ₀(λ)`,
`(2 + (1 - 2 * λ) * ‖z‖) / (1 + 2 * λ) ≤ ‖bmaPole f z‖` for all `z ∈ Metric.ball (0 : ℂ) 1`
with `f''(z) ≠ 0`. -/
theorem remark_4_5_ozaki {lam : ℝ} (hlam : 1 / 2 ≤ lam) {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    (2 + (1 - 2 * lam) * ‖z‖) / (1 + 2 * lam) ≤ ‖bmaPole f z‖ := by
  have h := remark_4_5_real_order (hf.isConvexOfOrder hlam) hz h2
  have habs : |1 / 2 - lam| = lam - 1 / 2 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hid : (1 - |1 / 2 - lam| * ‖z‖) / (1 - (1 / 2 - lam)) =
      (2 + (1 - 2 * lam) * ‖z‖) / (1 + 2 * lam) := by
    rw [habs, div_eq_div_iff (by linarith) (by linarith)]
    ring
  rwa [hid] at h

/-- **Remark 4.5 (ii) (Umezawa class)**: for `c > 3/2` and `f` in Umezawa's class,
`((2 - ‖z‖) * c - 3) / (3 * (c - 1)) ≤ ‖bmaPole f z‖` for all `z ∈ Metric.ball (0 : ℂ) 1`
with `f''(z) ≠ 0`. -/
theorem remark_4_5_umezawa {c : ℝ} (hc : 3 / 2 < c) {f : ℂ → ℂ}
    (hf : IsUmezawaConvex c f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    ((2 - ‖z‖) * c - 3) / (3 * (c - 1)) ≤ ‖bmaPole f z‖ := by
  have h2c_pos : 0 < 2 * c - 3 := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  have h := remark_4_5_real_order (hf.isConvexOfOrder hc) hz h2
  have habs : |-c / (2 * c - 3)| = c / (2 * c - 3) := by
    rw [abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos h2c_pos]
  have hden_eq : 1 - -c / (2 * c - 3) = (3 * (c - 1)) / (2 * c - 3) := by
    have h1 : (1 : ℝ) = (2 * c - 3) / (2 * c - 3) := (div_self h2c_pos.ne').symm
    conv_lhs => rw [h1, neg_div, sub_neg_eq_add, ← add_div]
    congr 1
    ring
  have hid : (1 - |-c / (2 * c - 3)| * ‖z‖) / (1 - -c / (2 * c - 3)) =
      ((2 - ‖z‖) * c - 3) / (3 * (c - 1)) := by
    rw [habs, hden_eq]
    have hnum_eq : 1 - c / (2 * c - 3) * ‖z‖ = ((2 - ‖z‖) * c - 3) / (2 * c - 3) := by
      have h1 : (1 : ℝ) = (2 * c - 3) / (2 * c - 3) := (div_self h2c_pos.ne').symm
      conv_lhs => rw [h1, div_mul_eq_mul_div, ← sub_div]
      congr 1
      ring
    rw [hnum_eq, div_div_div_cancel_right₀ h2c_pos.ne']
  rwa [hid] at h

end ConvexOrder

end Papers.arxiv_2510_20065
