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
public import Papers.arxiv_2510_20065.SchwarzianComparison
public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian

/-!
# Schwarzian Pole-Localization Criteria for Nehari Subclasses

This module formalizes Propositions 5.5 and 5.6 of Section 5 of Hugo Arbeláez, Martin Chuaqui,
Rodrigo Hernández, and Willy Sierra, *On the localization of the poles of the best Möbius
approximations of $f$* (`arXiv:2510.20065`, `BMA-Polos_1.tex`, lines 653–680).

## Main declarations

* `Papers.«arxiv-2510.20065».prop_5_5_repaired`,
  `Papers.«arxiv-2510.20065».prop_5_5_counterexample`: repaired radial pole-exclusion bound
  `|z| ≤ 1 / (1 + t)` under `(1 - |z|^2)^2 * |S f z| ≤ 2 * t` (`0 < t ≤ 1`, `f''(0) = 0`) and
  `Complex.tanh` counterexample at `t = 1`, `z₀ = 4 / 5` to the printed condition
  `|z| ≥ 1 / (1 + t)`.
* `Papers.«arxiv-2510.20065».norm_preSchwarzian_le_of_isInNehariNormalizedClass`: sharp
  pre-Schwarzian estimate `‖(f'' / f')(z)‖ ≤ 2 * ‖z‖ / (1 - ‖z‖^2)` for `f ∈ N₀`.
* `Papers.«arxiv-2510.20065».prop_5_6`: lower bound
  `2 / (Real.sqrt (k^2 + 8) + k) ≤ |z₀|` for `f ∈ N₀` with `|P_f(z₀)| ≤ k` (`1 < k`).

## Source correspondence

Corresponds to `BMA-Polos_1.tex` (Section 5, lines 653–680):

* Proposition 5.5 (`\label{D}`, repaired): `prop_5_5_repaired`, `prop_5_5_counterexample`.
* Proposition 5.6: `norm_preSchwarzian_le_of_isInNehariNormalizedClass`, `prop_5_6`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology Filter

/-! ### Private analytic helpers -/

section Helpers

private lemma ofReal_mem_ball_iff {x : ℝ} :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp [Metric.mem_ball, abs_lt]

private lemma cos_ne_zero_of_norm_lt_pi_div_two {w : ℂ} (hw : ‖w‖ < Real.pi / 2) :
    Complex.cos w ≠ 0 := by
  intro hcos
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hnorm : ‖w‖ = |2 * (k : ℝ) + 1| * (Real.pi / 2) := by
    rw [hk, show ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) =
        (((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  have hge1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    rcases le_or_gt 0 k with hk0 | hk0
    · have : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : (1 : ℤ) ≤ 2 * k + 1)
      exact this.trans (le_abs_self _)
    · have : (1 : ℝ) ≤ -(2 * (k : ℝ) + 1) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -(2 * k + 1))
      exact this.trans (neg_le_abs _)
  nlinarith [Real.pi_pos]

private lemma cosh_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.cosh z ≠ 0 := by
  rw [← Complex.cos_mul_I]
  exact cos_ne_zero_of_norm_lt_pi_div_two (by
    rw [norm_mul, Complex.norm_I, mul_one]
    exact (mem_ball_zero_iff.mp hz).trans (by linarith [Real.pi_gt_three]))

private lemma one_sub_sq_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm _
  rw [norm_pow] at hre
  simp only [sub_re, one_re]
  nlinarith [norm_nonneg z]

private lemma one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane hz)

private lemma hasDerivAt_one_sub_sq (z : ℂ) : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
  simpa using ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_pow 2 z))

private lemma im_eq_zero_on_Ioo_of_hasDerivAt_real {F G : ℂ → ℂ}
    (hF0 : (F 0).im = 0)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (G z) z)
    (hG_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (G (x : ℂ)).im = 0) :
    ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0 := by
  let φ : ℝ → ℝ := fun x ↦ (F (x : ℂ)).im
  have hφ_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ 0 x := fun x hx ↦ by
    have hxc : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := ofReal_mem_ball_iff.mpr hx
    have h1 : HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).im) ((G (x : ℂ)).im) x := by
      convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv (x : ℂ) hxc).comp_ofReal <;>
        rfl
    simpa [φ, hG_real x hxc] using h1
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo (-1 : ℝ) 1) :=
    fun x hx ↦ (hφ_deriv x hx).differentiableAt.differentiableWithinAt
  have hφ_deriv0 : (Set.Ioo (-1 : ℝ) 1).EqOn (deriv φ) 0 :=
    fun x hx ↦ (hφ_deriv x hx).deriv
  intro x hx
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hφ_diff hφ_deriv0
    (ofReal_mem_ball_iff.mp hx) h0_mem
  simpa [φ, hF0] using hconst

private lemma one_le_norm_bmaPole_of_preSchwarzian_le {f : ℂ → ℂ} {z : ℂ} {B : ℝ}
    (h1 : deriv f z ≠ 0) (h2 : iteratedDeriv 2 f z ≠ 0)
    (hP_le : ‖preSchwarzian f z‖ ≤ B) (hB_ineq : 2 / B - ‖z‖ ≥ 1) :
    1 ≤ ‖bmaPole f z‖ := by
  have hP_pos : 0 < ‖preSchwarzian f z‖ := norm_pos_iff.mpr (div_ne_zero h2 h1)
  have hinv : 2 / B ≤ 2 / ‖preSchwarzian f z‖ := div_le_div_of_nonneg_left zero_le_two hP_pos hP_le
  have htri : ‖2 / preSchwarzian f z‖ - ‖z‖ ≤ ‖z + 2 / preSchwarzian f z‖ := by
    have h := norm_sub_norm_le (2 / preSchwarzian f z) (-z)
    simpa [norm_neg, sub_neg_eq_add, add_comm] using h
  rw [bmaPole_eq_add_two_div_preSchwarzian]
  rw [norm_div, Complex.norm_ofNat] at htri
  linarith

end Helpers

/-! ### Propositions 5.5 (repaired + `tanh` counterexample) and 5.6 -/

section Props5556

private lemma exists_prop55_extremal {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ Ft : ℂ → ℂ, IsInNehariNormalizedClass Ft ∧
      (∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (Ft (x : ℂ)).im = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian Ft z = 2 * (t : ℂ) * z / (1 - z ^ 2)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        TauCeti.schwarzian Ft z =
          2 * (t : ℂ) * (1 + (1 - (t : ℂ)) * z ^ 2) / (1 - z ^ 2) ^ 2) := by
  let G : ℂ → ℂ := fun z ↦ Complex.exp (-(t : ℂ) * Complex.log (1 - z ^ 2))
  have hlog_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ -(t : ℂ) * Complex.log (1 - w ^ 2))
        (2 * (t : ℂ) * z / (1 - z ^ 2)) z := fun z hz ↦ by
    have hl := (Complex.hasDerivAt_log (one_sub_sq_mem_slitPlane hz)).comp z
      (hasDerivAt_one_sub_sq z)
    exact (hl.const_mul (-(t : ℂ))).congr_deriv (by ring)
  have hG_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt G (2 * (t : ℂ) * z / (1 - z ^ 2) * G z) z := fun z hz ↦ by
    have hexp := (Complex.hasDerivAt_exp (-(t : ℂ) * Complex.log (1 - z ^ 2))).comp z
      (hlog_deriv z hz)
    exact hexp.congr_deriv (by dsimp [G]; ring)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hG_deriv z hz).differentiableAt.differentiableWithinAt
  obtain ⟨Ft, hFt0, hFt_deriv⟩ := hG_diff.isExactOn_ball.with_val_at 0 0
  have hFt_lu : IsLocallyUnivalentOnDisc Ft :=
    ⟨fun z hz ↦ (hFt_deriv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ by
      rw [(hFt_deriv z hz).deriv]; exact Complex.exp_ne_zero _⟩
  have hFt_d2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv 2 Ft z = 2 * (t : ℂ) * z / (1 - z ^ 2) * G z := fun z hz ↦ by
    have hev : deriv Ft =ᶠ[𝓝 z] G :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hFt_deriv w hw).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, (hG_deriv z hz).deriv]
  have hFt_pre : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      preSchwarzian Ft z = 2 * (t : ℂ) * z / (1 - z ^ 2) := fun z hz ↦ by
    rw [preSchwarzian_apply, hFt_d2 z hz, (hFt_deriv z hz).deriv]
    have hG_ne : G z ≠ 0 := Complex.exp_ne_zero _
    field_simp [hG_ne]
  have hFt_S : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.schwarzian Ft z =
        2 * (t : ℂ) * (1 + (1 - (t : ℂ)) * z ^ 2) / (1 - z ^ 2) ^ 2 := fun z hz ↦ by
    have hS_eq := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hFt_lu.analyticAt hz)
      (hFt_lu.deriv_ne_zero hz)
    have hP_eq : logDeriv (deriv Ft) = preSchwarzian Ft :=
      funext fun w ↦ (preSchwarzian_eq_logDeriv_deriv Ft w).symm
    have hevP : preSchwarzian Ft =ᶠ[𝓝 z] fun w : ℂ ↦ 2 * (t : ℂ) * w / (1 - w ^ 2) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hFt_pre
    have hnum : HasDerivAt (fun w : ℂ ↦ 2 * (t : ℂ) * w) (2 * (t : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * (t : ℂ))
    have hquo := hnum.fun_div (hasDerivAt_one_sub_sq z) (one_sub_sq_ne_zero hz)
    rw [hP_eq, hevP.deriv_eq, hquo.deriv, hFt_pre z hz] at hS_eq
    rw [hS_eq]
    field_simp [one_sub_sq_ne_zero hz]
    ring
  have hFt_N0 : IsInNehariNormalizedClass Ft := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    refine ⟨⟨hFt_lu, fun z hz ↦ ?_⟩, hFt0, ?_, ?_⟩
    · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have htri_den : 1 - ‖z‖ ^ 2 ≤ ‖1 - z ^ 2‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (z ^ 2)
        rw [norm_one, norm_pow] at h
        linarith
      have htri_num : ‖2 * (t : ℂ) * (1 + (1 - (t : ℂ)) * z ^ 2)‖ ≤ 2 := by
        have h1 : ‖(1 : ℂ) + (1 - (t : ℂ)) * z ^ 2‖ ≤ 1 + (1 - t) * ‖z‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_pow,
            show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        have h1z_le : (1 - t) * ‖z‖ ^ 2 ≤ 1 - t := mul_le_of_le_one_right (by linarith) hz_sq
        have h2 : 2 * t * (1 + (1 - t) * ‖z‖ ^ 2) ≤ 2 * t * (2 - t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : 2 * t * (2 - t) ≤ 2 := by nlinarith [sq_nonneg (1 - t)]
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h2.trans h3)
      rw [hFt_S z hz, norm_div, norm_pow]
      exact div_le_div₀ (by positivity) htri_num (sq_pos_of_pos h1z_pos)
        (pow_le_pow_left₀ h1z_pos.le htri_den 2)
    · rw [(hFt_deriv 0 h0).deriv]; simp [G]
    · rw [hFt_d2 0 h0]; simp
  have hFt_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (Ft (x : ℂ)).im = 0 :=
    im_eq_zero_on_Ioo_of_hasDerivAt_real (by rw [hFt0, zero_im]) hFt_deriv fun x hx ↦ by
      have hx' := ofReal_mem_ball_iff.mp hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      dsimp [G]
      rw [show (1 - (x : ℂ) ^ 2) = (((1 - x ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_log h1x, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Complex.ofReal_im]
  exact ⟨Ft, hFt_N0, hFt_real, hFt_pre, hFt_S⟩

/-- **Proposition 5.5 (repaired)**: if `f` is locally univalent on `Metric.ball (0 : ℂ) 1`,
`f''(0) = 0`, and `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2 * t` for `0 < t ≤ 1`,
then `P_f(z)` lies outside the open unit disk (`1 ≤ ‖bmaPole f z‖` when `f''(z) ≠ 0`, and
`bmaPoleSphere f z ∉ ((↑) '' Metric.ball (0 : ℂ) 1)`) whenever `‖z‖ ≤ 1 / (1 + t)`. -/
theorem prop_5_5_repaired {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hf2 : iteratedDeriv 2 f 0 = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2 * t)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz_le : ‖z‖ ≤ 1 / (1 + t)) :
    (iteratedDeriv 2 f z ≠ 0 → 1 ≤ ‖bmaPole f z‖) ∧
      bmaPoleSphere f z ∉ ((↑) '' Metric.ball (0 : ℂ) 1) := by
  obtain ⟨Ft, hFt_N0, hFt_real, hFt_pre, hFt_S⟩ := exists_prop55_extremal ht0 ht1
  have hS_cmp : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f w‖ ≤ (TauCeti.schwarzian Ft (‖w‖ : ℂ)).re := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hr_ball : (‖w‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg w], hw_lt⟩
    rw [hFt_S (‖w‖ : ℂ) hr_ball,
      show 2 * (t : ℂ) * (1 + (1 - (t : ℂ)) * (‖w‖ : ℂ) ^ 2) / (1 - (‖w‖ : ℂ) ^ 2) ^ 2 =
        ((2 * t * (1 + (1 - t) * ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    have hSw := hS w hw
    have h1w_le : 2 * t ≤ 2 * t * (1 + (1 - t) * ‖w‖ ^ 2) := by
      have : 0 ≤ (1 - t) * ‖w‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith
    have hdiv : ‖TauCeti.schwarzian f w‖ ≤ 2 * t / (1 - ‖w‖ ^ 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1w_pos)]
      nlinarith
    exact hdiv.trans (div_le_div_of_nonneg_right h1w_le (sq_nonneg _))
  have hpre_cmp := lemma_5_1_ineq hf hf2 hFt_N0.1.1 hFt_N0.2.2.2 hFt_real hS_cmp z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr_ball : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg z], hz_lt⟩
  rw [hFt_pre (‖z‖ : ℂ) hr_ball,
    show 2 * (t : ℂ) * (‖z‖ : ℂ) / (1 - (‖z‖ : ℂ) ^ 2) =
      ((2 * t * ‖z‖ / (1 - ‖z‖ ^ 2) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at hpre_cmp
  have hfin : iteratedDeriv 2 f z ≠ 0 → 1 ≤ ‖bmaPole f z‖ := fun h2 ↦ by
    have hP_pos : 0 < ‖preSchwarzian f z‖ := norm_pos_iff.mpr (div_ne_zero h2 (hf.deriv_ne_zero hz))
    have hz_pos : 0 < ‖z‖ := by
      by_contra hle
      have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
      rw [hz0, mul_zero, zero_div] at hpre_cmp
      linarith
    have hge1 : 2 / (2 * t * ‖z‖ / (1 - ‖z‖ ^ 2)) - ‖z‖ ≥ 1 := by
      have hdiv_eq : 2 / (2 * t * ‖z‖ / (1 - ‖z‖ ^ 2)) = (1 - ‖z‖ ^ 2) / (t * ‖z‖) := by
        field_simp [ht0.ne', hz_pos.ne', h1z_pos.ne']
      rw [hdiv_eq, ge_iff_le, le_sub_iff_add_le, le_div_iff₀ (mul_pos ht0 hz_pos)]
      have hquad : (1 + t) * ‖z‖ ^ 2 + t * ‖z‖ - 1 = ((1 + t) * ‖z‖ - 1) * (‖z‖ + 1) := by ring
      have hfac : (1 + t) * ‖z‖ - 1 ≤ 0 := by
        have := (le_div_iff₀ (by linarith : 0 < 1 + t)).mp hz_le
        linarith [mul_comm ‖z‖ (1 + t)]
      have hprod : ((1 + t) * ‖z‖ - 1) * (‖z‖ + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hfac (by linarith [norm_nonneg z])
      nlinarith
    exact one_le_norm_bmaPole_of_preSchwarzian_le (hf.deriv_ne_zero hz) h2
      hpre_cmp hge1
  refine ⟨hfin, ?_⟩
  by_cases h2 : iteratedDeriv 2 f z = 0
  · simp [bmaPoleSphere_of_iteratedDeriv_two_eq_zero h2]
  · rw [bmaPoleSphere_of_iteratedDeriv_two_ne_zero h2]
    rintro ⟨w, hw, hweq⟩
    have hw_eq : w = bmaPole f z := OnePoint.coe_injective hweq
    subst hw_eq
    linarith [mem_ball_zero_iff.mp hw, hfin h2]

/-- **Counterexample to the printed statement of Proposition 5.5**: for `t = 1` and
`f = Complex.tanh`, `f` is locally univalent on `Metric.ball 0 1` with `f''(0) = 0` and
`(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2 * 1` everywhere on `Metric.ball 0 1`, yet at
`z₀ = 4 / 5 ∈ Metric.ball 0 1` we have `1 / (1 + 1) ≤ ‖z₀‖` and `‖bmaPole f z₀‖ < 1`. -/
theorem prop_5_5_counterexample :
    let f : ℂ → ℂ := Complex.tanh
    let z₀ : ℂ := (4 / 5 : ℂ)
    IsLocallyUnivalentOnDisc f ∧ iteratedDeriv 2 f 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2 * (1 : ℝ)) ∧
      z₀ ∈ Metric.ball (0 : ℂ) 1 ∧ 1 / (1 + (1 : ℝ)) ≤ ‖z₀‖ ∧
      iteratedDeriv 2 f z₀ ≠ 0 ∧ ‖bmaPole f z₀‖ < 1 := by
  intro f z₀
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (1 / Complex.cosh z ^ 2) z := fun z hz ↦ by
    have hc := cosh_ne_zero_of_mem_ball hz
    have hq := (Complex.hasDerivAt_sinh z).fun_div (Complex.hasDerivAt_cosh z) hc
    have hsq := Complex.cosh_sq_sub_sinh_sq z
    refine hq.congr_deriv ?_
    field_simp [hc]
    exact hsq
  have hlu : IsLocallyUnivalentOnDisc f :=
    ⟨fun z hz ↦ (hd1 z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ by
      rw [(hd1 z hz).deriv]
      exact div_ne_zero one_ne_zero (pow_ne_zero 2 (cosh_ne_zero_of_mem_ball hz))⟩
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv 2 f z = -2 * Complex.sinh z / Complex.cosh z ^ 3 := fun z hz ↦ by
    have hc := cosh_ne_zero_of_mem_ball hz
    have hev : deriv f =ᶠ[𝓝 z] fun w ↦ 1 / Complex.cosh w ^ 2 :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hd1 w hw).deriv
    have hcos2 := (Complex.hasDerivAt_cosh z).fun_pow 2
    have hq := (hasDerivAt_const z (1 : ℂ)).fun_div hcos2 (pow_ne_zero 2 hc)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hq.deriv]
    field_simp [hc]
    ring
  have hpre : ∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian f z = -2 * Complex.tanh z := fun z hz ↦ by
    have hc := cosh_ne_zero_of_mem_ball hz
    rw [preSchwarzian_apply, hd2 z hz, (hd1 z hz).deriv, Complex.tanh_eq_sinh_div_cosh]
    field_simp [hc]
  have hS : ∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.schwarzian f z = -2 := fun z hz ↦ by
    have hc := cosh_ne_zero_of_mem_ball hz
    have hS_eq := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hlu.analyticAt hz)
      (hlu.deriv_ne_zero hz)
    have hP_eq : logDeriv (deriv f) = preSchwarzian f :=
      funext fun w ↦ (preSchwarzian_eq_logDeriv_deriv f w).symm
    have hevP : preSchwarzian f =ᶠ[𝓝 z] fun w ↦ -2 * f w :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hpre
    rw [hP_eq, hevP.deriv_eq, ((hd1 z hz).const_mul (-2)).deriv, hpre z hz] at hS_eq
    have hsq := Complex.cosh_sq z
    rw [hS_eq, Complex.tanh_eq_sinh_div_cosh]
    field_simp [hc]
    rw [hsq]
    ring
  have hz0_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num [z₀]
  have hz0_ge : 1 / (1 + (1 : ℝ)) ≤ ‖z₀‖ := by norm_num [z₀]
  have hexp_gt : (7 / 2 : ℝ) < Real.exp (8 / 5) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (8 / 5 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one] at hsum
    norm_num at hsum
    linarith
  have htanh_eq : Real.tanh (4 / 5) = (Real.exp (8 / 5) - 1) / (Real.exp (8 / 5) + 1) := by
    have hpos : Real.exp (4 / 5) ≠ 0 := (Real.exp_pos _).ne'
    have hadd : Real.exp (4 / 5) ^ 2 = Real.exp (8 / 5) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp [hpos]
    rw [hadd]
    ring
  have htanh_pos : 0 < Real.tanh (4 / 5) := by
    rw [htanh_eq]
    exact div_pos (by linarith) (by linarith)
  have hd2_z0 : iteratedDeriv 2 f z₀ ≠ 0 := by
    rw [hd2 z₀ hz0_mem]
    have hsinh_ne : Complex.sinh z₀ ≠ 0 := by
      rw [show z₀ = (((4 / 5 : ℝ) : ℂ)) by norm_num [z₀], ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by norm_num)).ne'
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hsinh_ne)
      (pow_ne_zero 3 (cosh_ne_zero_of_mem_ball hz0_mem))
  have hpole_lt : ‖bmaPole f z₀‖ < 1 := by
    rw [bmaPole_eq_add_two_div_preSchwarzian, hpre z₀ hz0_mem]
    have hval : z₀ + 2 / (-2 * f z₀) = ((4 / 5 - (Real.tanh (4 / 5))⁻¹ : ℝ) : ℂ) := by
      have hz0_real : z₀ = (((4 / 5 : ℝ) : ℂ)) := by norm_num [z₀]
      dsimp [f]
      rw [hz0_real, ← Complex.ofReal_tanh]
      push_cast
      have ht_ne : (Real.tanh (4 / 5) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htanh_pos.ne'
      field_simp [ht_ne]
      ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have hinv_eq : (Real.tanh (4 / 5))⁻¹ = (Real.exp (8 / 5) + 1) / (Real.exp (8 / 5) - 1) := by
      rw [htanh_eq, inv_div]
    have hinv_gt : 1 < (Real.tanh (4 / 5))⁻¹ := by
      rw [hinv_eq, one_lt_div (by linarith)]
      linarith
    have hinv_lt : (Real.tanh (4 / 5))⁻¹ < 9 / 5 := by
      rw [hinv_eq, div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨hlu, by rw [hd2 0 (mem_ball_self zero_lt_one)]; simp, fun z hz ↦ ?_,
    hz0_mem, hz0_ge, hd2_z0, hpole_lt⟩
  have hz_lt := mem_ball_zero_iff.mp hz
  have h1z_nonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_le1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have h1z_le : (1 - ‖z‖ ^ 2) ^ 2 ≤ 1 := by nlinarith
  rw [hS z hz, norm_neg, Complex.norm_ofNat]
  nlinarith

/-- Pointwise pre-Schwarzian estimate `‖preSchwarzian f z‖ ≤ 2 * ‖z‖ / (1 - ‖z‖ ^ 2)` for
functions in the normalized Nehari class `N₀`. -/
theorem norm_preSchwarzian_le_of_isInNehariNormalizedClass {f : ℂ → ℂ}
    (hf : IsInNehariNormalizedClass f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖preSchwarzian f z‖ ≤ 2 * ‖z‖ / (1 - ‖z‖ ^ 2) := by
  obtain ⟨Ft, hFt_N0, hFt_real, hFt_pre, hFt_S⟩ := exists_prop55_extremal zero_lt_one le_rfl
  have hS_cmp : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f w‖ ≤ (TauCeti.schwarzian Ft (‖w‖ : ℂ)).re := fun w hw ↦ by
    have hr_ball : (‖w‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg w], mem_ball_zero_iff.mp hw⟩
    rw [hFt_S (‖w‖ : ℂ) hr_ball]
    norm_cast
    simpa using hf.1.2 w hw
  have hle := lemma_5_1 hf hFt_N0 hFt_real hS_cmp z hz
  have hr_ball : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg z], mem_ball_zero_iff.mp hz⟩
  rw [hFt_pre (‖z‖ : ℂ) hr_ball,
    show 2 * ((1 : ℝ) : ℂ) * (‖z‖ : ℂ) / (1 - (‖z‖ : ℂ) ^ 2) =
      ((2 * ‖z‖ / (1 - ‖z‖ ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at hle
  exact hle

/-- **Proposition 5.6**: if `f ∈ N₀`, `1 < k`, and `z₀ ∈ Metric.ball (0 : ℂ) 1` satisfies
`f''(z₀) ≠ 0` and `‖bmaPole f z₀‖ ≤ k`, then `2 / (Real.sqrt (k ^ 2 + 8) + k) ≤ ‖z₀‖`. -/
theorem prop_5_6 {f : ℂ → ℂ} (hf : IsInNehariNormalizedClass f) {k : ℝ} (hk : 1 < k)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (h2 : iteratedDeriv 2 f z₀ ≠ 0)
    (hpole : ‖bmaPole f z₀‖ ≤ k) :
    2 / (Real.sqrt (k ^ 2 + 8) + k) ≤ ‖z₀‖ := by
  have hz_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have h1z_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have hP_ne : preSchwarzian f z₀ ≠ 0 := div_ne_zero h2 (hf.1.1.deriv_ne_zero hz₀)
  have hP_le := norm_preSchwarzian_le_of_isInNehariNormalizedClass hf hz₀
  have hrel : (bmaPole f z₀ - z₀) * preSchwarzian f z₀ = 2 := by
    rw [bmaPole_eq_add_two_div_preSchwarzian]
    field_simp [hP_ne]
    ring
  have h2_le : 2 ≤ (‖bmaPole f z₀‖ + ‖z₀‖) * (2 * ‖z₀‖ / (1 - ‖z₀‖ ^ 2)) := by
    have hnorm := congrArg norm hrel
    rw [norm_mul, Complex.norm_ofNat] at hnorm
    have htri : ‖bmaPole f z₀ - z₀‖ ≤ ‖bmaPole f z₀‖ + ‖z₀‖ := norm_sub_le _ _
    have hstep1 : 2 ≤ (‖bmaPole f z₀‖ + ‖z₀‖) * ‖preSchwarzian f z₀‖ := by
      rw [← hnorm]
      exact mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hP_le (by positivity))
  have hquad_pole : 1 - ‖z₀‖ ^ 2 ≤ (‖bmaPole f z₀‖ + ‖z₀‖) * ‖z₀‖ := by
    have hmul := mul_le_mul_of_nonneg_right h2_le h1z_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ h1z_pos.ne'] at hmul
    linarith
  have hquad : 0 ≤ 2 * ‖z₀‖ ^ 2 + k * ‖z₀‖ - 1 := by
    have hkmul : ‖bmaPole f z₀‖ * ‖z₀‖ ≤ k * ‖z₀‖ :=
      mul_le_mul_of_nonneg_right hpole (norm_nonneg z₀)
    linarith
  set r₀ : ℝ := 2 / (Real.sqrt (k ^ 2 + 8) + k)
  have hsq_pos : 0 < k ^ 2 + 8 := by positivity
  have hs_pos : 0 < Real.sqrt (k ^ 2 + 8) := Real.sqrt_pos.mpr hsq_pos
  have hs_sq : Real.sqrt (k ^ 2 + 8) ^ 2 = k ^ 2 + 8 := Real.sq_sqrt hsq_pos.le
  have hden_pos : 0 < Real.sqrt (k ^ 2 + 8) + k := by linarith
  have hr₀_eq : r₀ = (Real.sqrt (k ^ 2 + 8) - k) / 4 := by
    dsimp [r₀]
    rw [div_eq_div_iff hden_pos.ne' (by norm_num)]
    linarith [hs_sq]
  have hr₀_pos : 0 < r₀ := div_pos zero_lt_two hden_pos
  have hr₀_root : 2 * r₀ ^ 2 + k * r₀ - 1 = 0 := by
    rw [hr₀_eq]
    have hpow : ((Real.sqrt (k ^ 2 + 8) - k) / 4) ^ 2 =
        (Real.sqrt (k ^ 2 + 8) ^ 2 - 2 * k * Real.sqrt (k ^ 2 + 8) + k ^ 2) / 16 := by ring
    rw [hpow, hs_sq]
    ring
  have hdiff : 2 * ‖z₀‖ ^ 2 + k * ‖z₀‖ - 1 - (2 * r₀ ^ 2 + k * r₀ - 1) =
      (‖z₀‖ - r₀) * (2 * ‖z₀‖ + 2 * r₀ + k) := by ring
  have hfac_pos : 0 < 2 * ‖z₀‖ + 2 * r₀ + k := by linarith [norm_nonneg z₀]
  have hprod_nonneg : 0 ≤ (‖z₀‖ - r₀) * (2 * ‖z₀‖ + 2 * r₀ + k) := by linarith
  have hsub_nonneg : 0 ≤ ‖z₀‖ - r₀ := (mul_nonneg_iff_of_pos_right hfac_pos).mp hprod_nonneg
  linarith

end Props5556

end Papers.arxiv_2510_20065
