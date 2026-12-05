module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/


public import Papers.arxiv_2508_04520.OscillatoryKeyholeSeries
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Oscillatory-Region Remainder Bound Constant and Analytic Helpers

Defines `oscCPlus` (`c_p^+`) and develops the trigonometric, logarithmic, FTC, and Cauchy-kernel
inequalities supporting Lemma 10 (`\label{Lem:Cp+u}`) and remainder continuity under standard Lean
axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Explicit Remainder Bound Constant `oscCPlus` -/

/-- Explicit oscillatory-region remainder bound constant `c_p^+` from Theorem 2 (`\label{Th:C2}`)
and Lemma 10 (`\label{Lem:Cp+u}`). -/
def oscCPlus (α β γ : ℝ) (p : ℕ) : ℝ :=
  Real.pi + 24 * Real.pi * γ ^ (2 * α) +
    128 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) / ((β + 1) * γ ^ (p + 3)) +
    128 * Real.sqrt (3 * Real.pi) / γ ^ (p + 3) * ProbabilityTheory.beta (α + 1) (β + 1) +
    (9280 * γ ^ α + 1184 * Real.pi * (Real.pi - γ) * γ ^ β) /
      ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1))

theorem oscCPlus_def (α β γ : ℝ) (p : ℕ) :
    oscCPlus α β γ p =
      Real.pi + 24 * Real.pi * γ ^ (2 * α) +
        128 * Real.sqrt (3 * Real.pi) * (4 * Real.exp 1 + 1) ^ (α + 1) / ((β + 1) * γ ^ (p + 3)) +
        128 * Real.sqrt (3 * Real.pi) / γ ^ (p + 3) * ProbabilityTheory.beta (α + 1) (β + 1) +
        (9280 * γ ^ α + 1184 * Real.pi * (Real.pi - γ) * γ ^ β) /
          ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) := by rfl

/-- Nonnegativity `0 ≤ oscCPlus α β γ p` for `0 < γ ≤ π / 2`, `-1 < β`, `-1 < α`. -/
theorem oscCPlus_nonneg {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hβ : -1 < β) (hα : -1 < α) (p : ℕ) : 0 ≤ oscCPlus α β γ p := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_sub : 0 ≤ Real.pi - γ := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hbeta := (ProbabilityTheory.beta_pos hα1 hβ1).le
  rw [oscCPlus_def]
  positivity

/-! ### Section 2: Trigonometric, Algebraic, and FTC Helpers -/

theorem gamma_sq_div_five_le_one_sub_cos {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    γ ^ 2 / 5 ≤ 1 - Real.cos γ := by
  have hsin := Real.mul_le_sin (by linarith : 0 ≤ γ / 2) (by linarith : γ / 2 ≤ Real.pi / 2)
  have h1c : 1 - Real.cos γ = 2 * Real.sin (γ / 2) ^ 2 := by
    nth_rw 1 [show γ = 2 * (γ / 2) by ring]; rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (γ / 2)]
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h2_ge : γ / Real.pi ≤ Real.sin (γ / 2) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsin
  have hsq : (γ / Real.pi) ^ 2 ≤ Real.sin (γ / 2) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hγ0.le Real.pi_pos.le) h2_ge 2
  rw [h1c, div_pow] at *
  have h5 : γ ^ 2 / 5 ≤ 2 * (γ ^ 2 / Real.pi ^ 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
    nlinarith [sq_nonneg γ, hpi]
  linarith

private theorem one_sub_cos_le_gamma_sq_div_two (γ : ℝ) : 1 - Real.cos γ ≤ γ ^ 2 / 2 := by
  have h1c : 1 - Real.cos γ = 2 * Real.sin (γ / 2) ^ 2 := by
    nth_rw 1 [show γ = 2 * (γ / 2) by ring]; rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (γ / 2)]
  have hsq : Real.sin (γ / 2) ^ 2 ≤ (γ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (γ / 2)), ← sq_abs (γ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  rw [h1c]; nlinarith

private theorem one_sub_cos_half_le_gamma_sq_div_eight (γ : ℝ) :
    1 - Real.cos (γ / 2) ≤ γ ^ 2 / 8 := by
  simpa [show (γ / 2) ^ 2 / 2 = γ ^ 2 / 8 by ring] using one_sub_cos_le_gamma_sq_div_two (γ / 2)

theorem gamma_sq_div_four_le_cos_half_sub_cos {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) : γ ^ 2 / 4 ≤ Real.cos (γ / 2) - Real.cos γ := by
  set s := Real.sin (γ / 4)
  have h1c2 : Real.cos (γ / 2) = 1 - 2 * s ^ 2 := by
    rw [show γ / 2 = 2 * (γ / 4) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (γ / 4)]
  have hcos : Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ γ two_ne_zero] using Real.cos_two_mul (γ / 2)
  have hid : Real.cos (γ / 2) - Real.cos γ = 2 * s ^ 2 * (3 - 4 * s ^ 2) := by
    rw [hcos, h1c2]; ring
  have hγ4_pos : 0 < γ / 4 := by linarith
  have hγ4_ub : γ / 4 < 2 / 5 := by linarith [Real.pi_lt_d2]
  have hs_le : s ≤ 2 / 5 := (Real.sin_le hγ4_pos.le).trans hγ4_ub.le
  have hs_gt : (73 / 75 : ℝ) * (γ / 4) ≤ s := by
    have hcube := Real.sin_gt_sub_cube hγ4_pos
    have hpow : (γ / 4) ^ 3 ≤ (2 / 5) ^ 2 * (γ / 4) := by
      have hsq : (γ / 4) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hγ4_pos.le hγ4_ub.le 2
      nlinarith
    linarith
  have hs_sq : ((73 / 75 : ℝ) * (γ / 4)) ^ 2 ≤ s ^ 2 :=
    pow_le_pow_left₀ (by positivity) hs_gt 2
  have h3_ge : (59 / 25 : ℝ) ≤ 3 - 4 * s ^ 2 := by
    nlinarith [pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi hγ4_pos.le (by linarith [Real.pi_pos])) hs_le 2]
  rw [hid]
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hs_sq zero_le_two) h3_ge
    (by norm_num) (by positivity)
  nlinarith [sq_nonneg γ]

private theorem sqrt_two_lt_142 : Real.sqrt 2 < 142 / 100 :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

theorem one_le_pi_div_two_mul_rpow {γ β : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hβ : -1 < β) (hβ0 : β ≤ 0) : 1 ≤ (Real.pi / 2) * γ ^ β := by
  have h1 : (Real.pi / 2) ^ β ≤ γ ^ β := Real.rpow_le_rpow_of_nonpos hγ0 hγπ hβ0
  have h2 : (Real.pi / 2) ^ (-1 : ℝ) ≤ (Real.pi / 2) ^ β :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hβ.le
  rw [Real.rpow_neg_one] at h2
  have hpi2 : 0 < Real.pi / 2 := by positivity [Real.pi_pos]
  calc (1 : ℝ) = (Real.pi / 2) * (Real.pi / 2)⁻¹ := (mul_inv_cancel₀ hpi2.ne').symm
    _ ≤ (Real.pi / 2) * γ ^ β := mul_le_mul_of_nonneg_left (h2.trans h1) hpi2.le

private theorem abs_im_ge_of_sq_eq_neg_log' {w : ℂ} {s B M τ : ℝ}
    (hsq : w ^ 2 = ((-Real.log s : ℝ) : ℂ) + Complex.I * (B : ℂ))
    (hs0 : 0 < s) (hs1 : s < 1) (hM0 : 0 < M) (hBM : |B| ≤ M * (-Real.log s)) (hτ : 0 < τ) :
    |B| / Real.sqrt (2 * (2 + M)) * Real.sqrt τ * s ^ (τ / 2) ≤ |w.im| := by
  have hlog_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs0 hs1)
  have hrad_le : Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) ≤ (1 + M) * (-Real.log s) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have : B ^ 2 ≤ (M * (-Real.log s)) ^ 2 := by
        rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg B) hBM 2
      nlinarith [sq_pos_of_pos hlog_pos]⟩
  have hdiff : B ^ 2 / (2 * (2 + M) * (-Real.log s)) ≤
      (Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) - (-Real.log s)) / 2 := by
    have hrad_ge : -Real.log s ≤ Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg B])
    have hsq_r := Real.sq_sqrt (by positivity : 0 ≤ (-Real.log s) ^ 2 + B ^ 2)
    rw [show (Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) - (-Real.log s)) / 2 =
      B ^ 2 / (2 * (Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) + (-Real.log s))) by
      rw [div_eq_div_iff two_ne_zero (by positivity)]; nlinarith]
    exact div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (by linarith)
  have hlog_exp : τ * (-Real.log s) * s ^ τ ≤ 1 := by
    rw [Real.rpow_def_of_pos hs0, show Real.log s * τ = -(τ * (-Real.log s)) by ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    linarith [Real.add_one_le_exp (τ * (-Real.log s))]
  rw [(norm_sq_and_abs_im_of_sq_eq hsq).2]; refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, mul_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity), Real.sq_sqrt hτ.le,
    ← Real.rpow_natCast (s ^ (τ / 2)) 2, ← Real.rpow_mul hs0.le,
    show τ / 2 * ((2 : ℕ) : ℝ) = τ by norm_num]
  refine le_trans ?_ hdiff
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
    show B ^ 2 * τ * s ^ τ * (2 * (2 + M) * (-Real.log s)) =
      (B ^ 2 * (2 * (2 + M))) * (τ * (-Real.log s) * s ^ τ) by ring]
  exact mul_le_of_le_one_right (by positivity) hlog_exp

theorem abs_im_oscWUpper_ge_near_one_left {γ α t : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (ht : t ∈ Set.Ico (Real.cos (γ / 2)) 1) :
    (1 / 3 : ℝ) * Real.sqrt (α + 1) * |(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) *
        |t - 1| ^ ((α + 1) / 2) ≤ |(oscWUpper γ t).im| := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hc2_ge : 1 / 2 < Real.cos (γ / 2) := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos ⟨by positivity,
      by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : γ / 2 < Real.pi / 3)
  have hc2_gt : Real.cos γ < Real.cos (γ / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hγ0.le, hlt.le⟩ (by linarith)
  have hden : 0 < 2 * (t - Real.cos γ) := by linarith [ht.1, hc2_gt]
  set s := (1 - t ^ 2) / (2 * (t - Real.cos γ))
  have hs0 : 0 < s := div_pos (by nlinarith [ht.1, ht.2, hc2_ge]) hden
  have hs_eq : s = |(t + 1) / (2 * (t - Real.cos γ))| * |t - 1| := by
    rw [abs_of_pos (div_pos (by linarith [ht.1, hc2_ge]) hden),
      show |t - 1| = 1 - t by rw [abs_of_neg (by linarith [ht.2])]; ring]; dsimp [s]; ring
  have hcos_eq : Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ γ two_ne_zero] using Real.cos_two_mul (γ / 2)
  have hs_le : s ≤ 1 / 2 := (div_le_div_iff₀ hden two_pos).mpr
    (by nlinarith [ht.1, ht.2, hcos_eq, hc2_ge])
  have hsq : (oscWUpper γ t) ^ 2 =
      ((-Real.log s : ℝ) : ℂ) + Complex.I * (-(Real.pi - γ) : ℝ) := by
    rw [oscWUpper_sq_of_mem_Ioo_cos_one hγ0 hlt ⟨by linarith [ht.1], ht.2⟩,
      show 2 * (t - Real.cos γ) / (1 - t ^ 2) = s⁻¹ by dsimp [s]; field_simp, Real.log_inv]
    push_cast; ring
  have hmain := abs_im_ge_of_sq_eq_neg_log' hsq hs0 (by linarith) (by norm_num : (0 : ℝ) < 8)
    (by
      have hlog_ge : 1 / 2 ≤ -Real.log s := by linarith [Real.log_le_sub_one_of_pos hs0]
      rw [abs_neg, abs_of_pos (by linarith)]; linarith [Real.pi_lt_four])
    (by linarith : 0 < α + 1)
  rw [abs_neg, abs_of_pos (by linarith), hs_eq, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    at hmain
  have hcoeff : (1 / 3 : ℝ) ≤ (Real.pi - γ) / Real.sqrt (2 * (2 + 8)) := by
    have hsq20 : Real.sqrt (2 * (2 + 8)) < 9 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith [Real.pi_gt_three]
  have hmul := mul_le_mul_of_nonneg_right hcoeff
    (by positivity : 0 ≤ Real.sqrt (α + 1) *
      (|(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) * |t - 1| ^ ((α + 1) / 2)))
  linarith

private noncomputable def phiFun (γ u A : ℝ) : ℝ :=
  if u ^ 2 ≤ A then -Real.log (A - u ^ 2 + γ) else Real.log (u ^ 2 - A + γ) - 2 * Real.log γ

private theorem hasDerivAt_phiFun {γ : ℝ} (hγ0 : 0 < γ) (u A : ℝ) :
    HasDerivAt (phiFun γ u) (-(|A - u ^ 2| + γ)⁻¹) A := by
  have hd_pos (x : ℝ) (hx : u ^ 2 ≤ x) :
      HasDerivAt (fun y : ℝ ↦ -Real.log (y - u ^ 2 + γ)) (-(x - u ^ 2 + γ)⁻¹) x := by
    have hne : x - u ^ 2 + γ ≠ 0 := by linarith
    have h := ((Real.hasDerivAt_log hne).comp x (((hasDerivAt_id x).sub_const _).add_const γ)).neg
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards with y; simp
  have hd_neg (x : ℝ) (hx : x ≤ u ^ 2) :
      HasDerivAt (fun y : ℝ ↦ Real.log (u ^ 2 - y + γ) - 2 * Real.log γ)
        (-(u ^ 2 - x + γ)⁻¹) x := by
    have hne : u ^ 2 - x + γ ≠ 0 := by linarith
    have h := ((Real.hasDerivAt_log hne).comp x
      (((hasDerivAt_const x (u ^ 2)).sub (hasDerivAt_id x)).add_const γ)).sub_const
      (2 * Real.log γ)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards with y; simp
  rcases lt_trichotomy A (u ^ 2) with hlt | rfl | hgt
  · rw [abs_of_neg (by linarith), show -(A - u ^ 2) + γ = u ^ 2 - A + γ by ring]
    refine (hd_neg A hlt.le).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with x hx
    exact ite_eq_right_iff.mpr (fun hle ↦ absurd hx (not_lt.mpr hle))
  · rw [sub_self, abs_zero, zero_add]
    have h_ici : HasDerivWithinAt (phiFun γ u) (-γ⁻¹) (Set.Ici (u ^ 2)) (u ^ 2) := by
      have h1 := (hd_pos (u ^ 2) le_rfl).hasDerivWithinAt (s := Set.Ici (u ^ 2))
      rw [sub_self, zero_add] at h1
      exact h1.congr (fun _ hx ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hx h)) (by simp [phiFun])
    have h_iic : HasDerivWithinAt (phiFun γ u) (-γ⁻¹) (Set.Iic (u ^ 2)) (u ^ 2) := by
      have h1 := (hd_neg (u ^ 2) le_rfl).hasDerivWithinAt (s := Set.Iic (u ^ 2))
      rw [sub_self, zero_add] at h1
      refine h1.congr (fun x hx ↦ ?_) (by simp [phiFun]; ring)
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [phiFun]; ring
      · exact ite_eq_right_iff.mpr (fun hle ↦ absurd hlt (not_lt.mpr hle))
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := u ^ 2)]
    exact h_iic.union h_ici
  · rw [abs_of_pos (by linarith)]
    refine (hd_pos A hgt.le).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with x hx
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hx.le h)

private theorem phiFun_sub_le_of_le {γ u a b : ℝ} (hγ0 : 0 < γ) (hab : a ≤ b) :
    phiFun γ u a - phiFun γ u b ≤
      Real.log ((|a - u ^ 2| + γ) / γ) + Real.log ((|b - u ^ 2| + γ) / γ) := by
  have hdiv_ge (z : ℝ) : 0 ≤ Real.log ((|z - u ^ 2| + γ) / γ) :=
    Real.log_nonneg ((one_le_div hγ0).mpr (by linarith [abs_nonneg (z - u ^ 2)]))
  dsimp only [phiFun]
  split_ifs with ha hb hb
  · rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb), neg_sub_neg,
      ← Real.log_div (by linarith) (by linarith)]
    have h1 : Real.log ((b - u ^ 2 + γ) / (a - u ^ 2 + γ)) ≤ Real.log ((b - u ^ 2 + γ) / γ) :=
      Real.log_le_log (div_pos (by linarith) (by linarith))
        (div_le_div_of_nonneg_left (by linarith) hγ0 (by linarith))
    have ha_nn := hdiv_ge a; rw [abs_of_nonneg (sub_nonneg.mpr ha)] at ha_nn; linarith
  · linarith
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp ha)), abs_of_nonneg (sub_nonneg.mpr hb),
      show -(a - u ^ 2) = u ^ 2 - a by ring,
      Real.log_div (by linarith) hγ0.ne', Real.log_div (by linarith) hγ0.ne']
    linarith
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp ha)), abs_of_neg (sub_neg.mpr (not_le.mp hb)),
      show -(a - u ^ 2) = u ^ 2 - a by ring, show -(b - u ^ 2) = u ^ 2 - b by ring,
      Real.log_div (by linarith) hγ0.ne', Real.log_div (by linarith) hγ0.ne']
    have h1 : Real.log (u ^ 2 - a + γ) - Real.log (u ^ 2 - b + γ) ≤
        Real.log (u ^ 2 - a + γ) - Real.log γ :=
      sub_le_sub_left (Real.log_le_log hγ0 (by linarith [not_le.mp hb])) _
    linarith [hdiv_ge b]

/-- Real upper-ray steepest-descent parameter `s(t) = (t^2 - 1) / (2(t - cos γ))` on `(1, ∞)`. -/
noncomputable def oscS (γ t : ℝ) : ℝ :=
  (t ^ 2 - 1) / (2 * (t - Real.cos γ))

/-- Real phase-offset function `a(t) = -log s(t)` along the upper ray `(1, ∞)`. -/
noncomputable def oscA (γ t : ℝ) : ℝ := -Real.log (oscS γ t)

/-- Negative derivative `-a'(t) = (t^2 - 2t cos γ + 1) / ((t^2 - 1)(t - cos γ))` on `(1, ∞)`. -/
noncomputable def oscNegDerivA (γ t : ℝ) : ℝ :=
  (t ^ 2 - 2 * t * Real.cos γ + 1) / ((t ^ 2 - 1) * (t - Real.cos γ))

theorem oscS_def (γ t : ℝ) : oscS γ t = (t ^ 2 - 1) / (2 * (t - Real.cos γ)) := by rfl
theorem oscA_def (γ t : ℝ) : oscA γ t = -Real.log (oscS γ t) := by rfl
theorem oscNegDerivA_def (γ t : ℝ) :
    oscNegDerivA γ t = (t ^ 2 - 2 * t * Real.cos γ + 1) / ((t ^ 2 - 1) * (t - Real.cos γ)) := by
  rfl

theorem hasDerivAt_oscA {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (ht1 : 1 < t) :
    HasDerivAt (oscA γ) (-oscNegDerivA γ t) t := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have htc : 0 < t - Real.cos γ := by linarith [hcos.2]
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < oscS γ t := div_pos ht2 (by linarith)
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).sub_const (1 : ℝ))
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * (x - Real.cos γ)) 2 t := by
    simpa using (((hasDerivAt_id t).sub_const (Real.cos γ)).const_mul (2 : ℝ))
  have hs_deriv : HasDerivAt (oscS γ)
      ((t ^ 2 - 2 * t * Real.cos γ + 1) / (2 * (t - Real.cos γ) ^ 2)) t := by
    refine (hnum.div hden (by linarith)).congr_deriv ?_; field_simp [htc.ne']; ring
  have hA := ((Real.hasDerivAt_log hs_pos.ne').comp t hs_deriv).neg
  refine (hA.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; simp [oscA]
  · dsimp only [oscNegDerivA, oscS]; field_simp [htc.ne', ht2.ne']

theorem oscNegDerivA_pos {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (ht1 : 1 < t) :
    0 < oscNegDerivA γ t := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have htc : 0 < t - Real.cos γ := by linarith [hcos.2]
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  have hnum : 0 < t ^ 2 - 2 * t * Real.cos γ + 1 := by
    have : t ^ 2 - 2 * t * Real.cos γ + 1 = (t - Real.cos γ) ^ 2 + Real.sin γ ^ 2 := by
      linear_combination -(Real.sin_sq_add_cos_sq γ)
    rw [this]; positivity
  exact div_pos hnum (mul_pos ht2 htc)

theorem oscNegDerivA_continuousOn {γ a b : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ha : 1 < a) : ContinuousOn (oscNegDerivA γ) (Set.Icc a b) := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
    mul_ne_zero (by nlinarith [hs.1]) (by linarith [hs.1, hcos.2])

theorem oscA_antitoneOn {γ a b : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (ha : 1 < a) :
    AntitoneOn (oscA γ) (Set.Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun s hs ↦ (hasDerivAt_oscA hγ0 hγπ (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_oscA hγ0 hγπ
      (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs1 : 1 < s := by linarith [(interior_subset hs).1]
      rw [(hasDerivAt_oscA hγ0 hγπ hs1).deriv]
      linarith [oscNegDerivA_pos hγ0 hγπ hs1])

theorem oscS_lt_one_and_oscA_pos {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ht1 : 1 < t) (ht_ub : t ≤ 1 + Real.sqrt (1 - Real.cos γ)) :
    0 < oscS γ t ∧ oscS γ t < 1 ∧ 0 < oscA γ t := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have h1c : 0 < 1 - Real.cos γ := by linarith [hcos.2]
  have hs_pos : 0 < oscS γ t := div_pos (by nlinarith) (by linarith [hcos.2])
  have hsq : (t - 1) ^ 2 ≤ 1 - Real.cos γ := by
    rw [← Real.sq_sqrt h1c.le]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hdiff : t ^ 2 - 1 < 2 * (t - Real.cos γ) := by
    have hid : 2 * (t - Real.cos γ) - (t ^ 2 - 1) = 2 * (1 - Real.cos γ) - (t - 1) ^ 2 := by ring
    linarith
  have hs_lt1 : oscS γ t < 1 := (div_lt_one (by linarith [hcos.2])).mpr hdiff
  exact ⟨hs_pos, hs_lt1, neg_pos.mpr (Real.log_neg hs_pos hs_lt1)⟩

theorem norm_oscWUpper_pow_ge {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
      Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
      Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
      Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1)) (p : ℕ) :
    γ ^ p ≤ ‖oscWUpper γ t‖ ^ (2 * p) := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg γ) (sqrt_le_norm_oscWUpper hγ0 hγπ hts) (2 * p)
  rwa [pow_mul, Real.sq_sqrt hγ0.le] at h

theorem norm_oscWUpper_sub_inv_le_abs {γ t : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (ht1 : 1 < t) (ht_ub : t ≤ 1 + Real.sqrt (1 - Real.cos γ)) (u : ℝ) :
    ‖oscWUpper γ t - (u : ℂ)‖⁻¹ ≤
      Real.sqrt 2 * ((Real.sqrt (oscA γ t + γ) + |u|) / (|oscA γ t - u ^ 2| + γ)) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hA_nn := (oscS_lt_one_and_oscA_pos hγ0 hγπ ht1 ht_ub).2.2.le
  set w := oscWUpper γ t
  have hsq : w ^ 2 = (oscA γ t : ℂ) + Complex.I * (γ : ℂ) := by
    rw [oscWUpper_sq_of_gt_one hγ0 hlt ht1, oscA, oscS, ← Real.log_inv, inv_div]
  have hwu_ne : w + (u : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
    exact oscWUpper_im_ne_zero hγ0 hγπ (by linarith)
      (by linarith [(osc_cos_mem_Ioo hγ0 hγπ).2]) ht1.ne' him
  have hdiff_sq : w ^ 2 - (u : ℂ) ^ 2 = ((oscA γ t - u ^ 2 : ℝ) : ℂ) + Complex.I * (γ : ℂ) := by
    rw [hsq]; push_cast; ring
  have hnorm_prod : ‖w - (u : ℂ)‖ * ‖w + (u : ℂ)‖ =
      Real.sqrt ((oscA γ t - u ^ 2) ^ 2 + γ ^ 2) := by
    rw [← norm_mul, show (w - (u : ℂ)) * (w + (u : ℂ)) = w ^ 2 - (u : ℂ) ^ 2 by ring, hdiff_sq,
      ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, add_zero, zero_mul, zero_add, sq]
    ring_nf
  have hw_le : ‖w‖ ≤ Real.sqrt (oscA γ t + γ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), (norm_sq_and_abs_im_of_sq_eq hsq).1]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [sq_nonneg (oscA γ t), sq_nonneg γ]⟩)
  have hwu_le : ‖w + (u : ℂ)‖ ≤ Real.sqrt (oscA γ t + γ) + |u| := by
    have h1 := norm_add_le w (u : ℂ); rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith
  have hden_pos : 0 < Real.sqrt ((oscA γ t - u ^ 2) ^ 2 + γ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hinv_wu : ‖w - (u : ℂ)‖⁻¹ =
      ‖w + (u : ℂ)‖ / Real.sqrt ((oscA γ t - u ^ 2) ^ 2 + γ ^ 2) := by
    rw [← hnorm_prod]; field_simp [(norm_pos_iff.mpr hwu_ne).ne']
  have hinv_sq : (Real.sqrt ((oscA γ t - u ^ 2) ^ 2 + γ ^ 2))⁻¹ ≤
      Real.sqrt 2 / (|oscA γ t - u ^ 2| + γ) := by
    rw [← one_div, div_le_div_iff₀ hden_pos (by positivity), one_mul, ← sq_abs (oscA γ t - u ^ 2)]
    calc |oscA γ t - u ^ 2| + γ ≤ Real.sqrt (2 * (|oscA γ t - u ^ 2| ^ 2 + γ ^ 2)) :=
          Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (|oscA γ t - u ^ 2| - γ)])
      _ = Real.sqrt 2 * Real.sqrt (|oscA γ t - u ^ 2| ^ 2 + γ ^ 2) := Real.sqrt_mul zero_le_two _
  rw [hinv_wu, div_eq_mul_inv]
  calc ‖w + (u : ℂ)‖ * (Real.sqrt ((oscA γ t - u ^ 2) ^ 2 + γ ^ 2))⁻¹
      ≤ (Real.sqrt (oscA γ t + γ) + |u|) * (Real.sqrt 2 / (|oscA γ t - u ^ 2| + γ)) :=
        mul_le_mul hwu_le hinv_sq (by positivity) (by positivity)
    _ = Real.sqrt 2 * ((Real.sqrt (oscA γ t + γ) + |u|) / (|oscA γ t - u ^ 2| + γ)) := by ring

theorem norm_oscUpperLimit_F_le {α β γ t d : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1)
    (hts : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
      Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
      Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
      Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1))
    (p : ℕ) (u : ℝ) (hd : 0 < d) (hden : d ≤ ‖oscWUpper γ t - (u : ℂ)‖) :
    ‖oscUpperLimit (fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ))))
        t‖ ≤
      |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| / (γ ^ p * d) := by
  have hup := oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ ht1 htc ht2 (2 * p) 1 u
  simp only [pow_one] at hup
  rw [hup, norm_div, norm_mul, norm_pow, norm_oscAmplitudeUpper α β ht1 htc ht2]
  exact div_le_div₀ (by positivity) le_rfl (mul_pos (pow_pos hγ0 p) hd)
    (mul_le_mul (norm_oscWUpper_pow_ge hγ0 hγπ hts p) hden hd.le (pow_nonneg (norm_nonneg _) _))

theorem tip_exp_integral_le {α γ a b : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα1 : 0 < α + 1) (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 1 + Real.sqrt (1 - Real.cos γ)) :
    (∫ t in a..b, Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t) ≤ 1 / (α + 1) := by
  have hd (t : ℝ) (ht : 1 < t) : HasDerivAt (fun s ↦ Real.exp (-(α + 1) * oscA γ s) / (α + 1))
      (Real.exp (-(α + 1) * oscA γ t) * oscNegDerivA γ t) t := by
    have h1 := ((hasDerivAt_oscA hγ0 hγπ ht).const_mul (-(α + 1))).exp.div_const (α + 1)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp
    · field_simp [hα1.ne']
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab
    (fun t ht ↦ (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (by linarith [ht.1]))
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (oscNegDerivA_pos hγ0 hγπ (by linarith [ht.1])).le)
  have hb_pos : 0 ≤ oscA γ b := (oscS_lt_one_and_oscA_pos hγ0 hγπ (by linarith) hb).2.2.le
  have hexp_le1 : Real.exp (-(α + 1) * oscA γ b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [hftc, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(α + 1) * oscA γ a)]) hα1.le

theorem tip_cauchy_integral_le {γ a b : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 1 + Real.sqrt (1 - Real.cos γ)) (u : ℝ)
    (hAu : ∀ t ∈ Set.Icc a b, oscA γ t ≤ 2 * u ^ 2) :
    (∫ t in a..b, oscNegDerivA γ t / (|oscA γ t - u ^ 2| + γ)) ≤
      2 * Real.log ((u ^ 2 + γ) / γ) := by
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    (F := fun t ↦ phiFun γ u (oscA γ t))
    (f := fun t ↦ oscNegDerivA γ t / (|oscA γ t - u ^ 2| + γ)) hab
    (fun t ht ↦ ((hasDerivAt_phiFun hγ0 u (oscA γ t)).continuousAt.comp
      (hasDerivAt_oscA hγ0 hγπ (by linarith [ht.1])).continuousAt).continuousWithinAt)
    (fun t ht ↦ ((hasDerivAt_phiFun hγ0 u (oscA γ t)).comp t
      (hasDerivAt_oscA hγ0 hγπ (by linarith [ht.1]))).congr_deriv (by ring))
    (fun t ht ↦ div_nonneg (oscNegDerivA_pos hγ0 hγπ (by linarith [ht.1])).le (by positivity))
  have hAb_ge : 0 ≤ oscA γ b := (oscS_lt_one_and_oscA_pos hγ0 hγπ (by linarith) hb).2.2.le
  have hAa_ge : 0 ≤ oscA γ a := (oscS_lt_one_and_oscA_pos hγ0 hγπ ha (hab.trans hb)).2.2.le
  have hA_anti := oscA_antitoneOn (b := b) hγ0 hγπ ha ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h1 := phiFun_sub_le_of_le (γ := γ) (u := u) hγ0 hA_anti
  have hlog_z (z : ℝ) (hz0 : 0 ≤ z) (hz2 : z ≤ 2 * u ^ 2) :
      Real.log ((|z - u ^ 2| + γ) / γ) ≤ Real.log ((u ^ 2 + γ) / γ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (by linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |z - u ^ 2| ≤ u ^ 2)]) hγ0.le)
  linarith [hlog_z _ hAb_ge (hAu b ⟨hab, le_rfl⟩), hlog_z _ hAa_ge (hAu a ⟨le_rfl, hab⟩)]

theorem tip_kernel_pointwise_ge_two_u_sq {c γ u A : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hA : 1 / 4 ≤ A) (h2 : 2 * u ^ 2 ≤ A) :
    Real.exp (-c * A) * (Real.sqrt (A + γ) + |u|) / (|A - u ^ 2| + γ) ≤
      16 * Real.exp (-c * A) := by
  have hγ2 : γ ≤ 2 := by linarith [Real.pi_lt_d2]
  have hu_le : |u| ≤ Real.sqrt A := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt : Real.sqrt (A + γ) ≤ 3 * Real.sqrt A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hden : A / 2 ≤ |A - u ^ 2| + γ := by rw [abs_of_nonneg (by linarith)]; linarith
  have h12 : (1 / 2 : ℝ) ≤ Real.sqrt A := Real.le_sqrt_of_sq_le (by linarith)
  have hrat : (Real.sqrt (A + γ) + |u|) / (|A - u ^ 2| + γ) ≤ 16 := by
    calc (Real.sqrt (A + γ) + |u|) / (|A - u ^ 2| + γ)
        ≤ (3 * Real.sqrt A + Real.sqrt A) / (A / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hden
      _ = 8 * Real.sqrt A / A := by ring
      _ = 8 / Real.sqrt A := by
          nth_rw 2 [← Real.mul_self_sqrt (by linarith : 0 ≤ A)]
          field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < A)).ne']
      _ ≤ 8 / (1 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h12
      _ = 16 := by norm_num
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem tip_kernel_pointwise_bound {c γ u A : ℝ} (hc0 : 0 < c)
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hA : 1 / 4 ≤ A) :
    Real.exp (-c * A) * (Real.sqrt (A + γ) + |u|) / (|A - u ^ 2| + γ) ≤
      16 * Real.exp (-c * A) +
        (if 1 / 8 ≤ u ^ 2 then
          5 * |u| * Real.exp (-c * u ^ 2 / 2) / (|A - u ^ 2| + γ) else 0) := by
  have hγ16 : γ ≤ 16 / 10 := by linarith [Real.pi_lt_d2]
  by_cases h1 : A ≤ u ^ 2 / 2
  · have hu2 : 1 / 2 ≤ u ^ 2 := by linarith
    have hu_pos : 0 < |u| := abs_pos.mpr (by intro h0; simp [h0] at hu2; norm_num at hu2)
    have hu_abs : 1 / Real.sqrt 2 ≤ |u| := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt : Real.sqrt (A + γ) ≤ 3 * |u| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; rw [mul_pow, sq_abs]; linarith
    have hden : u ^ 2 / 2 ≤ |A - u ^ 2| + γ := by rw [abs_of_neg (by linarith)]; linarith
    have hrat : (Real.sqrt (A + γ) + |u|) / (|A - u ^ 2| + γ) ≤ 16 := by
      calc (Real.sqrt (A + γ) + |u|) / (|A - u ^ 2| + γ)
          ≤ (3 * |u| + |u|) / (u ^ 2 / 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hden
        _ = 8 / |u| := by rw [← sq_abs u]; field_simp [hu_pos.ne']; ring
        _ ≤ 8 * Real.sqrt 2 := by
            rw [div_le_iff₀ hu_pos]
            calc 8 = 8 * (Real.sqrt 2 * (1 / Real.sqrt 2)) := by field_simp
              _ ≤ 8 * (Real.sqrt 2 * |u|) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hu_abs (Real.sqrt_nonneg _)) (by norm_num)
              _ = 8 * Real.sqrt 2 * |u| := by ring
        _ ≤ 16 := by linarith [sqrt_two_lt_142]
    rw [mul_div_assoc]
    exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le).trans_eq
      (mul_comm _ _)) (by split_ifs <;> positivity)
  · by_cases h2 : 2 * u ^ 2 ≤ A
    · exact le_add_of_le_of_nonneg (tip_kernel_pointwise_ge_two_u_sq hγ0 hγπ hA h2)
        (by split_ifs <;> positivity)
    · push Not at h1 h2
      have hu2 : 1 / 8 ≤ u ^ 2 := by linarith
      have hsqrt : Real.sqrt (A + γ) ≤ 4 * |u| := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; rw [mul_pow, sq_abs]; linarith
      have hexp : Real.exp (-c * A) ≤ Real.exp (-c * u ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hc0])
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu2 h)]
      exact le_add_of_nonneg_left (by positivity) |> fun h ↦ h.trans' <| by
        calc Real.exp (-c * A) * (Real.sqrt (A + γ) + |u|) / (|A - u ^ 2| + γ)
            ≤ Real.exp (-c * u ^ 2 / 2) * (4 * |u| + |u|) / (|A - u ^ 2| + γ) :=
              div_le_div_of_nonneg_right (mul_le_mul hexp (by linarith) (by positivity)
                (Real.exp_pos _).le) (by positivity)
          _ = 5 * |u| * Real.exp (-c * u ^ 2 / 2) / (|A - u ^ 2| + γ) := by ring

private theorem tip_u_log_one_add_le {α : ℝ} (hα1 : 0 < α + 1) (hα1_le1 : α + 1 ≤ 1)
    {u : ℝ} (hu2 : 1 / 8 ≤ u ^ 2) :
    10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log (1 + u ^ 2) ≤ 35 / (α + 1) := by
  set v := (α + 1) * u ^ 2 / 2
  have hv : 0 < v := by positivity
  have hu_eq : |u| = Real.sqrt (2 / (α + 1)) * Real.sqrt v := by
    rw [← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq_eq_abs]; congr 1; dsimp [v]; field_simp [hα1.ne']
  have hv_exp : Real.sqrt v * Real.exp (-v) ≤ 1 / 2 := by
    have : 2 * Real.sqrt v ≤ Real.exp v := by
      have := Real.sq_sqrt hv.le; nlinarith [sq_nonneg (Real.sqrt v - 1), Real.add_one_le_exp v]
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  have hv_lin_exp : v * Real.exp (-v) ≤ 1 / 2 := by
    have h1 : 1 + v / 2 ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
    have hsq : Real.exp (v / 2) ^ 2 = Real.exp v := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : 2 * v ≤ Real.exp v := by nlinarith [sq_nonneg (v / 2 - 1)]
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  have hlog_add : Real.log (1 + 2 * v) ≤ 2 * Real.sqrt (2 * v) := by
    have h1 : 1 + Real.sqrt (2 * v) ≤ Real.exp (Real.sqrt (2 * v)) := by
      linarith [Real.add_one_le_exp (Real.sqrt (2 * v))]
    have hsq : Real.exp (Real.sqrt (2 * v)) ^ 2 = Real.exp (2 * Real.sqrt (2 * v)) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : 1 + 2 * v ≤ Real.exp (2 * Real.sqrt (2 * v)) := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * v), Real.sqrt_nonneg (2 * v)]
    simpa [Real.log_exp] using Real.log_le_log (by positivity) h2
  have hlog_inv_a : Real.log ((α + 1)⁻¹) ≤ 2 / Real.sqrt (α + 1) := by
    rw [← show ((Real.sqrt (α + 1))⁻¹) ^ 2 = (α + 1)⁻¹ by rw [inv_pow, Real.sq_sqrt hα1.le],
      Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hα1))
    push_cast; rw [div_eq_mul_inv]; linarith
  have hlog_1u : Real.log (1 + u ^ 2) ≤ 2 * Real.sqrt (2 * v) + 2 / Real.sqrt (α + 1) := by
    have h1 : 1 + u ^ 2 ≤ (1 + 2 * v) * (α + 1)⁻¹ := by
      have h_inv : 1 ≤ (α + 1)⁻¹ := (one_le_inv₀ hα1).mpr hα1_le1
      have hu_v : u ^ 2 = 2 * v * (α + 1)⁻¹ := by dsimp [v]; field_simp [hα1.ne']
      rw [hu_v]; nlinarith [show 0 ≤ 2 * v * (α + 1)⁻¹ by positivity]
    have h2 := (Real.log_le_log (by positivity) h1).trans
      (by rw [Real.log_mul (by positivity) (by positivity)])
    linarith
  have hsq2 : Real.sqrt (2 / (α + 1)) = Real.sqrt 2 / Real.sqrt (α + 1) :=
    Real.sqrt_div zero_le_two _
  have ha_sq : α + 1 ≤ Real.sqrt (α + 1) := by
    nth_rw 1 [← Real.sqrt_sq hα1.le]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h_p1 : Real.sqrt (2 / (α + 1)) * Real.sqrt v * Real.exp (-v) * (2 * Real.sqrt (2 * v)) ≤
      2 / Real.sqrt (α + 1) := by
    rw [hsq2, Real.sqrt_mul zero_le_two v]
    have hsqv := Real.mul_self_sqrt hv.le
    have hsq2m := Real.mul_self_sqrt zero_le_two
    calc (Real.sqrt 2 / Real.sqrt (α + 1)) * Real.sqrt v * Real.exp (-v) *
          (2 * (Real.sqrt 2 * Real.sqrt v))
        = (2 * (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt (α + 1)) *
            ((Real.sqrt v * Real.sqrt v) * Real.exp (-v)) := by ring
      _ = (4 / Real.sqrt (α + 1)) * (v * Real.exp (-v)) := by rw [hsqv, hsq2m]; ring
      _ ≤ (4 / Real.sqrt (α + 1)) * (1 / 2) := mul_le_mul_of_nonneg_left hv_lin_exp (by positivity)
      _ = 2 / Real.sqrt (α + 1) := by ring
  have h_p2 : Real.sqrt (2 / (α + 1)) * Real.sqrt v * Real.exp (-v) * (2 / Real.sqrt (α + 1)) ≤
      Real.sqrt 2 / (α + 1) := by
    rw [hsq2]
    calc (Real.sqrt 2 / Real.sqrt (α + 1)) * Real.sqrt v * Real.exp (-v) * (2 / Real.sqrt (α + 1))
        = (2 * Real.sqrt 2 / (Real.sqrt (α + 1) * Real.sqrt (α + 1))) *
            (Real.sqrt v * Real.exp (-v)) := by ring
      _ = (2 * Real.sqrt 2 / (α + 1)) * (Real.sqrt v * Real.exp (-v)) := by
          rw [Real.mul_self_sqrt hα1.le]
      _ ≤ (2 * Real.sqrt 2 / (α + 1)) * (1 / 2) := mul_le_mul_of_nonneg_left hv_exp (by positivity)
      _ = Real.sqrt 2 / (α + 1) := by ring
  rw [show -(α + 1) * u ^ 2 / 2 = -v by dsimp [v]; ring, hu_eq]
  have hnonneg : 0 ≤ Real.sqrt (2 / (α + 1)) * Real.sqrt v * Real.exp (-v) := by positivity
  have h_dist : (Real.sqrt (2 / (α + 1)) * Real.sqrt v * Real.exp (-v)) *
      (2 * Real.sqrt (2 * v) + 2 / Real.sqrt (α + 1)) ≤
      2 / Real.sqrt (α + 1) + Real.sqrt 2 / (α + 1) := by
    rw [mul_add]; exact add_le_add h_p1 h_p2
  calc 10 * (Real.sqrt (2 / (α + 1)) * Real.sqrt v) * Real.exp (-v) * Real.log (1 + u ^ 2)
      = 10 * ((Real.sqrt (2 / (α + 1)) * Real.sqrt v * Real.exp (-v)) *
          Real.log (1 + u ^ 2)) := by ring
    _ ≤ 10 * ((Real.sqrt (2 / (α + 1)) * Real.sqrt v * Real.exp (-v)) *
          (2 * Real.sqrt (2 * v) + 2 / Real.sqrt (α + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_1u hnonneg) (by norm_num)
    _ ≤ 10 * (2 / Real.sqrt (α + 1) + Real.sqrt 2 / (α + 1)) :=
        mul_le_mul_of_nonneg_left h_dist (by norm_num)
    _ ≤ 10 * (2 / (α + 1) + 3 / 2 / (α + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_left zero_le_two hα1 ha_sq)
          (div_le_div_of_nonneg_right (by linarith [sqrt_two_lt_142]) hα1.le)) (by norm_num)
    _ = 35 / (α + 1) := by ring

theorem tip_tail_bound {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) (u : ℝ) :
    (3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p) *
        (32 / (α + 1) +
          if 1 / 8 ≤ u ^ 2 then
            10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log ((u ^ 2 + γ) / γ)
          else 0) ≤
      2300 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) +
        (if γ ≤ 1 then 150 else 0) / ((β + 1) * γ ^ (p + 3)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα1_le1 : α + 1 ≤ 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have h_rpow_ab : (β + 1) ^ (3 / 2 : ℝ) ≤ α + 1 := by
    have h1 : (β + 1) ^ (3 / 2 : ℝ) ≤ (α + 1) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hβ1.le (by linarith) (by positivity)
    have h2 : (α + 1) ^ (3 / 2 : ℝ) = (α + 1) * Real.sqrt (α + 1) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hα1, Real.rpow_one]
    nlinarith [Real.sqrt_le_one.mpr hα1_le1]
  have hγ_piece (C : ℝ) (hC : 0 ≤ C) (hC_ub : C * (Real.pi / 2) ≤ 2300) :
      C * γ ^ (2 * α) / ((α + 1) * γ ^ p) ≤
        2300 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) := by
    have hγ_split : γ ^ (2 * α) = γ ^ α * γ ^ (α + 1) * γ⁻¹ := by
      rw [show 2 * α = α + (α + 1) + (-1) by ring, Real.rpow_add hγ0, Real.rpow_add hγ0,
        Real.rpow_neg_one]
    have hγ_le : γ ^ (α + 1) ≤ Real.pi / 2 :=
      (Real.rpow_le_rpow hγ0.le hγπ hα1.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hα1_le1).trans_eq
          (Real.rpow_one _))
    rw [hγ_split]
    calc C * (γ ^ α * γ ^ (α + 1) * γ⁻¹) / ((α + 1) * γ ^ p)
        = (C * γ ^ (α + 1)) * γ ^ α / ((α + 1) * γ ^ (p + 1)) := by
          rw [pow_succ]; field_simp [hγ0.ne', hα1.ne', (pow_pos hγ0 p).ne']
      _ ≤ 2300 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hγ_le hC).trans hC_ub)
              (Real.rpow_nonneg hγ0.le _)) (by positivity)
            (mul_le_mul_of_nonneg_right h_rpow_ab (pow_nonneg hγ0.le _))
  have hconst67 : 3 * Real.sqrt 2 * 5 * 67 * (Real.pi / 2) ≤ 2300 := by
    have := sqrt_two_lt_142; have := Real.pi_lt_d2; nlinarith
  have hP_pos : 0 ≤ 3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p := by positivity
  by_cases hu2 : 1 / 8 ≤ u ^ 2
  · simp only [hu2, ↓reduceIte]
    have h1u := tip_u_log_one_add_le hα1 hα1_le1 hu2
    have h_alg67 : (3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p) * (32 / (α + 1) + 35 / (α + 1)) =
        (3 * Real.sqrt 2 * 5 * 67) * γ ^ (2 * α) / ((α + 1) * γ ^ p) := by
      field_simp [hα1.ne', (pow_pos hγ0 p).ne']; ring
    by_cases hγ1 : γ ≤ 1
    · simp only [hγ1, ↓reduceIte]
      have hlog_split : Real.log ((u ^ 2 + γ) / γ) ≤ Real.log (1 + u ^ 2) + Real.log (γ⁻¹) := by
        have h1 : (u ^ 2 + γ) / γ ≤ (1 + u ^ 2) * γ⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        exact (Real.log_le_log (by positivity) h1).trans
          (by rw [Real.log_mul (by positivity) (by positivity)])
      have h_log_g_piece : (3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p) *
          (10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log (γ⁻¹)) ≤
          150 / ((β + 1) * γ ^ (p + 3)) := by
        set v := (α + 1) * u ^ 2 / 2
        have hv : 0 < v := by positivity
        have hu_eq : |u| = Real.sqrt (2 / (α + 1)) * Real.sqrt v := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]; congr 1
          dsimp [v]; field_simp [hα1.ne']
        have hv_exp : Real.sqrt v * Real.exp (-v) ≤ 1 / 2 := by
          have : 2 * Real.sqrt v ≤ Real.exp v := by
            have := Real.sq_sqrt hv.le
            nlinarith [sq_nonneg (Real.sqrt v - 1), Real.add_one_le_exp v]
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        have h1 : Real.log (γ⁻¹) ≤ γ⁻¹ := by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hγ0)]
        have h2 : 10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log (γ⁻¹) ≤
            5 * Real.sqrt 2 * γ⁻¹ / Real.sqrt (α + 1) := by
          rw [show -(α + 1) * u ^ 2 / 2 = -v by dsimp [v]; ring, hu_eq, Real.sqrt_div zero_le_two]
          calc 10 * (Real.sqrt 2 / Real.sqrt (α + 1) * Real.sqrt v) * Real.exp (-v) *
                Real.log (γ⁻¹)
              ≤ 10 * (Real.sqrt 2 / Real.sqrt (α + 1)) * (Real.sqrt v * Real.exp (-v)) * γ⁻¹ := by
                have hp : 0 ≤ 10 * (Real.sqrt 2 / Real.sqrt (α + 1)) *
                    (Real.sqrt v * Real.exp (-v)) := by positivity
                nlinarith [h1]
            _ ≤ 10 * (Real.sqrt 2 / Real.sqrt (α + 1)) * (1 / 2) * γ⁻¹ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_exp (by positivity))
                  (inv_nonneg.mpr hγ0.le)
            _ = 5 * Real.sqrt 2 * γ⁻¹ / Real.sqrt (α + 1) := by ring
        have hγ_2a : γ ^ (2 * α) ≤ (γ ^ 2)⁻¹ := by
          refine (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 (by linarith : -2 ≤ 2 * α)).trans_eq ?_
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hγ0.le, Real.rpow_natCast]
        have h_beta_sqa : β + 1 ≤ Real.sqrt (α + 1) := by
          have : α + 1 ≤ Real.sqrt (α + 1) := by
            nth_rw 1 [← Real.sqrt_sq hα1.le]; exact Real.sqrt_le_sqrt (by nlinarith)
          linarith
        calc (3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p) *
              (10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log (γ⁻¹))
            ≤ (3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p) *
                (5 * Real.sqrt 2 * γ⁻¹ / Real.sqrt (α + 1)) := mul_le_mul_of_nonneg_left h2 hP_pos
          _ = 150 * γ ^ (2 * α) / (Real.sqrt (α + 1) * γ ^ (p + 1)) := by
              rw [pow_succ]; have hsq2 := Real.mul_self_sqrt zero_le_two
              field_simp [hγ0.ne', (Real.sqrt_pos.mpr hα1).ne', (pow_pos hγ0 p).ne']
              nlinarith [hsq2]
          _ ≤ 150 * (γ ^ 2)⁻¹ / ((β + 1) * γ ^ (p + 1)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hγ_2a (by norm_num))
                (by positivity) (mul_le_mul_of_nonneg_right h_beta_sqa (pow_nonneg hγ0.le _))
          _ = 150 / ((β + 1) * γ ^ (p + 3)) := by
              rw [show p + 3 = p + 1 + 2 by ring, pow_add]; field_simp [hγ0.ne', hβ1.ne']; ring
      have h_main : (3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p) *
          (32 / (α + 1) + 10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log (1 + u ^ 2)) ≤
          2300 * γ ^ α / ((β + 1) ^ (3 / 2 : ℝ) * γ ^ (p + 1)) := by
        refine (mul_le_mul_of_nonneg_left (add_le_add_right h1u _) hP_pos).trans ?_
        rw [h_alg67]; exact hγ_piece _ (by positivity) hconst67
      have hp : 0 ≤ 10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) := by positivity
      have h_split : 10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log ((u ^ 2 + γ) / γ) ≤
          10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log (1 + u ^ 2) +
          10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log (γ⁻¹) := by nlinarith [hlog_split]
      have := mul_le_mul_of_nonneg_left (add_le_add_right h_split (32 / (α + 1))) hP_pos
      linarith
    · simp only [hγ1, ↓reduceIte, zero_div, add_zero]
      have hlog_le : Real.log ((u ^ 2 + γ) / γ) ≤ Real.log (1 + u ^ 2) := by
        refine Real.log_le_log (by positivity) ?_; rw [div_le_iff₀ hγ0]; nlinarith [sq_nonneg u]
      have h_u_log : 10 * |u| * Real.exp (-(α + 1) * u ^ 2 / 2) * Real.log ((u ^ 2 + γ) / γ) ≤
          35 / (α + 1) := (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans h1u
      refine (mul_le_mul_of_nonneg_left (add_le_add_right h_u_log _) hP_pos).trans ?_
      rw [h_alg67]; exact hγ_piece _ (by positivity) hconst67
  · simp only [hu2, ↓reduceIte, add_zero]
    have hconst32 : 3 * Real.sqrt 2 * 5 * 32 * (Real.pi / 2) ≤ 2300 := by
      have := sqrt_two_lt_142; have := Real.pi_lt_d2; nlinarith
    have h_alg : (3 * Real.sqrt 2 * (5 * γ ^ (2 * α)) / γ ^ p) * (32 / (α + 1)) =
        (3 * Real.sqrt 2 * 5 * 32) * γ ^ (2 * α) / ((α + 1) * γ ^ p) := by
      field_simp [hα1.ne', (pow_pos hγ0 p).ne']
    rw [h_alg]
    exact (hγ_piece _ (by positivity) hconst32).trans (le_add_of_nonneg_right
      (by split_ifs <;> positivity))

end Papers.arxiv_2508_04520
end
end
