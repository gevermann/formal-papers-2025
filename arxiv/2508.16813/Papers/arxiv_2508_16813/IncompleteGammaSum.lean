module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingrong Huang, Stephen Lester, Igor
   Wigman, Nadav Yesha, "On the supremum of random cusp forms", arXiv:2508.16813v1,
   https://arxiv.org/abs/2508.16813v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries

/-!
# Incomplete Gamma Sum Bounds, Poisson Summation, and Discrete Gaussian Tails

This module formalizes the analytic summation and integral estimates used in the near-cusp
analysis of the Bergman kernel for random modular cusp forms.

## Main declarations

* `incompleteGammaSum_le`: exponential tail bound for the truncated Gamma-type series
  `∑' m : ℕ, m ^ κ * exp (-Y * m)` over `|m - κ / Y| > Δ * (κ / Y)`.
* `integral_Ioi_pow_mul_exp_neg_complex`: complex Laplace transform evaluation
  `∫ t in Ioi 0, (t : ℂ) ^ n * Complex.exp (-z * t) = n! / z ^ (n + 1)` for `0 < z.re`.
* `poisson_gamma_tsum_identity`: Poisson summation identity equating the vertical hyperbolic lattice
  sum to the Fourier expansion `∑' m : ℕ, m ^ (k - 1) * exp (-4 * π * m * y)`.
* `tsum_exp_neg_sq_le` and `tsum_exp_neg_sq_le_of_forall_gt`: discrete Gaussian sum bounds for
  shifted lattices `∑' n : ℤ, exp (-a * (n - μ) ^ 2)`.
* `card_int_sub_le_ge_lower`: explicit integer counting lower bound on `{n : ℤ | |n - μ| ≤ S}`.

## Source correspondence

Formalizes `lem:incomplete`, `eq:poisson`, `eq:usefulbd`, and `eq:finalbd` from
`random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16813

open Real Set MeasureTheory Filter
open scoped Interval Topology

/-! ### Part 1: Elementary Log Bounds and Incomplete Gamma Sum (`lem:incomplete`) -/

section IncompleteGammaSum

private lemma monotoneOn_of_hasDerivAt {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (f' : ℝ → ℝ) (hf : ContinuousOn f D) (hd : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ interior D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD hf (fun x hx ↦ (hd x hx).hasDerivWithinAt) hnn

private lemma antitoneOn_of_hasDerivAt {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (f' : ℝ → ℝ) (hf : ContinuousOn f D) (hd : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ interior D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD hf (fun x hx ↦ (hd x hx).hasDerivWithinAt) hnp

private lemma continuousOn_rpow_mul_exp_neg_mul {Y κ : ℝ} (hκ : 0 ≤ κ) :
    ContinuousOn (fun t : ℝ ↦ t ^ κ * Real.exp (-Y * t)) (Ici 0) :=
  (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hκ).mul (Continuous.continuousOn (by fun_prop))

private lemma rpow_mul_exp_neg_eq_scaled {Y κ t : ℝ} (hY : 0 < Y) (hκ : 0 < κ) (ht : 0 < t) :
    (t * (κ / Y)) ^ κ * Real.exp (-(t * κ)) =
      (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (κ * (Real.log t - (t - 1))) := by
  rw [Real.rpow_def_of_pos (mul_pos ht (div_pos hκ hY)),
    Real.rpow_def_of_pos (div_pos hκ (mul_pos (Real.exp_pos 1) hY)),
    ← Real.exp_add, ← Real.exp_add, Real.log_mul ht.ne' (div_pos hκ hY).ne',
    Real.log_div hκ.ne' hY.ne', Real.log_div hκ.ne' (mul_pos (Real.exp_pos 1) hY).ne',
    Real.log_mul (Real.exp_pos 1).ne' hY.ne', Real.log_exp]
  congr 1; ring

private lemma rpow_div_rpow_succ {Y κ : ℝ} (hY : 0 < Y) (hκ : 0 < κ) :
    (κ / (Real.exp 1 * Y)) ^ κ * Y ^ (κ + 1) / Y = (κ / Real.exp 1) ^ κ := by
  rw [Real.rpow_add hY, Real.rpow_one, Real.div_rpow hκ.le (mul_pos (Real.exp_pos 1) hY).le,
    Real.mul_rpow (Real.exp_pos 1).le hY.le, Real.div_rpow hκ.le (Real.exp_pos 1).le]
  field_simp

private lemma stdGamma_inv_eq {κ : ℝ} (hκ : 0 < κ) :
    ((κ / Real.exp 1) ^ κ)⁻¹ = Real.exp (-(κ * Real.log κ - κ)) := by
  rw [Real.rpow_def_of_pos (div_pos hκ (Real.exp_pos 1)),
    Real.log_div hκ.ne' (Real.exp_pos 1).ne', Real.log_exp, ← Real.exp_neg]
  congr 1; ring

/-- For `0 ≤ t ≤ 1`, `log (1 + t) - t ≤ -t ^ 2 / 4`. -/
theorem log_one_add_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log (1 + t) - t ≤ -t ^ 2 / 4 := by
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2 / 4
  have hcont : ContinuousOn φ (Icc 0 1) :=
    ((Continuous.continuousOn (by fun_prop)).log fun x hx ↦ by dsimp; linarith [hx.1]).sub
      continuousOn_id |>.add ((continuousOn_id.pow 2).div_const 4)
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivAt (convex_Icc 0 1) (fun x ↦ (1 + x)⁻¹ - 1 + x / 2) hcont
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have d1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹) x := by
        simpa using ((hasDerivAt_id x).const_add 1).log (by change 1 + x ≠ 0; linarith [hx.1])
      exact (d1.sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 4 |>.congr_deriv (by ring))
    · rw [interior_Icc] at hx
      rw [show (1 + x)⁻¹ - 1 + x / 2 = x * (x - 1) / (2 * (1 + x)) by
        have : 1 + x ≠ 0 := by linarith [hx.1]
        field_simp; ring]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hx.1.le (by linarith [hx.2])) (by linarith [hx.1])
  have hle := hanti (left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  dsimp only [φ] at hle; linarith [Real.log_one]

/-- For `0 ≤ t < 1`, `log (1 - t) + t ≤ -t ^ 2 / 2`. -/
theorem log_one_sub_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 - t) + t ≤ -t ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2
  have hcont : ContinuousOn φ (Icc 0 t) :=
    ((Continuous.continuousOn (by fun_prop)).log fun x hx ↦ by dsimp; linarith [hx.2]).add
      continuousOn_id |>.add ((continuousOn_id.pow 2).div_const 2)
  have hanti : AntitoneOn φ (Icc 0 t) := by
    refine antitoneOn_of_hasDerivAt (convex_Icc 0 t) (fun x ↦ (-1 : ℝ) / (1 - x) + 1 + x) hcont
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have d1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((-1 : ℝ) / (1 - x)) x := by
        simpa using ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).log
          (by change 1 - x ≠ 0; linarith [hx.2])
      exact (d1.add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2 |>.congr_deriv (by ring))
    · rw [interior_Icc] at hx; have hx1 : 0 < 1 - x := by linarith [hx.2]
      rw [show (-1 : ℝ) / (1 - x) + 1 + x = -(x ^ 2) / (1 - x) by field_simp; ring]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hx1.le
  have hle := hanti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  dsimp only [φ] at hle; linarith [Real.log_one]

private lemma one_add_inv_le_one_sub_half {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    (1 + Δ)⁻¹ ≤ 1 - Δ / 2 := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith

/-- For `0 < Y` and `0 < κ`, the function `t ↦ t ^ κ * exp (-Y * t)` is monotone on `[0, κ / Y]`. -/
theorem monotoneOn_rpow_mul_exp_neg_mul {Y κ : ℝ} (hY : 0 < Y) (hκ : 0 < κ) :
    MonotoneOn (fun t : ℝ ↦ t ^ κ * Real.exp (-Y * t)) (Icc 0 (κ / Y)) := by
  let h : ℝ → ℝ := fun t ↦ κ * Real.log t - Y * t
  have hmono : MonotoneOn h (Ioc 0 (κ / Y)) := by
    refine monotoneOn_of_hasDerivAt (convex_Ioc 0 (κ / Y)) (fun t ↦ κ * t⁻¹ - Y) ?_ ?_ ?_
    · exact (continuousOn_const.mul (continuousOn_log.mono fun _ hx ↦ (mem_Ioc.mp hx).1.ne')).sub
        (continuousOn_const.mul continuousOn_id)
    · rw [interior_Ioc]
      exact fun x hx ↦ ((hasDerivAt_log hx.1.ne').const_mul κ).sub
        (by simpa using (hasDerivAt_id x).const_mul Y)
    · rw [interior_Ioc]; intro x hx
      have hκx : x * Y ≤ κ := (le_div_iff₀ hY).mp hx.2.le
      rw [sub_nonneg, ← mul_le_mul_iff_left₀ hx.1, mul_comm Y x, mul_assoc,
        inv_mul_cancel₀ hx.1.ne', mul_one]
      exact hκx
  intro x hx y hy hxy; dsimp only
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [Real.zero_rpow hκ.ne', zero_mul]; positivity
  · have hy0 : 0 < y := hx0.trans_le hxy
    have hpow : ∀ z > 0, z ^ κ * Real.exp (-Y * z) = Real.exp (h z) := fun z hz ↦ by
      rw [Real.rpow_def_of_pos hz, ← Real.exp_add]; congr 1; dsimp only [h]; ring
    rw [hpow x hx0, hpow y hy0]
    exact Real.exp_le_exp.mpr (hmono ⟨hx0, hx.2⟩ ⟨hy0, hy.2⟩ hxy)

/-- For `0 < Y` and `0 < κ`, the function `t ↦ t ^ κ * exp (-Y * t)` is antitone on `[κ / Y, ∞)`. -/
theorem antitoneOn_rpow_mul_exp_neg_mul {Y κ : ℝ} (hY : 0 < Y) (hκ : 0 < κ) :
    AntitoneOn (fun t : ℝ ↦ t ^ κ * Real.exp (-Y * t)) (Ici (κ / Y)) := by
  let h : ℝ → ℝ := fun t ↦ κ * Real.log t - Y * t
  have hcY : 0 < κ / Y := div_pos hκ hY
  have hanti : AntitoneOn h (Ici (κ / Y)) := by
    refine antitoneOn_of_hasDerivAt (convex_Ici (κ / Y)) (fun t ↦ κ * t⁻¹ - Y) ?_ ?_ ?_
    · exact (continuousOn_const.mul (continuousOn_log.mono fun _ hx ↦
        (hcY.trans_le (mem_Ici.mp hx)).ne')).sub (continuousOn_const.mul continuousOn_id)
    · rw [interior_Ici]
      exact fun x hx ↦ ((hasDerivAt_log (hcY.trans hx).ne').const_mul κ).sub
        (by simpa using (hasDerivAt_id x).const_mul Y)
    · rw [interior_Ici]; intro x hx
      have hx0 : 0 < x := hcY.trans hx
      have hκx : κ ≤ x * Y := (div_le_iff₀ hY).mp hx.le
      rw [sub_nonpos, ← mul_le_mul_iff_left₀ hx0, mul_assoc, inv_mul_cancel₀ hx0.ne', mul_one,
        mul_comm Y x]
      exact hκx
  intro x hx y hy hxy; dsimp only
  have hpow : ∀ z ∈ Ici (κ / Y), z ^ κ * Real.exp (-Y * z) = Real.exp (h z) := fun z hz ↦ by
    rw [Real.rpow_def_of_pos (hcY.trans_le hz), ← Real.exp_add]; congr 1; dsimp only [h]; ring
  rw [hpow x hx, hpow y hy]
  exact Real.exp_le_exp.mpr (hanti hx hy hxy)

/-- Upper tail integral bound for `t ^ κ * exp (-t)` on `((1 + Δ) * κ, ∞)`. -/
theorem integral_Ioi_rpow_mul_exp_neg_le {Δ κ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hκ : 0 < κ) :
    IntegrableOn (fun t : ℝ ↦ t ^ κ * Real.exp (-t)) (Ioi ((1 + Δ) * κ)) ∧
      ∫ t in Ioi ((1 + Δ) * κ), t ^ κ * Real.exp (-t) ≤
        (2 / Δ) * (κ / Real.exp 1) ^ κ * Real.exp (-Δ ^ 2 * κ / 4) := by
  let a := (1 + Δ) * κ; have ha : 0 < a := mul_pos (by linarith) hκ
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ κ * Real.exp (-t)) (Ioi a) := by
    refine integrable_of_isBigO_exp_neg (a := a) (b := 1 / 2) one_half_pos ?_ ?_
    · exact (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ha.trans_le hx).ne').mul
        continuousOn_id.neg.rexp
    · simpa only [mul_comm (Real.exp (- _))] using (Real.Gamma_integrand_isLittleO κ).isBigO
  refine ⟨hint, ?_⟩
  let c := (κ / Real.exp 1) ^ κ
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hκ (Real.exp_pos 1)) κ
  let g₁ : ℝ → ℝ := fun t ↦ κ * Real.log t - t - (κ * Real.log κ - κ)
  let G : ℝ → ℝ := fun t ↦ Real.exp (g₁ t)
  let G' : ℝ → ℝ := fun t ↦ (κ / t - 1) * G t
  have hG_deriv : ∀ t ∈ Ici a, HasDerivAt G (G' t) t := fun t ht ↦ by
    have d : HasDerivAt g₁ (κ / t - 1) t :=
      ((((hasDerivAt_log (ha.trans_le ht).ne').const_mul κ).sub
        (hasDerivAt_id t)).sub_const _).congr_deriv (by rw [div_eq_mul_inv])
    simpa only [G', mul_comm] using d.exp
  have hG'_nonpos : ∀ t ∈ Ioi a, G' t ≤ 0 := fun t ht ↦ by
    have hle : κ / t ≤ 1 - Δ / 2 := by
      refine le_trans ((div_le_div_iff_of_pos_left hκ (ha.trans ht) ha).mpr ht.le) ?_
      rw [show κ / ((1 + Δ) * κ) = (1 + Δ)⁻¹ by field_simp]
      exact one_add_inv_le_one_sub_half hΔ0.le hΔ1.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hG_eq : ∀ t > 0, c * G t = t ^ κ * Real.exp (-t) := fun t ht0 ↦ by
    have hc_eq : c = Real.exp (κ * Real.log κ - κ) := by
      have h := congrArg Inv.inv (stdGamma_inv_eq hκ)
      rwa [inv_inv, ← Real.exp_neg, neg_neg] at h
    rw [hc_eq, ← Real.exp_add, Real.rpow_def_of_pos ht0, ← Real.exp_add]
    congr 1; dsimp only [g₁]; ring
  have hG_tendsto : Tendsto G atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ c⁻¹ * (t ^ κ * Real.exp (-1 * t))) atTop (𝓝 (c⁻¹ * 0)) :=
      tendsto_const_nhds.mul (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero κ 1 one_pos)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioi_mem_atTop 0] with t ht0
    rw [neg_one_mul, ← hG_eq t ht0, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hIoi_deriv := integral_Ioi_of_hasDerivAt_of_nonpos' hG_deriv hG'_nonpos hG_tendsto
  have hint_G' := integrableOn_Ioi_deriv_of_nonpos' hG_deriv hG'_nonpos hG_tendsto
  have hG_le : ∀ t ∈ Ioi a, G t ≤ (2 / Δ) * (-G' t) := fun t ht ↦ by
    have h1 : κ / t ≤ (1 + Δ)⁻¹ := by
      rw [show (1 + Δ)⁻¹ = κ / ((1 + Δ) * κ) by field_simp]
      exact (div_le_div_iff_of_pos_left hκ (ha.trans ht) ha).mpr ht.le
    have hslope : Δ / 2 ≤ 1 - κ / t := by linarith [one_add_inv_le_one_sub_half hΔ0.le hΔ1.le]
    calc G t = 1 * G t := (one_mul _).symm
      _ ≤ ((2 / Δ) * (1 - κ / t)) * G t := by
          gcongr; exact (show 1 ≤ (2 / Δ) * (Δ / 2) by field_simp; rfl).trans
            (mul_le_mul_of_nonneg_left hslope (by positivity))
      _ = (2 / Δ) * (-G' t) := by dsimp only [G']; ring
  have hint_G : IntegrableOn G (Ioi a) :=
    IntegrableOn.congr_fun (hint.const_mul c⁻¹) (fun t ht ↦ by
      rw [← hG_eq t (ha.trans ht), ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul])
      measurableSet_Ioi
  have hbound_G : ∫ t in Ioi a, G t ≤ (2 / Δ) * G a := by
    calc ∫ t in Ioi a, G t ≤ ∫ t in Ioi a, (2 / Δ) * (-G' t) :=
          setIntegral_mono_on hint_G (hint_G'.neg.const_mul (2 / Δ)) measurableSet_Ioi hG_le
      _ = (2 / Δ) * G a := by rw [integral_const_mul, integral_neg, hIoi_deriv]; ring
  have hGa_le : G a ≤ Real.exp (-Δ ^ 2 * κ / 4) := by
    have hg₁a : g₁ a = κ * (Real.log (1 + Δ) - Δ) := by
      dsimp only [g₁, a]; rw [Real.log_mul (by linarith) hκ.ne']; ring
    rw [show G a = Real.exp (g₁ a) from rfl, hg₁a]
    exact Real.exp_le_exp.mpr (by nlinarith [log_one_add_sub_le hΔ0.le hΔ1.le])
  have hscaled : ∫ t in Ioi a, t ^ κ * Real.exp (-t) = c * ∫ t in Ioi a, G t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hG_eq t (ha.trans ht)).symm
  rw [hscaled]
  calc c * ∫ t in Ioi a, G t ≤ c * ((2 / Δ) * G a) := mul_le_mul_of_nonneg_left hbound_G hc_pos.le
    _ ≤ c * ((2 / Δ) * Real.exp (-Δ ^ 2 * κ / 4)) := by gcongr
    _ = (2 / Δ) * (κ / Real.exp 1) ^ κ * Real.exp (-Δ ^ 2 * κ / 4) := by ring

/-- Lower tail integral bound for `t ^ κ * exp (-t)` on `[0, (1 - Δ) * κ]`. -/
theorem intervalIntegral_rpow_mul_exp_neg_le {Δ κ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hκ : 0 < κ) :
    ∫ t in (0 : ℝ)..((1 - Δ) * κ), t ^ κ * Real.exp (-t) ≤
      (1 / Δ) * (κ / Real.exp 1) ^ κ * Real.exp (-Δ ^ 2 * κ / 2) := by
  let b := (1 - Δ) * κ; have hb : 0 < b := mul_pos (by linarith) hκ
  let c := (κ / Real.exp 1) ^ κ
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hκ (Real.exp_pos 1)) κ
  let G : ℝ → ℝ := fun t ↦ c⁻¹ * (t ^ κ * Real.exp (-t))
  let G' : ℝ → ℝ := fun t ↦ (κ / t - 1) * G t
  have hG_cont : ContinuousOn G (Icc 0 b) :=
    continuousOn_const.mul
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hκ.le).mul continuousOn_id.neg.rexp)
  have hG_eq : ∀ t > 0, G t = Real.exp (κ * Real.log t - t - (κ * Real.log κ - κ)) := fun t ht0 ↦ by
    dsimp only [G]
    rw [show c⁻¹ = Real.exp (-(κ * Real.log κ - κ)) from stdGamma_inv_eq hκ,
      Real.rpow_def_of_pos ht0, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hG_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt G (G' t) t := fun t ht ↦ by
    have d1 := Real.hasDerivAt_rpow_const (p := κ) (Or.inl ht.1.ne')
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine ((d1.mul d2).const_mul c⁻¹).congr_deriv ?_
    have hpow : t ^ (κ - 1) = t ^ κ / t := by rw [Real.rpow_sub ht.1, Real.rpow_one]
    dsimp only [G', G]; rw [hpow]; field_simp; ring
  have hslope_ge : ∀ t ∈ Ioc 0 b, Δ ≤ κ / t - 1 := fun t ht ↦ by
    have h1 : (1 - Δ)⁻¹ ≤ κ / t := by
      rw [show (1 - Δ)⁻¹ = κ / ((1 - Δ) * κ) by field_simp]
      exact (div_le_div_iff_of_pos_left hκ hb ht.1).mpr ht.2
    have h2 : 1 + Δ ≤ (1 - Δ)⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hG'_nonneg : ∀ t ∈ Ioo 0 b, 0 ≤ G' t := fun t ht ↦
    mul_nonneg (by linarith [hslope_ge t ⟨ht.1, ht.2.le⟩]) (mul_nonneg (inv_nonneg.mpr hc_pos.le)
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le))
  have hint_G' : IntervalIntegrable G' volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hG_cont hG_deriv hG'_nonneg)
  have hI_G' : ∫ t in (0 : ℝ)..b, G' t = G b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hG_cont hG_deriv hint_G']
    simp [G, Real.zero_rpow hκ.ne']
  have hG_le : ∀ t ∈ Icc 0 b, G t ≤ (1 / Δ) * G' t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [G, G', Real.zero_rpow hκ.ne']
    · have hGnn : 0 ≤ G t := mul_nonneg (inv_nonneg.mpr hc_pos.le)
        (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
      calc G t = 1 * G t := (one_mul _).symm
        _ ≤ ((1 / Δ) * (κ / t - 1)) * G t := by
            gcongr; exact (show 1 ≤ (1 / Δ) * Δ by field_simp; rfl).trans
              (mul_le_mul_of_nonneg_left (hslope_ge t ⟨ht0, ht.2⟩) (by positivity))
        _ = (1 / Δ) * G' t := by dsimp only [G']; ring
  have hbound_G : ∫ t in (0 : ℝ)..b, G t ≤ (1 / Δ) * G b := by
    calc ∫ t in (0 : ℝ)..b, G t ≤ ∫ t in (0 : ℝ)..b, (1 / Δ) * G' t :=
          intervalIntegral.integral_mono_on hb.le (hG_cont.intervalIntegrable_of_Icc hb.le)
            (hint_G'.const_mul (1 / Δ)) hG_le
      _ = (1 / Δ) * G b := by rw [intervalIntegral.integral_const_mul, hI_G']
  have hGb_le : G b ≤ Real.exp (-Δ ^ 2 * κ / 2) := by
    rw [hG_eq b hb]
    have harg : κ * Real.log b - b - (κ * Real.log κ - κ) = κ * (Real.log (1 - Δ) + Δ) := by
      dsimp only [b]; rw [Real.log_mul (by linarith) hκ.ne']; ring
    rw [harg]; exact Real.exp_le_exp.mpr (by nlinarith [log_one_sub_add_le hΔ0.le hΔ1])
  have hscaled : ∫ t in (0 : ℝ)..b, t ^ κ * Real.exp (-t) = c * ∫ t in (0 : ℝ)..b, G t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with t; dsimp only [G]; rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  rw [hscaled]
  calc c * ∫ t in (0 : ℝ)..b, G t
      ≤ c * ((1 / Δ) * G b) := mul_le_mul_of_nonneg_left hbound_G hc_pos.le
    _ ≤ c * ((1 / Δ) * Real.exp (-Δ ^ 2 * κ / 2)) := by gcongr
    _ = (1 / Δ) * (κ / Real.exp 1) ^ κ * Real.exp (-Δ ^ 2 * κ / 2) := by ring

/-- Boundary-term comparison in `lem:incomplete` for `Y ≥ (1 + Δ) * κ`. -/
theorem exp_neg_le_mul_rpow_exp {Δ Y κ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hκ : 1 / 2 ≤ κ) (hY : (1 + Δ) * κ ≤ Y) :
    Real.exp (-Y) ≤
      10 * (κ / Y) * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-Δ ^ 2 * κ / 4) := by
  have hκ0 : 0 < κ := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (mul_pos (by linarith) hκ0) hY
  let u := Y / κ; have hu : 1 + Δ ≤ u := (le_div_iff₀ hκ0).mpr hY
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hRHS_eq :
      10 * (κ / Y) * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-Δ ^ 2 * κ / 4) =
        Real.exp (Real.log 10 - Real.log u - κ * (1 + Real.log u) - Δ ^ 2 * κ / 4) := by
    have hlog1 : Real.log (κ / Y) = -Real.log u := by
      rw [show κ / Y = u⁻¹ by dsimp only [u]; field_simp, Real.log_inv]
    have hlog2 : Real.log (κ / (Real.exp 1 * Y)) = -(1 + Real.log u) := by
      rw [show κ / (Real.exp 1 * Y) = (Real.exp 1 * u)⁻¹ by dsimp only [u]; field_simp,
        Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hu0.ne', Real.log_exp]
    rw [Real.rpow_def_of_pos (div_pos hκ0 (mul_pos (Real.exp_pos 1) hY0)),
      ← Real.exp_log (div_pos hκ0 hY0), hlog1, hlog2]
    nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 10)]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hRHS_eq, show -Y = -(κ * u) by dsimp only [u]; field_simp, Real.exp_le_exp]
  suffices hmain : Real.log u + κ * (Real.log u + 1 - u) + Δ ^ 2 * κ / 4 ≤ Real.log 10 by linarith
  let ψ : ℝ → ℝ := fun t ↦ Real.log t + κ * (Real.log t + 1 - t)
  have hψ_deriv : ∀ t > 0, HasDerivAt ψ ((1 + κ - κ * t) / t) t := fun t ht0 ↦ by
    have d := (hasDerivAt_log ht0.ne').add
      ((((hasDerivAt_log ht0.ne').add_const 1).sub (hasDerivAt_id t)).const_mul κ)
    exact d.congr_deriv (by field_simp; ring)
  by_cases hκΔ : 1 ≤ κ * Δ
  · have hanti : AntitoneOn ψ (Ici (1 + Δ)) := by
      refine antitoneOn_of_hasDerivAt (convex_Ici (1 + Δ)) (fun t ↦ (1 + κ - κ * t) / t) ?_ ?_ ?_
      · exact (continuousOn_log.mono fun t ht ↦ (by linarith [mem_Ici.mp ht] : 0 < t).ne').add
          (continuousOn_const.mul (((continuousOn_log.mono fun t ht ↦
            (by linarith [mem_Ici.mp ht] : 0 < t).ne').add continuousOn_const).sub
            continuousOn_id))
      · exact fun t ht ↦ by rw [interior_Ici] at ht; exact hψ_deriv t (by linarith [mem_Ioi.mp ht])
      · rw [interior_Ici]; intro t ht
        have htk : (1 + Δ) * κ ≤ t * κ := mul_le_mul_of_nonneg_right (le_of_lt ht) hκ0.le
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith [mem_Ioi.mp ht])
    have hψ_le := hanti self_mem_Ici hu hu
    have hlog := log_one_add_sub_le hΔ0.le hΔ1.le
    have hlog2 := Real.log_le_log (by linarith) (by linarith : 1 + Δ ≤ 2)
    have hlog2_10 := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 10)
    dsimp only [ψ] at hψ_le; nlinarith
  · push Not at hκΔ; let u₀ : ℝ := 1 + 1 / κ; have hu₀_pos : 0 < u₀ := by positivity
    have hcont0 : ContinuousOn ψ (Ioc 0 u₀) :=
      (continuousOn_log.mono fun _ ht ↦ (mem_Ioc.mp ht).1.ne').add
        (continuousOn_const.mul (((continuousOn_log.mono fun _ ht ↦ (mem_Ioc.mp ht).1.ne').add
          continuousOn_const).sub continuousOn_id))
    have hcont1 : ContinuousOn ψ (Ici u₀) :=
      (continuousOn_log.mono fun _ ht ↦ (hu₀_pos.trans_le (mem_Ici.mp ht)).ne').add
        (continuousOn_const.mul (((continuousOn_log.mono fun _ ht ↦
          (hu₀_pos.trans_le (mem_Ici.mp ht)).ne').add continuousOn_const).sub continuousOn_id))
    have hmono : MonotoneOn ψ (Ioc 0 u₀) := by
      refine monotoneOn_of_hasDerivAt (convex_Ioc 0 u₀) (fun t ↦ (1 + κ - κ * t) / t) hcont0
        (fun t ht ↦ by rw [interior_Ioc] at ht; exact hψ_deriv t ht.1) fun t ht ↦ ?_
      rw [interior_Ioc] at ht
      have htk : κ * t ≤ 1 + κ := (mul_le_mul_of_nonneg_left ht.2.le hκ0.le).trans_eq
        (by dsimp only [u₀]; field_simp; ring)
      exact div_nonneg (by linarith) ht.1.le
    have hanti : AntitoneOn ψ (Ici u₀) := by
      refine antitoneOn_of_hasDerivAt (convex_Ici u₀) (fun t ↦ (1 + κ - κ * t) / t) hcont1
        (fun t ht ↦ by rw [interior_Ici] at ht; exact hψ_deriv t (hu₀_pos.trans ht)) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have htk : 1 + κ ≤ κ * t := (by dsimp only [u₀]; field_simp; ring :
        1 + κ = κ * u₀).trans_le (mul_le_mul_of_nonneg_left (le_of_lt ht) hκ0.le)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hu₀_pos.trans ht).le
    have hψ_le_u₀ : ψ u ≤ ψ u₀ := by
      rcases le_total u u₀ with hu_le | hu_ge
      · exact hmono ⟨hu0, hu_le⟩ ⟨hu₀_pos, le_rfl⟩ hu_le
      · exact hanti le_rfl hu_ge hu_ge
    have hψ_u₀_le : ψ u₀ ≤ 2 := by
      have hlog_u₀ : Real.log u₀ ≤ 1 / κ := by simpa [u₀] using Real.log_le_sub_one_of_pos hu₀_pos
      have h1k : 1 / κ ≤ 2 := (div_le_iff₀ hκ0).mpr (by linarith)
      dsimp only [ψ, u₀] at hlog_u₀ ⊢; nlinarith
    have hrem : Δ ^ 2 * κ / 4 ≤ 1 / 4 := by
      rw [show Δ ^ 2 * κ = Δ * (κ * Δ) by ring]; nlinarith
    have hlog10 : (9 / 4 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hexp1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
      have hexp_q : Real.exp (1 / 4 : ℝ) < 13 / 10 := by
        rw [← pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 4 ≠ 0),
          ← Real.exp_nat_mul]; norm_num; exact hexp1.trans (by norm_num)
      rw [show (9 / 4 : ℝ) = 1 + 1 + 1 / 4 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 4 : ℝ)]
    linarith

private lemma upper_tail_incompleteGammaSum_le {Δ Y κ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hY : 0 < Y) (hκ : 1 / 2 ≤ κ) :
    Summable (fun m : ℕ ↦
        if (1 + Δ) * (κ / Y) < (m : ℝ) then (m : ℝ) ^ κ * Real.exp (-Y * m) else 0) ∧
      ∑' m : ℕ, (if (1 + Δ) * (κ / Y) < (m : ℝ) then (m : ℝ) ^ κ * Real.exp (-Y * m) else 0) ≤
        12 * (1 / Δ + κ) / Y * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-(Δ ^ 2 / 4) * κ) := by
  have hκ0 : 0 < κ := by linarith
  let f : ℝ → ℝ := fun t ↦ t ^ κ * Real.exp (-Y * t)
  let a : ℝ := (1 + Δ) * (κ / Y); have ha : 0 < a := mul_pos (by linarith) (div_pos hκ0 hY)
  let c₀ : ℝ := (κ / (Real.exp 1 * Y)) ^ κ
  have hc₀_nn : 0 ≤ c₀ := Real.rpow_nonneg (by positivity) _
  let E : ℝ :=
    if Y ≤ (1 + Δ) * κ then ((1 + Δ) * (κ / Y)) ^ κ * Real.exp (-(1 + Δ) * κ) else Real.exp (-Y)
  have hE_le : E ≤ 10 * (κ / Y) * c₀ * Real.exp (-Δ ^ 2 * κ / 4) := by
    by_cases hle : Y ≤ (1 + Δ) * κ
    · simp only [E, hle, ↓reduceIte]
      have hEq : ((1 + Δ) * (κ / Y)) ^ κ * Real.exp (-(1 + Δ) * κ) =
          c₀ * Real.exp (κ * (Real.log (1 + Δ) - Δ)) := by
        rw [show -(1 + Δ) * κ = -((1 + Δ) * κ) by ring]
        simpa [c₀, show Real.log (1 + Δ) - ((1 + Δ) - 1) = Real.log (1 + Δ) - Δ by ring] using
          rpow_mul_exp_neg_eq_scaled hY hκ0 (by linarith : 0 < 1 + Δ)
      rw [hEq]
      have h1 : Real.exp (κ * (Real.log (1 + Δ) - Δ)) ≤ Real.exp (-Δ ^ 2 * κ / 4) :=
        Real.exp_le_exp.mpr (by nlinarith [log_one_add_sub_le hΔ0.le hΔ1.le])
      have h2 : 1 ≤ 10 * (κ / Y) := by
        have hle_div : 1 ≤ (1 + Δ) * (κ / Y) := by rw [mul_div_assoc', one_le_div hY]; exact hle
        linarith [hle_div.trans (by nlinarith [div_pos hκ0 hY] : (1 + Δ) * (κ / Y) ≤ 2 * (κ / Y))]
      calc c₀ * Real.exp (κ * (Real.log (1 + Δ) - Δ))
          ≤ 1 * c₀ * Real.exp (-Δ ^ 2 * κ / 4) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left h1 hc₀_nn
        _ ≤ 10 * (κ / Y) * c₀ * Real.exp (-Δ ^ 2 * κ / 4) := by gcongr
    · simp only [E, hle, ↓reduceIte]; exact exp_neg_le_mul_rpow_exp hΔ0 hΔ1 hκ (le_of_not_ge hle)
  have hint_sc : IntegrableOn f (Ioi a) ∧
      ∫ t in Ioi a, f t ≤ (2 / (Δ * Y)) * c₀ * Real.exp (-Δ ^ 2 * κ / 4) := by
    have htail := integral_Ioi_rpow_mul_exp_neg_le hΔ0 hΔ1 hκ0
    have ha_eq : (1 + Δ) * κ = Y * a := by dsimp only [a]; field_simp
    have hI_eq : ∫ u in Ioi ((1 + Δ) * κ), u ^ κ * Real.exp (-u) =
        Y ^ (κ + 1) * ∫ t in Ioi a, f t := by
      rw [ha_eq, ← integral_comp_mul_left_Ioi' (fun u : ℝ ↦ u ^ κ * Real.exp (-u)) a hY,
        smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [f]
      rw [Real.rpow_add hY, Real.rpow_one, Real.mul_rpow hY.le (ha.trans ht).le, neg_mul]; ring
    have hint_f : IntegrableOn f (Ioi a) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ (Y * t) ^ κ * Real.exp (-(Y * t))) (Ioi a) := by
        rw [integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u ^ κ * Real.exp (-u)) a hY, ← ha_eq]
        exact htail.1
      refine IntegrableOn.congr_fun (h1.const_mul (Y ^ κ)⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
      dsimp only [f]; rw [Real.mul_rpow hY.le (ha.trans ht).le]; field_simp
    refine ⟨hint_f, le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hY (κ + 1))⟩
    rw [← hI_eq]
    calc ∫ u in Ioi ((1 + Δ) * κ), u ^ κ * Real.exp (-u)
        ≤ (2 / Δ) * (κ / Real.exp 1) ^ κ * Real.exp (-Δ ^ 2 * κ / 4) := htail.2
      _ = Y ^ (κ + 1) * ((2 / (Δ * Y)) * c₀ * Real.exp (-Δ ^ 2 * κ / 4)) := by
          rw [← rpow_div_rpow_succ hY hκ0]; dsimp only [c₀]; ring
  let m₀ : ℕ := ⌊a⌋₊ + 1; have hm₀_pos : 1 ≤ m₀ := Nat.le_add_left 1 _
  have hm₀_gt : a < (m₀ : ℝ) := by simpa [m₀] using Nat.lt_floor_add_one a
  have hmem_iff : ∀ m : ℕ, a < (m : ℝ) ↔ m₀ ≤ m := fun m ↦ by
    rw [← Nat.floor_lt (by positivity : 0 ≤ a)]; exact_mod_cast Nat.succ_le_iff
  let u : ℕ → ℝ := fun m ↦ if a < (m : ℝ) then f m else 0
  have hu_nn : ∀ m, 0 ≤ u m := fun m ↦ by dsimp only [u]; split_ifs <;> positivity
  have hfm₀_le_E : f (m₀ : ℝ) ≤ E := by
    have hanti := antitoneOn_rpow_mul_exp_neg_mul hY hκ0
    by_cases hle : Y ≤ (1 + Δ) * κ
    · simp only [E, hle, ↓reduceIte]
      have ha_ge : κ / Y ≤ a := le_mul_of_one_le_left (div_nonneg hκ0.le hY.le) (by linarith)
      have hfa : f a = ((1 + Δ) * (κ / Y)) ^ κ * Real.exp (-(1 + Δ) * κ) := by
        dsimp only [f, a]; congr 2; field_simp
      exact (hanti ha_ge (ha_ge.trans hm₀_gt.le) hm₀_gt.le).trans_eq hfa
    · simp only [E, hle, ↓reduceIte]
      have ha_le : a ≤ 1 := by
        dsimp only [a]; rw [mul_div_assoc', div_le_one hY]; exact le_of_not_ge hle
      have hkY_le_one : κ / Y ≤ 1 :=
        (le_mul_of_one_le_left (div_nonneg hκ0.le hY.le) (by linarith)).trans ha_le
      simpa [f] using hanti hkY_le_one (hkY_le_one.trans (by exact_mod_cast hm₀_pos))
        (by exact_mod_cast hm₀_pos)
  let B : ℝ := E + ∫ t in Ioi a, f t
  have hrange_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, u m ≤ B := by
    intro N; by_cases hN : N ≤ m₀
    · have hsum0 : ∑ m ∈ Finset.range N, u m = 0 := Finset.sum_eq_zero fun m hm ↦ by
        simp only [u, hmem_iff, not_le.mpr ((Finset.mem_range.mp hm).trans_le hN), ↓reduceIte]
      rw [hsum0]
      have hE_nn : 0 ≤ E := by dsimp only [E]; split_ifs <;> positivity
      exact add_nonneg hE_nn (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (ha.le.trans ht.le) _) (Real.exp_pos _).le)
    · push Not at hN
      have hsum_Ico : ∑ m ∈ Finset.range N, u m = ∑ m ∈ Finset.Ico m₀ N, f m := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext m; simp [hmem_iff]; tauto) fun _ _ ↦ rfl
      rw [hsum_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
      have htail_sum : ∑ m ∈ Finset.Ico (m₀ + 1) N, f m ≤ ∫ t in Ioi a, f t := by
        have hshift : ∑ m ∈ Finset.Ico (m₀ + 1) N, f m =
            ∑ k ∈ Finset.Ico m₀ (N - 1), f ((k + 1 : ℕ) : ℝ) := by
          have := Finset.sum_Ico_add (fun k : ℕ ↦ f (k : ℝ)) m₀ (N - 1) 1
          rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at this; simpa [add_comm] using this.symm
        rw [hshift]
        have hanti := antitoneOn_rpow_mul_exp_neg_mul hY hκ0
        have ha_ge : κ / Y ≤ a := le_mul_of_one_le_left (div_nonneg hκ0.le hY.le) (by linarith)
        have hcont : ContinuousOn f (Ici 0) := continuousOn_rpow_mul_exp_neg_mul hκ0.le
        have hterm_le : ∀ k ∈ Finset.Ico m₀ (N - 1),
            f ((k + 1 : ℕ) : ℝ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := fun k hk ↦ by
          have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          have hk_ge : κ / Y ≤ (k : ℝ) :=
            ha_ge.trans (hm₀_gt.le.trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1))
          calc f ((k + 1 : ℕ) : ℝ) = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f ((k + 1 : ℕ) : ℝ) := by
                simp [Nat.cast_add, Nat.cast_one]
            _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t :=
                intervalIntegral.integral_mono_on hk_le intervalIntegrable_const
                  ((hcont.mono (Icc_subset_Ici_self.trans
                    (Ici_subset_Ici.mpr (Nat.cast_nonneg k)))).intervalIntegrable_of_Icc hk_le)
                  fun t ht ↦ hanti (hk_ge.trans ht.1) (hk_ge.trans hk_le) ht.2
        have hint_adj : ∀ k ∈ Set.Ico m₀ (N - 1),
            IntervalIntegrable f volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k _ ↦
          (hcont.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr (Nat.cast_nonneg k)))).intervalIntegrable_of_Icc
              (by exact_mod_cast Nat.le_succ k)
        calc ∑ k ∈ Finset.Ico m₀ (N - 1), f ((k + 1 : ℕ) : ℝ)
            ≤ ∑ k ∈ Finset.Ico m₀ (N - 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t :=
              Finset.sum_le_sum hterm_le
          _ = ∫ t in (m₀ : ℝ)..((N - 1 : ℕ) : ℝ), f t :=
              intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ ↦ (k : ℝ))
                (Nat.le_sub_one_of_lt hN) hint_adj
          _ ≤ ∫ t in Ioi a, f t := by
              rw [intervalIntegral.integral_of_le (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hN))]
              exact setIntegral_mono_set hint_sc.1 (ae_restrict_of_forall_mem measurableSet_Ioi
                fun t ht ↦ mul_nonneg (Real.rpow_nonneg (ha.le.trans ht.le) _)
                  (Real.exp_pos _).le)
                (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hm₀_gt.le)).eventuallySubset
      exact add_le_add hfm₀_le_E htail_sum
  have hB_le : B ≤ 12 * (1 / Δ + κ) / Y * c₀ * Real.exp (-(Δ ^ 2 / 4) * κ) := by
    have h1 : B ≤ (10 * (κ / Y) + 2 / (Δ * Y)) * c₀ * Real.exp (-(Δ ^ 2 / 4) * κ) := by
      dsimp only [B]; rw [show -(Δ ^ 2 / 4) * κ = -Δ ^ 2 * κ / 4 by ring]
      linarith [hE_le, hint_sc.2]
    have h2 : 10 * (κ / Y) + 2 / (Δ * Y) ≤ 12 * (1 / Δ + κ) / Y := by
      rw [show 10 * (κ / Y) + 2 / (Δ * Y) = (2 * (1 / Δ) + 10 * κ) / Y by ring]
      gcongr; linarith [show (0 : ℝ) < 1 / Δ by positivity]
    exact h1.trans (by gcongr)
  exact ⟨summable_of_sum_range_le hu_nn hrange_le,
    (Real.tsum_le_of_sum_range_le hu_nn hrange_le).trans hB_le⟩

private lemma lower_tail_incompleteGammaSum_le {Δ Y κ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hY : 0 < Y) (hκ : 1 / 2 ≤ κ) :
    Summable (fun m : ℕ ↦
        if (m : ℝ) < (1 - Δ) * (κ / Y) then (m : ℝ) ^ κ * Real.exp (-Y * m) else 0) ∧
      ∑' m : ℕ, (if (m : ℝ) < (1 - Δ) * (κ / Y) then (m : ℝ) ^ κ * Real.exp (-Y * m) else 0) ≤
        (1 / Δ + κ) / Y * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-(Δ ^ 2 / 4) * κ) := by
  have hκ0 : 0 < κ := by linarith
  let f : ℝ → ℝ := fun t ↦ t ^ κ * Real.exp (-Y * t)
  let b : ℝ := (1 - Δ) * (κ / Y); have hb0 : 0 < b := mul_pos (by linarith) (div_pos hκ0 hY)
  let c₀ : ℝ := (κ / (Real.exp 1 * Y)) ^ κ
  have hc₀_nn : 0 ≤ c₀ := Real.rpow_nonneg (by positivity) _
  let u : ℕ → ℝ := fun m ↦ if (m : ℝ) < b then f m else 0
  let M : Finset ℕ := (Finset.range (⌈b⌉₊ + 1)).filter fun m ↦ 1 ≤ m ∧ (m : ℝ) < b
  have hsupp : ∀ m : ℕ, m ∉ M → u m = 0 := fun m hm ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simp [u, f, Real.zero_rpow hκ0.ne']
    · by_cases hmb : (m : ℝ) < b
      · exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Nat.lt_ceil.mpr hmb)), Nat.one_le_iff_ne_zero.mpr hm0, hmb⟩))
      · simp [u, hmb]
  have htsum_eq : ∑' m : ℕ, u m = ∑ m ∈ M, f m := by
    rw [tsum_eq_sum hsupp]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [u, (Finset.mem_filter.mp hm).2.2]
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [htsum_eq]
  by_cases hM : M.Nonempty
  · let mMax := M.max' hM; have hmMax_mem := M.max'_mem hM
    have hmMax_pos : 1 ≤ mMax := (Finset.mem_filter.mp hmMax_mem).2.1
    have hmMax_lt : (mMax : ℝ) < b := (Finset.mem_filter.mp hmMax_mem).2.2
    have hκY_gt1 : 1 < κ / Y :=
      ((by exact_mod_cast hmMax_pos : (1 : ℝ) ≤ mMax).trans_lt hmMax_lt).trans
        (by nlinarith [div_pos hκ0 hY])
    have hM_split : M = insert mMax (Finset.Ico 1 mMax) := by
      ext m; simp only [M, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      constructor
      · rintro ⟨_, hm1, hm2⟩
        have hle := M.le_max' m (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_ceil.mpr hm2)), hm1, hm2⟩)
        exact eq_or_lt_of_le hle |>.imp (fun h ↦ h) (fun h ↦ ⟨hm1, h⟩)
      · rintro (rfl | ⟨hm1, hm2⟩)
        · exact ⟨Nat.lt_succ_of_lt (Nat.lt_ceil.mpr hmMax_lt), hmMax_pos, hmMax_lt⟩
        · have hmb : (m : ℝ) < b := (Nat.cast_le.mpr hm2.le : (m : ℝ) ≤ mMax).trans_lt hmMax_lt
          exact ⟨Nat.lt_succ_of_lt (Nat.lt_ceil.mpr hmb), hm1, hmb⟩
    rw [hM_split, Finset.sum_insert (by simp)]
    have hmono := monotoneOn_rpow_mul_exp_neg_mul hY hκ0
    have hb_le_kY : b ≤ κ / Y := mul_le_of_le_one_left (div_nonneg hκ0.le hY.le) (by linarith)
    have hmax_le : f mMax ≤ f b :=
      hmono ⟨Nat.cast_nonneg _, hmMax_lt.le.trans hb_le_kY⟩ ⟨hb0.le, hb_le_kY⟩ hmMax_lt.le
    have hcont : ContinuousOn f (Ici 0) := continuousOn_rpow_mul_exp_neg_mul hκ0.le
    have hint_f : IntervalIntegrable f volume 0 b :=
      (hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb0.le
    have hIco_le : ∑ m ∈ Finset.Ico 1 mMax, f m ≤ ∫ t in (0 : ℝ)..b, f t := by
      have hterm_le : ∀ m ∈ Finset.Ico 1 mMax,
          f m ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t := fun m hm ↦ by
        have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hm1_le_b : ((m + 1 : ℕ) : ℝ) ≤ b :=
          (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ico.mp hm).2 :
            ((m + 1 : ℕ) : ℝ) ≤ mMax).trans hmMax_lt.le
        calc f m = ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), f m := by simp [Nat.cast_add, Nat.cast_one]
          _ ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t :=
              intervalIntegral.integral_mono_on hm_le intervalIntegrable_const
                ((hcont.mono (Icc_subset_Ici_self.trans
                  (Ici_subset_Ici.mpr (Nat.cast_nonneg m)))).intervalIntegrable_of_Icc hm_le)
                fun t ht ↦ hmono ⟨Nat.cast_nonneg _, (hm_le.trans hm1_le_b).trans hb_le_kY⟩
                  ⟨(Nat.cast_nonneg _).trans ht.1, ht.2.trans (hm1_le_b.trans hb_le_kY)⟩ ht.1
      have hint_adj : ∀ k ∈ Set.Ico 1 mMax,
          IntervalIntegrable f volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k _ ↦
        (hcont.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr (Nat.cast_nonneg k)))).intervalIntegrable_of_Icc
            (by exact_mod_cast Nat.le_succ k)
      calc ∑ m ∈ Finset.Ico 1 mMax, f m
          ≤ ∑ m ∈ Finset.Ico 1 mMax, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t :=
            Finset.sum_le_sum hterm_le
        _ = ∫ t in (1 : ℝ)..(mMax : ℝ), f t := by
            simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
              (a := fun k : ℕ ↦ (k : ℝ)) hmMax_pos hint_adj
        _ ≤ ∫ t in (0 : ℝ)..b, f t :=
            intervalIntegral.integral_mono_interval zero_le_one (by exact_mod_cast hmMax_pos)
              hmMax_lt.le (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
                mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le) hint_f
    have hfb_eq : f b = c₀ * Real.exp (κ * (Real.log (1 - Δ) + Δ)) := by
      have harg : -Y * b = -((1 - Δ) * κ) := by dsimp only [b]; field_simp
      dsimp only [f]; rw [harg]
      simpa [c₀, show Real.log (1 - Δ) - ((1 - Δ) - 1) = Real.log (1 - Δ) + Δ by ring] using
        rpow_mul_exp_neg_eq_scaled hY hκ0 (by linarith : 0 < 1 - Δ)
    have hInt_eq : ∫ t in (0 : ℝ)..b, f t ≤ (1 / (Δ * Y)) * c₀ * Real.exp (-Δ ^ 2 * κ / 2) := by
      have hlow := intervalIntegral_rpow_mul_exp_neg_le hΔ0 hΔ1 hκ0
      have hb_eq : (1 - Δ) * κ = Y * b := by dsimp only [b]; field_simp
      have hI_eq : ∫ u in (0 : ℝ)..((1 - Δ) * κ), u ^ κ * Real.exp (-u) =
          Y ^ (κ + 1) * ∫ t in (0 : ℝ)..b, f t := by
        have hcomp : ∫ u in (0 : ℝ)..(Y * b), u ^ κ * Real.exp (-u) =
            Y * ∫ t in (0 : ℝ)..b, (Y * t) ^ κ * Real.exp (-(Y * t)) := by
          conv_lhs => rw [← mul_zero Y]
          rw [← intervalIntegral.smul_integral_comp_mul_left
            (fun u : ℝ ↦ u ^ κ * Real.exp (-u)) Y, smul_eq_mul]
        rw [hb_eq, hcomp, ← intervalIntegral.integral_const_mul Y,
          ← intervalIntegral.integral_const_mul (Y ^ (κ + 1))]
        refine intervalIntegral.integral_congr (E := ℝ) fun t ht ↦ ?_
        rw [uIcc_of_le hb0.le] at ht; dsimp only [f]
        rw [Real.rpow_add hY, Real.rpow_one, Real.mul_rpow hY.le ht.1, neg_mul]; ring
      refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hY (κ + 1))
      rw [← hI_eq]
      calc ∫ u in (0 : ℝ)..((1 - Δ) * κ), u ^ κ * Real.exp (-u)
          ≤ (1 / Δ) * (κ / Real.exp 1) ^ κ * Real.exp (-Δ ^ 2 * κ / 2) := hlow
        _ = Y ^ (κ + 1) * ((1 / (Δ * Y)) * c₀ * Real.exp (-Δ ^ 2 * κ / 2)) := by
            rw [← rpow_div_rpow_succ hY hκ0]; dsimp only [c₀]; ring
    have hexp_le : Real.exp (κ * (Real.log (1 - Δ) + Δ)) ≤ Real.exp (-Δ ^ 2 * κ / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [log_one_sub_add_le hΔ0.le hΔ1])
    have hexp24 : Real.exp (-Δ ^ 2 * κ / 2) ≤ Real.exp (-(Δ ^ 2 / 4) * κ) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg Δ])
    calc f mMax + ∑ m ∈ Finset.Ico 1 mMax, f m
        ≤ f b + ∫ t in (0 : ℝ)..b, f t := add_le_add hmax_le hIco_le
      _ ≤ c₀ * Real.exp (-Δ ^ 2 * κ / 2) + (1 / (Δ * Y)) * c₀ * Real.exp (-Δ ^ 2 * κ / 2) := by
          gcongr; rw [hfb_eq]; exact mul_le_mul_of_nonneg_left hexp_le hc₀_nn
      _ = (1 / (Δ * Y) + 1) * c₀ * Real.exp (-Δ ^ 2 * κ / 2) := by ring
      _ ≤ ((1 / Δ + κ) / Y) * c₀ * Real.exp (-(Δ ^ 2 / 4) * κ) := by
          have h1 : 1 / (Δ * Y) + 1 ≤ (1 / Δ + κ) / Y := by
            rw [show (1 / Δ + κ) / Y = 1 / (Δ * Y) + κ / Y by ring]; linarith
          gcongr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hM, Finset.sum_empty]; positivity

/-- Incomplete Gamma sum tail bound: for `0 < Δ < 1`, `0 < Y`, and `1 / 2 ≤ κ`, the tail series
over `|m - κ / Y| > Δ * (κ / Y)` is summable and bounded by
`32 * (1 / Δ + κ) / Y * (κ / (exp 1 * Y)) ^ κ * exp (-(Δ ^ 2 / 4) * κ)`. -/
theorem incompleteGammaSum_le {Δ Y κ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hY : 0 < Y) (hκ : 1 / 2 ≤ κ) :
    Summable (fun m : ℕ ↦
        if |(m : ℝ) - κ / Y| > Δ * (κ / Y) then (m : ℝ) ^ κ * Real.exp (-Y * m) else 0) ∧
      ∑' m : ℕ, (if |(m : ℝ) - κ / Y| > Δ * (κ / Y) then
          (m : ℝ) ^ κ * Real.exp (-Y * m) else 0) ≤
        32 * (1 / Δ + κ) / Y * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-(Δ ^ 2 / 4) * κ) := by
  have hκ0 : 0 < κ := by linarith
  have hhi := upper_tail_incompleteGammaSum_le hΔ0 hΔ1 hY hκ
  have hlo := lower_tail_incompleteGammaSum_le hΔ0 hΔ1 hY hκ
  let u_hi : ℕ → ℝ := fun m ↦
    if (1 + Δ) * (κ / Y) < (m : ℝ) then (m : ℝ) ^ κ * Real.exp (-Y * m) else 0
  let u_lo : ℕ → ℝ := fun m ↦
    if (m : ℝ) < (1 - Δ) * (κ / Y) then (m : ℝ) ^ κ * Real.exp (-Y * m) else 0
  have hu_eq : (fun m : ℕ ↦
      if |(m : ℝ) - κ / Y| > Δ * (κ / Y) then (m : ℝ) ^ κ * Real.exp (-Y * m) else 0) =
      u_hi + u_lo := by
    ext m; dsimp only [Pi.add_apply, u_hi, u_lo]
    have hdisj : ¬((1 + Δ) * (κ / Y) < (m : ℝ) ∧ (m : ℝ) < (1 - Δ) * (κ / Y)) := by
      rintro ⟨h1, h2⟩; have : 0 < Δ * (κ / Y) := mul_pos hΔ0 (div_pos hκ0 hY); linarith
    have hiff : |(m : ℝ) - κ / Y| > Δ * (κ / Y) ↔
        (1 + Δ) * (κ / Y) < (m : ℝ) ∨ (m : ℝ) < (1 - Δ) * (κ / Y) := by
      rw [gt_iff_lt, lt_abs]
      exact ⟨fun h ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith),
        fun h ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩
    by_cases h1 : (1 + Δ) * (κ / Y) < (m : ℝ) <;> by_cases h2 : (m : ℝ) < (1 - Δ) * (κ / Y)
    · exact False.elim (hdisj ⟨h1, h2⟩)
    · simp [hiff.mpr (Or.inl h1), h1, h2]
    · simp [hiff.mpr (Or.inr h2), h1, h2]
    · simp [mt hiff.mp (by tauto), h1, h2]
  rw [hu_eq]
  refine ⟨hhi.1.add hlo.1, ?_⟩
  have hadd : ∑' m : ℕ, (u_hi + u_lo) m = ∑' m : ℕ, u_hi m + ∑' m : ℕ, u_lo m :=
    hhi.1.tsum_add hlo.1
  rw [hadd]
  let C := (1 / Δ + κ) / Y * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-(Δ ^ 2 / 4) * κ)
  have hC : 0 ≤ C := by positivity
  have hhi' : ∑' m : ℕ, u_hi m ≤ 12 * C := by convert hhi.2 using 1; dsimp only [C]; ring
  calc ∑' m : ℕ, u_hi m + ∑' m : ℕ, u_lo m ≤ 12 * C + C := add_le_add hhi' hlo.2
    _ = 13 * C := by ring
    _ ≤ 32 * C := by gcongr; norm_num
    _ = 32 * (1 / Δ + κ) / Y * (κ / (Real.exp 1 * Y)) ^ κ * Real.exp (-(Δ ^ 2 / 4) * κ) := by
        dsimp only [C]; ring

end IncompleteGammaSum

/-! ### Part 2: Laplace-Fourier Gamma Integral and Poisson Summation (`eq:poisson`) -/

section PoissonGamma

open scoped FourierTransform

private lemma integrableOn_Ioi_pow_mul_exp_neg_complex (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (-z * t)) (Ioi 0) := by
  refine ⟨(Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [← hasFiniteIntegral_norm_iff]
  have hr : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-z.re * t)) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-z.re * t)) (Ioc 0 1) := by
      rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-z.re * t)) (Ioi 1) := by
      refine integrable_of_isBigO_exp_neg (a := 1) (b := z.re / 2) (by linarith)
        (Continuous.continuousOn (by fun_prop)) (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      have htend : Tendsto (fun t : ℝ ↦ t ^ (n : ℝ) * Real.exp (-(z.re / 2) * t)) atTop (𝓝 0) :=
        _root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (z.re / 2) (by linarith)
      filter_upwards [eventually_ge_atTop (0 : ℝ), htend.eventually (gt_mem_nhds zero_lt_one)] with
        t ht0 hlt
      rw [Real.rpow_natCast] at hlt
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _) (Real.exp_pos _).le),
        abs_of_pos (Real.exp_pos _)]
      calc t ^ n * Real.exp (-z.re * t)
          = (t ^ n * Real.exp (-(z.re / 2) * t)) * Real.exp (-(z.re / 2) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 1 * Real.exp (-(z.re / 2) * t) :=
            mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
        _ = Real.exp (-(z.re / 2) * t) := one_mul _
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]; exact ⟨h1, h2⟩
  refine hr.2.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
    Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]

/-- Complex Laplace-Gamma integral: for `n : ℕ` and `0 < z.re`,
`∫ t in Ioi 0, (t : ℂ) ^ n * exp (-z * t) = n! / z ^ (n + 1)`. -/
theorem integral_Ioi_pow_mul_exp_neg_complex (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * Complex.exp (-z * t) =
      (Nat.factorial n : ℂ) / z ^ (n + 1) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact hz.false
  induction n with
  | zero =>
    let F : ℝ → ℂ := fun t ↦ -z⁻¹ * Complex.exp (-z * t)
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt F ((t : ℂ) ^ 0 * Complex.exp (-z * t)) t := fun t _ ↦ by
      have hd : HasDerivAt (fun x : ℂ ↦ -z⁻¹ * Complex.exp (-z * x))
          (Complex.exp (-z * (t : ℂ))) (t : ℂ) :=
        (((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp.const_mul (-z⁻¹)).congr_deriv
          (by simp; field_simp)
      simpa [F, mul_comm] using hd.comp_ofReal
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun t : ℝ ↦ ‖-z⁻¹‖ * Real.exp (-z.re * t)) atTop (𝓝 (‖-z⁻¹‖ * 0)) :=
        tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
          ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hz)).mpr tendsto_id))
      rw [mul_zero] at h1
      refine h1.congr fun t ↦ ?_
      dsimp only [F]; rw [norm_mul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_Ioi_pow_mul_exp_neg_complex 0 hz) htend
    simpa [F, zero_sub, neg_neg, Nat.factorial_zero, pow_one, one_div] using hI
  | succ n ih =>
    let F : ℝ → ℂ := fun t ↦ -((t : ℂ) ^ (n + 1) / z) * Complex.exp (-z * t)
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F
        ((t : ℂ) ^ (n + 1) * Complex.exp (-z * t) -
          ((n + 1 : ℂ) / z) * ((t : ℂ) ^ n * Complex.exp (-z * t))) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun x : ℂ ↦ -(x ^ (n + 1) / z))
          (-(((n + 1 : ℂ) * (t : ℂ) ^ n) / z)) (t : ℂ) :=
        (((hasDerivAt_pow (n + 1) (t : ℂ)).div_const z).neg).congr_deriv (by push_cast; ring)
      have hd2 : HasDerivAt (fun x : ℂ ↦ Complex.exp (-z * x))
          (-z * Complex.exp (-z * (t : ℂ))) (t : ℂ) :=
        (((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp).congr_deriv (by simp; ring)
      refine (hd1.mul hd2).comp_ofReal.congr_deriv ?_; field_simp; ring
    have hint1 := integrableOn_Ioi_pow_mul_exp_neg_complex (n + 1) hz
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ ((n + 1 : ℂ) / z) * ((t : ℂ) ^ n * Complex.exp (-z * t))) (Ioi 0) :=
      (integrableOn_Ioi_pow_mul_exp_neg_complex n hz).const_mul _
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun t : ℝ ↦ ‖z‖⁻¹ * (t ^ ((n + 1 : ℕ) : ℝ) * Real.exp (-z.re * t)))
          atTop (𝓝 (‖z‖⁻¹ * 0)) :=
        tendsto_const_nhds.mul (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ z.re hz)
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      dsimp only [F]
      rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0,
        Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp, Real.rpow_natCast]; ring
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_sub hint1 hint2, sub_eq_zero, integral_const_mul, ih] at hI
    rw [hI, Nat.factorial_succ, Nat.cast_mul, pow_succ]; field_simp; push_cast; ring

/-- Poisson summation identity (`eq:poisson`): for `3 ≤ k` and `0 < y`,
`((k - 1)! / (4 * π * y) ^ k) * ∑' n : ℤ, (1 + I * n / (2 * y)) ^ (-k) =
  ∑' m : ℕ, m ^ (k - 1) * exp (-4 * π * m * y)`. -/
theorem poisson_gamma_tsum_identity {k : ℕ} (hk : 3 ≤ k) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℤ ↦ (1 + Complex.I * n / (2 * y)) ^ (-(k : ℤ))) ∧
      Summable (fun m : ℕ ↦ ((m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * y) : ℂ)) ∧
      ((Nat.factorial (k - 1) : ℂ) / (4 * Real.pi * y : ℂ) ^ k) *
        ∑' n : ℤ, (1 + Complex.I * n / (2 * y)) ^ (-(k : ℤ)) =
        ∑' m : ℕ, ((m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * y) : ℂ) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h4πy : 0 < 4 * Real.pi * y := by positivity
  let f : ℝ → ℂ := fun t ↦
    if 0 ≤ t then (t : ℂ) ^ (k - 1) * Complex.exp (-(4 * Real.pi * y : ℂ) * t) else 0
  have hf_cont : Continuous f :=
    Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id fun t ht ↦ by
      rw [← ht, Complex.ofReal_zero, zero_pow (by omega), zero_mul]
  have hf_bigO : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    rw [cocompact_eq_atBot_atTop, Asymptotics.isBigO_sup]
    refine ⟨Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩⟩
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      simp only [f, ht.not_ge, ↓reduceIte, norm_zero]
      positivity
    · have htend : Tendsto (fun t : ℝ ↦ t ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-(4 * Real.pi * y) * t))
          atTop (𝓝 0) :=
        _root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ h4πy
      filter_upwards [eventually_ge_atTop (1 : ℝ), htend.eventually (gt_mem_nhds zero_lt_one)] with
        t ht1 hlt
      have ht0 : 0 ≤ t := by linarith
      rw [Real.rpow_natCast] at hlt
      simp only [f, ht0, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0,
        Complex.norm_exp, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), one_mul]
      have hre : (-(4 * (Real.pi : ℂ) * (y : ℂ)) * (t : ℂ)).re = -(4 * Real.pi * y) * t := by
        simp
      rw [hre, Real.rpow_neg (abs_nonneg t), abs_of_nonneg ht0, Real.rpow_two]
      have hle : t ^ (k - 1) * Real.exp (-(4 * Real.pi * y) * t) * t ^ 2 ≤ 1 := by
        calc t ^ (k - 1) * Real.exp (-(4 * Real.pi * y) * t) * t ^ 2
            = t ^ (k + 1) * Real.exp (-(4 * Real.pi * y) * t) := by
              rw [mul_right_comm, ← pow_add, show k - 1 + 2 = k + 1 by omega]
          _ ≤ 1 := hlt.le
      rw [← le_div_iff₀ (pow_pos (by linarith) 2), div_eq_mul_inv, one_mul] at hle; exact hle
  have hf_fourier : ∀ ξ : ℝ,
      𝓕 f ξ = ((Nat.factorial (k - 1) : ℂ) / (4 * Real.pi * y : ℂ) ^ k) *
        (1 + Complex.I * ξ / (2 * y)) ^ (-(k : ℤ)) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    let z : ℂ := (4 * Real.pi * y : ℂ) + (2 * Real.pi * ξ : ℂ) * Complex.I
    have hz_re : 0 < z.re := by simp [z, h4πy]
    have hsplit : ∀ t : ℝ,
        Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • f t =
          Set.indicator (Ioi 0) (fun t : ℝ ↦ (t : ℂ) ^ (k - 1) * Complex.exp (-z * t)) t := by
      intro t
      by_cases ht : 0 < t
      · simp only [Set.indicator_of_mem (mem_Ioi.mpr ht), smul_eq_mul, f, ht.le, ↓reduceIte]
        rw [mul_comm _ ((t : ℂ) ^ (k - 1) * _), mul_assoc, ← Complex.exp_add]
        congr 2; dsimp only [z]; push_cast; ring
      · rw [Set.indicator_of_notMem ht]
        rcases (not_lt.mp ht).eq_or_lt with rfl | hlt
        · simp [f, zero_pow (by omega : k - 1 ≠ 0)]
        · simp [f, hlt.not_ge]
    simp_rw [hsplit, integral_indicator measurableSet_Ioi]
    rw [integral_Ioi_pow_mul_exp_neg_complex (k - 1) hz_re, show k - 1 + 1 = k by omega]
    have hz_eq : z = (4 * Real.pi * y : ℂ) * (1 + Complex.I * ξ / (2 * y)) := by
      dsimp only [z]; have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'; field_simp; ring
    have hI_eq : Complex.I * (ξ : ℂ) / (2 * y) = ((ξ / (2 * y) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    have hfac : (1 + Complex.I * (ξ : ℂ) / (2 * y)) ≠ 0 := by
      intro h0
      have hre : (1 + Complex.I * (ξ : ℂ) / (2 * y)).re = 0 := by rw [h0, Complex.zero_re]
      rw [hI_eq] at hre
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
        at hre
      exact one_ne_zero hre
    rw [hz_eq, mul_pow, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((1 + _) ^ k),
      ← zpow_natCast (1 + Complex.I * ξ / (2 * y)) k, ← zpow_neg]; ring
  have hFf_bigO : (𝓕 f) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr
      ⟨‖(Nat.factorial (k - 1) : ℂ) / (4 * Real.pi * y : ℂ) ^ k‖ * (2 * y) ^ 2, ?_⟩
    have hball : (Metric.closedBall (0 : ℝ) (max (2 * y) 1))ᶜ ∈ cocompact ℝ :=
      mem_cocompact.mpr ⟨Metric.closedBall 0 (max (2 * y) 1), isCompact_closedBall 0 _, Subset.rfl⟩
    filter_upwards [hball] with ξ hξ
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    have h2y_le : 2 * y ≤ |ξ| := (le_max_left _ _).trans hξ.le
    have hnorm_ge : |ξ| / (2 * y) ≤ ‖1 + Complex.I * (ξ : ℂ) / (2 * y)‖ := by
      have him : (1 + Complex.I * (ξ : ℂ) / (2 * y)).im = ξ / (2 * y) := by
        rw [show Complex.I * (ξ : ℂ) / (2 * y) = ((ξ / (2 * y) : ℝ) : ℂ) * Complex.I by
          rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
        simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      calc |ξ| / (2 * y) = |ξ / (2 * y)| := by
            rw [abs_div, abs_of_pos (show 0 < 2 * y by positivity)]
        _ = |(1 + Complex.I * (ξ : ℂ) / (2 * y)).im| := by rw [him]
        _ ≤ ‖1 + Complex.I * (ξ : ℂ) / (2 * y)‖ := Complex.abs_im_le_norm _
    have hpow_ge : (|ξ| / (2 * y)) ^ 2 ≤ ‖1 + Complex.I * (ξ : ℂ) / (2 * y)‖ ^ k :=
      (pow_le_pow_right₀ ((one_le_div (by positivity)).mpr h2y_le) (by omega)).trans
        (pow_le_pow_left₀ (by positivity) hnorm_ge k)
    rw [hf_fourier, norm_mul, Complex.norm_zpow, zpow_neg, zpow_natCast,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_neg (abs_nonneg _),
      Real.rpow_two]
    have hinv : (‖1 + Complex.I * (ξ : ℂ) / (2 * y)‖ ^ k)⁻¹ ≤ (2 * y) ^ 2 * (|ξ| ^ 2)⁻¹ := by
      have hpos : 0 < |ξ| := (by positivity : 0 < 2 * y).trans_le h2y_le
      have hsq : (2 * y) ^ 2 * (|ξ| ^ 2)⁻¹ = ((|ξ| / (2 * y)) ^ 2)⁻¹ := by
        rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
      rw [hsq]; exact inv_anti₀ (by positivity) hpow_ge
    calc ‖(Nat.factorial (k - 1) : ℂ) / (4 * ↑Real.pi * ↑y) ^ k‖ *
          (‖1 + Complex.I * ↑ξ / (2 * ↑y)‖ ^ k)⁻¹
        ≤ ‖(Nat.factorial (k - 1) : ℂ) / (4 * ↑Real.pi * ↑y) ^ k‖ *
            ((2 * y) ^ 2 * (|ξ| ^ 2)⁻¹) := by gcongr
      _ = ‖(Nat.factorial (k - 1) : ℂ) / (4 * ↑Real.pi * ↑y) ^ k‖ * (2 * y) ^ 2 *
            (|ξ| ^ 2)⁻¹ := by ring
  have hsumm_Ff : Summable (fun n : ℤ ↦ 𝓕 f n) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (hFf_bigO.comp_tendsto Int.tendsto_coe_cofinite)
  have hC0 : ((Nat.factorial (k - 1) : ℂ) / (4 * Real.pi * y : ℂ) ^ k) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (by exact_mod_cast h4πy.ne'))
  have hsumm_rhs : Summable (fun n : ℤ ↦ (1 + Complex.I * n / (2 * y)) ^ (-(k : ℤ))) :=
    (hsumm_Ff.mul_left (((Nat.factorial (k - 1) : ℂ) / (4 * Real.pi * y : ℂ) ^ k)⁻¹)).congr
      fun n ↦ by rw [hf_fourier, inv_mul_cancel_left₀ hC0]; simp only [Complex.ofReal_intCast]
  have hsumm_int_f : Summable (fun n : ℤ ↦ f n) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (hf_bigO.comp_tendsto Int.tendsto_coe_cofinite)
  have hf_nat_eq : ∀ m : ℕ, f (m : ℤ) =
      ((m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * y) : ℂ) := fun m ↦ by
    dsimp only [f]
    simp only [Int.cast_natCast, Nat.cast_nonneg, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_exp]; congr 2; push_cast; ring
  have hsumm_nat :
      Summable (fun m : ℕ ↦ ((m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * y) : ℂ)) :=
    (hsumm_int_f.comp_injective Nat.cast_injective).congr fun m ↦ hf_nat_eq m
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont one_lt_two hf_bigO hFf_bigO 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hpoisson
  have htsum_lhs : ∑' n : ℤ, f n =
      ∑' m : ℕ, ((m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * y) : ℂ) := by
    let g : ℤ → ℂ := fun n ↦ f (n : ℝ)
    have hpos : Summable fun m : ℕ ↦ g m :=
      (hsumm_int_f : Summable g).comp_injective Nat.cast_injective
    have hneg_inj : Function.Injective (fun m : ℕ ↦ -((m : ℤ) + 1)) := fun _ _ h ↦
      Nat.cast_inj.mp (add_right_cancel (neg_inj.mp h))
    have hneg : Summable fun m : ℕ ↦ g (-(m + 1)) :=
      (hsumm_int_f : Summable g).comp_injective hneg_inj
    have hsplit := tsum_of_nat_of_neg_add_one hpos hneg
    have hneg0 : (∑' n : ℕ, g (-(n + 1))) = 0 :=
      (tsum_congr fun n ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by push_cast; linarith)).trans
        tsum_zero
    rw [show (∑' n : ℤ, f n) = ∑' n : ℤ, g n from rfl, hsplit, hneg0, add_zero]
    exact tsum_congr fun m ↦ hf_nat_eq m
  have htsum_rhs : ∑' n : ℤ, 𝓕 f n =
      ((Nat.factorial (k - 1) : ℂ) / (4 * Real.pi * y : ℂ) ^ k) *
        ∑' n : ℤ, (1 + Complex.I * n / (2 * y)) ^ (-(k : ℤ)) := by
    simp_rw [hf_fourier, Complex.ofReal_intCast]
    exact Summable.tsum_mul_left _ hsumm_rhs
  refine ⟨hsumm_rhs, hsumm_nat, ?_⟩
  rw [← htsum_rhs, ← htsum_lhs]; exact hpoisson.symm

end PoissonGamma

/-! ### Part 3: Discrete Gaussian Sum Tail Bounds and Integer Counting -/

section GaussianTail

private lemma tsum_nat_shift_exp_neg_sq_le {a : ℝ} (ha : 0 < a) {δ : ℝ} (hδ : 0 ≤ δ) :
    Summable (fun m : ℕ ↦ Real.exp (-a * (δ + m) ^ 2)) ∧
      ∑' m : ℕ, Real.exp (-a * (δ + m) ^ 2) ≤
        Real.exp (-a * δ ^ 2) * (1 + Real.sqrt (Real.pi / a) / 2) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-a * t ^ 2)
  let g : ℕ → ℝ := fun m ↦ f (δ + m)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f := integrable_exp_neg_mul_sq ha
  have hI_tail : ∫ t in Ioi δ, f t ≤ Real.exp (-a * δ ^ 2) * (Real.sqrt (Real.pi / a) / 2) := by
    have hcomp : ∫ t in Ioi δ, f t = ∫ v in Ioi 0, f (v + δ) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (fun v ↦ (Ioi δ).indicator f v) δ]
      congr 1 with v
      by_cases hv : 0 < v
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hv), Set.indicator_of_mem (mem_Ioi.mpr (by linarith))]
      · rw [Set.indicator_of_notMem (mt mem_Ioi.mp hv),
          Set.indicator_of_notMem (mt mem_Ioi.mp (by linarith))]
    rw [hcomp, ← integral_gaussian_Ioi a, ← integral_const_mul]
    refine setIntegral_mono_on (hf_int.comp_add_right δ).integrableOn
      (hf_int.integrableOn.const_mul _) measurableSet_Ioi fun v hv ↦ ?_
    dsimp only [f]; rw [← Real.exp_add, Real.exp_le_exp]
    have hv0 : 0 ≤ v := le_of_lt hv
    calc -a * (v + δ) ^ 2 = -a * δ ^ 2 + -a * v ^ 2 - 2 * a * v * δ := by ring
      _ ≤ -a * δ ^ 2 + -a * v ^ 2 := sub_le_self _ (by positivity)
  have hrange_le : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, g m ≤ Real.exp (-a * δ ^ 2) * (1 + Real.sqrt (Real.pi / a) / 2) := by
    intro N; cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (Real.exp_pos _).le (by positivity)
    | succ M =>
      rw [Finset.sum_range_succ']
      let pts : ℕ → ℝ := fun k ↦ δ + k
      have hterm : ∀ k ∈ Finset.range M, g (k + 1) ≤ ∫ t in pts k..pts (k + 1), f t := fun k _ ↦ by
        have hle' : pts k ≤ pts (k + 1) := by dsimp only [pts]; push_cast; linarith
        calc g (k + 1) = ∫ _ in pts k..pts (k + 1), g (k + 1) := by
              dsimp only [pts]; simp [Nat.cast_add, Nat.cast_one]
          _ ≤ ∫ t in pts k..pts (k + 1), f t := by
              refine intervalIntegral.integral_mono_on hle' intervalIntegrable_const
                (hf_cont.intervalIntegrable _ _) fun t ht ↦ ?_
              dsimp only [g, f, pts]; rw [Real.exp_le_exp]
              have ht0 : 0 ≤ t := (add_nonneg hδ (Nat.cast_nonneg k)).trans ht.1
              have hsq : t ^ 2 ≤ (δ + (k + 1 : ℕ)) ^ 2 :=
                pow_le_pow_left₀ ht0 (by simpa [pts] using ht.2) 2
              exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr ha.le)
      have htail : ∑ k ∈ Finset.range M, g (k + 1) ≤
          Real.exp (-a * δ ^ 2) * (Real.sqrt (Real.pi / a) / 2) := by
        calc ∑ k ∈ Finset.range M, g (k + 1)
            ≤ ∑ k ∈ Finset.range M, ∫ t in pts k..pts (k + 1), f t := Finset.sum_le_sum hterm
          _ = ∫ t in pts 0..pts M, f t := intervalIntegral.sum_integral_adjacent_intervals
                fun k _ ↦ hf_cont.intervalIntegrable _ _
          _ ≤ ∫ t in Ioi δ, f t := by
              have h0M : pts 0 ≤ pts M := by dsimp only [pts]; simp [Nat.cast_nonneg]
              rw [intervalIntegral.integral_of_le h0M]
              exact setIntegral_mono_set hf_int.integrableOn
                (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
                (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by simp [pts]))).eventuallySubset
          _ ≤ Real.exp (-a * δ ^ 2) * (Real.sqrt (Real.pi / a) / 2) := hI_tail
      have hg0 : g 0 = Real.exp (-a * δ ^ 2) := by simp [g, f]
      linarith
  exact ⟨summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hrange_le,
    Real.tsum_le_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hrange_le⟩

private lemma tsum_exp_neg_sq_le_of_forall_le {a : ℝ} (ha : 0 < a) (μ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hle : ∀ n : ℤ, T ≤ |(n : ℝ) - μ|) :
    Summable (fun n : ℤ ↦ Real.exp (-a * ((n : ℝ) - μ) ^ 2)) ∧
      ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - μ) ^ 2) ≤
        (2 + Real.sqrt (Real.pi / a)) * Real.exp (-a * T ^ 2) := by
  let n₀ : ℤ := ⌊μ⌋; let δR : ℝ := (n₀ + 1 : ℝ) - μ; let δL : ℝ := μ - (n₀ : ℝ)
  have hδR_pos : 0 < δR := sub_pos.mpr (Int.lt_floor_add_one μ)
  have hδL_nn : 0 ≤ δL := sub_nonneg.mpr (Int.floor_le μ)
  have hT_R : T ≤ δR := by
    have h := hle (n₀ + 1); rw [Int.cast_add, Int.cast_one, abs_of_pos hδR_pos] at h; exact h
  have hT_L : T ≤ δL := by
    have h := hle n₀; rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le μ)), neg_sub] at h; exact h
  have hR := tsum_nat_shift_exp_neg_sq_le ha hδR_pos.le
  have hL := tsum_nat_shift_exp_neg_sq_le ha hδL_nn
  let F : ℤ → ℝ := fun k ↦ Real.exp (-a * (((n₀ + 1 + k : ℤ) : ℝ) - μ) ^ 2)
  have hFR : ∀ m : ℕ, F m = Real.exp (-a * (δR + m) ^ 2) := fun m ↦ by
    dsimp only [F, δR]; congr 2; push_cast; ring
  have hFL : ∀ m : ℕ, F (-((m : ℤ) + 1)) = Real.exp (-a * (δL + m) ^ 2) := fun m ↦ by
    dsimp only [F, δL]; congr 2; push_cast; ring
  have hsummR : Summable (fun m : ℕ ↦ F m) := hR.1.congr fun m ↦ (hFR m).symm
  have hsummL : Summable (fun m : ℕ ↦ F (-((m : ℤ) + 1))) := hL.1.congr fun m ↦ (hFL m).symm
  have hsumm : Summable (fun n : ℤ ↦ Real.exp (-a * ((n : ℝ) - μ) ^ 2)) :=
    (Equiv.addLeft (n₀ + 1)).summable_iff.mp (Summable.of_nat_of_neg_add_one hsummR hsummL)
  refine ⟨hsumm, ?_⟩
  have htsum_eq : ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - μ) ^ 2) = ∑' k : ℤ, F k :=
    ((Equiv.addLeft (n₀ + 1)).tsum_eq (fun n : ℤ ↦ Real.exp (-a * ((n : ℝ) - μ) ^ 2))).symm
  rw [htsum_eq, tsum_of_nat_of_neg_add_one hsummR hsummL, tsum_congr hFR, tsum_congr hFL]
  have hexpR : Real.exp (-a * δR ^ 2) ≤ Real.exp (-a * T ^ 2) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hT hT_R 2) (neg_nonpos.mpr ha.le))
  have hexpL : Real.exp (-a * δL ^ 2) ≤ Real.exp (-a * T ^ 2) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hT hT_L 2) (neg_nonpos.mpr ha.le))
  have hfac : 0 ≤ 1 + Real.sqrt (Real.pi / a) / 2 := by positivity
  calc ∑' m : ℕ, Real.exp (-a * (δR + m) ^ 2) + ∑' m : ℕ, Real.exp (-a * (δL + m) ^ 2)
      ≤ Real.exp (-a * δR ^ 2) * (1 + Real.sqrt (Real.pi / a) / 2) +
          Real.exp (-a * δL ^ 2) * (1 + Real.sqrt (Real.pi / a) / 2) := add_le_add hR.2 hL.2
    _ ≤ Real.exp (-a * T ^ 2) * (1 + Real.sqrt (Real.pi / a) / 2) +
          Real.exp (-a * T ^ 2) * (1 + Real.sqrt (Real.pi / a) / 2) := by gcongr
    _ = (2 + Real.sqrt (Real.pi / a)) * Real.exp (-a * T ^ 2) := by ring

/-- Unconditional discrete Gaussian sum bound: for `0 < a` and any `μ : ℝ`,
`∑' n : ℤ, exp (-a * (n - μ) ^ 2) ≤ 2 + √(π / a)`. -/
theorem tsum_exp_neg_sq_le {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    Summable (fun n : ℤ ↦ Real.exp (-a * ((n : ℝ) - μ) ^ 2)) ∧
      ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - μ) ^ 2) ≤ 2 + Real.sqrt (Real.pi / a) := by
  simpa using tsum_exp_neg_sq_le_of_forall_le ha μ le_rfl fun n ↦ abs_nonneg _

/-- Discrete Gaussian tail bound when all integers satisfy `T < |n - μ|` with `0 ≤ T`. -/
theorem tsum_exp_neg_sq_le_of_forall_gt {a : ℝ} (ha : 0 < a) (μ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hgt : ∀ n : ℤ, T < |(n : ℝ) - μ|) :
    Summable (fun n : ℤ ↦ Real.exp (-a * ((n : ℝ) - μ) ^ 2)) ∧
      ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - μ) ^ 2) ≤
        (2 + Real.sqrt (Real.pi / a)) * Real.exp (-a * T ^ 2) :=
  tsum_exp_neg_sq_le_of_forall_le ha μ hT fun n ↦ (hgt n).le

/-- Characterization of `{n : ℤ | |n - μ| ≤ S}` as a closed integer interval. -/
theorem setOf_abs_sub_le_eq_Icc (μ S : ℝ) :
    {n : ℤ | |(n : ℝ) - μ| ≤ S} = ((Finset.Icc ⌈μ - S⌉ ⌊μ + S⌋ : Finset ℤ) : Set ℤ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma finite_setOf_abs_sub_le (μ S : ℝ) :
    {n : ℤ | |(n : ℝ) - μ| ≤ S}.Finite := by
  rw [setOf_abs_sub_le_eq_Icc]; exact Finset.finite_toSet _

/-- Strict integer counting lower bound: `2 * S - 1 < {n : ℤ | |n - μ| ≤ S}.ncard`. -/
theorem card_int_sub_le_gt_two_mul_sub_one (μ S : ℝ) :
    2 * S - 1 < ({n : ℤ | |(n : ℝ) - μ| ≤ S}.ncard : ℝ) := by
  rw [setOf_abs_sub_le_eq_Icc, Set.ncard_coe_finset, Int.card_Icc]
  have h1 : (⌈μ - S⌉ : ℝ) < μ - S + 1 := Int.ceil_lt_add_one (μ - S)
  have h2 : μ + S - 1 < (⌊μ + S⌋ : ℝ) := Int.sub_one_lt_floor (μ + S)
  by_cases hle : ⌈μ - S⌉ ≤ ⌊μ + S⌋ + 1
  · have htoNat : ((⌊μ + S⌋ + 1 - ⌈μ - S⌉).toNat : ℝ) = (⌊μ + S⌋ : ℝ) + 1 - ⌈μ - S⌉ := by
      exact_mod_cast Int.toNat_of_nonneg (by linarith)
    rw [htoNat]; linarith
  · push Not at hle
    rw [Int.toNat_of_nonpos (by linarith), Nat.cast_zero]
    have hle_real : (⌊μ + S⌋ : ℝ) + 1 < ⌈μ - S⌉ := by exact_mod_cast hle
    linarith

/-- Linear lower bound `{n : ℤ | |n - μ| ≤ S}.ncard ≥ S` whenever `1 / 2 ≤ S`. -/
theorem card_int_sub_le_ge_lower (μ : ℝ) {S : ℝ} (hS : 1 / 2 ≤ S) :
    S ≤ ({n : ℤ | |(n : ℝ) - μ| ≤ S}.ncard : ℝ) := by
  have hgt := card_int_sub_le_gt_two_mul_sub_one μ S
  by_cases hS1 : S < 1
  · have hpos : (0 : ℕ) < {n : ℤ | |(n : ℝ) - μ| ≤ S}.ncard := by
      exact_mod_cast (by linarith : (0 : ℝ) < {n : ℤ | |(n : ℝ) - μ| ≤ S}.ncard)
    have h1 : (1 : ℝ) ≤ ({n : ℤ | |(n : ℝ) - μ| ≤ S}.ncard : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hpos
    linarith
  · push Not at hS1; linarith

/-- Expresses `∑' n : ℤ, if |n - μ| ≤ S then 1 else 0` in terms of `Set.ncard`. -/
theorem tsum_indicator_int_sub_le_eq_ncard (μ S : ℝ) :
    (∑' n : ℤ, if |(n : ℝ) - μ| ≤ S then (1 : ℝ) else 0) =
      ({n : ℤ | |(n : ℝ) - μ| ≤ S}.ncard : ℝ) := by
  rw [setOf_abs_sub_le_eq_Icc, Set.ncard_coe_finset]
  have hsupp : ∀ n : ℤ, n ∉ Finset.Icc ⌈μ - S⌉ ⌊μ + S⌋ →
      (if |(n : ℝ) - μ| ≤ S then (1 : ℝ) else 0) = 0 := fun n hn ↦ by
    have hnot : ¬(|(n : ℝ) - μ| ≤ S) := by
      rw [← Set.mem_ofPred_eq (p := fun k : ℤ ↦ |(k : ℝ) - μ| ≤ S),
        setOf_abs_sub_le_eq_Icc, Finset.mem_coe]
      exact hn
    simp [hnot]
  rw [tsum_eq_sum hsupp]
  have hsum1 : ∑ n ∈ Finset.Icc ⌈μ - S⌉ ⌊μ + S⌋,
      (if |(n : ℝ) - μ| ≤ S then (1 : ℝ) else 0) =
      ∑ _n ∈ Finset.Icc ⌈μ - S⌉ ⌊μ + S⌋, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hmem : |(n : ℝ) - μ| ≤ S := by
      rw [← Set.mem_ofPred_eq (p := fun k : ℤ ↦ |(k : ℝ) - μ| ≤ S),
        setOf_abs_sub_le_eq_Icc, Finset.mem_coe]
      exact hn
    simp [hmem]
  rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]

end GaussianTail

end Papers.arxiv_2508_16813
