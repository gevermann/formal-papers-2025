module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Error bound for the asymptotic
   expansion of the Hartman-Watson integral", arXiv:2504.04992,
   https://arxiv.org/abs/2504.04992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exponential Integral and Improved Error Bound Function

This module formalizes the exponential integral `Ei_α(z)` and the improved upper bound function
`ϑ_max(t)` for the relative error in the leading small-`t` asymptotic approximation of the
Hartman–Watson distribution, together with the verification of the missing `1 / √π` factor in the
printed formula of Remark 1, under standard Lean axioms.

## Main declarations

- `expIntegral`, `expIntegral_def`: the exponential integral
  `Ei_α(z) = ∫ u in Set.Ioi 1, exp (-z * u) * u ^ (-α)`.
- `integrableOn_expIntegral_integrand`: integrability of the `expIntegral` integrand on `(1, ∞)`
  for all `α : ℝ` and `z > 0`.
- `expIntegral_neg_one_half`: closed-form identity
  `Ei_{-1/2}(z) = (1 / z) * exp (-z) + (√π / (2 * z ^ (3 / 2))) * erfc (√z)` for `z > 0`,
  proved via integration by parts and Gaussian substitution.
- `thetaMax`, `thetaMax_def`: the corrected upper bound function
  `ϑ_max(t) = (1 / 70) * t - √(35 / (π * t)) * Ei_{-1/2}(35 / t) + erfc (√(35 / t))`.
- `thetaMaxPaper`, `thetaMaxPaper_def`: the unscaled formula from the source remark,
  `(1 / 70) * t - √(35 / t) * Ei_{-1/2}(35 / t) + erfc (√(35 / t))`.
- `thetaMax_eq_erf_sub`: error-function representation of `thetaMax t` for `t > 0`.
- `integrableOn_exp_neg_div_mul_min_div_sqrt`, `thetaMax_eq_integral`: exact representation of
  `thetaMax t` as `(1 / √(π * t)) * ∫ τ in Set.Ioi 0, exp (-τ / t) * (min (τ / 35) 1 / √τ)`.
- `thetaMax_pos`, `thetaMax_lt_one`, `thetaMax_lt_one_div_seventy_mul`: strict bounds
  `0 < thetaMax t < min 1 ((1 / 70) * t)` for all `t > 0`.
- `tendsto_thetaMax_atTop`, `tendsto_thetaMax_zero_right`: limiting values `thetaMax t → 1` as
  `t → +∞` and `thetaMax t → 0` as `t → 0⁺`.
- `thetaMaxPaper_eq_thetaMax_sub`, `tendsto_thetaMaxPaper_atBot`, `exists_thetaMaxPaper_neg`:
  comparison between `thetaMaxPaper` and `thetaMax`, showing `thetaMaxPaper t → -∞` as `t → +∞`
  and `thetaMaxPaper t < 0` for all sufficiently large `t`.

## Source correspondence

Formalizes Remark 1 (`\label{rmk:strongerbound}`, lines 404–416) of Dan Pirjol, *Error bound for
the asymptotic expansion of the Hartman-Watson integral* (`arXiv:2504.04992`).

## Formalization Notes

In Remark 1 of `arXiv:2504.04992v1`, the displayed formula for
`ϑ_max(t)` omits a factor of `1 / √π` in the middle term, writing
`√(35 / t) * Ei_{-1/2}(35 / t)` instead of `√(35 / (π * t)) * Ei_{-1/2}(35 / t)`. Because
`1 - 1 / √π > 0` and `√(35 / t) * Ei_{-1/2}(35 / t)` grows linearly in `t` as `t → +∞`, the
printed expression `thetaMaxPaper t` diverges to `-∞` as `t → +∞` and becomes strictly negative
for large `t`, rather than remaining bounded and approaching `1` as stated in the remark. With
the `1 / √π` factor included (`thetaMax t`), the formula matches the exact integral
`(1 / √(π * t)) * ∫_0^∞ exp(-τ / t) * (min(τ / 35, 1) / √τ) dτ`, satisfies
`0 < thetaMax t < min(1, t / 70)` for all `t > 0`, and converges to `0` as `t → 0⁺` and to `1`
as `t → +∞`.
-/

namespace Papers.arxiv_2504_04992

open MeasureTheory Filter
open scoped Topology

@[expose] public section

/-! ### Exponential Integral `Ei_α(z)` -/

/-- The exponential integral `Ei_α(z) = ∫ u in Set.Ioi 1, exp (-z * u) * u ^ (-α)`. -/
noncomputable def expIntegral (α z : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), Real.exp (-z * u) * u ^ (-α)

/-- Unfolding lemma for `expIntegral`. -/
theorem expIntegral_def (α z : ℝ) :
    expIntegral α z = ∫ u in Set.Ioi (1 : ℝ), Real.exp (-z * u) * u ^ (-α) := rfl

private lemma isBigO_exp_neg_mul_rpow (α : ℝ) {z : ℝ} (hz : 0 < z) :
    (fun u : ℝ ↦ Real.exp (-z * u) * u ^ (-α)) =O[atTop]
      fun u : ℝ ↦ Real.exp (-(z / 2) * u) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hge : ∀ᶠ u : ℝ in atTop, 1 ≤ Real.exp ((z / 2) * u) / u ^ (-α) :=
    (tendsto_exp_mul_div_rpow_atTop (-α) (z / 2) (half_pos hz)).eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℝ), hge] with u hu0 hu1
  have hrpow_pos : 0 < u ^ (-α) := Real.rpow_pos_of_pos hu0 (-α)
  have hrpow_le : u ^ (-α) ≤ Real.exp ((z / 2) * u) := (one_le_div hrpow_pos).mp hu1
  have hmul : Real.exp (-z * u) * Real.exp ((z / 2) * u) = Real.exp (-(z / 2) * u) := by
    rw [← Real.exp_add]
    ring_nf
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-z * u) * u ^ (-α)
    _ ≤ Real.exp (-z * u) * Real.exp ((z / 2) * u) :=
        mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
    _ = Real.exp (-(z / 2) * u) := hmul

/-- Integrability of `u ↦ exp (-z * u) * u ^ (-α)` on `(1, ∞)` for any `α : ℝ` and `z > 0`. -/
theorem integrableOn_expIntegral_integrand {α z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-z * u) * u ^ (-α)) (Set.Ioi 1) := by
  refine integrable_of_isBigO_exp_neg (half_pos hz) ?_ (isBigO_exp_neg_mul_rpow α hz)
  refine (continuous_const.mul continuous_id).rexp.continuousOn.mul ?_
  exact continuousOn_id.rpow_const fun u hu ↦
    Or.inl (by change u ≠ 0; linarith [show (1 : ℝ) ≤ u from hu])

private lemma integral_Ioi_exp_neg_sq {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Ioi b, Real.exp (-x ^ 2) =
      (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc b := by
  have hint0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hunion :
      (∫ x in Set.Ioc 0 b, Real.exp (-x ^ 2)) + ∫ x in Set.Ioi b, Real.exp (-x ^ 2) =
        ∫ x in Set.Ioi 0, Real.exp (-x ^ 2) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set Set.Ioc_subset_Ioi_self) (hint0.mono_set (Set.Ioi_subset_Ioi hb)),
      Set.Ioc_union_Ioi_eq_Ioi hb]
  have hioc : ∫ x in Set.Ioc 0 b, Real.exp (-x ^ 2) =
      (Real.sqrt Real.pi / 2) * TauCeti.Real.erf b := by
    rw [← intervalIntegral.integral_of_le hb, TauCeti.Real.erf_def]
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp
  have hgauss : ∫ x in Set.Ioi 0, Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [hioc, hgauss] at hunion
  rw [TauCeti.Real.erfc_def]
  linarith

private lemma integral_Ioi_exp_neg_mul_div_sqrt {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∫ x in Set.Ioi c, Real.exp (-a * x) / Real.sqrt x =
      Real.sqrt (Real.pi / a) * TauCeti.Real.erfc (Real.sqrt (a * c)) := by
  have hsub := integral_comp_rpow_Ioi_of_pos'
    (g := fun x : ℝ ↦ Real.exp (-a * x) / Real.sqrt x) zero_lt_two hc
  simp only [← one_div, ← Real.sqrt_eq_rpow] at hsub
  have hcongr :
      ∫ y in Set.Ioi (Real.sqrt c),
          ((2 : ℝ) * y ^ ((2 : ℝ) - 1)) •
            (Real.exp (-a * y ^ (2 : ℝ)) / Real.sqrt (y ^ (2 : ℝ))) =
        2 * ∫ y in Set.Ioi (Real.sqrt c), Real.exp (-a * y ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := (Real.sqrt_nonneg c).trans_lt hy
    rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      Real.sqrt_sq hy_pos.le]
    field_simp
  have hscale :
      ∫ y in Set.Ioi (Real.sqrt c), Real.exp (-a * y ^ 2) =
        (Real.sqrt a)⁻¹ * ∫ w in Set.Ioi (Real.sqrt (a * c)), Real.exp (-w ^ 2) := by
    have hcomp := integral_comp_mul_left_Ioi (fun w : ℝ ↦ Real.exp (-w ^ 2)) (Real.sqrt c)
      (Real.sqrt_pos.mpr ha)
    rw [smul_eq_mul, ← Real.sqrt_mul ha.le c] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ha.le, neg_mul]
  rw [← hsub, hcongr, hscale, integral_Ioi_exp_neg_sq (Real.sqrt_nonneg (a * c)),
    Real.sqrt_div Real.pi_pos.le a]
  ring

private lemma tendsto_sqrt_mul_exp_neg_atTop {z : ℝ} (hz : 0 < z) :
    Tendsto (fun R : ℝ ↦ Real.sqrt R * Real.exp (-z * R)) atTop (𝓝 0) := by
  have hev : (fun R : ℝ ↦ Real.sqrt R * Real.exp (-z * R)) =ᶠ[atTop]
      (fun R : ℝ ↦ (Real.exp (z * R) / R ^ (1 / 2 : ℝ))⁻¹) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rw [Real.sqrt_eq_rpow, inv_div, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  rw [tendsto_congr' hev]
  exact (tendsto_exp_mul_div_rpow_atTop (1 / 2) z hz).inv_tendsto_atTop

/-- Closed-form expression for `expIntegral (-1 / 2) z` when `z > 0`, obtained via integration by
parts and Gaussian substitution. -/
theorem expIntegral_neg_one_half {z : ℝ} (hz : 0 < z) :
    expIntegral (-1 / 2) z =
      (1 / z) * Real.exp (-z) +
        (Real.sqrt Real.pi / (2 * z ^ (3 / 2 : ℝ))) * TauCeti.Real.erfc (Real.sqrt z) := by
  have hint1 : IntegrableOn (fun u : ℝ ↦ Real.sqrt u * Real.exp (-z * u)) (Set.Ioi 1) := by
    refine (integrableOn_expIntegral_integrand (α := -1 / 2) hz).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    change Real.exp (-z * u) * u ^ (-(-1 / 2 : ℝ)) = Real.sqrt u * Real.exp (-z * u)
    have hsq : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, hsq, mul_comm]
  have hint2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-z * u) / Real.sqrt u) (Set.Ioi 1) := by
    refine (integrableOn_expIntegral_integrand (α := 1 / 2) hz).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioi
    have hu_pos : 0 < u := zero_lt_one.trans hu
    change Real.exp (-z * u) * u ^ (-(1 / 2 : ℝ)) = Real.exp (-z * u) / Real.sqrt u
    have hsq : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm
    rw [Real.rpow_neg hu_pos.le, hsq, div_eq_mul_inv]
  have hibp : ∀ᶠ R : ℝ in atTop,
      (∫ u in (1 : ℝ)..R, Real.sqrt u * Real.exp (-z * u)) =
        (1 / z) * Real.exp (-z) - (1 / z) * (Real.sqrt R * Real.exp (-z * R)) +
          (1 / (2 * z)) * ∫ u in (1 : ℝ)..R, Real.exp (-z * u) / Real.sqrt u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    let U : ℝ → ℝ := Real.sqrt
    let U' : ℝ → ℝ := fun u ↦ 1 / (2 * Real.sqrt u)
    let V : ℝ → ℝ := fun u ↦ -(1 / z) * Real.exp (-z * u)
    let V' : ℝ → ℝ := fun u ↦ Real.exp (-z * u)
    have hUc : ContinuousOn U (Set.uIcc 1 R) := Real.continuous_sqrt.continuousOn
    have hVc : ContinuousOn V (Set.uIcc 1 R) :=
      ((continuous_const.mul continuous_id).rexp.const_mul (-(1 / z))).continuousOn
    have hU : ∀ u ∈ Set.Ioo (min (1 : ℝ) R) (max (1 : ℝ) R), HasDerivAt U (U' u) u := by
      intro u hu
      rw [min_eq_left hR, max_eq_right hR] at hu
      exact Real.hasDerivAt_sqrt (by linarith [hu.1])
    have hV : ∀ u ∈ Set.Ioo (min (1 : ℝ) R) (max (1 : ℝ) R), HasDerivAt V (V' u) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ ↦ -z * x) (-z) u := by
        simpa using (hasDerivAt_id u).const_mul (-z)
      have h1 : HasDerivAt V (-(1 / z) * (Real.exp (-z * u) * -z)) u :=
        hlin.exp.const_mul (-(1 / z))
      refine h1.congr_deriv ?_
      dsimp [V']
      field_simp
    have hU' : IntervalIntegrable U' volume 1 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      refine continuousOn_const.div (continuous_const.mul Real.continuous_sqrt).continuousOn ?_
      intro u hu
      exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by linarith [hu.1])).ne'
    have hV' : IntervalIntegrable V' volume 1 R :=
      (continuous_const.mul continuous_id).rexp.intervalIntegrable 1 R
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hUc hVc hU hV hU' hV'
    have hcongr : (∫ u in (1 : ℝ)..R, U' u * V u) =
        -(1 / (2 * z)) * ∫ u in (1 : ℝ)..R, Real.exp (-z * u) / Real.sqrt u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [U', V]
      ring
    rw [hparts, hcongr]
    simp only [U, V, Real.sqrt_one, mul_one]
    ring
  have hlhs : Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, Real.sqrt u * Real.exp (-z * u))
      atTop (𝓝 (expIntegral (-1 / 2) z)) := by
    have h := intervalIntegral_tendsto_integral_Ioi 1 hint1 tendsto_id
    have heq : (∫ u in Set.Ioi (1 : ℝ), Real.sqrt u * Real.exp (-z * u)) =
        expIntegral (-1 / 2) z := by
      rw [expIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hsq : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm
      rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, hsq, mul_comm]
    rwa [heq] at h
  have hrhs_int : Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, Real.exp (-z * u) / Real.sqrt u)
      atTop (𝓝 (Real.sqrt (Real.pi / z) * TauCeti.Real.erfc (Real.sqrt z))) := by
    have h := intervalIntegral_tendsto_integral_Ioi 1 hint2 tendsto_id
    have heval : (∫ u in Set.Ioi (1 : ℝ), Real.exp (-z * u) / Real.sqrt u) =
        Real.sqrt (Real.pi / z) * TauCeti.Real.erfc (Real.sqrt z) := by
      simpa using integral_Ioi_exp_neg_mul_div_sqrt hz zero_le_one
    rwa [heval] at h
  have hrhs : Tendsto
      (fun R : ℝ ↦ (1 / z) * Real.exp (-z) - (1 / z) * (Real.sqrt R * Real.exp (-z * R)) +
        (1 / (2 * z)) * ∫ u in (1 : ℝ)..R, Real.exp (-z * u) / Real.sqrt u)
      atTop
      (𝓝 ((1 / z) * Real.exp (-z) - (1 / z) * 0 +
        (1 / (2 * z)) * (Real.sqrt (Real.pi / z) * TauCeti.Real.erfc (Real.sqrt z)))) :=
    (tendsto_const_nhds.sub ((tendsto_sqrt_mul_exp_neg_atTop hz).const_mul (1 / z))).add
      (hrhs_int.const_mul (1 / (2 * z)))
  have hlim := tendsto_nhds_unique (hlhs.congr' hibp) hrhs
  have hpow : z ^ (3 / 2 : ℝ) = z * Real.sqrt z := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hz.le (by norm_num)]
    norm_num
  rw [hlim, Real.sqrt_div Real.pi_pos.le z, hpow]
  have hsqrt_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  field_simp
  ring

/-! ### Improved Upper Bound Function `ϑ_max(t)` and Comparison with the Paper Formula -/

/-- Corrected Remark 1 upper bound function
`ϑ_max(t) = (1 / 70) * t - √(35 / (π * t)) * Ei_{-1/2}(35 / t) + erfc (√(35 / t))`. -/
noncomputable def thetaMax (t : ℝ) : ℝ :=
  (1 / 70) * t - Real.sqrt (35 / (Real.pi * t)) * expIntegral (-1 / 2) (35 / t) +
    TauCeti.Real.erfc (Real.sqrt (35 / t))

/-- Unfolding lemma for `thetaMax`. -/
theorem thetaMax_def (t : ℝ) :
    thetaMax t =
      (1 / 70) * t - Real.sqrt (35 / (Real.pi * t)) * expIntegral (-1 / 2) (35 / t) +
        TauCeti.Real.erfc (Real.sqrt (35 / t)) := rfl

/-- Unscaled formula from the source remark (missing the `1 / √π` factor inside the radical):
`(1 / 70) * t - √(35 / t) * Ei_{-1/2}(35 / t) + erfc (√(35 / t))`. -/
noncomputable def thetaMaxPaper (t : ℝ) : ℝ :=
  (1 / 70) * t - Real.sqrt (35 / t) * expIntegral (-1 / 2) (35 / t) +
    TauCeti.Real.erfc (Real.sqrt (35 / t))

/-- Unfolding lemma for `thetaMaxPaper`. -/
theorem thetaMaxPaper_def (t : ℝ) :
    thetaMaxPaper t =
      (1 / 70) * t - Real.sqrt (35 / t) * expIntegral (-1 / 2) (35 / t) +
        TauCeti.Real.erfc (Real.sqrt (35 / t)) := rfl

/-- Error-function representation of `thetaMax t` for `t > 0`. -/
theorem thetaMax_eq_erf_sub {t : ℝ} (ht : 0 < t) :
    thetaMax t =
      (1 / 70) * t * TauCeti.Real.erf (Real.sqrt (35 / t)) -
        Real.sqrt (t / (35 * Real.pi)) * Real.exp (-(35 / t)) +
        TauCeti.Real.erfc (Real.sqrt (35 / t)) := by
  have hz : 0 < 35 / t := by positivity
  set x : ℝ := Real.sqrt (35 / t)
  have hx : 0 < x := Real.sqrt_pos.mpr hz
  have hx2 : x ^ 2 = 35 / t := Real.sq_sqrt hz.le
  have ht_eq : t = 35 / x ^ 2 := by rw [hx2]; field_simp
  have hpow : (35 / t) ^ (3 / 2 : ℝ) = x ^ 3 := by
    rw [← hx2, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    norm_num
  have hsqrt1 : Real.sqrt (35 / (Real.pi * t)) = x / Real.sqrt Real.pi := by
    rw [show 35 / (Real.pi * t) = (35 / t) / Real.pi by ring, Real.sqrt_div hz.le]
  have hsqrt2 : Real.sqrt (t / (35 * Real.pi)) = 1 / (x * Real.sqrt Real.pi) := by
    have h1 : t / (35 * Real.pi) = 1 / ((35 / t) * Real.pi) := by field_simp
    rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hz.le]
  rw [thetaMax_def, expIntegral_neg_one_half hz]
  change (1 / 70) * t - Real.sqrt (35 / (Real.pi * t)) *
      ((1 / (35 / t)) * Real.exp (-(35 / t)) +
        (Real.sqrt Real.pi / (2 * (35 / t) ^ (3 / 2 : ℝ))) * TauCeti.Real.erfc x) +
      TauCeti.Real.erfc x =
    (1 / 70) * t * TauCeti.Real.erf x -
      Real.sqrt (t / (35 * Real.pi)) * Real.exp (-(35 / t)) + TauCeti.Real.erfc x
  rw [hpow, hsqrt1, hsqrt2, ← hx2, ht_eq, TauCeti.Real.erfc_def]
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

/-- Integrability of `τ ↦ exp (-τ / t) * (min (τ / 35) 1 / √τ)` on `(0, ∞)` for `t > 0`. -/
theorem integrableOn_exp_neg_div_mul_min_div_sqrt {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun τ : ℝ ↦ Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)) (Set.Ioi 0) := by
  have hdom :
      IntegrableOn (fun τ : ℝ ↦ τ ^ (-1 / 2 : ℝ) * Real.exp (-(1 / t) * τ)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1 : ℝ) < -1 / 2) one_pos (one_div_pos.mpr ht)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  have hmin_nonneg : 0 ≤ min (1 / 35 * τ) 1 := le_min (by positivity) zero_le_one
  have hmin_le : min (1 / 35 * τ) 1 ≤ 1 := min_le_right _ _
  have hnonneg : 0 ≤ Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ) := by positivity
  have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
  rw [Real.norm_of_nonneg hnonneg, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num,
    Real.rpow_neg hτ.le, hsq]
  calc
    Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)
      ≤ Real.exp (-τ / t) * (1 / Real.sqrt τ) := by
          gcongr
    _ = (Real.sqrt τ)⁻¹ * Real.exp (-(1 / t) * τ) := by
          rw [one_div, mul_comm, show -τ / t = -(1 / t) * τ by ring]

private noncomputable def thetaMaxPrimitive (t τ : ℝ) : ℝ :=
  (1 / 2) * t * Real.sqrt (Real.pi * t) * TauCeti.Real.erf (Real.sqrt (τ / t)) -
    t * Real.sqrt τ * Real.exp (-τ / t)

private lemma continuous_thetaMaxPrimitive (t : ℝ) : Continuous (thetaMaxPrimitive t) := by
  unfold thetaMaxPrimitive
  fun_prop

private lemma thetaMaxPrimitive_zero (t : ℝ) : thetaMaxPrimitive t 0 = 0 := by
  simp [thetaMaxPrimitive]

private lemma hasDerivAt_thetaMaxPrimitive {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    HasDerivAt (thetaMaxPrimitive t) (Real.exp (-τ / t) * Real.sqrt τ) τ := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / t) (1 / t) τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const (1 / t)
  have hsqrt_div : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x / t))
      ((1 / t) / (2 * Real.sqrt (τ / t))) τ :=
    hdiv.sqrt (div_pos hτ ht).ne'
  have herf : HasDerivAt (fun x : ℝ ↦ TauCeti.Real.erf (Real.sqrt (x / t)))
      ((2 / Real.sqrt Real.pi * Real.exp (-(Real.sqrt (τ / t)) ^ 2)) *
        ((1 / t) / (2 * Real.sqrt (τ / t)))) τ :=
    (TauCeti.Real.hasDerivAt_erf (Real.sqrt (τ / t))).comp τ hsqrt_div
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt τ)) τ := Real.hasDerivAt_sqrt hτ.ne'
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / t)) ((-1 / t) * Real.exp (-τ / t)) τ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / t) (-1 / t) τ := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id τ).neg.mul_const (1 / t)
    simpa [mul_comm] using hlin.exp
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * t * Real.sqrt (Real.pi * t) *
      TauCeti.Real.erf (Real.sqrt (y / t)))
      ((1 / 2) * t * Real.sqrt (Real.pi * t) *
        ((2 / Real.sqrt Real.pi * Real.exp (-(Real.sqrt (τ / t)) ^ 2)) *
          ((1 / t) / (2 * Real.sqrt (τ / t))))) τ :=
    herf.const_mul _
  have h2 : HasDerivAt (fun y : ℝ ↦ t * Real.sqrt y * Real.exp (-y / t))
      ((t * (1 / (2 * Real.sqrt τ))) * Real.exp (-τ / t) +
        (t * Real.sqrt τ) * ((-1 / t) * Real.exp (-τ / t))) τ :=
    (hsqrt.const_mul t).mul hexp
  refine (h1.fun_sub h2).congr_deriv ?_
  rw [Real.sq_sqrt (div_pos hτ ht).le, Real.sqrt_div hτ.le t, Real.sqrt_mul Real.pi_pos.le t]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  rw [Real.sq_sqrt ht.le, Real.sq_sqrt hτ.le]
  ring

/-- Exact integral representation of `thetaMax t` for `t > 0`. -/
theorem thetaMax_eq_integral {t : ℝ} (ht : 0 < t) :
    thetaMax t =
      (1 / Real.sqrt (Real.pi * t)) *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ) := by
  have hint := integrableOn_exp_neg_div_mul_min_div_sqrt ht
  have hsplit :
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)) =
        (∫ τ in Set.Ioc (0 : ℝ) 35, Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)) +
          ∫ τ in Set.Ioi (35 : ℝ), Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi (by norm_num))),
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have hioc_congr :
      (∫ τ in Set.Ioc (0 : ℝ) 35, Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)) =
        (1 / 35) * ∫ τ in (0 : ℝ)..35, Real.exp (-τ / t) * Real.sqrt τ := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 35),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 35)] at hτ
    have hmin : min (1 / 35 * τ) 1 = 1 / 35 * τ := min_eq_left (by linarith [hτ.2])
    rw [hmin]
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simp
    · have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
      field_simp
      rw [Real.sq_sqrt hτ.1]
  have hioc_eval :
      (∫ τ in (0 : ℝ)..35, Real.exp (-τ / t) * Real.sqrt τ) =
        (1 / 2) * t * Real.sqrt (Real.pi * t) * TauCeti.Real.erf (Real.sqrt (35 / t)) -
          t * Real.sqrt 35 * Real.exp (-35 / t) := by
    have hint_ioc : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-τ / t) * Real.sqrt τ) volume 0 35 :=
      (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-τ / t) * Real.sqrt τ).intervalIntegrable
        0 35
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by norm_num : (0 : ℝ) < 35)
      (fun τ hτ ↦ hasDerivAt_thetaMaxPrimitive ht hτ.1)
      hint_ioc
      ((continuous_thetaMaxPrimitive t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((continuous_thetaMaxPrimitive t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [thetaMaxPrimitive_zero, sub_zero] at hftc
    exact hftc
  have hioi_eval :
      (∫ τ in Set.Ioi (35 : ℝ), Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)) =
        Real.sqrt (Real.pi * t) * TauCeti.Real.erfc (Real.sqrt (35 / t)) := by
    have hcongr :
        (∫ τ in Set.Ioi (35 : ℝ), Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)) =
          ∫ τ in Set.Ioi (35 : ℝ), Real.exp (-(1 / t) * τ) / Real.sqrt τ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 35 < τ) ↦ ?_
      rw [min_eq_right (by linarith), show -(1 / t) * τ = -τ / t by ring, mul_one_div]
    rw [hcongr, integral_Ioi_exp_neg_mul_div_sqrt (one_div_pos.mpr ht) (by norm_num)]
    rw [show Real.pi / (1 / t) = Real.pi * t by field_simp,
      show (1 / t) * 35 = 35 / t by ring]
  rw [hsplit, hioc_congr, hioc_eval, hioi_eval, thetaMax_eq_erf_sub ht]
  have hsqrt_t :
      Real.sqrt (t / (35 * Real.pi)) = (t * Real.sqrt 35) / (35 * Real.sqrt (Real.pi * t)) := by
    have h1 : t / (35 * Real.pi) = (35 * t ^ 2) / (35 ^ 2 * (Real.pi * t)) := by
      field_simp
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq ht.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hspi_t : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
  rw [hsqrt_t]
  field_simp
  ring

/-! ### Positivity, Upper Bounds, and Asymptotics of `thetaMax` -/

private lemma setIntegral_Ioi_pos_of_posOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs_sub : s ⊆ Set.Ioi 0) (hs_pos : 0 < volume s) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_nonneg : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ f τ) (hf_pos : ∀ τ ∈ s, 0 < f τ) :
    0 < ∫ τ in Set.Ioi (0 : ℝ), f τ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le hs_pos (measure_mono fun τ hτ ↦ ?_)
    exact ⟨(hf_pos τ hτ).ne', hs_sub hτ⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact hf_nonneg τ hτ
  · exact hf_int

/-- Strict positivity `0 < thetaMax t` for all `t > 0`. -/
theorem thetaMax_pos {t : ℝ} (ht : 0 < t) : 0 < thetaMax t := by
  rw [thetaMax_eq_integral ht]
  refine mul_pos (by positivity) ?_
  refine setIntegral_Ioi_pos_of_posOn Set.Subset.rfl (by simp : 0 < volume (Set.Ioi (0 : ℝ)))
    (integrableOn_exp_neg_div_mul_min_div_sqrt ht)
    (fun τ (hτ : 0 < τ) ↦ by
      have hmin : 0 ≤ min (1 / 35 * τ) 1 := le_min (by positivity) zero_le_one
      positivity)
    (fun τ (hτ : 0 < τ) ↦ by
      have hmin : 0 < min (1 / 35 * τ) 1 := lt_min (by positivity) zero_lt_one
      positivity)

private lemma integral_Ioi_exp_neg_div_div_sqrt {t : ℝ} (ht : 0 < t) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) / Real.sqrt τ = Real.sqrt (Real.pi * t) := by
  have h := integral_Ioi_exp_neg_mul_div_sqrt (one_div_pos.mpr ht) le_rfl
  simp only [mul_zero, Real.sqrt_zero, TauCeti.Real.erfc_zero, mul_one] at h
  rw [show Real.pi / (1 / t) = Real.pi * t by field_simp] at h
  refine (setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_).trans h
  rw [show -(1 / t) * τ = -τ / t by ring]

private lemma integrableOn_exp_neg_div_div_sqrt {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ / t) / Real.sqrt τ) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (-1 : ℝ) < -1 / 2) one_pos (one_div_pos.mpr ht)
  refine h.congr_fun (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  change τ ^ (-1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ)) = Real.exp (-τ / t) / Real.sqrt τ
  have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
  rw [Real.rpow_one, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, Real.rpow_neg hτ.le, hsq,
    show -(1 / t) * τ = -τ / t by ring]
  ring

private lemma integral_Ioi_exp_neg_div_mul_sqrt {t : ℝ} (ht : 0 < t) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * Real.sqrt τ =
      (1 / 2) * t * Real.sqrt (Real.pi * t) := by
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ / t) * Real.sqrt τ) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1 : ℝ) < 1 / 2) one_pos (one_div_pos.mpr ht)
    refine h.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    change τ ^ (1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ)) = Real.exp (-τ / t) * Real.sqrt τ
    have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
    rw [Real.rpow_one, hsq, show -(1 / t) * τ = -τ / t by ring]
    ring
  have hlim : Tendsto (thetaMaxPrimitive t) atTop (𝓝 ((1 / 2) * t * Real.sqrt (Real.pi * t))) := by
    have herf : Tendsto (fun τ : ℝ ↦ TauCeti.Real.erf (Real.sqrt (τ / t))) atTop (𝓝 1) := by
      refine (TauCeti.Real.tendsto_erf_atTop.comp ?_).congr (fun _ ↦ rfl)
      exact Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const ht)
    have hexp : Tendsto (fun τ : ℝ ↦ Real.sqrt τ * Real.exp (-τ / t)) atTop (𝓝 0) := by
      refine (tendsto_sqrt_mul_exp_neg_atTop (one_div_pos.mpr ht)).congr fun τ ↦ ?_
      rw [show -(1 / t) * τ = -τ / t by ring]
    have hcomb := (herf.const_mul ((1 / 2) * t * Real.sqrt (Real.pi * t))).sub
      (hexp.const_mul t)
    have hlim0 : (1 / 2 : ℝ) * t * Real.sqrt (Real.pi * t) * 1 - t * 0 =
        (1 / 2) * t * Real.sqrt (Real.pi * t) := by ring
    rw [hlim0] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun τ ↦ ?_)
    dsimp only [thetaMaxPrimitive]
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuous_thetaMaxPrimitive t).continuousWithinAt
    (fun τ hτ ↦ hasDerivAt_thetaMaxPrimitive ht hτ)
    hint hlim
  rw [thetaMaxPrimitive_zero, sub_zero] at hftc
  exact hftc

/-- Strict upper bound `thetaMax t < 1` for all `t > 0`. -/
theorem thetaMax_lt_one {t : ℝ} (ht : 0 < t) : thetaMax t < 1 := by
  have hspi : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)
  have hdiff :
      1 - thetaMax t =
        (1 / Real.sqrt (Real.pi * t)) *
          ∫ τ in Set.Ioi (0 : ℝ),
            (Real.exp (-τ / t) / Real.sqrt τ -
              Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)) := by
    rw [integral_sub (integrableOn_exp_neg_div_div_sqrt ht)
      (integrableOn_exp_neg_div_mul_min_div_sqrt ht),
      mul_sub, integral_Ioi_exp_neg_div_div_sqrt ht, ← thetaMax_eq_integral ht]
    field_simp
  suffices hpos : 0 < 1 - thetaMax t by linarith
  rw [hdiff]
  refine mul_pos (one_div_pos.mpr hspi) ?_
  refine setIntegral_Ioi_pos_of_posOn (fun (_ : ℝ) (hτ : _ ∈ Set.Ioo (0 : ℝ) 35) ↦ hτ.1)
    (by simp : 0 < volume (Set.Ioo (0 : ℝ) 35))
    ((integrableOn_exp_neg_div_div_sqrt ht).sub
      (integrableOn_exp_neg_div_mul_min_div_sqrt ht))
    (fun τ (hτ : 0 < τ) ↦ ?_) (fun τ hτ ↦ ?_)
  · have hmin : min (1 / 35 * τ) 1 ≤ 1 := min_le_right _ _
    have hle : Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ) ≤
        Real.exp (-τ / t) / Real.sqrt τ := by
      rw [← mul_one_div (Real.exp (-τ / t))]
      gcongr
    linarith
  · have hmin : min (1 / 35 * τ) 1 < 1 := min_lt_of_left_lt (by linarith [hτ.2])
    have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ.1
    have hlt : Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ) <
        Real.exp (-τ / t) / Real.sqrt τ := by
      rw [← mul_one_div (Real.exp (-τ / t))]
      gcongr
    linarith

private lemma exp_neg_div_mul_sqrt_eq {t τ : ℝ} (hτ : 0 ≤ τ) :
    (1 / 35 : ℝ) * (Real.exp (-τ / t) * Real.sqrt τ) =
      Real.exp (-τ / t) * ((1 / 35 * τ) / Real.sqrt τ) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp
  · have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    field_simp
    rw [Real.sq_sqrt hτ]

/-- Strict upper bound `thetaMax t < (1 / 70) * t` for all `t > 0`. -/
theorem thetaMax_lt_one_div_seventy_mul {t : ℝ} (ht : 0 < t) : thetaMax t < (1 / 70) * t := by
  have hspi : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)
  have hint_top :
      IntegrableOn (fun τ : ℝ ↦ (1 / 35 : ℝ) * (Real.exp (-τ / t) * Real.sqrt τ)) (Set.Ioi 0) := by
    refine Integrable.const_mul ?_ _
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1 : ℝ) < 1 / 2) one_pos (one_div_pos.mpr ht)
    refine h.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    change τ ^ (1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ)) = Real.exp (-τ / t) * Real.sqrt τ
    have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
    rw [Real.rpow_one, hsq, show -(1 / t) * τ = -τ / t by ring]
    ring
  have hdiff :
      (1 / 70) * t - thetaMax t =
        (1 / Real.sqrt (Real.pi * t)) *
          ∫ τ in Set.Ioi (0 : ℝ),
            ((1 / 35 : ℝ) * (Real.exp (-τ / t) * Real.sqrt τ) -
              Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ)) := by
    rw [integral_sub hint_top (integrableOn_exp_neg_div_mul_min_div_sqrt ht),
      mul_sub, integral_const_mul, integral_Ioi_exp_neg_div_mul_sqrt ht,
      ← thetaMax_eq_integral ht]
    field_simp
    ring
  suffices hpos : 0 < (1 / 70) * t - thetaMax t by linarith
  rw [hdiff]
  refine mul_pos (one_div_pos.mpr hspi) ?_
  refine setIntegral_Ioi_pos_of_posOn (Set.Ioi_subset_Ioi (by norm_num))
    (by simp : 0 < volume (Set.Ioi (35 : ℝ)))
    (hint_top.sub (integrableOn_exp_neg_div_mul_min_div_sqrt ht))
    (fun τ (hτ : 0 < τ) ↦ ?_) (fun τ (hτ : 35 < τ) ↦ ?_)
  · rw [exp_neg_div_mul_sqrt_eq hτ.le]
    have hmin : min (1 / 35 * τ) 1 ≤ 1 / 35 * τ := min_le_left _ _
    have hle : Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ) ≤
        Real.exp (-τ / t) * ((1 / 35 * τ) / Real.sqrt τ) := by
      gcongr
    linarith
  · have hτ_pos : 0 < τ := lt_trans (by norm_num) hτ
    have hsτ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
    rw [exp_neg_div_mul_sqrt_eq hτ_pos.le]
    have hmin : min (1 / 35 * τ) 1 < 1 / 35 * τ := min_lt_of_right_lt (by linarith)
    have hlt : Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ) <
        Real.exp (-τ / t) * ((1 / 35 * τ) / Real.sqrt τ) := by
      gcongr
    linarith

private lemma erf_sub_mul_exp_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ TauCeti.Real.erf x - (2 / Real.sqrt Real.pi) * x * Real.exp (-x ^ 2) ∧
      TauCeti.Real.erf x - (2 / Real.sqrt Real.pi) * x * Real.exp (-x ^ 2) ≤
        (4 / Real.sqrt Real.pi) * x ^ 3 := by
  let φ : ℝ → ℝ := fun y ↦ TauCeti.Real.erf y - (2 / Real.sqrt Real.pi) * y * Real.exp (-y ^ 2)
  have hderiv : ∀ y : ℝ, HasDerivAt φ ((4 / Real.sqrt Real.pi) * y ^ 2 * Real.exp (-y ^ 2)) y := by
    intro y
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Real.exp (-y ^ 2) * -(2 * y)) y := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-(2 * y ^ (2 - 1))) y := (hasDerivAt_pow 2 y).neg
      have h2 := h1.exp
      refine h2.congr_deriv ?_
      ring
    have hlin : HasDerivAt (fun u : ℝ ↦ (2 / Real.sqrt Real.pi) * u)
        (2 / Real.sqrt Real.pi * 1) y :=
      (hasDerivAt_id y).const_mul (2 / Real.sqrt Real.pi)
    refine ((TauCeti.Real.hasDerivAt_erf y).fun_sub (hlin.mul hexp)).congr_deriv ?_
    ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
    (fun y ↦ (4 / Real.sqrt Real.pi) * y ^ 2 * Real.exp (-y ^ 2)) hx
    (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
    (fun y _ ↦ hderiv y)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hslope : φ x - φ 0 = (x - 0) * ((4 / Real.sqrt Real.pi) * c ^ 2 * Real.exp (-c ^ 2)) := by
    rw [hc_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr hx.ne')]
  have hφx : φ x = x * ((4 / Real.sqrt Real.pi) * c ^ 2 * Real.exp (-c ^ 2)) := by
    linarith
  change 0 ≤ φ x ∧ φ x ≤ (4 / Real.sqrt Real.pi) * x ^ 3
  rw [hφx]
  refine ⟨by positivity, ?_⟩
  have hexp_le : Real.exp (-c ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg c))
  have hc_sq : c ^ 2 ≤ x ^ 2 := by nlinarith [hc_mem.1, hc_mem.2]
  calc
    x * ((4 / Real.sqrt Real.pi) * c ^ 2 * Real.exp (-c ^ 2))
      ≤ x * ((4 / Real.sqrt Real.pi) * x ^ 2 * 1) := by gcongr
    _ = (4 / Real.sqrt Real.pi) * x ^ 3 := by ring

private lemma tendsto_sqrt_thirtyfive_div_atTop :
    Tendsto (fun t : ℝ ↦ Real.sqrt (35 / t)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ (35 : ℝ) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hdiv

private lemma tendsto_erfc_sqrt_thirtyfive_div_atTop :
    Tendsto (fun t : ℝ ↦ TauCeti.Real.erfc (Real.sqrt (35 / t))) atTop (𝓝 1) := by
  have h := TauCeti.Real.continuous_erfc.continuousAt.tendsto.comp
    tendsto_sqrt_thirtyfive_div_atTop
  simpa [Function.comp_def] using h

private lemma thetaMax_erf_term_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ (1 / 70) * t * TauCeti.Real.erf (Real.sqrt (35 / t)) -
        Real.sqrt (t / (35 * Real.pi)) * Real.exp (-(35 / t)) ∧
      (1 / 70) * t * TauCeti.Real.erf (Real.sqrt (35 / t)) -
          Real.sqrt (t / (35 * Real.pi)) * Real.exp (-(35 / t)) ≤
        (2 / Real.sqrt Real.pi) * Real.sqrt (35 / t) := by
  set x : ℝ := Real.sqrt (35 / t)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx2 : x ^ 2 = 35 / t := Real.sq_sqrt (by positivity)
  have ht_eq : t = 35 / x ^ 2 := by
    rw [hx2]
    field_simp
  have hsqrt_t : Real.sqrt (t / (35 * Real.pi)) = 1 / (x * Real.sqrt Real.pi) := by
    have h1 : t / (35 * Real.pi) = 1 / ((35 / t) * Real.pi) := by field_simp
    rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity)]
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hid :
      (1 / 70) * t * TauCeti.Real.erf x -
          Real.sqrt (t / (35 * Real.pi)) * Real.exp (-(35 / t)) =
        (TauCeti.Real.erf x - (2 / Real.sqrt Real.pi) * x * Real.exp (-x ^ 2)) / (2 * x ^ 2) := by
    rw [hsqrt_t, ← hx2, ht_eq]
    field_simp
    ring
  rw [hid]
  have hb := erf_sub_mul_exp_bounds hx
  refine ⟨div_nonneg hb.1 (by positivity), ?_⟩
  calc
    (TauCeti.Real.erf x - (2 / Real.sqrt Real.pi) * x * Real.exp (-x ^ 2)) / (2 * x ^ 2)
      ≤ ((4 / Real.sqrt Real.pi) * x ^ 3) / (2 * x ^ 2) := by gcongr; exact hb.2
    _ = (2 / Real.sqrt Real.pi) * x := by
          field_simp
          ring

/-- Limit `thetaMax t → 1` as `t → +∞`. -/
theorem tendsto_thetaMax_atTop : Tendsto thetaMax atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun t ↦
    (1 / 70) * t * TauCeti.Real.erf (Real.sqrt (35 / t)) -
      Real.sqrt (t / (35 * Real.pi)) * Real.exp (-(35 / t))
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ ↦ (2 / Real.sqrt Real.pi) * Real.sqrt (35 / t)) atTop (𝓝 0) := by
      simpa using tendsto_sqrt_thirtyfive_div_atTop.const_mul (2 / Real.sqrt Real.pi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (thetaMax_erf_term_bounds ht).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (thetaMax_erf_term_bounds ht).2
  have hev : (fun t : ℝ ↦ g t + TauCeti.Real.erfc (Real.sqrt (35 / t))) =ᶠ[atTop] thetaMax := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (thetaMax_eq_erf_sub ht).symm
  simpa using (hg_lim.add tendsto_erfc_sqrt_thirtyfive_div_atTop).congr' hev

/-- Right-hand limit `thetaMax t → 0` as `t → 0⁺`. -/
theorem tendsto_thetaMax_zero_right : Tendsto thetaMax (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have htop : Tendsto (fun t : ℝ ↦ (1 / 70 : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.const_mul (1 / 70 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (thetaMax_pos ht).le
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (thetaMax_lt_one_div_seventy_mul ht).le

/-! ### Comparison with the Unscaled Paper Formula and Divergence to `-∞` -/

/-- Exact discrepancy between `thetaMaxPaper t` and `thetaMax t` for `t > 0`, isolating the
missing `1 / √π` factor in the middle term. -/
theorem thetaMaxPaper_eq_thetaMax_sub {t : ℝ} (ht : 0 < t) :
    thetaMaxPaper t =
      thetaMax t -
        (1 - 1 / Real.sqrt Real.pi) * Real.sqrt (35 / t) * expIntegral (-1 / 2) (35 / t) := by
  have hsqrt : Real.sqrt (35 / (Real.pi * t)) = (1 / Real.sqrt Real.pi) * Real.sqrt (35 / t) := by
    rw [show 35 / (Real.pi * t) = (35 / t) / Real.pi by ring, Real.sqrt_div (by positivity),
      div_eq_mul_inv, one_div, mul_comm]
  rw [thetaMaxPaper_def, thetaMax_def, hsqrt]
  ring

/-- Divergence `thetaMaxPaper t → -∞` as `t → +∞`, showing that the unscaled formula in the
source remark does not remain bounded as `t → ∞`. -/
theorem tendsto_thetaMaxPaper_atBot : Tendsto thetaMaxPaper atTop atBot := by
  have hsqrt_pi : 1 < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have hc_pos : 0 < (Real.sqrt Real.pi - 1) / 70 := by linarith
  have hprod_atTop : Tendsto
      (fun t : ℝ ↦ ((Real.sqrt Real.pi - 1) / 70 * t) * TauCeti.Real.erfc (Real.sqrt (35 / t)))
      atTop atTop :=
    (tendsto_id.const_mul_atTop hc_pos).atTop_mul_pos zero_lt_one
      tendsto_erfc_sqrt_thirtyfive_div_atTop
  have hbound_atBot : Tendsto
      (fun t : ℝ ↦ 1 - ((Real.sqrt Real.pi - 1) / 70 * t) *
        TauCeti.Real.erfc (Real.sqrt (35 / t)))
      atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot
      (tendsto_neg_atBot_iff.mpr hprod_atTop)
  have hle : thetaMaxPaper ≤ᶠ[atTop]
      fun t : ℝ ↦ 1 - ((Real.sqrt Real.pi - 1) / 70 * t) *
        TauCeti.Real.erfc (Real.sqrt (35 / t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hz : 0 < 35 / t := by positivity
    set x : ℝ := Real.sqrt (35 / t)
    have hx : 0 < x := Real.sqrt_pos.mpr hz
    have hx2 : x ^ 2 = 35 / t := Real.sq_sqrt hz.le
    have ht_eq : t = 35 / x ^ 2 := by rw [hx2]; field_simp
    have hpow : (35 / t) ^ (3 / 2 : ℝ) = x ^ 3 := by
      rw [← hx2, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
      norm_num
    have hei_ge : (Real.sqrt Real.pi / (2 * (35 / t) ^ (3 / 2 : ℝ))) *
        TauCeti.Real.erfc x ≤ expIntegral (-1 / 2) (35 / t) := by
      rw [expIntegral_neg_one_half hz]
      linarith [mul_pos (one_div_pos.mpr hz) (Real.exp_pos (-(35 / t)))]
    have hterm_ge : ((Real.sqrt Real.pi - 1) / 70 * t) * TauCeti.Real.erfc x ≤
        (1 - 1 / Real.sqrt Real.pi) * x * expIntegral (-1 / 2) (35 / t) := by
      have hcoeff_nonneg : 0 ≤ (1 - 1 / Real.sqrt Real.pi) * x := by
        exact mul_nonneg (sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact hsqrt_pi.le))
          (Real.sqrt_nonneg _)
      have heq : (1 - 1 / Real.sqrt Real.pi) * x *
          ((Real.sqrt Real.pi / (2 * (35 / t) ^ (3 / 2 : ℝ))) *
            TauCeti.Real.erfc x) =
          ((Real.sqrt Real.pi - 1) / 70 * t) * TauCeti.Real.erfc x := by
        rw [hpow, ht_eq]
        have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
        field_simp
        ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hei_ge hcoeff_nonneg
    rw [thetaMaxPaper_eq_thetaMax_sub ht]
    linarith [thetaMax_lt_one ht]
  exact tendsto_atBot_mono' atTop hle hbound_atBot

/-- Existence of `T > 0` such that `thetaMaxPaper t < 0` for all `t ≥ T`. -/
theorem exists_thetaMaxPaper_neg : ∃ T > 0, ∀ t ≥ T, thetaMaxPaper t < 0 := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (tendsto_atBot.mp tendsto_thetaMaxPaper_atBot (-1))
  refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  linarith [hT₀ t (le_trans (le_max_left _ _) ht)]

end

end Papers.arxiv_2504_04992
