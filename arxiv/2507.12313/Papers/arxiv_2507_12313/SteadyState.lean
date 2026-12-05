module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhanker Howlader, Sayantan Mondal,
   Prasenjit Das, "Velocity Distribution and Diffusion of an Athermal Inertial Run-and-Tumble
   Particle in a Shear-Thickening Medium", arXiv:2507.12313 (v1),
   https://arxiv.org/abs/2507.12313v1, DOI: https://doi.org/10.1103/sy7f-7mn4. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_12313/README.md.
-/

public import Papers.arxiv_2507_12313.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Steady-State Velocity Distribution `W_s(v)`

Exact quadrature integration, smoothness, ODE verification, parity, normalizability,
and velocity moments for the steady-state velocity distribution `W_s(v)` of an inertial
run-and-tumble particle in a tangent shear-thickening medium (`arXiv:2507.12313v1`,
Subsection 2a, Subsection 2c, and Section 3).

## Main declarations

* `integral_tan_div_sub_tan_sq`, `exp_neg_two_lam_integral_eq`: exact closed-form evaluation
  of the integrating-factor integral in `W_s(v)`.
* `unnormSteadyStateDist_eq_exp`, `unnormSteadyStateDist_hasDerivAt`,
  `steadyStateDist_hasDerivAt`, `steadyStateDist_solves_fp`, `steadyStateDist_unique_on_Ioo`:
  differentiability, exact derivative formula, steady-state Fokker–Planck verification, and
  uniqueness up to a scalar multiple on `(-maxVelocity sigma, maxVelocity sigma)`.
* `unnormSteadyStateDist_even`, `steadyStateDist_even`: even symmetry under `v ↦ -v`.
* `unnormSteadyStateDist_integrableOn`, `normalizationConst_pos`,
  `integral_steadyStateDist_eq_one`, `steadyState_mean_velocity_eq_zero`,
  `steadyStateMeanSqVel_eq_integral`, `steadyStateMeanSqVel_bounds`: integrability for all
  `sigma > 0` and `lam > 0`, unit normalization, vanishing mean velocity, and bounds on
  the steady-state mean-squared velocity.

## Source correspondence

* `main.tex`, Subsection `2a` (`apeqn16`–`apeqn18`):
  closed-form steady-state density `W_s(v)`, symmetry, and normalizability.
* `main.tex`, Subsection `sec2c` (`apeqn25`–`apeqn26`):
  vanishing of the stationary mean velocity `⟨v⟩_s = 0` from parity of `W_s(v)`.
* `main.tex`, Section `sec3` (`apeqn34`):
  steady-state mean-squared velocity `⟨v²⟩_s`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12313

open MeasureTheory Set

/-! ### Closed-form integrating-factor integral and exponential representation -/

private lemma trig_rational_identity {sigma v : ℝ} (hsigma : sigma ≠ 0) (hcos : Real.cos v ≠ 0) :
    (sigma ^ 2 - Real.tan v ^ 2) / (sigma ^ 2 * (1 + Real.tan v ^ 2)) =
      ((1 + sigma ^ 2) * Real.cos v ^ 2 - 1) / sigma ^ 2 := by
  have h1 : 1 + Real.tan v ^ 2 = (Real.cos v ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq, one_div]
  rw [h1, Real.tan_eq_sin_div_cos]
  have hsin2 : Real.sin v ^ 2 = 1 - Real.cos v ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq v]
  have hcos2 : Real.cos v ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  field_simp [hsigma, hcos2]
  nlinarith [hsin2]

/-- Closed-form antiderivative of `tan(v) / (sigma² - tan²(v))` on
`(-maxVelocity sigma, maxVelocity sigma)` (for `0 < sigma`):
`∫_0^v tan(v') / (sigma² - tan²(v')) dv'`
`= -(1 / (2 * (1 + sigma²))) * log((sigma² - tan²(v)) / (sigma² * (1 + tan²(v))))`. -/
theorem integral_tan_div_sub_tan_sq {sigma v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    ∫ v' in (0 : ℝ)..v, Real.tan v' / (sigma ^ 2 - Real.tan v' ^ 2) =
      -(1 / (2 * (1 + sigma ^ 2))) *
        Real.log ((sigma ^ 2 - Real.tan v ^ 2) / (sigma ^ 2 * (1 + Real.tan v ^ 2))) := by
  let F : ℝ → ℝ := fun u ↦
    -(1 / (2 * (1 + sigma ^ 2))) *
      Real.log ((sigma ^ 2 - Real.tan u ^ 2) / (sigma ^ 2 * (1 + Real.tan u ^ 2)))
  have hF0 : F 0 = 0 := by
    simp [F, div_self (pow_ne_zero 2 hsigma.ne')]
  have hF_eq : EqOn F (fun u ↦
      -(1 / (2 * (1 + sigma ^ 2))) *
        Real.log (((1 + sigma ^ 2) * Real.cos u ^ 2 - 1) / sigma ^ 2))
      (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := by
    intro u hu
    have hcos : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hu.1,
       lt_trans hu.2 (maxVelocity_lt_half_pi sigma)⟩).ne'
    simp only [F, trig_rational_identity hsigma.ne' hcos]
  have hderiv : ∀ u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
      HasDerivAt F (Real.tan u / (sigma ^ 2 - Real.tan u ^ 2)) u := by
    intro u hu
    have hcos : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hu.1,
       lt_trans hu.2 (maxVelocity_lt_half_pi sigma)⟩).ne'
    have hsub : 0 < sigma ^ 2 - Real.tan u ^ 2 := sub_tan_sq_pos_of_mem_Ioo hu
    have htan1 : 0 < 1 + Real.tan u ^ 2 := by positivity
    have harg_pos : 0 < ((1 + sigma ^ 2) * Real.cos u ^ 2 - 1) / sigma ^ 2 := by
      rw [← trig_rational_identity hsigma.ne' hcos]
      exact div_pos hsub (mul_pos (sq_pos_of_pos hsigma) htan1)
    have hcos_at : HasDerivAt (fun x ↦ Real.cos x ^ 2) (2 * Real.cos u * (-Real.sin u)) u := by
      have hc := Real.hasDerivAt_cos u
      convert hc.mul hc using 1
      · ext x; simp [sq]
      · ring
    have hnum_at : HasDerivAt (fun x ↦ ((1 + sigma ^ 2) * Real.cos x ^ 2 - 1) / sigma ^ 2)
        (((1 + sigma ^ 2) * (2 * Real.cos u * (-Real.sin u))) / sigma ^ 2) u :=
      ((hcos_at.const_mul (1 + sigma ^ 2)).sub_const 1).div_const (sigma ^ 2)
    have hlog_at := (hnum_at.log harg_pos.ne').const_mul (-(1 / (2 * (1 + sigma ^ 2))))
    have hF_nhds : F =ᶠ[nhds u] fun x ↦
        -(1 / (2 * (1 + sigma ^ 2))) *
          Real.log (((1 + sigma ^ 2) * Real.cos x ^ 2 - 1) / sigma ^ 2) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hF_eq
    refine (hlog_at.congr_of_eventuallyEq hF_nhds).congr_deriv ?_
    have h1s : 1 + sigma ^ 2 ≠ 0 := by positivity
    have hsub_ne : sigma ^ 2 - Real.tan u ^ 2 ≠ 0 := hsub.ne'
    have htrig : ((1 + sigma ^ 2) * Real.cos u ^ 2 - 1) =
        (sigma ^ 2 - Real.tan u ^ 2) * Real.cos u ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      have hsin2 : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
      have hcos2 : Real.cos u ^ 2 ≠ 0 := pow_ne_zero 2 hcos
      field_simp [hcos2]
      nlinarith [hsin2]
    rw [htrig, Real.tan_eq_sin_div_cos]
    have hcos2 : Real.cos u ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    field_simp [h1s, hsigma.ne', hcos, hcos2, hsub_ne]
  have hint_sub : uIcc 0 v ⊆ Ioo (-maxVelocity sigma) (maxVelocity sigma) := by
    intro x hx
    have hvm : 0 < maxVelocity sigma := maxVelocity_pos hsigma
    rw [mem_uIcc] at hx
    rcases hx with h1 | h2
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm) h1.1, lt_of_le_of_lt h1.2 hv.2⟩
    · exact ⟨lt_of_lt_of_le hv.1 h2.1, lt_of_le_of_lt h2.2 hvm⟩
  have hcont : ContinuousOn (fun u ↦ Real.tan u / (sigma ^ 2 - Real.tan u ^ 2)) (uIcc 0 v) := by
    intro u hu
    have hu' := hint_sub hu
    have hcos : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hu'.1,
       lt_trans hu'.2 (maxVelocity_lt_half_pi sigma)⟩).ne'
    have hsub : sigma ^ 2 - Real.tan u ^ 2 ≠ 0 := (sub_tan_sq_pos_of_mem_Ioo hu').ne'
    exact ((Real.continuousAt_tan.mpr hcos).div
      (continuousAt_const.sub ((Real.continuousAt_tan.mpr hcos).pow 2)) hsub).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hderiv u (hint_sub hu)) hcont.intervalIntegrable
  simpa [F, hF0] using hint

/-- Connection between the integrating-factor expression
`(sigma² - tan²(v))⁻¹ * exp(-2 * lam * ∫_0^v tan(v') / (sigma² - tan²(v')) dv')`
and `unnormSteadyStateDist sigma lam v` on `(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem exp_neg_two_lam_integral_eq {sigma lam v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    (1 / (sigma ^ 2 - Real.tan v ^ 2)) *
        Real.exp (-2 * lam * ∫ v' in (0 : ℝ)..v, Real.tan v' / (sigma ^ 2 - Real.tan v' ^ 2)) =
      Real.rpow (sigma ^ 2) (-(lam / (1 + sigma ^ 2))) * unnormSteadyStateDist sigma lam v := by
  rw [integral_tan_div_sub_tan_sq hsigma hv, unnormSteadyStateDist_of_mem hv]
  have hsub : 0 < sigma ^ 2 - Real.tan v ^ 2 := sub_tan_sq_pos_of_mem_Ioo hv
  have htan1 : 0 < 1 + Real.tan v ^ 2 := by positivity
  have hsig2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  have h1s : 1 + sigma ^ 2 ≠ 0 := by positivity
  have hexp_arg : -2 * lam * (-(1 / (2 * (1 + sigma ^ 2))) *
      Real.log ((sigma ^ 2 - Real.tan v ^ 2) / (sigma ^ 2 * (1 + Real.tan v ^ 2)))) =
      (lam / (1 + sigma ^ 2)) *
        Real.log ((sigma ^ 2 - Real.tan v ^ 2) / (sigma ^ 2 * (1 + Real.tan v ^ 2))) := by
    field_simp [h1s]
  rw [hexp_arg, mul_comm (lam / (1 + sigma ^ 2)), ← Real.rpow_def_of_pos
    (div_pos hsub (mul_pos hsig2 htan1))]
  have hsplit : ((sigma ^ 2 - Real.tan v ^ 2) / (sigma ^ 2 * (1 + Real.tan v ^ 2))) =
      (sigma ^ 2)⁻¹ * ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) := by
    field_simp [hsig2.ne', htan1.ne']
  rw [hsplit, Real.mul_rpow (inv_nonneg.mpr hsig2.le) (div_nonneg hsub.le htan1.le),
    Real.inv_rpow hsig2.le, ← Real.rpow_neg hsig2.le]
  change (1 / (sigma ^ 2 - Real.tan v ^ 2)) *
      ((sigma ^ 2) ^ (-(lam / (1 + sigma ^ 2))) *
        ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) ^ (lam / (1 + sigma ^ 2))) =
    (sigma ^ 2) ^ (-(lam / (1 + sigma ^ 2))) *
      ((1 / (sigma ^ 2 - Real.tan v ^ 2)) *
        ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) ^ (lam / (1 + sigma ^ 2)))
  ring

/-! ### Exponential form, differentiability, ODE solution, and uniqueness -/

/-- Exponential representation of `unnormSteadyStateDist sigma lam v` on
`(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem unnormSteadyStateDist_eq_exp {sigma lam v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    unnormSteadyStateDist sigma lam v =
      Real.exp ((boundaryExponent sigma lam - 1) * Real.log (sigma ^ 2 - Real.tan v ^ 2) -
        boundaryExponent sigma lam * Real.log (1 + Real.tan v ^ 2)) := by
  rw [unnormSteadyStateDist_of_mem hv, boundaryExponent_def]
  have hsub : 0 < sigma ^ 2 - Real.tan v ^ 2 := sub_tan_sq_pos_of_mem_Ioo hv
  have htan1 : 0 < 1 + Real.tan v ^ 2 := by positivity
  rw [Real.rpow_def_of_pos (div_pos hsub htan1), Real.log_div hsub.ne' htan1.ne', one_div,
    ← Real.rpow_neg_one, Real.rpow_def_of_pos hsub, ← Real.exp_add]
  congr 1
  ring

/-- Strict positivity of `unnormSteadyStateDist sigma lam v` on
`(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem unnormSteadyStateDist_pos {sigma lam v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    0 < unnormSteadyStateDist sigma lam v := by
  rw [unnormSteadyStateDist_eq_exp hv]
  exact Real.exp_pos _

/-- Nonnegativity of `unnormSteadyStateDist sigma lam v` on all of `ℝ`. -/
theorem unnormSteadyStateDist_nonneg (sigma lam v : ℝ) :
    0 ≤ unnormSteadyStateDist sigma lam v := by
  by_cases hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)
  · exact (unnormSteadyStateDist_pos hv).le
  · simp [hv]

/-- Exact derivative of `unnormSteadyStateDist sigma lam` on
`(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem unnormSteadyStateDist_hasDerivAt {sigma lam v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    HasDerivAt (unnormSteadyStateDist sigma lam)
      ((2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) *
        ((Real.cos v ^ 2)⁻¹ - lam) * unnormSteadyStateDist sigma lam v) v := by
  have hcos : Real.cos v ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hv.1,
     lt_trans hv.2 (maxVelocity_lt_half_pi sigma)⟩).ne'
  have hsub : 0 < sigma ^ 2 - Real.tan v ^ 2 := sub_tan_sq_pos_of_mem_Ioo hv
  have htan1 : 0 < 1 + Real.tan v ^ 2 := by positivity
  have h1s : 1 + sigma ^ 2 ≠ 0 := by positivity
  have htan_at : HasDerivAt Real.tan ((Real.cos v ^ 2)⁻¹) v := by
    simpa [one_div] using Real.hasDerivAt_tan hcos
  have htan2_at : HasDerivAt (fun u ↦ Real.tan u ^ 2)
      (2 * Real.tan v * (Real.cos v ^ 2)⁻¹) v := by
    convert htan_at.mul htan_at using 1
    · ext u; simp [sq]
    · ring
  have hlog1 : HasDerivAt (fun u ↦ Real.log (sigma ^ 2 - Real.tan u ^ 2))
      (-(2 * Real.tan v * (Real.cos v ^ 2)⁻¹) / (sigma ^ 2 - Real.tan v ^ 2)) v :=
    (htan2_at.const_sub (sigma ^ 2)).log hsub.ne'
  have hlog2 : HasDerivAt (fun u ↦ Real.log (1 + Real.tan u ^ 2))
      ((2 * Real.tan v * (Real.cos v ^ 2)⁻¹) / (1 + Real.tan v ^ 2)) v :=
    (htan2_at.const_add 1).log htan1.ne'
  have hexp_at := ((hlog1.const_mul (boundaryExponent sigma lam - 1)).sub
    (hlog2.const_mul (boundaryExponent sigma lam))).exp
  have hnhds : unnormSteadyStateDist sigma lam =ᶠ[nhds v] fun u ↦
      Real.exp ((boundaryExponent sigma lam - 1) * Real.log (sigma ^ 2 - Real.tan u ^ 2) -
        boundaryExponent sigma lam * Real.log (1 + Real.tan u ^ 2)) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv) (fun _ hu ↦ unnormSteadyStateDist_eq_exp hu)
  refine (hexp_at.congr_of_eventuallyEq hnhds).congr_deriv ?_
  have hsec : 1 + Real.tan v ^ 2 = (Real.cos v ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq, one_div]
  have hcos2 : Real.cos v ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have hsub_ne : sigma ^ 2 - Real.tan v ^ 2 ≠ 0 := hsub.ne'
  have htan2_cos2 : Real.tan v ^ 2 * Real.cos v ^ 2 = 1 - Real.cos v ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, div_mul_cancel₀ _ hcos2]
    linarith [Real.sin_sq_add_cos_sq v]
  calc (((fun y ↦ (boundaryExponent sigma lam - 1) * Real.log (sigma ^ 2 - Real.tan y ^ 2)) -
          fun y ↦ boundaryExponent sigma lam * Real.log (1 + Real.tan y ^ 2)) v).exp *
        ((boundaryExponent sigma lam - 1) *
          (-(2 * Real.tan v * (Real.cos v ^ 2)⁻¹) / (sigma ^ 2 - Real.tan v ^ 2)) -
          boundaryExponent sigma lam *
            (2 * Real.tan v * (Real.cos v ^ 2)⁻¹ / (1 + Real.tan v ^ 2)))
      = ((boundaryExponent sigma lam - 1) *
          (-(2 * Real.tan v * (Real.cos v ^ 2)⁻¹) / (sigma ^ 2 - Real.tan v ^ 2)) -
          boundaryExponent sigma lam *
            (2 * Real.tan v * (Real.cos v ^ 2)⁻¹ / (1 + Real.tan v ^ 2))) *
          unnormSteadyStateDist sigma lam v := by
        rw [unnormSteadyStateDist_eq_exp hv]
        simp only [Pi.sub_apply]
        ring
    _ = (2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) *
          ((Real.cos v ^ 2)⁻¹ - lam) * unnormSteadyStateDist sigma lam v := by
        rw [hsec, boundaryExponent_def]
        field_simp [h1s, hcos2, hsub_ne]
        linear_combination Real.tan v * lam * htan2_cos2

/-- Exact derivative of the normalized steady-state velocity distribution `steadyStateDist` on
`(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem steadyStateDist_hasDerivAt {sigma lam v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    HasDerivAt (steadyStateDist sigma lam)
      ((2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) *
        ((Real.cos v ^ 2)⁻¹ - lam) * steadyStateDist sigma lam v) v := by
  have hfun : steadyStateDist sigma lam =
      fun u ↦ normalizationConst sigma lam * unnormSteadyStateDist sigma lam u := by
    ext u; exact steadyStateDist_def sigma lam u
  rw [hfun]
  convert (unnormSteadyStateDist_hasDerivAt hv).const_mul (normalizationConst sigma lam) using 1
  ring

/-- Verification that `W_s = steadyStateDist sigma lam` and
`U_s(v) = (lam / sigma) * tan(v) * W_s(v)` solve the steady-state Fokker–Planck system on
`(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem steadyStateDist_solves_fp {sigma lam v : ℝ} (hsigma : sigma ≠ 0) (hlam : lam ≠ 0)
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    steadyFpSumOperator sigma lam (steadyStateDist sigma lam)
      (fun u ↦ (lam / sigma) * Real.tan u * steadyStateDist sigma lam u) v = 0 ∧
    steadyFpDiffOperator sigma lam (steadyStateDist sigma lam)
      (fun u ↦ (lam / sigma) * Real.tan u * steadyStateDist sigma lam u) v = 0 := by
  have hcos : Real.cos v ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hv.1,
     lt_trans hv.2 (maxVelocity_lt_half_pi sigma)⟩).ne'
  have hsub_ne : sigma ^ 2 - Real.tan v ^ 2 ≠ 0 := (sub_tan_sq_pos_of_mem_Ioo hv).ne'
  have htan_at : HasDerivAt Real.tan ((Real.cos v ^ 2)⁻¹) v := by
    simpa [one_div] using Real.hasDerivAt_tan hcos
  have hWs_at := steadyStateDist_hasDerivAt (lam := lam) hv
  have hUs_at : HasDerivAt (fun u ↦ (lam / sigma) * Real.tan u * steadyStateDist sigma lam u)
      ((lam / sigma) * ((Real.cos v ^ 2)⁻¹ * steadyStateDist sigma lam v +
        Real.tan v * ((2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) *
          ((Real.cos v ^ 2)⁻¹ - lam) * steadyStateDist sigma lam v))) v := by
    have hmul := (htan_at.mul hWs_at).const_mul (lam / sigma)
    convert hmul using 1
    ext u; simp [mul_assoc]
  have hprod_W : HasDerivAt (fun u ↦ -Real.tan u * steadyStateDist sigma lam u)
      (-(Real.cos v ^ 2)⁻¹ * steadyStateDist sigma lam v +
        (-Real.tan v) * ((2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) *
          ((Real.cos v ^ 2)⁻¹ - lam) * steadyStateDist sigma lam v)) v :=
    htan_at.neg.mul hWs_at
  have hprod_U : HasDerivAt
      (fun u ↦ -Real.tan u * ((lam / sigma) * Real.tan u * steadyStateDist sigma lam u))
      (-(Real.cos v ^ 2)⁻¹ * ((lam / sigma) * Real.tan v * steadyStateDist sigma lam v) +
        (-Real.tan v) * ((lam / sigma) * ((Real.cos v ^ 2)⁻¹ * steadyStateDist sigma lam v +
          Real.tan v * ((2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) *
            ((Real.cos v ^ 2)⁻¹ - lam) * steadyStateDist sigma lam v)))) v :=
    htan_at.neg.mul hUs_at
  constructor
  · rw [steadyFpSumOperator_def, hprod_W.deriv, hUs_at.deriv]
    field_simp [hsigma, hlam]
    ring
  · rw [steadyFpDiffOperator_def, hprod_U.deriv, hWs_at.deriv]
    field_simp [hsigma, hlam, hsub_ne]
    ring

/-- Uniqueness of steady-state ODE solutions on `(-maxVelocity sigma, maxVelocity sigma)`:
any differentiable function `Ws` satisfying the steady-state ODE
`Ws'(v) = (2 * tan(v) / (sigma² - tan²(v))) * (sec²(v) - lam) * Ws(v)` on
`(-maxVelocity sigma, maxVelocity sigma)` is a constant multiple of `unnormSteadyStateDist`. -/
theorem steadyStateDist_unique_on_Ioo {sigma lam : ℝ} {Ws : ℝ → ℝ}
    (hWs : DifferentiableOn ℝ Ws (Ioo (-maxVelocity sigma) (maxVelocity sigma)))
    (hode : ∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
      deriv Ws v = (2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) *
        ((Real.cos v ^ 2)⁻¹ - lam) * Ws v) :
    ∃ C : ℝ, ∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
      Ws v = C * unnormSteadyStateDist sigma lam v := by
  let q : ℝ → ℝ := fun v ↦ Ws v / unnormSteadyStateDist sigma lam v
  have hq_diff : DifferentiableOn ℝ q (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := by
    intro v hv
    have hWs_at : DifferentiableAt ℝ Ws v := (hWs v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)
    have hU_at : DifferentiableAt ℝ (unnormSteadyStateDist sigma lam) v :=
      (unnormSteadyStateDist_hasDerivAt hv).differentiableAt
    exact (hWs_at.div hU_at (unnormSteadyStateDist_pos hv).ne').differentiableWithinAt
  have hq_zero : EqOn (deriv q) 0 (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := by
    intro v hv
    have hWs_at : DifferentiableAt ℝ Ws v := (hWs v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)
    have hU_has := unnormSteadyStateDist_hasDerivAt (lam := lam) hv
    have hU_ne : unnormSteadyStateDist sigma lam v ≠ 0 := (unnormSteadyStateDist_pos hv).ne'
    have hdiv := hWs_at.hasDerivAt.div hU_has hU_ne
    simp only [Pi.zero_apply]
    change deriv (Ws / unnormSteadyStateDist sigma lam) v = 0
    rw [hdiv.deriv, hode v hv]
    field_simp [hU_ne]
    ring
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hq_diff hq_zero
  refine ⟨C, fun v hv ↦ ?_⟩
  have hqv : Ws v / unnormSteadyStateDist sigma lam v = C := hC v hv
  exact (div_eq_iff (unnormSteadyStateDist_pos hv).ne').mp hqv

/-! ### Even symmetry and unit normalization -/

/-- Even symmetry `unnormSteadyStateDist sigma lam (-v) = unnormSteadyStateDist sigma lam v`. -/
theorem unnormSteadyStateDist_even (sigma lam v : ℝ) :
    unnormSteadyStateDist sigma lam (-v) = unnormSteadyStateDist sigma lam v := by
  by_cases hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)
  · have hneg : -v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [unnormSteadyStateDist_of_mem hneg, unnormSteadyStateDist_of_mem hv, Real.tan_neg]
    ring_nf
  · have hneg : -v ∉ Ioo (-maxVelocity sigma) (maxVelocity sigma) := fun h ↦
      hv ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [unnormSteadyStateDist_of_not_mem hneg, unnormSteadyStateDist_of_not_mem hv]

/-- Even symmetry `steadyStateDist sigma lam (-v) = steadyStateDist sigma lam v`. -/
theorem steadyStateDist_even (sigma lam v : ℝ) :
    steadyStateDist sigma lam (-v) = steadyStateDist sigma lam v := by
  rw [steadyStateDist_def, steadyStateDist_def, unnormSteadyStateDist_even]

private lemma sub_tan_ge_sub_of_mem_Ioo {sigma v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo 0 (maxVelocity sigma)) :
    maxVelocity sigma - v ≤ sigma - Real.tan v := by
  have hv_lo : -(Real.pi / 2) < v := lt_trans (neg_half_pi_lt_neg_maxVelocity sigma)
    (lt_trans (neg_lt_zero.mpr (maxVelocity_pos hsigma)) hv.1)
  have hvm_hi : maxVelocity sigma < Real.pi / 2 := maxVelocity_lt_half_pi sigma
  have hcont : ContinuousOn Real.tan (Icc v (maxVelocity sigma)) := by
    intro u hu
    have hu_mem : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨lt_of_lt_of_le hv_lo hu.1, lt_of_le_of_lt hu.2 hvm_hi⟩
    exact (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo hu_mem).ne').continuousWithinAt
  have hderiv : ∀ u ∈ Ioo v (maxVelocity sigma), HasDerivAt Real.tan ((Real.cos u ^ 2)⁻¹) u := by
    intro u hu
    have hu_mem : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨lt_trans hv_lo hu.1, lt_trans hu.2 hvm_hi⟩
    simpa [one_div] using Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo hu_mem).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tan (fun u ↦ (Real.cos u ^ 2)⁻¹)
    hv.2 hcont hderiv
  have hcos_le1 : Real.cos c ^ 2 ≤ 1 := Real.cos_sq_le_one c
  have hcos_pos : 0 < Real.cos c ^ 2 := by
    have hc_mem : c ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨lt_trans hv_lo hc.1, lt_trans hc.2 hvm_hi⟩
    exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hc_mem)
  have hsec_ge1 : 1 ≤ (Real.cos c ^ 2)⁻¹ := (one_le_inv₀ hcos_pos).mpr hcos_le1
  have hsub_pos : 0 < maxVelocity sigma - v := sub_pos.mpr hv.2
  rw [tan_maxVelocity] at hslope
  have hmul : 1 * (maxVelocity sigma - v) ≤ ((Real.cos c ^ 2)⁻¹) * (maxVelocity sigma - v) :=
    mul_le_mul_of_nonneg_right hsec_ge1 hsub_pos.le
  have hdiv : ((Real.cos c ^ 2)⁻¹) * (maxVelocity sigma - v) = sigma - Real.tan v := by
    rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
  linarith

private lemma unnormSteadyStateDist_upper_of_mem_Ioo {sigma lam v : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) (hv : v ∈ Ioo 0 (maxVelocity sigma)) :
    unnormSteadyStateDist sigma lam v ≤
      (sigma ^ 2 - Real.tan v ^ 2) ^ (boundaryExponent sigma lam - 1) := by
  let α := boundaryExponent sigma lam
  have hα_pos : 0 < α := div_pos hlam (by positivity)
  have hv_sym : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
    ⟨lt_trans (neg_lt_zero.mpr (maxVelocity_pos hsigma)) hv.1, hv.2⟩
  rw [unnormSteadyStateDist_of_mem hv_sym, ← boundaryExponent_def sigma lam]
  change (1 / (sigma ^ 2 - Real.tan v ^ 2)) *
      ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) ^ α ≤
    (sigma ^ 2 - Real.tan v ^ 2) ^ (α - 1)
  have hsub_pos : 0 < sigma ^ 2 - Real.tan v ^ 2 := sub_tan_sq_pos_of_mem_Ioo hv_sym
  have htan1_ge1 : 1 ≤ 1 + Real.tan v ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hpow1_le1 : (1 + Real.tan v ^ 2) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos htan1_ge1 (by linarith)
  have hrew : (1 / (sigma ^ 2 - Real.tan v ^ 2)) *
      ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) ^ α =
      (sigma ^ 2 - Real.tan v ^ 2) ^ (α - 1) * (1 + Real.tan v ^ 2) ^ (-α) := by
    rw [Real.div_rpow hsub_pos.le (by positivity), one_div, ← Real.rpow_neg_one,
      div_eq_mul_inv, ← Real.rpow_neg (by positivity), ← mul_assoc, ← Real.rpow_add hsub_pos]
    ring_nf
  rw [hrew]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hsub_pos.le _) hpow1_le1

private lemma measurePreserving_sub_left_real (c : ℝ) :
    MeasurePreserving (fun v : ℝ ↦ c - v) volume volume := by
  refine ⟨measurable_const.sub measurable_id, ?_⟩
  symm
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioc]
  have hpre : (fun v : ℝ ↦ c - v) ⁻¹' Ioc a b = Ico (c - b) (c - a) := by
    ext v
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  congr 1
  ring

private lemma unnormSteadyStateDist_integrableOn_half {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    IntegrableOn (unnormSteadyStateDist sigma lam) (Ioo 0 (maxVelocity sigma)) := by
  let α := boundaryExponent sigma lam
  have hα_pos : 0 < α := div_pos hlam (by positivity)
  have hvm_pos : 0 < maxVelocity sigma := maxVelocity_pos hsigma
  have haes : AEStronglyMeasurable (unnormSteadyStateDist sigma lam)
      (volume.restrict (Ioo 0 (maxVelocity sigma))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro v hv
    have hv_sym : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
      ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hv.1, hv.2⟩
    exact (unnormSteadyStateDist_hasDerivAt hv_sym).continuousAt.continuousWithinAt
  by_cases hα1 : 1 ≤ α
  · have hconst : IntegrableOn (fun _ : ℝ ↦ (2 * sigma ^ 2) ^ (α - 1))
        (Ioo 0 (maxVelocity sigma)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (unnormSteadyStateDist_nonneg sigma lam v)]
    have hv_sym : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
      ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hv.1, hv.2⟩
    have hsub_pos : 0 < sigma ^ 2 - Real.tan v ^ 2 := sub_tan_sq_pos_of_mem_Ioo hv_sym
    have hupper : sigma ^ 2 - Real.tan v ^ 2 ≤ 2 * sigma ^ 2 := by
      have hsq : 0 ≤ Real.tan v ^ 2 := sq_nonneg _
      nlinarith [sq_pos_of_pos hsigma]
    exact (unnormSteadyStateDist_upper_of_mem_Ioo hsigma hlam hv).trans
      (Real.rpow_le_rpow hsub_pos.le hupper (sub_nonneg.mpr hα1))
  · push Not at hα1
    have hrpow_id : IntegrableOn (fun y : ℝ ↦ y ^ (α - 1)) (Ioo 0 (maxVelocity sigma)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hvm_pos).mpr (by linarith)
    have hmp : MeasurePreserving (fun v : ℝ ↦ maxVelocity sigma - v) volume volume :=
      measurePreserving_sub_left_real (maxVelocity sigma)
    have hpre : (fun v : ℝ ↦ maxVelocity sigma - v) ⁻¹' Ioo 0 (maxVelocity sigma) =
        Ioo 0 (maxVelocity sigma) := by
      ext v
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
    have hrpow_shift : IntegrableOn (fun v : ℝ ↦ (maxVelocity sigma - v) ^ (α - 1))
        (Ioo 0 (maxVelocity sigma)) := by
      have hcomp := hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft _)
        (s := Ioo 0 (maxVelocity sigma)) (f := fun y : ℝ ↦ y ^ (α - 1))
      rw [hpre] at hcomp
      exact hcomp.mpr hrpow_id
    refine (hrpow_shift.const_mul (sigma ^ (α - 1))).mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (unnormSteadyStateDist_nonneg sigma lam v)]
    have hvm_sub : 0 < maxVelocity sigma - v := sub_pos.mpr hv.2
    have htan_nonneg : 0 ≤ Real.tan v := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hv.1.le
      (lt_trans hv.2 (maxVelocity_lt_half_pi sigma)).le
    have hlower : sigma * (maxVelocity sigma - v) ≤ sigma ^ 2 - Real.tan v ^ 2 := by
      have h1' := sub_tan_ge_sub_of_mem_Ioo hsigma hv
      have h2' : sigma ≤ sigma + Real.tan v := by linarith
      have hfac : sigma ^ 2 - Real.tan v ^ 2 = (sigma - Real.tan v) * (sigma + Real.tan v) := by
        ring
      rw [hfac]
      nlinarith
    have hpow_le := Real.rpow_le_rpow_of_nonpos (mul_pos hsigma hvm_sub) hlower
      (sub_nonpos.mpr hα1.le)
    rw [Real.mul_rpow hsigma.le hvm_sub.le] at hpow_le
    exact (unnormSteadyStateDist_upper_of_mem_Ioo hsigma hlam hv).trans hpow_le

/-- Integrability of `unnormSteadyStateDist sigma lam` on `(-maxVelocity sigma, maxVelocity sigma)`
for all `0 < sigma` and `0 < lam`. -/
theorem unnormSteadyStateDist_integrableOn {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    IntegrableOn (unnormSteadyStateDist sigma lam)
      (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := by
  have hvm_pos : 0 < maxVelocity sigma := maxVelocity_pos hsigma
  have hpos := unnormSteadyStateDist_integrableOn_half hsigma hlam
  have hmp : MeasurePreserving (fun v : ℝ ↦ (0 : ℝ) - v) volume volume :=
    measurePreserving_sub_left_real 0
  have hpre : (fun v : ℝ ↦ (0 : ℝ) - v) ⁻¹' Ioo 0 (maxVelocity sigma) =
      Ioo (-maxVelocity sigma) 0 := by
    ext v
    simp only [mem_preimage, mem_Ioo, zero_sub]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hneg_comp : IntegrableOn (fun v ↦ unnormSteadyStateDist sigma lam ((0 : ℝ) - v))
      (Ioo (-maxVelocity sigma) 0) := by
    have hcomp := hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft 0)
      (s := Ioo 0 (maxVelocity sigma)) (f := unnormSteadyStateDist sigma lam)
    rw [hpre] at hcomp
    exact hcomp.mpr hpos
  have hneg : IntegrableOn (unnormSteadyStateDist sigma lam) (Ioo (-maxVelocity sigma) 0) :=
    hneg_comp.congr_fun (fun v _ ↦ by
      dsimp only; rw [zero_sub]; exact unnormSteadyStateDist_even sigma lam v) measurableSet_Ioo
  have hsplit : Ioo (-maxVelocity sigma) (maxVelocity sigma) =
      Ioo (-maxVelocity sigma) 0 ∪ ({0} ∪ Ioo 0 (maxVelocity sigma)) := by
    ext v
    simp only [mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · intro hv
      rcases lt_trichotomy v 0 with hlt | rfl | hgt
      · exact Or.inl ⟨hv.1, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, hv.2⟩)
    · rintro (h1 | rfl | h2)
      · exact ⟨h1.1, lt_trans h1.2 hvm_pos⟩
      · exact ⟨neg_lt_zero.mpr hvm_pos, hvm_pos⟩
      · exact ⟨lt_trans (neg_lt_zero.mpr hvm_pos) h2.1, h2.2⟩
  rw [hsplit]
  exact hneg.union ((integrableOn_singleton (x := 0) (hx := by simp) (hfx := by simp)).union hpos)

/-- Positivity of the total unnormalized integral
`∫_{-v_m}^{v_m} unnormSteadyStateDist sigma lam v dv` for all `0 < sigma` and `0 < lam`. -/
theorem integral_unnormSteadyStateDist_pos {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
      unnormSteadyStateDist sigma lam v := by
  have hvm_pos : 0 < maxVelocity sigma := maxVelocity_pos hsigma
  have hint := unnormSteadyStateDist_integrableOn hsigma hlam
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (unnormSteadyStateDist_nonneg sigma lam)) hint,
    Measure.restrict_apply' measurableSet_Ioo]
  have hsub : Ioo (-maxVelocity sigma) (maxVelocity sigma) ⊆
      Function.support (unnormSteadyStateDist sigma lam) ∩
        Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
    fun v hv ↦ ⟨(unnormSteadyStateDist_pos hv).ne', hv⟩
  have hmeas_pos : 0 < volume (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := by
    rw [Real.volume_Ioo]
    simp [hvm_pos]
  exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)

/-- Positivity of the normalization constant `normalizationConst sigma lam` for all
`0 < sigma` and `0 < lam`. -/
theorem normalizationConst_pos {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < normalizationConst sigma lam := by
  rw [normalizationConst_def]
  exact inv_pos.mpr (integral_unnormSteadyStateDist_pos hsigma hlam)

/-- Unit normalization of the steady-state velocity probability density:
`∫_{-v_m}^{v_m} steadyStateDist sigma lam v dv = 1` for all `0 < sigma` and `0 < lam`. -/
theorem integral_steadyStateDist_eq_one {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
      steadyStateDist sigma lam v = 1 := by
  have hfun : (fun v ↦ steadyStateDist sigma lam v) =
      fun v ↦ normalizationConst sigma lam * unnormSteadyStateDist sigma lam v := by
    ext v; exact steadyStateDist_def sigma lam v
  rw [hfun, integral_const_mul, normalizationConst_def,
    inv_mul_cancel₀ (integral_unnormSteadyStateDist_pos hsigma hlam).ne']

/-! ### Stationary velocity moments (`⟨v⟩_s = 0` and `0 < ⟨v²⟩_s < v_m²`) -/

/-- Vanishing of the stationary mean velocity `∫_{-v_m}^{v_m} v * W_s(v) dv = 0` by parity
of `W_s(v)`. -/
theorem steadyState_mean_velocity_eq_zero {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
      v * steadyStateDist sigma lam v = 0 := by
  have hint_W : IntegrableOn (steadyStateDist sigma lam)
      (Ioo (-maxVelocity sigma) (maxVelocity sigma)) :=
    (unnormSteadyStateDist_integrableOn hsigma hlam).const_mul _
  have hint_vW : IntegrableOn (fun v ↦ v * steadyStateDist sigma lam v)
      (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := by
    refine hint_W.bdd_mul (c := maxVelocity sigma) ?_ ?_
    · exact continuous_id.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hv.1.le, hv.2.le⟩
  have hmp : MeasurePreserving (fun v : ℝ ↦ (0 : ℝ) - v) volume volume :=
    measurePreserving_sub_left_real 0
  have hpre : (fun v : ℝ ↦ (0 : ℝ) - v) ⁻¹' Ioo (-maxVelocity sigma) (maxVelocity sigma) =
      Ioo (-maxVelocity sigma) (maxVelocity sigma) := by
    ext v
    simp only [mem_preimage, mem_Ioo, zero_sub]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hneg_eq : ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
      v * steadyStateDist sigma lam v =
      ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
        (-v) * steadyStateDist sigma lam (-v) := by
    have hcomp := hmp.setIntegral_preimage_emb (measurableEmbedding_subLeft 0)
      (fun v ↦ v * steadyStateDist sigma lam v) (Ioo (-maxVelocity sigma) (maxVelocity sigma))
    rw [hpre] at hcomp
    simpa only [zero_sub] using hcomp.symm
  have hodd : ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
      (-v) * steadyStateDist sigma lam (-v) =
      -(∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
        v * steadyStateDist sigma lam v) := by
    have hpt : (fun v ↦ (-v) * steadyStateDist sigma lam (-v)) =
        fun v ↦ -(v * steadyStateDist sigma lam v) := by
      ext v
      rw [steadyStateDist_even]
      ring
    rw [hpt, integral_neg]
  linarith

/-- Simplification of the steady-state mean-squared velocity `steadyStateMeanSqVel` using unit
normalization of `W_s(v)`. -/
theorem steadyStateMeanSqVel_eq_integral {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    steadyStateMeanSqVel sigma lam =
      ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
        v ^ 2 * steadyStateDist sigma lam v := by
  rw [steadyStateMeanSqVel_def, integral_steadyStateDist_eq_one hsigma hlam, div_one]

/-- Strict bounds `0 < ⟨v²⟩_s < (maxVelocity sigma)²` on the steady-state mean-squared velocity
for all `0 < sigma` and `0 < lam`. -/
theorem steadyStateMeanSqVel_bounds {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < steadyStateMeanSqVel sigma lam ∧
      steadyStateMeanSqVel sigma lam < (maxVelocity sigma) ^ 2 := by
  rw [steadyStateMeanSqVel_eq_integral hsigma hlam]
  have hvm_pos : 0 < maxVelocity sigma := maxVelocity_pos hsigma
  have hN_pos : 0 < normalizationConst sigma lam := normalizationConst_pos hsigma hlam
  have hint_W : IntegrableOn (steadyStateDist sigma lam)
      (Ioo (-maxVelocity sigma) (maxVelocity sigma)) :=
    (unnormSteadyStateDist_integrableOn hsigma hlam).const_mul _
  have hint_v2W : IntegrableOn (fun v ↦ v ^ 2 * steadyStateDist sigma lam v)
      (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := by
    refine hint_W.bdd_mul (c := (maxVelocity sigma) ^ 2) ?_ ?_
    · exact (continuous_id.pow 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [Real.norm_of_nonneg (sq_nonneg v)]
      have habs : |v| ≤ maxVelocity sigma := abs_le.mpr ⟨hv.1.le, hv.2.le⟩
      nlinarith [abs_nonneg v, sq_abs v]
  constructor
  · rw [integral_pos_iff_support_of_nonneg_ae ?_ hint_v2W,
      Measure.restrict_apply' measurableSet_Ioo]
    · have hsub : Ioo 0 (maxVelocity sigma) ⊆
          Function.support (fun v ↦ v ^ 2 * steadyStateDist sigma lam v) ∩
            Ioo (-maxVelocity sigma) (maxVelocity sigma) := by
        intro v hv
        have hv_sym : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
          ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hv.1, hv.2⟩
        refine ⟨?_, hv_sym⟩
        rw [Function.mem_support, steadyStateDist_def]
        exact mul_ne_zero (pow_ne_zero 2 hv.1.ne')
          (mul_ne_zero hN_pos.ne' (unnormSteadyStateDist_pos hv_sym).ne')
      have hmeas_pos : 0 < volume (Ioo 0 (maxVelocity sigma)) := by
        rw [Real.volume_Ioo]
        simp [hvm_pos]
      exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)
    · filter_upwards with v
      exact mul_nonneg (sq_nonneg v)
        (mul_nonneg hN_pos.le (unnormSteadyStateDist_nonneg sigma lam v))
  · have hint_diff : IntegrableOn
        (fun v ↦ ((maxVelocity sigma) ^ 2 - v ^ 2) * steadyStateDist sigma lam v)
        (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := by
      have hsub_fun : (fun v ↦ ((maxVelocity sigma) ^ 2 - v ^ 2) * steadyStateDist sigma lam v) =
          fun v ↦ (maxVelocity sigma) ^ 2 * steadyStateDist sigma lam v -
            v ^ 2 * steadyStateDist sigma lam v := by
        ext v; ring
      rw [hsub_fun]
      exact (hint_W.const_mul _).sub hint_v2W
    have hdiff_pos : 0 < ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
        ((maxVelocity sigma) ^ 2 - v ^ 2) * steadyStateDist sigma lam v := by
      rw [integral_pos_iff_support_of_nonneg_ae ?_ hint_diff,
        Measure.restrict_apply' measurableSet_Ioo]
      · have hsub : Ioo 0 (maxVelocity sigma) ⊆
            Function.support (fun v ↦ ((maxVelocity sigma) ^ 2 - v ^ 2) *
              steadyStateDist sigma lam v) ∩ Ioo (-maxVelocity sigma) (maxVelocity sigma) := by
          intro v hv
          have hv_sym : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
            ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hv.1, hv.2⟩
          refine ⟨?_, hv_sym⟩
          rw [Function.mem_support, steadyStateDist_def]
          have hsq_pos : 0 < (maxVelocity sigma) ^ 2 - v ^ 2 := by nlinarith [hv.1, hv.2]
          exact mul_ne_zero hsq_pos.ne'
            (mul_ne_zero hN_pos.ne' (unnormSteadyStateDist_pos hv_sym).ne')
        have hmeas_pos : 0 < volume (Ioo 0 (maxVelocity sigma)) := by
          rw [Real.volume_Ioo]
          simp [hvm_pos]
        exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have habs : |v| ≤ maxVelocity sigma := abs_le.mpr ⟨hv.1.le, hv.2.le⟩
        have hsq_nn : 0 ≤ (maxVelocity sigma) ^ 2 - v ^ 2 := by
          nlinarith [abs_nonneg v, sq_abs v]
        exact mul_nonneg hsq_nn
          (mul_nonneg hN_pos.le (unnormSteadyStateDist_nonneg sigma lam v))
    have hlin : ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
        ((maxVelocity sigma) ^ 2 - v ^ 2) * steadyStateDist sigma lam v =
        (maxVelocity sigma) ^ 2 -
          ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
            v ^ 2 * steadyStateDist sigma lam v := by
      have hsub_fun : (fun v ↦ ((maxVelocity sigma) ^ 2 - v ^ 2) * steadyStateDist sigma lam v) =
          fun v ↦ (maxVelocity sigma) ^ 2 * steadyStateDist sigma lam v -
            v ^ 2 * steadyStateDist sigma lam v := by
        ext v; ring
      rw [hsub_fun, integral_sub (hint_W.const_mul _) hint_v2W, integral_const_mul,
        integral_steadyStateDist_eq_one hsigma hlam, mul_one]
    linarith

end Papers.arxiv_2507_12313
end
