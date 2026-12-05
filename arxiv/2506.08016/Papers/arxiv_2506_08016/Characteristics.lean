/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Andrei Stan, "Stratified
   equatorial flows in cylindrical coordinates with surface tension", arXiv:2506.08016,
   https://arxiv.org/abs/2506.08016, DOI: https://doi.org/10.1007/s00605-024-02007-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Hyperbolic Characteristics and Exact Stratified Azimuthal Velocity and Pressure

This module formalizes the characteristic integration and exact velocity-pressure formulas in
Section 3 (up to the dynamic boundary conditions) of *Stratified equatorial flows in cylindrical
coordinates with surface tension* (`arXiv:2506.08016v1`):

1. **Hyperbolic characteristic curves**: defines the characteristic parameter endpoint `charTime`,
   radial trajectory `charR`, polar trajectory `charTheta`, and general two-parameter radial
   characteristic family `charRGen`, proving the second-order ODE `r''(s) = r(s)`, exponential-ratio
   representation of `tanh`, global agreement of `charTime θ` with `Real.artanh (Real.sin θ)`, the
   characteristic ODE system, conservation of the first integral `r(s) cos θ(s) = r cos θ`,
   endpoint inversion identities on `(-π / 2, π / 2)`, smoothness, and two-sided radial annulus
   bounds `r cos θ ≤ charR r θ s ≤ r`.
2. **Exact stratified azimuthal velocity and pressure**: defines the exact steady azimuthal
   velocity `azimuthalVelocity`, the auxiliary stratified integral `stratifiedH`, the polar
   pressure integration function `pressureConst`, and the exact stratified pressure
   `azimuthalPressure`, establishing joint continuity of `stratifiedH`, `azimuthalVelocity`, and
   `azimuthalPressure` on `(0, ∞) × (-π / 2, π / 2)` together with exact formulas for `∂_θ H`,
   `∂_θ \widetilde{C}`, `∂_r p`, and `∂_θ p`.

## Main declarations

- `Papers.arxiv_2506_08016.charTime`, `Papers.arxiv_2506_08016.charR`,
  `Papers.arxiv_2506_08016.charTheta`, `Papers.arxiv_2506_08016.charRGen`
- `Papers.arxiv_2506_08016.hasDerivAt_charRGen`,
  `Papers.arxiv_2506_08016.deriv_deriv_charRGen_eq_self`,
  `Papers.arxiv_2506_08016.charR_eq_charRGen`,
  `Papers.arxiv_2506_08016.tanh_eq_exp_two_mul_sub_one_div`,
  `Papers.arxiv_2506_08016.charTheta_eq_arcsin_exp`,
  `Papers.arxiv_2506_08016.charTime_eq_artanh_sin`
- `Papers.arxiv_2506_08016.hasDerivAt_charR`,
  `Papers.arxiv_2506_08016.hasDerivAt_charTheta`,
  `Papers.arxiv_2506_08016.charR_mul_cos_charTheta`,
  `Papers.arxiv_2506_08016.hasDerivAt_charR_mul_cos_charTheta`
- `Papers.arxiv_2506_08016.hasDerivAt_charTime`,
  `Papers.arxiv_2506_08016.contDiffOn_charTime`,
  `Papers.arxiv_2506_08016.contDiff_charTheta`,
  `Papers.arxiv_2506_08016.contDiff_charR`,
  `Papers.arxiv_2506_08016.mul_cos_le_charR`,
  `Papers.arxiv_2506_08016.charR_le_self`
- `Papers.arxiv_2506_08016.azimuthalVelocity`, `Papers.arxiv_2506_08016.stratifiedH`,
  `Papers.arxiv_2506_08016.mul_integral_deriv_rho_char_eq_stratifiedH`,
  `Papers.arxiv_2506_08016.pressureConst`, `Papers.arxiv_2506_08016.azimuthalPressure`,
  `Papers.arxiv_2506_08016.azimuthalPressure_eq_add_pressureConst`
- `Papers.arxiv_2506_08016.continuousOn_deriv_rho_theta`,
  `Papers.arxiv_2506_08016.hasDerivAt_stratifiedH_theta`,
  `Papers.arxiv_2506_08016.integral_deriv_stratifiedH_theta`,
  `Papers.arxiv_2506_08016.continuousOn_stratifiedH`,
  `Papers.arxiv_2506_08016.hasDerivAt_pressureConst`,
  `Papers.arxiv_2506_08016.hasDerivAt_azimuthalPressure_r`,
  `Papers.arxiv_2506_08016.hasDerivAt_azimuthalPressure_theta`,
  `Papers.arxiv_2506_08016.continuousOn_azimuthalVelocity`,
  `Papers.arxiv_2506_08016.continuousOn_azimuthalPressure`

## Source correspondence

Corresponds to `formatul_revistei.tex` (lines 221–324):
- `\label{eq:15}`: `hasDerivAt_charR`, `hasDerivAt_charTheta`
- `\label{eq:17}`: `charRGen`, `hasDerivAt_charRGen`, `deriv_deriv_charRGen_eq_self`,
  `charR_eq_charRGen`
- `\label{eq:18}`: `tanh_eq_exp_two_mul_sub_one_div`, `charTheta_eq_arcsin_exp`
- `\label{rcos constant}`, `\label{eq:20}`: `hasDerivAt_charR_mul_cos_charTheta`,
  `charR_mul_cos_charTheta`
- `\label{eq:19}`: `charTime`, `charR`, `charTheta`, `charTime_eq_artanh_sin`,
  `hasDerivAt_charTime`, `tanh_charTime`, `cosh_charTime`, `charTheta_charTime`, `charR_charTime`
- `\label{eq:21}`: `azimuthalVelocity`, `azimuthalVelocity_eq_add_stratifiedH`,
  `continuousOn_azimuthalVelocity`
- `\label{eq:22}`: `hasDerivAt_azimuthalPressure_r`
- `\label{eq:23}`: `hasDerivAt_azimuthalPressure_theta`
- `\label{eq:24}`: `azimuthalPressure_eq_add_pressureConst`
- `\label{eq:25}`: `stratifiedH`, `mul_integral_deriv_rho_char_eq_stratifiedH`,
  `continuousOn_stratifiedH`
- `\label{eq:26}`, `\label{eq:27}`: `hasDerivAt_stratifiedH_theta`
- `\label{eq:28}`: `integral_deriv_stratifiedH_theta`
- `\label{eq:29}`, `\label{eq:30}`: `pressureConst`, `hasDerivAt_pressureConst`
- `\label{eq:31}`: `azimuthalPressure`, `continuousOn_azimuthalPressure`

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2506_08016

/-! ### Hyperbolic Characteristic Curves -/

/-- Characteristic parameter endpoint `s_0(θ) := (1 / 2) \ln((1 + \sin θ) / (1 - \sin θ))`. -/
def charTime (θ : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + Real.sin θ) / (1 - Real.sin θ))

theorem charTime_def (θ : ℝ) :
    charTime θ = (1 / 2) * Real.log ((1 + Real.sin θ) / (1 - Real.sin θ)) := by rfl

/-- Radial characteristic curve `\widetilde{r}(s) := r \cos θ \cosh s`. -/
def charR (r θ s : ℝ) : ℝ :=
  r * Real.cos θ * Real.cosh s

theorem charR_def (r θ s : ℝ) : charR r θ s = r * Real.cos θ * Real.cosh s := by rfl

/-- Polar characteristic curve `\widetilde{θ}(s) := \arcsin(\tanh s)`. -/
def charTheta (s : ℝ) : ℝ :=
  Real.arcsin (Real.tanh s)

theorem charTheta_def (s : ℝ) : charTheta s = Real.arcsin (Real.tanh s) := by rfl

/-- General two-parameter radial characteristic solution `c₁ e^s + c₂ e^{-s}` of `r''(s) = r(s)`. -/
def charRGen (c₁ c₂ s : ℝ) : ℝ :=
  c₁ * Real.exp s + c₂ * Real.exp (-s)

theorem charRGen_def (c₁ c₂ s : ℝ) :
    charRGen c₁ c₂ s = c₁ * Real.exp s + c₂ * Real.exp (-s) := by rfl

/-- First derivative `c₁ e^s - c₂ e^{-s}` of the general radial characteristic family. -/
theorem hasDerivAt_charRGen (c₁ c₂ s : ℝ) :
    HasDerivAt (charRGen c₁ c₂) (c₁ * Real.exp s - c₂ * Real.exp (-s)) s := by
  have h1 : HasDerivAt (fun s' ↦ c₁ * Real.exp s') (c₁ * Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_mul c₁
  have h2 : HasDerivAt (fun s' ↦ c₂ * Real.exp (-s')) (-(c₂ * Real.exp (-s))) s := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul c₂
  refine (h1.fun_add h2).congr_of_eventuallyEq
    (EventuallyEq.of_eq (funext fun s' ↦ charRGen_def c₁ c₂ s')) |>.congr_deriv (by ring)

/-- The general radial characteristic family solves the second-order ODE `r''(s) = r(s)`. -/
theorem deriv_deriv_charRGen_eq_self (c₁ c₂ s : ℝ) :
    deriv (deriv (charRGen c₁ c₂)) s = charRGen c₁ c₂ s := by
  have hd1 : deriv (charRGen c₁ c₂) = fun s' ↦ c₁ * Real.exp s' - c₂ * Real.exp (-s') :=
    funext fun s' ↦ (hasDerivAt_charRGen c₁ c₂ s').deriv
  rw [hd1]
  have h1 : HasDerivAt (fun s' ↦ c₁ * Real.exp s') (c₁ * Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_mul c₁
  have h2 : HasDerivAt (fun s' ↦ c₂ * Real.exp (-s')) (-(c₂ * Real.exp (-s))) s := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul c₂
  simpa [charRGen, sub_neg_eq_add] using (h1.fun_sub h2).deriv

/-- Specialization `c₁ = c₂ = r cos θ / 2` recovers `charR r θ s = r cos θ cosh s`. -/
theorem charR_eq_charRGen (r θ s : ℝ) :
    charR r θ s = charRGen (r * Real.cos θ / 2) (r * Real.cos θ / 2) s := by
  rw [charR, charRGen, Real.cosh_eq]
  ring

/-- Exponential-ratio representation `tanh s = (e^{2 s} - 1) / (e^{2 s} + 1)`. -/
theorem tanh_eq_exp_two_mul_sub_one_div (s : ℝ) :
    Real.tanh s = (Real.exp (2 * s) - 1) / (Real.exp (2 * s) + 1) := by
  have hexp2 : Real.exp s * Real.exp s = Real.exp (2 * s) := by
    rw [← Real.exp_add, two_mul]
  have hexp_neg : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.tanh_eq, ← mul_div_mul_left _ _ (Real.exp_ne_zero s), mul_sub, mul_add, hexp2, hexp_neg]

/-- Exponential-ratio representation `\widetilde{θ}(s) = \arcsin((e^{2 s} - 1) / (e^{2 s} + 1))` of
the polar characteristic curve. -/
theorem charTheta_eq_arcsin_exp (s : ℝ) :
    charTheta s = Real.arcsin ((Real.exp (2 * s) - 1) / (Real.exp (2 * s) + 1)) := by
  rw [charTheta, tanh_eq_exp_two_mul_sub_one_div]

/-- `charTime θ` agrees globally with `Real.artanh (Real.sin θ)`. -/
theorem charTime_eq_artanh_sin (θ : ℝ) : charTime θ = Real.artanh (Real.sin θ) := by
  simpa [charTime] using (Real.artanh_eq_half_log (Real.sin_mem_Icc θ)).symm

@[simp, grind =]
theorem charTime_zero : charTime 0 = 0 := by
  simp [charTime]

@[simp, grind =]
theorem charTheta_zero : charTheta 0 = 0 := by
  simp [charTheta]

@[simp, grind =]
theorem charR_zero (r θ : ℝ) : charR r θ 0 = r * Real.cos θ := by
  simp [charR]

/-- For every `s : ℝ`, the polar characteristic `charTheta s` stays in `(-π / 2, π / 2)`. -/
theorem charTheta_mem_Ioo (s : ℝ) :
    charTheta s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · exact Real.neg_pi_div_two_lt_arcsin.mpr (Real.neg_one_lt_tanh s)
  · exact Real.arcsin_lt_pi_div_two.mpr (Real.tanh_lt_one s)

@[simp, grind =]
theorem sin_charTheta (s : ℝ) : Real.sin (charTheta s) = Real.tanh s := by
  exact Real.sin_arcsin (Real.neg_one_lt_tanh s).le (Real.tanh_lt_one s).le

private lemma sqrt_one_sub_tanh_sq (s : ℝ) :
    Real.sqrt (1 - Real.tanh s ^ 2) = (Real.cosh s)⁻¹ := by
  have hcosh : 0 < Real.cosh s := Real.cosh_pos s
  have hsq : 1 - Real.tanh s ^ 2 = ((Real.cosh s)⁻¹) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hcosh.ne'),
      Real.cosh_sq_sub_sinh_sq, inv_pow, one_div]
  rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hcosh.le)]

@[simp, grind =]
theorem cos_charTheta (s : ℝ) : Real.cos (charTheta s) = (Real.cosh s)⁻¹ := by
  rw [charTheta, Real.cos_arcsin, sqrt_one_sub_tanh_sq]

/-- First characteristic ODE `\widetilde{r}'(s) = \widetilde{r}(s) \sin \widetilde{θ}(s)`. -/
theorem hasDerivAt_charR (r θ s : ℝ) :
    HasDerivAt (charR r θ) (charR r θ s * Real.sin (charTheta s)) s := by
  have hcosh_ne : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have heq : charR r θ s * Real.sin (charTheta s) = r * Real.cos θ * Real.sinh s := by
    rw [charR, sin_charTheta, Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [heq]
  exact (Real.hasDerivAt_cosh s).const_mul (r * Real.cos θ)

private lemma hasDerivAt_tanh_inv_cosh_sq (s : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh s ^ 2)⁻¹) s := by
  have hcosh_ne : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hquot := (Real.hasDerivAt_sinh s).fun_div (Real.hasDerivAt_cosh s) hcosh_ne
  have hfn : (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh :=
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  rw [hfn] at hquot
  refine hquot.congr_deriv ?_
  have h1 := Real.cosh_sq_sub_sinh_sq s
  rw [inv_eq_one_div, div_eq_div_iff (pow_ne_zero 2 hcosh_ne) (pow_ne_zero 2 hcosh_ne)]
  nlinarith

/-- Second characteristic ODE `\widetilde{θ}'(s) = \cos \widetilde{θ}(s)`. -/
theorem hasDerivAt_charTheta (s : ℝ) :
    HasDerivAt charTheta (Real.cos (charTheta s)) s := by
  have hcosh : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have harcsin := Real.hasDerivAt_arcsin (Real.neg_one_lt_tanh s).ne' (Real.tanh_lt_one s).ne
  have hcomp : HasDerivAt charTheta (1 / √(1 - Real.tanh s ^ 2) * (Real.cosh s ^ 2)⁻¹) s :=
    harcsin.comp s (hasDerivAt_tanh_inv_cosh_sq s)
  refine hcomp.congr_deriv ?_
  rw [cos_charTheta, sqrt_one_sub_tanh_sq]
  field_simp

/-- Simp-normal-form first integral `\widetilde{r}(s) (\cosh s)⁻¹ = r \cos θ`. -/
@[simp, grind =]
theorem charR_mul_inv_cosh (r θ s : ℝ) :
    charR r θ s * (Real.cosh s)⁻¹ = r * Real.cos θ := by
  have hcosh : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  rw [charR, mul_assoc, mul_inv_cancel₀ hcosh, mul_one]

/-- First integral `\widetilde{r}(s) \cos \widetilde{θ}(s) = r \cos θ` along every characteristic
curve. -/
@[grind =]
theorem charR_mul_cos_charTheta (r θ s : ℝ) :
    charR r θ s * Real.cos (charTheta s) = r * Real.cos θ := by
  rw [cos_charTheta, charR_mul_inv_cosh]

/-- Vanishing derivative `(d / ds)(\widetilde{r}(s) \cos \widetilde{θ}(s)) = 0`. -/
theorem hasDerivAt_charR_mul_cos_charTheta (r θ s : ℝ) :
    HasDerivAt (fun s' ↦ charR r θ s' * Real.cos (charTheta s')) 0 s := by
  simpa only [charR_mul_cos_charTheta] using hasDerivAt_const s (r * Real.cos θ)

private lemma sin_mem_Ioo_of_mem_Ioo {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin θ ∈ Set.Ioo (-1) 1 := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hsq : Real.sin θ ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcos]
  exact ⟨by nlinarith [sq_nonneg (Real.sin θ + 1)], by nlinarith [sq_nonneg (Real.sin θ - 1)]⟩

/-- Derivative `s_0'(θ) = (\cos θ)⁻¹` on `(-π / 2, π / 2)`. -/
theorem hasDerivAt_charTime {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt charTime (Real.cos θ)⁻¹ θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hsin := sin_mem_Ioo_of_mem_Ioo hθ
  have h1 : 0 < 1 + Real.sin θ := by linarith [hsin.1]
  have h2 : 0 < 1 - Real.sin θ := by linarith [hsin.2]
  have hd1 : HasDerivAt (fun θ' ↦ Real.log (1 + Real.sin θ'))
      (Real.cos θ / (1 + Real.sin θ)) θ :=
    ((Real.hasDerivAt_sin θ).const_add 1).log h1.ne'
  have hd2 : HasDerivAt (fun θ' ↦ Real.log (1 - Real.sin θ'))
      (-Real.cos θ / (1 - Real.sin θ)) θ := by
    simpa using ((hasDerivAt_const θ (1 : ℝ)).fun_sub (Real.hasDerivAt_sin θ)).log h2.ne'
  have hcomb := (hd1.fun_sub hd2).const_mul (1 / 2 : ℝ)
  have heq : charTime =ᶠ[𝓝 θ]
      fun θ' ↦ (1 / 2) * (Real.log (1 + Real.sin θ') - Real.log (1 - Real.sin θ')) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with θ' hθ'
    have hs' := sin_mem_Ioo_of_mem_Ioo hθ'
    rw [charTime, Real.log_div (by linarith [hs'.1]) (by linarith [hs'.2])]
  refine (hcomb.congr_of_eventuallyEq heq).congr_deriv ?_
  have hsq : (1 + Real.sin θ) * (1 - Real.sin θ) = Real.cos θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcos_ne : Real.cos θ ≠ 0 := hcos.ne'
  rw [div_sub_div _ _ h1.ne' h2.ne', hsq]
  field_simp
  ring

/-- `tanh (charTime θ) = sin θ` for `θ ∈ (-π / 2, π / 2)`. -/
@[simp]
theorem tanh_charTime {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.tanh (charTime θ) = Real.sin θ := by
  rw [charTime_eq_artanh_sin]
  exact Real.tanh_artanh (sin_mem_Ioo_of_mem_Ioo hθ)

/-- `cosh (charTime θ) = (cos θ)⁻¹` for `θ ∈ (-π / 2, π / 2)`. -/
@[simp]
theorem cosh_charTime {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cosh (charTime θ) = (Real.cos θ)⁻¹ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  rw [charTime_eq_artanh_sin, Real.cosh_artanh (sin_mem_Ioo_of_mem_Ioo hθ)]
  have hsq : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsq, Real.sqrt_sq hcos.le, one_div]

/-- Terminal polar angle `\widetilde{θ}(s_0(θ)) = θ` for `θ ∈ (-π / 2, π / 2)`. -/
@[simp]
theorem charTheta_charTime {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    charTheta (charTime θ) = θ := by
  rw [charTheta, tanh_charTime hθ, Real.arcsin_sin hθ.1.le hθ.2.le]

/-- Terminal radius `\widetilde{r}(s_0(θ)) = r` for `θ ∈ (-π / 2, π / 2)`. -/
@[simp]
theorem charR_charTime (r : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    charR r θ (charTime θ) = r := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  rw [charR, cosh_charTime hθ, mul_assoc, mul_inv_cancel₀ hcos, mul_one]

/-- Smoothness of `charTime` on the equatorial strip `(-π / 2, π / 2)`. -/
theorem contDiffOn_charTime {n : WithTop ℕ∞} :
    ContDiffOn ℝ n charTime (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro θ hθ
  have hsin := sin_mem_Ioo_of_mem_Ioo hθ
  have hquot : 0 < (1 + Real.sin θ) / (1 - Real.sin θ) :=
    div_pos (by linarith [hsin.1]) (by linarith [hsin.2])
  have h1 : ContDiffAt ℝ n (fun θ' ↦ (1 + Real.sin θ') / (1 - Real.sin θ')) θ :=
    (contDiffAt_const.add Real.contDiff_sin.contDiffAt).div
      (contDiffAt_const.sub Real.contDiff_sin.contDiffAt) (by linarith [hsin.2])
  exact (contDiffAt_const.mul ((Real.contDiffAt_log.mpr hquot.ne').comp θ h1)).contDiffWithinAt

/-- Smoothness of `charTheta` on `ℝ`. -/
theorem contDiff_charTheta {n : WithTop ℕ∞} : ContDiff ℝ n charTheta := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have htanh : ContDiff ℝ n Real.tanh := by
    have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
  exact (Real.contDiffAt_arcsin (Real.neg_one_lt_tanh s).ne' (Real.tanh_lt_one s).ne).comp s
    htanh.contDiffAt

/-- Continuity of `charTheta` on `ℝ`. -/
theorem continuous_charTheta : Continuous charTheta :=
  (contDiff_charTheta (n := 1)).continuous

/-- Smoothness of the radial characteristic trajectory `s ↦ charR r θ s` on `ℝ`. -/
theorem contDiff_charR {n : WithTop ℕ∞} (r θ : ℝ) : ContDiff ℝ n (charR r θ) :=
  contDiff_const.mul Real.contDiff_cosh

/-- Continuity of the radial characteristic trajectory `s ↦ charR r θ s` on `ℝ`. -/
theorem continuous_charR (r θ : ℝ) : Continuous (charR r θ) :=
  (contDiff_charR (n := 1) r θ).continuous

/-- Lower radial characteristic bound `r cos θ ≤ charR r θ s` for `r > 0` and
`θ ∈ (-π / 2, π / 2)`. -/
theorem mul_cos_le_charR {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (s : ℝ) :
    r * Real.cos θ ≤ charR r θ s := by
  have hrcos : 0 ≤ r * Real.cos θ := mul_nonneg hr.le (Real.cos_pos_of_mem_Ioo hθ).le
  simpa [charR] using mul_le_mul_of_nonneg_left (Real.one_le_cosh s) hrcos

/-- Positivity `0 < charR r θ s` of the radial characteristic trajectory for `r > 0` and
`θ ∈ (-π / 2, π / 2)`. -/
theorem charR_pos {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (s : ℝ) :
    0 < charR r θ s :=
  (mul_pos hr (Real.cos_pos_of_mem_Ioo hθ)).trans_le (mul_cos_le_charR hr hθ s)

/-- Upper radial characteristic bound `charR r θ s ≤ r` for `r > 0`, `θ ∈ (-π / 2, π / 2)`, and
`s ∈ [[0, charTime θ]]`. -/
theorem charR_le_self {r θ s : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hs : s ∈ Set.uIcc 0 (charTime θ)) :
    charR r θ s ≤ r := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have habs : |s| ≤ |charTime θ| := by
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.mpr ⟨by linarith [abs_nonneg (charTime θ)],
        h2.trans (le_abs_self (charTime θ))⟩
    · exact abs_le.mpr ⟨(neg_abs_le (charTime θ)).trans h1,
        by linarith [abs_nonneg (charTime θ)]⟩
  have hcosh : Real.cosh s ≤ Real.cosh (charTime θ) := Real.cosh_le_cosh.mpr habs
  calc charR r θ s = r * Real.cos θ * Real.cosh s := by rfl
    _ ≤ r * Real.cos θ * Real.cosh (charTime θ) :=
        mul_le_mul_of_nonneg_left hcosh (mul_pos hr hcos).le
    _ = r := charR_charTime r hθ

/-! ### Exact Azimuthal Velocity and Exact Pressure -/

/-- Exact steady stratified azimuthal velocity `w(r, θ)` determined by equatorial flux profile
`F(x) = \mathcal{Z}(x, 0)` and density `ρ(r, θ)`. -/
def azimuthalVelocity (Ω g : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  -(Ω * r * Real.cos θ) / 2 +
    (1 / (2 * ρ r θ * Ω)) *
      (F (r * Real.cos θ) / (r * Real.cos θ) +
        g * ∫ s in (0 : ℝ)..charTime θ, deriv (ρ (charR r θ s)) (charTheta s))

theorem azimuthalVelocity_def (Ω g : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (r θ : ℝ) :
    azimuthalVelocity Ω g ρ F r θ =
      -(Ω * r * Real.cos θ) / 2 +
        (1 / (2 * ρ r θ * Ω)) *
          (F (r * Real.cos θ) / (r * Real.cos θ) +
            g * ∫ s in (0 : ℝ)..charTime θ, deriv (ρ (charR r θ s)) (charTheta s)) := by rfl

/-- Auxiliary stratified integral
`H(y, θ) := ∫_0^{s_0(θ)} g ∂_θ ρ(y cosh s, \widetilde{θ}(s)) ds`. -/
def stratifiedH (g : ℝ) (ρ : ℝ → ℝ → ℝ) (y θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..charTime θ, g * deriv (ρ (y * Real.cosh s)) (charTheta s)

theorem stratifiedH_def (g : ℝ) (ρ : ℝ → ℝ → ℝ) (y θ : ℝ) :
    stratifiedH g ρ y θ =
      ∫ s in (0 : ℝ)..charTime θ, g * deriv (ρ (y * Real.cosh s)) (charTheta s) := by rfl

@[simp, grind =]
theorem stratifiedH_zero_right (g : ℝ) (ρ : ℝ → ℝ → ℝ) (y : ℝ) :
    stratifiedH g ρ y 0 = 0 := by
  simp [stratifiedH]

/-- The scaled characteristic density-gradient integral equals `stratifiedH g ρ (r * cos θ) θ`. -/
theorem mul_integral_deriv_rho_char_eq_stratifiedH (g : ℝ) (ρ : ℝ → ℝ → ℝ) (r θ : ℝ) :
    g * (∫ s in (0 : ℝ)..charTime θ, deriv (ρ (charR r θ s)) (charTheta s)) =
      stratifiedH g ρ (r * Real.cos θ) θ := by
  rw [stratifiedH, ← intervalIntegral.integral_const_mul]
  rfl

/-- Representation of `azimuthalVelocity` in terms of `stratifiedH g ρ (r * cos θ) θ`. -/
theorem azimuthalVelocity_eq_add_stratifiedH (Ω g : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (r θ : ℝ) :
    azimuthalVelocity Ω g ρ F r θ =
      -(Ω * r * Real.cos θ) / 2 +
        (1 / (2 * ρ r θ * Ω)) *
          (F (r * Real.cos θ) / (r * Real.cos θ) + stratifiedH g ρ (r * Real.cos θ) θ) := by
  rw [azimuthalVelocity, mul_integral_deriv_rho_char_eq_stratifiedH]

/-- Polar pressure integration function `\widetilde{C}(θ)` normalized by `\widetilde{C}(0) = p₀`. -/
def pressureConst (g a p₀ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (θ : ℝ) : ℝ :=
  p₀ - (∫ ξ in (0 : ℝ)..θ, Real.tan ξ * F (a * Real.cos ξ)) -
    a * ∫ ξ in (0 : ℝ)..θ, Real.sin ξ * stratifiedH g ρ (a * Real.cos ξ) ξ

theorem pressureConst_def (g a p₀ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (θ : ℝ) :
    pressureConst g a p₀ ρ F θ =
      p₀ - (∫ ξ in (0 : ℝ)..θ, Real.tan ξ * F (a * Real.cos ξ)) -
        a * ∫ ξ in (0 : ℝ)..θ, Real.sin ξ * stratifiedH g ρ (a * Real.cos ξ) ξ := by rfl

@[simp, grind =]
theorem pressureConst_zero (g a p₀ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) :
    pressureConst g a p₀ ρ F 0 = p₀ := by
  simp [pressureConst]

/-- Exact stratified azimuthal pressure `p(r, θ)` normalized by `p(a, 0) = p₀`. -/
def azimuthalPressure (g a p₀ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  p₀ - g * (∫ ξ in a..r, ρ ξ θ) +
    (∫ y in (a * Real.cos θ)..(r * Real.cos θ), (F y / y + stratifiedH g ρ y θ)) -
    (∫ ξ in (0 : ℝ)..θ, Real.tan ξ * F (a * Real.cos ξ)) -
    a * ∫ ξ in (0 : ℝ)..θ, Real.sin ξ * stratifiedH g ρ (a * Real.cos ξ) ξ

theorem azimuthalPressure_def (g a p₀ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (r θ : ℝ) :
    azimuthalPressure g a p₀ ρ F r θ =
      p₀ - g * (∫ ξ in a..r, ρ ξ θ) +
        (∫ y in (a * Real.cos θ)..(r * Real.cos θ), (F y / y + stratifiedH g ρ y θ)) -
        (∫ ξ in (0 : ℝ)..θ, Real.tan ξ * F (a * Real.cos ξ)) -
        a * ∫ ξ in (0 : ℝ)..θ, Real.sin ξ * stratifiedH g ρ (a * Real.cos ξ) ξ := by rfl

/-- Decomposition of `azimuthalPressure` into radial and characteristic integrals plus
`pressureConst` (`\widetilde{C}(θ)`). -/
theorem azimuthalPressure_eq_add_pressureConst (g a p₀ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (r θ : ℝ) :
    azimuthalPressure g a p₀ ρ F r θ =
      -g * (∫ ξ in a..r, ρ ξ θ) +
        (∫ y in (a * Real.cos θ)..(r * Real.cos θ), (F y / y + stratifiedH g ρ y θ)) +
        pressureConst g a p₀ ρ F θ := by
  rw [azimuthalPressure, pressureConst]
  ring

@[simp, grind =]
theorem azimuthalPressure_at_bottom_equator (g a p₀ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) :
    azimuthalPressure g a p₀ ρ F a 0 = p₀ := by
  simp [azimuthalPressure]

/-! ### Regularity and Partial Derivatives of Velocity and Pressure -/

private lemma hasDerivAt_partial_fst_of_contDiffOn {f : ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 (Function.uncurry f) O) {r θ : ℝ} (hmem : (r, θ) ∈ O) :
    HasDerivAt (fun r' ↦ f r' θ) (fderiv ℝ (Function.uncurry f) (r, θ) (1, 0)) r := by
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (r, θ)) (r, θ) :=
    ((hf.contDiffAt (hO.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
  exact hF.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))

private lemma hasDerivAt_partial_snd_of_contDiffOn {f : ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 (Function.uncurry f) O) {r θ : ℝ} (hmem : (r, θ) ∈ O) :
    HasDerivAt (f r) (fderiv ℝ (Function.uncurry f) (r, θ) (0, 1)) θ := by
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (r, θ)) (r, θ) :=
    ((hf.contDiffAt (hO.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
  exact hF.comp_hasDerivAt θ ((hasDerivAt_const θ r).prodMk (hasDerivAt_id θ))

private lemma hasDerivAt_integral_of_continuousOn {f : ℝ → ℝ} {W : Set ℝ} {a x : ℝ}
    (hW : IsOpen W) (hWconv : Convex ℝ W) (ha : a ∈ W) (hx : x ∈ W) (hf : ContinuousOn f W) :
    HasDerivAt (fun u ↦ ∫ y in a..u, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hWconv.ordConnected.uIcc_subset ha hx)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hW x hx)
    (hf.continuousAt (hW.mem_nhds hx))

/-- Joint continuity of the polar partial derivative `(r, θ) ↦ ∂_θ ρ(r, θ)` on
`(0, ∞) × (-π / 2, π / 2)` for `C¹` density `ρ`. -/
theorem continuousOn_deriv_rho_theta {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (ρ q.1) q.2)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  set U := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hfderiv : ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ρ) q (0, 1)) U :=
    (hρ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact hfderiv.congr fun q hq ↦ (hasDerivAt_partial_snd_of_contDiffOn hU hρ hq).deriv

/-- Polar partial derivative `∂_θ H(y, θ) = (g / cos θ) ∂_θ ρ(y / cos θ, θ)` for `y > 0` and
`θ ∈ (-π / 2, π / 2)`. -/
theorem hasDerivAt_stratifiedH_theta (g : ℝ) {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    {y θ : ℝ} (hy : 0 < y) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (stratifiedH g ρ y) ((g / Real.cos θ) * deriv (ρ (y / Real.cos θ)) θ) θ := by
  have hdρ := continuousOn_deriv_rho_theta hρ
  have hpath : Continuous fun s : ℝ ↦ (y * Real.cosh s, charTheta s) :=
    (continuous_const.mul Real.continuous_cosh).prodMk continuous_charTheta
  have hmem : ∀ s : ℝ, (y * Real.cosh s, charTheta s) ∈
      Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun s ↦
    ⟨mul_pos hy (Real.cosh_pos s), charTheta_mem_Ioo s⟩
  have hφ : Continuous fun s : ℝ ↦ g * deriv (ρ (y * Real.cosh s)) (charTheta s) :=
    continuous_const.mul (hdρ.comp_continuous hpath hmem)
  have hftc := (hφ.integral_hasStrictDerivAt 0 (charTime θ)).hasDerivAt
  have hcomp := hftc.comp θ (hasDerivAt_charTime hθ)
  refine hcomp.congr_deriv ?_
  rw [cosh_charTime hθ, charTheta_charTime hθ, ← div_eq_mul_inv y (Real.cos θ)]
  ring

/-- Change-of-variables identity `∫_{a cos θ}^{r cos θ} (g / cos θ) ∂_θ ρ(y / cos θ, θ) dy =
∫_a^r g ∂_θ ρ(ξ, θ) dξ` for `θ ∈ (-π / 2, π / 2)`. -/
theorem integral_deriv_stratifiedH_theta (g a r : ℝ) (ρ : ℝ → ℝ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (∫ y in (a * Real.cos θ)..(r * Real.cos θ),
        (g / Real.cos θ) * deriv (ρ (y / Real.cos θ)) θ) =
      ∫ ξ in a..r, g * deriv (ρ ξ) θ := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hrew : (fun y ↦ (g / Real.cos θ) * deriv (ρ (y / Real.cos θ)) θ) =
      fun y ↦ (Real.cos θ)⁻¹ * (g * deriv (ρ (y / Real.cos θ)) θ) := by
    ext y; ring
  rw [hrew, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.inv_smul_integral_comp_div (fun ξ ↦ g * deriv (ρ ξ) θ) (Real.cos θ),
    mul_div_cancel_right₀ a hcos, mul_div_cancel_right₀ r hcos]

private lemma continuousOn_intervalIntegral_of_continuousOn {U : Set (ℝ × ℝ)} {W : Set ℝ}
    (hU : IsOpen U) (hW : Convex ℝ W) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ U) (hu₂ : ContinuousOn u₂ U)
    (hu₁W : ∀ q ∈ U, u₁ q ∈ W) (hu₂W : ∀ q ∈ U, u₂ q ∈ W)
    {Ψ : (ℝ × ℝ) → ℝ → ℝ} (hΨ : ContinuousOn (Function.uncurry Ψ) (U ×ˢ W)) :
    ContinuousOn (fun q ↦ ∫ y in u₁ q..u₂ q, Ψ q y) U := by
  set S := U ×ˢ ([[(0 : ℝ), 1]] : Set ℝ)
  have hfst : ContinuousOn (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) S := continuous_fst.continuousOn
  have hsnd : ContinuousOn (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) S := continuous_snd.continuousOn
  have hlin : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ (u₂ p.1 - u₁ p.1) * p.2 + u₁ p.1) S :=
    (((hu₂.sub hu₁).comp hfst fun _ hp ↦ hp.1).mul hsnd).add (hu₁.comp hfst fun _ hp ↦ hp.1)
  have hmem : ∀ p ∈ S, (p.1, (u₂ p.1 - u₁ p.1) * p.2 + u₁ p.1) ∈ U ×ˢ W := by
    rintro ⟨q, t⟩ ⟨hq, ht0⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using ht0
    refine ⟨hq, ?_⟩
    have hcomb : (1 - t) * u₁ q + t * u₂ q ∈ W := by
      simpa [smul_eq_mul] using
        hW (hu₁W q hq) (hu₂W q hq) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hcomb using 1
    ring
  have hK : ContinuousOn
      (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) ↦ Ψ q ((u₂ q - u₁ q) * t + u₁ q)) S :=
    hΨ.comp (hfst.prodMk hlin) hmem
  have hint : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, Ψ q ((u₂ q - u₁ q) * t + u₁ q)) U :=
    contDiffOn_zero.mp ((contDiffOn_zero.mpr hK).parametric_intervalIntegral hU)
  refine ((hu₂.sub hu₁).mul hint).congr fun q _ ↦ ?_
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (Ψ q) (u₂ q - u₁ q) (u₁ q)
  simpa [smul_eq_mul, zero_mul, one_mul, sub_add_cancel] using hsub.symm

/-- Joint continuity of `stratifiedH g ρ` on `(0, ∞) × (-π / 2, π / 2)` for `C¹` density `ρ`. -/
theorem continuousOn_stratifiedH (g : ℝ) {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
    ContinuousOn (Function.uncurry (stratifiedH g ρ))
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  set U := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hdρ := continuousOn_deriv_rho_theta hρ
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 * Real.cosh p.2, charTheta p.2)) :=
    ((continuous_fst.comp continuous_fst).mul (Real.continuous_cosh.comp continuous_snd)).prodMk
      (continuous_charTheta.comp continuous_snd)
  have hΨ : ContinuousOn
      (Function.uncurry fun (q : ℝ × ℝ) (s : ℝ) ↦ g * deriv (ρ (q.1 * Real.cosh s)) (charTheta s))
      (U ×ˢ (Set.univ : Set ℝ)) :=
    continuousOn_const.mul (hdρ.comp hmap.continuousOn fun p hp ↦
      ⟨mul_pos hp.1.1 (Real.cosh_pos p.2), charTheta_mem_Ioo p.2⟩)
  exact continuousOn_intervalIntegral_of_continuousOn hU convex_univ continuousOn_const
    ((contDiffOn_charTime (n := 1)).continuousOn.comp continuous_snd.continuousOn fun _ hq ↦ hq.2)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hΨ

private lemma continuousOn_stratifiedH_comp {α : Type*} [TopologicalSpace α] (g : ℝ)
    {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    {u v : α → ℝ} {s : Set α} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (huv : ∀ x ∈ s, u x ∈ Set.Ioi 0 ∧ v x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContinuousOn (fun x ↦ stratifiedH g ρ (u x) (v x)) s :=
  ((continuousOn_stratifiedH g hρ).comp (hu.prodMk hv) huv).congr fun _ _ ↦ by
    simp only [Function.comp_apply, Function.uncurry_apply_pair]

private lemma hasDerivAt_integral_from_const_param {Φ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {u' θ₀ : ℝ}
    {V W : Set ℝ} (hV : IsOpen V) (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hθ₀ : θ₀ ∈ V) (huW : u θ₀ ∈ W)
    (hΦcont : ContinuousOn Φ.uncurry (V ×ˢ W)) (hu : HasDerivAt u u' θ₀) :
    HasDerivAt (fun θ ↦ ∫ y in u θ₀..u θ, Φ θ y) (Φ θ₀ (u θ₀) * u') θ₀ := by
  set c := u θ₀
  have hslice₀ : ContinuousOn (Φ θ₀) W :=
    hΦcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hθ₀, hy⟩
  have hmain : HasDerivAt (fun θ ↦ ∫ y in c..u θ, Φ θ₀ y) (Φ θ₀ c * u') θ₀ :=
    (hasDerivAt_integral_of_continuousOn hW hWconv huW huW hslice₀).comp θ₀ hu
  have hrem : HasDerivAt (fun θ ↦ ∫ y in c..u θ, (Φ θ y - Φ θ₀ y)) 0 θ₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    simp only [c, intervalIntegral.integral_same, sub_zero, smul_zero]
    intro ε hε
    obtain ⟨M, hM⟩ := hu.isBigO_sub.bound
    set K := max M 1
    have hKpos : 0 < K := lt_max_of_lt_right zero_lt_one
    set η := ε / (2 * K)
    have hη : 0 < η := div_pos hε (mul_pos zero_lt_two hKpos)
    have hcontAt : ContinuousAt Φ.uncurry (θ₀, c) :=
      hΦcont.continuousAt ((hV.prod hW).mem_nhds ⟨hθ₀, huW⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcontAt η hη
    have hu_close : ∀ᶠ θ in 𝓝 θ₀, |u θ - c| < δ := by
      simpa [Real.dist_eq, c] using hu.continuousAt.eventually (Metric.ball_mem_nhds c hδ)
    filter_upwards [Metric.ball_mem_nhds θ₀ hδ, hu_close, hM] with θ hθδ huδ hlip
    have hbound : ∀ y ∈ Ι c (u θ), ‖Φ θ y - Φ θ₀ y‖ ≤ 2 * η := by
      intro y hy
      have hy_dist : dist y c < δ := by
        rw [Real.dist_eq]
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · calc |y - c| = y - c := abs_of_nonneg (by linarith)
            _ ≤ u θ - c := by linarith
            _ ≤ |u θ - c| := le_abs_self _
            _ < δ := huδ
        · calc |y - c| = c - y := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
            _ ≤ c - u θ := by linarith
            _ ≤ |u θ - c| := by rw [abs_sub_comm]; exact le_abs_self _
            _ < δ := huδ
      have hd1 : dist (θ, y) (θ₀, c) < δ := by
        rw [Prod.dist_eq]
        exact max_lt hθδ hy_dist
      have hd2 : dist (θ₀, y) (θ₀, c) < δ := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hδ hy_dist
      have hb1 := hball hd1
      have hb2 := hball hd2
      simp only [Function.uncurry, Real.dist_eq] at hb1 hb2
      rw [Real.norm_eq_abs]
      linarith [abs_sub_le (Φ θ y) (Φ θ₀ c) (Φ θ₀ y), abs_sub_comm (Φ θ₀ y) (Φ θ₀ c)]
    calc ‖∫ y in c..u θ, (Φ θ y - Φ θ₀ y)‖
        ≤ (2 * η) * |u θ - c| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ (2 * η) * (K * ‖θ - θ₀‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |u θ - c| = ‖u θ - u θ₀‖ := (Real.norm_eq_abs _).symm
            _ ≤ M * ‖θ - θ₀‖ := hlip
            _ ≤ K * ‖θ - θ₀‖ := mul_le_mul_of_nonneg_right (le_max_left M 1) (norm_nonneg _)
      _ = ε * ‖θ - θ₀‖ := by
          have hKne : K ≠ 0 := hKpos.ne'
          simp only [η]
          field_simp
  have heq : (fun θ ↦ ∫ y in c..u θ, Φ θ y) =ᶠ[𝓝 θ₀]
      fun θ ↦ (∫ y in c..u θ, Φ θ₀ y) + ∫ y in c..u θ, (Φ θ y - Φ θ₀ y) := by
    have hu_mem : ∀ᶠ θ in 𝓝 θ₀, u θ ∈ W := hu.continuousAt.preimage_mem_nhds (hW.mem_nhds huW)
    filter_upwards [hV.mem_nhds hθ₀, hu_mem] with θ hθ huθ
    have hsubW : Set.uIcc c (u θ) ⊆ W := hWconv.ordConnected.uIcc_subset huW huθ
    have hi₀ : IntervalIntegrable (Φ θ₀) volume c (u θ) := (hslice₀.mono hsubW).intervalIntegrable
    have hi₁ : IntervalIntegrable (Φ θ) volume c (u θ) :=
      ((hΦcont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hθ, hy⟩).mono hsubW).intervalIntegrable
    rw [← intervalIntegral.integral_add hi₀ (hi₁.sub hi₀)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  simpa using (hmain.fun_add hrem).congr_of_eventuallyEq heq

private lemma hasDerivAt_parametric_intervalIntegral
    {Φ Φ' : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ} {u₁' u₂' θ₀ : ℝ} {V W : Set ℝ}
    (hV : IsOpen V) (hW : IsOpen W) (hWconv : Convex ℝ W) (hθ₀ : θ₀ ∈ V)
    (hu₁W : u₁ θ₀ ∈ W) (hu₂W : u₂ θ₀ ∈ W)
    (hΦcont : ContinuousOn Φ.uncurry (V ×ˢ W))
    (hΦderiv : ∀ θ ∈ V, ∀ y ∈ W, HasDerivAt (fun θ' ↦ Φ θ' y) (Φ' θ y) θ)
    (hΦ'cont : ContinuousOn Φ'.uncurry (V ×ˢ W))
    (hu₁ : HasDerivAt u₁ u₁' θ₀) (hu₂ : HasDerivAt u₂ u₂' θ₀) :
    HasDerivAt (fun θ ↦ ∫ y in u₁ θ..u₂ θ, Φ θ y)
      (Φ θ₀ (u₂ θ₀) * u₂' - Φ θ₀ (u₁ θ₀) * u₁' +
        ∫ y in u₁ θ₀..u₂ θ₀, Φ' θ₀ y) θ₀ := by
  set c₁ := u₁ θ₀
  set c₂ := u₂ θ₀
  have hseg : [[c₁, c₂]] ⊆ W := hWconv.ordConnected.uIcc_subset hu₁W hu₂W
  have hmid_fderiv : HasFDerivAt (fun θ ↦ ∫ y in c₁..c₂, Φ θ y)
      (∫ y in c₁..c₂, fderiv ℝ (fun θ ↦ Φ θ y) θ₀) θ₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (hV.mem_nhds hθ₀)
      (hΦcont.mono (Set.prod_mono Set.Subset.rfl hseg))
      (fun y hy θ hθ ↦ (hΦderiv θ hθ y (hseg hy)).differentiableAt.differentiableWithinAt) ?_
    have hclm : ContinuousOn
        (fun p : ℝ × ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Φ' p.1 p.2))
        (V ×ˢ [[c₁, c₂]]) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn
        (hΦ'cont.mono (Set.prod_mono Set.Subset.rfl hseg))
    exact hclm.congr fun p hp ↦ (hΦderiv p.1 hp.1 p.2 (hseg hp.2)).hasFDerivAt.fderiv
  have hmid : HasDerivAt (fun θ ↦ ∫ y in c₁..c₂, Φ θ y) (∫ y in c₁..c₂, Φ' θ₀ y) θ₀ := by
    refine hmid_fderiv.hasDerivAt.congr_deriv ?_
    have hint_clm : IntervalIntegrable (fun y ↦ fderiv ℝ (fun θ ↦ Φ θ y) θ₀) volume c₁ c₂ := by
      have hc : ContinuousOn (fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Φ' θ₀ y))
          [[c₁, c₂]] :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn
          ((hΦ'cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy ↦ ⟨hθ₀, hy⟩).mono hseg)
      exact (hc.congr fun y hy ↦
        (hΦderiv θ₀ hθ₀ y (hseg hy)).hasFDerivAt.fderiv).intervalIntegrable
    rw [ContinuousLinearMap.intervalIntegral_apply hint_clm 1]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [(hΦderiv θ₀ hθ₀ y (hseg hy)).hasFDerivAt.fderiv]
      simp
  have hlow := (hasDerivAt_integral_from_const_param hV hW hWconv hθ₀ hu₁W hΦcont hu₁).fun_neg
  have hup := hasDerivAt_integral_from_const_param hV hW hWconv hθ₀ hu₂W hΦcont hu₂
  have heq : (fun θ ↦ ∫ y in u₁ θ..u₂ θ, Φ θ y) =ᶠ[𝓝 θ₀]
      fun θ ↦ -(∫ y in c₁..u₁ θ, Φ θ y) + (∫ y in c₁..c₂, Φ θ y) + ∫ y in c₂..u₂ θ, Φ θ y := by
    have hu₁_mem := hu₁.continuousAt.preimage_mem_nhds (hW.mem_nhds hu₁W)
    have hu₂_mem := hu₂.continuousAt.preimage_mem_nhds (hW.mem_nhds hu₂W)
    filter_upwards [hV.mem_nhds hθ₀, hu₁_mem, hu₂_mem] with θ hθ h1 h2
    have hslice : ContinuousOn (Φ θ) W :=
      hΦcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hθ, hy⟩
    have hi1 : IntervalIntegrable (Φ θ) volume (u₁ θ) c₁ :=
      (hslice.mono (hWconv.ordConnected.uIcc_subset h1 hu₁W)).intervalIntegrable
    have hi2 : IntervalIntegrable (Φ θ) volume c₁ c₂ := (hslice.mono hseg).intervalIntegrable
    have hi3 : IntervalIntegrable (Φ θ) volume c₂ (u₂ θ) :=
      (hslice.mono (hWconv.ordConnected.uIcc_subset hu₂W h2)).intervalIntegrable
    rw [← intervalIntegral.integral_symm c₁ (u₁ θ),
      intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  refine ((hlow.fun_add hmid).fun_add hup).congr_of_eventuallyEq heq |>.congr_deriv ?_
  ring

/-- Derivative `\widetilde{C}'(θ) = -tan θ F(a cos θ) - a sin θ H(a cos θ, θ)` of `pressureConst`
for `a > 0`, `θ ∈ (-π / 2, π / 2)`, continuous `F`, and `C¹` density `ρ`. -/
theorem hasDerivAt_pressureConst (g p₀ : ℝ) {a : ℝ} {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ} (ha : 0 < a)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (pressureConst g a p₀ ρ F)
      (-Real.tan θ * F (a * Real.cos θ) -
        a * Real.sin θ * stratifiedH g ρ (a * Real.cos θ) θ) θ := by
  set V := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have h0V : (0 : ℝ) ∈ V := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : ContinuousOn Real.sin V := Real.continuous_sin.continuousOn
  have hcos : ContinuousOn Real.cos V := Real.continuous_cos.continuousOn
  have htan : ContinuousOn Real.tan V :=
    (hsin.div₀ hcos fun ξ hξ ↦ (Real.cos_pos_of_mem_Ioo hξ).ne').congr
      fun ξ _ ↦ Real.tan_eq_sin_div_cos ξ
  have hacos : ContinuousOn (fun ξ ↦ a * Real.cos ξ) V :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hF_acos : ContinuousOn (fun ξ ↦ F (a * Real.cos ξ)) V :=
    (hF.comp hacos fun ξ hξ ↦ mul_pos ha (Real.cos_pos_of_mem_Ioo hξ)).congr
      fun _ _ ↦ by simp only [Function.comp_apply]
  have hc1 : ContinuousOn (fun ξ ↦ Real.tan ξ * F (a * Real.cos ξ)) V := htan.mul hF_acos
  have hc2 : ContinuousOn (fun ξ ↦ Real.sin ξ * stratifiedH g ρ (a * Real.cos ξ) ξ) V :=
    hsin.mul (continuousOn_stratifiedH_comp g hρ hacos (continuousOn_id' V)
      fun ξ hξ ↦ ⟨mul_pos ha (Real.cos_pos_of_mem_Ioo hξ), hξ⟩)
  have hd1 := hasDerivAt_integral_of_continuousOn isOpen_Ioo (convex_Ioo _ _) h0V hθ hc1
  have hd2 := hasDerivAt_integral_of_continuousOn isOpen_Ioo (convex_Ioo _ _) h0V hθ hc2
  have hcomb := ((hasDerivAt_const θ p₀).fun_sub hd1).fun_sub (hd2.fun_const_smul a)
  refine (hcomb.congr_of_eventuallyEq (EventuallyEq.of_eq (funext fun θ' ↦ ?_))).congr_deriv ?_
  · simp only [smul_eq_mul]
    exact pressureConst_def g a p₀ ρ F θ'
  · rw [smul_eq_mul, zero_sub, neg_mul, ← mul_assoc]

/-- Radial partial derivative `∂_r p = -g ρ(r, θ) + F(r cos θ) / r + cos θ H(r cos θ, θ)` of
`azimuthalPressure`. -/
theorem hasDerivAt_azimuthalPressure_r (g p₀ : ℝ) {a : ℝ} {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (ha : 0 < a)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun r' ↦ azimuthalPressure g a p₀ ρ F r' θ)
      (-g * ρ r θ + F (r * Real.cos θ) / r +
        Real.cos θ * stratifiedH g ρ (r * Real.cos θ) θ) r := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hρ_slice : ContinuousOn (fun ξ ↦ ρ ξ θ) (Set.Ioi 0) :=
    (hρ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun ξ hξ ↦ ⟨hξ, hθ⟩).congr fun _ _ ↦ by
        simp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]
  have hd1 := hasDerivAt_integral_of_continuousOn isOpen_Ioi (convex_Ioi 0) ha hr hρ_slice
  set ψ : ℝ → ℝ := fun y ↦ F y / y + stratifiedH g ρ y θ
  have hψ : ContinuousOn ψ (Set.Ioi 0) :=
    ((hF.div₀ (continuousOn_id' (Set.Ioi 0)) fun y hy ↦ hy.ne').add
      (continuousOn_stratifiedH_comp g hρ (continuousOn_id' (Set.Ioi 0)) continuousOn_const
        fun y hy ↦ ⟨hy, hθ⟩)).congr fun _ _ ↦ by simp only [ψ, Pi.add_apply]
  have hd2_inner := hasDerivAt_integral_of_continuousOn isOpen_Ioi (convex_Ioi 0)
    (mul_pos ha hcos) (mul_pos hr hcos) hψ
  have hd2 := hd2_inner.scomp r ((hasDerivAt_id' r).mul_const (Real.cos θ))
  have hconst := hasDerivAt_const r (pressureConst g a p₀ ρ F θ)
  have hfull := ((hd1.fun_const_smul (-g)).fun_add hd2).fun_add hconst
  refine (hfull.congr_of_eventuallyEq (EventuallyEq.of_eq (funext fun r' ↦ ?_))).congr_deriv ?_
  · simp only [Function.comp_apply, smul_eq_mul]
    exact azimuthalPressure_eq_add_pressureConst g a p₀ ρ F r' θ
  · simp only [ψ, smul_eq_mul]
    generalize stratifiedH g ρ (r * Real.cos θ) θ = H_r,
      F (r * Real.cos θ) = F_r, Real.cos θ = c at hcos ⊢
    have hc : c ≠ 0 := hcos.ne'
    field_simp
    ring

/-- Polar partial derivative `∂_θ p = -tan θ [F(r cos θ) + r cos θ H(r cos θ, θ)]` of
`azimuthalPressure`. -/
theorem hasDerivAt_azimuthalPressure_theta (g p₀ : ℝ) {a : ℝ} {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (ha : 0 < a)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (azimuthalPressure g a p₀ ρ F r)
      (-Real.tan θ * (F (r * Real.cos θ) + r * Real.cos θ * stratifiedH g ρ (r * Real.cos θ) θ))
      θ := by
  set V := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hsub_ar : [[a, r]] ⊆ Set.Ioi 0 := (convex_Ioi 0).ordConnected.uIcc_subset ha hr
  have hρ_swap : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ q.2 q.1) (V ×ˢ Set.Ioi 0) :=
    hρ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ ⟨hq.2, hq.1⟩
  have hd_rho_int : HasDerivAt (fun θ' ↦ ∫ ξ in a..r, ρ ξ θ') (∫ ξ in a..r, deriv (ρ ξ) θ) θ := by
    have htau := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_Ioo.prod isOpen_Ioi)
      hρ_swap (x₀ := θ) (a := a) (b := r)
      (fun q hq ↦ ⟨Set.mem_singleton_iff.mp hq.1 ▸ hθ, hsub_ar hq.2⟩)).2
    refine htau.congr_deriv (intervalIntegral.integral_congr fun ξ hξ ↦ ?_)
    have hmem : (θ, ξ) ∈ V ×ˢ Set.Ioi 0 := ⟨hθ, hsub_ar hξ⟩
    have hd := hasDerivAt_partial_fst_of_contDiffOn (isOpen_Ioo.prod isOpen_Ioi)
      (f := fun θ' ξ' ↦ ρ ξ' θ') hρ_swap hmem
    exact hd.deriv.symm
  set Φ : ℝ → ℝ → ℝ := fun θ' y ↦ F y / y + stratifiedH g ρ y θ'
  set Φ' : ℝ → ℝ → ℝ := fun θ' y ↦ (g / Real.cos θ') * deriv (ρ (y / Real.cos θ')) θ'
  have hsnd_V : ContinuousOn (fun q : ℝ × ℝ ↦ q.2) (V ×ˢ Set.Ioi (0 : ℝ)) :=
    continuous_snd.continuousOn
  have hfst_V : ContinuousOn (fun q : ℝ × ℝ ↦ q.1) (V ×ˢ Set.Ioi (0 : ℝ)) :=
    continuous_fst.continuousOn
  have hF_V : ContinuousOn (fun q : ℝ × ℝ ↦ F q.2) (V ×ˢ Set.Ioi 0) :=
    (hF.comp hsnd_V fun _ hq ↦ hq.2).congr fun _ _ ↦ by simp only [Function.comp_apply]
  have hΦcont : ContinuousOn Φ.uncurry (V ×ˢ Set.Ioi 0) :=
    ((hF_V.div₀ hsnd_V fun _ hq ↦ hq.2.ne').add
      (continuousOn_stratifiedH_comp g hρ hsnd_V hfst_V fun _ hq ↦ ⟨hq.2, hq.1⟩)).congr
      fun _ _ ↦ by simp only [Φ, Function.uncurry_def, Pi.add_apply]
  have hΦderiv : ∀ θ' ∈ V, ∀ y ∈ Set.Ioi 0, HasDerivAt (fun η ↦ Φ η y) (Φ' θ' y) θ' := by
    intro θ' hθ' y hy
    simpa [Φ, Φ'] using (hasDerivAt_stratifiedH_theta g hρ hy hθ').const_add (F y / y)
  have hΦ'cont : ContinuousOn Φ'.uncurry (V ×ˢ Set.Ioi 0) := by
    have hcos_on : ContinuousOn (fun q : ℝ × ℝ ↦ Real.cos q.1) (V ×ˢ Set.Ioi 0) :=
      (Real.continuous_cos.comp continuous_fst).continuousOn
    have hdiv : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2 / Real.cos q.1, q.1)) (V ×ˢ Set.Ioi 0) :=
      (hsnd_V.div₀ hcos_on fun _ hq ↦ (Real.cos_pos_of_mem_Ioo hq.1).ne').prodMk
        continuous_fst.continuousOn
    have hg_const : ContinuousOn (fun _ : ℝ × ℝ ↦ g) (V ×ˢ Set.Ioi 0) := continuousOn_const
    exact (hg_const.div₀ hcos_on fun _ hq ↦ (Real.cos_pos_of_mem_Ioo hq.1).ne').mul
      ((continuousOn_deriv_rho_theta hρ).comp hdiv fun _ hq ↦
        ⟨div_pos hq.2 (Real.cos_pos_of_mem_Ioo hq.1), hq.1⟩)
  have hu₁ : HasDerivAt (fun θ' ↦ a * Real.cos θ') (a * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul a
  have hu₂ : HasDerivAt (fun θ' ↦ r * Real.cos θ') (r * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul r
  have hd_mid := hasDerivAt_parametric_intervalIntegral
    (u₁ := fun θ' ↦ a * Real.cos θ') (u₂ := fun θ' ↦ r * Real.cos θ')
    isOpen_Ioo isOpen_Ioi (convex_Ioi 0) hθ
    (mul_pos ha hcos) (mul_pos hr hcos) hΦcont hΦderiv hΦ'cont hu₁ hu₂
  have hd_C := hasDerivAt_pressureConst g p₀ ha hρ hF hθ
  have hfull := ((hd_rho_int.fun_const_smul (-g)).fun_add hd_mid).fun_add hd_C
  refine (hfull.congr_of_eventuallyEq (EventuallyEq.of_eq (funext fun θ' ↦ ?_))).congr_deriv ?_
  · simp only [smul_eq_mul]
    exact azimuthalPressure_eq_add_pressureConst g a p₀ ρ F r θ'
  · have hchg : (∫ y in (a * Real.cos θ)..(r * Real.cos θ), Φ' θ y) =
        g * ∫ ξ in a..r, deriv (ρ ξ) θ := by
      rw [integral_deriv_stratifiedH_theta g a r ρ hθ, intervalIntegral.integral_const_mul]
    rw [hchg]
    simp only [Φ, Real.tan_eq_sin_div_cos, smul_eq_mul]
    generalize stratifiedH g ρ (r * Real.cos θ) θ = H_r,
      stratifiedH g ρ (a * Real.cos θ) θ = H_a,
      F (r * Real.cos θ) = F_r, F (a * Real.cos θ) = F_a,
      (∫ ξ in a..r, deriv (ρ ξ) θ) = I_ρ,
      Real.sin θ = s, Real.cos θ = c at hcos ⊢
    have hc : c ≠ 0 := hcos.ne'
    have ha_ne : a ≠ 0 := ha.ne'
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring

/-- Joint continuity of `azimuthalVelocity Ω g ρ F` on `(0, ∞) × (-π / 2, π / 2)` for `Ω ≠ 0`,
`C¹` non-vanishing density `ρ`, and continuous equatorial flux profile `F`. -/
theorem continuousOn_azimuthalVelocity (g : ℝ) {Ω : ℝ} {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hΩ : Ω ≠ 0)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    ContinuousOn (Function.uncurry (azimuthalVelocity Ω g ρ F))
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  set U := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hrcos : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 * Real.cos q.2) U :=
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).continuousOn
  have hrcos_pos : ∀ q ∈ U, 0 < q.1 * Real.cos q.2 :=
    fun q hq ↦ mul_pos hq.1 (Real.cos_pos_of_mem_Ioo hq.2)
  have hΩ_const : ContinuousOn (fun _ : ℝ × ℝ ↦ Ω) U := continuousOn_const
  have hterm1 : ContinuousOn (fun q : ℝ × ℝ ↦ -(Ω * q.1 * Real.cos q.2) / 2) U :=
    (((hΩ_const.mul continuous_fst.continuousOn).mul
      (Real.continuous_cos.comp continuous_snd).continuousOn).neg).div_const 2
  have hdenom : ContinuousOn (fun q : ℝ × ℝ ↦ 1 / (2 * ρ q.1 q.2 * Ω)) U :=
    continuousOn_const.div₀
      ((continuousOn_const.mul hρ.continuousOn).mul continuousOn_const)
      fun q hq ↦ mul_ne_zero (mul_ne_zero two_ne_zero (hρ_ne q.1 hq.1 q.2 hq.2)) hΩ
  have hFterm : ContinuousOn (fun q : ℝ × ℝ ↦ F (q.1 * Real.cos q.2) / (q.1 * Real.cos q.2)) U :=
    (hF.comp hrcos fun q hq ↦ hrcos_pos q hq).div₀ hrcos fun q hq ↦ (hrcos_pos q hq).ne'
  have hHterm : ContinuousOn (fun q : ℝ × ℝ ↦ stratifiedH g ρ (q.1 * Real.cos q.2) q.2) U :=
    continuousOn_stratifiedH_comp g hρ hrcos continuous_snd.continuousOn
      fun q hq ↦ ⟨hrcos_pos q hq, hq.2⟩
  refine (hterm1.add (hdenom.mul (hFterm.add hHterm))).congr fun q _ ↦ ?_
  exact azimuthalVelocity_eq_add_stratifiedH Ω g ρ F q.1 q.2

/-- Joint continuity of `azimuthalPressure g a p₀ ρ F` on `(0, ∞) × (-π / 2, π / 2)` for `a > 0`,
`C¹` density `ρ`, and continuous equatorial flux profile `F`. -/
theorem continuousOn_azimuthalPressure (g p₀ : ℝ) {a : ℝ} {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (ha : 0 < a)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0)) :
    ContinuousOn (Function.uncurry (azimuthalPressure g a p₀ ρ F))
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  set V := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  set U := Set.Ioi (0 : ℝ) ×ˢ V
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hswap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (p.2, p.1.2)) :=
    continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  have hsnd_U : ContinuousOn Prod.snd (U ×ˢ Set.Ioi (0 : ℝ)) := continuous_snd.continuousOn
  have hΨ₁ : ContinuousOn (Function.uncurry fun (q : ℝ × ℝ) (ξ : ℝ) ↦ ρ ξ q.2)
      (U ×ˢ Set.Ioi 0) :=
    hρ.continuousOn.comp hswap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1.2⟩
  have hint₁ : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ ξ in a..q.1, ρ ξ q.2) U :=
    continuousOn_intervalIntegral_of_continuousOn hU (convex_Ioi 0) continuousOn_const
      continuous_fst.continuousOn (fun _ _ ↦ ha) (fun _ hq ↦ hq.1) hΨ₁
  have hΨ₂ : ContinuousOn
      (Function.uncurry fun (q : ℝ × ℝ) (y : ℝ) ↦ F y / y + stratifiedH g ρ y q.2)
      (U ×ˢ Set.Ioi 0) :=
    (((hF.comp hsnd_U fun _ hp ↦ hp.2).div₀ hsnd_U fun _ hp ↦ hp.2.ne').add
      (continuousOn_stratifiedH_comp g hρ hsnd_U (continuous_snd.comp continuous_fst).continuousOn
        fun _ hp ↦ ⟨hp.2, hp.1.2⟩)).congr fun _ _ ↦ by
          simp only [Function.comp_apply, Function.uncurry_def, Pi.add_apply]
  have hcos : ContinuousOn (fun q : ℝ × ℝ ↦ Real.cos q.2) U :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hint₂ : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ y in (a * Real.cos q.2)..(q.1 * Real.cos q.2),
        (F y / y + stratifiedH g ρ y q.2)) U :=
    continuousOn_intervalIntegral_of_continuousOn hU (convex_Ioi 0)
      (continuousOn_const.mul hcos) (continuous_fst.continuousOn.mul hcos)
      (fun _ hq ↦ mul_pos ha (Real.cos_pos_of_mem_Ioo hq.2))
      (fun _ hq ↦ mul_pos hq.1 (Real.cos_pos_of_mem_Ioo hq.2)) hΨ₂
  have hC : ContinuousOn (pressureConst g a p₀ ρ F) V :=
    fun θ hθ ↦ (hasDerivAt_pressureConst g p₀ ha hρ hF hθ).continuousAt.continuousWithinAt
  have hC_comp : ContinuousOn (fun q : ℝ × ℝ ↦ pressureConst g a p₀ ρ F q.2) U :=
    hC.comp continuous_snd.continuousOn fun _ hq ↦ hq.2
  have hneg_g : ContinuousOn (fun _ : ℝ × ℝ ↦ -g) U := continuousOn_const
  refine (((hneg_g.mul hint₁).add hint₂).add hC_comp).congr fun q _ ↦ ?_
  exact azimuthalPressure_eq_add_pressureConst g a p₀ ρ F q.1 q.2

end Papers.arxiv_2506_08016
