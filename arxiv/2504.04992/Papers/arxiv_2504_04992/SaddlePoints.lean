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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saddle Point Structure of the Hartman–Watson Integral

This module formalizes the complex contour integral representation of the Hartman–Watson
function `θ(r, t)`, the complex phase function `h(ξ) = ξ^2 / 2 + ρ cosh ξ - i π ξ`, and the
three-regime saddle point structure governing the small-`t` asymptotic expansion at fixed
`ρ = r * t > 0`:

1. **Contour integral representation**: `hartmanWatsonTheta` (`θ(r, t)`), `hwPhase` (`h(ξ)`),
   `hwContourIntegral` (`I(ρ, t)`), integrability of both integrands for `0 ≤ ρ` and `0 < t`,
   vanishing of `(hwContourIntegral ρ t).re`, and the identity expressing
   `hartmanWatsonTheta (ρ / t) t` in terms of `(hwContourIntegral ρ t).im`.
2. **Complex derivatives of the phase**: `differentiable_hwPhase`, `hasDerivAt_hwPhase`,
   `deriv_hwPhase`, `hasDerivAt_deriv_hwPhase`, `deriv_deriv_hwPhase`, and higher-order
   iterated derivatives.
3. **Elementary hyperbolic and trigonometric bounds**: `sinh_lt_mul_cosh` (`sinh x < x cosh x`
   for `x > 0`) and `mul_cos_lt_sin` (`u cos u < sin u` for `0 < u < π`).
4. **Three saddle-point regimes**:
   - For `0 < ρ < 1`: unique positive solution `saddleX1 ρ` to `ρ * (sinh x / x) = 1`,
     non-degenerate saddle points `saddlePointA ρ = x₁ + i π` and `saddlePointB ρ = -x₁ + i π`
     with `1 < ρ * cosh x₁`.
   - For `1 < ρ`: unique solution `saddleY1 ρ ∈ (0, π)` to `y + ρ * sin y = π`, non-degenerate
     saddle point `saddlePointS ρ = i y₁` with `0 < 1 + ρ * cos y₁`.
   - For `ρ = 1`: fourth-order degenerate saddle point at `i π`, where the first three
     derivatives of `hwPhase 1` vanish and the fourth derivative equals `-1`.
5. **Unified leading-order quantities**: `saddlePoint`, `leadingExponent` (`F(ρ)`),
   `hwRationalIntegrand` (`g(ξ, ρ)`), `leadingCoeff` (`g₀(ρ)`), and `leadingAmplitude` (`G(ρ)`),
   together with positivity of `leadingCoeff` and `leadingAmplitude` for `ρ > 0`.

## Main declarations

- `hartmanWatsonTheta`, `hwPhase`, `hwContourIntegral`,
  `integrableOn_hartmanWatsonTheta_integrand`, `integrable_hwContourIntegral_integrand`,
  `hwContourIntegral_re_eq_zero`, `hartmanWatsonTheta_eq_im_hwContourIntegral`
- `differentiable_hwPhase`, `hasDerivAt_hwPhase`, `deriv_hwPhase`,
  `hasDerivAt_deriv_hwPhase`, `deriv_deriv_hwPhase`
- `sinh_lt_mul_cosh`, `mul_cos_lt_sin`
- `existsUnique_saddleX1`, `saddleX1`, `saddlePointA`, `saddlePointB`, `one_lt_mul_cosh_saddleX1`
- `existsUnique_saddleY1`, `saddleY1`, `saddlePointS`, `zero_lt_one_add_mul_cos_saddleY1`
- `hwPhase_one_I_mul_pi`, `deriv_hwPhase_one_I_mul_pi`,
  `iteratedDeriv_two_hwPhase_one_I_mul_pi`, `iteratedDeriv_three_hwPhase_one_I_mul_pi`,
  `iteratedDeriv_four_hwPhase_one_I_mul_pi`
- `saddlePoint`, `leadingExponent`, `hwPhase_saddlePoint_im`, `hwPhase_saddlePoint_eq`,
  `hwRationalIntegrand`, `leadingCoeff`, `leadingAmplitude`, `leadingCoeff_pos`,
  `leadingAmplitude_pos`

## Source correspondence

Formalizes Section 1 and Section 2 (`\label{Idef}`, fourth-order saddle point at `ρ = 1`, `g(ξ,
ρ)`, `g₀(ρ)`, `F(ρ)`,
and `G(ρ)`) of Dan Pirjol, *Error bound for the asymptotic expansion of the Hartman-Watson
integral* (`arXiv:2504.04992`). Note that in the third branch of the piecewise formula for
`g₀(ρ)` in Section 2, the source displays `ρ > 0` where `ρ > 1` is intended.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_04992

open MeasureTheory

@[expose] public section

/-! ### Section 1 & Contour Integral Representation -/

/-- The Hartman–Watson integral `θ(r, t)` defined for `r, t : ℝ` by
`(r / √(2 π^3 t)) exp(π^2 / (2 t)) ∫_0^∞ exp(-ξ^2 / (2 t) - r cosh ξ) sinh ξ sin(π ξ / t) dξ`. -/
noncomputable def hartmanWatsonTheta (r t : ℝ) : ℝ :=
  (r / Real.sqrt (2 * Real.pi ^ 3 * t)) * Real.exp (Real.pi ^ 2 / (2 * t)) *
    ∫ ξ in Set.Ioi (0 : ℝ),
      Real.exp (-ξ ^ 2 / (2 * t) - r * Real.cosh ξ) * Real.sinh ξ * Real.sin (Real.pi * ξ / t)

/-- Unfolding lemma for `hartmanWatsonTheta`. -/
theorem hartmanWatsonTheta_def (r t : ℝ) :
    hartmanWatsonTheta r t =
      (r / Real.sqrt (2 * Real.pi ^ 3 * t)) * Real.exp (Real.pi ^ 2 / (2 * t)) *
        ∫ ξ in Set.Ioi (0 : ℝ),
          Real.exp (-ξ ^ 2 / (2 * t) - r * Real.cosh ξ) * Real.sinh ξ *
            Real.sin (Real.pi * ξ / t) := rfl

/-- Complex phase function `h(ξ) = ξ^2 / 2 + ρ cosh ξ - i π ξ` for the saddle-point representation
of the Hartman–Watson integral. -/
noncomputable def hwPhase (ρ : ℝ) (ξ : ℂ) : ℂ :=
  1 / 2 * ξ ^ 2 + (ρ : ℂ) * Complex.cosh ξ - Complex.I * Real.pi * ξ

/-- Unfolding lemma for `hwPhase`. -/
theorem hwPhase_def (ρ : ℝ) (ξ : ℂ) :
    hwPhase ρ ξ = 1 / 2 * ξ ^ 2 + (ρ : ℂ) * Complex.cosh ξ - Complex.I * Real.pi * ξ := rfl

/-- Complex line integral `I(ρ, t) = ∫_{-∞}^{∞} exp(-h(ξ) / t) sinh ξ dξ`. -/
noncomputable def hwContourIntegral (ρ t : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ

/-- Unfolding lemma for `hwContourIntegral`. -/
theorem hwContourIntegral_def (ρ t : ℝ) :
    hwContourIntegral ρ t =
      ∫ ξ : ℝ, Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ := rfl

private lemma abs_sinh_le_exp_add_exp_neg (ξ : ℝ) :
    |Real.sinh ξ| ≤ Real.exp ξ + Real.exp (-ξ) := by
  rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.exp ξ - Real.exp (-ξ)| ≤ Real.exp ξ + Real.exp (-ξ) := by
    simpa [abs_of_pos (Real.exp_pos _)] using abs_sub (Real.exp ξ) (Real.exp (-ξ))
  have h2 : |Real.exp ξ - Real.exp (-ξ)| / 2 ≤ |Real.exp ξ - Real.exp (-ξ)| :=
    half_le_self (abs_nonneg _)
  linarith

private lemma integrable_exp_neg_div_mul_sinh {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / (2 * t) - r * Real.cosh ξ) * |Real.sinh ξ|) := by
  have hb : 0 < 1 / (2 * t) := by positivity
  have hdom : Integrable (fun ξ : ℝ ↦
      Real.exp (t / 2) * Real.exp (-(1 / (2 * t)) * (ξ - t) ^ 2) +
      Real.exp (t / 2) * Real.exp (-(1 / (2 * t)) * (ξ + t) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right t |>.const_mul _).add
      ((integrable_exp_neg_mul_sq hb).comp_add_right t |>.const_mul _)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_le : Real.exp (-ξ ^ 2 / (2 * t) - r * Real.cosh ξ) ≤ Real.exp (-ξ ^ 2 / (2 * t)) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hr (Real.cosh_pos ξ).le])
  have hsq1 : -ξ ^ 2 / (2 * t) + ξ = t / 2 + -(1 / (2 * t)) * (ξ - t) ^ 2 := by field_simp; ring
  have hsq2 : -ξ ^ 2 / (2 * t) + -ξ = t / 2 + -(1 / (2 * t)) * (ξ + t) ^ 2 := by field_simp; ring
  calc
    Real.exp (-ξ ^ 2 / (2 * t) - r * Real.cosh ξ) * |Real.sinh ξ|
      ≤ Real.exp (-ξ ^ 2 / (2 * t)) * (Real.exp ξ + Real.exp (-ξ)) :=
          mul_le_mul hexp_le (abs_sinh_le_exp_add_exp_neg ξ) (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-ξ ^ 2 / (2 * t) + ξ) + Real.exp (-ξ ^ 2 / (2 * t) + -ξ) := by
          rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    _ = Real.exp (t / 2) * Real.exp (-(1 / (2 * t)) * (ξ - t) ^ 2) +
          Real.exp (t / 2) * Real.exp (-(1 / (2 * t)) * (ξ + t) ^ 2) := by
          rw [hsq1, hsq2, Real.exp_add, Real.exp_add]

/-- Integrability on `(0, ∞)` of the integrand in `hartmanWatsonTheta r t` for `0 ≤ r` and
`0 < t`. -/
theorem integrableOn_hartmanWatsonTheta_integrand {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    IntegrableOn
      (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / (2 * t) - r * Real.cosh ξ) *
        Real.sinh ξ * Real.sin (Real.pi * ξ / t))
      (Set.Ioi 0) := by
  refine Integrable.integrableOn ?_
  refine (integrable_exp_neg_div_mul_sinh hr ht).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos (-ξ ^ 2 / (2 * t) - r * Real.cosh ξ))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma hwContourIntegral_integrand_eq (ρ t ξ : ℝ) (ht : t ≠ 0) :
    Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ =
      ((Real.exp (-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ) *
        Real.sinh ξ * Real.cos (Real.pi * ξ / t) : ℝ) : ℂ) +
      ((Real.exp (-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ) *
        Real.sinh ξ * Real.sin (Real.pi * ξ / t) : ℝ) : ℂ) * Complex.I := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hexp_arg : -(1 / (t : ℂ)) * hwPhase ρ ξ =
      ((-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ : ℝ) : ℂ) +
      ((Real.pi * ξ / t : ℝ) : ℂ) * Complex.I := by
    rw [hwPhase_def, ← Complex.ofReal_cosh]
    push_cast
    field_simp
    ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  set E : ℝ := Real.exp (-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ)
  set H : ℝ := Real.sinh ξ
  set C : ℝ := Real.cos (Real.pi * ξ / t)
  set S : ℝ := Real.sin (Real.pi * ξ / t)
  have hid : (E : ℂ) * ((C : ℂ) + (S : ℂ) * Complex.I) * (H : ℂ) =
      ((E * H * C : ℝ) : ℂ) + ((E * H * S : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  exact hid

private lemma hwContourIntegral_integrand_re (ρ t ξ : ℝ) (ht : t ≠ 0) :
    (Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ).re =
      Real.exp (-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ) *
        Real.sinh ξ * Real.cos (Real.pi * ξ / t) := by
  rw [hwContourIntegral_integrand_eq ρ t ξ ht, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma hwContourIntegral_integrand_im (ρ t ξ : ℝ) (ht : t ≠ 0) :
    (Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ).im =
      Real.exp (-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ) *
        Real.sinh ξ * Real.sin (Real.pi * ξ / t) := by
  rw [hwContourIntegral_integrand_eq ρ t ξ ht, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Integrability on `ℝ` of the integrand in `hwContourIntegral ρ t` for `0 ≤ ρ` and `0 < t`. -/
theorem integrable_hwContourIntegral_integrand {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ) := by
  have hr : 0 ≤ ρ / t := div_nonneg hρ ht.le
  have hcont : Continuous
      (fun ξ : ℝ ↦ Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ) := by
    have hphase : Continuous (fun ξ : ℝ ↦ hwPhase ρ (ξ : ℂ)) := by
      unfold hwPhase
      fun_prop
    exact (Complex.continuous_exp.comp (continuous_const.mul hphase)).mul
      (Complex.continuous_sinh.comp Complex.continuous_ofReal)
  refine (integrable_exp_neg_div_mul_sinh hr ht).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_eq_sqrt_sq_add_sq, hwContourIntegral_integrand_re ρ t ξ ht.ne',
    hwContourIntegral_integrand_im ρ t ξ ht.ne']
  set E : ℝ := Real.exp (-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ) * Real.sinh ξ
  have htrig : (E * Real.cos (Real.pi * ξ / t)) ^ 2 + (E * Real.sin (Real.pi * ξ / t)) ^ 2 =
      E ^ 2 := by
    calc
      (E * Real.cos (Real.pi * ξ / t)) ^ 2 + (E * Real.sin (Real.pi * ξ / t)) ^ 2
        = E ^ 2 * (Real.cos (Real.pi * ξ / t) ^ 2 + Real.sin (Real.pi * ξ / t) ^ 2) := by ring
      _ = E ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = E ^ 2 := mul_one _
  rw [htrig, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos (-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ))]

/-- The real part of `hwContourIntegral ρ t` vanishes for `0 ≤ ρ` and `0 < t` because the real
part of the integrand is an odd function of `ξ`. -/
theorem hwContourIntegral_re_eq_zero {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t) :
    (hwContourIntegral ρ t).re = 0 := by
  have hint := integrable_hwContourIntegral_integrand hρ ht
  have hre_int := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre_int
  rw [hwContourIntegral_def, ← hre_int]
  set g : ℝ → ℝ := fun ξ ↦
    (Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ).re
  have hodd : ∀ ξ : ℝ, g (-ξ) = -g ξ := by
    intro ξ
    simp only [g]
    rw [hwContourIntegral_integrand_re ρ t (-ξ) ht.ne',
      hwContourIntegral_integrand_re ρ t ξ ht.ne']
    have harg : Real.pi * -ξ / t = -(Real.pi * ξ / t) := by ring
    rw [neg_sq, Real.cosh_neg, Real.sinh_neg, harg, Real.cos_neg]
    ring
  have hneg : (∫ ξ : ℝ, g (-ξ)) = ∫ ξ : ℝ, g ξ := integral_neg_eq_self g volume
  have hneg' : (∫ ξ : ℝ, -g ξ) = ∫ ξ : ℝ, g ξ := by
    simpa [hodd] using hneg
  rw [integral_neg] at hneg'
  linarith

/-- Expresses `hartmanWatsonTheta (ρ / t) t` as a multiple of `(hwContourIntegral ρ t).im` for
`0 ≤ ρ` and `0 < t`. -/
theorem hartmanWatsonTheta_eq_im_hwContourIntegral {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t) :
    hartmanWatsonTheta (ρ / t) t =
      (ρ / Real.sqrt (8 * Real.pi ^ 3 * t ^ 3)) * Real.exp (Real.pi ^ 2 / (2 * t)) *
        (hwContourIntegral ρ t).im := by
  have hint := integrable_hwContourIntegral_integrand hρ ht
  have him_int := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at him_int
  rw [hartmanWatsonTheta_def, hwContourIntegral_def, ← him_int]
  set k : ℝ → ℝ := fun ξ ↦
    Real.exp (-ξ ^ 2 / (2 * t) - (ρ / t) * Real.cosh ξ) * Real.sinh ξ * Real.sin (Real.pi * ξ / t)
  have him_eq : (fun ξ : ℝ ↦ (Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ξ) * Complex.sinh ξ).im) =
      k := by
    ext ξ
    exact hwContourIntegral_integrand_im ρ t ξ ht.ne'
  rw [him_eq]
  have heven : ∀ ξ : ℝ, k (-ξ) = k ξ := by
    intro ξ
    simp only [k]
    have harg : Real.pi * -ξ / t = -(Real.pi * ξ / t) := by ring
    rw [neg_sq, Real.cosh_neg, Real.sinh_neg, harg, Real.sin_neg]
    ring
  have habs : (fun ξ : ℝ ↦ k |ξ|) = k := by
    ext ξ
    rcases le_total 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, heven ξ]
  have hwhole : (∫ ξ : ℝ, k ξ) = 2 * ∫ ξ in Set.Ioi (0 : ℝ), k ξ := by
    rw [← integral_comp_abs, habs]
  change (ρ / t / Real.sqrt (2 * Real.pi ^ 3 * t)) * Real.exp (Real.pi ^ 2 / (2 * t)) *
      (∫ ξ in Set.Ioi (0 : ℝ), k ξ) =
      (ρ / Real.sqrt (8 * Real.pi ^ 3 * t ^ 3)) * Real.exp (Real.pi ^ 2 / (2 * t)) *
      (∫ ξ : ℝ, k ξ)
  rw [hwhole]
  have hsqrt : Real.sqrt (8 * Real.pi ^ 3 * t ^ 3) =
      (2 * t) * Real.sqrt (2 * Real.pi ^ 3 * t) := by
    have hpow : (8 : ℝ) * Real.pi ^ 3 * t ^ 3 = (2 * t) ^ 2 * (2 * Real.pi ^ 3 * t) := by ring
    rw [hpow, Real.sqrt_mul (sq_nonneg (2 * t)), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq_ne : Real.sqrt (2 * Real.pi ^ 3 * t) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

/-! ### Derivatives of `hwPhase` -/

/-- The complex phase `hwPhase ρ` is entire on `ℂ`. -/
theorem differentiable_hwPhase (ρ : ℝ) : Differentiable ℂ (hwPhase ρ) := by
  intro ξ
  unfold hwPhase
  fun_prop

/-- First complex derivative of `hwPhase ρ` at `ξ : ℂ`. -/
theorem hasDerivAt_hwPhase (ρ : ℝ) (ξ : ℂ) :
    HasDerivAt (hwPhase ρ) (ξ + (ρ : ℂ) * Complex.sinh ξ - Complex.I * Real.pi) ξ := by
  have h1 : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ 2)
      ((1 / 2 : ℂ) * ((2 : ℕ) * ξ ^ (2 - 1))) ξ :=
    (hasDerivAt_pow 2 ξ).const_mul (1 / 2 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (ρ : ℂ) * Complex.cosh z) ((ρ : ℂ) * Complex.sinh ξ) ξ :=
    (Complex.hasDerivAt_cosh ξ).const_mul (ρ : ℂ)
  have h3 : HasDerivAt (fun z : ℂ ↦ Complex.I * Real.pi * z) (Complex.I * Real.pi) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Complex.I * Real.pi)
  convert (h1.add h2).sub h3 using 1
  · ext z
    rfl
  · norm_num
    ring

/-- Formula for `deriv (hwPhase ρ) ξ`. -/
theorem deriv_hwPhase (ρ : ℝ) (ξ : ℂ) :
    deriv (hwPhase ρ) ξ = ξ + (ρ : ℂ) * Complex.sinh ξ - Complex.I * Real.pi :=
  (hasDerivAt_hwPhase ρ ξ).deriv

/-- Second complex derivative of `hwPhase ρ` at `ξ : ℂ` via `HasDerivAt`. -/
theorem hasDerivAt_deriv_hwPhase (ρ : ℝ) (ξ : ℂ) :
    HasDerivAt (deriv (hwPhase ρ)) (1 + (ρ : ℂ) * Complex.cosh ξ) ξ := by
  have hfn : deriv (hwPhase ρ) = fun z : ℂ ↦ z + (ρ : ℂ) * Complex.sinh z - Complex.I * Real.pi :=
    funext (deriv_hwPhase ρ)
  rw [hfn]
  have h1 : HasDerivAt (fun z : ℂ ↦ z) 1 ξ := hasDerivAt_id ξ
  have h2 : HasDerivAt (fun z : ℂ ↦ (ρ : ℂ) * Complex.sinh z) ((ρ : ℂ) * Complex.cosh ξ) ξ :=
    (Complex.hasDerivAt_sinh ξ).const_mul (ρ : ℂ)
  have h3 : HasDerivAt (fun _ : ℂ ↦ Complex.I * Real.pi) 0 ξ := hasDerivAt_const ξ _
  convert (h1.add h2).sub h3 using 1
  ring

/-- Formula for `deriv (deriv (hwPhase ρ)) ξ`. -/
theorem deriv_deriv_hwPhase (ρ : ℝ) (ξ : ℂ) :
    deriv (deriv (hwPhase ρ)) ξ = 1 + (ρ : ℂ) * Complex.cosh ξ :=
  (hasDerivAt_deriv_hwPhase ρ ξ).deriv

/-- Second iterated complex derivative of `hwPhase ρ` at `ξ : ℂ`. -/
theorem iteratedDeriv_two_hwPhase (ρ : ℝ) (ξ : ℂ) :
    iteratedDeriv 2 (hwPhase ρ) ξ = 1 + (ρ : ℂ) * Complex.cosh ξ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_hwPhase]

/-- Third iterated complex derivative of `hwPhase ρ` at `ξ : ℂ`. -/
theorem iteratedDeriv_three_hwPhase (ρ : ℝ) (ξ : ℂ) :
    iteratedDeriv 3 (hwPhase ρ) ξ = (ρ : ℂ) * Complex.sinh ξ := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 2 (hwPhase ρ) = fun z : ℂ ↦ 1 + (ρ : ℂ) * Complex.cosh z :=
    funext (iteratedDeriv_two_hwPhase ρ)
  rw [hfn]
  have h : HasDerivAt (fun z : ℂ ↦ 1 + (ρ : ℂ) * Complex.cosh z)
      (0 + (ρ : ℂ) * Complex.sinh ξ) ξ :=
    (hasDerivAt_const ξ (1 : ℂ)).add ((Complex.hasDerivAt_cosh ξ).const_mul (ρ : ℂ))
  rw [h.deriv, zero_add]

/-- Fourth iterated complex derivative of `hwPhase ρ` at `ξ : ℂ`. -/
theorem iteratedDeriv_four_hwPhase (ρ : ℝ) (ξ : ℂ) :
    iteratedDeriv 4 (hwPhase ρ) ξ = (ρ : ℂ) * Complex.cosh ξ := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 3 (hwPhase ρ) = fun z : ℂ ↦ (ρ : ℂ) * Complex.sinh z :=
    funext (iteratedDeriv_three_hwPhase ρ)
  rw [hfn]
  exact ((Complex.hasDerivAt_sinh ξ).const_mul (ρ : ℂ)).deriv

/-! ### Key Elementary Inequalities -/

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v))
    (hderiv : ∀ x ∈ Set.Ioo u v, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo u v, 0 < f' x) : f u < f v := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' huv hcont hderiv
  have hvu : 0 < v - u := sub_pos.mpr huv
  rw [eq_div_iff hvu.ne'] at hslope
  linarith [show 0 < f v - f u from hslope ▸ mul_pos (hpos c hc) hvu]

/-- For all `x > 0`, `sinh x < x * cosh x`. -/
theorem sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : Real.sinh x < x * Real.cosh x := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt f (t * Real.sinh t) t := by
    intro t _
    convert ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t) using 1
    · rfl
    · dsimp only [id]; ring
  have hlt := strictMonoOn_of_hasDerivAt_pos hx (by fun_prop) hderiv
    (fun t ht ↦ mul_pos ht.1 (Real.sinh_pos_iff.mpr ht.1))
  simpa [f] using hlt

/-- For all `0 < u < π`, `u * cos u < sin u`. -/
theorem mul_cos_lt_sin {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    u * Real.cos u < Real.sin u := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (t * Real.sin t) t := by
    intro t _
    convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1
    · rfl
    · dsimp only [id]; ring
  have hlt := strictMonoOn_of_hasDerivAt_pos hu0 (by fun_prop) hderiv
    (fun t ht ↦ mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_trans ht.2 hupi)))
  simpa [g] using hlt

/-! ### Case (i): `0 < ρ < 1` -/

/-- Existence and uniqueness of the positive root `x₁` of `ρ * (sinh x / x) = 1` for `0 < ρ < 1`. -/
theorem existsUnique_saddleX1 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃! x : ℝ, 0 < x ∧ ρ * (Real.sinh x / x) = 1 := by
  let ψ : ℝ → ℝ := fun x ↦ ρ * Real.sinh x - x
  set a : ℝ := (1 - ρ) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hψa : ψ a < 0 := by
    have hexp2 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
    have hexp1 : Real.exp a ≤ 1 / (1 - a) := by
      rw [← neg_neg a, Real.exp_neg, neg_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by linarith) hexp2
    have hsinh_le : Real.sinh a ≤ a / (1 - a) := by
      rw [Real.sinh_eq]
      have hid : (1 / (1 - a) - (1 - a)) / 2 = a * (2 - a) / (2 * (1 - a)) := by
        have hne : 1 - a ≠ 0 := by linarith
        field_simp; ring
      have hle2 : a * (2 - a) / (2 * (1 - a)) ≤ a / (1 - a) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have hsq : 0 ≤ a ^ 2 * (1 - a) := mul_nonneg (sq_nonneg a) (by linarith)
        nlinarith
      linarith
    have h1a : 1 - a = (1 + ρ) / 2 := by dsimp [a]; ring
    have hmul_lt : ρ * Real.sinh a < a := by
      calc
        ρ * Real.sinh a ≤ ρ * (a / (1 - a)) := mul_le_mul_of_nonneg_left hsinh_le hρ0.le
        _ = a * (2 * ρ / (1 + ρ)) := by rw [h1a]; have hne : 1 + ρ ≠ 0 := (by linarith); field_simp
        _ < a * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) ha0
        _ = a := mul_one a
    linarith [show ψ a = ρ * Real.sinh a - a from rfl]
  set b : ℝ := max 1 (5 / ρ)
  have hb1 : 1 ≤ b := le_max_left 1 (5 / ρ)
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hψb : 0 < ψ b := by
    have hexp_ge : 1 + b + b ^ 2 / 2 ≤ Real.exp b := by
      simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hb0.le 3
    have hexp_neg_le : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsinh_ge : b ^ 2 / 4 ≤ Real.sinh b := by rw [Real.sinh_eq]; linarith
    have h5 : 5 ≤ ρ * b :=
      calc 5 = ρ * (5 / ρ) := by field_simp
        _ ≤ ρ * b := mul_le_mul_of_nonneg_left (le_max_right 1 (5 / ρ)) hρ0.le
    have hmul_gt : b < ρ * Real.sinh b := by nlinarith
    linarith [show ψ b = ρ * Real.sinh b - b from rfl]
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc (le_trans ha1.le hb1)
    (by fun_prop : Continuous ψ).continuousOn ⟨hψa.le, hψb.le⟩
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le ha0 hx₁_mem.1
  have hx₁_spec : ρ * (Real.sinh x₁ / x₁) = 1 := by
    have hsub : ρ * Real.sinh x₁ - x₁ = 0 := hx₁_eq
    field_simp [hx₁_pos.ne']; linarith
  refine ⟨x₁, ⟨hx₁_pos, hx₁_spec⟩, fun x₂ ⟨hx₂_pos, hx₂_spec⟩ ↦ ?_⟩
  let q : ℝ → ℝ := fun t ↦ Real.sinh t / t
  have hmono : ∀ {u v : ℝ}, 0 < u → u < v → q u < q v := fun {u v} hu0 huv ↦
    strictMonoOn_of_hasDerivAt_pos huv
      (ContinuousOn.div Real.continuous_sinh.continuousOn continuousOn_id
        fun t ht ↦ ne_of_gt (lt_of_lt_of_le hu0 ht.1))
      (fun t ht ↦ by
        convert (Real.hasDerivAt_sinh t).div (hasDerivAt_id t) (lt_trans hu0 ht.1).ne' using 1
        · rfl
        · dsimp only [id]; ring)
      (fun t ht ↦ div_pos (sub_pos.mpr (sinh_lt_mul_cosh (lt_trans hu0 ht.1)))
        (sq_pos_of_pos (lt_trans hu0 ht.1)))
  have hq_eq : q x₂ = q x₁ := by
    have h1 : q x₁ = 1 / ρ := by
      have h := hx₁_spec; dsimp [q]; field_simp [hρ0.ne', hx₁_pos.ne'] at h ⊢; linarith
    have h2 : q x₂ = 1 / ρ := by
      have h := hx₂_spec; dsimp [q]; field_simp [hρ0.ne', hx₂_pos.ne'] at h ⊢; linarith
    rw [h1, h2]
  rcases lt_trichotomy x₂ x₁ with hlt | rfl | hgt
  · exact False.elim ((hmono hx₂_pos hlt).ne hq_eq)
  · rfl
  · exact False.elim ((hmono hx₁_pos hgt).ne' hq_eq)

/-- Positive solution `x₁` of `ρ * (sinh x₁ / x₁) = 1` for `0 < ρ < 1` (and `0` outside
`(0, 1)`). -/
noncomputable def saddleX1 (ρ : ℝ) : ℝ :=
  if h : 0 < ρ ∧ ρ < 1 then (existsUnique_saddleX1 h.1 h.2).choose else 0

/-- Unfolding lemma for `saddleX1`. -/
theorem saddleX1_def (ρ : ℝ) :
    saddleX1 ρ = if h : 0 < ρ ∧ ρ < 1 then (existsUnique_saddleX1 h.1 h.2).choose else 0 := rfl

/-- Positivity of `saddleX1 ρ` when `0 < ρ < 1`. -/
theorem saddleX1_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < saddleX1 ρ := by
  rw [saddleX1_def, dite_eq_left ⟨hρ0, hρ1⟩]
  exact (existsUnique_saddleX1 hρ0 hρ1).choose_spec.1.1

/-- Defining equation `ρ * (sinh (saddleX1 ρ) / saddleX1 ρ) = 1` when `0 < ρ < 1`. -/
theorem saddleX1_spec {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ρ * (Real.sinh (saddleX1 ρ) / saddleX1 ρ) = 1 := by
  rw [saddleX1_def, dite_eq_left ⟨hρ0, hρ1⟩]
  exact (existsUnique_saddleX1 hρ0 hρ1).choose_spec.1.2

/-- Uniqueness characterization of `saddleX1 ρ` when `0 < ρ < 1`. -/
theorem saddleX1_eq_of_spec {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx : 0 < x)
    (hspec : ρ * (Real.sinh x / x) = 1) : saddleX1 ρ = x := by
  rw [saddleX1_def, dite_eq_left ⟨hρ0, hρ1⟩]
  exact ((existsUnique_saddleX1 hρ0 hρ1).choose_spec.2 x ⟨hx, hspec⟩).symm

/-- Non-degeneracy inequality `1 < ρ * cosh (saddleX1 ρ)` for `0 < ρ < 1`. -/
theorem one_lt_mul_cosh_saddleX1 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    1 < ρ * Real.cosh (saddleX1 ρ) := by
  set x₁ := saddleX1 ρ
  have hx₁ : 0 < x₁ := saddleX1_pos hρ0 hρ1
  have hspec : ρ * Real.sinh x₁ = x₁ := by
    have h := saddleX1_spec hρ0 hρ1
    change ρ * (Real.sinh x₁ / x₁) = 1 at h
    field_simp [hx₁.ne'] at h ⊢
    exact h
  have hineq : x₁ < x₁ * (ρ * Real.cosh x₁) := by
    calc
      x₁ = ρ * Real.sinh x₁ := hspec.symm
      _ < ρ * (x₁ * Real.cosh x₁) := mul_lt_mul_of_pos_left (sinh_lt_mul_cosh hx₁) hρ0
      _ = x₁ * (ρ * Real.cosh x₁) := by ring
  nlinarith

/-- Right saddle point `ξ_A = x₁ + i π` for `0 < ρ < 1`. -/
noncomputable def saddlePointA (ρ : ℝ) : ℂ :=
  (saddleX1 ρ : ℂ) + Complex.I * Real.pi

/-- Unfolding lemma for `saddlePointA`. -/
theorem saddlePointA_def (ρ : ℝ) :
    saddlePointA ρ = (saddleX1 ρ : ℂ) + Complex.I * Real.pi := rfl

/-- Left saddle point `ξ_B = -x₁ + i π` for `0 < ρ < 1`. -/
noncomputable def saddlePointB (ρ : ℝ) : ℂ :=
  -(saddleX1 ρ : ℂ) + Complex.I * Real.pi

/-- Unfolding lemma for `saddlePointB`. -/
theorem saddlePointB_def (ρ : ℝ) :
    saddlePointB ρ = -(saddleX1 ρ : ℂ) + Complex.I * Real.pi := rfl

private lemma cosh_I_mul_pi : Complex.cosh (Complex.I * Real.pi) = -1 := by
  rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi]
  norm_num

private lemma sinh_I_mul_pi : Complex.sinh (Complex.I * Real.pi) = 0 := by
  rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi]
  norm_num

private lemma sinh_add_I_mul_pi (z : ℂ) :
    Complex.sinh (z + Complex.I * Real.pi) = -Complex.sinh z := by
  rw [Complex.sinh_add, cosh_I_mul_pi, sinh_I_mul_pi]
  ring

private lemma cosh_add_I_mul_pi (z : ℂ) :
    Complex.cosh (z + Complex.I * Real.pi) = -Complex.cosh z := by
  rw [Complex.cosh_add, cosh_I_mul_pi, sinh_I_mul_pi]
  ring

private lemma mul_sinh_saddleX1_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (ρ : ℂ) * (Real.sinh (saddleX1 ρ) : ℂ) = (saddleX1 ρ : ℂ) := by
  have hx₁ : 0 < saddleX1 ρ := saddleX1_pos hρ0 hρ1
  have h := saddleX1_spec hρ0 hρ1
  have hreal : ρ * Real.sinh (saddleX1 ρ) = saddleX1 ρ := by
    field_simp [hx₁.ne'] at h ⊢
    exact h
  exact_mod_cast hreal

/-- Vanishing of the first derivative of `hwPhase ρ` at `saddlePointA ρ` for `0 < ρ < 1`. -/
theorem deriv_hwPhase_saddlePointA {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    deriv (hwPhase ρ) (saddlePointA ρ) = 0 := by
  rw [deriv_hwPhase, saddlePointA_def, sinh_add_I_mul_pi, ← Complex.ofReal_sinh]
  linear_combination -mul_sinh_saddleX1_eq hρ0 hρ1

/-- Vanishing of the first derivative of `hwPhase ρ` at `saddlePointB ρ` for `0 < ρ < 1`. -/
theorem deriv_hwPhase_saddlePointB {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    deriv (hwPhase ρ) (saddlePointB ρ) = 0 := by
  rw [deriv_hwPhase, saddlePointB_def, sinh_add_I_mul_pi, Complex.sinh_neg, ← Complex.ofReal_sinh]
  linear_combination mul_sinh_saddleX1_eq hρ0 hρ1

/-- Exact real value of `hwPhase ρ (saddlePointA ρ)` for `0 < ρ < 1`. -/
theorem hwPhase_saddlePointA_eq {ρ : ℝ} (_hρ0 : 0 < ρ) (_hρ1 : ρ < 1) :
    hwPhase ρ (saddlePointA ρ) =
      ((Real.pi ^ 2 / 2 + saddleX1 ρ ^ 2 / 2 - ρ * Real.cosh (saddleX1 ρ) : ℝ) : ℂ) := by
  rw [hwPhase_def, saddlePointA_def, cosh_add_I_mul_pi, ← Complex.ofReal_cosh]
  set x₁ : ℝ := saddleX1 ρ
  set c₁ : ℝ := Real.cosh x₁
  have hid : 1 / 2 * ((x₁ : ℂ) + Complex.I * Real.pi) ^ 2 + (ρ : ℂ) * -(c₁ : ℂ) -
      Complex.I * Real.pi * ((x₁ : ℂ) + Complex.I * Real.pi) =
      ((Real.pi ^ 2 / 2 + x₁ ^ 2 / 2 - ρ * c₁ : ℝ) : ℂ) := by
    push_cast
    linear_combination -1 / 2 * (Real.pi : ℂ) ^ 2 * Complex.I_sq
  exact hid

/-- Second derivative of `hwPhase ρ` at `saddlePointA ρ` for `0 < ρ < 1`. -/
theorem deriv_deriv_hwPhase_saddlePointA {ρ : ℝ} (_hρ0 : 0 < ρ) (_hρ1 : ρ < 1) :
    deriv (deriv (hwPhase ρ)) (saddlePointA ρ) =
      ((1 - ρ * Real.cosh (saddleX1 ρ) : ℝ) : ℂ) := by
  rw [deriv_deriv_hwPhase, saddlePointA_def, cosh_add_I_mul_pi, ← Complex.ofReal_cosh]
  push_cast
  ring

/-! ### Case (ii): `1 < ρ` -/

/-- Existence and uniqueness of the root `y₁ ∈ (0, π)` of `y + ρ * sin y = π` for `1 < ρ`. -/
theorem existsUnique_saddleY1 {ρ : ℝ} (hρ : 1 < ρ) :
    ∃! y : ℝ, y ∈ Set.Ioo 0 Real.pi ∧ y + ρ * Real.sin y = Real.pi := by
  let η : ℝ → ℝ := fun y ↦ y + ρ * Real.sin y - Real.pi
  have hη0 : η 0 < 0 := by simp only [η, zero_add, Real.sin_zero, mul_zero]; linarith [Real.pi_pos]
  have h1ρ : 1 / ρ < 1 := (div_lt_one (lt_trans zero_lt_one hρ)).mpr hρ
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp Real.continuous_cos.continuousAt (1 - 1 / ρ) (by linarith)
  set u : ℝ := min (δ / 2) (Real.pi / 2)
  have hu_pos : 0 < u := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hu_pos
    Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_of_lt_of_le hc.2 (le_trans (min_le_left _ _) (half_lt_self hδ_pos).le)
  have hcos_c : 1 / ρ < Real.cos c := by
    have hdist := hδ hc_dist
    rw [Real.cos_zero, Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  have hsin_u : u < ρ * Real.sin u := by
    rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
    have h1 : 1 < ρ * Real.cos c := by
      calc 1 = ρ * (1 / ρ) := by field_simp
        _ < ρ * Real.cos c := mul_lt_mul_of_pos_left hcos_c (lt_trans zero_lt_one hρ)
    nlinarith
  set b : ℝ := Real.pi - u
  have hb_pos : 0 < b := sub_pos.mpr (lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos))
  have hηb : 0 < η b := by simp only [η, b, Real.sin_pi_sub]; linarith
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ :=
    intermediate_value_Icc hb_pos.le (by fun_prop : Continuous η).continuousOn ⟨hη0.le, hηb.le⟩
  have hy₁_pos : 0 < y₁ := (eq_or_lt_of_le hy₁_mem.1).resolve_left (fun h ↦ hη0.ne (h ▸ hy₁_eq))
  have hy₁_lt_pi : y₁ < Real.pi := lt_of_le_of_lt hy₁_mem.2 (sub_lt_self Real.pi hu_pos)
  have hy₁_spec : y₁ + ρ * Real.sin y₁ = Real.pi := by
    linarith [show η y₁ = y₁ + ρ * Real.sin y₁ - Real.pi from rfl]
  refine ⟨y₁, ⟨⟨hy₁_pos, hy₁_lt_pi⟩, hy₁_spec⟩, fun y₂ ⟨⟨hy₂_pos, hy₂_lt_pi⟩, hy₂_spec⟩ ↦ ?_⟩
  set u₁ : ℝ := Real.pi - y₁
  set u₂ : ℝ := Real.pi - y₂
  have hu₁_pos : 0 < u₁ := sub_pos.mpr hy₁_lt_pi
  have hu₂_pos : 0 < u₂ := sub_pos.mpr hy₂_lt_pi
  let q : ℝ → ℝ := fun t ↦ -(Real.sin t / t)
  have hmono : ∀ {s t : ℝ}, 0 < s → s < t → t < Real.pi → q s < q t := fun {s t} hs0 hst htpi ↦
    strictMonoOn_of_hasDerivAt_pos hst
      (ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id (s := Set.Icc s t)
        fun v hv ↦ ne_of_gt (lt_of_lt_of_le hs0 hv.1)).neg
      (fun v hv ↦ by
        convert ((Real.hasDerivAt_sin v).div (hasDerivAt_id v) (lt_trans hs0 hv.1).ne').neg
          using 1
        · rfl
        · dsimp only [id]; ring)
      (fun v hv ↦ div_pos
        (sub_pos.mpr (mul_cos_lt_sin (lt_trans hs0 hv.1) (lt_trans hv.2 htpi)))
        (sq_pos_of_pos (lt_trans hs0 hv.1)))
  have hq_eq : q u₂ = q u₁ := by
    have h1 : q u₁ = -(1 / ρ) := by
      simp only [q, u₁, Real.sin_pi_sub]
      field_simp [hu₁_pos.ne', (lt_trans zero_lt_one hρ).ne']; linarith [hy₁_spec]
    have h2 : q u₂ = -(1 / ρ) := by
      simp only [q, u₂, Real.sin_pi_sub]
      field_simp [hu₂_pos.ne', (lt_trans zero_lt_one hρ).ne']; linarith [hy₂_spec]
    rw [h1, h2]
  rcases lt_trichotomy u₂ u₁ with hlt | _ | hgt
  · exact False.elim ((hmono hu₂_pos hlt (sub_lt_self Real.pi hy₁_pos)).ne hq_eq)
  · linarith
  · exact False.elim ((hmono hu₁_pos hgt (sub_lt_self Real.pi hy₂_pos)).ne' hq_eq)

/-- Solution `y₁ ∈ (0, π)` of `y₁ + ρ * sin y₁ = π` for `1 < ρ` (and `0` for `ρ ≤ 1`). -/
noncomputable def saddleY1 (ρ : ℝ) : ℝ :=
  if h : 1 < ρ then (existsUnique_saddleY1 h).choose else 0

/-- Unfolding lemma for `saddleY1`. -/
theorem saddleY1_def (ρ : ℝ) :
    saddleY1 ρ = if h : 1 < ρ then (existsUnique_saddleY1 h).choose else 0 := rfl

/-- Membership `saddleY1 ρ ∈ (0, π)` when `1 < ρ`. -/
theorem saddleY1_mem_Ioo {ρ : ℝ} (hρ : 1 < ρ) : saddleY1 ρ ∈ Set.Ioo 0 Real.pi := by
  rw [saddleY1_def, dite_eq_left hρ]
  exact (existsUnique_saddleY1 hρ).choose_spec.1.1

/-- Defining equation `saddleY1 ρ + ρ * sin (saddleY1 ρ) = π` when `1 < ρ`. -/
theorem saddleY1_spec {ρ : ℝ} (hρ : 1 < ρ) :
    saddleY1 ρ + ρ * Real.sin (saddleY1 ρ) = Real.pi := by
  rw [saddleY1_def, dite_eq_left hρ]
  exact (existsUnique_saddleY1 hρ).choose_spec.1.2

/-- Uniqueness characterization of `saddleY1 ρ` when `1 < ρ`. -/
theorem saddleY1_eq_of_spec {ρ y : ℝ} (hρ : 1 < ρ) (hy : y ∈ Set.Ioo 0 Real.pi)
    (hspec : y + ρ * Real.sin y = Real.pi) : saddleY1 ρ = y := by
  rw [saddleY1_def, dite_eq_left hρ]
  exact ((existsUnique_saddleY1 hρ).choose_spec.2 y ⟨hy, hspec⟩).symm

/-- Non-degeneracy inequality `0 < 1 + ρ * cos (saddleY1 ρ)` for `1 < ρ`. -/
theorem zero_lt_one_add_mul_cos_saddleY1 {ρ : ℝ} (hρ : 1 < ρ) :
    0 < 1 + ρ * Real.cos (saddleY1 ρ) := by
  set y₁ := saddleY1 ρ
  have hy₁ : y₁ ∈ Set.Ioo 0 Real.pi := saddleY1_mem_Ioo hρ
  have hspec : ρ * Real.sin y₁ = Real.pi - y₁ := by linarith [saddleY1_spec hρ]
  set u : ℝ := Real.pi - y₁
  have htrig : (1 + ρ * Real.cos y₁) * Real.sin y₁ = Real.sin u - u * Real.cos u := by
    have hy_eq : y₁ = Real.pi - u := by ring
    calc
      (1 + ρ * Real.cos y₁) * Real.sin y₁
        = Real.sin y₁ + (ρ * Real.sin y₁) * Real.cos y₁ := by ring
      _ = Real.sin (Real.pi - u) + u * Real.cos (Real.pi - u) := by rw [hspec, hy_eq]
      _ = Real.sin u - u * Real.cos u := by rw [Real.sin_pi_sub, Real.cos_pi_sub]; ring
  have hpos : 0 < Real.sin u - u * Real.cos u :=
    sub_pos.mpr (mul_cos_lt_sin (sub_pos.mpr hy₁.2) (sub_lt_self Real.pi hy₁.1))
  have hsin_pos : 0 < Real.sin y₁ := Real.sin_pos_of_pos_of_lt_pi hy₁.1 hy₁.2
  nlinarith

/-- Purely imaginary saddle point `ξ_S = i y₁` for `1 < ρ`. -/
noncomputable def saddlePointS (ρ : ℝ) : ℂ :=
  Complex.I * (saddleY1 ρ : ℂ)

/-- Unfolding lemma for `saddlePointS`. -/
theorem saddlePointS_def (ρ : ℝ) :
    saddlePointS ρ = Complex.I * (saddleY1 ρ : ℂ) := rfl

/-- Vanishing of the first derivative of `hwPhase ρ` at `saddlePointS ρ` for `1 < ρ`. -/
theorem deriv_hwPhase_saddlePointS {ρ : ℝ} (hρ : 1 < ρ) :
    deriv (hwPhase ρ) (saddlePointS ρ) = 0 := by
  rw [deriv_hwPhase, saddlePointS_def, mul_comm Complex.I (saddleY1 ρ : ℂ),
    Complex.sinh_mul_I, ← Complex.ofReal_sin]
  have hspecC : (saddleY1 ρ : ℂ) + (ρ : ℂ) * (Real.sin (saddleY1 ρ) : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast saddleY1_spec hρ
  linear_combination Complex.I * hspecC

/-- Exact real value of `hwPhase ρ (saddlePointS ρ)` for `1 < ρ`. -/
theorem hwPhase_saddlePointS_eq {ρ : ℝ} (_hρ : 1 < ρ) :
    hwPhase ρ (saddlePointS ρ) =
      ((Real.pi * saddleY1 ρ - saddleY1 ρ ^ 2 / 2 + ρ * Real.cos (saddleY1 ρ) : ℝ) : ℂ) := by
  rw [hwPhase_def, saddlePointS_def, mul_comm Complex.I (saddleY1 ρ : ℂ),
    Complex.cosh_mul_I, ← Complex.ofReal_cos]
  set y₁ : ℝ := saddleY1 ρ
  set c₁ : ℝ := Real.cos y₁
  have hid : 1 / 2 * ((y₁ : ℂ) * Complex.I) ^ 2 + (ρ : ℂ) * (c₁ : ℂ) -
      Complex.I * Real.pi * ((y₁ : ℂ) * Complex.I) =
      ((Real.pi * y₁ - y₁ ^ 2 / 2 + ρ * c₁ : ℝ) : ℂ) := by
    push_cast
    linear_combination ((y₁ : ℂ) ^ 2 / 2 - Real.pi * (y₁ : ℂ)) * Complex.I_sq
  exact hid

/-- Second derivative of `hwPhase ρ` at `saddlePointS ρ` for `1 < ρ`. -/
theorem deriv_deriv_hwPhase_saddlePointS {ρ : ℝ} (_hρ : 1 < ρ) :
    deriv (deriv (hwPhase ρ)) (saddlePointS ρ) =
      ((1 + ρ * Real.cos (saddleY1 ρ) : ℝ) : ℂ) := by
  rw [deriv_deriv_hwPhase, saddlePointS_def, mul_comm Complex.I (saddleY1 ρ : ℂ),
    Complex.cosh_mul_I, ← Complex.ofReal_cos]
  push_cast
  rfl

/-! ### Case (iii): `ρ = 1` (Fourth-Order Saddle Point) -/

/-- Value of `hwPhase 1` at the coalescent saddle point `i π`. -/
theorem hwPhase_one_I_mul_pi :
    hwPhase 1 (Complex.I * Real.pi) = ((Real.pi ^ 2 / 2 - 1 : ℝ) : ℂ) := by
  rw [hwPhase_def, cosh_I_mul_pi]
  push_cast
  linear_combination -1 / 2 * (Real.pi : ℂ) ^ 2 * Complex.I_sq

/-- Vanishing of the first derivative of `hwPhase 1` at `i π`. -/
theorem deriv_hwPhase_one_I_mul_pi :
    deriv (hwPhase 1) (Complex.I * Real.pi) = 0 := by
  rw [deriv_hwPhase, sinh_I_mul_pi]
  ring

/-- Vanishing of the second derivative of `hwPhase 1` at `i π`. -/
theorem iteratedDeriv_two_hwPhase_one_I_mul_pi :
    iteratedDeriv 2 (hwPhase 1) (Complex.I * Real.pi) = 0 := by
  rw [iteratedDeriv_two_hwPhase, cosh_I_mul_pi]
  norm_num

/-- Vanishing of the third derivative of `hwPhase 1` at `i π`. -/
theorem iteratedDeriv_three_hwPhase_one_I_mul_pi :
    iteratedDeriv 3 (hwPhase 1) (Complex.I * Real.pi) = 0 := by
  rw [iteratedDeriv_three_hwPhase, sinh_I_mul_pi]
  norm_num

/-- Non-vanishing of the fourth derivative of `hwPhase 1` at `i π`, equal to `-1`. -/
theorem iteratedDeriv_four_hwPhase_one_I_mul_pi :
    iteratedDeriv 4 (hwPhase 1) (Complex.I * Real.pi) = -1 := by
  rw [iteratedDeriv_four_hwPhase, cosh_I_mul_pi]
  norm_num

/-! ### Unified Saddle Point, Leading Exponent, and Leading Amplitude -/

/-- Active saddle point `X(ρ)` across all three regimes: `saddlePointA ρ` for `ρ < 1`,
`i π` for `ρ = 1`, and `saddlePointS ρ` for `1 < ρ`. -/
noncomputable def saddlePoint (ρ : ℝ) : ℂ :=
  if ρ < 1 then saddlePointA ρ else if ρ = 1 then Complex.I * Real.pi else saddlePointS ρ

/-- Unfolding lemma for `saddlePoint`. -/
theorem saddlePoint_def (ρ : ℝ) :
    saddlePoint ρ =
      if ρ < 1 then saddlePointA ρ else if ρ = 1 then Complex.I * Real.pi else saddlePointS ρ :=
  rfl

/-- Branch lemma for `saddlePoint ρ` when `ρ < 1`. -/
theorem saddlePoint_of_lt_one {ρ : ℝ} (hρ : ρ < 1) :
    saddlePoint ρ = saddlePointA ρ := by
  rw [saddlePoint_def, ite_eq_left hρ]

/-- Value of `saddlePoint` at `ρ = 1`. -/
theorem saddlePoint_one :
    saddlePoint 1 = Complex.I * Real.pi := by
  rw [saddlePoint_def, ite_eq_right (lt_irrefl 1), ite_eq_left rfl]

/-- Branch lemma for `saddlePoint ρ` when `1 < ρ`. -/
theorem saddlePoint_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) :
    saddlePoint ρ = saddlePointS ρ := by
  rw [saddlePoint_def, ite_eq_right (not_lt.mpr hρ.le), ite_eq_right hρ.ne']

/-- Vanishing of `deriv (hwPhase ρ)` at `saddlePoint ρ` for all `ρ > 0`. -/
theorem deriv_hwPhase_saddlePoint {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (hwPhase ρ) (saddlePoint ρ) = 0 := by
  rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
  · rw [saddlePoint_of_lt_one hlt]
    exact deriv_hwPhase_saddlePointA hρ hlt
  · rw [saddlePoint_one]
    exact deriv_hwPhase_one_I_mul_pi
  · rw [saddlePoint_of_one_lt hgt]
    exact deriv_hwPhase_saddlePointS hgt

/-- Leading exponential rate `F(ρ) = Re h(X(ρ))` in the small-`t` asymptotic expansion of
`θ(ρ / t, t)`. -/
noncomputable def leadingExponent (ρ : ℝ) : ℝ :=
  (hwPhase ρ (saddlePoint ρ)).re

/-- Unfolding lemma for `leadingExponent`. -/
theorem leadingExponent_def (ρ : ℝ) :
    leadingExponent ρ = (hwPhase ρ (saddlePoint ρ)).re := rfl

/-- Vanishing of `(hwPhase ρ (saddlePoint ρ)).im` for all `ρ > 0`. -/
theorem hwPhase_saddlePoint_im {ρ : ℝ} (hρ : 0 < ρ) :
    (hwPhase ρ (saddlePoint ρ)).im = 0 := by
  rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
  · rw [saddlePoint_of_lt_one hlt, hwPhase_saddlePointA_eq hρ hlt, Complex.ofReal_im]
  · rw [saddlePoint_one, hwPhase_one_I_mul_pi, Complex.ofReal_im]
  · rw [saddlePoint_of_one_lt hgt, hwPhase_saddlePointS_eq hgt, Complex.ofReal_im]

/-- Realness identity `hwPhase ρ (saddlePoint ρ) = (leadingExponent ρ : ℂ)` for `ρ > 0`. -/
theorem hwPhase_saddlePoint_eq {ρ : ℝ} (hρ : 0 < ρ) :
    hwPhase ρ (saddlePoint ρ) = (leadingExponent ρ : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [hwPhase_saddlePoint_im hρ, Complex.ofReal_im]

/-- Closed-form expression for `leadingExponent ρ` when `0 < ρ < 1`. -/
theorem leadingExponent_of_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    leadingExponent ρ = Real.pi ^ 2 / 2 + saddleX1 ρ ^ 2 / 2 - ρ * Real.cosh (saddleX1 ρ) := by
  rw [leadingExponent_def, saddlePoint_of_lt_one hρ1, hwPhase_saddlePointA_eq hρ0 hρ1,
    Complex.ofReal_re]

/-- Value `leadingExponent 1 = π^2 / 2 - 1`. -/
theorem leadingExponent_one :
    leadingExponent 1 = Real.pi ^ 2 / 2 - 1 := by
  rw [leadingExponent_def, saddlePoint_one, hwPhase_one_I_mul_pi, Complex.ofReal_re]

/-- Closed-form expression for `leadingExponent ρ` when `1 < ρ`. -/
theorem leadingExponent_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) :
    leadingExponent ρ = Real.pi * saddleY1 ρ - saddleY1 ρ ^ 2 / 2 + ρ * Real.cos (saddleY1 ρ) := by
  rw [leadingExponent_def, saddlePoint_of_one_lt hρ, hwPhase_saddlePointS_eq hρ, Complex.ofReal_re]

/-- Integrand ratio `g(ξ, ρ) = sinh ξ / (ξ + ρ sinh ξ - i π)` appearing in the steepest-descent
representation of `θ(ρ / t, t)`. -/
noncomputable def hwRationalIntegrand (ρ : ℝ) (ξ : ℂ) : ℂ :=
  Complex.sinh ξ / (ξ + (ρ : ℂ) * Complex.sinh ξ - Complex.I * Real.pi)

/-- Unfolding lemma for `hwRationalIntegrand`. -/
theorem hwRationalIntegrand_def (ρ : ℝ) (ξ : ℂ) :
    hwRationalIntegrand ρ ξ =
      Complex.sinh ξ / (ξ + (ρ : ℂ) * Complex.sinh ξ - Complex.I * Real.pi) := rfl

/-- Expresses `hwRationalIntegrand ρ ξ` as `Complex.sinh ξ / deriv (hwPhase ρ) ξ`. -/
theorem hwRationalIntegrand_eq_sinh_div_deriv (ρ : ℝ) (ξ : ℂ) :
    hwRationalIntegrand ρ ξ = Complex.sinh ξ / deriv (hwPhase ρ) ξ := by
  rw [hwRationalIntegrand_def, deriv_hwPhase]

/-- Centered phase identity `h(ζ + i π) - h(i π) = ζ^2 / 2 - cosh ζ + 1` at `ρ = 1`. -/
theorem hwPhase_one_add_I_mul_pi_sub (ζ : ℂ) :
    hwPhase 1 (ζ + Complex.I * Real.pi) - hwPhase 1 (Complex.I * Real.pi) =
      1 / 2 * ζ ^ 2 - Complex.cosh ζ + 1 := by
  rw [hwPhase_def, hwPhase_one_I_mul_pi, cosh_add_I_mul_pi]
  push_cast
  linear_combination -1 / 2 * (Real.pi : ℂ) ^ 2 * Complex.I_sq

/-- Centered rational integrand identity `g(ζ + i π, 1) = sinh ζ / (sinh ζ - ζ)` at `ρ = 1`. -/
theorem hwRationalIntegrand_one_add_I_mul_pi (ζ : ℂ) :
    hwRationalIntegrand 1 (ζ + Complex.I * Real.pi) =
      Complex.sinh ζ / (Complex.sinh ζ - ζ) := by
  rw [hwRationalIntegrand_def, sinh_add_I_mul_pi]
  push_cast
  have hden : ζ + Complex.I * Real.pi + 1 * -Complex.sinh ζ - Complex.I * Real.pi =
      -(Complex.sinh ζ - ζ) := by ring
  rw [hden, neg_div_neg_eq]

/-- Leading steepest-descent coefficient `g₀(ρ)` across the three regimes `0 < ρ < 1`, `ρ = 1`,
and `1 < ρ`. -/
noncomputable def leadingCoeff (ρ : ℝ) : ℝ :=
  if ρ < 1 then
    Real.sinh (saddleX1 ρ) / Real.sqrt (2 * (ρ * Real.cosh (saddleX1 ρ) - 1))
  else if ρ = 1 then
    Real.sqrt (3 / 2)
  else
    Real.sin (saddleY1 ρ) / Real.sqrt (2 * (ρ * Real.cos (saddleY1 ρ) + 1))

/-- Unfolding lemma for `leadingCoeff`. -/
theorem leadingCoeff_def (ρ : ℝ) :
    leadingCoeff ρ =
      if ρ < 1 then
        Real.sinh (saddleX1 ρ) / Real.sqrt (2 * (ρ * Real.cosh (saddleX1 ρ) - 1))
      else if ρ = 1 then
        Real.sqrt (3 / 2)
      else
        Real.sin (saddleY1 ρ) / Real.sqrt (2 * (ρ * Real.cos (saddleY1 ρ) + 1)) := rfl

/-- Branch lemma for `leadingCoeff ρ` when `ρ < 1`. -/
theorem leadingCoeff_of_lt_one {ρ : ℝ} (hρ : ρ < 1) :
    leadingCoeff ρ =
      Real.sinh (saddleX1 ρ) / Real.sqrt (2 * (ρ * Real.cosh (saddleX1 ρ) - 1)) := by
  rw [leadingCoeff_def, ite_eq_left hρ]

/-- Value `leadingCoeff 1 = √(3 / 2)`. -/
theorem leadingCoeff_one :
    leadingCoeff 1 = Real.sqrt (3 / 2) := by
  rw [leadingCoeff_def, ite_eq_right (lt_irrefl 1), ite_eq_left rfl]

/-- Branch lemma for `leadingCoeff ρ` when `1 < ρ`. -/
theorem leadingCoeff_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) :
    leadingCoeff ρ =
      Real.sin (saddleY1 ρ) / Real.sqrt (2 * (ρ * Real.cos (saddleY1 ρ) + 1)) := by
  rw [leadingCoeff_def, ite_eq_right (not_lt.mpr hρ.le), ite_eq_right hρ.ne']

/-- Leading amplitude prefactor `G(ρ) = √2 * ρ * g₀(ρ)` in the small-`t` asymptotic expansion
of `θ(ρ / t, t)`. -/
noncomputable def leadingAmplitude (ρ : ℝ) : ℝ :=
  Real.sqrt 2 * ρ * leadingCoeff ρ

/-- Unfolding lemma for `leadingAmplitude`. -/
theorem leadingAmplitude_def (ρ : ℝ) :
    leadingAmplitude ρ = Real.sqrt 2 * ρ * leadingCoeff ρ := rfl

/-- Strict positivity of `leadingCoeff ρ` for all `ρ > 0`. -/
theorem leadingCoeff_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < leadingCoeff ρ := by
  rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
  · rw [leadingCoeff_of_lt_one hlt]
    have hnum : 0 < Real.sinh (saddleX1 ρ) := Real.sinh_pos_iff.mpr (saddleX1_pos hρ hlt)
    have hden : 0 < Real.sqrt (2 * (ρ * Real.cosh (saddleX1 ρ) - 1)) :=
      Real.sqrt_pos.mpr (by linarith [one_lt_mul_cosh_saddleX1 hρ hlt])
    exact div_pos hnum hden
  · rw [leadingCoeff_one]
    exact Real.sqrt_pos.mpr (by norm_num)
  · rw [leadingCoeff_of_one_lt hgt]
    have hy : saddleY1 ρ ∈ Set.Ioo 0 Real.pi := saddleY1_mem_Ioo hgt
    have hnum : 0 < Real.sin (saddleY1 ρ) := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    have hden : 0 < Real.sqrt (2 * (ρ * Real.cos (saddleY1 ρ) + 1)) :=
      Real.sqrt_pos.mpr (by linarith [zero_lt_one_add_mul_cos_saddleY1 hgt])
    exact div_pos hnum hden

/-- Strict positivity of `leadingAmplitude ρ` for all `ρ > 0`. -/
theorem leadingAmplitude_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < leadingAmplitude ρ := by
  rw [leadingAmplitude_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hρ) (leadingCoeff_pos hρ)

/-- Value `leadingAmplitude 1 = √3`. -/
theorem leadingAmplitude_one :
    leadingAmplitude 1 = Real.sqrt 3 := by
  rw [leadingAmplitude_def, leadingCoeff_one, mul_one,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end

end Papers.arxiv_2504_04992
