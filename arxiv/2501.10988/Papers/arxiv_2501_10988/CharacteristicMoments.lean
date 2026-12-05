module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balint Negyesi, Cornelis W. Oosterlee, "A
   numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled
   FBSDEs", arXiv:2501.10988, https://arxiv.org/abs/2501.10988. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.NoncentralChiSquared.CharFun
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Characteristic Functions and Moment Recurrences for Second-Order Taylor Transitions

This module formalizes the closed-form characteristic function and Gaussian integration-by-parts
moment recurrence for second-order Itô–Taylor Markov transitions
$X_{n+1} = x + m \Delta t + s \Delta W + \kappa (\Delta W)^2$ driven by a Brownian increment
$\Delta W \sim \mathcal{N}(0, \Delta t)$, together with their filtered Brownian conditional
expectation counterparts and Fourier cosine expectation specializations:

1. **Closed-form transition characteristic function and shifted COS kernel**:
   `secondOrderTransitionDenom`, `secondOrderTransitionCharFunFormula`, and `bcosShiftedCharFun`,
   proving `re = 1`, membership in `Complex.slitPlane`, nonvanishing, equivalence between
   `/ D ^ (1 / 2)` and `* D ^ (-1 / 2)`, and specializations at `κ = 0`, `dt = 0`, and `u = 0`.
2. **Characteristic function of second-order Taylor transitions**:
   completing the square (`secondOrderTaylor_eq_completeSquare`), the noncentral $\chi'^2_1$
   pushforward bridges (`gaussianReal_map_sq_div_sqrt_noncentralChiSquared`,
   `gaussianReal_map_secondOrderTaylor_noncentralChiSquared`), the unconditional characteristic
   function identity `charFun_map_secondOrderTaylor` and Gaussian integral
   `integral_exp_secondOrderTaylor_gaussianReal`, and the filtered Brownian conditional
   expectation identity `condExp_exp_secondOrderTaylor_ae_eq`.
3. **Gaussian integration-by-parts recurrence for $J_k(x \mid u)$ and cosine moments**:
   `bcosMomentIntegral`, all-order Gaussian integrability
   `integrable_exp_mul_pow_gaussianReal`, the unconditional integration-by-parts recurrences
   `bcosMomentIntegral_succ` and `bcosMomentIntegral_pos`, explicit closed forms for
   $k \in \{0, 1, 2\}$, the filtered Brownian conditional expectation identity
   `condExp_exp_mul_pow_secondOrderTaylor_ae_eq`, and the Fourier cosine moment identities
   `integral_cos_mul_pow_secondOrderTaylor_gaussianReal` (with $k \in \{0, 1, 2\}$
   specializations in terms of `bcosShiftedCharFun` and filtered conditional expectation form
   `condExp_cos_mul_pow_secondOrderTaylor_ae_eq`).

## Main declarations

* `Papers.arxiv_2501_10988.secondOrderTransitionDenom`,
  `Papers.arxiv_2501_10988.secondOrderTransitionDenom_def`,
  `Papers.arxiv_2501_10988.secondOrderTransitionDenom_apply`,
  `Papers.arxiv_2501_10988.re_secondOrderTransitionDenom`,
  `Papers.arxiv_2501_10988.im_secondOrderTransitionDenom`,
  `Papers.arxiv_2501_10988.secondOrderTransitionDenom_mem_slitPlane`,
  `Papers.arxiv_2501_10988.secondOrderTransitionDenom_ne_zero`.
* `Papers.arxiv_2501_10988.secondOrderTransitionCharFunFormula`,
  `Papers.arxiv_2501_10988.secondOrderTransitionCharFunFormula_def`,
  `Papers.arxiv_2501_10988.secondOrderTransitionCharFunFormula_apply`,
  `Papers.arxiv_2501_10988.secondOrderTransitionCharFunFormula_eq_mul_cpow_neg`,
  `Papers.arxiv_2501_10988.secondOrderTransitionCharFunFormula_kappa_zero`,
  `Papers.arxiv_2501_10988.secondOrderTransitionCharFunFormula_dt_zero`,
  `Papers.arxiv_2501_10988.secondOrderTransitionCharFunFormula_u_zero`.
* `Papers.arxiv_2501_10988.bcosShiftedCharFun`,
  `Papers.arxiv_2501_10988.bcosShiftedCharFun_def`,
  `Papers.arxiv_2501_10988.bcosShiftedCharFun_apply`,
  `Papers.arxiv_2501_10988.bcosShiftedCharFun_u_zero`.
* `Papers.arxiv_2501_10988.secondOrderTaylor_eq_completeSquare`,
  `Papers.arxiv_2501_10988.gaussianReal_map_sq_div_sqrt_noncentralChiSquared`,
  `Papers.arxiv_2501_10988.gaussianReal_map_secondOrderTaylor_noncentralChiSquared`,
  `Papers.arxiv_2501_10988.charFun_map_secondOrderTaylor`,
  `Papers.arxiv_2501_10988.integral_exp_secondOrderTaylor_gaussianReal`,
  `Papers.arxiv_2501_10988.condExp_exp_secondOrderTaylor_ae_eq`.
* `Papers.arxiv_2501_10988.bcosMomentIntegral`,
  `Papers.arxiv_2501_10988.bcosMomentIntegral_def`,
  `Papers.arxiv_2501_10988.bcosMomentIntegral_apply`,
  `Papers.arxiv_2501_10988.integrable_exp_mul_pow_gaussianReal`,
  `Papers.arxiv_2501_10988.bcosMomentIntegral_zero`,
  `Papers.arxiv_2501_10988.bcosMomentIntegral_succ`,
  `Papers.arxiv_2501_10988.bcosMomentIntegral_pos`,
  `Papers.arxiv_2501_10988.bcosMomentIntegral_one`,
  `Papers.arxiv_2501_10988.bcosMomentIntegral_two`,
  `Papers.arxiv_2501_10988.condExp_exp_mul_pow_secondOrderTaylor_ae_eq`.
* `Papers.arxiv_2501_10988.integral_cos_mul_pow_secondOrderTaylor_gaussianReal`,
  `Papers.arxiv_2501_10988.integral_cos_secondOrderTaylor_gaussianReal`,
  `Papers.arxiv_2501_10988.integral_cos_mul_secondOrderTaylor_gaussianReal`,
  `Papers.arxiv_2501_10988.integral_cos_mul_sq_secondOrderTaylor_gaussianReal`,
  `Papers.arxiv_2501_10988.condExp_cos_mul_pow_secondOrderTaylor_ae_eq`.

## Source correspondence

* `main.tex` (`arXiv:2501.10988v1`, Section 3):
  * `\label{eq:sde:characteristic_function}` and `\label{lemma:chf}` (Lemma 3.1):
    `secondOrderTransitionDenom`, `secondOrderTransitionCharFunFormula`,
    `charFun_map_secondOrderTaylor`, `integral_exp_secondOrderTaylor_gaussianReal`,
    `condExp_exp_secondOrderTaylor_ae_eq`.
  * `\label{eq:chf:proof:step}` and `\label{eq:chf:noncentral_chi_squared}`:
    `secondOrderTaylor_eq_completeSquare`,
    `gaussianReal_map_sq_div_sqrt_noncentralChiSquared`,
    `gaussianReal_map_secondOrderTaylor_noncentralChiSquared`.
  * `\label{def:Phi}`: `bcosShiftedCharFun`.
  * `\label{eq:def:j_k}` and `\label{lemma:j_k}` (Lemma 3.2):
    `bcosMomentIntegral`, `bcosMomentIntegral_succ`, `bcosMomentIntegral_pos`,
    `bcosMomentIntegral_one`, `bcosMomentIntegral_two`,
    `condExp_exp_mul_pow_secondOrderTaylor_ae_eq`.
  * Section 3 cosine moment identities (lines 291–295 and 349–354):
    `integral_cos_mul_pow_secondOrderTaylor_gaussianReal`,
    `integral_cos_secondOrderTaylor_gaussianReal`,
    `integral_cos_mul_secondOrderTaylor_gaussianReal`,
    `integral_cos_mul_sq_secondOrderTaylor_gaussianReal`,
    `condExp_cos_mul_pow_secondOrderTaylor_ae_eq`.

## Formalization Notes

In `arXiv:2501.10988v1` (Section 3):
* In the proof of Lemma 3.1, `\label{eq:chf:noncentral_chi_squared}` writes
  `/(1 - 2iu)^{-\nu/2}` in the denominator of the noncentral $\chi^2$ characteristic function
  instead of `/(1 - 2iu)^{\nu/2}` (equivalently `*(1 - 2iu)^{-\nu/2}`), and writes
  $\bar{\mu}^{\varphi,\zeta}$ in place of the scheme drift coefficient $\bar{m}^{\varphi,\zeta}$;
  the statement `\label{eq:sde:characteristic_function}` of Lemma 3.1 itself has the intended sign
  and coefficient.
* In the display specializing $k = 2$ (lines 351–354), the `+` sign between the two real-part
  summands is omitted at the line break and the numerator retains the unspecialized factor
  `(k - 1)` in place of `2 - 1 = 1`
  (`integral_cos_mul_sq_secondOrderTaylor_gaussianReal`).
-/

@[expose] public section

namespace Papers.arxiv_2501_10988

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### 1. Closed-Form Transition Characteristic Function and Shifted COS Kernel -/

section ClosedForm

/-- Complex denominator $1 - 2 i u \kappa \,\mathrm{d}t$ arising in the characteristic function
and Gaussian integration-by-parts recurrence of a second-order Taylor Markov transition. -/
noncomputable def secondOrderTransitionDenom (κ dt u : ℝ) : ℂ :=
  1 - 2 * Complex.I * (u : ℂ) * (κ : ℂ) * (dt : ℂ)

theorem secondOrderTransitionDenom_def (κ dt : ℝ) :
    secondOrderTransitionDenom κ dt =
      fun u : ℝ ↦ 1 - 2 * Complex.I * (u : ℂ) * (κ : ℂ) * (dt : ℂ) :=
  rfl

@[simp, grind =]
theorem secondOrderTransitionDenom_apply (κ dt u : ℝ) :
    secondOrderTransitionDenom κ dt u =
      1 - 2 * Complex.I * (u : ℂ) * (κ : ℂ) * (dt : ℂ) :=
  rfl

/-- The real part of `secondOrderTransitionDenom κ dt u` is identically `1`. -/
theorem re_secondOrderTransitionDenom (κ dt u : ℝ) :
    (secondOrderTransitionDenom κ dt u).re = 1 := by
  simp [secondOrderTransitionDenom_apply]

/-- The imaginary part of `secondOrderTransitionDenom κ dt u` is `-2 * u * κ * dt`. -/
theorem im_secondOrderTransitionDenom (κ dt u : ℝ) :
    (secondOrderTransitionDenom κ dt u).im = -2 * u * κ * dt := by
  simp only [secondOrderTransitionDenom_apply, Complex.sub_im, Complex.one_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Since its real part is `1 > 0`, `secondOrderTransitionDenom κ dt u` always lies in the slit
complex plane `Complex.slitPlane`, avoiding the principal square-root branch cut. -/
theorem secondOrderTransitionDenom_mem_slitPlane (κ dt u : ℝ) :
    secondOrderTransitionDenom κ dt u ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [re_secondOrderTransitionDenom]; exact zero_lt_one))

/-- Since its real part is `1`, `secondOrderTransitionDenom κ dt u` is never zero. -/
theorem secondOrderTransitionDenom_ne_zero (κ dt u : ℝ) :
    secondOrderTransitionDenom κ dt u ≠ 0 :=
  Complex.ne_zero_of_re_pos (by rw [re_secondOrderTransitionDenom]; exact zero_lt_one)

/-- Closed-form characteristic function
$$\frac{\exp\bigl(i u (x + m\,\mathrm{d}t) -
  \frac{u^2 s^2\,\mathrm{d}t}{2(1 - 2 i u \kappa\,\mathrm{d}t)}\bigr)}
  {(1 - 2 i u \kappa\,\mathrm{d}t)^{1/2}}$$
of the second-order Taylor transition $x + m\,\mathrm{d}t + s\xi + \kappa\xi^2$ for
$\xi \sim \mathcal{N}(0, \mathrm{d}t)$, using the principal complex square root. -/
noncomputable def secondOrderTransitionCharFunFormula (x m s κ dt u : ℝ) : ℂ :=
  Complex.exp (Complex.I * u * (x + m * dt) -
    ((u ^ 2 * s ^ 2 * dt : ℝ) : ℂ) / (2 * secondOrderTransitionDenom κ dt u)) /
    (secondOrderTransitionDenom κ dt u) ^ ((1 / 2 : ℂ))

theorem secondOrderTransitionCharFunFormula_def (x m s κ dt : ℝ) :
    secondOrderTransitionCharFunFormula x m s κ dt =
      fun u ↦ Complex.exp (Complex.I * u * (x + m * dt) -
        ((u ^ 2 * s ^ 2 * dt : ℝ) : ℂ) / (2 * secondOrderTransitionDenom κ dt u)) /
        (secondOrderTransitionDenom κ dt u) ^ ((1 / 2 : ℂ)) :=
  rfl

@[simp, grind =]
theorem secondOrderTransitionCharFunFormula_apply (x m s κ dt u : ℝ) :
    secondOrderTransitionCharFunFormula x m s κ dt u =
      Complex.exp (Complex.I * u * (x + m * dt) -
        ((u ^ 2 * s ^ 2 * dt : ℝ) : ℂ) / (2 * secondOrderTransitionDenom κ dt u)) /
        (secondOrderTransitionDenom κ dt u) ^ ((1 / 2 : ℂ)) :=
  rfl

/-- Multiplication-by-negative-power representation of `secondOrderTransitionCharFunFormula` via
`(secondOrderTransitionDenom κ dt u) ^ (-(1 : ℂ) / 2)`. -/
theorem secondOrderTransitionCharFunFormula_eq_mul_cpow_neg (x m s κ dt u : ℝ) :
    secondOrderTransitionCharFunFormula x m s κ dt u =
      Complex.exp (Complex.I * u * (x + m * dt) -
        ((u ^ 2 * s ^ 2 * dt : ℝ) : ℂ) / (2 * secondOrderTransitionDenom κ dt u)) *
        (secondOrderTransitionDenom κ dt u) ^ (-(1 : ℂ) / 2) := by
  rw [secondOrderTransitionCharFunFormula_apply, div_eq_mul_inv, neg_div, Complex.cpow_neg]

/-- When the quadratic coefficient vanishes (`κ = 0`), `secondOrderTransitionCharFunFormula`
reduces to the Gaussian characteristic function with mean `x + m * dt` and variance `s ^ 2 * dt`. -/
@[simp high]
theorem secondOrderTransitionCharFunFormula_kappa_zero (x m s dt u : ℝ) :
    secondOrderTransitionCharFunFormula x m s 0 dt u =
      Complex.exp (Complex.I * u * (x + m * dt) - ((u ^ 2 * s ^ 2 * dt : ℝ) : ℂ) / 2) := by
  simp [secondOrderTransitionCharFunFormula_apply]

/-- At zero time step (`dt = 0`), `secondOrderTransitionCharFunFormula` reduces to the Dirac
characteristic function `exp (I * u * x)`. -/
@[simp high]
theorem secondOrderTransitionCharFunFormula_dt_zero (x m s κ u : ℝ) :
    secondOrderTransitionCharFunFormula x m s κ 0 u =
      Complex.exp (Complex.I * u * x) := by
  simp [secondOrderTransitionCharFunFormula_apply]

/-- At frequency `u = 0`, `secondOrderTransitionCharFunFormula` evaluates to `1`. -/
@[simp high]
theorem secondOrderTransitionCharFunFormula_u_zero (x m s κ dt : ℝ) :
    secondOrderTransitionCharFunFormula x m s κ dt 0 = 1 := by
  simp [secondOrderTransitionCharFunFormula_apply]

/-- Shifted characteristic function kernel
$\Phi(u \mid x) = \phi(u \mid x)\exp(-i u a)$ used in the Fourier cosine expansion on $[a, b]$. -/
noncomputable def bcosShiftedCharFun (a x m s κ dt u : ℝ) : ℂ :=
  secondOrderTransitionCharFunFormula x m s κ dt u * Complex.exp (-Complex.I * u * a)

theorem bcosShiftedCharFun_def (a x m s κ dt : ℝ) :
    bcosShiftedCharFun a x m s κ dt =
      fun u ↦ secondOrderTransitionCharFunFormula x m s κ dt u *
        Complex.exp (-Complex.I * u * a) :=
  rfl

@[simp, grind =]
theorem bcosShiftedCharFun_apply (a x m s κ dt u : ℝ) :
    bcosShiftedCharFun a x m s κ dt u =
      secondOrderTransitionCharFunFormula x m s κ dt u * Complex.exp (-Complex.I * u * a) :=
  rfl

/-- At frequency `u = 0`, `bcosShiftedCharFun` evaluates to `1`. -/
@[simp high]
theorem bcosShiftedCharFun_u_zero (a x m s κ dt : ℝ) :
    bcosShiftedCharFun a x m s κ dt 0 = 1 := by
  simp [bcosShiftedCharFun_apply]

end ClosedForm

/-! ### 2. Characteristic Function of Second-Order Taylor Markov Transitions -/

section CharacteristicFunction

/-- Completing the square for the second-order Taylor increment when the quadratic diffusion
coefficient `κ` is nonzero. -/
theorem secondOrderTaylor_eq_completeSquare (x m s : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (dt dw : ℝ) :
    x + m * dt + s * dw + κ * dw ^ 2 =
      x + m * dt - s ^ 2 / (4 * κ) + κ * (dw + s / (2 * κ)) ^ 2 := by
  field_simp
  ring

/-- For a positive time step `0 < dt`, the standardized shifted square
`((ξ + s / (2 * κ)) / √dt) ^ 2` of `ξ ~ N(0, dt)` has the noncentral chi-squared law of degree `1`
and noncentrality `‖s / (2 * κ * √dt)‖₊ ^ 2`. -/
theorem gaussianReal_map_sq_div_sqrt_noncentralChiSquared (s κ : ℝ) {dt : ℝ≥0} (hdt : 0 < dt) :
    (gaussianReal 0 dt).map (fun ξ : ℝ ↦ ((ξ + s / (2 * κ)) / Real.sqrt dt) ^ 2) =
      TauCeti.Probability.noncentralChiSquaredMeasure 1
        (‖s / (2 * κ * Real.sqrt dt)‖₊ ^ 2) := by
  have hdt_real : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have hcomp : (fun ξ : ℝ ↦ ((ξ + s / (2 * κ)) / Real.sqrt dt) ^ 2) =
      (fun z : ℝ ↦ z ^ 2) ∘
        fun ξ : ℝ ↦ s / (2 * κ * Real.sqrt dt) + (Real.sqrt dt)⁻¹ * ξ := by
    funext ξ
    simp only [Function.comp_apply]
    congr 1
    rw [add_div, div_div, div_eq_inv_mul, add_comm]
  have hvar : NNReal.mk (((Real.sqrt dt)⁻¹) ^ 2) (sq_nonneg _) * dt = 1 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hdt_real.le]
    exact inv_mul_cancel₀ hdt_real.ne'
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, hvar,
    TauCeti.Probability.gaussianReal_map_sq_noncentral]

/-- When `0 < dt` and `κ ≠ 0`, the second-order Taylor transition law under `N(0, dt)` is an
affine pushforward of the degree-one noncentral chi-squared distribution. -/
theorem gaussianReal_map_secondOrderTaylor_noncentralChiSquared
    (x m s : ℝ) {κ : ℝ} (hκ : κ ≠ 0) {dt : ℝ≥0} (hdt : 0 < dt) :
    (gaussianReal 0 dt).map (fun ξ : ℝ ↦ x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2) =
      (TauCeti.Probability.noncentralChiSquaredMeasure 1
        (‖s / (2 * κ * Real.sqrt dt)‖₊ ^ 2)).map
        (fun χ : ℝ ↦ x + m * (dt : ℝ) - s ^ 2 / (4 * κ) + κ * (dt : ℝ) * χ) := by
  have hdt_real : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  rw [← gaussianReal_map_sq_div_sqrt_noncentralChiSquared s κ hdt,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext ξ
  simp only [Function.comp_apply, div_pow, Real.sq_sqrt hdt_real.le]
  rw [secondOrderTaylor_eq_completeSquare x m s hκ (dt : ℝ) ξ]
  have hmul : (dt : ℝ) * ((ξ + s / (2 * κ)) ^ 2 / (dt : ℝ)) = (ξ + s / (2 * κ)) ^ 2 :=
    mul_div_cancel₀ _ hdt_real.ne'
  calc
    x + m * (dt : ℝ) - s ^ 2 / (4 * κ) + κ * (ξ + s / (2 * κ)) ^ 2 =
        x + m * (dt : ℝ) - s ^ 2 / (4 * κ) +
          κ * ((dt : ℝ) * ((ξ + s / (2 * κ)) ^ 2 / (dt : ℝ))) := by rw [hmul]
    _ = x + m * (dt : ℝ) - s ^ 2 / (4 * κ) +
          κ * (dt : ℝ) * ((ξ + s / (2 * κ)) ^ 2 / (dt : ℝ)) := by ring

/-- Unconditional closed-form characteristic function of the second-order Taylor transition
`ξ ↦ x + m * dt + s * ξ + κ * ξ ^ 2` under `gaussianReal 0 dt`, valid for all real parameters
`x m s κ u : ℝ` and all `dt : ℝ≥0` (including `dt = 0` and `κ = 0`). -/
theorem charFun_map_secondOrderTaylor (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    charFun ((gaussianReal 0 dt).map
      (fun ξ : ℝ ↦ x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) u =
      secondOrderTransitionCharFunFormula x m s κ dt u := by
  rcases eq_or_ne dt 0 with rfl | hdt_ne
  · rw [charFun_apply_real, gaussianReal_zero_var, integral_map (by fun_prop) (by fun_prop),
      integral_dirac, NNReal.coe_zero, secondOrderTransitionCharFunFormula_dt_zero]
    congr 1
    push_cast
    ring
  rcases eq_or_ne κ 0 with rfl | hκ
  · have hlin : (fun ξ : ℝ ↦ x + m * (dt : ℝ) + s * ξ + (0 : ℝ) * ξ ^ 2) =
        fun ξ : ℝ ↦ (x + m * (dt : ℝ)) + s * ξ := by
      funext ξ
      ring
    rw [hlin, TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero,
      charFun_gaussianReal, secondOrderTransitionCharFunFormula_kappa_zero]
    congr 1
    push_cast
    ring
  · have hdt : 0 < dt := pos_iff_ne_zero.mpr hdt_ne
    have hdt_real : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
    let c : ℝ := x + m * (dt : ℝ) - s ^ 2 / (4 * κ)
    let r : ℝ := κ * (dt : ℝ)
    let l : ℝ≥0 := ‖s / (2 * κ * Real.sqrt dt)‖₊ ^ 2
    let ν : Measure ℝ := TauCeti.Probability.noncentralChiSquaredMeasure 1 l
    have hchar_aff :
        charFun (ν.map (fun χ : ℝ ↦ c + r * χ)) u =
          Complex.exp (Complex.I * u * c) * charFun ν (r * u) := by
      rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
        ← integral_const_mul]
      congr with χ
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [gaussianReal_map_secondOrderTaylor_noncentralChiSquared x m s hκ hdt]
    change charFun (ν.map (fun χ : ℝ ↦ c + r * χ)) u =
      secondOrderTransitionCharFunFormula x m s κ dt u
    rw [hchar_aff,
      TauCeti.Probability.charFun_noncentralChiSquaredMeasure zero_le_one l (r * u),
      secondOrderTransitionCharFunFormula_eq_mul_cpow_neg]
    have hdenom : 1 - 2 * Complex.I * ((r * u : ℝ) : ℂ) =
        secondOrderTransitionDenom κ dt u := by
      simp only [r, secondOrderTransitionDenom_apply]
      push_cast
      ring
    have hl_coe : ((l : ℝ≥0) : ℂ) = ((s : ℂ) ^ 2) / (4 * (κ : ℂ) ^ 2 * (dt : ℂ)) := by
      have hl_real : (l : ℝ) = s ^ 2 / (4 * κ ^ 2 * (dt : ℝ)) := by
        simp only [l, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
          Real.sq_sqrt hdt_real.le]
        ring
      exact_mod_cast hl_real
    have hD_ne : secondOrderTransitionDenom κ dt u ≠ 0 :=
      secondOrderTransitionDenom_ne_zero κ dt u
    have hκ_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    have hdt_c_ne : ((dt : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt_real.ne'
    rw [hdenom, ← mul_assoc, mul_right_comm (Complex.exp _), ← Complex.exp_add]
    congr 1
    congr 1
    simp only [hl_coe, c, r]
    push_cast
    have hD_def : secondOrderTransitionDenom κ dt u =
        1 - 2 * Complex.I * (u : ℂ) * (κ : ℂ) * ((dt : ℝ) : ℂ) := rfl
    field_simp [hD_ne, hκ_ne, hdt_c_ne]
    rw [hD_def]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Gaussian expectation form of the second-order Taylor transition characteristic function. -/
theorem integral_exp_secondOrderTaylor_gaussianReal (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    ∫ ξ : ℝ, Complex.exp
        (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) ∂(gaussianReal 0 dt) =
      secondOrderTransitionCharFunFormula x m s κ dt u := by
  rw [← charFun_map_secondOrderTaylor x m s κ dt u, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  congr with ξ
  congr 1
  push_cast
  ring

/-- On any filtered real pre-Brownian motion `(ℱ, W, P)` and `t₀ ≤ t₁` (`dt = t₁ - t₀`), the
conditional expectation given `ℱ t₀` of
`exp(i u (x + m dt + s (W t₁ - W t₀) + κ (W t₁ - W t₀)^2))` equals
`secondOrderTransitionCharFunFormula x m s κ (t₁ - t₀) u` almost surely. -/
theorem condExp_exp_secondOrderTaylor_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (x m s κ u : ℝ) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    P[fun ω ↦ Complex.exp (Complex.I * u *
        (x + m * ((t₁ - t₀ : ℝ≥0) : ℝ) + s * (W t₁ ω - W t₀ ω) +
          κ * (W t₁ ω - W t₀ ω) ^ 2)) | ℱ t₀] =ᵐ[P]
      fun _ ↦ secondOrderTransitionCharFunFormula x m s κ ((t₁ - t₀ : ℝ≥0) : ℝ) u := by
  let dt : ℝ≥0 := t₁ - t₀
  let f : ℝ → ℂ := fun ξ ↦
    Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2))
  have hf : StronglyMeasurable f := by fun_prop
  have hcond := hW.condExp_comp_sub_eq_integral ht hf
  have hint : ∫ ω, f (W t₁ ω - W t₀ ω) ∂P =
      secondOrderTransitionCharFunFormula x m s κ (dt : ℝ) u := by
    calc
      ∫ ω, f (W t₁ ω - W t₀ ω) ∂P = ∫ ξ, f ξ ∂gaussianReal 0 dt := by
        simpa only [Function.comp_apply, Pi.sub_apply] using
          (hW.hasLaw_sub_of_le ht).integral_comp (f := f) (by fun_prop)
      _ = secondOrderTransitionCharFunFormula x m s κ (dt : ℝ) u :=
        integral_exp_secondOrderTaylor_gaussianReal x m s κ dt u
  have hfun :
      (fun ω ↦ Complex.exp (Complex.I * u *
        (x + m * ((t₁ - t₀ : ℝ≥0) : ℝ) + s * (W t₁ ω - W t₀ ω) +
          κ * (W t₁ ω - W t₀ ω) ^ 2))) =
      fun ω ↦ f (W t₁ ω - W t₀ ω) := by
    ext ω
    simp [f, dt]
  rw [hfun]
  simpa only [hint, dt] using hcond

end CharacteristicFunction

/-! ### 3. Gaussian Integration-by-Parts Recurrence for `J_k(x | u)` and Cosine Moments -/

section MomentRecurrence

/-- Gaussian moment-characteristic integral
$$J_k(x \mid u) = \int_{\mathbb{R}} \exp\bigl(i u (x + m\,\mathrm{d}t + s\xi + \kappa\xi^2)\bigr)
  \xi^k\,\mathrm{d}\mathcal{N}(0, \mathrm{d}t)(\xi)$$
associated with a second-order Taylor Markov transition. -/
noncomputable def bcosMomentIntegral (k : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) *
    (ξ : ℂ) ^ k ∂(gaussianReal 0 dt)

theorem bcosMomentIntegral_def (k : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) :
    bcosMomentIntegral k x m s κ dt =
      fun u : ℝ ↦ ∫ ξ : ℝ, Complex.exp
        (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) *
        (ξ : ℂ) ^ k ∂(gaussianReal 0 dt) :=
  rfl

@[simp, grind =]
theorem bcosMomentIntegral_apply (k : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    bcosMomentIntegral k x m s κ dt u =
      ∫ ξ : ℝ, Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) *
        (ξ : ℂ) ^ k ∂(gaussianReal 0 dt) :=
  rfl

/-- For every `k : ℕ`, the oscillatory polynomial integrand
`ξ ↦ exp(i u (x + m dt + s ξ + κ ξ^2)) * ξ^k` is integrable under `gaussianReal 0 dt`. -/
theorem integrable_exp_mul_pow_gaussianReal (k : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) * (ξ : ℂ) ^ k)
      (gaussianReal 0 dt) := by
  refine (memLp_id_gaussianReal (μ := 0) (v := dt) k).integrable_norm_pow'.mono' (by fun_prop)
    (ae_of_all _ fun ξ ↦ ?_)
  have hexp : Complex.I * (u : ℂ) *
        (((x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2 : ℝ) : ℂ)) =
      (((u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, norm_pow, Complex.norm_real]
  have hnorm_one : ‖Complex.exp (Complex.I * (u : ℂ) *
      (((x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2 : ℝ) : ℂ)))‖ = 1 := by
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  simp only [id_eq]
  push_cast at hnorm_one ⊢
  rw [hnorm_one, one_mul]

/-- At order `k = 0`, `bcosMomentIntegral` coincides with the closed-form transition characteristic
function `secondOrderTransitionCharFunFormula`. -/
@[simp high]
theorem bcosMomentIntegral_zero (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    bcosMomentIntegral 0 x m s κ dt u = secondOrderTransitionCharFunFormula x m s κ dt u := by
  simp [integral_exp_secondOrderTaylor_gaussianReal]

private lemma hasDerivAt_exp_mul_pow (n : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) (u ξ : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * y + κ * y ^ 2)) *
        (y : ℂ) ^ n)
      (Complex.I * u * s *
          (Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) * (ξ : ℂ) ^ n) +
        2 * Complex.I * u * κ *
          (Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) *
            (ξ : ℂ) ^ (n + 1)) +
        (n : ℂ) *
          (Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) *
            (ξ : ℂ) ^ (n - 1)))
      ξ := by
  have hpoly_real : HasDerivAt (fun y : ℝ ↦ x + m * (dt : ℝ) + s * y + κ * y ^ 2)
      (s + 2 * κ * ξ) ξ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ x + m * (dt : ℝ) + s * y) (0 + s * 1) ξ :=
      (hasDerivAt_const ξ (x + m * (dt : ℝ))).add ((hasDerivAt_id ξ).const_mul s)
    have h2 : HasDerivAt (fun y : ℝ ↦ κ * y ^ 2) (κ * ((2 : ℕ) * ξ ^ (2 - 1))) ξ :=
      (hasDerivAt_pow 2 ξ).const_mul κ
    convert h1.add h2 using 1
    push_cast
    ring
  have hpoly_c : HasDerivAt (fun y : ℝ ↦ ((x + m * (dt : ℝ) + s * y + κ * y ^ 2 : ℝ) : ℂ))
      (((s + 2 * κ * ξ : ℝ) : ℂ)) ξ :=
    hpoly_real.ofReal_comp
  have hphase : HasDerivAt
      (fun y : ℝ ↦ Complex.I * (u : ℂ) * ((x + m * (dt : ℝ) + s * y + κ * y ^ 2 : ℝ) : ℂ))
      (Complex.I * (u : ℂ) * ((s + 2 * κ * ξ : ℝ) : ℂ)) ξ :=
    hpoly_c.const_mul (Complex.I * (u : ℂ))
  have hexp : HasDerivAt
      (fun y : ℝ ↦ Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * y + κ * y ^ 2)))
      (Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) *
        (Complex.I * (u : ℂ) * ((s + 2 * κ * ξ : ℝ) : ℂ))) ξ := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] using hphase.cexp
  have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ n) ((n : ℂ) * (ξ : ℂ) ^ (n - 1)) ξ := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using
      (hasDerivAt_pow n ξ).ofReal_comp
  convert hexp.mul hpow using 1
  push_cast
  ring

/-- Successor form of the Gaussian integration-by-parts recurrence for `bcosMomentIntegral`:
valid unconditionally for all `k : ℕ`, `x m s κ u : ℝ`, and `dt : ℝ≥0`. -/
theorem bcosMomentIntegral_succ (k : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    bcosMomentIntegral (k + 1) x m s κ dt u =
      (Complex.I * u * s * (dt : ℝ)) / secondOrderTransitionDenom κ dt u *
        bcosMomentIntegral k x m s κ dt u +
      ((k : ℂ) * (dt : ℝ)) / secondOrderTransitionDenom κ dt u *
        bcosMomentIntegral (k - 1) x m s κ dt u := by
  let E : ℝ → ℂ := fun ξ ↦
    Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2))
  let f : ℝ → ℂ := fun ξ ↦ E ξ * (ξ : ℂ) ^ k
  let g₁ : ℝ → ℂ := fun ξ ↦ Complex.I * u * s * (E ξ * (ξ : ℂ) ^ k)
  let g₂ : ℝ → ℂ := fun ξ ↦ 2 * Complex.I * u * κ * (E ξ * (ξ : ℂ) ^ (k + 1))
  let g₃ : ℝ → ℂ := fun ξ ↦ (k : ℂ) * (E ξ * (ξ : ℂ) ^ (k - 1))
  let f' : ℝ → ℂ := fun ξ ↦ g₁ ξ + g₂ ξ + g₃ ξ
  have hf_deriv : ∀ ξ, HasDerivAt f (f' ξ) ξ := fun ξ ↦
    hasDerivAt_exp_mul_pow k x m s κ dt u ξ
  have hf_diff : Differentiable ℝ f := fun ξ ↦ (hf_deriv ξ).differentiableAt
  have hder_eq : deriv f = f' := funext fun ξ ↦ (hf_deriv ξ).deriv
  have hsub_eq : (fun ξ : ℝ ↦ (ξ - 0) • f ξ) = fun ξ : ℝ ↦ E ξ * (ξ : ℂ) ^ (k + 1) := by
    funext ξ
    simp only [sub_zero, Complex.real_smul, f, pow_succ]
    ring
  have hxf_int : Integrable (fun ξ : ℝ ↦ (ξ - 0) • f ξ) (gaussianReal 0 dt) := by
    rw [hsub_eq]
    exact integrable_exp_mul_pow_gaussianReal (k + 1) x m s κ dt u
  have hg₁ : Integrable g₁ (gaussianReal 0 dt) :=
    (integrable_exp_mul_pow_gaussianReal k x m s κ dt u).const_mul (Complex.I * u * s)
  have hg₂ : Integrable g₂ (gaussianReal 0 dt) :=
    (integrable_exp_mul_pow_gaussianReal (k + 1) x m s κ dt u).const_mul (2 * Complex.I * u * κ)
  have hg₃ : Integrable g₃ (gaussianReal 0 dt) :=
    (integrable_exp_mul_pow_gaussianReal (k - 1) x m s κ dt u).const_mul (k : ℂ)
  have hg₁₂ : Integrable (fun ξ ↦ g₁ ξ + g₂ ξ) (gaussianReal 0 dt) := hg₁.add hg₂
  have hdf_int : Integrable (deriv f) (gaussianReal 0 dt) := by
    rw [hder_eq]
    exact hg₁₂.add hg₃
  have hibp := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
    0 dt f hf_diff hxf_int hdf_int
  rw [hsub_eq, hder_eq] at hibp
  have hint_lhs : ∫ ξ, E ξ * (ξ : ℂ) ^ (k + 1) ∂(gaussianReal 0 dt) =
      bcosMomentIntegral (k + 1) x m s κ dt u := rfl
  have hint_rhs : ∫ ξ, f' ξ ∂(gaussianReal 0 dt) =
      Complex.I * u * s * bcosMomentIntegral k x m s κ dt u +
        2 * Complex.I * u * κ * bcosMomentIntegral (k + 1) x m s κ dt u +
        (k : ℂ) * bcosMomentIntegral (k - 1) x m s κ dt u := by
    have hsplit₁ := integral_add hg₁₂ hg₃
    have hsplit₂ := integral_add hg₁ hg₂
    dsimp only [f']
    rw [hsplit₁, hsplit₂]
    dsimp only [g₁, g₂, g₃]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  rw [hint_lhs, hint_rhs, Complex.real_smul] at hibp
  have hD_ne : secondOrderTransitionDenom κ dt u ≠ 0 :=
    secondOrderTransitionDenom_ne_zero κ dt u
  have hdiv :
      bcosMomentIntegral (k + 1) x m s κ dt u =
        ((Complex.I * u * s * (dt : ℝ)) * bcosMomentIntegral k x m s κ dt u +
          ((k : ℂ) * (dt : ℝ)) * bcosMomentIntegral (k - 1) x m s κ dt u) /
          secondOrderTransitionDenom κ dt u := by
    rw [eq_div_iff hD_ne, secondOrderTransitionDenom_apply]
    linear_combination hibp
  rw [hdiv]
  ring

/-- Positive-index Gaussian integration-by-parts recurrence for `bcosMomentIntegral`: for every
`k ≥ 1`, `x m s κ u : ℝ`, and `dt : ℝ≥0`, `J_k` is expressed in terms of `J_{k-1}` and `J_{k-2}`. -/
theorem bcosMomentIntegral_pos {k : ℕ} (hk : 1 ≤ k) (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    bcosMomentIntegral k x m s κ dt u =
      (Complex.I * u * s * (dt : ℝ)) / secondOrderTransitionDenom κ dt u *
        bcosMomentIntegral (k - 1) x m s κ dt u +
      (((k - 1 : ℕ) : ℂ) * (dt : ℝ)) / secondOrderTransitionDenom κ dt u *
        bcosMomentIntegral (k - 2) x m s κ dt u := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hk_sub : (k - 1) - 1 = k - 2 := rfl
  conv_lhs => rw [hk_eq]
  rw [bcosMomentIntegral_succ (k - 1) x m s κ dt u, hk_sub]

/-- Explicit closed form of `bcosMomentIntegral` at order `k = 1`. -/
theorem bcosMomentIntegral_one (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    bcosMomentIntegral 1 x m s κ dt u =
      (Complex.I * u * s * (dt : ℝ)) / secondOrderTransitionDenom κ dt u *
        secondOrderTransitionCharFunFormula x m s κ dt u := by
  rw [bcosMomentIntegral_succ 0 x m s κ dt u]
  simp

/-- Explicit closed form of `bcosMomentIntegral` at order `k = 2`. -/
theorem bcosMomentIntegral_two (x m s κ : ℝ) (dt : ℝ≥0) (u : ℝ) :
    bcosMomentIntegral 2 x m s κ dt u =
      (((Complex.I * u * s * (dt : ℝ)) / secondOrderTransitionDenom κ dt u) ^ 2 +
        (dt : ℂ) / secondOrderTransitionDenom κ dt u) *
        secondOrderTransitionCharFunFormula x m s κ dt u := by
  rw [bcosMomentIntegral_succ 1 x m s κ dt u, bcosMomentIntegral_one]
  simp only [Nat.cast_one, one_mul, Nat.sub_self, bcosMomentIntegral_zero]
  ring

/-- On any filtered real pre-Brownian motion `(ℱ, W, P)` and `t₀ ≤ t₁` (`dt = t₁ - t₀`), the
conditional expectation given `ℱ t₀` of
`exp(i u (x + m dt + s (W t₁ - W t₀) + κ (W t₁ - W t₀)^2)) * (W t₁ - W t₀)^k` equals
`bcosMomentIntegral k x m s κ (t₁ - t₀) u` almost surely. -/
theorem condExp_exp_mul_pow_secondOrderTaylor_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (k : ℕ) (x m s κ u : ℝ) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    P[fun ω ↦ Complex.exp (Complex.I * u *
        (x + m * ((t₁ - t₀ : ℝ≥0) : ℝ) + s * (W t₁ ω - W t₀ ω) +
          κ * (W t₁ ω - W t₀ ω) ^ 2)) *
        ((W t₁ ω - W t₀ ω : ℝ) : ℂ) ^ k | ℱ t₀] =ᵐ[P]
      fun _ ↦ bcosMomentIntegral k x m s κ (t₁ - t₀) u := by
  let dt : ℝ≥0 := t₁ - t₀
  let f : ℝ → ℂ := fun ξ ↦
    Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) * (ξ : ℂ) ^ k
  have hf : StronglyMeasurable f := by fun_prop
  have hcond := hW.condExp_comp_sub_eq_integral ht hf
  have hint : ∫ ω, f (W t₁ ω - W t₀ ω) ∂P = bcosMomentIntegral k x m s κ dt u := by
    calc
      ∫ ω, f (W t₁ ω - W t₀ ω) ∂P = ∫ ξ, f ξ ∂gaussianReal 0 dt := by
        simpa only [Function.comp_apply, Pi.sub_apply] using
          (hW.hasLaw_sub_of_le ht).integral_comp (f := f) (by fun_prop)
      _ = bcosMomentIntegral k x m s κ dt u := rfl
  have hfun :
      (fun ω ↦ Complex.exp (Complex.I * u *
        (x + m * ((t₁ - t₀ : ℝ≥0) : ℝ) + s * (W t₁ ω - W t₀ ω) +
          κ * (W t₁ ω - W t₀ ω) ^ 2)) *
        ((W t₁ ω - W t₀ ω : ℝ) : ℂ) ^ k) =
      fun ω ↦ f (W t₁ ω - W t₀ ω) := by
    ext ω
    simp [f, dt]
  rw [hfun]
  simpa only [hint, dt] using hcond

/-- Real-part Fourier cosine moment expectation identity on `[a, b]` (`a < b`) for all mode
indices `l : ℕ` and moment orders `k : ℕ`. -/
theorem integral_cos_mul_pow_secondOrderTaylor_gaussianReal
    {a b : ℝ} (hab : a < b) (l k : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) :
    ∫ ξ : ℝ, Real.cos ((l : ℝ) * Real.pi *
        ((x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2) - a) / (b - a)) * ξ ^ k
      ∂(gaussianReal 0 dt) =
      (bcosMomentIntegral k x m s κ dt ((l : ℝ) * Real.pi / (b - a)) *
        Complex.exp (-Complex.I * ((l : ℝ) * Real.pi * a / (b - a)))).re := by
  let u : ℝ := (l : ℝ) * Real.pi / (b - a)
  let c : ℂ := Complex.exp (-Complex.I * ((l : ℝ) * Real.pi * a / (b - a)))
  have hba_c : ((b : ℂ) - (a : ℂ)) ≠ 0 := by
    simpa only [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  have hint_prod : bcosMomentIntegral k x m s κ dt u * c =
      ∫ ξ : ℝ, (Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) *
        (ξ : ℂ) ^ k) * c ∂(gaussianReal 0 dt) := by
    rw [bcosMomentIntegral_apply, ← integral_mul_const]
  have hint_int : Integrable (fun ξ : ℝ ↦
      (Complex.exp (Complex.I * u * (x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2)) *
        (ξ : ℂ) ^ k) * c) (gaussianReal 0 dt) :=
    (integrable_exp_mul_pow_gaussianReal k x m s κ dt u).mul_const c
  change _ = (bcosMomentIntegral k x m s κ dt u * c).re
  rw [hint_prod, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_int]
  congr with ξ
  simp only [Complex.reCLM_apply, c, u]
  let y : ℝ := x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2
  let θ : ℝ := (l : ℝ) * Real.pi * (y - a) / (b - a)
  have hreord :
      (Complex.exp (Complex.I * ↑((l : ℝ) * Real.pi / (b - a)) *
          ((x : ℂ) + (m : ℂ) * ((dt : ℝ) : ℂ) + (s : ℂ) * (ξ : ℂ) + (κ : ℂ) * (ξ : ℂ) ^ 2)) *
        (ξ : ℂ) ^ k) *
        Complex.exp (-Complex.I *
          (((l : ℝ) : ℂ) * (Real.pi : ℂ) * (a : ℂ) / ((b : ℂ) - (a : ℂ)))) =
      Complex.exp ((θ : ℂ) * Complex.I) * ((ξ ^ k : ℝ) : ℂ) := by
    rw [mul_right_comm, ← Complex.exp_add, Complex.ofReal_pow]
    congr 1
    congr 1
    simp only [θ, y]
    push_cast
    field_simp [hba_c]
    ring
  rw [hreord]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, θ, y]

private lemma exp_neg_mul_mode_eq (a b : ℝ) (l : ℕ) :
    Complex.exp (-Complex.I *
        (((l : ℝ) : ℂ) * (Real.pi : ℂ) * (a : ℂ) / ((b : ℂ) - (a : ℂ)))) =
      Complex.exp (-Complex.I * ↑((l : ℝ) * Real.pi / (b - a)) * (a : ℂ)) := by
  congr 1
  push_cast
  ring

/-- Order `k = 0` Fourier cosine expectation identity in terms of `bcosShiftedCharFun`. -/
theorem integral_cos_secondOrderTaylor_gaussianReal
    {a b : ℝ} (hab : a < b) (l : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) :
    ∫ ξ : ℝ, Real.cos ((l : ℝ) * Real.pi *
        ((x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2) - a) / (b - a))
      ∂(gaussianReal 0 dt) =
      (bcosShiftedCharFun a x m s κ dt ((l : ℝ) * Real.pi / (b - a))).re := by
  have h := integral_cos_mul_pow_secondOrderTaylor_gaussianReal hab l 0 x m s κ dt
  simp only [pow_zero, mul_one, bcosMomentIntegral_zero] at h
  rw [h, bcosShiftedCharFun_apply, exp_neg_mul_mode_eq]

/-- Order `k = 1` Fourier cosine Brownian-increment expectation identity in terms of
`bcosShiftedCharFun`. -/
theorem integral_cos_mul_secondOrderTaylor_gaussianReal
    {a b : ℝ} (hab : a < b) (l : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) :
    ∫ ξ : ℝ, Real.cos ((l : ℝ) * Real.pi *
        ((x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2) - a) / (b - a)) * ξ
      ∂(gaussianReal 0 dt) =
      ((Complex.I * ((l : ℝ) * Real.pi / (b - a)) * s * (dt : ℝ)) /
        secondOrderTransitionDenom κ dt ((l : ℝ) * Real.pi / (b - a)) *
        bcosShiftedCharFun a x m s κ dt ((l : ℝ) * Real.pi / (b - a))).re := by
  have h := integral_cos_mul_pow_secondOrderTaylor_gaussianReal hab l 1 x m s κ dt
  simp only [pow_one, bcosMomentIntegral_one] at h
  rw [h, bcosShiftedCharFun_apply, exp_neg_mul_mode_eq]
  congr 1
  push_cast
  ring

/-- Order `k = 2` Fourier cosine squared-increment expectation identity in terms of
`bcosShiftedCharFun`. -/
theorem integral_cos_mul_sq_secondOrderTaylor_gaussianReal
    {a b : ℝ} (hab : a < b) (l : ℕ) (x m s κ : ℝ) (dt : ℝ≥0) :
    ∫ ξ : ℝ, Real.cos ((l : ℝ) * Real.pi *
        ((x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2) - a) / (b - a)) * ξ ^ 2
      ∂(gaussianReal 0 dt) =
      (((Complex.I * ((l : ℝ) * Real.pi / (b - a)) * s * (dt : ℝ)) /
          secondOrderTransitionDenom κ dt ((l : ℝ) * Real.pi / (b - a))) ^ 2 *
          bcosShiftedCharFun a x m s κ dt ((l : ℝ) * Real.pi / (b - a))).re +
        (((dt : ℂ) / secondOrderTransitionDenom κ dt ((l : ℝ) * Real.pi / (b - a))) *
          bcosShiftedCharFun a x m s κ dt ((l : ℝ) * Real.pi / (b - a))).re := by
  have h := integral_cos_mul_pow_secondOrderTaylor_gaussianReal hab l 2 x m s κ dt
  rw [h, bcosMomentIntegral_two, ← Complex.add_re, bcosShiftedCharFun_apply, exp_neg_mul_mode_eq]
  congr 1
  push_cast
  ring

/-- Filtered Brownian conditional expectation form of the Fourier cosine moment identity on
`[a, b]` (`a < b`) for `t₀ ≤ t₁` (`dt = t₁ - t₀`). -/
theorem condExp_cos_mul_pow_secondOrderTaylor_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a b : ℝ} (hab : a < b) (l k : ℕ) (x m s κ : ℝ) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    P[fun ω ↦ Real.cos ((l : ℝ) * Real.pi *
        ((x + m * ((t₁ - t₀ : ℝ≥0) : ℝ) + s * (W t₁ ω - W t₀ ω) +
          κ * (W t₁ ω - W t₀ ω) ^ 2) - a) / (b - a)) * (W t₁ ω - W t₀ ω) ^ k | ℱ t₀] =ᵐ[P]
      fun _ ↦ (bcosMomentIntegral k x m s κ (t₁ - t₀) ((l : ℝ) * Real.pi / (b - a)) *
        Complex.exp (-Complex.I * ((l : ℝ) * Real.pi * a / (b - a)))).re := by
  let dt : ℝ≥0 := t₁ - t₀
  let f : ℝ → ℝ := fun ξ ↦
    Real.cos ((l : ℝ) * Real.pi * ((x + m * (dt : ℝ) + s * ξ + κ * ξ ^ 2) - a) / (b - a)) * ξ ^ k
  have hf : StronglyMeasurable f := by fun_prop
  have hcond := hW.condExp_comp_sub_eq_integral ht hf
  have hint : ∫ ω, f (W t₁ ω - W t₀ ω) ∂P =
      (bcosMomentIntegral k x m s κ dt ((l : ℝ) * Real.pi / (b - a)) *
        Complex.exp (-Complex.I * ((l : ℝ) * Real.pi * a / (b - a)))).re := by
    calc
      ∫ ω, f (W t₁ ω - W t₀ ω) ∂P = ∫ ξ, f ξ ∂gaussianReal 0 dt := by
        simpa only [Function.comp_apply, Pi.sub_apply] using
          (hW.hasLaw_sub_of_le ht).integral_comp (f := f) (by fun_prop)
      _ = _ := integral_cos_mul_pow_secondOrderTaylor_gaussianReal hab l k x m s κ dt
  simpa only [f, dt, hint] using hcond

end MomentRecurrence

end Papers.arxiv_2501_10988
