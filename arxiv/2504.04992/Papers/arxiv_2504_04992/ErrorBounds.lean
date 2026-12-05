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

public import Papers.arxiv_2504_04992.ContourDeformation
public import Papers.arxiv_2504_04992.ExpIntegral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Error Bounds for the Leading Asymptotic Approximation of `θ(ρ / t, t)`

This module defines the relative error term `ϑ(t, ρ)` in the leading small-`t` asymptotic
approximation of `θ(ρ / t, t)` (`\eqref{varthetadef}`) and the steepest-descent integrand
relative deviation `δ(τ, ρ)` (`\eqref{deltadef}`), proves their exact integral relationship,
establishes the general-`ρ` endpoint limits `δ(τ, ρ) → 0` (`τ → 0⁺`) and `δ(τ, ρ) → -1`
(`τ → +∞`), and proves Proposition 1 and Remark 1.

## Main declarations

- `vartheta`, `vartheta_def`, `hartmanWatsonTheta_eq_vartheta`,
  `integral_exp_mul_im_hwRationalIntegrand_eq_vartheta`
- `delta`, `delta_def`, `im_hwRationalIntegrand_eq_delta`,
  `integrableOn_exp_mul_delta_div_sqrt`, `vartheta_eq_integral_delta`
- `tendsto_delta_zero_right`, `tendsto_delta_atTop`
- `vartheta_abs_le_one_div_seventy`, `proposition_main`
- `vartheta_abs_le_thetaMax`, `vartheta_abs_lt_one_and_one_div_seventy`

## Source correspondence

Formalizes Section 3 (`\label{sec:3}`, `\eqref{intexp}`, `\eqref{deltadef}`, `\eqref{delbound}`,
Proposition 1 `\label{prop:main}`, and Remark 1 `\label{rmk:strongerbound}`) of Dan Pirjol,
*Error bound for the asymptotic expansion of the Hartman-Watson integral* (`arXiv:2504.04992`).

## Formalization notes

In Remark 1, the printed formula for `ϑ_max(t)` omits a factor of
`1 / √π` in the middle term (`√(35 / t) * Ei_{-1/2}(35 / t)` instead of
`√(35 / (π * t)) * Ei_{-1/2}(35 / t)`). Theorem `vartheta_abs_le_thetaMax` proves the bound
`|\vartheta(t, ρ)| ≤ thetaMax t` using the corrected function `thetaMax` defined and verified in
`Papers.arxiv_2504_04992.ExpIntegral`.
-/

namespace Papers.arxiv_2504_04992

open Filter MeasureTheory Topology

@[expose] public section

/-! ### Error Functions `ϑ(t, ρ)` and `δ(τ, ρ)` -/

/-- Relative error `ϑ(t, ρ)` in the leading small-`t` asymptotic approximation
`θ(ρ / t, t) = (1 / (2 π t)) exp(-(F(ρ) - π^2 / 2) / t) G(ρ) (1 + ϑ(t, ρ))`
(`\eqref{varthetadef}`). -/
noncomputable def vartheta (t ρ : ℝ) : ℝ :=
  hartmanWatsonTheta (ρ / t) t /
    ((1 / (2 * Real.pi * t)) * Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) *
      leadingAmplitude ρ) - 1

/-- Unfolding lemma for `vartheta`. -/
theorem vartheta_def (t ρ : ℝ) :
    vartheta t ρ =
      hartmanWatsonTheta (ρ / t) t /
        ((1 / (2 * Real.pi * t)) * Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) *
          leadingAmplitude ρ) - 1 := rfl

/-- Relative deviation `δ(τ, ρ)` of `Im g(ξ(τ), ρ)` from its leading `τ → 0⁺` behavior
`g₀(ρ) / √τ`, defined by `Im g(ξ(τ), ρ) = (g₀(ρ) / √τ) (1 + δ(τ, ρ))` (`\eqref{deltadef}`). -/
noncomputable def delta (τ ρ : ℝ) : ℝ :=
  ((hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im * Real.sqrt τ) / leadingCoeff ρ - 1

/-- Unfolding lemma for `delta`. -/
theorem delta_def (τ ρ : ℝ) :
    delta τ ρ =
      ((hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im * Real.sqrt τ) /
        leadingCoeff ρ - 1 := rfl

private lemma sqrt_two_pi_cube_t_cube {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * Real.pi ^ 3 * t ^ 3) =
      Real.sqrt 2 * Real.pi * t * Real.sqrt (Real.pi * t) := by
  have hpow : 2 * Real.pi ^ 3 * t ^ 3 = (Real.pi * t) ^ 2 * (2 * (Real.pi * t)) := by ring
  rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos Real.pi_pos ht).le,
    Real.sqrt_mul (by norm_num)]
  ring

/-- Leading-order representation `\eqref{varthetadef}` for `ρ > 0` and `t > 0`. -/
theorem hartmanWatsonTheta_eq_vartheta {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    hartmanWatsonTheta (ρ / t) t =
      (1 / (2 * Real.pi * t)) * Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) *
        leadingAmplitude ρ * (1 + vartheta t ρ) := by
  have hamp : 0 < leadingAmplitude ρ := leadingAmplitude_pos hρ
  have hexp : 0 < Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) := Real.exp_pos _
  have hden : (1 / (2 * Real.pi * t)) * Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) *
      leadingAmplitude ρ ≠ 0 := by positivity
  rw [vartheta_def]
  field_simp
  ring

/-- Exact integral representation `\eqref{intexp}` of `ϑ(t, ρ)` for `ρ > 0` and `t > 0`. -/
theorem integral_exp_mul_im_hwRationalIntegrand_eq_vartheta {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im =
      Real.sqrt (Real.pi * t) * leadingCoeff ρ * (1 + vartheta t ρ) := by
  have hth := (hartmanWatsonTheta_eq_steepestDescent hρ ht).symm.trans
    (hartmanWatsonTheta_eq_vartheta hρ ht)
  rw [sqrt_two_pi_cube_t_cube ht, leadingAmplitude_def] at hth
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqpt : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
  have hexp_eq : Real.exp (Real.pi ^ 2 / (2 * t) - leadingExponent ρ / t) =
      Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) := by
    congr 1
    ring
  have hexp_ne : Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) ≠ 0 :=
    (Real.exp_pos _).ne'
  rw [hexp_eq] at hth
  have hpref :
      (ρ / (Real.sqrt 2 * Real.pi * t * Real.sqrt (Real.pi * t))) *
          Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) ≠ 0 := by
    positivity
  refine mul_left_cancel₀ hpref ?_
  calc
    (ρ / (Real.sqrt 2 * Real.pi * t * Real.sqrt (Real.pi * t))) *
        Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) *
        ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im
      = (1 / (2 * Real.pi * t)) * Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) *
          (Real.sqrt 2 * ρ * leadingCoeff ρ) * (1 + vartheta t ρ) := hth
    _ = (ρ / (Real.sqrt 2 * Real.pi * t * Real.sqrt (Real.pi * t))) *
          Real.exp (-(leadingExponent ρ - Real.pi ^ 2 / 2) / t) *
          (Real.sqrt (Real.pi * t) * leadingCoeff ρ * (1 + vartheta t ρ)) := by
        have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp
        rw [hsq2_sq]

/-- Pointwise relation `\eqref{deltadef}` for `ρ > 0` and `τ > 0`. -/
theorem im_hwRationalIntegrand_eq_delta {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im =
      leadingCoeff ρ * (1 / Real.sqrt τ) * (1 + delta τ ρ) := by
  have hg0 : leadingCoeff ρ ≠ 0 := (leadingCoeff_pos hρ).ne'
  have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  rw [delta_def]
  field_simp
  ring

private noncomputable def erfScaledPrimitive (t τ : ℝ) : ℝ :=
  Real.sqrt (Real.pi * t) * TauCeti.Real.erf (Real.sqrt (τ / t))

private lemma hasDerivAt_erfScaledPrimitive {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    HasDerivAt (erfScaledPrimitive t) (Real.exp (-τ / t) / Real.sqrt τ) τ := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / t) (1 / t) τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const (1 / t)
  have hsqrt := (Real.hasDerivAt_sqrt (div_pos hτ ht).ne').comp τ hdiv
  have herf := ((TauCeti.Real.hasDerivAt_erf (Real.sqrt (τ / t))).comp τ hsqrt).const_mul
    (Real.sqrt (Real.pi * t))
  refine herf.congr_deriv ?_
  rw [Real.sq_sqrt (div_pos hτ ht).le, Real.sqrt_div hτ.le t, Real.sqrt_mul Real.pi_pos.le t]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  rw [Real.sq_sqrt ht.le]

private lemma integrableOn_exp_neg_div_div_sqrt' {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ / t) / Real.sqrt τ) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (-1 : ℝ) < -1 / 2) one_pos (one_div_pos.mpr ht)
  refine h.congr ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ ?_)
  change τ ^ (-1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ)) = Real.exp (-τ / t) / Real.sqrt τ
  have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
  rw [Real.rpow_one, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, Real.rpow_neg hτ.le, hsq,
    show -(1 / t) * τ = -τ / t by ring]
  ring

private lemma integral_Ioi_exp_neg_div_div_sqrt' {t : ℝ} (ht : 0 < t) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) / Real.sqrt τ = Real.sqrt (Real.pi * t) := by
  have hcont : Continuous (erfScaledPrimitive t) := by
    unfold erfScaledPrimitive
    fun_prop
  have hlim : Tendsto (erfScaledPrimitive t) atTop (𝓝 (Real.sqrt (Real.pi * t))) := by
    have herf : Tendsto (fun τ : ℝ ↦ TauCeti.Real.erf (Real.sqrt (τ / t))) atTop (𝓝 1) := by
      refine (TauCeti.Real.tendsto_erf_atTop.comp ?_).congr (fun _ ↦ rfl)
      exact Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const ht)
    have hmul := herf.const_mul (Real.sqrt (Real.pi * t))
    rw [mul_one] at hmul
    exact hmul.congr' (Eventually.of_forall fun τ ↦ by simp [erfScaledPrimitive])
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    hcont.continuousWithinAt
    (fun τ hτ ↦ hasDerivAt_erfScaledPrimitive ht hτ)
    (integrableOn_exp_neg_div_div_sqrt' ht)
    hlim
  have h0 : erfScaledPrimitive t 0 = 0 := by simp [erfScaledPrimitive]
  rwa [h0, sub_zero] at hftc

private noncomputable def sqrtExpPrimitive (t τ : ℝ) : ℝ :=
  (1 / 2) * t * Real.sqrt (Real.pi * t) * TauCeti.Real.erf (Real.sqrt (τ / t)) -
    t * Real.sqrt τ * Real.exp (-τ / t)

private lemma hasDerivAt_sqrtExpPrimitive {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    HasDerivAt (sqrtExpPrimitive t) (Real.exp (-τ / t) * Real.sqrt τ) τ := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / t) (1 / t) τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const (1 / t)
  have hsqrt_div := (Real.hasDerivAt_sqrt (div_pos hτ ht).ne').comp τ hdiv
  have herf := ((TauCeti.Real.hasDerivAt_erf (Real.sqrt (τ / t))).comp τ hsqrt_div).const_mul
    ((1 / 2) * t * Real.sqrt (Real.pi * t))
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt τ)) τ := Real.hasDerivAt_sqrt hτ.ne'
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / t)) ((-1 / t) * Real.exp (-τ / t)) τ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / t) (-1 / t) τ := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id τ).neg.mul_const (1 / t)
    simpa [mul_comm] using hlin.exp
  have h2 := (hsqrt.const_mul t).mul hexp
  refine (herf.fun_sub h2).congr_deriv ?_
  rw [Real.sq_sqrt (div_pos hτ ht).le, Real.sqrt_div hτ.le t, Real.sqrt_mul Real.pi_pos.le t]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  rw [Real.sq_sqrt ht.le, Real.sq_sqrt hτ.le]
  ring

private lemma integral_Ioi_exp_neg_div_mul_sqrt' {t : ℝ} (ht : 0 < t) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * Real.sqrt τ =
      (1 / 2) * t * Real.sqrt (Real.pi * t) := by
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ / t) * Real.sqrt τ) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1 : ℝ) < 1 / 2) one_pos (one_div_pos.mpr ht)
    refine h.congr (ae_of_all _ fun τ ↦ ?_)
    change τ ^ (1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ)) = Real.exp (-τ / t) * Real.sqrt τ
    have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
    rw [Real.rpow_one, hsq, show -(1 / t) * τ = -τ / t by ring]
    ring
  have hcont : Continuous (sqrtExpPrimitive t) := by
    unfold sqrtExpPrimitive
    fun_prop
  have hlim : Tendsto (sqrtExpPrimitive t) atTop (𝓝 ((1 / 2) * t * Real.sqrt (Real.pi * t))) := by
    have herf : Tendsto (fun τ : ℝ ↦ TauCeti.Real.erf (Real.sqrt (τ / t))) atTop (𝓝 1) := by
      refine (TauCeti.Real.tendsto_erf_atTop.comp ?_).congr (fun _ ↦ rfl)
      exact Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const ht)
    have hexp : Tendsto (fun τ : ℝ ↦ Real.sqrt τ * Real.exp (-τ / t)) atTop (𝓝 0) := by
      have hev : (fun τ : ℝ ↦ Real.sqrt τ * Real.exp (-τ / t)) =ᶠ[atTop]
          (fun τ : ℝ ↦ (Real.exp ((1 / t) * τ) / τ ^ (1 / 2 : ℝ))⁻¹) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ _
        rw [Real.sqrt_eq_rpow, inv_div, show -τ / t = -((1 / t) * τ) by ring, Real.exp_neg,
          ← div_eq_mul_inv]
      rw [tendsto_congr' hev]
      exact (tendsto_exp_mul_div_rpow_atTop (1 / 2) (1 / t) (one_div_pos.mpr ht)).inv_tendsto_atTop
    have hcomb := (herf.const_mul ((1 / 2) * t * Real.sqrt (Real.pi * t))).sub
      (hexp.const_mul t)
    have hlim0 : (1 / 2 : ℝ) * t * Real.sqrt (Real.pi * t) * 1 - t * 0 =
        (1 / 2) * t * Real.sqrt (Real.pi * t) := by ring
    rw [hlim0] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun τ ↦ ?_)
    dsimp only [sqrtExpPrimitive]
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    hcont.continuousWithinAt
    (fun τ hτ ↦ hasDerivAt_sqrtExpPrimitive ht hτ)
    hint hlim
  have h0 : sqrtExpPrimitive t 0 = 0 := by simp [sqrtExpPrimitive]
  rwa [h0, sub_zero] at hftc

/-- Integrability of `τ ↦ exp(-τ / t) * (δ(τ, ρ) / √τ)` on `(0, ∞)` for `ρ > 0` and `t > 0`. -/
theorem integrableOn_exp_mul_delta_div_sqrt {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    IntegrableOn
      (fun τ : ℝ ↦ Real.exp (-τ / t) * (delta τ ρ / Real.sqrt τ)) (Set.Ioi 0) := by
  have h1 := (integrableOn_exp_mul_im_hwRationalIntegrand hρ ht).const_mul (1 / leadingCoeff ρ)
  have h2 := integrableOn_exp_neg_div_div_sqrt' ht
  have hsub := h1.sub h2
  refine hsub.congr ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ ?_)
  dsimp only [Pi.sub_apply]
  have hg0 : leadingCoeff ρ ≠ 0 := (leadingCoeff_pos hρ).ne'
  have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  rw [delta_def]
  field_simp

/-- Integral representation `ϑ(t, ρ) = (1 / √(π t)) ∫_0^∞ exp(-τ / t) (δ(τ, ρ) / √τ) dτ`
for `ρ > 0` and `t > 0`. -/
theorem vartheta_eq_integral_delta {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    vartheta t ρ =
      (1 / Real.sqrt (Real.pi * t)) *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ ρ / Real.sqrt τ) := by
  have hg0 : leadingCoeff ρ ≠ 0 := (leadingCoeff_pos hρ).ne'
  have hint1 : IntegrableOn
      (fun τ : ℝ ↦
        Real.exp (-τ / t) *
          ((hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im / leadingCoeff ρ))
      (Set.Ioi 0) := by
    have hcongr :
        (fun τ : ℝ ↦
          Real.exp (-τ / t) *
            ((hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im / leadingCoeff ρ)) =
          fun τ : ℝ ↦
            (1 / leadingCoeff ρ) *
              (Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im) := by
      ext τ
      ring
    rw [hcongr]
    exact (integrableOn_exp_mul_im_hwRationalIntegrand hρ ht).const_mul _
  have h1 :
      ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-τ / t) *
            ((hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im / leadingCoeff ρ) =
        Real.sqrt (Real.pi * t) * (1 + vartheta t ρ) := by
    have hcongr :
        (fun τ : ℝ ↦
          Real.exp (-τ / t) *
            ((hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im / leadingCoeff ρ)) =
          fun τ : ℝ ↦
            (1 / leadingCoeff ρ) *
              (Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im) := by
      ext τ
      ring
    rw [hcongr, integral_const_mul, integral_exp_mul_im_hwRationalIntegrand_eq_vartheta hρ ht]
    field_simp
  have hsub := integral_sub hint1 (integrableOn_exp_neg_div_div_sqrt' ht)
  have hcongr_sub :
      (∫ τ in Set.Ioi (0 : ℝ),
          (Real.exp (-τ / t) *
              ((hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im / leadingCoeff ρ) -
            Real.exp (-τ / t) / Real.sqrt τ)) =
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ ρ / Real.sqrt τ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    rw [delta_def]
    field_simp
  rw [hcongr_sub, h1, integral_Ioi_exp_neg_div_div_sqrt' ht] at hsub
  have hspi : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
  rw [hsub]
  field_simp
  ring

/-! ### General-`ρ` Endpoint Limits of `δ(τ, ρ)` -/

/-- Small-`τ` endpoint limit `δ(τ, ρ) → 0` as `τ → 0⁺` for all `ρ > 0`
(Section 3.2, property (i)). -/
theorem tendsto_delta_zero_right {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ : ℝ ↦ delta τ ρ) (𝓝[>] 0) (𝓝 0) := by
  have hg0 : leadingCoeff ρ ≠ 0 := (leadingCoeff_pos hρ).ne'
  have hlim := ((tendsto_im_hwRationalIntegrand_mul_sqrt_zero_right hρ).div_const
    (leadingCoeff ρ)).sub_const 1
  simpa [delta_def, hg0] using hlim

/-- Large-`τ` endpoint limit `δ(τ, ρ) → -1` as `τ → +∞` for all `ρ > 0`
(Section 3.2, property (iii)). -/
theorem tendsto_delta_atTop {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ : ℝ ↦ delta τ ρ) atTop (𝓝 (-1)) := by
  have hlim := ((tendsto_im_hwRationalIntegrand_mul_sqrt_atTop hρ).div_const
    (leadingCoeff ρ)).sub_const 1
  have h0 : (0 : ℝ) / leadingCoeff ρ - 1 = -1 := by simp
  rwa [h0] at hlim

/-! ### Proposition 1 and Remark 1 -/

/-- Uniform small-`t` error bound `|ϑ(t, ρ)| ≤ (1 / 70) * t` (`\eqref{varthetabound}`) under the
bound `|δ(τ, ρ)| ≤ (1 / 35) * τ` (`\eqref{dbound}`) for `τ > 0`. -/
theorem vartheta_abs_le_one_div_seventy {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hδ : ∀ τ : ℝ, 0 < τ → |delta τ ρ| ≤ (1 / 35) * τ) :
    |vartheta t ρ| ≤ (1 / 70) * t := by
  rw [vartheta_eq_integral_delta hρ ht]
  have hspi_pos : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)
  have hint_dom :
      IntegrableOn (fun τ : ℝ ↦ (1 / 35 : ℝ) * (Real.exp (-τ / t) * Real.sqrt τ)) (Set.Ioi 0) := by
    refine Integrable.const_mul ?_ _
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1 : ℝ) < 1 / 2) one_pos (one_div_pos.mpr ht)
    refine h.congr (ae_of_all _ fun τ ↦ ?_)
    change τ ^ (1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ)) = Real.exp (-τ / t) * Real.sqrt τ
    have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
    rw [Real.rpow_one, hsq, show -(1 / t) * τ = -τ / t by ring]
    ring
  have hnorm_le :
      ‖∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ ρ / Real.sqrt τ)‖ ≤
        ∫ τ in Set.Ioi (0 : ℝ), (1 / 35 : ℝ) * (Real.exp (-τ / t) * Real.sqrt τ) := by
    refine norm_integral_le_of_norm_le hint_dom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hsτ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    have hsτ_ne : Real.sqrt τ ≠ 0 := hsτ_pos.ne'
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hsτ_pos]
    calc
      Real.exp (-τ / t) * (|delta τ ρ| / Real.sqrt τ)
        ≤ Real.exp (-τ / t) * (((1 / 35) * τ) / Real.sqrt τ) := by
            gcongr
            exact hδ τ hτ
      _ = (1 / 35 : ℝ) * (Real.exp (-τ / t) * Real.sqrt τ) := by
            field_simp
            rw [Real.sq_sqrt hτ.le]
  rw [Real.norm_eq_abs] at hnorm_le
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hspi_pos)]
  calc
    (1 / Real.sqrt (Real.pi * t)) *
        |∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ ρ / Real.sqrt τ)|
      ≤ (1 / Real.sqrt (Real.pi * t)) *
          ∫ τ in Set.Ioi (0 : ℝ), (1 / 35 : ℝ) * (Real.exp (-τ / t) * Real.sqrt τ) := by
          gcongr
    _ = (1 / Real.sqrt (Real.pi * t)) *
          ((1 / 35 : ℝ) * ((1 / 2) * t * Real.sqrt (Real.pi * t))) := by
          rw [integral_const_mul, integral_Ioi_exp_neg_div_mul_sqrt' ht]
    _ = (1 / 70) * t := by
          have hspi_ne : Real.sqrt (Real.pi * t) ≠ 0 := hspi_pos.ne'
          field_simp
          ring

/-- Proposition 1: assuming `|δ(τ, ρ)| < (1 / 35) * τ` for all `τ > 0`
(`\eqref{delbound}`), the error `ϑ(t, ρ)` satisfies `|ϑ(t, ρ)| ≤ (1 / 70) * t`
(`\eqref{varthetabound}`). -/
theorem proposition_main {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hδ : ∀ τ : ℝ, 0 < τ → |delta τ ρ| < (1 / 35) * τ) :
    |vartheta t ρ| ≤ (1 / 70) * t :=
  vartheta_abs_le_one_div_seventy hρ ht fun τ hτ ↦ (hδ τ hτ).le

/-- Small-`t` limit `ϑ(t, ρ) → 0` as `t → 0⁺` under `\eqref{dbound}`. -/
theorem tendsto_vartheta_zero_right_of_delta_bound {ρ : ℝ} (hρ : 0 < ρ)
    (hδ : ∀ τ : ℝ, 0 < τ → |delta τ ρ| ≤ (1 / 35) * τ) :
    Tendsto (fun t : ℝ ↦ vartheta t ρ) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0) := tendsto_id
  have htop : Tendsto (fun t : ℝ ↦ (1 / 70 : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul (1 / 70 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact vartheta_abs_le_one_div_seventy hρ ht hδ

/-- Remark 1: under `|δ(τ, ρ)| ≤ min((1 / 35) * τ, 1)` for `τ > 0`,
the relative error satisfies `|ϑ(t, ρ)| ≤ thetaMax t`. -/
theorem vartheta_abs_le_thetaMax {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hδ : ∀ τ : ℝ, 0 < τ → |delta τ ρ| ≤ min ((1 / 35) * τ) 1) :
    |vartheta t ρ| ≤ thetaMax t := by
  rw [vartheta_eq_integral_delta hρ ht, thetaMax_eq_integral ht]
  have hspi_pos : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)
  have hnorm_le :
      ‖∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ ρ / Real.sqrt τ)‖ ≤
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (min (1 / 35 * τ) 1 / Real.sqrt τ) := by
    refine norm_integral_le_of_norm_le (integrableOn_exp_neg_div_mul_min_div_sqrt ht) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hsτ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hsτ_pos]
    gcongr
    exact hδ τ hτ
  rw [Real.norm_eq_abs] at hnorm_le
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hspi_pos)]
  gcongr

/-- Strict uniform bounds `|ϑ(t, ρ)| < 1` and `|ϑ(t, ρ)| < (1 / 70) * t` for all `t > 0`
under `|δ(τ, ρ)| ≤ min((1 / 35) * τ, 1)`. -/
theorem vartheta_abs_lt_one_and_one_div_seventy {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hδ : ∀ τ : ℝ, 0 < τ → |delta τ ρ| ≤ min ((1 / 35) * τ) 1) :
    |vartheta t ρ| < 1 ∧ |vartheta t ρ| < (1 / 70) * t :=
  ⟨(vartheta_abs_le_thetaMax hρ ht hδ).trans_lt (thetaMax_lt_one ht),
    (vartheta_abs_le_thetaMax hρ ht hδ).trans_lt (thetaMax_lt_one_div_seventy_mul ht)⟩

end

end Papers.arxiv_2504_04992
