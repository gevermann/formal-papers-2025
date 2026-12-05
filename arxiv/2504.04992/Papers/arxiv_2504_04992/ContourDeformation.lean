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

public import Papers.arxiv_2504_04992.ContourAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Primitive

/-!
# Cauchy Contour Deformation onto the Hartman–Watson Steepest-Descent Path

This module establishes the integrability of the exponentially weighted steepest-descent integrand
and deforms the Hartman–Watson contour integral onto the steepest-descent path `ξ(τ)` via a global
holomorphic primitive on `ℂ`:

1. `integrableOn_exp_mul_im_hwRationalIntegrand`: `τ ↦ exp(-τ / t) * Im g(ξ(τ), ρ)` is integrable
   on `(0, ∞)` for `ρ > 0` and `t > 0`.
2. `hartmanWatsonTheta_eq_steepestDescent`: using `TauCeti.Contour.isExactOn_of_starConvex` on `ℂ`,
   `θ(ρ / t, t) = (ρ / √(2 π^3 t^3)) exp(π^2 / (2 t) - F(ρ) / t) *`
   `∫_0^∞ exp(-τ / t) Im g(ξ(τ), ρ) dτ`.

## Main declarations

- `integrableOn_exp_mul_im_hwRationalIntegrand`
- `hartmanWatsonTheta_eq_steepestDescent`
- `hartmanWatsonTheta_eq_steepestDescent_complex`

## Source correspondence

Formalizes Section 2 of Dan Pirjol, *Error bound for the asymptotic expansion of
the Hartman-Watson integral* (`arXiv:2504.04992`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_04992

open Filter MeasureTheory Topology

@[expose] public section

private lemma continuousOn_hwRationalIntegrand_path {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (fun τ : ℝ ↦ hwRationalIntegrand ρ (steepestDescentPath ρ τ)) (Set.Ioi 0) := by
  have hpath : ContinuousOn (steepestDescentPath ρ) (Set.Ioi 0) :=
    (continuousOn_steepestDescentPath hρ).mono Set.Ioi_subset_Ici_self
  have hden : ∀ τ ∈ Set.Ioi (0 : ℝ),
      steepestDescentPath ρ τ + (ρ : ℂ) * Complex.sinh (steepestDescentPath ρ τ) -
        Complex.I * Real.pi ≠ 0 := by
    intro τ hτ
    rw [← deriv_hwPhase]
    exact deriv_hwPhase_steepestDescentPath_ne_zero hρ hτ
  exact (Complex.continuous_sinh.comp_continuousOn hpath).div
    ((hpath.add (continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn hpath))).sub
      continuousOn_const) hden

private lemma norm_complex_sinh_ofReal_add_I_mul_ofReal_le (x y : ℝ) :
    ‖Complex.sinh ((x : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.cosh x := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.sinh_add, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, mul_comm Complex.I (y : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((Real.sinh x : ℂ) * (Real.cos y : ℂ) +
      (Real.cosh x : ℂ) * ((Real.sin y : ℂ) * Complex.I)).re = Real.sinh x * Real.cos y := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : ((Real.sinh x : ℂ) * (Real.cos y : ℂ) +
      (Real.cosh x : ℂ) * ((Real.sin y : ℂ) * Complex.I)).im = Real.cosh x * Real.sin y := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]
  have hsq : (Real.sinh x * Real.cos y) ^ 2 + (Real.cosh x * Real.sin y) ^ 2 ≤
      Real.cosh x ^ 2 := by
    have hcs : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have htr : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
    have h2 : (Real.sinh x * Real.cos y) ^ 2 + (Real.cosh x * Real.sin y) ^ 2 =
        Real.cosh x ^ 2 - Real.cos y ^ 2 := by
      calc
        (Real.sinh x * Real.cos y) ^ 2 + (Real.cosh x * Real.sin y) ^ 2
          = Real.sinh x ^ 2 * Real.cos y ^ 2 + Real.cosh x ^ 2 * Real.sin y ^ 2 := by ring
        _ = (Real.cosh x ^ 2 - 1) * Real.cos y ^ 2 +
              Real.cosh x ^ 2 * (1 - Real.cos y ^ 2) := by
            rw [hcs, show Real.sin y ^ 2 = 1 - Real.cos y ^ 2 by linarith]
        _ = Real.cosh x ^ 2 - Real.cos y ^ 2 := by ring
    linarith [sq_nonneg (Real.cos y)]
  calc
    Real.sqrt ((Real.sinh x * Real.cos y) ^ 2 + (Real.cosh x * Real.sin y) ^ 2)
      ≤ Real.sqrt (Real.cosh x ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.cosh x := Real.sqrt_sq (Real.cosh_pos x).le

private lemma steepestDescentPath_eq_re_add_im {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    steepestDescentPath ρ τ =
      (steepestDescentX ρ τ : ℂ) + Complex.I * (steepestDescentY ρ (steepestDescentX ρ τ) : ℂ) := by
  apply Complex.ext <;> simp [steepestDescentPath_re hρ hτ, steepestDescentPath_im hρ hτ]

private lemma integrableOn_complex_exp_mul_hwRationalIntegrand {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 0 < t) :
    IntegrableOn
      (fun τ : ℝ ↦ ((Real.exp (-τ / t) : ℝ) : ℂ) *
        hwRationalIntegrand ρ (steepestDescentPath ρ τ)) (Set.Ioi 0) := by
  have hg := continuousOn_hwRationalIntegrand_path hρ
  have hcont : ContinuousOn
      (fun τ : ℝ ↦ ((Real.exp (-τ / t) : ℝ) : ℂ) *
        hwRationalIntegrand ρ (steepestDescentPath ρ τ)) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul hg
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ ((Real.exp (-τ / t) : ℝ) : ℂ) *
        hwRationalIntegrand ρ (steepestDescentPath ρ τ)) (volume.restrict (Set.Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hnorm_lim : Tendsto
        (fun τ : ℝ ↦ ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ * Real.sqrt τ)
        (𝓝[>] 0) (𝓝 (leadingCoeff ρ)) := by
      have h0 := (tendsto_hwRationalIntegrand_mul_sqrt_zero_right hρ).norm
      have hnorm_rhs : ‖Complex.I * ((leadingCoeff ρ : ℝ) : ℂ)‖ = leadingCoeff ρ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (leadingCoeff_pos hρ)]
      rw [hnorm_rhs] at h0
      refine h0.congr' (eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hτ)]
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hnorm_lim 1 one_pos
    set c₀ := min (1 / 2 : ℝ) (δ / 2)
    have hc₀ : 0 < c₀ := lt_min (by norm_num) (half_pos hδ)
    have hc₀1 : c₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hcont_mid : ContinuousOn
        (fun τ : ℝ ↦ ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ * Real.sqrt τ)
        (Set.Icc c₀ 1) :=
      (hg.mono (fun (_ : ℝ) (h : _ ∈ Set.Icc c₀ 1) ↦ lt_of_lt_of_le hc₀ h.1)).norm.mul
        Real.continuous_sqrt.continuousOn
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_mid
    set C₁ := max (leadingCoeff ρ + 1) M₁
    have hdom_base : IntegrableOn
        (fun τ : ℝ ↦ τ ^ (-1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : (-1 : ℝ) < -1 / 2) one_pos (one_div_pos.mpr ht)
    have hdom1 : IntegrableOn
        (fun τ : ℝ ↦ C₁ * (τ ^ (-1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ))))
        (Set.Ioc 0 1) :=
      (hdom_base.mono_set Set.Ioc_subset_Ioi_self).const_mul C₁
    refine hdom1.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hprod_le : ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ * Real.sqrt τ ≤ C₁ := by
      rcases lt_or_ge τ c₀ with hlt | hge
      · have hc₀_le : c₀ ≤ δ := (min_le_right (1 / 2 : ℝ) (δ / 2)).trans (by linarith)
        have hdist : dist τ 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]
          exact lt_of_lt_of_le hlt hc₀_le
        have h1 := hδ_bd hτ0 hdist
        rw [Real.dist_eq] at h1
        have hle : ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ * Real.sqrt τ ≤
            leadingCoeff ρ + 1 := by
          linarith [(abs_lt.mp h1).2]
        exact hle.trans (le_max_left _ _)
      · have hm : ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ * Real.sqrt τ ≤ M₁ := by
          have hnorm := hM₁ τ ⟨hge, hτ.2⟩
          rw [Real.norm_of_nonneg (by positivity)] at hnorm
          exact hnorm
        exact hm.trans (le_max_right _ _)
    have hsqrt_inv : (Real.sqrt τ)⁻¹ = τ ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ0.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-τ / t) * ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖
        = (‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ * Real.sqrt τ) *
            ((Real.sqrt τ)⁻¹ * Real.exp (-τ / t)) := by
          have hs0 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ0).ne'
          field_simp
      _ ≤ C₁ * (τ ^ (-1 / 2 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ))) := by
          rw [hsqrt_inv, Real.rpow_one, show -(1 / t) * τ = -τ / t by ring]
          gcongr
  · have hnorm_ev : ∀ᶠ τ in atTop,
        ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ ≤ 4 / ρ := by
      have hx_ge2 : ∀ᶠ τ in atTop, 2 ≤ steepestDescentX ρ τ :=
        (tendsto_steepestDescentX_atTop hρ).eventually (eventually_ge_atTop (2 : ℝ))
      have hsinh_ev : ∀ᶠ τ in atTop,
          steepestDescentX ρ τ + 2 * Real.pi ≤ (ρ / 4) * Real.cosh (steepestDescentX ρ τ) := by
        have hlim : Tendsto (fun x : ℝ ↦ (x + 2 * Real.pi) / Real.cosh x) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ ↦ 2 * (x + 2 * Real.pi) * Real.exp (-x)) atTop (𝓝 0) := by
            have hexp1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
              have h := (tendsto_exp_mul_div_rpow_atTop 1 1 zero_lt_one).inv_tendsto_atTop
              refine h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
              change (Real.exp (1 * x) / x ^ (1 : ℝ))⁻¹ = x * Real.exp (-x)
              rw [Real.rpow_one, one_mul, inv_div, div_eq_mul_inv, Real.exp_neg]
            have hexp2 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
            have hsum := (hexp1.const_mul 2).add (hexp2.const_mul (4 * Real.pi))
            refine (by simpa using hsum : Tendsto (fun x : ℝ ↦
              2 * (x * Real.exp (-x)) + 4 * Real.pi * Real.exp (-x)) atTop (𝓝 0)).congr fun x ↦ ?_
            ring
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
            ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
              div_nonneg (by linarith [Real.pi_pos]) (Real.cosh_pos x).le)
            ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
          have hcosh : Real.exp x / 2 ≤ Real.cosh x := by
            rw [Real.cosh_eq]
            linarith [Real.exp_pos (-x)]
          have hexp_pos : 0 < Real.exp x := Real.exp_pos x
          rw [div_le_iff₀ (Real.cosh_pos x)]
          calc
            x + 2 * Real.pi
              = 2 * (x + 2 * Real.pi) * Real.exp (-x) * (Real.exp x / 2) := by
                  rw [Real.exp_neg]
                  field_simp
            _ ≤ 2 * (x + 2 * Real.pi) * Real.exp (-x) * Real.cosh x := by
                  gcongr
        have h2 := (hlim.comp (tendsto_steepestDescentX_atTop hρ)).eventually
          (eventually_le_nhds (by positivity : 0 < ρ / 4))
        filter_upwards [h2] with τ hτ
        rwa [Function.comp_apply, div_le_iff₀ (Real.cosh_pos _)] at hτ
      filter_upwards [eventually_gt_atTop (0 : ℝ), hx_ge2, hsinh_ev] with τ hτ hx2 hsh
      have hquad := steepestDescentPath_quadrant hρ hτ
      set x := (steepestDescentPath ρ τ).re
      set y := (steepestDescentPath ρ τ).im
      have hx0 : 0 < x := hquad.1
      have hy : y ∈ Set.Ioo 0 Real.pi := hquad.2
      have hξ : steepestDescentPath ρ τ = (x : ℂ) + Complex.I * (y : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im (steepestDescentPath ρ τ)).symm
      have hx_eq : x = steepestDescentX ρ τ := steepestDescentPath_re hρ hτ.le
      have hx2' : 2 ≤ x := hx_eq ▸ hx2
      have hsh' : x + 2 * Real.pi ≤ (ρ / 4) * Real.cosh x := hx_eq ▸ hsh
      have hcosh32 : (3 / 2 : ℝ) ≤ Real.cosh x := by
        rw [Real.cosh_eq]
        have hexp : 3 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        linarith [Real.exp_pos (-x)]
      have hsinh_lb : Real.cosh x / 2 ≤ ‖Complex.sinh (steepestDescentPath ρ τ)‖ := by
        rw [hξ, Complex.norm_eq_sqrt_sq_add_sq, Complex.sinh_add, ← Complex.ofReal_sinh,
          ← Complex.ofReal_cosh, mul_comm Complex.I (y : ℂ), Complex.cosh_mul_I,
          Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hre : ((Real.sinh x : ℂ) * (Real.cos y : ℂ) +
            (Real.cosh x : ℂ) * ((Real.sin y : ℂ) * Complex.I)).re =
            Real.sinh x * Real.cos y := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        have him : ((Real.sinh x : ℂ) * (Real.cos y : ℂ) +
            (Real.cosh x : ℂ) * ((Real.sin y : ℂ) * Complex.I)).im =
            Real.cosh x * Real.sin y := by
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        rw [hre, him]
        have hsq : (Real.cosh x / 2) ^ 2 ≤
            (Real.sinh x * Real.cos y) ^ 2 + (Real.cosh x * Real.sin y) ^ 2 := by
          have hcs : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
            linarith [Real.cosh_sq_sub_sinh_sq x]
          have htr : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
          have h2 : (Real.sinh x * Real.cos y) ^ 2 + (Real.cosh x * Real.sin y) ^ 2 =
              Real.cosh x ^ 2 - Real.cos y ^ 2 := by
            calc
              (Real.sinh x * Real.cos y) ^ 2 + (Real.cosh x * Real.sin y) ^ 2
                = Real.sinh x ^ 2 * Real.cos y ^ 2 + Real.cosh x ^ 2 * Real.sin y ^ 2 := by ring
              _ = (Real.cosh x ^ 2 - 1) * Real.cos y ^ 2 +
                    Real.cosh x ^ 2 * (1 - Real.cos y ^ 2) := by
                  rw [hcs, show Real.sin y ^ 2 = 1 - Real.cos y ^ 2 by linarith]
              _ = Real.cosh x ^ 2 - Real.cos y ^ 2 := by ring
          have hcos1 : Real.cos y ^ 2 ≤ 1 := Real.cos_sq_le_one y
          nlinarith [hcosh32, hcos1, h2]
        calc
          Real.cosh x / 2 = Real.sqrt ((Real.cosh x / 2) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((Real.sinh x * Real.cos y) ^ 2 + (Real.cosh x * Real.sin y) ^ 2) :=
              Real.sqrt_le_sqrt hsq
      set Z : ℂ := steepestDescentPath ρ τ - Complex.I * Real.pi
      have hZ : ‖Z‖ ≤ x + 2 * Real.pi := by
        have hZ_eq : Z = (x : ℂ) + Complex.I * ((y - Real.pi : ℝ) : ℂ) := by
          rw [show Z = steepestDescentPath ρ τ - Complex.I * Real.pi from rfl, hξ]
          push_cast
          ring
        rw [hZ_eq]
        calc
          ‖(x : ℂ) + Complex.I * ((y - Real.pi : ℝ) : ℂ)‖
            ≤ ‖(x : ℂ)‖ + ‖Complex.I * ((y - Real.pi : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = x + |y - Real.pi| := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0]
          _ ≤ x + 2 * Real.pi := by
              have habs : |y - Real.pi| ≤ Real.pi := by
                rw [abs_le]
                constructor <;> linarith [hy.1, hy.2]
              linarith [Real.pi_pos]
      have hden : ρ * Real.cosh x / 4 ≤
          ‖steepestDescentPath ρ τ + (ρ : ℂ) * Complex.sinh (steepestDescentPath ρ τ) -
            Complex.I * Real.pi‖ := by
        have hrw : steepestDescentPath ρ τ + (ρ : ℂ) * Complex.sinh (steepestDescentPath ρ τ) -
            Complex.I * Real.pi =
            (ρ : ℂ) * Complex.sinh (steepestDescentPath ρ τ) - (-Z) := by
          dsimp [Z]
          ring
        rw [hrw]
        have htri := norm_sub_norm_le ((ρ : ℂ) * Complex.sinh (steepestDescentPath ρ τ)) (-Z)
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at htri
        have hmul_lb : ρ * (Real.cosh x / 2) ≤ ρ * ‖Complex.sinh (steepestDescentPath ρ τ)‖ :=
          mul_le_mul_of_nonneg_left hsinh_lb hρ.le
        linarith
      rw [hwRationalIntegrand_def, norm_div]
      calc
        ‖Complex.sinh (steepestDescentPath ρ τ)‖ /
            ‖steepestDescentPath ρ τ + (ρ : ℂ) * Complex.sinh (steepestDescentPath ρ τ) -
              Complex.I * Real.pi‖
          ≤ Real.cosh x / (ρ * Real.cosh x / 4) := by
              gcongr
              rw [hξ]
              exact norm_complex_sinh_ofReal_add_I_mul_ofReal_le x y
        _ = 4 / ρ := by
              have hc0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
              field_simp
    obtain ⟨B, hB⟩ := hnorm_ev.exists_forall_of_atTop
    set b₁ := max (1 : ℝ) B
    have hcont_mid : ContinuousOn
        (fun τ : ℝ ↦ ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖) (Set.Icc 1 b₁) :=
      (hg.mono (fun (_ : ℝ) (h : _ ∈ Set.Icc 1 b₁) ↦ lt_of_lt_of_le zero_lt_one h.1)).norm
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_mid
    set C₂ := max (4 / ρ) M₂
    have hdom_base : IntegrableOn
        (fun τ : ℝ ↦ τ ^ (0 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : (-1 : ℝ) < 0) one_pos (one_div_pos.mpr ht)
    have hdom2 : IntegrableOn
        (fun τ : ℝ ↦ C₂ * (τ ^ (0 : ℝ) * Real.exp (-(1 / t) * τ ^ (1 : ℝ)))) (Set.Ioi 1) :=
      (hdom_base.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul C₂
    refine hdom2.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ1 : 1 < τ)
    have hle : ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ ≤ C₂ := by
      rcases le_or_gt τ b₁ with hle | hgt
      · have hm : ‖hwRationalIntegrand ρ (steepestDescentPath ρ τ)‖ ≤ M₂ := by
          have hnorm := hM₂ τ ⟨hτ1.le, hle⟩
          rw [Real.norm_of_nonneg (norm_nonneg _)] at hnorm
          exact hnorm
        exact hm.trans (le_max_right _ _)
      · exact (hB τ ((le_max_right 1 B).trans hgt.le)).trans (le_max_left _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.rpow_zero, one_mul, Real.rpow_one, show -(1 / t) * τ = -τ / t by ring, mul_comm C₂]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Integrability on `(0, ∞)` of `τ ↦ exp(-τ / t) * Im g(ξ(τ), ρ)` for `ρ > 0` and `t > 0`. -/
theorem integrableOn_exp_mul_im_hwRationalIntegrand {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    IntegrableOn
      (fun τ : ℝ ↦ Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im)
      (Set.Ioi 0) := by
  have him := Complex.imCLM.integrable_comp
    (integrableOn_complex_exp_mul_hwRationalIntegrand hρ ht)
  refine him.congr (ae_of_all _ fun τ ↦ ?_)
  simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]

private noncomputable def hwIntegrand (ρ t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ z) * Complex.sinh z

private lemma differentiable_hwIntegrand (ρ t : ℝ) : Differentiable ℂ (hwIntegrand ρ t) := by
  intro z
  exact (Complex.differentiable_exp.comp
    ((differentiable_hwPhase ρ).const_mul _)).differentiableAt.mul
    Complex.differentiable_sinh.differentiableAt

private lemma hwPhase_neg_star (ρ : ℝ) (z : ℂ) :
    hwPhase ρ (-(star z)) = star (hwPhase ρ z) := by
  rw [hwPhase_def, hwPhase_def, neg_sq, Complex.cosh_neg]
  change 1 / 2 * (starRingEnd ℂ z) ^ 2 + (ρ : ℂ) * Complex.cosh (starRingEnd ℂ z) -
      Complex.I * Real.pi * -(starRingEnd ℂ z) =
    starRingEnd ℂ (1 / 2 * z ^ 2 + (ρ : ℂ) * Complex.cosh z - Complex.I * Real.pi * z)
  rw [Complex.cosh_conj]
  simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma hwIntegrand_neg_star (ρ t : ℝ) (z : ℂ) :
    hwIntegrand ρ t (-(star z)) = -(star (hwIntegrand ρ t z)) := by
  rw [hwIntegrand, hwIntegrand, hwPhase_neg_star, Complex.sinh_neg]
  change Complex.exp (-(1 / (t : ℂ)) * starRingEnd ℂ (hwPhase ρ z)) *
      -Complex.sinh (starRingEnd ℂ z) =
    -starRingEnd ℂ (Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ z) * Complex.sinh z)
  have h1 : -(1 / (t : ℂ)) * starRingEnd ℂ (hwPhase ρ z) =
      starRingEnd ℂ (-(1 / (t : ℂ)) * hwPhase ρ z) := by
    simp only [map_mul, map_neg, map_div₀, map_one, Complex.conj_ofReal]
  rw [h1, Complex.exp_conj, Complex.sinh_conj, map_mul]
  ring

private lemma hwPhase_ofReal_add_I_mul_ofReal_re (ρ x y : ℝ) :
    (hwPhase ρ ((x : ℂ) + Complex.I * (y : ℂ))).re =
      x ^ 2 / 2 - y ^ 2 / 2 + ρ * Real.cosh x * Real.cos y + Real.pi * y := by
  rw [hwPhase_def, Complex.cosh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    mul_comm Complex.I (y : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hhalf, sq]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma hwIntegrand_ofReal_add_I_mul_pi_im (ρ t s : ℝ) :
    (hwIntegrand ρ t ((s : ℂ) + Complex.I * Real.pi)).im = 0 := by
  have hphase : hwPhase ρ ((s : ℂ) + Complex.I * Real.pi) =
      ((s ^ 2 / 2 + Real.pi ^ 2 / 2 - ρ * Real.cosh s : ℝ) : ℂ) := by
    rw [hwPhase_def]
    have hcosh : Complex.cosh ((s : ℂ) + Complex.I * Real.pi) = -((Real.cosh s : ℝ) : ℂ) := by
      rw [Complex.cosh_add, mul_comm Complex.I (Real.pi : ℂ), Complex.cosh_mul_I,
        Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi, ← Complex.ofReal_cosh]
      ring
    rw [hcosh]
    push_cast
    linear_combination -1 / 2 * (Real.pi : ℂ) ^ 2 * Complex.I_sq
  have hsinh : Complex.sinh ((s : ℂ) + Complex.I * Real.pi) = -((Real.sinh s : ℝ) : ℂ) := by
    rw [Complex.sinh_add, mul_comm Complex.I (Real.pi : ℂ), Complex.sinh_mul_I,
      Complex.cosh_mul_I, Complex.sin_pi, Complex.cos_pi, ← Complex.ofReal_sinh]
    ring
  rw [hwIntegrand, hphase, hsinh]
  have hexp : Complex.exp (-(1 / (t : ℂ)) *
      ((s ^ 2 / 2 + Real.pi ^ 2 / 2 - ρ * Real.cosh s : ℝ) : ℂ)) =
      ((Real.exp (-(1 / t) * (s ^ 2 / 2 + Real.pi ^ 2 / 2 - ρ * Real.cosh s)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp, mul_neg, ← Complex.ofReal_mul, Complex.neg_im, Complex.ofReal_im, neg_zero]

private lemma hwIntegrand_steepestDescentPath_mul_deriv {ρ t τ : ℝ} (hρ : 0 < ρ) (_ht : 0 < t)
    (hτ : 0 < τ) :
    hwIntegrand ρ t (steepestDescentPath ρ τ) *
        (1 / deriv (hwPhase ρ) (steepestDescentPath ρ τ)) =
      ((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
        hwRationalIntegrand ρ (steepestDescentPath ρ τ) := by
  rw [hwIntegrand, hwPhase_steepestDescentPath hρ hτ.le]
  have hexp : Complex.exp (-(1 / (t : ℂ)) * ((leadingExponent ρ + τ : ℝ) : ℂ)) =
      ((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) := by
    rw [← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp, mul_assoc, mul_one_div, ← hwRationalIntegrand_eq_sinh_div_deriv]

private lemma tendsto_neg_steepestDescentX_atBot {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ : ℝ ↦ -steepestDescentX ρ τ) atTop atBot :=
  tendsto_neg_atBot_iff.mpr (tendsto_steepestDescentX_atTop hρ)

private lemma tendsto_exp_neg_sq_div_add_atTop (t : ℝ) (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * t) + x)) atTop (𝓝 0) := by
  rw [Real.tendsto_exp_comp_nhds_zero, ← tendsto_neg_atTop_iff]
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (4 * t)] with x hx
  have h1 : 2 ≤ x / (2 * t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 : x ≤ x * (x / (2 * t) - 1) := by nlinarith [ht]
  have h3 : x * (x / (2 * t) - 1) = -(-x ^ 2 / (2 * t) + x) := by
    field_simp
    ring
  change x ≤ -(-x ^ 2 / (2 * t) + x)
  linarith

/-- Cauchy contour deformation of the Hartman–Watson integral onto the steepest-descent contour
`\mathcal{C}`, establishing `\eqref{HWint}` for all `ρ > 0` and `t > 0`. -/
theorem hartmanWatsonTheta_eq_steepestDescent {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    hartmanWatsonTheta (ρ / t) t =
      (ρ / Real.sqrt (2 * Real.pi ^ 3 * t ^ 3)) *
        Real.exp (Real.pi ^ 2 / (2 * t) - leadingExponent ρ / t) *
        ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im := by
  obtain ⟨Φ, hΦ_univ⟩ := TauCeti.Contour.isExactOn_of_starConvex isOpen_univ
    (starConvex_univ (0 : ℂ)) (differentiable_hwIntegrand ρ t).differentiableOn
  have hΦ : ∀ z : ℂ, HasDerivAt Φ (hwIntegrand ρ t z) z := fun z ↦ hΦ_univ z (Set.mem_univ z)
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hΦ z).differentiableAt.continuousAt
  let reflectImCLM : ℂ →L[ℝ] ℂ := -Complex.conjCLE
  have hstar_im : ∀ z : ℂ, (star z).im = -z.im := fun _ ↦ rfl
  -- Step 1: Vanishing at the saddle-point endpoint `X = saddlePoint ρ`
  have h_saddle_zero :
      (Φ (saddlePoint ρ)).im - (Φ (-(star (saddlePoint ρ)))).im = 0 := by
    set X := saddlePoint ρ
    have hderiv_horiz : ∀ s ∈ Set.uIcc (-X.re) X.re,
        HasDerivAt (fun u : ℝ ↦ Φ ((u : ℂ) + Complex.I * (X.im : ℂ)))
          (hwIntegrand ρ t ((s : ℂ) + Complex.I * (X.im : ℂ))) s := by
      intro s _
      have hline : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + Complex.I * (X.im : ℂ)) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const (Complex.I * (X.im : ℂ))
      have hcomp := HasDerivAt.scomp s (hΦ ((s : ℂ) + Complex.I * (X.im : ℂ))) hline
      exact hcomp.congr_deriv (by simp)
    have hint_horiz : IntervalIntegrable
        (fun s : ℝ ↦ hwIntegrand ρ t ((s : ℂ) + Complex.I * (X.im : ℂ))) volume (-X.re) X.re := by
      have hcont : Continuous
          (fun s : ℝ ↦ hwIntegrand ρ t ((s : ℂ) + Complex.I * (X.im : ℂ))) :=
        (differentiable_hwIntegrand ρ t).continuous.comp
          (Complex.continuous_ofReal.add continuous_const)
      exact hcont.intervalIntegrable (-X.re) X.re
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_horiz hint_horiz
    have hX_eq : (X.re : ℂ) + Complex.I * (X.im : ℂ) = X := by
      simpa [mul_comm] using Complex.re_add_im X
    have hnegX_eq : ((-X.re : ℝ) : ℂ) + Complex.I * (X.im : ℂ) = -(star X) := by
      apply Complex.ext <;> simp
    rw [hX_eq, hnegX_eq] at hftc
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint_horiz
    simp only [Complex.imCLM_apply] at hcomm
    rw [← Complex.sub_im, ← hftc, ← hcomm]
    rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
    · have hXim : X.im = Real.pi := by
        dsimp [X]
        rw [saddlePoint_of_lt_one hlt, saddlePointA_def]
        simp
      rw [hXim]
      simp [hwIntegrand_ofReal_add_I_mul_pi_im]
    · have hXre : X.re = 0 := by
        dsimp [X]
        rw [saddlePoint_one]
        simp
      rw [hXre, neg_zero, intervalIntegral.integral_same]
    · have hXre : X.re = 0 := by
        dsimp [X]
        rw [saddlePoint_of_one_lt hgt, saddlePointS_def]
        simp
      rw [hXre, neg_zero, intervalIntegral.integral_same]
  -- Step 2: Evaluate `Im (Φ(ξ(T)) - Φ(-star(ξ(T))))` directly on `(0, T]`
  have h_zero_T : ∀ {T : ℝ}, 0 < T →
      (Φ (steepestDescentPath ρ T)).im - (Φ (-(star (steepestDescentPath ρ T)))).im =
        2 * Real.exp (-leadingExponent ρ / t) *
          ∫ τ in (0 : ℝ)..T,
            Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im := by
    intro T hT
    let F : ℝ → ℂ := fun τ ↦ Φ (steepestDescentPath ρ τ) - Φ (-(star (steepestDescentPath ρ τ)))
    have hderiv_F : ∀ τ ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt F
          (((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
              hwRationalIntegrand ρ (steepestDescentPath ρ τ) -
            star (((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
              hwRationalIntegrand ρ (steepestDescentPath ρ τ))) τ := by
      intro τ hτ
      have hτ0 : 0 < τ := hτ.1
      have hξ := hasDerivAt_steepestDescentPath hρ hτ0
      have hcomp1 := HasDerivAt.scomp τ (hΦ (steepestDescentPath ρ τ)) hξ
      rw [smul_eq_mul, mul_comm, hwIntegrand_steepestDescentPath_mul_deriv hρ ht hτ0] at hcomp1
      have href : HasDerivAt (fun s : ℝ ↦ -(star (steepestDescentPath ρ s)))
          (-(star (1 / deriv (hwPhase ρ) (steepestDescentPath ρ τ)))) τ :=
        reflectImCLM.hasFDerivAt.comp_hasDerivAt τ hξ
      have hcomp2 := HasDerivAt.scomp τ (hΦ (-(star (steepestDescentPath ρ τ)))) href
      have hmul2 := hwIntegrand_steepestDescentPath_mul_deriv hρ ht hτ0
      rw [smul_eq_mul, hwIntegrand_neg_star, neg_mul_neg, ← star_mul, hmul2] at hcomp2
      exact hcomp1.fun_sub hcomp2
    have hint_F : IntervalIntegrable
        (fun τ : ℝ ↦
          ((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
              hwRationalIntegrand ρ (steepestDescentPath ρ τ) -
            star (((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
              hwRationalIntegrand ρ (steepestDescentPath ρ τ))) volume 0 T := by
      have h1 : IntegrableOn
          (fun τ : ℝ ↦ ((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
            hwRationalIntegrand ρ (steepestDescentPath ρ τ)) (Set.Ioc 0 T) := by
        have hbase := (integrableOn_complex_exp_mul_hwRationalIntegrand hρ ht).mono_set
          (Set.Ioc_subset_Ioi_self : Set.Ioc 0 T ⊆ Set.Ioi 0)
        have hcm := hbase.const_mul ((Real.exp (-leadingExponent ρ / t) : ℝ) : ℂ)
        refine hcm.congr (ae_of_all _ fun τ ↦ ?_)
        push_cast
        ring
      have h1_int : IntervalIntegrable
          (fun τ : ℝ ↦ ((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
            hwRationalIntegrand ρ (steepestDescentPath ρ τ)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr h1
      have h2_int : IntervalIntegrable
          (fun τ : ℝ ↦ star (((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
            hwRationalIntegrand ρ (steepestDescentPath ρ τ))) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h1)
      exact h1_int.sub h2_int
    have hF_cont : ContinuousOn F (Set.Ici 0) :=
      (hΦ_cont.comp_continuousOn (continuousOn_steepestDescentPath hρ)).sub
        (hΦ_cont.comp_continuousOn (reflectImCLM.continuous.comp_continuousOn
          (continuousOn_steepestDescentPath hρ)))
    have ha : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
      (hF_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hb : Tendsto F (𝓝[<] T) (𝓝 (F T)) :=
      (hF_cont.continuousAt (Ici_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hderiv_F hint_F ha hb
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint_F
    simp only [Complex.imCLM_apply] at hcomm
    have hF0_im : (F 0).im = 0 := by
      dsimp only [F]
      rw [Complex.sub_im, steepestDescentPath_zero, h_saddle_zero]
    have hFT_im : (F T - F 0).im =
        (Φ (steepestDescentPath ρ T)).im - (Φ (-(star (steepestDescentPath ρ T)))).im := by
      rw [Complex.sub_im, hF0_im, sub_zero]
      dsimp only [F]
      rw [Complex.sub_im]
    rw [← hFT_im, ← hftc, ← hcomm]
    have hcongr : (fun τ : ℝ ↦
        (((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
            hwRationalIntegrand ρ (steepestDescentPath ρ τ) -
          star (((Real.exp (-leadingExponent ρ / t) * Real.exp (-τ / t) : ℝ) : ℂ) *
            hwRationalIntegrand ρ (steepestDescentPath ρ τ))).im) =
        fun τ : ℝ ↦ 2 * Real.exp (-leadingExponent ρ / t) *
          (Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im) := by
      ext τ
      rw [Complex.sub_im, hstar_im]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  -- Step 3: Take `T → ∞` along steepest descent and along real axis + vertical closing segments
  have hlim_sd : Tendsto
      (fun T : ℝ ↦ (Φ (steepestDescentPath ρ T)).im -
        (Φ (-(star (steepestDescentPath ρ T)))).im)
      atTop
      (𝓝 (2 * Real.exp (-leadingExponent ρ / t) *
        ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im)) := by
    have hint_lim := intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_mul_im_hwRationalIntegrand hρ ht) tendsto_id
    have hev : (fun T : ℝ ↦ 2 * Real.exp (-leadingExponent ρ / t) *
        ∫ τ in (0 : ℝ)..T,
          Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im) =ᶠ[atTop]
        (fun T : ℝ ↦ (Φ (steepestDescentPath ρ T)).im -
          (Φ (-(star (steepestDescentPath ρ T)))).im) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (h_zero_T hT).symm
    exact (hint_lim.const_mul (2 * Real.exp (-leadingExponent ρ / t))).congr' hev
  have h_vert_lim : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦
        ∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
          Complex.I * hwIntegrand ρ t
            ((sgn * steepestDescentX ρ T : ℂ) + Complex.I * (y : ℂ)))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C : ℝ := (Real.pi / 2) * Real.exp (Real.pi ^ 2 / (8 * t))
    have htop : Tendsto
        (fun T : ℝ ↦ C * Real.exp (-(steepestDescentX ρ T) ^ 2 / (2 * t) + steepestDescentX ρ T))
        atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_sq_div_add_atTop t ht).comp
        (tendsto_steepestDescentX_atTop hρ)).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    have hy_lt : ∀ᶠ T in atTop, steepestDescentY ρ (steepestDescentX ρ T) < Real.pi / 2 :=
      ((tendsto_steepestDescentY_atTop hρ).comp (tendsto_steepestDescentX_atTop hρ)).eventually
        (eventually_lt_nhds Real.pi_div_two_pos)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hy_lt] with T hT hy_pi
    set xT := steepestDescentX ρ T
    set yT := steepestDescentY ρ xT
    have hquad := steepestDescentPath_quadrant hρ hT
    rw [steepestDescentPath_re hρ hT.le, steepestDescentPath_im hρ hT.le] at hquad
    have hxT_pos : 0 < xT := hquad.1
    have hxT_nn : 0 ≤ xT := hxT_pos.le
    have hyT_mem : yT ∈ Set.Ioo 0 Real.pi := hquad.2
    have hbound : ∀ y ∈ Set.uIoc 0 yT,
        ‖Complex.I * hwIntegrand ρ t ((sgn * xT : ℂ) + Complex.I * (y : ℂ))‖ ≤
          Real.exp (Real.pi ^ 2 / (8 * t)) * Real.exp (-xT ^ 2 / (2 * t) + xT) := by
      intro y hy
      rw [Set.uIoc_of_le hyT_mem.1.le] at hy
      have hy0 : 0 ≤ y := hy.1.le
      have hy_pi2 : y ≤ Real.pi / 2 := le_trans hy.2 hy_pi.le
      have hcos_nn : 0 ≤ Real.cos y :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hy_pi2⟩
      have hsgn_sq : (sgn * xT) ^ 2 = xT ^ 2 := by
        rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
      have hsgn_abs : |sgn * xT| = xT := by
        rw [abs_mul, hsgn, one_mul, abs_of_nonneg hxT_nn]
      have hre_lb : xT ^ 2 / 2 - Real.pi ^ 2 / 8 ≤
          (hwPhase ρ ((sgn * xT : ℂ) + Complex.I * (y : ℂ))).re := by
        have hre := hwPhase_ofReal_add_I_mul_ofReal_re ρ (sgn * xT) y
        push_cast at hre
        rw [hre, hsgn_sq]
        have hcosh_term : 0 ≤ ρ * Real.cosh (sgn * xT) * Real.cos y :=
          mul_nonneg (mul_nonneg hρ.le (Real.cosh_pos _).le) hcos_nn
        have hpiy : 0 ≤ Real.pi * y := mul_nonneg Real.pi_pos.le hy0
        have hysq : y ^ 2 / 2 ≤ Real.pi ^ 2 / 8 := by nlinarith [hy0, hy_pi2]
        linarith
      have hnorm_exp : ‖Complex.exp (-(1 / (t : ℂ)) *
          hwPhase ρ ((sgn * xT : ℂ) + Complex.I * (y : ℂ)))‖ ≤
          Real.exp (Real.pi ^ 2 / (8 * t)) * Real.exp (-xT ^ 2 / (2 * t)) := by
        have harg_re : (-(1 / (t : ℂ)) *
            hwPhase ρ ((sgn * xT : ℂ) + Complex.I * (y : ℂ))).re =
            -(hwPhase ρ ((sgn * xT : ℂ) + Complex.I * (y : ℂ))).re / t := by
          have h1 : -(1 / (t : ℂ)) = (((-1 / t : ℝ)) : ℂ) := by push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
        rw [Complex.norm_exp, harg_re, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiv : -(hwPhase ρ ((sgn * xT : ℂ) + Complex.I * (y : ℂ))).re / t ≤
            -(xT ^ 2 / 2 - Real.pi ^ 2 / 8) / t := by
          gcongr
        linarith [show -(xT ^ 2 / 2 - Real.pi ^ 2 / 8) / t =
          Real.pi ^ 2 / (8 * t) + -xT ^ 2 / (2 * t) by ring]
      have hnorm_sinh : ‖Complex.sinh ((sgn * xT : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.exp xT := by
        have h1 := norm_complex_sinh_ofReal_add_I_mul_ofReal_le (sgn * xT) y
        push_cast at h1
        have hcosh_le : Real.cosh (sgn * xT) ≤ Real.exp xT := by
          rw [Real.cosh_eq]
          have ha1 : sgn * xT ≤ xT := by linarith [le_abs_self (sgn * xT), hsgn_abs]
          have ha2 : -(sgn * xT) ≤ xT := by linarith [neg_le_abs (sgn * xT), hsgn_abs]
          linarith [Real.exp_le_exp.mpr ha1, Real.exp_le_exp.mpr ha2]
        exact h1.trans hcosh_le
      rw [norm_mul, Complex.norm_I, one_mul, hwIntegrand, norm_mul]
      calc
        ‖Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ ((sgn * xT : ℂ) + Complex.I * (y : ℂ)))‖ *
            ‖Complex.sinh ((sgn * xT : ℂ) + Complex.I * (y : ℂ))‖
          ≤ (Real.exp (Real.pi ^ 2 / (8 * t)) * Real.exp (-xT ^ 2 / (2 * t))) * Real.exp xT :=
              mul_le_mul hnorm_exp hnorm_sinh (norm_nonneg _) (by positivity)
        _ = Real.exp (Real.pi ^ 2 / (8 * t)) * Real.exp (-xT ^ 2 / (2 * t) + xT) := by
              rw [mul_assoc, ← Real.exp_add]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_pos hyT_mem.1] at hint_le
    calc
      ‖∫ y in (0 : ℝ)..yT, Complex.I * hwIntegrand ρ t ((sgn * xT : ℂ) + Complex.I * (y : ℂ))‖
        ≤ (Real.exp (Real.pi ^ 2 / (8 * t)) * Real.exp (-xT ^ 2 / (2 * t) + xT)) * yT := hint_le
      _ ≤ (Real.exp (Real.pi ^ 2 / (8 * t)) * Real.exp (-xT ^ 2 / (2 * t) + xT)) *
            (Real.pi / 2) := by
          gcongr
      _ = C * Real.exp (-xT ^ 2 / (2 * t) + xT) := by dsimp [C]; ring
  have hlim_contour : Tendsto
      (fun T : ℝ ↦ (Φ (steepestDescentPath ρ T)).im -
        (Φ (-(star (steepestDescentPath ρ T)))).im)
      atTop (𝓝 (hwContourIntegral ρ t).im) := by
    have hreal_lim : Tendsto
        (fun T : ℝ ↦ ∫ x in (-steepestDescentX ρ T)..steepestDescentX ρ T,
          hwIntegrand ρ t (x : ℂ))
        atTop (𝓝 (hwContourIntegral ρ t)) := by
      rw [hwContourIntegral_def]
      exact intervalIntegral_tendsto_integral
        (integrable_hwContourIntegral_integrand hρ.le ht)
        (tendsto_neg_steepestDescentX_atBot hρ)
        (tendsto_steepestDescentX_atTop hρ)
    have hvr : Tendsto (fun T : ℝ ↦
        ∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
          Complex.I * hwIntegrand ρ t
            ((steepestDescentX ρ T : ℂ) + Complex.I * (y : ℂ))) atTop (𝓝 0) := by
      simpa using h_vert_lim 1 abs_one
    have hvl : Tendsto (fun T : ℝ ↦
        ∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
          Complex.I * hwIntegrand ρ t
            (((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * (y : ℂ))) atTop (𝓝 0) := by
      simpa [Complex.ofReal_neg] using h_vert_lim (-1) ((abs_neg (1 : ℝ)).trans abs_one)
    have hcomb : Tendsto
        (fun T : ℝ ↦
          ((∫ x in (-steepestDescentX ρ T)..steepestDescentX ρ T, hwIntegrand ρ t (x : ℂ)) +
            (∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
              Complex.I * hwIntegrand ρ t
                ((steepestDescentX ρ T : ℂ) + Complex.I * (y : ℂ))) -
            (∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
              Complex.I * hwIntegrand ρ t
                (((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * (y : ℂ)))).im)
        atTop (𝓝 (hwContourIntegral ρ t + 0 - 0).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp ((hreal_lim.add hvr).sub hvl)
    have hlim_eq : (hwContourIntegral ρ t + 0 - 0).im = (hwContourIntegral ρ t).im := by simp
    rw [hlim_eq] at hcomb
    have hev : (fun T : ℝ ↦
        ((∫ x in (-steepestDescentX ρ T)..steepestDescentX ρ T, hwIntegrand ρ t (x : ℂ)) +
          (∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
            Complex.I * hwIntegrand ρ t
              ((steepestDescentX ρ T : ℂ) + Complex.I * (y : ℂ))) -
          (∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
            Complex.I * hwIntegrand ρ t
              (((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * (y : ℂ)))).im) =ᶠ[atTop]
        (fun T : ℝ ↦ (Φ (steepestDescentPath ρ T)).im -
          (Φ (-(star (steepestDescentPath ρ T)))).im) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hr : (∫ x in (-steepestDescentX ρ T)..steepestDescentX ρ T,
          hwIntegrand ρ t (x : ℂ)) =
          Φ (steepestDescentX ρ T : ℂ) - Φ ((-steepestDescentX ρ T : ℝ) : ℂ) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ Φ (x : ℂ)) ?_ ?_
        · intro x _
          have hcomp := HasDerivAt.scomp x (hΦ (x : ℂ)) (Complex.ofRealCLM.hasDerivAt (x := x))
          exact hcomp.congr_deriv (by simp)
        · exact ((differentiable_hwIntegrand ρ t).continuous.comp
            Complex.continuous_ofReal).intervalIntegrable
            (-steepestDescentX ρ T) (steepestDescentX ρ T)
      have hvr_eq : (∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
          Complex.I * hwIntegrand ρ t
            ((steepestDescentX ρ T : ℂ) + Complex.I * (y : ℂ))) =
          Φ (steepestDescentPath ρ T) - Φ (steepestDescentX ρ T : ℂ) := by
        have hftc : (∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
            Complex.I * hwIntegrand ρ t
              ((steepestDescentX ρ T : ℂ) + Complex.I * (y : ℂ))) =
            Φ ((steepestDescentX ρ T : ℂ) +
                Complex.I * (steepestDescentY ρ (steepestDescentX ρ T) : ℂ)) -
              Φ ((steepestDescentX ρ T : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ ↦ Φ ((steepestDescentX ρ T : ℂ) + Complex.I * (u : ℂ))) ?_ ?_
          · intro y _
            have hline : HasDerivAt
                (fun u : ℝ ↦ (steepestDescentX ρ T : ℂ) + Complex.I * (u : ℂ))
                Complex.I y := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I |>.const_add
                (steepestDescentX ρ T : ℂ)
            have hcomp := HasDerivAt.scomp y
              (hΦ ((steepestDescentX ρ T : ℂ) + Complex.I * (y : ℂ))) hline
            exact hcomp.congr_deriv (by simp)
          · exact ((differentiable_hwIntegrand ρ t).continuous.comp
              (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).const_mul
              Complex.I |>.intervalIntegrable 0 (steepestDescentY ρ (steepestDescentX ρ T))
        have hp1 : (steepestDescentX ρ T : ℂ) +
            Complex.I * (steepestDescentY ρ (steepestDescentX ρ T) : ℂ) =
            steepestDescentPath ρ T :=
          (steepestDescentPath_eq_re_add_im hρ hT.le).symm
        have hp0 : (steepestDescentX ρ T : ℂ) + Complex.I * ((0 : ℝ) : ℂ) =
            (steepestDescentX ρ T : ℂ) := by simp
        rw [hftc, hp1, hp0]
      have hvl_eq : (∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
          Complex.I * hwIntegrand ρ t
            (((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * (y : ℂ))) =
          Φ (-(star (steepestDescentPath ρ T))) - Φ ((-steepestDescentX ρ T : ℝ) : ℂ) := by
        have hftc : (∫ y in (0 : ℝ)..steepestDescentY ρ (steepestDescentX ρ T),
            Complex.I * hwIntegrand ρ t
              (((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * (y : ℂ))) =
            Φ (((-steepestDescentX ρ T : ℝ) : ℂ) +
                Complex.I * (steepestDescentY ρ (steepestDescentX ρ T) : ℂ)) -
              Φ (((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ ↦ Φ (((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * (u : ℂ))) ?_ ?_
          · intro y _
            have hline : HasDerivAt
                (fun u : ℝ ↦ ((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * (u : ℂ))
                Complex.I y := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I |>.const_add
                ((-steepestDescentX ρ T : ℝ) : ℂ)
            have hcomp := HasDerivAt.scomp y
              (hΦ (((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * (y : ℂ))) hline
            exact hcomp.congr_deriv (by simp)
          · exact ((differentiable_hwIntegrand ρ t).continuous.comp
              (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).const_mul
              Complex.I |>.intervalIntegrable 0 (steepestDescentY ρ (steepestDescentX ρ T))
        have hp1 : ((-steepestDescentX ρ T : ℝ) : ℂ) +
            Complex.I * (steepestDescentY ρ (steepestDescentX ρ T) : ℂ) =
            -(star (steepestDescentPath ρ T)) := by
          rw [steepestDescentPath_eq_re_add_im hρ hT.le]
          apply Complex.ext <;> simp
        have hp0 : ((-steepestDescentX ρ T : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) =
            ((-steepestDescentX ρ T : ℝ) : ℂ) := by simp
        rw [hftc, hp1, hp0]
      rw [hr, hvr_eq, hvl_eq]
      simp only [Complex.sub_im, Complex.add_im]
      ring
    exact hcomb.congr' hev
  have him_eq : (hwContourIntegral ρ t).im =
      2 * Real.exp (-leadingExponent ρ / t) *
        ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im :=
    tendsto_nhds_unique hlim_contour hlim_sd
  rw [hartmanWatsonTheta_eq_im_hwContourIntegral hρ.le ht, him_eq]
  have hsqrt : Real.sqrt (8 * Real.pi ^ 3 * t ^ 3) =
      2 * Real.sqrt (2 * Real.pi ^ 3 * t ^ 3) := by
    have hpow : (8 : ℝ) * Real.pi ^ 3 * t ^ 3 = 2 ^ 2 * (2 * Real.pi ^ 3 * t ^ 3) := by ring
    rw [hpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hexp : Real.exp (Real.pi ^ 2 / (2 * t)) * Real.exp (-leadingExponent ρ / t) =
      Real.exp (Real.pi ^ 2 / (2 * t) - leadingExponent ρ / t) := by
    rw [← Real.exp_add, sub_eq_add_neg, neg_div]
  rw [hsqrt, ← hexp]
  have hsq_ne : Real.sqrt (2 * Real.pi ^ 3 * t ^ 3) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- Complex-phase form of `\eqref{HWint}`, writing `exp(-h(X) / t)` directly in terms of
`hwPhase ρ (saddlePoint ρ)`. -/
theorem hartmanWatsonTheta_eq_steepestDescent_complex {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    hartmanWatsonTheta (ρ / t) t =
      (ρ / Real.sqrt (2 * Real.pi ^ 3 * t ^ 3)) * Real.exp (Real.pi ^ 2 / (2 * t)) *
        (Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ (saddlePoint ρ)) *
          ∫ τ in Set.Ioi (0 : ℝ),
            ((Real.exp (-τ / t) : ℝ) : ℂ) *
              hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im := by
  have hint := integrableOn_complex_exp_mul_hwRationalIntegrand hρ ht
  have hphase_sp : Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ (saddlePoint ρ)) =
      ((Real.exp (-leadingExponent ρ / t) : ℝ) : ℂ) := by
    have harg : -(1 / (t : ℂ)) * hwPhase ρ (saddlePoint ρ) =
        ((-leadingExponent ρ / t : ℝ) : ℂ) := by
      rw [hwPhase_saddlePoint_eq hρ]
      push_cast
      ring
    rw [harg, Complex.ofReal_exp]
  have him_comm := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at him_comm
  have him_eq : (Complex.exp (-(1 / (t : ℂ)) * hwPhase ρ (saddlePoint ρ)) *
      ∫ τ in Set.Ioi (0 : ℝ),
        ((Real.exp (-τ / t) : ℝ) : ℂ) *
          hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im =
      Real.exp (-leadingExponent ρ / t) *
        ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-τ / t) * (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im := by
    rw [hphase_sp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← him_comm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [hartmanWatsonTheta_eq_steepestDescent hρ ht, him_eq]
  have hexp : Real.exp (Real.pi ^ 2 / (2 * t) - leadingExponent ρ / t) =
      Real.exp (Real.pi ^ 2 / (2 * t)) * Real.exp (-leadingExponent ρ / t) := by
    rw [← Real.exp_add, sub_eq_add_neg, neg_div]
  rw [hexp]
  ring

end

end Papers.arxiv_2504_04992
