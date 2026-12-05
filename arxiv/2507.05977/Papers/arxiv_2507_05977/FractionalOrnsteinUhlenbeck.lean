module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel V. Sasorov,
   "Fractional Brownian Motion with Negative Hurst Exponent", arXiv:2507.05977 (v1),
   https://arxiv.org/abs/2507.05977. Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05977.Basic
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import PaperLib.Analysis.Fourier.BesselHankel.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fractional Ornstein--Uhlenbeck Process for Negative Hurst Exponent and Four-Regime Summary

This module formalizes Section 4 (`\label{fOU}`) and the Section 5 four-regime summary table
(`\label{discussion}`) of Meerson and Sasorov (`arXiv:2507.05977v1`) for Hurst exponent
`-1 / 2 < H < 0`:

1. **Fourier-space double integral (`integral_fou_double_exp`)**: exact evaluation of the
   two-time causal exponential integral in Eq. (43) (`\label{kappafOUbare0}`).
2. **Bare extended fractional Ornstein--Uhlenbeck autocorrelation (Eq. (44),
   `\label{kappafOUbare}`)**: decomposition via `Real.hypergeometricPowerSubOne`, second-order
   stationarity ODE `(d^2 / d\tau^2 - k^2) \kappa^{\mathrm{fOU}}(\tau) = -c(\tau)`, ultraviolet
   divergence at `\tau = 0`, and large-lag asymptotic decay `\kappa^{\mathrm{fOU}}(\tau) \to 0` as
   `\tau \to +\infty`.
3. **Smoothed extended fOU spectral density, variance, and positive-semidefiniteness (Eqs. (45),
   (47), `\label{vardeltafOU}`, `\label{FTKfOU}`)**: integrability of
   `\tilde{\kappa}_\omega^{\mathrm{fOU}}`, Schwinger-parametrization proof that
   `\tilde{\kappa}^{\mathrm{fOU}}(0) = \mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta)`, and
   `ProbabilityTheory.IsCovarianceKernel` for the stationary two-time kernel.
4. **Limiting regimes of `\mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta)` (Eq. (46),
   `\label{smallDeltafOU}`, and Footnote 1, `\label{footnoteH0}`)**:
   - `k \to 0^+` recovery of `smoothedFbmVariance D H \Delta`;
   - `\Delta \to 0^+` asymptotic insensitivity ratio
     `\mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta) / \mathrm{Var}(H, \Delta) \to 1` together with
     ultraviolet divergence `\mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta) \to +\infty`;
   - `H \to 0^-` vanishing at fixed `k \Delta > 0` (`\label{footnoteH0}`);
   - `H \to (-1 / 2)^+` divergence.
5. **Four-regime variance classification (`four_regime_variance_summary`)**: unified summary of
   the `(k = 0, \Delta = 0)`, `(k = 0, \Delta > 0)`, `(k > 0, \Delta = 0)`, and
   `(k > 0, \Delta > 0)` regimes in the Section 5 table.

## Main declarations

* `integral_fou_double_exp`: double exponential integral (Eq. (43), `\label{kappafOUbare0}`).
* `bareFouAutocorr_eq_hypergeometricPowerSubOne`, `bareFouAutocorr_ode`,
  `tendsto_bareFouAutocorr_nhdsNE_zero`, `tendsto_bareFouAutocorr_atTop`: bare extended fOU
  autocorrelation properties (Eq. (44), `\label{kappafOUbare}`).
* `integrable_smoothedFouSpectralDensity`, `smoothedFouAutocorr_zero_eq_smoothedFouVariance`,
  `isCovarianceKernel_smoothedFouAutocorr`: smoothed extended fOU spectral integrability,
  variance evaluation, and covariance-kernel positivity (Eqs. (45), (47), `\label{vardeltafOU}`,
  `\label{FTKfOU}`).
* `tendsto_smoothedFouVariance_nhdsGT_zero_left`,
  `tendsto_smoothedFouVariance_div_smoothedFbmVariance_nhdsGT_zero`,
  `tendsto_smoothedFouVariance_nhdsGT_zero_right`, `tendsto_smoothedFouVariance_nhdsLT_zero`,
  `tendsto_smoothedFouVariance_nhdsGT_neg_half`: limiting regimes of `smoothedFouVariance`
  (Eq. (46), `\label{smallDeltafOU}`, and Footnote 1, `\label{footnoteH0}`).
* `four_regime_variance_summary`: four-regime variance and transition classification
  (Section 5 table, `\label{discussion}`).

## Source correspondence

* `MS_JSTAT_revision2.tex` (`arXiv:2507.05977v1`):
  - Eq. (43) (`\label{kappafOUbare0}`): `integral_fou_double_exp`.
  - Eq. (44) (`\label{kappafOUbare}`): `bareFouAutocorr_eq_hypergeometricPowerSubOne`,
    `bareFouAutocorr_ode`, `tendsto_bareFouAutocorr_nhdsNE_zero`,
    `tendsto_bareFouAutocorr_atTop`.
  - Eqs. (45), (47) (`\label{vardeltafOU}`, `\label{FTKfOU}`):
    `integrable_smoothedFouSpectralDensity`, `smoothedFouAutocorr_zero_eq_smoothedFouVariance`,
    `isCovarianceKernel_smoothedFouAutocorr`.
  - Eq. (46) (`\label{smallDeltafOU}`) and Footnote 1 (`\label{footnoteH0}`):
    `tendsto_smoothedFouVariance_nhdsGT_zero_left`,
    `tendsto_smoothedFouVariance_div_smoothedFbmVariance_nhdsGT_zero`,
    `tendsto_smoothedFouVariance_nhdsGT_zero_right`, `tendsto_smoothedFouVariance_nhdsLT_zero`,
    `tendsto_smoothedFouVariance_nhdsGT_neg_half`.
  - Section 5 table (`\label{discussion}`, lines 502–512): `four_regime_variance_summary`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05977

open Complex Filter Finset MeasureTheory Real Set Topology
open scoped Interval Matrix

/-! ### Common Asymptotic Helpers -/

private lemma tendsto_rpow_nhdsGT_zero_of_neg {p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ (x⁻¹) ^ (-p)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (neg_pos.mpr hp)).comp tendsto_inv_nhdsGT_zero
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]

/-! ### Section 4.1: Fourier-Space Double Exponential Integral -/

private lemma integral_Iic_cexp_linear {a : ℂ} (ha : 0 < a.re) (b : ℂ) (t : ℝ) :
    ∫ τ in Set.Iic t, Complex.exp (a * (τ : ℂ) + b) =
      Complex.exp (a * (t : ℂ) + b) / a := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hsplit : (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ) + b)) =
      fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ)) * Complex.exp b := by
    ext τ; rw [Complex.exp_add]
  rw [hsplit, integral_mul_const]
  have hderiv : ∀ x ∈ Set.Iic t,
      HasDerivAt (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ)) / a) (Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun τ : ℝ ↦ a * (τ : ℂ)) (a * 1) x :=
      ((hasDerivAt_id (x : ℂ)).const_mul a).comp_ofReal
    have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ)) / a)
        (Complex.exp (a * (x : ℂ)) * (a * 1) / a) x :=
      ((Complex.hasDerivAt_exp (a * (x : ℂ))).comp x h1).div_const a
    refine h2.congr_deriv ?_; field_simp [ha_ne]
  have hint : IntegrableOn (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ))) (Set.Iic t) :=
    integrableOn_exp_mul_complex_Iic ha t
  have htend : Tendsto (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ)) / a) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun τ : ℝ ↦ ‖Complex.exp (a * (τ : ℂ)) / a‖) =
        fun τ : ℝ ↦ Real.exp (a.re * τ) / ‖a‖ := by
      ext τ; rw [norm_div, Complex.norm_exp]; simp [Complex.mul_re]
    rw [hnorm]
    simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot ha tendsto_id)).div_const ‖a‖
  rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend,
    sub_zero, div_mul_eq_mul_div, ← Complex.exp_add]

/-- Elementary double exponential integral in the Fourier-space derivation of the bare extended
fractional Ornstein--Uhlenbeck autocorrelation function (Eq. (43), `\label{kappafOUbare0}`). -/
theorem integral_fou_double_exp {k : ℝ} (hk : 0 < k) (t₁ t₂ ω : ℝ) :
    ∫ τ₁ in Set.Iic t₁, ∫ τ₂ in Set.Iic t₂,
        Complex.exp (-(k : ℂ) * ((t₁ : ℂ) - (τ₁ : ℂ) + ((t₂ : ℂ) - (τ₂ : ℂ))) -
          Complex.I * (ω : ℂ) * ((τ₁ : ℂ) - (τ₂ : ℂ))) =
      Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) /
        ((k : ℂ) ^ 2 + (ω : ℂ) ^ 2) := by
  let a₁ : ℂ := (k : ℂ) - Complex.I * (ω : ℂ)
  let a₂ : ℂ := (k : ℂ) + Complex.I * (ω : ℂ)
  have ha₁ : 0 < a₁.re := by simp [a₁, hk]
  have ha₂ : 0 < a₂.re := by simp [a₂, hk]
  have hfactor : ∀ τ₁ τ₂ : ℝ,
      Complex.exp (-(k : ℂ) * ((t₁ : ℂ) - (τ₁ : ℂ) + ((t₂ : ℂ) - (τ₂ : ℂ))) -
        Complex.I * (ω : ℂ) * ((τ₁ : ℂ) - (τ₂ : ℂ))) =
      Complex.exp (a₁ * (τ₁ : ℂ) + (-(k : ℂ) * (t₁ : ℂ))) *
        Complex.exp (a₂ * (τ₂ : ℂ) + (-(k : ℂ) * (t₂ : ℂ))) := by
    intro τ₁ τ₂; rw [← Complex.exp_add]; congr 1; dsimp only [a₁, a₂]; ring
  simp_rw [hfactor, integral_const_mul, integral_Iic_cexp_linear ha₂ (-(k : ℂ) * (t₂ : ℂ)) t₂,
    integral_mul_const, integral_Iic_cexp_linear ha₁ (-(k : ℂ) * (t₁ : ℂ)) t₁]
  rw [div_mul_div_comm, ← Complex.exp_add]
  have hnum : a₁ * (t₁ : ℂ) + -(k : ℂ) * (t₁ : ℂ) + (a₂ * (t₂ : ℂ) + -(k : ℂ) * (t₂ : ℂ)) =
      -Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ)) := by dsimp only [a₁, a₂]; ring
  have hden : a₁ * a₂ = (k : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by
    dsimp only [a₁, a₂]
    calc ((k : ℂ) - Complex.I * (ω : ℂ)) * ((k : ℂ) + Complex.I * (ω : ℂ))
        = (k : ℂ) ^ 2 - Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
      _ = (k : ℂ) ^ 2 - (-1) * (ω : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = (k : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by ring
  rw [hnum, hden]

/-! ### Section 4.2: Bare Extended fOU Autocorrelation Properties -/

/-- Reformulation of `bareFouAutocorr` in terms of `Real.hypergeometricPowerSubOne`, isolating
the singular `|\tau|^{2H}` power law from the regular hypergeometric remainder and hyperbolic
cosine mode (Eq. (44), `\label{kappafOUbare}`). -/
theorem bareFouAutocorr_eq_hypergeometricPowerSubOne (D H k τ : ℝ) :
    bareFouAutocorr D H k τ =
      D * (Real.hypergeometricPowerSubOne (2 * H) k |τ| + |τ| ^ (2 * H) -
        k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.cosh (k * τ)) := by
  rw [bareFouAutocorr_apply, Real.hypergeometricPowerSubOne_def, sq_abs,
    show (2 * H + 1) / 2 = H + 1 / 2 by ring, show (2 * H + 2) / 2 = H + 1 by ring]
  ring

private lemma hasDerivAt_real_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)).congr_deriv
    (by simp [mul_comm])

private lemma hasDerivAt_real_cosh_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (c * t)) (c * Real.sinh (c * x)) x := by
  have heq : (fun t : ℝ ↦ Real.cosh (c * t)) =
      fun t : ℝ ↦ (Real.exp (c * t) + Real.exp (-c * t)) / 2 := by
    ext t; rw [Real.cosh_eq]; ring_nf
  rw [heq]
  refine (((hasDerivAt_real_exp_mul c x).add
    (hasDerivAt_real_exp_mul (-c) x)).div_const 2).congr_deriv ?_
  rw [Real.sinh_eq]; ring_nf

private lemma hasDerivAt_real_sinh_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (c * t)) (c * Real.cosh (c * x)) x := by
  have heq : (fun t : ℝ ↦ Real.sinh (c * t)) =
      fun t : ℝ ↦ (Real.exp (c * t) - Real.exp (-c * t)) / 2 := by
    ext t; rw [Real.sinh_eq]; ring_nf
  rw [heq]
  refine (((hasDerivAt_real_exp_mul c x).sub
    (hasDerivAt_real_exp_mul (-c) x)).div_const 2).congr_deriv ?_
  rw [Real.cosh_eq]; ring_nf

/-- Second-order stationarity ODE `(d^2 / d\tau^2 - k^2) \kappa^{\mathrm{fOU}}(\tau) = -c(\tau)`
on `(0, \infty)` for `-1 / 2 < H < 0` and `k > 0` (Eq. (44), `\label{kappafOUbare}`). -/
theorem bareFouAutocorr_ode {D H k τ : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hk : 0 < k)
    (hτ : 0 < τ) :
    deriv (deriv (bareFouAutocorr D H k)) τ - k ^ 2 * bareFouAutocorr D H k τ =
      -bareFgnAutocorr D H τ := by
  have hβ₁ : -1 < 2 * H := by linarith
  have hβ₀ : 2 * H < 0 := by linarith
  let g : ℝ → ℝ := Real.hypergeometricPowerSubOne (2 * H) k
  let f : ℝ → ℝ := fun t ↦ D * (g t + t ^ (2 * H) -
    k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.cosh (k * t))
  have hd1 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f
      (D * (deriv g t + 2 * H * t ^ (2 * H - 1) -
        k ^ (-2 * H) * Real.Gamma (2 * H + 1) * (k * Real.sinh (k * t)))) t := by
    intro t ht
    have hg1 :=
      (Real.hasDerivAt_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk ht).differentiableAt.hasDerivAt
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 * H)) (2 * H * t ^ (2 * H - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    exact ((hg1.add hrpow).sub ((hasDerivAt_real_cosh_mul k t).const_mul _)).const_mul D
  have hderiv1 : deriv (bareFouAutocorr D H k) =ᶠ[𝓝 τ]
      fun t ↦ D * (deriv g t + 2 * H * t ^ (2 * H - 1) -
        k ^ (-2 * H) * Real.Gamma (2 * H + 1) * (k * Real.sinh (k * t))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with t ht
    have hloc : bareFouAutocorr D H k =ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [bareFouAutocorr_eq_hypergeometricPowerSubOne, abs_of_pos hs]
    rw [hloc.deriv_eq, (hd1 t ht).deriv]
  have hg2 := Real.hasDerivAt_deriv_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk hτ
  have hrpow2 : HasDerivAt (fun x : ℝ ↦ 2 * H * x ^ (2 * H - 1))
      (2 * H * ((2 * H - 1) * τ ^ (2 * H - 2))) τ := by
    have h := (Real.hasDerivAt_rpow_const (p := 2 * H - 1) (Or.inl hτ.ne')).const_mul (2 * H)
    rwa [show 2 * H - 1 - 1 = 2 * H - 2 by ring] at h
  have hd2 : HasDerivAt (deriv (bareFouAutocorr D H k))
      (D * ((k ^ 2 * g τ + k ^ 2 * τ ^ (2 * H)) + 2 * H * ((2 * H - 1) * τ ^ (2 * H - 2)) -
        k ^ (-2 * H) * Real.Gamma (2 * H + 1) * (k * (k * Real.cosh (k * τ))))) τ :=
    (((hg2.add hrpow2).sub ((hasDerivAt_real_sinh_mul k τ).const_mul k |>.const_mul
      _)).const_mul D).congr_of_eventuallyEq hderiv1
  rw [hd2.deriv, bareFouAutocorr_eq_hypergeometricPowerSubOne, bareFgnAutocorr_apply,
    abs_of_pos hτ]
  dsimp only [g]
  ring

/-- Ultraviolet divergence `\kappa^{\mathrm{fOU}}(\tau) \to +\infty` as `\tau \to 0` (`\tau \neq 0`)
for `D > 0`, `-1 / 2 < H < 0`, and `k > 0` (Section 4, `\label{kappafOUbare}`). -/
theorem tendsto_bareFouAutocorr_nhdsNE_zero {D H k : ℝ} (hD : 0 < D) (hH₁ : -1 / 2 < H)
    (hH₀ : H < 0) (hk : 0 < k) :
    Tendsto (bareFouAutocorr D H k) (nhdsWithin 0 {0}ᶜ) atTop := by
  have habs : Tendsto (fun τ : ℝ ↦ |τ|) (nhdsWithin 0 {0}ᶜ) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
      (by simp), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact abs_pos.mpr hτ
  have hhg : Tendsto (fun τ : ℝ ↦ Real.hypergeometricPowerSubOne (2 * H) k |τ|)
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) :=
    (Real.tendsto_hypergeometricPowerSubOne_zero (by linarith) (by linarith) hk).comp habs
  have hrpow : Tendsto (fun τ : ℝ ↦ |τ| ^ (2 * H)) (nhdsWithin 0 {0}ᶜ) atTop :=
    (tendsto_rpow_nhdsGT_zero_of_neg (by linarith : 2 * H < 0)).comp habs
  have hcosh : Tendsto (fun τ : ℝ ↦ -(k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.cosh (k * τ)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (-(k ^ (-2 * H) * Real.Gamma (2 * H + 1) * 1))) := by
    have hc : Continuous
        (fun τ : ℝ ↦ -(k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.cosh (k * τ))) := by
      fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun τ : ℝ ↦ Real.hypergeometricPowerSubOne (2 * H) k |τ| + |τ| ^ (2 * H) +
      -(k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.cosh (k * τ)))
      (nhdsWithin 0 {0}ᶜ) atTop :=
    (hrpow.atTop_add hhg).congr (fun τ ↦ by ring) |>.atTop_add hcosh
  refine (hsum.const_mul_atTop hD).congr fun τ ↦ ?_
  rw [bareFouAutocorr_eq_hypergeometricPowerSubOne]
  ring

private def expResolventRpow (β k τ : ℝ) : ℝ :=
  (k / 2) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-k * |τ - u|) * u ^ β

private lemma integrableOn_exp_mul_rpow_Ioc {β : ℝ} (hβ : -1 < β) (k τ : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (k * u) * u ^ β) (Set.Ioc 0 τ) := by
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ β) (Set.Ioc 0 τ) :=
    (intervalIntegral.intervalIntegrable_rpow' hβ).1
  refine (hint_rpow.const_mul (Real.exp (|k| * τ))).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
      (Measurable.aestronglyMeasurable (measurable_id.pow_const β))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))]
  have hku : k * u ≤ |k| * τ :=
    (mul_le_mul_of_nonneg_right (le_abs_self k) hu.1.le).trans
      (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg k))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hku) (Real.rpow_nonneg hu.1.le _)

private lemma integrableOn_exp_neg_mul_rpow_Ioi {β k : ℝ} (hβ : -1 < β) (hk : 0 < k) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-k * u) * u ^ β) (Set.Ioi 0) := by
  have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := β + 1) (c := k) (a := 0)
    (by linarith) hk le_rfl
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [add_sub_cancel_right, mul_comm, show -(k * u) = -k * u by ring]

private lemma expResolventRpow_split {β k τ : ℝ} (hβ : -1 < β) (hk : 0 < k) (hτ : 0 < τ) :
    expResolventRpow β k τ =
      (k / 2) * ((Real.exp (-k * τ) * ∫ u in (0 : ℝ)..τ, Real.exp (k * u) * u ^ β) +
        Real.exp (k * τ) * ∫ u in Set.Ioi τ, Real.exp (-k * u) * u ^ β) := by
  rw [expResolventRpow]
  have hint_left : IntegrableOn (fun u : ℝ ↦ Real.exp (-k * |τ - u|) * u ^ β) (Set.Ioc 0 τ) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_mul_rpow_Ioc hβ k τ).const_mul (Real.exp (-k * τ)))
      (fun u hu ↦ ?_) measurableSet_Ioc
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2), show -k * (τ - u) = -k * τ + k * u by ring,
      Real.exp_add]; ring
  have hint_right : IntegrableOn (fun u : ℝ ↦ Real.exp (-k * |τ - u|) * u ^ β) (Set.Ioi τ) := by
    refine IntegrableOn.congr_fun
      (((integrableOn_exp_neg_mul_rpow_Ioi hβ hk).mono_set
        (Ioi_subset_Ioi hτ.le)).const_mul (Real.exp (k * τ)))
      (fun u hu ↦ ?_) measurableSet_Ioi
    rw [abs_of_neg (sub_neg.mpr hu), show -k * -(τ - u) = k * τ + -k * u by ring,
      Real.exp_add]; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi hτ.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_left hint_right]
  congr 1
  have h1 : ∫ u in Set.Ioc 0 τ, Real.exp (-k * |τ - u|) * u ^ β =
      Real.exp (-k * τ) * ∫ u in (0 : ℝ)..τ, Real.exp (k * u) * u ^ β := by
    rw [intervalIntegral.integral_of_le hτ.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2), show -k * (τ - u) = -k * τ + k * u by ring,
      Real.exp_add]; ring
  have h2 : ∫ u in Set.Ioi τ, Real.exp (-k * |τ - u|) * u ^ β =
      Real.exp (k * τ) * ∫ u in Set.Ioi τ, Real.exp (-k * u) * u ^ β := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [abs_of_neg (sub_neg.mpr hu), show -k * -(τ - u) = k * τ + -k * u by ring,
      Real.exp_add]; ring
  rw [h1, h2]

private lemma hasDerivAt_integral_Ioc_exp_mul_rpow {β k τ : ℝ} (hβ : -1 < β) (hτ : 0 < τ) :
    HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.exp (k * u) * u ^ β)
      (Real.exp (k * τ) * τ ^ β) τ := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (k * u) * u ^ β) volume 0 (τ + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact integrableOn_exp_mul_rpow_Ioc hβ k (τ + 1)
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (k * u) * u ^ β) (Set.Ioi 0) :=
    fun u hu ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      (Real.continuousAt_rpow_const u β (Or.inl hu.ne'))).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hτ.le, by linarith⟩))))
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi τ hτ)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hτ))

private lemma hasDerivAt_integral_Ioi_exp_neg_mul_rpow {β k τ : ℝ} (hβ : -1 < β) (hk : 0 < k)
    (hτ : 0 < τ) :
    HasDerivAt (fun x : ℝ ↦ ∫ u in Set.Ioi x, Real.exp (-k * u) * u ^ β)
      (-(Real.exp (-k * τ) * τ ^ β)) τ := by
  have hint0 := integrableOn_exp_neg_mul_rpow_Ioi hβ hk
  refine ((hasDerivAt_integral_Ioc_exp_mul_rpow (k := -k) hβ hτ).const_sub
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-k * u) * u ^ β)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hτ] with x hx
  rw [intervalIntegral.integral_of_le hx.le, ← Set.Ioc_union_Ioi_eq_Ioi hx.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set Set.Ioc_subset_Ioi_self) (hint0.mono_set (Set.Ioi_subset_Ioi hx.le))]
  ring

private lemma hasDerivAt_expResolventRpow {β k τ : ℝ} (hβ : -1 < β) (hk : 0 < k) (hτ : 0 < τ) :
    HasDerivAt (expResolventRpow β k)
      ((k ^ 2 / 2) * ((-Real.exp (-k * τ) * ∫ u in (0 : ℝ)..τ, Real.exp (k * u) * u ^ β) +
        Real.exp (k * τ) * ∫ u in Set.Ioi τ, Real.exp (-k * u) * u ^ β)) τ := by
  have heq : expResolventRpow β k =ᶠ[𝓝 τ]
      ((fun x : ℝ ↦ Real.exp (-k * x)) * (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.exp (k * u) * u ^ β) +
        (fun x : ℝ ↦ Real.exp (k * x)) *
          (fun x : ℝ ↦ ∫ u in Set.Ioi x, Real.exp (-k * u) * u ^ β)) *
        (fun _ : ℝ ↦ k / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with x hx
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [expResolventRpow_split hβ hk hx]
    simp only [neg_mul]
    ring
  have hd := (((hasDerivAt_real_exp_mul (-k) τ).mul
      (hasDerivAt_integral_Ioc_exp_mul_rpow (k := k) hβ hτ)).add
    ((hasDerivAt_real_exp_mul k τ).mul
      (hasDerivAt_integral_Ioi_exp_neg_mul_rpow hβ hk hτ))).mul_const (k / 2)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have hexp_cancel : Real.exp (-k * τ) * (Real.exp (k * τ) * τ ^ β) -
      Real.exp (k * τ) * (Real.exp (-k * τ) * τ ^ β) = 0 := by ring
  calc ((-k * Real.exp (-k * τ) * ∫ u in (0 : ℝ)..τ, Real.exp (k * u) * u ^ β) +
        Real.exp (-k * τ) * (Real.exp (k * τ) * τ ^ β) +
        ((k * Real.exp (k * τ) * ∫ u in Set.Ioi τ, Real.exp (-k * u) * u ^ β) +
          Real.exp (k * τ) * -(Real.exp (-k * τ) * τ ^ β))) * (k / 2)
      = (k ^ 2 / 2) * ((-Real.exp (-k * τ) * ∫ u in (0 : ℝ)..τ, Real.exp (k * u) * u ^ β) +
          Real.exp (k * τ) * ∫ u in Set.Ioi τ, Real.exp (-k * u) * u ^ β) +
          (k / 2) * (Real.exp (-k * τ) * (Real.exp (k * τ) * τ ^ β) -
            Real.exp (k * τ) * (Real.exp (-k * τ) * τ ^ β)) := by ring
    _ = _ := by rw [hexp_cancel]; ring

private lemma hasDerivAt_deriv_expResolventRpow {β k τ : ℝ} (hβ : -1 < β) (hk : 0 < k)
    (hτ : 0 < τ) :
    HasDerivAt (deriv (expResolventRpow β k))
      (k ^ 2 * expResolventRpow β k τ - k ^ 2 * τ ^ β) τ := by
  have heq : deriv (expResolventRpow β k) =ᶠ[𝓝 τ]
      ((fun x : ℝ ↦ -Real.exp (-k * x)) *
          (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.exp (k * u) * u ^ β) +
        (fun x : ℝ ↦ Real.exp (k * x)) *
          (fun x : ℝ ↦ ∫ u in Set.Ioi x, Real.exp (-k * u) * u ^ β)) *
        (fun _ : ℝ ↦ k ^ 2 / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with x hx
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [(hasDerivAt_expResolventRpow hβ hk hx).deriv]
    simp only [neg_mul]
    ring
  have h1 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-k * x)) (k * Real.exp (-k * τ)) τ := by
    convert (hasDerivAt_real_exp_mul (-k) τ).neg using 1; ring
  have hd := ((h1.mul (hasDerivAt_integral_Ioc_exp_mul_rpow (k := k) hβ hτ)).add
    ((hasDerivAt_real_exp_mul k τ).mul
      (hasDerivAt_integral_Ioi_exp_neg_mul_rpow hβ hk hτ))).mul_const (k ^ 2 / 2)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [expResolventRpow_split hβ hk hτ]
  have hexp1 : Real.exp (-k * τ) * Real.exp (k * τ) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (k * τ) * Real.exp (-k * τ) = 1 := by rw [← Real.exp_add]; simp
  calc ((k * Real.exp (-k * τ) * ∫ u in (0 : ℝ)..τ, Real.exp (k * u) * u ^ β) +
        -Real.exp (-k * τ) * (Real.exp (k * τ) * τ ^ β) +
        ((k * Real.exp (k * τ) * ∫ u in Set.Ioi τ, Real.exp (-k * u) * u ^ β) +
          Real.exp (k * τ) * -(Real.exp (-k * τ) * τ ^ β))) * (k ^ 2 / 2)
      = k ^ 2 * ((k / 2) * ((Real.exp (-k * τ) * ∫ u in (0 : ℝ)..τ, Real.exp (k * u) * u ^ β) +
          Real.exp (k * τ) * ∫ u in Set.Ioi τ, Real.exp (-k * u) * u ^ β)) -
          (k ^ 2 / 2) * ((Real.exp (-k * τ) * Real.exp (k * τ) +
            Real.exp (k * τ) * Real.exp (-k * τ)) * τ ^ β) := by ring
    _ = _ := by rw [hexp1, hexp2]; ring

private lemma tendsto_integral_Ioc_exp_mul_rpow_zero {β : ℝ} (hβ : -1 < β) (k : ℝ) :
    Tendsto (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..τ, Real.exp (k * u) * u ^ β) (𝓝[>] 0) (𝓝 0) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hupper : Tendsto (fun τ : ℝ ↦ Real.exp |k| * (τ ^ (β + 1) / (β + 1))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun τ : ℝ ↦ Real.exp |k| * (τ ^ (β + 1) / (β + 1))) :=
      continuous_const.mul ((Real.continuous_rpow_const hβ1.le).div_const _)
    simpa [Real.zero_rpow hβ1.ne'] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [intervalIntegral.integral_of_le hτ.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    rw [intervalIntegral.integral_of_le hτ.1.le]
    have hle : ∫ u in Set.Ioc 0 τ, Real.exp (k * u) * u ^ β ≤
        ∫ u in Set.Ioc 0 τ, Real.exp |k| * u ^ β := by
      refine setIntegral_mono_on (integrableOn_exp_mul_rpow_Ioc hβ k τ)
        ((intervalIntegral.intervalIntegrable_rpow' hβ).1.const_mul _) measurableSet_Ioc
        fun u hu ↦ ?_
      have hku : k * u ≤ |k| :=
        (mul_le_mul_of_nonneg_right (le_abs_self k) hu.1.le).trans
          ((mul_le_mul_of_nonneg_left (hu.2.trans hτ.2.le) (abs_nonneg k)).trans_eq (mul_one _))
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hku) (Real.rpow_nonneg hu.1.le _)
    have heval : ∫ u in Set.Ioc 0 τ, Real.exp |k| * u ^ β =
        Real.exp |k| * (τ ^ (β + 1) / (β + 1)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hτ.1.le,
        integral_rpow (Or.inl hβ), Real.zero_rpow hβ1.ne', sub_zero]
    exact hle.trans_eq heval

private lemma tendsto_integral_Ioi_exp_neg_mul_rpow_zero {β k : ℝ} (hβ : -1 < β) (hk : 0 < k) :
    Tendsto (fun τ : ℝ ↦ ∫ u in Set.Ioi τ, Real.exp (-k * u) * u ^ β) (𝓝[>] 0)
      (𝓝 (k ^ (-(β + 1)) * Real.Gamma (β + 1))) := by
  have hint0 := integrableOn_exp_neg_mul_rpow_Ioi hβ hk
  have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-k * u) * u ^ β =
      k ^ (-(β + 1)) * Real.Gamma (β + 1) := by
    have h := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (s := β + 1) (c := k) (by linarith) hk
    refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans h
    rw [add_sub_cancel_right, mul_comm, show -(k * u) = -k * u by ring]
  have hsub := (tendsto_const_nhds (x := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-k * u) * u ^ β)).sub
    (tendsto_integral_Ioc_exp_mul_rpow_zero (k := -k) hβ)
  rw [hval, sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [← hval, ← Set.Ioc_union_Ioi_eq_Ioi hτ.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set Set.Ioc_subset_Ioi_self) (hint0.mono_set (Set.Ioi_subset_Ioi hτ.le)),
    intervalIntegral.integral_of_le hτ.le]
  ring

private lemma expResolventRpow_add_hypergeometricPowerSubOne_eq {β k τ : ℝ} (hβ₁ : -1 < β)
    (hβ₀ : β < 0) (hk : 0 < k) (hτ : 0 < τ) :
    expResolventRpow β k τ + Real.hypergeometricPowerSubOne β k τ =
      (1 / 2) * k ^ (-β) * Real.Gamma (β + 1) * Real.exp (k * τ) := by
  let c₀ : ℝ := (1 / 2) * k ^ (-β) * Real.Gamma (β + 1)
  let w : ℝ → ℝ := fun x ↦ expResolventRpow β k x + Real.hypergeometricPowerSubOne β k x -
    c₀ * Real.exp (k * x)
  have hpow_k : k * (k ^ (-(β + 1))) = k ^ (-β) := by
    nth_rw 1 [← Real.rpow_one k]; rw [← Real.rpow_add hk]; congr 1; ring
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have hA := tendsto_integral_Ioc_exp_mul_rpow_zero hβ₁ k
    have hB := tendsto_integral_Ioi_exp_neg_mul_rpow_zero hβ₁ hk
    have he1 : Tendsto (fun x : ℝ ↦ Real.exp (-k * x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (-k * x)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have he2 : Tendsto (fun x : ℝ ↦ Real.exp (k * x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (k * x)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hR : Tendsto (expResolventRpow β k) (𝓝[>] 0) (𝓝 c₀) := by
      have hcomb := (((he1.mul hA).add (he2.mul hB)).const_mul (k / 2))
      have hval : (k / 2) * (1 * 0 + 1 * (k ^ (-(β + 1)) * Real.Gamma (β + 1))) = c₀ := by
        dsimp only [c₀]
        calc (k / 2) * (1 * 0 + 1 * (k ^ (-(β + 1)) * Real.Gamma (β + 1)))
            = (1 / 2) * (k * k ^ (-(β + 1))) * Real.Gamma (β + 1) := by ring
          _ = c₀ := by dsimp only [c₀]; rw [hpow_k]
      rw [hval] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (expResolventRpow_split hβ₁ hk hx).symm
    simpa [w] using (hR.add (Real.tendsto_hypergeometricPowerSubOne_zero hβ₁ hβ₀ hk)).sub
      (he2.const_mul c₀)
  have hw_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt w (deriv (expResolventRpow β k) x +
        deriv (Real.hypergeometricPowerSubOne β k) x - c₀ * (k * Real.exp (k * x))) x := by
    intro x hx
    have h1 := (hasDerivAt_expResolventRpow hβ₁ hk hx).differentiableAt.hasDerivAt
    have h2 :=
      (Real.hasDerivAt_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk hx).differentiableAt.hasDerivAt
    exact (h1.add h2).sub ((hasDerivAt_real_exp_mul k x).const_mul c₀)
  have hdw_lim : Tendsto (deriv w) (𝓝[>] 0) (𝓝 0) := by
    have hA := tendsto_integral_Ioc_exp_mul_rpow_zero hβ₁ k
    have hB := tendsto_integral_Ioi_exp_neg_mul_rpow_zero hβ₁ hk
    have he1 : Tendsto (fun x : ℝ ↦ -Real.exp (-k * x)) (𝓝[>] 0) (𝓝 (-1)) := by
      have hc : Continuous (fun x : ℝ ↦ -Real.exp (-k * x)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have he2 : Tendsto (fun x : ℝ ↦ Real.exp (k * x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (k * x)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hdR : Tendsto (deriv (expResolventRpow β k)) (𝓝[>] 0) (𝓝 (k * c₀)) := by
      have hcomb := (((he1.mul hA).add (he2.mul hB)).const_mul (k ^ 2 / 2))
      have hval : (k ^ 2 / 2) * (-1 * 0 + 1 * (k ^ (-(β + 1)) * Real.Gamma (β + 1))) = k * c₀ := by
        dsimp only [c₀]
        calc (k ^ 2 / 2) * (-1 * 0 + 1 * (k ^ (-(β + 1)) * Real.Gamma (β + 1)))
            = k * ((1 / 2) * (k * k ^ (-(β + 1))) * Real.Gamma (β + 1)) := by ring
          _ = k * c₀ := by dsimp only [c₀]; rw [hpow_k]
      rw [hval] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hasDerivAt_expResolventRpow hβ₁ hk hx).deriv.symm
    have htot := (hdR.add (Real.tendsto_deriv_hypergeometricPowerSubOne_zero hβ₁ hβ₀ hk)).sub
      (he2.const_mul (c₀ * k))
    rw [show k * c₀ + 0 - c₀ * k * 1 = 0 by ring] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hw_deriv x hx).deriv]; ring
  have hw_ode : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv w) (k ^ 2 * w x) x := by
    intro x hx
    have heq : deriv w =ᶠ[𝓝 x] fun t : ℝ ↦ deriv (expResolventRpow β k) t +
        deriv (Real.hypergeometricPowerSubOne β k) t - c₀ * (k * Real.exp (k * t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (hw_deriv t ht).deriv
    have h1 := hasDerivAt_deriv_expResolventRpow hβ₁ hk hx
    have h2 := Real.hasDerivAt_deriv_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk hx
    have h3 : HasDerivAt (fun t : ℝ ↦ c₀ * (k * Real.exp (k * t)))
        (c₀ * (k * (k * Real.exp (k * x)))) x :=
      ((hasDerivAt_real_exp_mul k x).const_mul k).const_mul c₀
    refine ((h1.add h2).sub h3).congr_of_eventuallyEq heq |>.congr_deriv ?_
    dsimp only [w]; ring
  let u₁ : ℝ → ℝ := fun x ↦ Real.exp (k * x) * (deriv w x - k * w x)
  let u₂ : ℝ → ℝ := fun x ↦ Real.exp (-k * x) * (deriv w x + k * w x)
  have hu₁_hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u₁ 0 x := by
    intro x hx
    refine ((hasDerivAt_real_exp_mul k x).mul
      ((hw_ode x hx).sub ((hw_deriv x hx).const_mul k))).congr_deriv ?_
    simp only [Pi.sub_apply]; rw [(hw_deriv x hx).deriv]; ring
  have hu₂_hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u₂ 0 x := by
    intro x hx
    refine ((hasDerivAt_real_exp_mul (-k) x).mul
      ((hw_ode x hx).add ((hw_deriv x hx).const_mul k))).congr_deriv ?_
    simp only [Pi.add_apply]; rw [(hw_deriv x hx).deriv]; ring
  have hu₁_lim : Tendsto u₁ (𝓝[>] 0) (𝓝 0) := by
    have he1 : Tendsto (fun x : ℝ ↦ Real.exp (k * x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (k * x)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [u₁] using he1.mul (hdw_lim.sub (hw_lim.const_mul k))
  have hu₂_lim : Tendsto u₂ (𝓝[>] 0) (𝓝 0) := by
    have he2 : Tendsto (fun x : ℝ ↦ Real.exp (-k * x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (-k * x)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [u₂] using he2.mul (hdw_lim.add (hw_lim.const_mul k))
  have hu₁_val : u₁ τ = 0 := by
    have hconst : Tendsto u₁ (𝓝[>] 0) (𝓝 (u₁ τ)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
          (fun y hy ↦ (hu₁_hd y hy).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ (hu₁_hd y hy).deriv) hτ hx)
    exact tendsto_nhds_unique hconst hu₁_lim
  have hu₂_val : u₂ τ = 0 := by
    have hconst : Tendsto u₂ (𝓝[>] 0) (𝓝 (u₂ τ)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
          (fun y hy ↦ (hu₂_hd y hy).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ (hu₂_hd y hy).deriv) hτ hx)
    exact tendsto_nhds_unique hconst hu₂_lim
  have hsub1 : deriv w τ - k * w τ = 0 :=
    (mul_eq_zero.mp hu₁_val).resolve_left (Real.exp_pos _).ne'
  have hadd2 : deriv w τ + k * w τ = 0 :=
    (mul_eq_zero.mp hu₂_val).resolve_left (Real.exp_pos _).ne'
  have hw0 : w τ = 0 := by nlinarith
  exact sub_eq_zero.mp hw0

private lemma tendsto_expResolventRpow_atTop {β k : ℝ} (hβ₁ : -1 < β) (hβ₀ : β < 0) (hk : 0 < k) :
    Tendsto (expResolventRpow β k) atTop (𝓝 0) := by
  have hβ1_pos : 0 < β + 1 := by linarith
  have hleft : Tendsto (fun τ : ℝ ↦ Real.exp (-k * (τ / 2)) * ((τ / 2) ^ (β + 1) / (β + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-k * u) * u ^ (β + 1)) atTop (𝓝 0) := by
      simpa [mul_comm] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β + 1) k hk
    simpa [div_eq_mul_inv, mul_assoc] using
      (h1.comp (tendsto_id.atTop_div_const zero_lt_two)).div_const (β + 1)
  have hright : Tendsto (fun τ : ℝ ↦ (τ / 2) ^ β * (2 / k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u ^ β) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by linarith : 0 < -β)
    simpa using (h1.comp (tendsto_id.atTop_div_const zero_lt_two)).mul_const (2 / k)
  have hsum := (hleft.add hright).const_mul (k / 2)
  rw [add_zero, mul_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ _
    rw [expResolventRpow]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [expResolventRpow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hτ2 : 0 < τ / 2 := half_pos hτ
    have hint_dom : IntegrableOn (fun u : ℝ ↦ Real.exp (-k * |τ - u|) * u ^ β) (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_rpow_Ioi hβ₁ hk).const_mul (Real.exp (k * τ)))
        (fun _ _ ↦ rfl) measurableSet_Ioi |>.mono'
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable).mul
          (Measurable.aestronglyMeasurable (measurable_id.pow_const β))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))]
      have htri : u - τ ≤ |τ - u| := by rw [abs_sub_comm]; exact le_abs_self _
      have hexp : Real.exp (-k * |τ - u|) ≤ Real.exp (k * τ) * Real.exp (-k * u) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu.le _)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hτ2.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_dom.mono_set Set.Ioc_subset_Ioi_self) (hint_dom.mono_set (Set.Ioi_subset_Ioi hτ2.le))]
    refine add_le_add ?_ ?_
    · have hb1 : ∫ u in Set.Ioc 0 (τ / 2), Real.exp (-k * |τ - u|) * u ^ β ≤
          ∫ u in Set.Ioc 0 (τ / 2), Real.exp (-k * (τ / 2)) * u ^ β := by
        refine setIntegral_mono_on (hint_dom.mono_set Set.Ioc_subset_Ioi_self)
          ((intervalIntegral.intervalIntegrable_rpow' hβ₁).1.const_mul _) measurableSet_Ioc
          fun u hu ↦ ?_
        have hdiff : τ / 2 ≤ |τ - u| := by
          rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.2]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
          (Real.rpow_nonneg hu.1.le _)
      have heval1 : ∫ u in Set.Ioc 0 (τ / 2), Real.exp (-k * (τ / 2)) * u ^ β =
          Real.exp (-k * (τ / 2)) * ((τ / 2) ^ (β + 1) / (β + 1)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hτ2.le,
          integral_rpow (Or.inl hβ₁), Real.zero_rpow hβ1_pos.ne', sub_zero]
      exact hb1.trans_eq heval1
    · have htrans : Integrable (fun u : ℝ ↦ Real.exp (-(k * |u - τ|))) :=
        (TauCeti.integrable_exp_neg_mul_abs hk).comp_sub_right τ
      have hint_whole : Integrable (fun u : ℝ ↦ Real.exp (-k * |τ - u|)) :=
        htrans.congr (Eventually.of_forall fun u : ℝ ↦ by dsimp only; rw [abs_sub_comm]; ring_nf)
      have hb2 : ∫ u in Set.Ioi (τ / 2), Real.exp (-k * |τ - u|) * u ^ β ≤
          ∫ u in Set.Ioi (τ / 2), (τ / 2) ^ β * Real.exp (-k * |τ - u|) := by
        refine setIntegral_mono_on (hint_dom.mono_set (Set.Ioi_subset_Ioi hτ2.le))
          (hint_whole.integrableOn.const_mul _) measurableSet_Ioi fun u hu ↦ ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hτ2 hu.le hβ₀.le)
          (Real.exp_pos _).le
      have heval2 : ∫ u in Set.Ioi (τ / 2), (τ / 2) ^ β * Real.exp (-k * |τ - u|) ≤
          (τ / 2) ^ β * (2 / k) := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ2.le _)
        have hle := setIntegral_le_integral (s := Set.Ioi (τ / 2)) hint_whole
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        have hwhole : ∫ u : ℝ, Real.exp (-k * |τ - u|) = 2 / k := by
          have h1 : (fun u : ℝ ↦ Real.exp (-k * |τ - u|)) =
              fun u : ℝ ↦ Real.exp (-(k * |u - τ|)) := by ext u; rw [abs_sub_comm]; ring_nf
          rw [h1, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(k * |u|))) τ,
            TauCeti.integral_exp_neg_mul_abs hk]
        exact hle.trans_eq hwhole
      exact hb2.trans heval2

/-- Large-lag asymptotic decay `\kappa^{\mathrm{fOU}}(\tau) \to 0` as `\tau \to +\infty` for
`-1 / 2 < H < 0` and `k > 0` (Eq. (44), `\label{kappafOUbare}`). -/
theorem tendsto_bareFouAutocorr_atTop {D H k : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0)
    (hk : 0 < k) :
    Tendsto (bareFouAutocorr D H k) atTop (𝓝 0) := by
  have hβ₁ : -1 < 2 * H := by linarith
  have hβ₀ : 2 * H < 0 := by linarith
  have hpow : Tendsto (fun τ : ℝ ↦ τ ^ (2 * H)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * H))
  have hexp : Tendsto (fun τ : ℝ ↦ (1 / 2) * k ^ (-2 * H) * Real.Gamma (2 * H + 1) *
      Real.exp (-k * τ)) atTop (𝓝 0) := by
    have hm : Tendsto (fun τ : ℝ ↦ -k * τ) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hm).const_mul
      ((1 / 2) * k ^ (-2 * H) * Real.Gamma (2 * H + 1))
  have htot := ((hpow.sub (tendsto_expResolventRpow_atTop hβ₁ hβ₀ hk)).sub hexp).const_mul D
  rw [sub_zero, sub_zero, mul_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hid := expResolventRpow_add_hypergeometricPowerSubOne_eq hβ₁ hβ₀ hk hτ
  rw [show -(2 * H) = -2 * H by ring] at hid
  have hhg : Real.hypergeometricPowerSubOne (2 * H) k τ =
      (1 / 2) * k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.exp (k * τ) -
        expResolventRpow (2 * H) k τ := eq_sub_of_add_eq' hid
  rw [bareFouAutocorr_eq_hypergeometricPowerSubOne, abs_of_pos hτ, hhg, Real.cosh_eq]
  simp only [neg_mul]; ring

/-! ### Section 4.3: Smoothed Extended fOU Spectral Integrability, Variance & Covariance Kernel -/

private lemma integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω : ℝ ↦ ω ^ 2 * Real.exp (-a * ω ^ 2)) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hdom := (integrable_exp_neg_mul_sq ha2).const_mul (2 / a)
  refine hdom.mono' ((continuous_pow 2).mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ω) (Real.exp_pos _).le)]
  have hexp1 : a / 2 * ω ^ 2 ≤ Real.exp (a / 2 * ω ^ 2) :=
    (lt_add_of_pos_right _ zero_lt_one).le.trans (Real.add_one_le_exp _)
  have hexp2 : Real.exp (a / 2 * ω ^ 2) * Real.exp (-a * ω ^ 2) =
      Real.exp (-(a / 2) * ω ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  calc ω ^ 2 * Real.exp (-a * ω ^ 2)
      = (2 / a) * ((a / 2 * ω ^ 2) * Real.exp (-a * ω ^ 2)) := by field_simp [ha.ne']
    _ ≤ (2 / a) * (Real.exp (a / 2 * ω ^ 2) * Real.exp (-a * ω ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le)
          (by positivity)
    _ = 2 / a * Real.exp (-(a / 2) * ω ^ 2) := by rw [hexp2]

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 2)
    (ha : 0 < a) :
    Integrable (fun ω : ℝ ↦ |ω| ^ γ * Real.exp (-a * ω ^ 2)) := by
  have hcont : Continuous (fun ω : ℝ ↦ |ω| ^ γ * Real.exp (-a * ω ^ 2)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hγ0).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine ((integrable_exp_neg_mul_sq ha).add (integrable_sq_mul_exp_neg_mul_sq ha)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) _) (Real.exp_pos _).le)]
  have hpow : |ω| ^ γ ≤ 1 + ω ^ 2 := by
    rcases le_or_gt |ω| 1 with hle | hgt
    · exact (Real.rpow_le_one (abs_nonneg ω) hle hγ0).trans (by linarith [sq_nonneg ω])
    · calc |ω| ^ γ ≤ |ω| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hgt.le hγ2
        _ = ω ^ 2 := by rw [Real.rpow_two, sq_abs]
        _ ≤ 1 + ω ^ 2 := by linarith
  calc |ω| ^ γ * Real.exp (-a * ω ^ 2) ≤ (1 + ω ^ 2) * Real.exp (-a * ω ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (-a * ω ^ 2) + ω ^ 2 * Real.exp (-a * ω ^ 2) := by ring

/-- Integrability of the Gaussian-smoothed extended fractional Ornstein--Uhlenbeck spectral
density `\tilde{\kappa}_\omega^{\mathrm{fOU}}` on `\mathbb{R}` for `-1 / 2 < H < 0`, `k > 0`, and
`\Delta > 0` (Eq. (47), `\label{FTKfOU}`). -/
theorem integrable_smoothedFouSpectralDensity {D H k Δ : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0)
    (hk : 0 < k) (hΔ : 0 < Δ) :
    Integrable (smoothedFouSpectralDensity D H k Δ) := by
  let C : ℝ := 2 * D * Real.sin (Real.pi * |H|) * Real.Gamma (2 * H + 1)
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hcont : Continuous (smoothedFouSpectralDensity D H k Δ) := by
    have hden : ∀ ω : ℝ, k ^ 2 + ω ^ 2 ≠ 0 := fun ω ↦
      (add_pos_of_pos_of_nonneg hk2 (sq_nonneg ω)).ne'
    have hpow : Continuous (fun ω : ℝ ↦ |ω| ^ (1 - 2 * H)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hfn : smoothedFouSpectralDensity D H k Δ =
        fun ω : ℝ ↦ 2 * D * Real.exp (-Δ ^ 2 * ω ^ 2) * Real.sin (Real.pi * |H|) *
          Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H) / (k ^ 2 + ω ^ 2) :=
      funext (smoothedFouSpectralDensity_apply D H k Δ)
    rw [hfn]
    exact (((((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_pow 2)))).mul continuous_const).mul continuous_const).mul hpow).div
      (continuous_const.add (continuous_pow 2)) hden)
  have hdom := (integrable_abs_rpow_mul_exp_neg_mul_sq (γ := 1 - 2 * H) (a := Δ ^ 2)
    (by linarith) (by linarith) (sq_pos_of_pos hΔ)).const_mul (|C| / k ^ 2)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with ω
  have hden_pos : 0 < k ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg hk2 (sq_nonneg ω)
  rw [smoothedFouSpectralDensity_apply, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  have hnum : |2 * D * Real.exp (-Δ ^ 2 * ω ^ 2) * Real.sin (Real.pi * |H|) *
      Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H)| =
      |C| * (|ω| ^ (1 - 2 * H) * Real.exp (-Δ ^ 2 * ω ^ 2)) := by
    have hrew : 2 * D * Real.exp (-Δ ^ 2 * ω ^ 2) * Real.sin (Real.pi * |H|) *
        Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H) =
        C * (|ω| ^ (1 - 2 * H) * Real.exp (-Δ ^ 2 * ω ^ 2)) := by dsimp only [C]; ring
    rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) _)
      (Real.exp_pos _).le)]
  rw [hnum, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc |C| (k ^ 2)⁻¹, mul_comm (k ^ 2)⁻¹]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (inv_anti₀ hk2 (le_add_of_nonneg_right (sq_nonneg ω)))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) _) (Real.exp_pos _).le))
    (abs_nonneg C)

private lemma integral_Ioi_comp_add (g : ℝ → ℝ) (a : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), g (s + a) = ∫ u in Set.Ioi a, g u := by
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ g (s + a)) =
      fun s : ℝ ↦ (Set.Ioi a).indicator g (s + a) := by
    ext s
    by_cases hs : (0 : ℝ) < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs),
        Set.indicator_of_notMem (show s + a ∉ Set.Ioi a by simp [hs])]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, hind]
  exact integral_add_right_eq_self ((Set.Ioi a).indicator g) a

/-- Exact equality `\tilde{\kappa}^{\mathrm{fOU}}(0) = \mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta)`
between the zero-lag inverse Fourier transform of Eq. (47) and the incomplete-Gamma variance
formula in Eq. (45) (`\label{vardeltafOU}`, `\label{FTKfOU}`) for `-1 / 2 < H < 0`, `k > 0`, and
`\Delta > 0`. -/
theorem smoothedFouAutocorr_zero_eq_smoothedFouVariance {D H k Δ : ℝ} (hH₁ : -1 / 2 < H)
    (hH₀ : H < 0) (hk : 0 < k) (hΔ : 0 < Δ) :
    smoothedFouAutocorr D H k Δ 0 = smoothedFouVariance D H k Δ := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  let C₀ : ℝ := 2 * D * Real.sin (Real.pi * |H|) * Real.Gamma (2 * H + 1)
  have h1 : smoothedFouAutocorr D H k Δ 0 =
      (C₀ / (2 * Real.pi)) *
        ∫ ω : ℝ, Real.exp (-Δ ^ 2 * ω ^ 2) * |ω| ^ (1 - 2 * H) * (k ^ 2 + ω ^ 2)⁻¹ := by
    rw [smoothedFouAutocorr_apply]
    have hfn : (fun ω : ℝ ↦ smoothedFouSpectralDensity D H k Δ ω * Real.cos (ω * 0)) =
        fun ω : ℝ ↦ C₀ * (Real.exp (-Δ ^ 2 * ω ^ 2) * |ω| ^ (1 - 2 * H) * (k ^ 2 + ω ^ 2)⁻¹) := by
      ext ω
      rw [smoothedFouSpectralDensity_apply]; simp only [mul_zero, Real.cos_zero, mul_one]
      dsimp only [C₀]; ring
    rw [hfn, integral_const_mul]; ring
  let F : ℝ × ℝ → ℝ := fun p ↦
    |p.1| ^ (1 - 2 * H) * Real.exp (-(p.2 * k ^ 2 + (Δ ^ 2 + p.2) * p.1 ^ 2))
  have hschwinger : ∀ ω : ℝ,
      Real.exp (-Δ ^ 2 * ω ^ 2) * |ω| ^ (1 - 2 * H) * (k ^ 2 + ω ^ 2)⁻¹ =
        ∫ s in Set.Ioi (0 : ℝ), F (ω, s) := by
    intro ω
    have hden_pos : 0 < k ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg hk2 (sq_nonneg ω)
    have hinv : (k ^ 2 + ω ^ 2)⁻¹ = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s * (k ^ 2 + ω ^ 2))) := by
      have h := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (s := 1) (c := k ^ 2 + ω ^ 2)
        zero_lt_one hden_pos
      rw [Real.rpow_neg_one, Real.Gamma_one, mul_one] at h
      refine h.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_)
      simp [mul_comm]
    rw [hinv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [F]
    calc Real.exp (-Δ ^ 2 * ω ^ 2) * |ω| ^ (1 - 2 * H) * Real.exp (-(s * (k ^ 2 + ω ^ 2)))
        = |ω| ^ (1 - 2 * H) * (Real.exp (-Δ ^ 2 * ω ^ 2) * Real.exp (-(s * (k ^ 2 + ω ^ 2)))) := by
          ring
      _ = |ω| ^ (1 - 2 * H) * Real.exp (-(s * k ^ 2 + (Δ ^ 2 + s) * ω ^ 2)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hF_meas : AEStronglyMeasurable F (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    ((continuous_abs.comp continuous_fst |>.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  have hF_int : Integrable F (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨Eventually.of_forall fun ω ↦ ?_, ?_⟩
    · have hden_pos : 0 < k ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg hk2 (sq_nonneg ω)
      have hint_s : IntegrableOn (fun s : ℝ ↦ Real.exp (-(s * (k ^ 2 + ω ^ 2)))) (Set.Ioi 0) := by
        refine IntegrableOn.congr_fun
          (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1)
            (c := k ^ 2 + ω ^ 2) (a := 0) zero_lt_one hden_pos le_rfl)
          (fun s _ ↦ ?_) measurableSet_Ioi
        simp [mul_comm]
      refine IntegrableOn.congr_fun
        (hint_s.const_mul (Real.exp (-Δ ^ 2 * ω ^ 2) * |ω| ^ (1 - 2 * H)))
        (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only [F]
      calc Real.exp (-Δ ^ 2 * ω ^ 2) * |ω| ^ (1 - 2 * H) * Real.exp (-(s * (k ^ 2 + ω ^ 2)))
          = |ω| ^ (1 - 2 * H) *
              (Real.exp (-Δ ^ 2 * ω ^ 2) * Real.exp (-(s * (k ^ 2 + ω ^ 2)))) := by ring
        _ = |ω| ^ (1 - 2 * H) * Real.exp (-(s * k ^ 2 + (Δ ^ 2 + s) * ω ^ 2)) := by
            rw [← Real.exp_add]; congr 2; ring
    · have hnorm_eq : (fun ω : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), ‖F (ω, s)‖) =
          fun ω : ℝ ↦ (|ω| ^ (1 - 2 * H) * Real.exp (-Δ ^ 2 * ω ^ 2)) * (k ^ 2 + ω ^ 2)⁻¹ := by
        ext ω
        have hpos : ∫ s in Set.Ioi (0 : ℝ), ‖F (ω, s)‖ = ∫ s in Set.Ioi (0 : ℝ), F (ω, s) :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) _) (Real.exp_pos _).le)
        rw [hpos, ← hschwinger ω]; ring
      rw [hnorm_eq]
      have hdom := (integrable_abs_rpow_mul_exp_neg_mul_sq (γ := 1 - 2 * H) (a := Δ ^ 2)
        (by linarith) (by linarith) (sq_pos_of_pos hΔ)).const_mul (k ^ 2)⁻¹
      refine hdom.mono' (((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
        ((continuous_const.add (continuous_pow 2)).inv₀ fun ω ↦
          (add_pos_of_pos_of_nonneg hk2 (sq_nonneg ω)).ne')).aestronglyMeasurable ?_
      filter_upwards with ω
      have hden_pos : 0 < k ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg hk2 (sq_nonneg ω)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) _)
        (Real.exp_pos _).le) (inv_nonneg.mpr hden_pos.le)), mul_comm (k ^ 2)⁻¹]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ hk2 (le_add_of_nonneg_right (sq_nonneg ω)))
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) _) (Real.exp_pos _).le)
  have hswap : ∫ ω : ℝ, Real.exp (-Δ ^ 2 * ω ^ 2) * |ω| ^ (1 - 2 * H) * (k ^ 2 + ω ^ 2)⁻¹ =
      ∫ s in Set.Ioi (0 : ℝ), ∫ ω : ℝ, F (ω, s) := by
    simp_rw [hschwinger]; exact MeasureTheory.integral_integral_swap hF_int
  have hinner : ∀ s ∈ Set.Ioi (0 : ℝ),
      ∫ ω : ℝ, F (ω, s) =
        Real.Gamma (1 - H) * ((Δ ^ 2 + s) ^ (H - 1) * Real.exp (-k ^ 2 * s)) := by
    intro s hs
    have ha : 0 < Δ ^ 2 + s := by linarith [sq_nonneg Δ, mem_Ioi.mp hs]
    have hsplit_F : (fun ω : ℝ ↦ F (ω, s)) = fun ω : ℝ ↦
        Real.exp (-k ^ 2 * s) * (|ω| ^ (1 - 2 * H) * Real.exp (-(Δ ^ 2 + s) * ω ^ 2)) := by
      ext ω; dsimp only [F]
      rw [show -(s * k ^ 2 + (Δ ^ 2 + s) * ω ^ 2) = -k ^ 2 * s + -(Δ ^ 2 + s) * ω ^ 2 by ring,
        Real.exp_add]; ring
    rw [hsplit_F, integral_const_mul]
    have hint_ω := integrable_abs_rpow_mul_exp_neg_mul_sq (γ := 1 - 2 * H) (a := Δ ^ 2 + s)
      (by linarith) (by linarith) ha
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint_ω.integrableOn hint_ω.integrableOn]
    have hpos_int : ∫ ω in Set.Ioi (0 : ℝ), |ω| ^ (1 - 2 * H) * Real.exp (-(Δ ^ 2 + s) * ω ^ 2) =
        2⁻¹ * (Δ ^ 2 + s) ^ (H - 1) * Real.Gamma (1 - H) := by
      have h := integral_rpow_mul_exp_neg_mul_sq_Ioi (γ := 1 - 2 * H) (by linarith) ha
      rw [show -((1 - 2 * H) + 1) / 2 = H - 1 by ring,
        show ((1 - 2 * H) + 1) / 2 = 1 - H by ring] at h
      refine (setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_).trans h
      rw [abs_of_pos hω]
    have hneg_int : ∫ ω in Set.Iic (0 : ℝ), |ω| ^ (1 - 2 * H) * Real.exp (-(Δ ^ 2 + s) * ω ^ 2) =
        ∫ ω in Set.Ioi (0 : ℝ), |ω| ^ (1 - 2 * H) * Real.exp (-(Δ ^ 2 + s) * ω ^ 2) := by
      have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := Homeomorph.neg ℝ |>.measurableEmbedding
      have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
        Measure.measurePreserving_neg _
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext x; simp
      rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← hpre,
        ← hmp.setIntegral_preimage_emb hemb
          (fun ω : ℝ ↦ |ω| ^ (1 - 2 * H) * Real.exp (-(Δ ^ 2 + s) * ω ^ 2)) (Set.Ioi 0)]
      refine setIntegral_congr_fun (by rw [hpre]; exact measurableSet_Iio) fun ω _ ↦ ?_
      simp
    rw [hneg_int, hpos_int]; ring
  have houter : ∫ s in Set.Ioi (0 : ℝ),
      Real.Gamma (1 - H) * ((Δ ^ 2 + s) ^ (H - 1) * Real.exp (-k ^ 2 * s)) =
      Real.Gamma (1 - H) * Real.exp (k ^ 2 * Δ ^ 2) *
        (k ^ (-2 * H) * Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2)) := by
    rw [integral_const_mul, mul_assoc]
    congr 1
    have hshift : ∫ s in Set.Ioi (0 : ℝ), (Δ ^ 2 + s) ^ (H - 1) * Real.exp (-k ^ 2 * s) =
        Real.exp (k ^ 2 * Δ ^ 2) *
          ∫ u in Set.Ioi (Δ ^ 2), u ^ (H - 1) * Real.exp (-(k ^ 2 * u)) := by
      rw [← integral_const_mul, ← integral_Ioi_comp_add
        (fun u : ℝ ↦ Real.exp (k ^ 2 * Δ ^ 2) * (u ^ (H - 1) * Real.exp (-(k ^ 2 * u)))) (Δ ^ 2)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [add_comm s (Δ ^ 2),
        show -(k ^ 2 * (Δ ^ 2 + s)) = -(k ^ 2 * Δ ^ 2) + -k ^ 2 * s by ring, Real.exp_add]
      calc (Δ ^ 2 + s) ^ (H - 1) * Real.exp (-k ^ 2 * s)
          = (Real.exp (k ^ 2 * Δ ^ 2) * Real.exp (-(k ^ 2 * Δ ^ 2))) *
              ((Δ ^ 2 + s) ^ (H - 1) * Real.exp (-k ^ 2 * s)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (k ^ 2 * Δ ^ 2) * ((Δ ^ 2 + s) ^ (H - 1) *
              (Real.exp (-(k ^ 2 * Δ ^ 2)) * Real.exp (-k ^ 2 * s))) := by ring
    rw [hshift, Real.integral_Ioi_rpow_mul_exp_neg_mul H hk2 (sq_nonneg Δ)]
    have hkpow : (k ^ 2) ^ (-H) = k ^ (-2 * H) := by
      rw [← Real.rpow_natCast k 2, ← Real.rpow_mul hk.le]; ring_nf
    rw [hkpow]
  rw [h1, hswap, setIntegral_congr_fun measurableSet_Ioi hinner, houter, smoothedFouVariance_apply]
  have hsin : Real.sin (Real.pi * |H|) = -Real.sin (Real.pi * H) := by
    rw [abs_of_neg hH₀, mul_neg, Real.sin_neg]
  have hG1 : Real.Gamma (1 - H) = |H| * Real.Gamma (-H) := by
    have h := Real.Gamma_add_one (s := -H) (by linarith)
    rw [show -H + 1 = 1 - H by ring] at h; rw [h, abs_of_neg hH₀]
  have h4 : (4 : ℝ) ^ H = (2 : ℝ) ^ (2 * H) := by
    have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_mul (by norm_num)]
  have hbridge := gamma_reflection_duplication_bridge hH₁ hH₀
  dsimp only [C₀]; rw [hsin, hG1, h4]
  calc 2 * D * -Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) / (2 * Real.pi) *
        (|H| * Real.Gamma (-H) * Real.exp (k ^ 2 * Δ ^ 2) *
          (k ^ (-2 * H) * Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2)))
      = (-2 * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) * Real.Gamma (-H) / (2 * Real.pi)) *
          (|H| * D * k ^ (-2 * H) * Real.exp (k ^ 2 * Δ ^ 2) *
            Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2)) := by ring
    _ = ((2 : ℝ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) *
          (|H| * D * k ^ (-2 * H) * Real.exp (k ^ 2 * Δ ^ 2) *
            Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2)) := by rw [hbridge]
    _ = (2 : ℝ) ^ (2 * H) * |H| * D * k ^ (-2 * H) * Real.Gamma (H + 1 / 2) *
          Real.exp (k ^ 2 * Δ ^ 2) * Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2) /
          Real.sqrt Real.pi := by ring

/-- Positive-semidefinite covariance-kernel property (`ProbabilityTheory.IsCovarianceKernel`) of
the stationary Gaussian-smoothed extended fractional Ornstein--Uhlenbeck autocorrelation function
`\tilde{\kappa}^{\mathrm{fOU}}(t_1 - t_2)` for `0 \le D`, `-1 / 2 < H < 0`, `0 < k`, and
`0 < \Delta` (Section 4, Eq. (47), `\label{FTKfOU}`). -/
theorem isCovarianceKernel_smoothedFouAutocorr {D H k Δ : ℝ} (hD : 0 ≤ D) (hH₁ : -1 / 2 < H)
    (hH₀ : H < 0) (hk : 0 < k) (hΔ : 0 < Δ) :
    ProbabilityTheory.IsCovarianceKernel (fun t₁ t₂ ↦ smoothedFouAutocorr D H k Δ (t₁ - t₂)) := by
  rw [ProbabilityTheory.isCovarianceKernel_iff]
  intro I
  have heven : ∀ τ : ℝ, smoothedFouAutocorr D H k Δ (-τ) = smoothedFouAutocorr D H k Δ τ := by
    intro τ; simp [smoothedFouAutocorr_apply, mul_neg, Real.cos_neg]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simp only [Matrix.of_apply, star_trivial]; rw [← neg_sub i.1 j.1, heven]) fun c ↦ ?_
  have hint_S := integrable_smoothedFouSpectralDensity (D := D) hH₁ hH₀ hk hΔ
  have hS_nonneg : ∀ ω : ℝ, 0 ≤ smoothedFouSpectralDensity D H k Δ ω := by
    intro ω; rw [smoothedFouSpectralDensity_apply]
    have hsin : 0 ≤ Real.sin (Real.pi * |H|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [abs_of_neg hH₀]; nlinarith [Real.pi_pos])
    have hgam : 0 ≤ Real.Gamma (2 * H + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
    have hpow : 0 ≤ |ω| ^ (1 - 2 * H) := Real.rpow_nonneg (abs_nonneg ω) _
    positivity
  have hint_cos : ∀ s t : ℝ,
      Integrable (fun ω : ℝ ↦ smoothedFouSpectralDensity D H k Δ ω * Real.cos (ω * (s - t))) := by
    intro s t
    refine hint_S.mono' (hint_S.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS_nonneg ω)]
    exact mul_le_of_le_one_right (hS_nonneg ω) (Real.abs_cos_le_one _)
  have hquad : star c ⬝ᵥ ((Matrix.of fun i j : I ↦
      smoothedFouAutocorr D H k Δ (i.1 - j.1)) *ᵥ c) =
      (1 / (2 * Real.pi)) * ∫ ω : ℝ, smoothedFouSpectralDensity D H k Δ ω *
        ((∑ i : I, c i * Real.cos (ω * i.1)) ^ 2 + (∑ i : I, c i * Real.sin (ω * i.1)) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      smoothedFouAutocorr_apply, Finset.mul_sum]
    have hswap1 :
        ∑ i : I, ∑ j : I, c i * (((1 / (2 * Real.pi)) *
          ∫ ω : ℝ, smoothedFouSpectralDensity D H k Δ ω * Real.cos (ω * (i.1 - j.1))) * c j) =
        (1 / (2 * Real.pi)) * ∫ ω : ℝ, ∑ i : I, ∑ j : I,
          c i * ((smoothedFouSpectralDensity D H k Δ ω * Real.cos (ω * (i.1 - j.1))) * c j) := by
      have hint_term : ∀ i j : I,
          Integrable (fun ω : ℝ ↦ c i * ((smoothedFouSpectralDensity D H k Δ ω *
            Real.cos (ω * (i.1 - j.1))) * c j)) := fun i j ↦
        ((hint_cos i.1 j.1).mul_const (c j)).const_mul (c i)
      rw [integral_finsetSum Finset.univ (fun i _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_term i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul, ← integral_const_mul]
      refine congrArg (fun f : ℝ → ℝ ↦ ∫ ω : ℝ, f ω) (funext fun ω ↦ by ring)
    rw [hswap1]
    refine congrArg _ (congrArg (fun f : ℝ → ℝ ↦ ∫ ω : ℝ, f ω) (funext fun ω ↦ ?_))
    simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, Real.cos_sub]; ring
  rw [hquad]
  exact mul_nonneg (by positivity) (integral_nonneg fun ω ↦
    mul_nonneg (hS_nonneg ω) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-! ### Section 4.4: Limiting Regimes of `smoothedFouVariance` -/

private lemma smoothedFouVariance_eq_smoothedFbmVariance_mul (D H k Δ : ℝ) (hk : 0 < k)
    (hΔ : 0 < Δ) :
    smoothedFouVariance D H k Δ =
      smoothedFbmVariance D H Δ *
        (|H| * Real.exp (k ^ 2 * Δ ^ 2) * (k ^ 2 * Δ ^ 2) ^ (-H) *
          Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2)) := by
  rw [smoothedFouVariance_apply, smoothedFbmVariance_apply]
  have h4 : (4 : ℝ) ^ H = (2 : ℝ) ^ (2 * H) := by
    have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_mul (by norm_num)]
  have h2Δ : (2 * Δ) ^ (2 * H) = (2 : ℝ) ^ (2 * H) * Δ ^ (2 * H) :=
    Real.mul_rpow (by norm_num) hΔ.le
  have hz : (k ^ 2 * Δ ^ 2) ^ (-H) = k ^ (-2 * H) * Δ ^ (-2 * H) := by
    rw [Real.mul_rpow (sq_nonneg k) (sq_nonneg Δ), ← Real.rpow_natCast k 2,
      ← Real.rpow_natCast Δ 2, ← Real.rpow_mul hk.le, ← Real.rpow_mul hΔ.le]; ring_nf
  have hΔ_cancel : Δ ^ (2 * H) * Δ ^ (-2 * H) = 1 := by
    rw [← Real.rpow_add hΔ, show 2 * H + -2 * H = 0 by ring, Real.rpow_zero]
  rw [h4, h2Δ, hz]
  have hring : D * ((2 : ℝ) ^ (2 * H) * Δ ^ (2 * H)) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
      (|H| * Real.exp (k ^ 2 * Δ ^ 2) * (k ^ (-2 * H) * Δ ^ (-2 * H)) *
        Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2)) =
      (2 : ℝ) ^ (2 * H) * |H| * D * k ^ (-2 * H) * Real.Gamma (H + 1 / 2) *
        Real.exp (k ^ 2 * Δ ^ 2) * Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2) *
        (Δ ^ (2 * H) * Δ ^ (-2 * H)) / Real.sqrt Real.pi := by ring
  rw [hring, hΔ_cancel, mul_one]

private lemma tendsto_scaled_upperIncompleteGamma_nhdsGT_zero {H : ℝ} (hH₁ : -1 / 2 < H)
    (hH₀ : H < 0) :
    Tendsto (fun z : ℝ ↦ |H| * Real.exp z * z ^ (-H) * Real.upperIncompleteGamma H z)
      (𝓝[>] 0) (𝓝 1) := by
  have hnegH : 0 < -H := by linarith
  have hH1 : 0 < H + 1 := by linarith
  have hexp : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hrpow : Tendsto (fun z : ℝ ↦ z ^ (-H)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (-H) (Or.inr hnegH.le)).tendsto
    rw [Real.zero_rpow hnegH.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hgam :
      Tendsto (Real.upperIncompleteGamma (H + 1)) (𝓝[>] 0) (𝓝 (Real.Gamma (H + 1))) := by
    have hc := ((Real.continuous_upperIncompleteGamma hH1).continuousAt (x := (0 : ℝ))).tendsto
    rw [Real.upperIncompleteGamma_zero_right hH1] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hrem : Tendsto (fun z : ℝ ↦ Real.exp z * z ^ (-H) * Real.upperIncompleteGamma (H + 1) z)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hexp.mul hrpow).mul hgam
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hrem
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hrec := Real.upperIncompleteGamma_add_one_of_pos_right H hz
  have hzz : z ^ (-H) * z ^ H = 1 := by
    rw [← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero]
  rw [abs_of_neg hH₀]
  calc 1 - Real.exp z * z ^ (-H) * Real.upperIncompleteGamma (H + 1) z
      = 1 - Real.exp z * z ^ (-H) *
          (H * Real.upperIncompleteGamma H z + z ^ H * Real.exp (-z)) := by rw [hrec]
    _ = 1 - (Real.exp z * Real.exp (-z)) * (z ^ (-H) * z ^ H) +
          -H * Real.exp z * z ^ (-H) * Real.upperIncompleteGamma H z := by ring
    _ = -H * Real.exp z * z ^ (-H) * Real.upperIncompleteGamma H z := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, hzz]; ring

private lemma tendsto_mul_sq_nhdsGT_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * c ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc0 : Continuous (fun x : ℝ ↦ x ^ 2 * c ^ 2) := by fun_prop
    simpa using (hc0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (sq_pos_of_pos (mem_Ioi.mp hx)) hc2

/-- Zero-confinement limit `k \to 0^+` recovering the Gaussian-smoothed extended fBm variance
`smoothedFbmVariance D H \Delta` from `smoothedFouVariance D H k \Delta` for `-1 / 2 < H < 0` and
`\Delta > 0` (Section 4, Eq. (45), `\label{vardeltafOU}`). -/
theorem tendsto_smoothedFouVariance_nhdsGT_zero_left {D H Δ : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0)
    (hΔ : 0 < Δ) :
    Tendsto (fun k ↦ smoothedFouVariance D H k Δ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (smoothedFbmVariance D H Δ)) := by
  have hlim := (tendsto_scaled_upperIncompleteGamma_nhdsGT_zero hH₁ hH₀).comp
    (tendsto_mul_sq_nhdsGT_zero Δ hΔ)
  have hmul := hlim.const_mul (smoothedFbmVariance D H Δ)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (smoothedFouVariance_eq_smoothedFbmVariance_mul D H k Δ hk hΔ).symm

/-- Asymptotic insensitivity to the confinement strength `k` in the short-smoothing regime
`0 < k \Delta \ll 1`: `\mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta) / \mathrm{Var}(H, \Delta) \to 1`
as `\Delta \to 0^+` for `D > 0`, `-1 / 2 < H < 0`, and `k > 0`
(Eq. (46), `\label{smallDeltafOU}`). -/
theorem tendsto_smoothedFouVariance_div_smoothedFbmVariance_nhdsGT_zero {D H k : ℝ} (hD : 0 < D)
    (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hk : 0 < k) :
    Tendsto (fun Δ ↦ smoothedFouVariance D H k Δ / smoothedFbmVariance D H Δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hz : Tendsto (fun Δ : ℝ ↦ k ^ 2 * Δ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [mul_comm] using tendsto_mul_sq_nhdsGT_zero k hk
  have hlim := (tendsto_scaled_upperIncompleteGamma_nhdsGT_zero hH₁ hH₀).comp hz
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hpos := (smoothedFbmVariance_pos hD hH₁ hΔ).ne'
  rw [smoothedFouVariance_eq_smoothedFbmVariance_mul D H k Δ hk hΔ, mul_div_cancel_left₀ _ hpos]
  rfl

/-- Ultraviolet divergence `\mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta) \to +\infty` as
`\Delta \to 0^+` for `D > 0`, `-1 / 2 < H < 0`, and `k > 0` (Section 4, line 466). -/
theorem tendsto_smoothedFouVariance_nhdsGT_zero_right {D H k : ℝ} (hD : 0 < D) (hH₁ : -1 / 2 < H)
    (hH₀ : H < 0) (hk : 0 < k) :
    Tendsto (fun Δ ↦ smoothedFouVariance D H k Δ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h2Δ : Tendsto (fun Δ : ℝ ↦ 2 * Δ) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun Δ : ℝ ↦ 2 * Δ) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
      exact mul_pos zero_lt_two (mem_Ioi.mp hΔ)
  have hrpow : Tendsto (fun Δ : ℝ ↦ (2 * Δ) ^ (2 * H)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_nhdsGT_zero_of_neg (by linarith : 2 * H < 0)).comp h2Δ
  have hpre : 0 < D * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi := by
    have hgam : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hfbm : Tendsto (smoothedFbmVariance D H) (𝓝[>] 0) atTop := by
    refine (hrpow.const_mul_atTop hpre).congr fun Δ ↦ ?_
    rw [smoothedFbmVariance_apply]; ring
  have hz : Tendsto (fun Δ : ℝ ↦ k ^ 2 * Δ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [mul_comm] using tendsto_mul_sq_nhdsGT_zero k hk
  have hscale := (tendsto_scaled_upperIncompleteGamma_nhdsGT_zero hH₁ hH₀).comp hz
  refine (hfbm.atTop_mul_pos zero_lt_one hscale).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  exact (smoothedFouVariance_eq_smoothedFbmVariance_mul D H k Δ hk hΔ).symm

private lemma continuousAt_upperIncompleteGamma_left {z : ℝ} (hz : 0 < z) (s₀ : ℝ) :
    ContinuousAt (fun s : ℝ ↦ Real.upperIncompleteGamma s z) s₀ := by
  let c : ℝ := min z 1
  have hc_pos : 0 < c := lt_min hz zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right z 1
  have hc_lez : c ≤ z := min_le_left z 1
  let B : ℝ → ℝ := fun t ↦ (c ^ (s₀ - 2) + 1) * Real.exp (-t) + t ^ s₀ * Real.exp (-t)
  have hdom : IntegrableOn B (Set.Ioi z) :=
    ((Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) hz).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi).const_mul (c ^ (s₀ - 2) + 1) |>.add
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s₀ + 1) hz).congr_fun
        (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi)
  have hcont_sub : ContinuousOn (fun s : ℝ ↦ Real.upperIncompleteGamma s z)
      (Set.Ioo (s₀ - 1) (s₀ + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfn : ((Set.Ioo (s₀ - 1) (s₀ + 1)).domRestrict fun s : ℝ ↦
        Real.upperIncompleteGamma s z) =
        fun s : Set.Ioo (s₀ - 1) (s₀ + 1) ↦ ∫ t in Set.Ioi z, t ^ (s.1 - 1) * Real.exp (-t) :=
      funext fun s ↦ Real.upperIncompleteGamma_eq_integral hz.le
    rw [hfn]
    refine MeasureTheory.continuous_of_dominated
      (μ := volume.restrict (Set.Ioi z))
      (F := fun (s : Set.Ioo (s₀ - 1) (s₀ + 1)) (t : ℝ) ↦ t ^ (s.1 - 1) * Real.exp (-t))
      (bound := B) (fun s ↦ ?_) (fun s ↦ ?_) hdom ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      exact ((Real.continuousAt_rpow_const t (s.1 - 1) (Or.inl (hz.trans ht).ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hz.trans ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)]
      dsimp only [B]
      rcases le_or_gt t 1 with ht1 | ht1
      · have hpow : t ^ (s.1 - 1) ≤ c ^ (s₀ - 2) + 1 := by
          rcases le_or_gt (s.1 - 1) 0 with hexp | hexp
          · exact ((Real.rpow_le_rpow_of_nonpos hc_pos (hc_lez.trans ht.le) hexp).trans
              (Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le1 (by linarith [s.2.1]))).trans
              (le_add_of_nonneg_right zero_le_one)
          · exact (Real.rpow_le_one ht_pos.le ht1 hexp.le).trans
              (le_add_of_nonneg_left (Real.rpow_nonneg hc_pos.le _))
        exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
          (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le))
      · have hpow : t ^ (s.1 - 1) ≤ t ^ s₀ :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [s.2.2])
        exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
          (le_add_of_nonneg_left
            (mul_nonneg (add_nonneg (Real.rpow_nonneg hc_pos.le _) zero_le_one)
              (Real.exp_pos _).le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hz.trans ht
      exact ((Real.continuous_const_rpow ht_pos.ne').comp
        (continuous_subtype_val.sub continuous_const)).mul continuous_const
  exact hcont_sub.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)

/-- Vanishing of `smoothedFouVariance D H k \Delta` in the borderline limit `H \to 0^-` at fixed
`k \Delta > 0` (Section 4, Footnote 1, `\label{footnoteH0}`). -/
theorem tendsto_smoothedFouVariance_nhdsLT_zero {D k Δ : ℝ} (hk : 0 < k) (hΔ : 0 < Δ) :
    Tendsto (fun H ↦ smoothedFouVariance D H k Δ) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
  have hz : 0 < k ^ 2 * Δ ^ 2 := by positivity
  have h4 : Tendsto (fun H : ℝ ↦ (4 : ℝ) ^ H) (𝓝[<] 0) (𝓝 1) := by
    have hc : Continuous (fun H : ℝ ↦ (4 : ℝ) ^ H) := Real.continuous_const_rpow (by norm_num)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have habs : Tendsto (fun H : ℝ ↦ |H|) (𝓝[<] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hkpow : Tendsto (fun H : ℝ ↦ k ^ (-2 * H)) (𝓝[<] 0) (𝓝 1) := by
    have hc : Continuous (fun H : ℝ ↦ k ^ (-2 * H)) :=
      (Real.continuous_const_rpow hk.ne').comp (by fun_prop)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hgam : Tendsto (fun H : ℝ ↦ Real.Gamma (H + 1 / 2)) (𝓝[<] 0) (𝓝 (Real.Gamma (1 / 2))) := by
    have h12 : (0 : ℝ) + 1 / 2 = 1 / 2 := zero_add (1 / 2)
    have hd : Tendsto Real.Gamma (𝓝 ((0 : ℝ) + 1 / 2)) (𝓝 (Real.Gamma (1 / 2))) := by
      rw [h12]
      exact (Real.differentiableAt_Gamma fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.tendsto
    have hadd : Tendsto (fun H : ℝ ↦ H + 1 / 2) (𝓝[<] 0) (𝓝 ((0 : ℝ) + 1 / 2)) :=
      ((continuous_id.add continuous_const).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    exact hd.comp hadd
  have hinc : Tendsto (fun H : ℝ ↦ Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2)) (𝓝[<] 0)
      (𝓝 (Real.upperIncompleteGamma 0 (k ^ 2 * Δ ^ 2))) :=
    (continuousAt_upperIncompleteGamma_left hz 0).tendsto.mono_left nhdsWithin_le_nhds
  have htot := ((((((h4.mul habs).mul_const D).mul hkpow).mul hgam).mul_const
    (Real.exp (k ^ 2 * Δ ^ 2))).mul hinc).div_const (Real.sqrt Real.pi)
  simpa [smoothedFouVariance_apply] using htot

/-- Divergence of `smoothedFouVariance D H k \Delta` at the lower Hurst threshold `H \to (-1 / 2)^+`
for `D > 0`, `k > 0`, and `\Delta > 0` (Section 4, line 474). -/
theorem tendsto_smoothedFouVariance_nhdsGT_neg_half {D k Δ : ℝ} (hD : 0 < D) (hk : 0 < k)
    (hΔ : 0 < Δ) :
    Tendsto (fun H ↦ smoothedFouVariance D H k Δ) (nhdsWithin (-1 / 2) (Set.Ioi (-1 / 2)))
      atTop := by
  have hz : 0 < k ^ 2 * Δ ^ 2 := by positivity
  let z : ℝ := k ^ 2 * Δ ^ 2
  have hshift : Tendsto (fun H : ℝ ↦ H + 1 / 2) (𝓝[>] (-1 / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun H : ℝ ↦ H + 1 / 2) := by fun_prop
      have h0 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
      rw [← h0]
      exact (hc.continuousAt (x := (-1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with H hH
      have hH' : (-1 / 2 : ℝ) < H := hH
      change (0 : ℝ) < H + 1 / 2
      linarith
  have hgam_top : Tendsto (fun H : ℝ ↦ Real.Gamma (H + 1 / 2)) (𝓝[>] (-1 / 2)) atTop := by
    have hnum : Tendsto (fun u : ℝ ↦ Real.Gamma (u + 1)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : (0 : ℝ) + 1 = 1 := zero_add 1
      have hd0 : ContinuousAt Real.Gamma 1 :=
        (Real.differentiableAt_Gamma (s := (1 : ℝ)) fun m ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      have hd : Tendsto Real.Gamma (𝓝 ((0 : ℝ) + 1)) (𝓝 1) := by
        rw [h1]; simpa [Real.Gamma_one] using hd0.tendsto
      have hadd : Tendsto (fun u : ℝ ↦ u + 1) (𝓝[>] 0) (𝓝 ((0 : ℝ) + 1)) :=
        ((continuous_id.add continuous_const).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      exact hd.comp hadd
    have hcomp := (tendsto_inv_nhdsGT_zero.atTop_mul_pos zero_lt_one hnum).comp hshift
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with H hH
    have hH' : (-1 / 2 : ℝ) < H := hH
    have hu : 0 < H + 1 / 2 := by linarith
    have hrec : Real.Gamma (H + 1 / 2 + 1) = (H + 1 / 2) * Real.Gamma (H + 1 / 2) :=
      Real.Gamma_add_one (s := H + 1 / 2) hu.ne'
    dsimp only [Function.comp_apply]
    rw [hrec, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
  let R : ℝ → ℝ := fun H ↦ (4 : ℝ) ^ H * |H| * D * k ^ (-2 * H) * Real.exp z *
    Real.upperIncompleteGamma H z / Real.sqrt Real.pi
  let R₀ : ℝ := (4 : ℝ) ^ (-1 / 2 : ℝ) * |-1 / 2| * D * k ^ (-2 * (-1 / 2 : ℝ)) * Real.exp z *
    Real.upperIncompleteGamma (-1 / 2) z / Real.sqrt Real.pi
  have hR₀ : 0 < R₀ := by
    have h1 : 0 < (4 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < |-1 / 2| := by norm_num
    have h3 : 0 < k ^ (-2 * (-1 / 2 : ℝ)) := Real.rpow_pos_of_pos hk _
    have h4 : 0 < Real.upperIncompleteGamma (-1 / 2) z :=
      Real.upperIncompleteGamma_pos_of_pos_right hz
    have h5 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    dsimp only [R₀]; positivity
  have hR_lim : Tendsto R (𝓝[>] (-1 / 2)) (𝓝 R₀) := by
    have h4 : Tendsto (fun H : ℝ ↦ (4 : ℝ) ^ H) (𝓝[>] (-1 / 2))
        (𝓝 ((4 : ℝ) ^ (-1 / 2 : ℝ))) :=
      ((Real.continuous_const_rpow (by norm_num)).continuousAt
        (x := (-1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have habs : Tendsto (fun H : ℝ ↦ |H|) (𝓝[>] (-1 / 2)) (𝓝 |-1 / 2|) :=
      (continuous_abs.continuousAt (x := (-1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hkpow : Tendsto (fun H : ℝ ↦ k ^ (-2 * H)) (𝓝[>] (-1 / 2))
        (𝓝 (k ^ (-2 * (-1 / 2 : ℝ)))) :=
      (((Real.continuous_const_rpow hk.ne').comp (by fun_prop)).continuousAt
        (x := (-1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hinc : Tendsto (fun H : ℝ ↦ Real.upperIncompleteGamma H z) (𝓝[>] (-1 / 2))
        (𝓝 (Real.upperIncompleteGamma (-1 / 2) z)) :=
      (continuousAt_upperIncompleteGamma_left hz (-1 / 2)).tendsto.mono_left nhdsWithin_le_nhds
    exact ((((((h4.mul habs).mul_const D).mul hkpow).mul_const (Real.exp z)).mul hinc).div_const
      (Real.sqrt Real.pi))
  refine (hgam_top.atTop_mul_pos hR₀ hR_lim).congr fun H ↦ ?_
  dsimp only [R, z]; rw [smoothedFouVariance_apply]; ring

/-! ### Section 5: Four-Regime Variance and Transition Classification -/

/-- Four-regime variance and transition classification for extended processes with `-1 / 2 < H < 0`
and `D > 0` (Section 5 table, `\label{discussion}`, lines 502–512):

1. **`(k = 0, \Delta = 0)` (bare extended fGn and bare extended fBm)**: at zero lag (`\tau \to 0`,
   `\tau \neq 0`), the antipersistent bare extended fGn autocorrelation diverges negatively
   (`c(\tau) \to -\infty`), while the bare extended fBm variance kernel diverges positively
   (`\kappa(\tau) \to +\infty`).
2. **`(k = 0, \Delta > 0)` (smoothed extended fGn and smoothed extended fBm)**: both processes
   have finite strictly positive variance at `\tau = 0` that diverges as `\Delta \to 0^+`.
3. **`(k > 0, \Delta = 0)` (bare extended fOU)**: the bare fOU kernel diverges positively at zero
   lag (`\tau \to 0`, `\tau \neq 0`).
4. **`(k > 0, \Delta > 0)` (smoothed extended fOU)**: the smoothed fOU process has finite
   strictly positive variance at `\tau = 0`, recovers `smoothedFbmVariance D H \Delta` as
   `k \to 0^+`, and diverges as `\Delta \to 0^+` while matching `smoothedFbmVariance D H \Delta`
   asymptotically (`\mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta) / \mathrm{Var}(H, \Delta) \to 1`). -/
theorem four_regime_variance_summary {D H : ℝ} (hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) :
    (Tendsto (bareFgnAutocorr D H) (nhdsWithin 0 {0}ᶜ) atBot ∧
      Tendsto (bareFbmKernel D H) (nhdsWithin 0 {0}ᶜ) atTop) ∧
    ((∀ {Δ : ℝ}, 0 < Δ →
        smoothedFgnAutocorr D H Δ 0 = smoothedFgnVariance D H Δ ∧ 0 < smoothedFgnVariance D H Δ) ∧
      (∀ {Δ : ℝ}, 0 < Δ →
        smoothedFbmAutocorr D H Δ 0 = smoothedFbmVariance D H Δ ∧ 0 < smoothedFbmVariance D H Δ) ∧
      Tendsto (smoothedFgnVariance D H) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Tendsto (smoothedFbmVariance D H) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧
    (∀ {k : ℝ}, 0 < k → Tendsto (bareFouAutocorr D H k) (nhdsWithin 0 {0}ᶜ) atTop) ∧
    ((∀ {k Δ : ℝ}, 0 < k → 0 < Δ →
        smoothedFouAutocorr D H k Δ 0 = smoothedFouVariance D H k Δ ∧
          0 < smoothedFouVariance D H k Δ) ∧
      (∀ {Δ : ℝ}, 0 < Δ →
        Tendsto (fun k ↦ smoothedFouVariance D H k Δ) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (smoothedFbmVariance D H Δ))) ∧
      (∀ {k : ℝ}, 0 < k →
        Tendsto (fun Δ ↦ smoothedFouVariance D H k Δ) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
          Tendsto (fun Δ ↦ smoothedFouVariance D H k Δ / smoothedFbmVariance D H Δ)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))) := by
  have habs : Tendsto (fun τ : ℝ ↦ |τ|) (nhdsWithin 0 {0}ᶜ) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
      (by simp), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact abs_pos.mpr hτ
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam_pos : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4_pos : 0 < (4 : ℝ) ^ H := Real.rpow_pos_of_pos (by norm_num) _
  have habsH : 0 < |H| := abs_pos.mpr hH₀.ne
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · have hprod := mul_pos (mul_pos (mul_pos zero_lt_two hD) (neg_pos.mpr hH₀))
      (by linarith : 0 < 1 - 2 * H)
    have hpre : -2 * D * H * (2 * H - 1) < 0 := by
      have heq : 2 * D * -H * (1 - 2 * H) = -(-2 * D * H * (2 * H - 1)) := by ring
      linarith
    exact (((tendsto_rpow_nhdsGT_zero_of_neg (by linarith : 2 * H - 2 < 0)).comp
      habs).const_mul_atTop_of_neg hpre).congr fun τ ↦ by rw [bareFgnAutocorr_apply]; rfl
  · exact (((tendsto_rpow_nhdsGT_zero_of_neg (by linarith : 2 * H < 0)).comp
      habs).const_mul_atTop hD).congr fun τ ↦ by rw [bareFbmKernel_apply]; rfl
  · intro Δ hΔ
    refine ⟨smoothedFgnAutocorr_zero hH₀.le hΔ, ?_⟩
    rw [smoothedFgnVariance_apply]
    have hΔp : 0 < Δ ^ (2 * H - 2) := Real.rpow_pos_of_pos hΔ _
    positivity
  · intro Δ hΔ
    exact ⟨smoothedFbmAutocorr_zero D H Δ, smoothedFbmVariance_pos hD hH₁ hΔ⟩
  · have hpre : 0 < (4 : ℝ) ^ H * D * |H| * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi := by
      positivity
    exact ((tendsto_rpow_nhdsGT_zero_of_neg (by linarith : 2 * H - 2 < 0)).const_mul_atTop
      hpre).congr fun Δ ↦ by rw [smoothedFgnVariance_apply]; ring
  · have h2Δ : Tendsto (fun Δ : ℝ ↦ 2 * Δ) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun Δ : ℝ ↦ 2 * Δ) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
        exact mul_pos zero_lt_two (mem_Ioi.mp hΔ)
    have hpre : 0 < D * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi := by positivity
    exact (((tendsto_rpow_nhdsGT_zero_of_neg (by linarith : 2 * H < 0)).comp
      h2Δ).const_mul_atTop hpre).congr fun Δ ↦ by
      rw [smoothedFbmVariance_apply]; dsimp only [Function.comp_apply]; ring
  · intro k hk
    exact tendsto_bareFouAutocorr_nhdsNE_zero hD hH₁ hH₀ hk
  · intro k Δ hk hΔ
    refine ⟨smoothedFouAutocorr_zero_eq_smoothedFouVariance hH₁ hH₀ hk hΔ, ?_⟩
    rw [smoothedFouVariance_apply]
    have hkp : 0 < k ^ (-2 * H) := Real.rpow_pos_of_pos hk _
    have hinc : 0 < Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2) :=
      Real.upperIncompleteGamma_pos_of_pos_right (mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos hΔ))
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h4_pos habsH) hD) hkp)
      hgam_pos) (Real.exp_pos _)) hinc) hpi_pos
  · intro Δ hΔ
    exact tendsto_smoothedFouVariance_nhdsGT_zero_left hH₁ hH₀ hΔ
  · intro k hk
    exact ⟨tendsto_smoothedFouVariance_nhdsGT_zero_right hD hH₁ hH₀ hk,
      tendsto_smoothedFouVariance_div_smoothedFbmVariance_nhdsGT_zero hD hH₁ hH₀ hk⟩

end Papers.arxiv_2507_05977
