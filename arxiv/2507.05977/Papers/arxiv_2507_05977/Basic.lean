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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Core Kernels, Spectral Densities, and Prefactor Identities for Negative-Hurst fBm

This module defines the canonical autocorrelation functions, spectral densities, Gaussian
smoothing filter, optimal fluctuation paths/action, and fractional Ornstein--Uhlenbeck kernels
studied by Meerson and Sasorov (`arXiv:2507.05977v1`) for Hurst exponent `-1 / 2 < H < 0`,
and proves their exact algebraic, Gamma-duplication, and Gaussian-filter identities.

## Main declarations

* `standardFbmAutocorr`, `bareFgnAutocorr`, `bareFgnSpectralDensity`, `bareFbmAutocorr`,
  `bareFbmKernel`, `riemannLiouvilleCoeff`: bare extended fGn and fBm kernels (`\label{kappafBm}`,
  `\label{corrless}`, `\label{comegaless}`, `\label{kappa0}`, `\label{aH}`).
* `gaussianFilter`, `bareFbmSpectralDensity`, `smoothedFbmSpectralDensity`, `smoothedFbmAutocorr`,
  `smoothedFbmVariance`: Gaussian-smoothed extended fBm definitions (`\label{filter}`,
  `\label{Komega}`, `\label{kappaDelta1}`, `\label{KDeltaomega}`, `\label{variance}`).
* `smoothedFgnAutocorr`, `smoothedFgnVariance`: smoothed extended fGn definitions
  (`\label{regfGn}`, `\label{varfGn}`).
* `bareOptimalPathOfMultiplier`, `optimalLagrangeMultiplier`, `bareOptimalPath`, `optimalAction`,
  `smoothedOptimalPath`: optimal fluctuation method definitions (`\label{xlambdadirect}`,
  `\label{lambdavsX}`, `\label{xopt}`, `\label{actionm=2}`, `\label{xdeltaopt}`).
* `bareFouAutocorr`, `smoothedFouSpectralDensity`, `smoothedFouAutocorr`, `smoothedFouVariance`:
  extended fractional Ornstein--Uhlenbeck definitions (`\label{kappafOUbare}`,
  `\label{vardeltafOU}`, `\label{FTKfOU}`).
* `gamma_reflection_duplication_bridge`: Gamma reflection and Legendre duplication bridge
  connecting spectral and Kummer prefactors across `-1 / 2 < H < 0`.

## Source correspondence

* `MS_JSTAT_revision2.tex` (`arXiv:2507.05977v1`):
  - Eq. (1) (`\label{kappafBm}`): `standardFbmAutocorr`, `standardFbmAutocorr_eq_fbmCov`.
  - Eqs. (5)–(9) (`\label{corrless}`, `\label{comegaless}`, `\label{kappa0}`, `\label{aH}`):
    `bareFgnAutocorr`, `bareFgnSpectralDensity`, `bareFbmAutocorr`, `bareFbmKernel`,
    `riemannLiouvilleCoeff`.
  - Eqs. (12)–(16) (`\label{filter}`, `\label{Komega}`, `\label{kappaDelta1}`,
    `\label{KDeltaomega}`, `\label{variance}`): `gaussianFilter`, `bareFbmSpectralDensity`,
    `smoothedFbmSpectralDensity`, `smoothedFbmAutocorr`, `smoothedFbmVariance`.
  - Eqs. (23)–(25) (`\label{regfGn}`, `\label{varfGn}`, `\label{Varratio}`):
    `smoothedFgnAutocorr`, `smoothedFgnVariance`, `smoothedFgnVariance_div_smoothedFbmVariance`.
  - Eqs. (33)–(42) (`\label{xlambdadirect}`, `\label{lambdavsX}`, `\label{xopt}`,
    `\label{actionm=2}`, `\label{xdeltaopt}`): `bareOptimalPathOfMultiplier`,
    `optimalLagrangeMultiplier`, `bareOptimalPath`, `optimalAction`, `smoothedOptimalPath`.
  - Eqs. (44)–(47) (`\label{kappafOUbare}`, `\label{vardeltafOU}`, `\label{FTKfOU}`):
    `bareFouAutocorr`, `smoothedFouVariance`, `smoothedFouSpectralDensity`, `smoothedFouAutocorr`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_05977

open Complex MeasureTheory Real
open scoped NNReal

/-! ### Section 1 & 2.1: Standard fBm and Bare Extended fGn / fBm Definitions -/

/-- Autocorrelation function `\kappa(t_1, t_2) = D(|t_1|^{2H} + |t_2|^{2H} - |t_1 - t_2|^{2H})`
of the traditional fractional Brownian motion for `0 < H < 1` (Eq. (1), `\label{kappafBm}`). -/
def standardFbmAutocorr (D H t₁ t₂ : ℝ) : ℝ :=
  D * (|t₁| ^ (2 * H) + |t₂| ^ (2 * H) - |t₁ - t₂| ^ (2 * H))

theorem standardFbmAutocorr_def (D H : ℝ) :
    standardFbmAutocorr D H = fun t₁ t₂ ↦
      D * (|t₁| ^ (2 * H) + |t₂| ^ (2 * H) - |t₁ - t₂| ^ (2 * H)) :=
  rfl

@[simp]
theorem standardFbmAutocorr_apply (D H t₁ t₂ : ℝ) :
    standardFbmAutocorr D H t₁ t₂ =
      D * (|t₁| ^ (2 * H) + |t₂| ^ (2 * H) - |t₁ - t₂| ^ (2 * H)) :=
  rfl

/-- Connection between `standardFbmAutocorr` (where the factor `1/2` is absorbed into `D`) and
canonical `ProbabilityTheory.fbmCov` on `ℝ≥0`. -/
theorem standardFbmAutocorr_eq_fbmCov (D H : ℝ) (t₁ t₂ : ℝ≥0) :
    standardFbmAutocorr D H (t₁ : ℝ) (t₂ : ℝ) = 2 * D * ProbabilityTheory.fbmCov H t₁ t₂ := by
  rw [standardFbmAutocorr_apply, ProbabilityTheory.fbmCov_apply,
    abs_of_nonneg t₁.coe_nonneg, abs_of_nonneg t₂.coe_nonneg, abs_sub_comm]
  ring

/-- Extended fractional Gaussian noise autocorrelation `c(\tau) = -2 D H (2H - 1) |\tau|^{2H - 2}`
for `-1 / 2 < H < 0` and `\tau \neq 0` (Eq. (5), `\label{corrless}`). -/
def bareFgnAutocorr (D H τ : ℝ) : ℝ :=
  -2 * D * H * (2 * H - 1) * |τ| ^ (2 * H - 2)

theorem bareFgnAutocorr_def (D H : ℝ) :
    bareFgnAutocorr D H = fun τ ↦ -2 * D * H * (2 * H - 1) * |τ| ^ (2 * H - 2) :=
  rfl

@[simp]
theorem bareFgnAutocorr_apply (D H τ : ℝ) :
    bareFgnAutocorr D H τ = -2 * D * H * (2 * H - 1) * |τ| ^ (2 * H - 2) :=
  rfl

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t|) (x / |x|) x := by
  rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
  · have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : (fun t : ℝ ↦ |t|) =ᶠ[nhds x] (fun t : ℝ ↦ -t) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hxlt) (fun t ht ↦ abs_of_neg ht)
    rw [abs_of_neg hxlt]
    simpa [div_neg, div_self hxlt.ne] using h1.congr_of_eventuallyEq h2
  · exact (hx rfl).elim
  · have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have h2 : (fun t : ℝ ↦ |t|) =ᶠ[nhds x] (fun t : ℝ ↦ t) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hxgt) (fun t ht ↦ abs_of_pos ht)
    rw [abs_of_pos hxgt]
    simpa [div_self hxgt.ne'] using h1.congr_of_eventuallyEq h2

/-- Away from `\tau = 0`, `bareFgnAutocorr D H \tau` equals `-D \frac{d^2}{d\tau^2} |\tau|^{2H}`. -/
theorem bareFgnAutocorr_eq_neg_deriv_deriv {D H τ : ℝ} (hτ : τ ≠ 0) :
    bareFgnAutocorr D H τ = -D * deriv (deriv (fun t : ℝ ↦ |t| ^ (2 * H))) τ := by
  have hd1 : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ |t| ^ (2 * H)) (2 * H * |x| ^ (2 * H - 1) * (x / |x|)) x := by
    intro x hx
    exact ((hasDerivAt_abs_of_ne_zero hx).rpow_const (Or.inl (abs_ne_zero.mpr hx))).congr_deriv
      (by ring)
  have heq : deriv (fun t : ℝ ↦ |t| ^ (2 * H)) =ᶠ[nhds τ]
      (fun x : ℝ ↦ 2 * H * x * |x| ^ (2 * H - 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hτ] with x hx
    rw [(hd1 x hx).deriv]
    have habs_ne : |x| ≠ 0 := abs_ne_zero.mpr hx
    have hpow : |x| ^ (2 * H - 1) = |x| ^ (2 * H - 2) * |x| := by
      rw [← Real.rpow_add_one habs_ne]
      ring_nf
    rw [hpow]
    field_simp [habs_ne]
  have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * H * x * |x| ^ (2 * H - 2))
      (2 * H * (2 * H - 1) * |τ| ^ (2 * H - 2)) τ := by
    have hpow := (hasDerivAt_abs_of_ne_zero hτ).rpow_const (Or.inl (abs_ne_zero.mpr hτ))
      (p := 2 * H - 2)
    have hmul := ((hasDerivAt_id τ).const_mul (2 * H)).mul hpow
    refine hmul.congr_deriv ?_
    have habs_ne : |τ| ≠ 0 := abs_ne_zero.mpr hτ
    have hpow_sub : |τ| ^ (2 * H - 2 - 1) * |τ| = |τ| ^ (2 * H - 2) := by
      rw [← Real.rpow_add_one habs_ne]
      ring_nf
    calc
      2 * H * 1 * |τ| ^ (2 * H - 2) +
          2 * H * id τ * (τ / |τ| * (2 * H - 2) * |τ| ^ (2 * H - 2 - 1))
        = 2 * H * |τ| ^ (2 * H - 2) +
            2 * H * (2 * H - 2) * (|τ| ^ (2 * H - 2 - 1) * |τ|) * (τ ^ 2 / |τ| ^ 2) := by
            simp only [id_eq]
            field_simp [habs_ne]
      _ = 2 * H * |τ| ^ (2 * H - 2) + 2 * H * (2 * H - 2) * |τ| ^ (2 * H - 2) := by
            rw [hpow_sub, sq_abs, div_self (pow_ne_zero 2 hτ), mul_one]
      _ = 2 * H * (2 * H - 1) * |τ| ^ (2 * H - 2) := by ring
  rw [bareFgnAutocorr_apply, heq.deriv_eq, hd2.deriv]
  ring

/-- For `-1 / 2 < H < 0`, `D > 0`, and `\tau \neq 0`, the extended fractional Gaussian noise
autocorrelation `bareFgnAutocorr D H \tau` is strictly negative (anti-correlated at nonzero lag). -/
theorem bareFgnAutocorr_neg {D H τ : ℝ} (hD : 0 < D) (hH0 : H < 0) (hτ : τ ≠ 0) :
    bareFgnAutocorr D H τ < 0 := by
  rw [bareFgnAutocorr_apply]
  have h1 : 0 < -2 * D * H := by nlinarith
  have h2 : 2 * H - 1 < 0 := by linarith
  have h3 : 0 < |τ| ^ (2 * H - 2) := Real.rpow_pos_of_pos (abs_pos.mpr hτ) _
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3

/-- Spectral density `c_\omega = 2 D |\sin(\pi H)| \Gamma(2H + 1) |\omega|^{1 - 2H}` of the
extended fractional Gaussian noise for `-1 / 2 < H < 0` (Eq. (6), `\label{comegaless}`). -/
def bareFgnSpectralDensity (D H ω : ℝ) : ℝ :=
  2 * D * |Real.sin (Real.pi * H)| * Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H)

theorem bareFgnSpectralDensity_def (D H : ℝ) :
    bareFgnSpectralDensity D H = fun ω ↦
      2 * D * |Real.sin (Real.pi * H)| * Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H) :=
  rfl

@[simp]
theorem bareFgnSpectralDensity_apply (D H ω : ℝ) :
    bareFgnSpectralDensity D H ω =
      2 * D * |Real.sin (Real.pi * H)| * Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H) :=
  rfl

/-- For `-1 / 2 < H < 0`, `|\sin(\pi H)| = -\sin(\pi H) > 0`. -/
theorem abs_sin_pi_mul_eq_neg {H : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0) :
    |Real.sin (Real.pi * H)| = -Real.sin (Real.pi * H) := by
  apply abs_of_neg
  have hneg : Real.sin (Real.pi * H) = -Real.sin (-(Real.pi * H)) := by simp
  rw [hneg, Right.neg_neg_iff]
  apply Real.sin_pos_of_pos_of_lt_pi
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- Positivity of `bareFgnSpectralDensity D H \omega` for `-1 / 2 < H < 0`, `D > 0`, and
`\omega \neq 0`. -/
theorem bareFgnSpectralDensity_pos {D H ω : ℝ} (hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0)
    (hω : ω ≠ 0) :
    0 < bareFgnSpectralDensity D H ω := by
  rw [bareFgnSpectralDensity_apply, abs_sin_pi_mul_eq_neg hH₁ hH₀]
  have hsin : 0 < -Real.sin (Real.pi * H) := by
    rw [← abs_sin_pi_mul_eq_neg hH₁ hH₀]
    exact abs_pos.mpr (by
      have hneg : Real.sin (Real.pi * H) = -Real.sin (-(Real.pi * H)) := by simp
      rw [hneg, neg_ne_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])).ne')
  have hgam : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : 0 < |ω| ^ (1 - 2 * H) := Real.rpow_pos_of_pos (abs_pos.mpr hω) _
  positivity

/-- Bare extended fractional Brownian motion stationary kernel `\kappa(\tau) = D |\tau|^{2H}`
for `-1 / 2 < H < 0` (Eq. (7), `\label{kappa0}`). -/
def bareFbmKernel (D H τ : ℝ) : ℝ :=
  D * |τ| ^ (2 * H)

theorem bareFbmKernel_def (D H : ℝ) :
    bareFbmKernel D H = fun τ ↦ D * |τ| ^ (2 * H) :=
  rfl

@[simp]
theorem bareFbmKernel_apply (D H τ : ℝ) :
    bareFbmKernel D H τ = D * |τ| ^ (2 * H) :=
  rfl

/-- Two-time autocorrelation `\kappa(t_1, t_2) = D |t_1 - t_2|^{2H}` of the bare extended
fractional Brownian motion for `-1 / 2 < H < 0` (Eq. (7), `\label{kappa0}`). -/
def bareFbmAutocorr (D H t₁ t₂ : ℝ) : ℝ :=
  bareFbmKernel D H (t₁ - t₂)

theorem bareFbmAutocorr_def (D H : ℝ) :
    bareFbmAutocorr D H = fun t₁ t₂ ↦ D * |t₁ - t₂| ^ (2 * H) :=
  rfl

@[simp]
theorem bareFbmAutocorr_apply (D H t₁ t₂ : ℝ) :
    bareFbmAutocorr D H t₁ t₂ = D * |t₁ - t₂| ^ (2 * H) :=
  rfl

/-- Stationarity (time-translation invariance) of `bareFbmAutocorr`. -/
theorem bareFbmAutocorr_add_right (D H t₁ t₂ h : ℝ) :
    bareFbmAutocorr D H (t₁ + h) (t₂ + h) = bareFbmAutocorr D H t₁ t₂ := by
  simp [bareFbmAutocorr_apply]

/-- Self-similarity (scale invariance) of `bareFbmAutocorr` with exponent `2H`. -/
theorem bareFbmAutocorr_mul_left (D H c t₁ t₂ : ℝ) :
    bareFbmAutocorr D H (c * t₁) (c * t₂) = |c| ^ (2 * H) * bareFbmAutocorr D H t₁ t₂ := by
  simp only [bareFbmAutocorr_apply, ← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  ring

/-- Long-range positive correlation of `bareFbmAutocorr` for `D > 0` and `t_1 \neq t_2`. -/
theorem bareFbmAutocorr_pos {D H t₁ t₂ : ℝ} (hD : 0 < D) (ht : t₁ ≠ t₂) :
    0 < bareFbmAutocorr D H t₁ t₂ :=
  mul_pos hD (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ht)) _)

/-- Riemann--Liouville fractional integral prefactor `a_H` for the white-noise representation of
the bare extended fBm (Eq. (9), `\label{aH}`). -/
def riemannLiouvilleCoeff (D H : ℝ) : ℝ :=
  Real.pi ^ (1 / 4 : ℝ) * D ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (H + 1 / 2) /
    Real.sqrt (Real.Gamma (-H) * Real.Gamma (H + 1 / 2))

theorem riemannLiouvilleCoeff_def (D H : ℝ) :
    riemannLiouvilleCoeff D H =
      Real.pi ^ (1 / 4 : ℝ) * D ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (H + 1 / 2) /
        Real.sqrt (Real.Gamma (-H) * Real.Gamma (H + 1 / 2)) :=
  rfl

@[simp]
theorem riemannLiouvilleCoeff_apply (D H : ℝ) :
    riemannLiouvilleCoeff D H =
      Real.pi ^ (1 / 4 : ℝ) * D ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (H + 1 / 2) /
        Real.sqrt (Real.Gamma (-H) * Real.Gamma (H + 1 / 2)) :=
  rfl

/-- Exact square of `riemannLiouvilleCoeff D H` for `-1 / 2 < H < 0` and `0 \le D`. -/
theorem riemannLiouvilleCoeff_sq {D H : ℝ} (hD : 0 ≤ D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) :
    (riemannLiouvilleCoeff D H) ^ 2 =
      Real.sqrt Real.pi * D * (2 : ℝ) ^ (2 * H + 1) /
        (Real.Gamma (-H) * Real.Gamma (H + 1 / 2)) := by
  have hgam_pos : 0 < Real.Gamma (-H) * Real.Gamma (H + 1 / 2) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  rw [riemannLiouvilleCoeff_apply, div_pow, Real.sq_sqrt hgam_pos.le, mul_pow, mul_pow]
  have hpi : (Real.pi ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hDsq : (D ^ (1 / 2 : ℝ)) ^ 2 = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
    norm_num
  have h2sq : ((2 : ℝ) ^ (H + 1 / 2)) ^ 2 = (2 : ℝ) ^ (2 * H + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [hpi, hDsq, h2sq]

/-! ### Section 2.2 & 2.3: Gaussian Filter and Smoothed Extended fBm / fGn Definitions -/

/-- Normalized Gaussian temporal filter
`g_\Delta(t) = \exp(-t^2 / (2\Delta^2)) / \sqrt{2\pi\Delta^2}`
with characteristic scale `\Delta > 0` (Eq. (12), `\label{filter}`). -/
def gaussianFilter (Δ t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / (2 * Δ ^ 2)) / Real.sqrt (2 * Real.pi * Δ ^ 2)

theorem gaussianFilter_def (Δ : ℝ) :
    gaussianFilter Δ = fun t ↦ Real.exp (-t ^ 2 / (2 * Δ ^ 2)) / Real.sqrt (2 * Real.pi * Δ ^ 2) :=
  rfl

@[simp]
theorem gaussianFilter_apply (Δ t : ℝ) :
    gaussianFilter Δ t = Real.exp (-t ^ 2 / (2 * Δ ^ 2)) / Real.sqrt (2 * Real.pi * Δ ^ 2) :=
  rfl

theorem gaussianFilter_even (Δ t : ℝ) : gaussianFilter Δ (-t) = gaussianFilter Δ t := by
  simp [gaussianFilter_apply]

theorem gaussianFilter_pos {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) : 0 < gaussianFilter Δ t := by
  rw [gaussianFilter_apply]
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))

/-- Unit normalization `\int_{-\infty}^\infty g_\Delta(t)\,dt = 1` for `\Delta > 0`. -/
theorem integral_gaussianFilter {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ t : ℝ, gaussianFilter Δ t = 1 := by
  have heq : (fun t : ℝ ↦ gaussianFilter Δ t) =
      fun t : ℝ ↦
        (Real.sqrt (2 * Real.pi * Δ ^ 2))⁻¹ * Real.exp (-(1 / (2 * Δ ^ 2)) * t ^ 2) := by
    ext t
    rw [gaussianFilter_apply]
    ring_nf
  rw [heq, integral_const_mul, integral_gaussian (1 / (2 * Δ ^ 2))]
  have hpi : Real.pi / (1 / (2 * Δ ^ 2)) = 2 * Real.pi * Δ ^ 2 := by
    field_simp [hΔ.ne']
  rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Fourier transform of the Gaussian filter:
`\int_{-\infty}^\infty g_\Delta(t) e^{-i\omega t}\,dt = e^{-\Delta^2\omega^2/2}`
for `\Delta > 0`. -/
theorem fourier_gaussianFilter {Δ : ℝ} (hΔ : 0 < Δ) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * (gaussianFilter Δ t : ℂ) =
      Complex.exp (-((Δ : ℂ) ^ 2) * ((ω : ℂ) ^ 2) / 2) := by
  have hb : 0 < ((1 / (2 * (Δ : ℂ) ^ 2)) : ℂ).re := by
    have hreal : ((1 / (2 * (Δ : ℂ) ^ 2)) : ℂ) = ((1 / (2 * Δ ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.ofReal_re]
    positivity
  have hfg := fourierIntegral_gaussian hb (-(ω : ℂ))
  have hint :
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * (gaussianFilter Δ t : ℂ)) =
      fun t : ℝ ↦ ((Real.sqrt (2 * Real.pi * Δ ^ 2) : ℝ) : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (-(ω : ℂ)) * (t : ℂ)) *
          Complex.exp (-(1 / (2 * (Δ : ℂ) ^ 2)) * (t : ℂ) ^ 2)) := by
    ext t
    rw [gaussianFilter_apply, Complex.ofReal_div, Complex.ofReal_exp]
    have hexp : ((-t ^ 2 / (2 * Δ ^ 2) : ℝ) : ℂ) = -(1 / (2 * (Δ : ℂ) ^ 2)) * (t : ℂ) ^ 2 := by
      push_cast; ring
    rw [hexp]
    have harg : Complex.I * (-(ω : ℂ)) * (t : ℂ) = -Complex.I * (ω : ℂ) * (t : ℂ) := by ring
    rw [harg]
    ring
  rw [hint, integral_const_mul, hfg]
  have hpi : ((Real.pi : ℂ) / (1 / (2 * (Δ : ℂ) ^ 2))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi * Δ ^ 2) : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) / (1 / (2 * (Δ : ℂ) ^ 2)) = ((2 * Real.pi * Δ ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [hΔ.ne']
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  rw [hpi, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by positivity)).ne')]
  congr 1
  field_simp [hΔ.ne']
  ring

/-- Spectral density `K(\omega) = -2 D \sin(\pi H) \Gamma(2H + 1) |\omega|^{-2H - 1}` of the bare
extended fBm for `-1 / 2 < H < 0` (Eq. (13), `\label{Komega}`). -/
def bareFbmSpectralDensity (D H ω : ℝ) : ℝ :=
  -2 * D * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) * |ω| ^ (-2 * H - 1)

theorem bareFbmSpectralDensity_def (D H : ℝ) :
    bareFbmSpectralDensity D H = fun ω ↦
      -2 * D * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) * |ω| ^ (-2 * H - 1) :=
  rfl

@[simp]
theorem bareFbmSpectralDensity_apply (D H ω : ℝ) :
    bareFbmSpectralDensity D H ω =
      -2 * D * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) * |ω| ^ (-2 * H - 1) :=
  rfl

/-- Exact spectral relation `c_\omega = \omega^2 K(\omega)` between the bare extended fGn and bare
extended fBm for `-1 / 2 < H < 0` and `\omega \neq 0` (Eq. (6) vs Eq. (13)). -/
theorem bareFgnSpectralDensity_eq_sq_mul_bareFbmSpectralDensity {D H ω : ℝ}
    (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hω : ω ≠ 0) :
    bareFgnSpectralDensity D H ω = ω ^ 2 * bareFbmSpectralDensity D H ω := by
  rw [bareFgnSpectralDensity_apply, bareFbmSpectralDensity_apply, abs_sin_pi_mul_eq_neg hH₁ hH₀]
  have habs_pos : 0 < |ω| := abs_pos.mpr hω
  have hpow : |ω| ^ (1 - 2 * H) = |ω| ^ (2 : ℝ) * |ω| ^ (-2 * H - 1) := by
    rw [← Real.rpow_add habs_pos]
    ring_nf
  have hsq : |ω| ^ (2 : ℝ) = ω ^ 2 := by
    rw [Real.rpow_two, sq_abs]
  rw [hpow, hsq]
  ring

/-- Spectral density `K_\Delta(\omega) = K(\omega) e^{-\Delta^2 \omega^2}` of the Gaussian-smoothed
extended fBm for `-1 / 2 < H < 0` (Eq. (15), `\label{KDeltaomega}`). -/
def smoothedFbmSpectralDensity (D H Δ ω : ℝ) : ℝ :=
  bareFbmSpectralDensity D H ω * Real.exp (-Δ ^ 2 * ω ^ 2)

theorem smoothedFbmSpectralDensity_def (D H Δ : ℝ) :
    smoothedFbmSpectralDensity D H Δ = fun ω ↦
      bareFbmSpectralDensity D H ω * Real.exp (-Δ ^ 2 * ω ^ 2) :=
  rfl

@[simp]
theorem smoothedFbmSpectralDensity_apply (D H Δ ω : ℝ) :
    smoothedFbmSpectralDensity D H Δ ω =
      bareFbmSpectralDensity D H ω * Real.exp (-Δ ^ 2 * ω ^ 2) :=
  rfl

theorem smoothedFbmSpectralDensity_nonneg {D H Δ : ℝ} (hD : 0 ≤ D) (hH₁ : -1 / 2 < H)
    (hH₀ : H ≤ 0) (ω : ℝ) :
    0 ≤ smoothedFbmSpectralDensity D H Δ ω := by
  rw [smoothedFbmSpectralDensity_apply, bareFbmSpectralDensity_apply]
  have hsin : 0 ≤ -Real.sin (Real.pi * H) := by
    have hneg : Real.sin (Real.pi * H) = -Real.sin (-(Real.pi * H)) := by simp
    rw [hneg, neg_neg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hgam : 0 ≤ Real.Gamma (2 * H + 1) :=
    (Real.Gamma_pos_of_pos (by linarith)).le
  have hpow : 0 ≤ |ω| ^ (-2 * H - 1) := Real.rpow_nonneg (abs_nonneg ω) _
  have hpre : 0 ≤ -2 * D * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) := by
    have : -2 * D * Real.sin (Real.pi * H) = 2 * D * (-Real.sin (Real.pi * H)) := by ring
    rw [this]
    positivity
  positivity

/-- Exact Kummer confluent hypergeometric formula for the autocorrelation `\kappa_\Delta(\tau)`
of the Gaussian-smoothed extended fBm for `-1 / 2 < H < 0` (Eq. (14), `\label{kappaDelta1}`). -/
def smoothedFbmAutocorr (D H Δ τ : ℝ) : ℝ :=
  D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
    Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2))

theorem smoothedFbmAutocorr_def (D H Δ : ℝ) :
    smoothedFbmAutocorr D H Δ = fun τ ↦
      D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
        Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) :=
  rfl

@[simp]
theorem smoothedFbmAutocorr_apply (D H Δ τ : ℝ) :
    smoothedFbmAutocorr D H Δ τ =
      D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
        Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) :=
  rfl

theorem smoothedFbmAutocorr_even (D H Δ τ : ℝ) :
    smoothedFbmAutocorr D H Δ (-τ) = smoothedFbmAutocorr D H Δ τ := by
  simp [smoothedFbmAutocorr_apply]

/-- Variance `\mathrm{Var}(H, \Delta) = D (2\Delta)^{2H} \Gamma(H + 1/2) / \sqrt{\pi}`
of the Gaussian-smoothed extended fBm for `-1 / 2 < H < 0` (Eq. (16), `\label{variance}`). -/
def smoothedFbmVariance (D H Δ : ℝ) : ℝ :=
  D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi

theorem smoothedFbmVariance_def (D H : ℝ) :
    smoothedFbmVariance D H = fun Δ ↦
      D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi :=
  rfl

@[simp]
theorem smoothedFbmVariance_apply (D H Δ : ℝ) :
    smoothedFbmVariance D H Δ =
      D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi :=
  rfl

theorem smoothedFbmAutocorr_zero (D H Δ : ℝ) :
    smoothedFbmAutocorr D H Δ 0 = smoothedFbmVariance D H Δ := by
  simp [smoothedFbmAutocorr_apply, smoothedFbmVariance_apply, Real.kummerM_zero_right]

theorem smoothedFbmVariance_pos {D H Δ : ℝ} (hD : 0 < D) (hH₁ : -1 / 2 < H) (hΔ : 0 < Δ) :
    0 < smoothedFbmVariance D H Δ := by
  rw [smoothedFbmVariance_apply]
  have h1 : 0 < (2 * Δ) ^ (2 * H) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Autocorrelation function `c_\Delta(\tau, H, \Delta)` of the Gaussian-smoothed extended fGn
for `-1 / 2 < H < 0` (Eq. (23), `\label{regfGn}`). -/
def smoothedFgnAutocorr (D H Δ τ : ℝ) : ℝ :=
  -(4 : ℝ) ^ H * H * D * Δ ^ (2 * H - 4) * Real.Gamma (H + 1 / 2) *
    ((H - 1) * τ ^ 2 * Real.kummerM (2 - H) (5 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) +
      3 * Δ ^ 2 * Real.kummerM (1 - H) (3 / 2) (-τ ^ 2 / (4 * Δ ^ 2))) /
    (3 * Real.sqrt Real.pi)

theorem smoothedFgnAutocorr_def (D H Δ : ℝ) :
    smoothedFgnAutocorr D H Δ = fun τ ↦
      -(4 : ℝ) ^ H * H * D * Δ ^ (2 * H - 4) * Real.Gamma (H + 1 / 2) *
        ((H - 1) * τ ^ 2 * Real.kummerM (2 - H) (5 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) +
          3 * Δ ^ 2 * Real.kummerM (1 - H) (3 / 2) (-τ ^ 2 / (4 * Δ ^ 2))) /
        (3 * Real.sqrt Real.pi) :=
  rfl

@[simp]
theorem smoothedFgnAutocorr_apply (D H Δ τ : ℝ) :
    smoothedFgnAutocorr D H Δ τ =
      -(4 : ℝ) ^ H * H * D * Δ ^ (2 * H - 4) * Real.Gamma (H + 1 / 2) *
        ((H - 1) * τ ^ 2 * Real.kummerM (2 - H) (5 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) +
          3 * Δ ^ 2 * Real.kummerM (1 - H) (3 / 2) (-τ ^ 2 / (4 * Δ ^ 2))) /
        (3 * Real.sqrt Real.pi) :=
  rfl

/-- Variance
`\mathrm{Var}_\xi(H, \Delta) = 4^H D \Delta^{2H - 2} |H| \Gamma(H + 1/2) / \sqrt{\pi}`
of the Gaussian-smoothed extended fGn for `-1 / 2 < H < 0` (Eq. (24), `\label{varfGn}`). -/
def smoothedFgnVariance (D H Δ : ℝ) : ℝ :=
  (4 : ℝ) ^ H * D * Δ ^ (2 * H - 2) * |H| * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi

theorem smoothedFgnVariance_def (D H : ℝ) :
    smoothedFgnVariance D H = fun Δ ↦
      (4 : ℝ) ^ H * D * Δ ^ (2 * H - 2) * |H| * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi :=
  rfl

@[simp]
theorem smoothedFgnVariance_apply (D H Δ : ℝ) :
    smoothedFgnVariance D H Δ =
      (4 : ℝ) ^ H * D * Δ ^ (2 * H - 2) * |H| * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi :=
  rfl

theorem smoothedFgnAutocorr_zero {D H Δ : ℝ} (hH : H ≤ 0) (hΔ : 0 < Δ) :
    smoothedFgnAutocorr D H Δ 0 = smoothedFgnVariance D H Δ := by
  rw [smoothedFgnAutocorr_apply, smoothedFgnVariance_apply, abs_of_nonpos hH]
  have hzero : -(0 : ℝ) ^ 2 / (4 * Δ ^ 2) = 0 := by norm_num
  rw [hzero]
  simp only [Real.kummerM_zero_right]
  have hpow : Δ ^ (2 * H - 4) * Δ ^ 2 = Δ ^ (2 * H - 2) := by
    rw [← Real.rpow_two Δ, ← Real.rpow_add hΔ]
    ring_nf
  calc
    -(4 : ℝ) ^ H * H * D * Δ ^ (2 * H - 4) * Real.Gamma (H + 1 / 2) *
        ((H - 1) * 0 ^ 2 * 1 + 3 * Δ ^ 2 * 1) / (3 * Real.sqrt Real.pi)
      = (4 : ℝ) ^ H * D * (Δ ^ (2 * H - 4) * Δ ^ 2) * (-H) * Real.Gamma (H + 1 / 2) /
          Real.sqrt Real.pi := by
          field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
          ring
    _ = (4 : ℝ) ^ H * D * Δ ^ (2 * H - 2) * -H * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi := by
          rw [hpow]

/-- Exact variance ratio
`\mathrm{Var}_\xi(H, \Delta) / \mathrm{Var}(H, \Delta) = |H| / \Delta^2`
for `-1 / 2 < H < 0`, `D > 0`, and `\Delta > 0` (Eq. (25), `\label{Varratio}`). -/
theorem smoothedFgnVariance_div_smoothedFbmVariance {D H Δ : ℝ} (hD : 0 < D) (hH₁ : -1 / 2 < H)
    (hΔ : 0 < Δ) :
    smoothedFgnVariance D H Δ / smoothedFbmVariance D H Δ = |H| / Δ ^ 2 := by
  rw [smoothedFgnVariance_apply, smoothedFbmVariance_apply]
  have h4 : (4 : ℝ) ^ H = (2 : ℝ) ^ (2 * H) := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]
  have h2Δ : (2 * Δ) ^ (2 * H) = (2 : ℝ) ^ (2 * H) * Δ ^ (2 * H) :=
    Real.mul_rpow (by norm_num) hΔ.le
  have hΔ_pow : Δ ^ (2 * H - 2) = Δ ^ (2 * H) / Δ ^ 2 := by
    rw [Real.rpow_sub hΔ, Real.rpow_two]
  have h2_ne : (2 : ℝ) ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hΔ_ne : Δ ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [h4, h2Δ, hΔ_pow]
  field_simp [hD.ne', h2_ne, hΔ_ne, hG_ne, hpi_ne, hΔ.ne']
  have hG2 : Real.Gamma ((2 * H + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  exact mul_div_cancel_right₀ |H| hG2

/-! ### Section 3 & 4: Optimal Fluctuation Method and Fractional Ornstein--Uhlenbeck Definitions -/

/-- Optimal path `x_\lambda(t)` of the bare extended fBm expressed in terms of the Lagrange
multiplier `\lambda` (Eq. (33), `\label{xlambdadirect}`). -/
def bareOptimalPathOfMultiplier (D H Δ lam t : ℝ) : ℝ :=
  (2 : ℝ) ^ H * D * lam * Δ ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
    Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2))

theorem bareOptimalPathOfMultiplier_def (D H Δ lam : ℝ) :
    bareOptimalPathOfMultiplier D H Δ lam = fun t ↦
      (2 : ℝ) ^ H * D * lam * Δ ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
        Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) :=
  rfl

@[simp]
theorem bareOptimalPathOfMultiplier_apply (D H Δ lam t : ℝ) :
    bareOptimalPathOfMultiplier D H Δ lam t =
      (2 : ℝ) ^ H * D * lam * Δ ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
        Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) :=
  rfl

/-- Lagrange multiplier `\lambda(X) = \frac{\sqrt{\pi}(2\Delta)^{-2H} X}{D \Gamma(H + 1/2)}`
enforcing `x_\Delta(0) = X` (Eq. (35), `\label{lambdavsX}`). -/
def optimalLagrangeMultiplier (D H Δ X : ℝ) : ℝ :=
  Real.sqrt Real.pi * (2 * Δ) ^ (-2 * H) * X / (D * Real.Gamma (H + 1 / 2))

theorem optimalLagrangeMultiplier_def (D H Δ : ℝ) :
    optimalLagrangeMultiplier D H Δ = fun X ↦
      Real.sqrt Real.pi * (2 * Δ) ^ (-2 * H) * X / (D * Real.Gamma (H + 1 / 2)) :=
  rfl

@[simp]
theorem optimalLagrangeMultiplier_apply (D H Δ X : ℝ) :
    optimalLagrangeMultiplier D H Δ X =
      Real.sqrt Real.pi * (2 * Δ) ^ (-2 * H) * X / (D * Real.Gamma (H + 1 / 2)) :=
  rfl

/-- Optimal path `x(t) = X \cdot 2^{-H} {}_1F_1(-H; 1/2; -t^2 / (2\Delta^2))` of the bare extended
fBm conditioned on `x_\Delta(0) = X` (Eq. (36), `\label{xopt}`). -/
def bareOptimalPath (H Δ X t : ℝ) : ℝ :=
  X * (2 : ℝ) ^ (-H) * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2))

theorem bareOptimalPath_def (H Δ X : ℝ) :
    bareOptimalPath H Δ X = fun t ↦
      X * (2 : ℝ) ^ (-H) * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) :=
  rfl

@[simp]
theorem bareOptimalPath_apply (H Δ X t : ℝ) :
    bareOptimalPath H Δ X t =
      X * (2 : ℝ) ^ (-H) * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) :=
  rfl

/-- Optimal Gaussian action
`S(X, H, \Delta) = \frac{2^{-2H - 1} \sqrt{\pi} \Delta^{-2H} X^2}{D \Gamma(H + 1/2)}`
for the conditioned event `x_\Delta(0) = X` (Eq. (38), `\label{actionm=2}`). -/
def optimalAction (D H Δ X : ℝ) : ℝ :=
  (2 : ℝ) ^ (-2 * H - 1) * Real.sqrt Real.pi * Δ ^ (-2 * H) * X ^ 2 /
    (D * Real.Gamma (H + 1 / 2))

theorem optimalAction_def (D H Δ : ℝ) :
    optimalAction D H Δ = fun X ↦
      (2 : ℝ) ^ (-2 * H - 1) * Real.sqrt Real.pi * Δ ^ (-2 * H) * X ^ 2 /
        (D * Real.Gamma (H + 1 / 2)) :=
  rfl

@[simp]
theorem optimalAction_apply (D H Δ X : ℝ) :
    optimalAction D H Δ X =
      (2 : ℝ) ^ (-2 * H - 1) * Real.sqrt Real.pi * Δ ^ (-2 * H) * X ^ 2 /
        (D * Real.Gamma (H + 1 / 2)) :=
  rfl

/-- Optimal path `x_\Delta(t) = X \cdot {}_1F_1(-H; 1/2; -t^2 / (4\Delta^2))` of the smoothed
extended fBm conditioned on `x_\Delta(0) = X` (Eq. (42), `\label{xdeltaopt}`). -/
def smoothedOptimalPath (H Δ X t : ℝ) : ℝ :=
  X * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (4 * Δ ^ 2))

theorem smoothedOptimalPath_def (H Δ X : ℝ) :
    smoothedOptimalPath H Δ X = fun t ↦
      X * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (4 * Δ ^ 2)) :=
  rfl

@[simp]
theorem smoothedOptimalPath_apply (H Δ X t : ℝ) :
    smoothedOptimalPath H Δ X t =
      X * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (4 * Δ ^ 2)) :=
  rfl

/-- Autocorrelation function `\kappa^{\mathrm{fOU}}(\tau)` of the bare extended fractional
Ornstein--Uhlenbeck process for `-1 / 2 < H < 0`, `k > 0`, and `\tau \neq 0`
(Eq. (44), `\label{kappafOUbare}`). -/
def bareFouAutocorr (D H k τ : ℝ) : ℝ :=
  D * (|τ| ^ (2 * H) * Real.hypergeometric1F2 1 (H + 1 / 2) (H + 1) (k ^ 2 * τ ^ 2 / 4) -
    k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.cosh (k * τ))

theorem bareFouAutocorr_def (D H k : ℝ) :
    bareFouAutocorr D H k = fun τ ↦
      D * (|τ| ^ (2 * H) * Real.hypergeometric1F2 1 (H + 1 / 2) (H + 1) (k ^ 2 * τ ^ 2 / 4) -
        k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.cosh (k * τ)) :=
  rfl

@[simp]
theorem bareFouAutocorr_apply (D H k τ : ℝ) :
    bareFouAutocorr D H k τ =
      D * (|τ| ^ (2 * H) * Real.hypergeometric1F2 1 (H + 1 / 2) (H + 1) (k ^ 2 * τ ^ 2 / 4) -
        k ^ (-2 * H) * Real.Gamma (2 * H + 1) * Real.cosh (k * τ)) :=
  rfl

/-- Spectral density `\tilde{\kappa}_\omega^{\mathrm{fOU}}` of the Gaussian-smoothed extended
fractional Ornstein--Uhlenbeck process for `-1 / 2 < H < 0` (Eq. (47), `\label{FTKfOU}`). -/
def smoothedFouSpectralDensity (D H k Δ ω : ℝ) : ℝ :=
  2 * D * Real.exp (-Δ ^ 2 * ω ^ 2) * Real.sin (Real.pi * |H|) *
    Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H) / (k ^ 2 + ω ^ 2)

theorem smoothedFouSpectralDensity_def (D H k Δ : ℝ) :
    smoothedFouSpectralDensity D H k Δ = fun ω ↦
      2 * D * Real.exp (-Δ ^ 2 * ω ^ 2) * Real.sin (Real.pi * |H|) *
        Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H) / (k ^ 2 + ω ^ 2) :=
  rfl

@[simp]
theorem smoothedFouSpectralDensity_apply (D H k Δ ω : ℝ) :
    smoothedFouSpectralDensity D H k Δ ω =
      2 * D * Real.exp (-Δ ^ 2 * ω ^ 2) * Real.sin (Real.pi * |H|) *
        Real.Gamma (2 * H + 1) * |ω| ^ (1 - 2 * H) / (k ^ 2 + ω ^ 2) :=
  rfl

/-- Autocorrelation function `\tilde{\kappa}^{\mathrm{fOU}}(\tau)` of the Gaussian-smoothed
extended fractional Ornstein--Uhlenbeck process via the inverse Fourier transform
(Section 4, Eq. (47)). -/
def smoothedFouAutocorr (D H k Δ τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ω : ℝ, smoothedFouSpectralDensity D H k Δ ω * Real.cos (ω * τ)

theorem smoothedFouAutocorr_def (D H k Δ : ℝ) :
    smoothedFouAutocorr D H k Δ = fun τ ↦
      (1 / (2 * Real.pi)) * ∫ ω : ℝ, smoothedFouSpectralDensity D H k Δ ω * Real.cos (ω * τ) :=
  rfl

@[simp]
theorem smoothedFouAutocorr_apply (D H k Δ τ : ℝ) :
    smoothedFouAutocorr D H k Δ τ =
      (1 / (2 * Real.pi)) * ∫ ω : ℝ, smoothedFouSpectralDensity D H k Δ ω * Real.cos (ω * τ) :=
  rfl

/-- Variance `\mathrm{Var}^{\mathrm{fOU}}(H, k, \Delta)` of the Gaussian-smoothed extended
fractional Ornstein--Uhlenbeck process in terms of the upper incomplete Gamma function
`\Gamma(H, k^2\Delta^2)` (Eq. (45), `\label{vardeltafOU}`). -/
def smoothedFouVariance (D H k Δ : ℝ) : ℝ :=
  (4 : ℝ) ^ H * |H| * D * k ^ (-2 * H) * Real.Gamma (H + 1 / 2) *
    Real.exp (k ^ 2 * Δ ^ 2) * Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2) / Real.sqrt Real.pi

theorem smoothedFouVariance_def (D H k : ℝ) :
    smoothedFouVariance D H k = fun Δ ↦
      (4 : ℝ) ^ H * |H| * D * k ^ (-2 * H) * Real.Gamma (H + 1 / 2) *
        Real.exp (k ^ 2 * Δ ^ 2) * Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2) /
        Real.sqrt Real.pi :=
  rfl

@[simp]
theorem smoothedFouVariance_apply (D H k Δ : ℝ) :
    smoothedFouVariance D H k Δ =
      (4 : ℝ) ^ H * |H| * D * k ^ (-2 * H) * Real.Gamma (H + 1 / 2) *
        Real.exp (k ^ 2 * Δ ^ 2) * Real.upperIncompleteGamma H (k ^ 2 * Δ ^ 2) /
        Real.sqrt Real.pi :=
  rfl

/-! ### Gamma Reflection and Legendre Duplication Bridge Identities -/

/-- Exact Gamma-reflection and Legendre-duplication identity for `-1 / 2 < H < 0`:
`-2 \sin(\pi H) \Gamma(2H + 1) \Gamma(-H) / (2\pi) = 2^{2H} \Gamma(H + 1/2) / \sqrt{\pi}`. -/
theorem gamma_reflection_duplication_bridge {H : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0) :
    -2 * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) * Real.Gamma (-H) / (2 * Real.pi) =
      (2 : ℝ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi := by
  have hsin_ne : Real.sin (Real.pi * H) ≠ 0 := by
    rw [← abs_ne_zero, abs_sin_pi_mul_eq_neg hH₁ hH₀, neg_ne_zero]
    have hneg : Real.sin (Real.pi * H) = -Real.sin (-(Real.pi * H)) := by simp
    rw [hneg, neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).ne'
  have hrefl : Real.Gamma (H + 1) * Real.Gamma (-H) = Real.pi / Real.sin (Real.pi * (H + 1)) := by
    have := Real.Gamma_mul_Gamma_one_sub (H + 1)
    rwa [show 1 - (H + 1) = -H by ring] at this
  have hsin_shift : Real.sin (Real.pi * (H + 1)) = -Real.sin (Real.pi * H) := by
    rw [mul_add, mul_one, Real.sin_add_pi]
  have hdup : Real.Gamma (H + 1 / 2) * Real.Gamma (H + 1) =
      Real.Gamma (2 * H + 1) * (2 : ℝ) ^ (-(2 * H)) * Real.sqrt Real.pi := by
    have := Real.Gamma_mul_Gamma_add_half (H + 1 / 2)
    have h1 : H + 1 / 2 + 1 / 2 = H + 1 := by ring
    have h2 : 2 * (H + 1 / 2) = 2 * H + 1 := by ring
    have h3 : 1 - (2 * H + 1) = -(2 * H) := by ring
    rwa [h1, h2, h3] at this
  have hGH1_ne : Real.Gamma (H + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2_ne : (2 : ℝ) ^ (-(2 * H)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h2_inv : ((2 : ℝ) ^ (-(2 * H)))⁻¹ = (2 : ℝ) ^ (2 * H) := by
    rw [Real.rpow_neg (by norm_num), inv_inv]
  have hGH_neg : Real.Gamma (-H) = -Real.pi / (Real.sin (Real.pi * H) * Real.Gamma (H + 1)) := by
    rw [hsin_shift] at hrefl
    field_simp [hGH1_ne, hsin_ne] at hrefl ⊢
    linarith
  have hG2H1 : Real.Gamma (2 * H + 1) =
      Real.Gamma (H + 1 / 2) * Real.Gamma (H + 1) * (2 : ℝ) ^ (2 * H) / Real.sqrt Real.pi := by
    rw [← h2_inv]
    field_simp [h2_ne, hsqrt_ne] at hdup ⊢
    linarith
  rw [hGH_neg, hG2H1]
  field_simp [hsin_ne, hGH1_ne, hpi_ne, hsqrt_ne]

end Papers.arxiv_2507_05977

end
