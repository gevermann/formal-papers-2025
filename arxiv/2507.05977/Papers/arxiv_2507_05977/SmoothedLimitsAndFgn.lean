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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling Limits of Smoothed Extended fBm and Smoothed Extended fGn

This module formalizes the scaling and asymptotic regimes in Section 2.2 (`\label{smoothfBm}`,
Eqs. (16)–(21)) together with Section 2.3 (`\label{smoothfGn}`, Eq. (23)) of Meerson and Sasorov
(`arXiv:2507.05977v1`) for Hurst exponent `-1 / 2 < H < 0`:

1. **Filter-scale universality (`rescaledFilter_variance_scaling`)**: for any filter profile `g`
   and scale `\Delta > 0`, rescaling `g_\Delta(u) = \Delta^{-1} g(u / \Delta)` yields
   `\alpha(H) D \Delta^{2H}` (lines 221–222).
2. **Ultraviolet and white-noise limits (`tendsto_smoothedFbmVariance_nhdsGT_zero`,
   `tendsto_half_add_mul_smoothedFbmVariance`, `tendsto_half_add_mul_bareFbmSpectralDensity`)**:
   divergence `\mathrm{Var}(H, \Delta) \to +\infty` as `\Delta \to 0^+` and white-noise boundary
   limits as `H \to (-1 / 2)^+` (lines 215–220).
3. **Large-lag asymptotic (`tendsto_smoothedFbmAutocorr_div_bareFbmKernel_atTop`,
   `tendsto_smoothedFbmAutocorr_div_bareFbmKernel_atBot`)**: `\kappa_\Delta(\tau) / \kappa(\tau)`
   `\to 1` as `|\tau| \to \infty` (Eq. (17), `\label{largetau}`).
4. **Marginal `H \to 0` matching (`tendsto_smoothedFbmAutocorr_nhdsLT_zero`,
   `tendsto_smoothedFbmVariance_nhdsLT_zero`, `tendsto_standardFbmAutocorr_nhdsGT_zero`,
   `standardFouVariance`, `tendsto_standardFouVariance_nhdsGT_zero`)**: continuous matching at
   `H = 0` with both standard fBm and standard fOU (Eqs. (18)–(21), `\label{corrH0}`,
   `\label{varH0}`, `\label{varfOU}`).
5. **Smoothed extended fGn (`neg_deriv_deriv_smoothedFbmAutocorr`,
   `tendsto_smoothedFgnAutocorr_nhdsLT_zero`)**: exact second-derivative relation
   `c_\Delta(\tau, H, \Delta) = -\frac{d^2}{d\tau^2} \kappa_\Delta(\tau)` (Eq. (23),
   `\label{regfGn}`) and pointwise vanishing as `H \to 0^-` (line 285).

## Main declarations

* `rescaledFilter_variance_scaling`: universal `D \Delta^{2H}` filter-scale law.
* `tendsto_smoothedFbmVariance_nhdsGT_zero`, `tendsto_half_add_mul_smoothedFbmVariance`,
  `tendsto_half_add_mul_bareFbmSpectralDensity`: ultraviolet and white-noise limits.
* `tendsto_smoothedFbmAutocorr_div_bareFbmKernel_atTop`,
  `tendsto_smoothedFbmAutocorr_div_bareFbmKernel_atBot`: large-lag equivalence to bare fBm.
* `tendsto_smoothedFbmAutocorr_nhdsLT_zero`, `tendsto_smoothedFbmVariance_nhdsLT_zero`,
  `tendsto_standardFbmAutocorr_nhdsGT_zero`, `standardFouVariance`, `standardFouVariance_def`,
  `standardFouVariance_apply`, `tendsto_standardFouVariance_nhdsGT_zero`: `H = 0` continuity.
* `neg_deriv_deriv_smoothedFbmAutocorr`, `tendsto_smoothedFgnAutocorr_nhdsLT_zero`: smoothed
  extended fGn autocorrelation formula and `H \to 0^-` vanishing.

## Source correspondence

* `MS_JSTAT_revision2.tex` (`arXiv:2507.05977v1`): Section 2.2
  (`\label{smoothfBm}`, Eqs. (16)–(21), lines 211–256) and Section 2.3 (`\label{smoothfGn}`,
  Eq. (23), lines 272–287).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05977

open Complex Filter MeasureTheory Real Topology
open scoped Nat

private lemma tendsto_rpow_nhdsGT_zero_atTop {p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) atTop := by
  have hpos : Tendsto (fun x : ℝ ↦ x ^ (-p)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-p)) 0 :=
        continuousAt_rpow_const 0 (-p) (Or.inr (by linarith))
      have h0 : (0 : ℝ) ^ (-p) = 0 := Real.zero_rpow (by linarith)
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact Real.rpow_pos_of_pos hx _
  refine (tendsto_inv_nhdsGT_zero.comp hpos).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply]
  rw [Real.rpow_neg hx.le, inv_inv]

/-- Filter-scale universality of the smoothed variance: for any filter profile
`g : \mathbb{R} \to \mathbb{R}` and scale `\Delta > 0`, rescaling
`g_\Delta(u) = \Delta^{-1} g(u / \Delta)` yields
`\iint \Delta^{-1} g((t - \tau_1)/\Delta) \Delta^{-1} g((t - \tau_2)/\Delta)`
`\kappa(\tau_1, \tau_2)\,d\tau_1\,d\tau_2 = (\iint g(u_1) g(u_2) |u_1 - u_2|^{2H}\,du_1\,du_2)`
`D \Delta^{2H}` (Section 2.2, lines 221–222). -/
theorem rescaledFilter_variance_scaling (g : ℝ → ℝ) (D H t Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
      (Δ⁻¹ * g ((t - τ₁) / Δ)) * (Δ⁻¹ * g ((t - τ₂) / Δ)) * bareFbmAutocorr D H τ₁ τ₂ =
    (∫ u₁ : ℝ, ∫ u₂ : ℝ, g u₁ * g u₂ * |u₁ - u₂| ^ (2 * H)) * D * Δ ^ (2 * H) := by
  have hshift :
      (∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
        (Δ⁻¹ * g ((t - τ₁) / Δ)) * (Δ⁻¹ * g ((t - τ₂) / Δ)) * bareFbmAutocorr D H τ₁ τ₂) =
      ∫ s₁ : ℝ, ∫ s₂ : ℝ,
        (Δ⁻¹ * g (s₁ / Δ)) * (Δ⁻¹ * g (s₂ / Δ)) * (D * |s₁ - s₂| ^ (2 * H)) := by
    have hshift₁ := integral_sub_left_eq_self
      (fun s₁ : ℝ ↦ ∫ τ₂ : ℝ, (Δ⁻¹ * g (s₁ / Δ)) * (Δ⁻¹ * g ((t - τ₂) / Δ)) *
        bareFbmAutocorr D H (t - s₁) τ₂)
      volume t
    simp only [sub_sub_cancel] at hshift₁
    refine hshift₁.trans (integral_congr_ae (.of_forall fun s₁ ↦ ?_))
    have hinner := integral_sub_left_eq_self
      (fun s₂ : ℝ ↦ (Δ⁻¹ * g (s₁ / Δ)) * (Δ⁻¹ * g (s₂ / Δ)) *
        bareFbmAutocorr D H (t - s₁) (t - s₂))
      volume t
    simp only [sub_sub_cancel] at hinner
    refine hinner.trans (integral_congr_ae (.of_forall fun s₂ ↦ ?_))
    dsimp only
    rw [bareFbmAutocorr_apply,
      show |(t - s₁) - (t - s₂)| = |s₁ - s₂| by rw [← abs_neg, neg_sub]; congr 1; ring]
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'
  have hscale₁ :
      (∫ s₁ : ℝ, ∫ s₂ : ℝ,
        (Δ⁻¹ * g (s₁ / Δ)) * (Δ⁻¹ * g (s₂ / Δ)) * (D * |s₁ - s₂| ^ (2 * H))) =
      ∫ u₁ : ℝ, ∫ s₂ : ℝ,
        g u₁ * (Δ⁻¹ * g (s₂ / Δ)) * (D * |Δ * u₁ - s₂| ^ (2 * H)) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun s₁ : ℝ ↦ ∫ s₂ : ℝ,
        (Δ⁻¹ * g (s₁ / Δ)) * (Δ⁻¹ * g (s₂ / Δ)) * (D * |s₁ - s₂| ^ (2 * H))) Δ
    rw [abs_inv, abs_of_pos hΔ, smul_eq_mul] at hcomp
    have hmul := congrArg (Δ * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hΔ_ne, one_mul] at hmul
    rw [hmul.symm, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u₁ ↦ ?_); dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s₂ ↦ ?_); dsimp only
    rw [mul_div_cancel_left₀ u₁ hΔ_ne]
    calc Δ * ((Δ⁻¹ * g u₁) * (Δ⁻¹ * g (s₂ / Δ)) * (D * |Δ * u₁ - s₂| ^ (2 * H)))
        = (Δ * Δ⁻¹) * (g u₁ * (Δ⁻¹ * g (s₂ / Δ)) * (D * |Δ * u₁ - s₂| ^ (2 * H))) := by ring
      _ = g u₁ * (Δ⁻¹ * g (s₂ / Δ)) * (D * |Δ * u₁ - s₂| ^ (2 * H)) := by
          rw [mul_inv_cancel₀ hΔ_ne, one_mul]
  have hscale₂ :
      (∫ u₁ : ℝ, ∫ s₂ : ℝ,
        g u₁ * (Δ⁻¹ * g (s₂ / Δ)) * (D * |Δ * u₁ - s₂| ^ (2 * H))) =
      ∫ u₁ : ℝ, ∫ u₂ : ℝ,
        g u₁ * g u₂ * (D * |Δ * u₁ - Δ * u₂| ^ (2 * H)) := by
    refine integral_congr_ae (.of_forall fun u₁ ↦ ?_); dsimp only
    have hcomp := Measure.integral_comp_mul_left
      (fun s₂ : ℝ ↦ g u₁ * (Δ⁻¹ * g (s₂ / Δ)) * (D * |Δ * u₁ - s₂| ^ (2 * H))) Δ
    rw [abs_inv, abs_of_pos hΔ, smul_eq_mul] at hcomp
    have hmul := congrArg (Δ * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hΔ_ne, one_mul] at hmul
    rw [hmul.symm, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u₂ ↦ ?_); dsimp only
    rw [mul_div_cancel_left₀ u₂ hΔ_ne]
    calc Δ * (g u₁ * (Δ⁻¹ * g u₂) * (D * |Δ * u₁ - Δ * u₂| ^ (2 * H)))
        = (Δ * Δ⁻¹) * (g u₁ * g u₂ * (D * |Δ * u₁ - Δ * u₂| ^ (2 * H))) := by ring
      _ = g u₁ * g u₂ * (D * |Δ * u₁ - Δ * u₂| ^ (2 * H)) := by
          rw [mul_inv_cancel₀ hΔ_ne, one_mul]
  rw [hshift, hscale₁, hscale₂]
  have hpull_const :
      (fun u₁ : ℝ ↦ ∫ u₂ : ℝ, g u₁ * g u₂ * (D * |Δ * u₁ - Δ * u₂| ^ (2 * H))) =
      fun u₁ : ℝ ↦ (∫ u₂ : ℝ, g u₁ * g u₂ * |u₁ - u₂| ^ (2 * H)) * (D * Δ ^ (2 * H)) := by
    ext u₁; rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun u₂ ↦ ?_); dsimp only
    rw [show |Δ * u₁ - Δ * u₂| = Δ * |u₁ - u₂| by rw [← mul_sub, abs_mul, abs_of_nonneg hΔ.le],
      Real.mul_rpow hΔ.le (abs_nonneg _)]; ring
  rw [hpull_const, integral_mul_const]; ring

/-! ### Limiting Regimes of Smoothed Extended fBm (Section 2.2) -/

/-- Ultraviolet divergence `\mathrm{Var}(H, \Delta) \to +\infty` as `\Delta \to 0^+` for
`D > 0` and `-1 / 2 < H < 0` (Section 2.2, line 215). -/
theorem tendsto_smoothedFbmVariance_nhdsGT_zero {D H : ℝ}
    (hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) :
    Tendsto (smoothedFbmVariance D H) (𝓝[>] 0) atTop := by
  have h2Δ : Tendsto (fun Δ : ℝ ↦ 2 * Δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hmul : Tendsto (fun Δ : ℝ ↦ 2 * Δ) (𝓝[>] 0) (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa only [mul_zero] using hmul
    · filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
      exact mul_pos zero_lt_two hΔ
  have hpow : Tendsto (fun Δ : ℝ ↦ (2 * Δ) ^ (2 * H)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_nhdsGT_zero_atTop (by linarith : 2 * H < 0)).comp h2Δ
  have hpref_pos : 0 < D * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi := by
    have hG : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hfun : smoothedFbmVariance D H =
      fun Δ : ℝ ↦ (D * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) * (2 * Δ) ^ (2 * H) := by
    ext Δ; rw [smoothedFbmVariance_apply]; ring
  rw [hfun]; exact Tendsto.const_mul_atTop hpref_pos hpow

/-- White-noise boundary limit `(H + 1 / 2) \mathrm{Var}(H, \Delta) \to D / (2 \Delta \sqrt{\pi})`
as `H \to (-1 / 2)^+` for `\Delta > 0` (Section 2.2, line 218). -/
theorem tendsto_half_add_mul_smoothedFbmVariance (D : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun H : ℝ ↦ (H + 1 / 2) * smoothedFbmVariance D H Δ)
      (𝓝[>] (-1 / 2)) (𝓝 (D / (2 * Δ * Real.sqrt Real.pi))) := by
  let f : ℝ → ℝ := fun H ↦ D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 3 / 2) / Real.sqrt Real.pi
  have hf_cont : ContinuousAt f (-1 / 2) := by
    have hpow : ContinuousAt (fun H : ℝ ↦ (2 * Δ) ^ (2 * H)) (-1 / 2) :=
      ContinuousAt.rpow continuousAt_const (continuous_const.mul continuous_id).continuousAt
        (Or.inl (by positivity))
    have hgam2 : ContinuousAt Real.Gamma ((-1 / 2 : ℝ) + 3 / 2) :=
      (Real.differentiableAt_Gamma
        (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
    exact ((continuousAt_const.mul hpow).mul
      (hgam2.comp (f := fun H : ℝ ↦ H + 3 / 2)
        (continuousAt_id.add continuousAt_const))).div_const _
  have hf_val : f (-1 / 2) = D / (2 * Δ * Real.sqrt Real.pi) := by
    dsimp only [f]
    rw [show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring, show (-1 / 2 : ℝ) + 3 / 2 = 1 by ring,
      Real.rpow_neg_one, Real.Gamma_one]
    field_simp [hΔ.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [← hf_val]
  refine (hf_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : -1 / 2 < H)
  have hG : Real.Gamma (H + 3 / 2) = (H + 1 / 2) * Real.Gamma (H + 1 / 2) := by
    rw [show H + 3 / 2 = H + 1 / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  dsimp only [f]; rw [smoothedFbmVariance_apply, hG]; ring

/-- White-noise spectral limit `(H + 1 / 2) K(\omega) \to D` as `H \to (-1 / 2)^+` for
`\omega \neq 0` (Section 2.2, line 219). -/
theorem tendsto_half_add_mul_bareFbmSpectralDensity (D : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun H : ℝ ↦ (H + 1 / 2) * bareFbmSpectralDensity D H ω)
      (𝓝[>] (-1 / 2)) (𝓝 D) := by
  let f : ℝ → ℝ := fun H ↦
    -D * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 2) * |ω| ^ (-2 * H - 1)
  have hf_cont : ContinuousAt f (-1 / 2) := by
    have hsin : ContinuousAt (fun H : ℝ ↦ Real.sin (Real.pi * H)) (-1 / 2) :=
      Real.continuous_sin.continuousAt.comp (continuous_const.mul continuous_id).continuousAt
    have hgam2 : ContinuousAt Real.Gamma (2 * (-1 / 2 : ℝ) + 2) :=
      (Real.differentiableAt_Gamma
        (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
    have hpow : ContinuousAt (fun H : ℝ ↦ |ω| ^ (-2 * H - 1)) (-1 / 2) :=
      ContinuousAt.rpow continuousAt_const
        ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
        (Or.inl (abs_ne_zero.mpr hω))
    exact ((continuousAt_const.mul hsin).mul
      (hgam2.comp (f := fun H : ℝ ↦ 2 * H + 2)
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt)).mul hpow
  have hf_val : f (-1 / 2) = D := by
    dsimp only [f]
    have h1 : Real.sin (Real.pi * (-1 / 2)) = -1 := by
      have : Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) := by ring
      rw [this, Real.sin_neg, Real.sin_pi_div_two]
    have h2 : 2 * (-1 / 2 : ℝ) + 2 = 1 := by ring
    have h3 : -2 * (-1 / 2 : ℝ) - 1 = 0 := by ring
    rw [h1, h2, h3, Real.Gamma_one, Real.rpow_zero]; ring
  rw [← hf_val]
  refine (hf_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : -1 / 2 < H)
  have hG : Real.Gamma (2 * H + 2) = (2 * H + 1) * Real.Gamma (2 * H + 1) := by
    rw [show 2 * H + 2 = 2 * H + 1 + 1 by ring, Real.Gamma_add_one (by linarith)]
  dsimp only [f]; rw [bareFbmSpectralDensity_apply, hG]
  simp only [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg,
    Real.sin_pi_div_two, show (2 : ℝ) * (-1 / 2 : ℝ) + 2 = 1 by ring, Real.Gamma_one,
    show -2 * (-1 / 2 : ℝ) - 1 = 0 by ring, Real.rpow_zero]
  ring

/-- Large-lag asymptotic `\kappa_\Delta(\tau) / \kappa(\tau) \to 1` as `\tau \to +\infty` for
`D > 0`, `-1 / 2 < H < 0`, and `\Delta > 0` (Eq. (17), `\label{largetau}`). -/
theorem tendsto_smoothedFbmAutocorr_div_bareFbmKernel_atTop {D H Δ : ℝ}
    (hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) :
    Tendsto (fun τ : ℝ ↦ smoothedFbmAutocorr D H Δ τ / bareFbmKernel D H τ) atTop (𝓝 1) := by
  have hkummer := Real.tendsto_rpow_mul_kummerM_neg (a := -H) (b := 1 / 2)
    (by linarith) (by linarith)
  have hu_tendsto : Tendsto (fun τ : ℝ ↦ τ ^ 2 / (4 * Δ ^ 2)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
  have hcomp := hkummer.comp hu_tendsto
  have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hlim : (Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) *
      (Real.Gamma (1 / 2) / Real.Gamma (1 / 2 - (-H))) = 1 := by
    rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) - (-H) = H + 1 / 2 by ring,
      div_mul_div_comm, mul_comm (Real.Gamma (H + 1 / 2)), div_self (mul_ne_zero hpi_ne hG_ne)]
  rw [← hlim]
  refine (hcomp.const_mul (Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  simp only [Function.comp_apply, smoothedFbmAutocorr_apply, bareFbmKernel_apply]
  rw [abs_of_pos hτ]
  let u : ℝ := τ ^ 2 / (4 * Δ ^ 2)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_half : u ^ (1 / 2 : ℝ) = τ / (2 * Δ) := by
    rw [show u = (τ / (2 * Δ)) ^ 2 by dsimp only [u]; ring,
      ← Real.rpow_natCast (τ / (2 * Δ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hτ_pow : τ ^ (2 * H) = (2 * Δ) ^ (2 * H) * u ^ H := by
    rw [show τ = 2 * Δ * u ^ (1 / 2 : ℝ) by rw [hu_half]; field_simp [hΔ.ne'],
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hu_pos.le _), ← Real.rpow_mul hu_pos.le]
    congr 2; ring
  have hu_neg_mul : u ^ (-H) * u ^ H = 1 := by
    rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
  have h2Δ_ne : (2 * Δ) ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have huH_ne : u ^ H ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  rw [hτ_pow, show -τ ^ 2 / (4 * Δ ^ 2) = -u by dsimp only [u]; ring]
  calc (Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) * (u ^ (-H) * Real.kummerM (-H) (1 / 2) (-u))
      = (Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) *
          ((u ^ (-H) * u ^ H) * Real.kummerM (-H) (1 / 2) (-u)) / u ^ H := by field_simp [huH_ne]
    _ = (Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) * Real.kummerM (-H) (1 / 2) (-u) / u ^ H := by
          rw [hu_neg_mul, one_mul]
    _ = _ := by field_simp [hD.ne', h2Δ_ne, huH_ne, hpi_ne]

/-- Large-lag asymptotic `\kappa_\Delta(\tau) / \kappa(\tau) \to 1` as `\tau \to -\infty` for
`D > 0`, `-1 / 2 < H < 0`, and `\Delta > 0` (Eq. (17), `\label{largetau}`). -/
theorem tendsto_smoothedFbmAutocorr_div_bareFbmKernel_atBot {D H Δ : ℝ}
    (hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) :
    Tendsto (fun τ : ℝ ↦ smoothedFbmAutocorr D H Δ τ / bareFbmKernel D H τ) atBot (𝓝 1) := by
  have heven : (fun τ : ℝ ↦ smoothedFbmAutocorr D H Δ τ / bareFbmKernel D H τ) =
      (fun τ : ℝ ↦ smoothedFbmAutocorr D H Δ τ / bareFbmKernel D H τ) ∘ Neg.neg := by
    ext τ; simp only [Function.comp_apply, smoothedFbmAutocorr_even, bareFbmKernel_apply, abs_neg]
  rw [heven]
  exact (tendsto_smoothedFbmAutocorr_div_bareFbmKernel_atTop hD hH₁ hH₀ hΔ).comp
    tendsto_neg_atBot_atTop

private lemma real_hasSum_kummerM_for_cont {a b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n)
      (Real.kummerM a b x) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have hre := Complex.reCLM.hasSum (Complex.hasSum_kummerM (a : ℂ) hbC (x : ℂ))
  simp only [Complex.reCLM_apply] at hre
  rw [← Real.kummerM_def] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hpoch (c : ℝ) :
      (ascPochhammer ℂ n).eval (c : ℂ) = (((ascPochhammer ℝ n).eval c : ℝ) : ℂ) := by
    induction n with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  rw [hpoch a, hpoch b]; norm_cast

private lemma continuous_kummerM_left (b x : ℝ) (hb : ∀ n : ℕ, b + n ≠ 0) :
    Continuous (fun a : ℝ ↦ Real.kummerM a b x) := by
  rw [continuous_iff_continuousAt]; intro a₀
  let R : ℝ := |a₀| + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let f : ℕ → ℝ → ℝ := fun n a ↦
    (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n
  let u : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval R / (|(ascPochhammer ℝ n).eval b| * (n ! : ℝ)) * |x| ^ n
  have hRnn (n : ℕ) : 0 ≤ (ascPochhammer ℝ n).eval R := by
    induction n with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)
  have hpoch_le (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (-R) R) :
      |(ascPochhammer ℝ n).eval a| ≤ (ascPochhammer ℝ n).eval R := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
      have h1 : |a + (k : ℝ)| ≤ R + (k : ℝ) := by
        calc |a + (k : ℝ)| ≤ |a| + |(k : ℝ)| := abs_add_le a (k : ℝ)
          _ ≤ R + (k : ℝ) := by
              rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; linarith [abs_le.mpr ha]
      exact mul_le_mul ih h1 (abs_nonneg _) (hRnn k)
  have hu_sum : Summable u := by
    have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
    have hC := (Complex.hasSum_kummerM (R : ℂ) hbC ((|x| : ℝ) : ℂ)).summable.norm
    refine hC.congr fun n ↦ ?_
    have hpoch (c : ℝ) :
        (ascPochhammer ℂ n).eval (c : ℂ) = (((ascPochhammer ℝ n).eval c : ℝ) : ℂ) := by
      induction n with
      | zero => simp
      | succ k ih => simp [ascPochhammer_succ_eval, ih]
    rw [hpoch R, hpoch b, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_mul, abs_of_nonneg (hRnn n), Nat.abs_cast, abs_pow, abs_abs]
  have hunif : TendstoUniformlyOn (fun N a ↦ ∑ n ∈ Finset.range N, f n a)
      (fun a ↦ Real.kummerM a b x) atTop (Set.Icc (-R) R) := by
    refine (tendstoUniformlyOn_tsum_nat hu_sum fun n a ha ↦ ?_).congr_right fun a _ ↦
      (real_hasSum_kummerM_for_cont hb x (a := a)).tsum_eq
    dsimp only [f, u]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, Nat.abs_cast, abs_pow]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hpoch_le n ha)
      (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg (n !)))) (pow_nonneg (abs_nonneg x) n)
  have hf_cont (n : ℕ) : ContinuousOn (f n) (Set.Icc (-R) R) :=
    (((Polynomial.continuous _).div_const _).mul_const _).continuousOn
  have hsum_cont : ∀ᶠ N : ℕ in atTop, ContinuousOn (fun a ↦ ∑ n ∈ Finset.range N, f n a)
      (Set.Icc (-R) R) := by
    refine Filter.Eventually.of_forall fun N ↦ ?_
    induction N with
    | zero => simpa using continuousOn_const
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hf_cont k)
  refine (hunif.continuousOn hsum_cont.frequently).continuousAt ?_
  dsimp only [R]
  exact Icc_mem_nhds (by linarith [neg_abs_le a₀]) (by linarith [le_abs_self a₀])

/-- Marginal `H \to 0^-` limit `\kappa_\Delta(\tau) \to D` of the smoothed extended fBm
autocorrelation for `\Delta > 0` and all `\tau \in \mathbb{R}` (Eq. (18), `\label{corrH0}`). -/
theorem tendsto_smoothedFbmAutocorr_nhdsLT_zero (D : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (τ : ℝ) :
    Tendsto (fun H : ℝ ↦ smoothedFbmAutocorr D H Δ τ) (𝓝[<] 0) (𝓝 D) := by
  have hpow : ContinuousAt (fun H : ℝ ↦ (2 * Δ) ^ (2 * H)) 0 :=
    ContinuousAt.rpow continuousAt_const (continuous_const.mul continuous_id).continuousAt
      (Or.inl (by positivity))
  have hgam : ContinuousAt (fun H : ℝ ↦ Real.Gamma (H + 1 / 2)) 0 :=
    ((Real.differentiableAt_Gamma
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt).comp
      (continuousAt_id.add continuousAt_const)
  have hkum : ContinuousAt (fun H : ℝ ↦ Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2))) 0 :=
    (continuous_kummerM_left (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2))
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt.comp
      continuous_neg.continuousAt
  have hcont : ContinuousAt (fun H : ℝ ↦ smoothedFbmAutocorr D H Δ τ) 0 := by
    simp only [smoothedFbmAutocorr_def]
    exact (((continuousAt_const.mul hpow).mul hgam).div_const _).mul hkum
  have hval : smoothedFbmAutocorr D 0 Δ τ = D := by
    rw [smoothedFbmAutocorr_apply]
    simp only [mul_zero, Real.rpow_zero, mul_one, zero_add, neg_zero, Real.kummerM_zero_left]
    rw [Real.Gamma_one_half_eq]; field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hval)

/-- Marginal `H \to 0^-` limit `\mathrm{Var}(H, \Delta) \to D` of the smoothed extended fBm
variance for `\Delta > 0` (Eq. (19), `\label{varH0}`). -/
theorem tendsto_smoothedFbmVariance_nhdsLT_zero (D : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun H : ℝ ↦ smoothedFbmVariance D H Δ) (𝓝[<] 0) (𝓝 D) := by
  simpa [smoothedFbmAutocorr_zero] using tendsto_smoothedFbmAutocorr_nhdsLT_zero D hΔ 0

/-- Continuous matching at `H \to 0^+` of the traditional fBm autocorrelation
`\kappa(t_1, t_2) = D(|t_1|^{2H} + |t_2|^{2H} - |t_1 - t_2|^{2H}) \to D` for distinct nonzero
times `t_1, t_2` (Section 2.2, line 238). -/
theorem tendsto_standardFbmAutocorr_nhdsGT_zero (D : ℝ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₁₂ : t₁ ≠ t₂) :
    Tendsto (fun H : ℝ ↦ standardFbmAutocorr D H t₁ t₂) (𝓝[>] 0) (𝓝 D) := by
  have hp (x : ℝ) (hx : x ≠ 0) : ContinuousAt (fun H : ℝ ↦ |x| ^ (2 * H)) 0 :=
    ContinuousAt.rpow continuousAt_const (continuous_const.mul continuous_id).continuousAt
      (Or.inl (abs_ne_zero.mpr hx))
  have hcont : ContinuousAt (fun H : ℝ ↦ standardFbmAutocorr D H t₁ t₂) 0 := by
    simp only [standardFbmAutocorr_def]
    exact continuousAt_const.mul
      (((hp t₁ ht₁).add (hp t₂ ht₂)).sub (hp (t₁ - t₂) (sub_ne_zero.mpr ht₁₂)))
  have hval : standardFbmAutocorr D 0 t₁ t₂ = D := by simp [standardFbmAutocorr_apply]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hval)

/-- Stationary variance `\mathrm{Var}_{\mathrm{fOU}}(H, k) = D \Gamma(2H + 1) / k^{2H}` of the
traditional fractional Ornstein--Uhlenbeck process for `0 < H < 1` and `k > 0`
(Eq. (21), `\label{varfOU}`). -/
def standardFouVariance (D H k : ℝ) : ℝ := D * Real.Gamma (2 * H + 1) / k ^ (2 * H)

/-- Definitional expansion of `standardFouVariance`. -/
theorem standardFouVariance_def (D H : ℝ) :
    standardFouVariance D H = fun k ↦ D * Real.Gamma (2 * H + 1) / k ^ (2 * H) := by
  ext k; simp only [standardFouVariance]

/-- Pointwise evaluation formula for `standardFouVariance`. -/
@[simp]
theorem standardFouVariance_apply (D H k : ℝ) :
    standardFouVariance D H k = D * Real.Gamma (2 * H + 1) / k ^ (2 * H) := by
  simp only [standardFouVariance]

/-- Marginal `H \to 0^+` limit `\mathrm{Var}_{\mathrm{fOU}}(H, k) \to D` of the traditional
fractional Ornstein--Uhlenbeck variance for `k > 0` (Eq. (21), `\label{varfOU}`). -/
theorem tendsto_standardFouVariance_nhdsGT_zero (D : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun H : ℝ ↦ standardFouVariance D H k) (𝓝[>] 0) (𝓝 D) := by
  have hgam : ContinuousAt (fun H : ℝ ↦ Real.Gamma (2 * H + 1)) 0 :=
    ((Real.differentiableAt_Gamma
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt).comp
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  have hpow : ContinuousAt (fun H : ℝ ↦ k ^ (2 * H)) 0 :=
    ContinuousAt.rpow continuousAt_const (continuous_const.mul continuous_id).continuousAt
      (Or.inl hk.ne')
  have hcont : ContinuousAt (fun H : ℝ ↦ standardFouVariance D H k) 0 := by
    unfold standardFouVariance; exact (continuousAt_const.mul hgam).div hpow (by simp)
  have hval : standardFouVariance D 0 k = D := by simp [standardFouVariance_apply]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hval)

/-! ### Section 2.3: Smoothed Extended Fractional Gaussian Noise -/

/-- Exact second-derivative relation
`c_\Delta(\tau, H, \Delta) = -\frac{d^2}{d\tau^2} \kappa_\Delta(\tau)`
connecting the smoothed extended fGn autocorrelation to the smoothed extended fBm autocorrelation
for `-1 / 2 < H < 0` and `\Delta > 0` (Eq. (23), `\label{regfGn}`). -/
theorem neg_deriv_deriv_smoothedFbmAutocorr {D H Δ : ℝ}
    (_hH₁ : -1 / 2 < H) (_hH₀ : H < 0) (hΔ : 0 < Δ) (τ : ℝ) :
    -deriv (deriv (smoothedFbmAutocorr D H Δ)) τ = smoothedFgnAutocorr D H Δ τ := by
  let C₀ : ℝ := D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi
  let u : ℝ → ℝ := fun t ↦ -t ^ 2 / (4 * Δ ^ 2)
  have hu_deriv (t : ℝ) : HasDerivAt u (-t / (2 * Δ ^ 2)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * t)) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hp.neg
    refine (h1.div_const (4 * Δ ^ 2)).congr_deriv ?_; field_simp [hΔ.ne']; ring
  have hb0 : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb1 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd1 (t : ℝ) : HasDerivAt (smoothedFbmAutocorr D H Δ)
      (C₀ * (H / Δ ^ 2) * (t * Real.kummerM (1 - H) (3 / 2) (u t))) t := by
    have hM := (Real.hasDerivAt_kummerM (-H) hb0 (u t)).comp t (hu_deriv t)
    have hfn : smoothedFbmAutocorr D H Δ = fun x : ℝ ↦ C₀ * Real.kummerM (-H) (1 / 2) (u x) := by
      ext x; rfl
    rw [hfn]; refine (hM.const_mul C₀).congr_deriv ?_
    rw [show (-H) + 1 = 1 - H by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring]
    field_simp [hΔ.ne']
  have hd2 : HasDerivAt (fun t : ℝ ↦ deriv (smoothedFbmAutocorr D H Δ) t)
      (C₀ * H / (3 * Δ ^ 4) * ((H - 1) * τ ^ 2 * Real.kummerM (2 - H) (5 / 2) (u τ) +
        3 * Δ ^ 2 * Real.kummerM (1 - H) (3 / 2) (u τ))) τ := by
    have hfn : (fun t : ℝ ↦ deriv (smoothedFbmAutocorr D H Δ) t) =
        fun t : ℝ ↦ (C₀ * (H / Δ ^ 2)) * (t * Real.kummerM (1 - H) (3 / 2) (u t)) := by
      ext t; exact (hd1 t).deriv
    rw [hfn]; have hM1 := (Real.hasDerivAt_kummerM (1 - H) hb1 (u τ)).comp τ (hu_deriv τ)
    refine ((hasDerivAt_id τ).mul hM1).const_mul (C₀ * (H / Δ ^ 2)) |>.congr_deriv ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [show (1 - H) + 1 = 2 - H by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by ring]
    field_simp [hΔ.ne']; ring
  rw [hd2.deriv, smoothedFgnAutocorr_apply]
  have h2Δ : (2 * Δ) ^ (2 * H) = (4 : ℝ) ^ H * Δ ^ (2 * H) := by
    rw [Real.mul_rpow zero_le_two hΔ.le]; congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two, mul_comm 2 H]
  have hΔ_pow : Δ ^ (2 * H) / Δ ^ 4 = Δ ^ (2 * H - 4) := by
    rw [Real.rpow_sub hΔ, ← Real.rpow_natCast Δ 4]; norm_num
  dsimp only [C₀, u]; rw [h2Δ]
  calc -(D * ((4 : ℝ) ^ H * Δ ^ (2 * H)) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
        H / (3 * Δ ^ 4) * ((H - 1) * τ ^ 2 * Real.kummerM (2 - H) (5 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) +
          3 * Δ ^ 2 * Real.kummerM (1 - H) (3 / 2) (-τ ^ 2 / (4 * Δ ^ 2))))
      = -(4 : ℝ) ^ H * H * D * (Δ ^ (2 * H) / Δ ^ 4) * Real.Gamma (H + 1 / 2) *
          ((H - 1) * τ ^ 2 * Real.kummerM (2 - H) (5 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) +
            3 * Δ ^ 2 * Real.kummerM (1 - H) (3 / 2) (-τ ^ 2 / (4 * Δ ^ 2))) /
          (3 * Real.sqrt Real.pi) := by ring
    _ = _ := by rw [hΔ_pow]

/-- Pointwise vanishing `c_\Delta(\tau, H, \Delta) \to 0` of the smoothed extended fGn
autocorrelation as `H \to 0^-` for `\Delta > 0` and `\tau \in \mathbb{R}`
(Section 2.3, line 285). -/
theorem tendsto_smoothedFgnAutocorr_nhdsLT_zero (D : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (τ : ℝ) :
    Tendsto (fun H : ℝ ↦ smoothedFgnAutocorr D H Δ τ) (𝓝[<] 0) (𝓝 0) := by
  let x : ℝ := -τ ^ 2 / (4 * Δ ^ 2)
  have h4 : ContinuousAt (fun H : ℝ ↦ (4 : ℝ) ^ H) 0 :=
    ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (by norm_num))
  have hΔpow : ContinuousAt (fun H : ℝ ↦ Δ ^ (2 * H - 4)) 0 :=
    ContinuousAt.rpow continuousAt_const
      ((continuous_const.mul continuous_id).sub continuous_const).continuousAt (Or.inl hΔ.ne')
  have hgam : ContinuousAt (fun H : ℝ ↦ Real.Gamma (H + 1 / 2)) 0 :=
    ((Real.differentiableAt_Gamma
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt).comp
      (continuousAt_id.add continuousAt_const)
  have hM2 : ContinuousAt (fun H : ℝ ↦ Real.kummerM (2 - H) (5 / 2) x) 0 :=
    (continuous_kummerM_left (5 / 2) x
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt
  have hM1 : ContinuousAt (fun H : ℝ ↦ Real.kummerM (1 - H) (3 / 2) x) 0 :=
    (continuous_kummerM_left (3 / 2) x
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt
  have hcont : ContinuousAt (fun H : ℝ ↦ smoothedFgnAutocorr D H Δ τ) 0 := by
    simp only [smoothedFgnAutocorr_def]
    refine (((((h4.neg.mul continuousAt_id).mul continuousAt_const).mul hΔpow).mul hgam).mul
      ?_).div_const _
    exact (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).mul hM2).add
      (continuousAt_const.mul hM1)
  have hval : smoothedFgnAutocorr D 0 Δ τ = 0 := by simp [smoothedFgnAutocorr_apply]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hval)

end Papers.arxiv_2507_05977

end
