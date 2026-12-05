module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Beri, John Palastro, Qian Qian, Kyle
   Miller, Brandon Russell, Alexander Thomas, "Photon Phase-Space Dynamics in a Plasma Wakefield
   Accelerator", arXiv:2512.08295 (v1), https://arxiv.org/abs/2512.08295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08295.PhaseSpaceMarginals
public import Papers.arxiv_2512_08295.SelfSimilar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Scaling Laws, Non-Ideal Moment Envelopes, and Simulation Benchmarks

Formalizes Section 5 (, `A_d`-scalings), the Appendix A moment properties
(–), and the Appendix B simulation benchmark parameters of Beri et al., "Photon Phase-Space
Dynamics in a Plasma Wakefield
Accelerator" (`arXiv:2512.08295v1`), bridging the general linearized moments in
`Papers.arxiv_2512_08295.PhaseSpaceMoments`/`PhaseSpaceMarginals` with the self-similar solution
in `Papers.arxiv_2512_08295.SelfSimilar`.

## Main declarations

- `Papers.arxiv_2512_08295.linVarianceXi_matched` / `linVarianceK_matched` /
  `linCovarianceXiK_matched` / `linChirpCoeff_matched` / `linPhotonDensity_matched_eq_pullback` /
  `linPhotonDensity_matched` / `integral_linPhotonDensity_matched_mul`:
  Exact identification of Appendix A moments, chirp, marginals, and phase-space density (and its
  Jacobian pushforward integral) with the self-similar solution at
  `(selfSimilarTau A_d k_{δ0}, selfSimilarChirp A_d k_{δ0})`.
- `tableI_selfSimilar_scaling_laws`: Exact Table I power-law exponents `(k_δ / k_{δ0})^x` for
  peak electric field
  (`x = 3/4`), pulse duration (`x = -1/2`), bandwidth (`x = 1/2`), normalized vector potential
  (`x = -1/4`), total pulse energy (`x = 1`), and spatial chirp (`x = 1`).
- `Papers.arxiv_2512_08295.momentCoeffC1_sq_sub_C2_C3` / `momentCoeffC1_sq_sub_C4_C5` /
  `linVarianceXi_oscillates_about_selfSimilar` / `linVarianceK_oscillates_about_selfSimilar`:
  Exact moment-envelope discriminants `1792 τ^4 A_d^2 k_{δ0}^2`, strict oscillation bounds about the
  self-similar solution, `2π`-periodicity in `√7 θ`, and `Filter.Tendsto` asymptotics as `k_δ → ∞`.
- `Papers.arxiv_2512_08295.transformLimited_of_linCovarianceXiK_eq_zero`: Factorization and
  Heisenberg-limit equality `√⟨Δξ^2⟩ √⟨Δk^2⟩ = 1/2` whenever `⟨Δξ Δk⟩ = 0`.
- `Papers.arxiv_2512_08295.linVarianceXi_zeroChirp_strictAntiOn_Ad` /
  `linVarianceK_zeroChirp_strictMonoOn_Ad`: Exact `1/A_d^2` and `A_d^2 + const` scalings with
  drive-beam areal density `A_d` at fixed frequency shift.
- `Papers.arxiv_2512_08295.suiteB_parameters` / `suiteC_selfSimilar_parameters`: Exact
  verification of Table II parameters for simulation Suites B and C.

## Source correspondence

- `linVarianceXi_matched`–`integral_linPhotonDensity_matched_mul`,
  `tableI_selfSimilar_scaling_laws`:
  Sections 2.2.2, 4, and 5.
- `linVarianceXi_scaled_periodic`–`tendsto_normVectorPotential_atTop`,
  `transformLimited_of_linCovarianceXiK_eq_zero`:
  Sections 2.2.2, 4, 5, and Appendix A (–).
- `linVarianceXi_zeroChirp_Ad_eq`–`linVarianceK_general_Ad_eq`:
  Section 5 (`A_d` scaling and ).
- `linearRegime_iff`, `suiteB_parameters`, `suiteC_selfSimilar_parameters`:
  Section 2.2.2 (`A_d ≪ 1/τ ≪ k_δ`) and Appendix B.
-/

namespace Papers.arxiv_2512_08295

public section

private theorem sqrt7_ne' : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
private theorem sqrt7_sq' : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

private theorem abs_linComb_trig_le (a b x : ℝ) :
    |a * Real.sin x + b * Real.cos x| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : (a * Real.sin x + b * Real.cos x) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (a * Real.cos x - b * Real.sin x)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-! ### Bridge Between Appendix A Moments and Self-Similar Solutions -/

/-- At matched `(τ, b_0)`, `momentCoeffC1` simplifies to `256`. -/
theorem momentCoeffC1_matched {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    momentCoeffC1 Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) = 256 := by
  rw [momentCoeffC1_def]
  exact (selfSimilar_moment_coeffs hAd hk0).1

/-- At matched `(τ, b_0)`, `momentCoeffC2` vanishes identically. -/
theorem momentCoeffC2_matched {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    momentCoeffC2 Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) = 0 := by
  rw [momentCoeffC2_def]
  exact (selfSimilar_moment_coeffs hAd hk0).2.1

/-- At matched `(τ, b_0)`, `momentCoeffC3` vanishes identically. -/
theorem momentCoeffC3_matched {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    momentCoeffC3 Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) = 0 := by
  rw [momentCoeffC3_def]
  exact (selfSimilar_moment_coeffs hAd hk0).2.2.1

/-- At matched `(τ, b_0)`, `momentCoeffC4` vanishes identically. -/
theorem momentCoeffC4_matched {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    momentCoeffC4 Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) = 0 := by
  rw [momentCoeffC4_def]
  exact (selfSimilar_moment_coeffs hAd hk0).2.2.2.1

/-- At matched `(τ, b_0)`, `momentCoeffC5` vanishes identically. -/
theorem momentCoeffC5_matched {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    momentCoeffC5 Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) = 0 := by
  rw [momentCoeffC5_def]
  exact (selfSimilar_moment_coeffs hAd hk0).2.2.2.2

/-- Exact identification of `linVarianceXi` with `selfSimilarVarXi` at matched `(τ, b_0)`. -/
theorem linVarianceXi_matched {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) (kδ : ℝ) :
    linVarianceXi Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) kδ =
      selfSimilarVarXi Ad kδ := by
  rw [linVarianceXi_def, momentCoeffC1_matched hAd hk0, momentCoeffC2_matched hAd hk0,
    momentCoeffC3_matched hAd hk0]
  simp only [zero_mul, add_zero, sub_zero]
  exact (selfSimilar_moment_fractions hAd hk0 kδ).1

/-- Exact identification of `linVarianceK` with `selfSimilarVarK` at matched `(τ, b_0)`. -/
theorem linVarianceK_matched {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) (kδ : ℝ) :
    linVarianceK Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) kδ =
      selfSimilarVarK Ad kδ := by
  rw [linVarianceK_def, momentCoeffC1_matched hAd hk0, momentCoeffC4_matched hAd hk0,
    momentCoeffC5_matched hAd hk0]
  simp only [zero_mul, sub_zero]
  exact (selfSimilar_moment_fractions hAd hk0 kδ).2.1

/-- Exact identification of `linCovarianceXiK` with `selfSimilarCovarXiK = -3 / (2 √7)` at
matched `(τ, b_0)` (constant and strictly negative). -/
theorem linCovarianceXiK_matched {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) (kδ : ℝ) :
    linCovarianceXiK Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) kδ =
      selfSimilarCovarXiK := by
  rw [linCovarianceXiK_def, momentCoeffC1_matched hAd hk0, momentCoeffC2_matched hAd hk0,
    momentCoeffC3_matched hAd hk0, momentCoeffC4_matched hAd hk0, momentCoeffC5_matched hAd hk0]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  exact (selfSimilar_moment_fractions hAd hk0 kδ).2.2

/-- Exact self-similar spatial chirp `b(k_δ) = -(3 / 4) A_d k_δ = selfSimilarChirp A_d k_δ`. -/
theorem linChirpCoeff_matched {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) (hk : kδ ≠ 0) :
    linChirpCoeff Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) kδ =
      selfSimilarChirp Ad kδ := by
  rw [linChirpCoeff_def, linCovarianceXiK_matched hAd hk0, linVarianceXi_matched hAd hk0,
    selfSimilarCovarXiK_def, selfSimilarVarXi_def, selfSimilarChirp_def]
  field_simp [hAd.ne', hk, sqrt7_ne']
  norm_num

/-- Normalized spatial intensity envelope  for the matched self-similar pulse:
`|E(Δξ, k_δ) / E_0|^2 = (k_δ / k_{δ0})^{3/2} exp(-Δξ^2 / (2 selfSimilarVarXi A_d k_δ))`. -/
theorem linPulseEnvelopeNormSq_matched {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) (Δξ : ℝ) :
    linPulseEnvelopeNormSq Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) Δξ kδ =
      (kδ / kδ0) ^ ((3 : ℝ) / 2) * Real.exp (-Δξ ^ 2 / (2 * selfSimilarVarXi Ad kδ)) := by
  rw [linPulseEnvelopeNormSq_def, linVarianceXi_matched hAd hk0, selfSimilarVarXi_def,
    selfSimilarTau_sq hAd hk0]
  have hratio : (16 / (Real.sqrt 7 * (Ad * kδ0)) / 8) / (2 / (Real.sqrt 7 * Ad * kδ)) =
      kδ / kδ0 := by
    field_simp [hAd.ne', hk0.ne', hk.ne', sqrt7_ne']; norm_num
  have hrpow : Real.sqrt (kδ / kδ0) * (kδ / kδ0) = (kδ / kδ0) ^ ((3 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.rpow_add (div_pos hk hk0),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hratio, hrpow]

/-- Normalized spectral intensity  for the matched self-similar pulse:
`|Ê(Δk, k_δ) / E_0|^2 = (1 / (A_d k_{δ0})) (k_δ / k_{δ0})^{1/2} exp(-Δk^2 / (2 selfSimilarVarK))`.
-/
theorem linPulseSpectrumNormSq_matched {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) (Δk : ℝ) :
    linPulseSpectrumNormSq Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) Δk kδ =
      (1 / (Ad * kδ0)) * (kδ / kδ0) ^ ((1 : ℝ) / 2) *
        Real.exp (-Δk ^ 2 / (2 * selfSimilarVarK Ad kδ)) := by
  rw [linPulseSpectrumNormSq_def, linVarianceK_matched hAd hk0, selfSimilarVarK_def,
    selfSimilarTau_sq hAd hk0]
  have hratio : (16 / (Real.sqrt 7 * (Ad * kδ0)) / 8) / (2 * Ad * kδ / Real.sqrt 7) =
      1 / (Ad ^ 2 * kδ0 * kδ) := by
    field_simp [hAd.ne', hk0.ne', hk.ne', sqrt7_ne']
    ring
  have hsqrt : Real.sqrt (1 / (Ad ^ 2 * kδ0 * kδ)) * (kδ / kδ0) =
      (1 / (Ad * kδ0)) * (kδ / kδ0) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have hsplit : 1 / (Ad ^ 2 * kδ0 * kδ) = (1 / (Ad * kδ)) ^ 2 * (kδ / kδ0) := by
      field_simp [hAd.ne', hk0.ne', hk.ne']
    rw [hsplit, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    field_simp [hAd.ne', hk0.ne', hk.ne']
  rw [hratio, hsqrt]

/-- Physical-coordinate pullback identity: `linPhotonDensity` at matched `(τ, b_0)` equals
`selfSimilarDensityPullback` evaluated at `(scaledChi1, scaledChi2)`. -/
theorem linPhotonDensity_matched_eq_pullback (E0 : ℂ) (hbar : ℝ) {Ad kδ0 kδ : ℝ}
    (hAd : 0 < Ad) (hk0 : 0 < kδ0) (hk : 0 < kδ) (Δξ Δk : ℝ) :
    linPhotonDensity E0 hbar Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) Δξ Δk kδ =
      selfSimilarDensityPullback ‖E0‖ (selfSimilarTau Ad kδ0) hbar Ad kδ0
        (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) := by
  have hτpos := selfSimilarTau_pos hAd hk0
  rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd.ne' hk0 hτpos.ne' hk,
    linVarianceXi_matched hAd hk0, linChirpCoeff_matched hAd hk0 hk.ne',
    selfSimilarVarXi_def, selfSimilarChirp_def, selfSimilarDensityPullback_def,
    scaledChi1_def, scaledChi2_def]
  rw [mul_assoc]
  congr 1
  rw [← Real.exp_add]
  congr 1
  have hs1 : Real.sqrt (kδ / kδ0) ^ 2 = kδ / kδ0 := Real.sq_sqrt (div_pos hk hk0).le
  have hs2 : Real.sqrt (kδ0 / kδ) ^ 2 = kδ0 / kδ := Real.sq_sqrt (div_pos hk0 hk).le
  have hs12 : Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ) = 1 := by
    rw [← Real.sqrt_mul (div_pos hk hk0).le, div_mul_div_cancel₀ hk0.ne', div_self hk.ne',
      Real.sqrt_one]
  calc -Δξ ^ 2 / (2 * (2 / (Real.sqrt 7 * Ad * kδ))) +
        -(2 * (2 / (Real.sqrt 7 * Ad * kδ))) * (Δk - -(3 / 4 : ℝ) * Ad * kδ * Δξ) ^ 2
      = -(4 / Real.sqrt 7) * (Ad * kδ * Δξ ^ 2 + (3 / 2 : ℝ) * Δξ * Δk +
          Δk ^ 2 / (Ad * kδ)) := by
        field_simp [hAd.ne', hk.ne', sqrt7_ne']
        ring_nf
        rw [sqrt7_sq']
        ring
    _ = -(4 * kδ0 / (Real.sqrt 7 * Ad)) *
          ((Real.sqrt (kδ / kδ0) ^ 2 * Ad ^ 2 * Δξ ^ 2) +
            (3 / 2 : ℝ) * (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) * (Ad / kδ0) * Δξ * Δk +
            (Real.sqrt (kδ0 / kδ) ^ 2 * Δk ^ 2 / kδ0 ^ 2)) := by
        rw [hs1, hs2, hs12]
        field_simp [hAd.ne', hk0.ne', hk.ne', sqrt7_ne']
    _ = _ := by ring

/-- Exact phase-space density identity: `linPhotonDensity` at matched `(τ, b_0)` equals the
Jacobian factor `A_d / k_{δ0}` times `selfSimilarDensity` evaluated at
`(scaledChi1, scaledChi2)`. -/
theorem linPhotonDensity_matched (E0 : ℂ) (hbar : ℝ) {Ad kδ0 kδ : ℝ}
    (hAd : 0 < Ad) (hk0 : 0 < kδ0) (hk : 0 < kδ) (Δξ Δk : ℝ) :
    linPhotonDensity E0 hbar Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0) Δξ Δk kδ =
      (Ad / kδ0) * selfSimilarDensity ‖E0‖ (selfSimilarTau Ad kδ0) hbar Ad kδ0
        (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) := by
  rw [linPhotonDensity_matched_eq_pullback E0 hbar hAd hk0 hk Δξ Δk,
    selfSimilarDensityPullback_eq_jacobian_mul_density hAd.ne' hk0.ne']

/-- Jacobian pushforward identity connecting `linPhotonDensity` at matched `(τ, b_0)` in
physical `(Δξ, Δk)` coordinates to `selfSimilarDensity` in `(χ_1, χ_2)`
coordinates for any observable `g : ℝ → ℝ → ℝ`. -/
theorem integral_linPhotonDensity_matched_mul (E0 : ℂ) (hbar : ℝ) {Ad kδ0 kδ : ℝ}
    (hAd : 0 < Ad) (hk0 : 0 < kδ0) (hk : 0 < kδ) (g : ℝ → ℝ → ℝ) :
    (∫ Δξ : ℝ, ∫ Δk : ℝ,
        linPhotonDensity E0 hbar Ad kδ0 (selfSimilarTau Ad kδ0) (selfSimilarChirp Ad kδ0)
            Δξ Δk kδ * g (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk)) =
      ∫ χ1 : ℝ, ∫ χ2 : ℝ,
        selfSimilarDensity ‖E0‖ (selfSimilarTau Ad kδ0) hbar Ad kδ0 χ1 χ2 * g χ1 χ2 := by
  simp_rw [linPhotonDensity_matched_eq_pullback E0 hbar hAd hk0 hk]
  exact (integral_selfSimilarDensity_mul_eq_physical hAd hk0 hk ‖E0‖ hbar g).symm

/-! ### Exact Power-Law Scaling Relations -/

/-- Table I pulse duration scaling:
`√⟨Δξ^2⟩(k_δ) / √⟨Δξ^2⟩(k_{δ0}) = (k_δ / k_{δ0})^{-1/2}`. -/
theorem linVarianceXi_matched_scaling {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    Real.sqrt (linVarianceXi Ad kδ0 τ b0 kδ) / Real.sqrt (linVarianceXi Ad kδ0 τ b0 kδ0) =
      (kδ / kδ0) ^ (-(1 / 2 : ℝ)) := by
  intro τ b0
  dsimp only [τ, b0]
  rw [linVarianceXi_matched hAd hk0, linVarianceXi_matched hAd hk0,
    selfSimilarVarXi_def, selfSimilarVarXi_def]
  have hdiv : (2 / (Real.sqrt 7 * Ad * kδ)) / (2 / (Real.sqrt 7 * Ad * kδ0)) = kδ0 / kδ := by
    field_simp [hAd.ne', hk0.ne', hk.ne', sqrt7_ne']
  rw [← Real.sqrt_div (by positivity), hdiv,
    show kδ0 / kδ = (kδ / kδ0)⁻¹ by rw [inv_div], Real.sqrt_eq_rpow,
    ← Real.rpow_neg_one (kδ / kδ0), ← Real.rpow_mul (div_pos hk hk0).le]
  norm_num

/-- Table I bandwidth scaling:
`√⟨Δk^2⟩(k_δ) / √⟨Δk^2⟩(k_{δ0}) = (k_δ / k_{δ0})^{1/2}`. -/
theorem linVarianceK_matched_scaling {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    Real.sqrt (linVarianceK Ad kδ0 τ b0 kδ) / Real.sqrt (linVarianceK Ad kδ0 τ b0 kδ0) =
      (kδ / kδ0) ^ (1 / 2 : ℝ) := by
  intro τ b0
  dsimp only [τ, b0]
  rw [linVarianceK_matched hAd hk0, linVarianceK_matched hAd hk0,
    selfSimilarVarK_def, selfSimilarVarK_def]
  have hdiv : (2 * Ad * kδ / Real.sqrt 7) / (2 * Ad * kδ0 / Real.sqrt 7) = kδ / kδ0 := by
    field_simp [hAd.ne', hk0.ne', sqrt7_ne']
  rw [← Real.sqrt_div (by positivity), hdiv, Real.sqrt_eq_rpow]

/-- Table I peak electric field amplitude scaling:
`√|E(0, k_δ) / E_0|^2 = (k_δ / k_{δ0})^{3/4}`. -/
theorem peakFieldAmplitude_matched_scaling {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    Real.sqrt (linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ) = (kδ / kδ0) ^ (3 / 4 : ℝ) := by
  intro τ b0
  dsimp only [τ, b0]
  rw [linPulseEnvelopeNormSq_matched hAd hk0 hk]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hk hk0).le]
  norm_num

/-- Physical marginal peak-field scaling derived directly from `pulseEnvelopeSq1D`:
`√(|E(ξ_δ, k_δ)|^2) / √(|E(ξ_δ0, k_{δ0})|^2) = (k_δ / k_{δ0})^{3/4}`. -/
theorem pulseEnvelopeSq1D_peak_matched_scaling {E0 : ℂ} (hE0 : E0 ≠ 0) {hbar Ad kδ0 kδ : ℝ}
    (hh : hbar ≠ 0) (hAd : 0 < Ad) (hk0 : 0 < kδ0) (hk : 0 < kδ) (ξδ ξδ0 kδ_c kδ_c0 : ℝ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    let env := fun _ q kc x ↦ pulseEnvelopeSq1D hbar (2 / q)
      (fun y p ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (y - x) (p - kc) q)
    Real.sqrt (env ξδ kδ kδ_c ξδ ξδ) / Real.sqrt (env ξδ0 kδ0 kδ_c0 ξδ0 ξδ0) =
      (kδ / kδ0) ^ (3 / 4 : ℝ) := by
  intro τ b0 env
  have hτpos := selfSimilarTau_pos hAd hk0
  have he1 : env ξδ kδ kδ_c ξδ ξδ = ‖E0‖ ^ 2 * linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ := by
    dsimp only [env]
    simpa [sub_self] using pulseEnvelopeSq1D_linPhotonDensity_eq E0 hh hAd.ne' hk0 hτpos hk
      b0 ξδ kδ_c ξδ
  have he0 : env ξδ0 kδ0 kδ_c0 ξδ0 ξδ0 =
      ‖E0‖ ^ 2 * linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ0 := by
    dsimp only [env]
    simpa [sub_self] using pulseEnvelopeSq1D_linPhotonDensity_eq E0 hh hAd.ne' hk0 hτpos hk0
      b0 ξδ0 kδ_c0 ξδ0
  rw [he1, he0, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _),
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hE0),
    peakFieldAmplitude_matched_scaling hAd hk0 hk,
    peakFieldAmplitude_matched_scaling hAd hk0 hk0,
    div_self hk0.ne', Real.one_rpow, div_one]

/-- Normalized peak spectral intensity scaling:
`|Ê(0, k_δ) / E_0|^2 / |Ê(0, k_{δ0}) / E_0|^2 = (k_δ / k_{δ0})^{1/2}`. -/
theorem peakSpectrumIntensity_matched_scaling {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    linPulseSpectrumNormSq Ad kδ0 τ b0 0 kδ / linPulseSpectrumNormSq Ad kδ0 τ b0 0 kδ0 =
      (kδ / kδ0) ^ (1 / 2 : ℝ) := by
  intro τ b0
  dsimp only [τ, b0]
  rw [linPulseSpectrumNormSq_matched hAd hk0 hk, linPulseSpectrumNormSq_matched hAd hk0 hk0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one, div_self hk0.ne', Real.one_rpow]
  field_simp [hAd.ne', hk0.ne']

/-- Table I normalized vector potential scaling (`a_0 ∝ |E| / k_δ`):
`(|E(0, k_δ) / E_0| / k_δ) / (|E(0, k_{δ0}) / E_0| / k_{δ0}) = (k_δ / k_{δ0})^{-1/4}`. -/
theorem normVectorPotential_matched_scaling {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    (Real.sqrt (linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ) / kδ) /
        (Real.sqrt (linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ0) / kδ0) =
      (kδ / kδ0) ^ (-(1 / 4 : ℝ)) := by
  intro τ b0
  dsimp only [τ, b0]
  rw [peakFieldAmplitude_matched_scaling hAd hk0 hk,
    peakFieldAmplitude_matched_scaling hAd hk0 hk0, div_self hk0.ne', Real.one_rpow, one_div]
  have hs := div_pos hk hk0
  calc (kδ / kδ0) ^ (3 / 4 : ℝ) / kδ / kδ0⁻¹
      = (kδ / kδ0) ^ (3 / 4 : ℝ) * (kδ / kδ0) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, inv_div]; field_simp [hk0.ne', hk.ne']
    _ = (kδ / kδ0) ^ ((3 / 4 : ℝ) + (-1 : ℝ)) := (Real.rpow_add hs _ _).symm
    _ = (kδ / kδ0) ^ (-(1 / 4 : ℝ)) := by norm_num

/-- Table I total pulse energy scaling (valid for ALL `τ ≠ 0` and `b_0`, self-similar or not):
`U(k_δ) / U(k_{δ0}) = (k_δ / k_{δ0})^1`. -/
theorem totalPulseEnergy1D_scaling {E0 : ℂ} (hE0 : E0 ≠ 0) {hbar Ad kδ0 τ kδ : ℝ}
    (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (b0 ξδ ξδ0 : ℝ) :
    totalPulseEnergy1D hbar (fun _ k ↦ k)
        (fun ξ k ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ) /
      totalPulseEnergy1D hbar (fun _ k ↦ k)
        (fun ξ k ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ0) (k - kδ0) kδ0) =
      (kδ / kδ0) ^ (1 : ℝ) := by
  rw [totalPulseEnergy1D_linPhotonDensity E0 hh hAd hk0 hτ hk b0 ξδ,
    totalPulseEnergy1D_linPhotonDensity E0 hh hAd hk0 hτ hk0 b0 ξδ0,
    div_self hk0.ne', mul_one, Real.rpow_one]
  have hc : Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / 4 ≠ 0 := by
    have h1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : ‖E0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hE0)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) hτ) (by norm_num)
  exact mul_div_cancel_left₀ (kδ / kδ0) hc

/-- Table I spatial chirp scaling: `b(k_δ) / b(k_{δ0}) = (k_δ / k_{δ0})^1`. -/
theorem linChirpCoeff_matched_scaling {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : kδ ≠ 0) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    linChirpCoeff Ad kδ0 τ b0 kδ / linChirpCoeff Ad kδ0 τ b0 kδ0 = (kδ / kδ0) ^ (1 : ℝ) := by
  intro τ b0
  dsimp only [τ, b0]
  rw [linChirpCoeff_matched hAd hk0 hk, linChirpCoeff_matched hAd hk0 hk0.ne',
    selfSimilarChirp_def, selfSimilarChirp_def, Real.rpow_one]
  field_simp [hAd.ne', hk0.ne']

/-- Complete Table I scaling summary for the self-similar pulse:
all six physical quantities scale as exact powers `(k_δ / k_{δ0})^x` with exponents
`3/4`, `-1/2`, `1/2`, `-1/4`, `1`, `1`, while total photon number stays invariant. -/
theorem tableI_selfSimilar_scaling_laws {E0 : ℂ} (hE0 : E0 ≠ 0) {hbar Ad kδ0 kδ : ℝ}
    (hh : hbar ≠ 0) (hAd : 0 < Ad) (hk0 : 0 < kδ0) (hk : 0 < kδ) (ξδ ξδ0 : ℝ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    (Real.sqrt (linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ) = (kδ / kδ0) ^ (3 / 4 : ℝ)) ∧
    (Real.sqrt (linVarianceXi Ad kδ0 τ b0 kδ) / Real.sqrt (linVarianceXi Ad kδ0 τ b0 kδ0) =
      (kδ / kδ0) ^ (-(1 / 2 : ℝ))) ∧
    (Real.sqrt (linVarianceK Ad kδ0 τ b0 kδ) / Real.sqrt (linVarianceK Ad kδ0 τ b0 kδ0) =
      (kδ / kδ0) ^ (1 / 2 : ℝ)) ∧
    ((Real.sqrt (linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ) / kδ) /
      (Real.sqrt (linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ0) / kδ0) =
        (kδ / kδ0) ^ (-(1 / 4 : ℝ))) ∧
    (totalPulseEnergy1D hbar (fun _ k ↦ k)
        (fun ξ k ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ) /
      totalPulseEnergy1D hbar (fun _ k ↦ k)
        (fun ξ k ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ0) (k - kδ0) kδ0) =
      (kδ / kδ0) ^ (1 : ℝ)) ∧
    (linChirpCoeff Ad kδ0 τ b0 kδ / linChirpCoeff Ad kδ0 τ b0 kδ0 = (kδ / kδ0) ^ (1 : ℝ)) ∧
    ((∫ Δξ : ℝ, ∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
      ∫ Δξ : ℝ, ∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ0) := by
  intro τ b0
  have hτpos := selfSimilarTau_pos hAd hk0
  refine ⟨peakFieldAmplitude_matched_scaling hAd hk0 hk,
    linVarianceXi_matched_scaling hAd hk0 hk,
    linVarianceK_matched_scaling hAd hk0 hk,
    normVectorPotential_matched_scaling hAd hk0 hk,
    totalPulseEnergy1D_scaling hE0 hh hAd.ne' hk0 hτpos.ne' hk b0 ξδ ξδ0,
    linChirpCoeff_matched_scaling hAd hk0 hk.ne', ?_⟩
  rw [integral_linPhotonDensity E0 hbar hAd.ne' hk0 hτpos.ne' hk b0,
    integral_linPhotonDensity E0 hbar hAd.ne' hk0 hτpos.ne' hk0 b0]

/-! ### General Non-Ideal Moment Periodicity, Discriminants, and Asymptotics -/

private theorem logShift_mul_period {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ) :
    Real.sqrt 7 * logShift kδ0 (kδ * Real.exp (2 * Real.pi / Real.sqrt 7)) =
      Real.sqrt 7 * logShift kδ0 kδ + 2 * Real.pi := by
  rw [logShift_def, logShift_def, mul_div_right_comm,
    Real.log_mul (div_pos hk hk0).ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [sqrt7_ne']

/-- `2π`-periodicity of `(k_δ / k_{δ0}) ⟨Δξ^2⟩` in `√7 θ` (`k_δ ↦ k_δ exp(2π / √7)`). -/
theorem linVarianceXi_scaled_periodic {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (Ad τ b0 : ℝ) :
    let factor := Real.exp (2 * Real.pi / Real.sqrt 7)
    ((kδ * factor) / kδ0) * linVarianceXi Ad kδ0 τ b0 (kδ * factor) =
      (kδ / kδ0) * linVarianceXi Ad kδ0 τ b0 kδ := by
  intro factor
  have hf : 0 < factor := Real.exp_pos _
  rw [linVarianceXi_def, linVarianceXi_def, logShift_mul_period hk0 hk,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
  field_simp [hk0.ne', hk.ne', hf.ne']

/-- `2π`-periodicity of `(k_{δ0} / k_δ) ⟨Δk^2⟩` in `√7 θ`. -/
theorem linVarianceK_scaled_periodic {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (Ad τ b0 : ℝ) :
    let factor := Real.exp (2 * Real.pi / Real.sqrt 7)
    (kδ0 / (kδ * factor)) * linVarianceK Ad kδ0 τ b0 (kδ * factor) =
      (kδ0 / kδ) * linVarianceK Ad kδ0 τ b0 kδ := by
  intro factor
  have hf : 0 < factor := Real.exp_pos _
  rw [linVarianceK_def, linVarianceK_def, logShift_mul_period hk0 hk,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
  field_simp [hk0.ne', hk.ne', hf.ne']

/-- `2π`-periodicity of the phase-space covariance `⟨Δξ Δk⟩` in `√7 θ` (constant amplitude). -/
theorem linCovarianceXiK_periodic {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (Ad τ b0 : ℝ) :
    let factor := Real.exp (2 * Real.pi / Real.sqrt 7)
    linCovarianceXiK Ad kδ0 τ b0 (kδ * factor) = linCovarianceXiK Ad kδ0 τ b0 kδ := by
  intro factor
  rw [linCovarianceXiK_def, linCovarianceXiK_def, logShift_mul_period hk0 hk,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Strict positivity of `momentCoeffC1` for all `τ, b_0` (`C_1 ≥ 128`). -/
theorem momentCoeffC1_pos (Ad kδ0 τ b0 : ℝ) : 0 < momentCoeffC1 Ad kδ0 τ b0 := by
  rw [momentCoeffC1_def]
  have hquad : 0 ≤ 2 * b0 ^ 2 + 3 * Ad * kδ0 * b0 + 2 * Ad ^ 2 * kδ0 ^ 2 := by
    nlinarith [sq_nonneg (2 * b0 + (3 / 2 : ℝ) * (Ad * kδ0)), sq_nonneg (Ad * kδ0)]
  positivity

/-- Exact spatial-moment envelope discriminant:
`C_1^2 - (C_2^2 + C_3^2) = 1792 τ^4 A_d^2 k_{δ0}^2 = (16 √7 τ^2 A_d k_{δ0})^2`. -/
theorem momentCoeffC1_sq_sub_C2_C3 (Ad kδ0 τ b0 : ℝ) :
    momentCoeffC1 Ad kδ0 τ b0 ^ 2 -
        (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2) =
      1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2 := by
  rw [momentCoeffC1_def, momentCoeffC2_def, momentCoeffC3_def]
  ring_nf
  rw [sqrt7_sq']
  ring

/-- Exact spectral-moment envelope discriminant:
`C_1^2 - (C_4^2 + C_5^2) = 1792 τ^4 A_d^2 k_{δ0}^2 = (16 √7 τ^2 A_d k_{δ0})^2`. -/
theorem momentCoeffC1_sq_sub_C4_C5 (Ad kδ0 τ b0 : ℝ) :
    momentCoeffC1 Ad kδ0 τ b0 ^ 2 -
        (momentCoeffC4 Ad kδ0 τ b0 ^ 2 + momentCoeffC5 Ad kδ0 τ b0 ^ 2) =
      1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2 := by
  rw [momentCoeffC1_def, momentCoeffC4_def, momentCoeffC5_def]
  ring_nf
  rw [sqrt7_sq']
  ring

/-- Strict positivity of both oscillatory lower-envelope factors `C_1 - √(C_2^2 + C_3^2) > 0`
and `C_1 - √(C_4^2 + C_5^2) > 0`. -/
theorem momentCoeffC1_sub_amp_pos {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : kδ0 ≠ 0) (hτ : τ ≠ 0)
    (b0 : ℝ) :
    0 < momentCoeffC1 Ad kδ0 τ b0 -
        Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2) ∧
    0 < momentCoeffC1 Ad kδ0 τ b0 -
        Real.sqrt (momentCoeffC4 Ad kδ0 τ b0 ^ 2 + momentCoeffC5 Ad kδ0 τ b0 ^ 2) := by
  have hC1 := momentCoeffC1_pos Ad kδ0 τ b0
  have h1792 : 0 < 1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2 := by positivity
  have h23 : Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2) <
      momentCoeffC1 Ad kδ0 τ b0 := by
    rw [← Real.sqrt_sq hC1.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    linarith [momentCoeffC1_sq_sub_C2_C3 Ad kδ0 τ b0]
  have h45 : Real.sqrt (momentCoeffC4 Ad kδ0 τ b0 ^ 2 + momentCoeffC5 Ad kδ0 τ b0 ^ 2) <
      momentCoeffC1 Ad kδ0 τ b0 := by
    rw [← Real.sqrt_sq hC1.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    linarith [momentCoeffC1_sq_sub_C4_C5 Ad kδ0 τ b0]
  exact ⟨sub_pos.mpr h23, sub_pos.mpr h45⟩

/-- Sharp two-sided `(k_{δ0} / k_δ)` envelope bounds for `linVarianceXi` for all `τ, b_0`. -/
theorem linVarianceXi_bounds {Ad kδ0 τ kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) (hk : 0 < kδ) :
    let C1 := momentCoeffC1 Ad kδ0 τ b0
    let R := Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2)
    let D := 56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2
    ((C1 - R) / D) * (kδ0 / kδ) ≤ linVarianceXi Ad kδ0 τ b0 kδ ∧
    linVarianceXi Ad kδ0 τ b0 kδ ≤ ((C1 + R) / D) * (kδ0 / kδ) := by
  intro C1 R D
  have hD : 0 < D := by positivity
  have hkratio : 0 < kδ0 / kδ := div_pos hk0 hk
  have htrig :
      |momentCoeffC2 Ad kδ0 τ b0 * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) +
        (-momentCoeffC3 Ad kδ0 τ b0) * Real.cos (Real.sqrt 7 * logShift kδ0 kδ)| ≤ R := by
    simpa [R, neg_sq] using
      abs_linComb_trig_le (momentCoeffC2 Ad kδ0 τ b0) (-momentCoeffC3 Ad kδ0 τ b0)
        (Real.sqrt 7 * logShift kδ0 kδ)
  obtain ⟨hlo, hhi⟩ := abs_le.mp htrig
  rw [linVarianceXi_def]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hD.le) hkratio.le
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hD.le) hkratio.le

/-- Sharp two-sided `(k_δ / k_{δ0})` envelope bounds for `linVarianceK` for all `τ, b_0`. -/
theorem linVarianceK_bounds {kδ0 τ kδ : ℝ} (hk0 : 0 < kδ0) (hτ : τ ≠ 0)
    (Ad b0 : ℝ) (hk : 0 < kδ) :
    let C1 := momentCoeffC1 Ad kδ0 τ b0
    let R := Real.sqrt (momentCoeffC4 Ad kδ0 τ b0 ^ 2 + momentCoeffC5 Ad kδ0 τ b0 ^ 2)
    let D := 56 * τ ^ 2
    ((C1 - R) / D) * (kδ / kδ0) ≤ linVarianceK Ad kδ0 τ b0 kδ ∧
    linVarianceK Ad kδ0 τ b0 kδ ≤ ((C1 + R) / D) * (kδ / kδ0) := by
  intro C1 R D
  have hD : 0 < D := by positivity
  have hkratio : 0 < kδ / kδ0 := div_pos hk hk0
  have htrig :
      |(-momentCoeffC4 Ad kδ0 τ b0) * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) +
        (-momentCoeffC5 Ad kδ0 τ b0) * Real.cos (Real.sqrt 7 * logShift kδ0 kδ)| ≤ R := by
    simpa [R, neg_sq] using
      abs_linComb_trig_le (-momentCoeffC4 Ad kδ0 τ b0) (-momentCoeffC5 Ad kδ0 τ b0)
        (Real.sqrt 7 * logShift kδ0 kδ)
  obtain ⟨hlo, hhi⟩ := abs_le.mp htrig
  rw [linVarianceK_def]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hD.le) hkratio.le
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hD.le) hkratio.le

/-- Fixed-amplitude uniform bound on the phase-space covariance `|⟨Δξ Δk⟩|` for all `k_δ`. -/
theorem linCovarianceXiK_bounds {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0)
    (b0 kδ : ℝ) :
    let C1 := momentCoeffC1 Ad kδ0 τ b0
    let A := (2 / 3 : ℝ) * (momentCoeffC2 Ad kδ0 τ b0 - momentCoeffC4 Ad kδ0 τ b0)
    let B := (2 / 3 : ℝ) * (momentCoeffC3 Ad kδ0 τ b0 + momentCoeffC5 Ad kδ0 τ b0)
    |linCovarianceXiK Ad kδ0 τ b0 kδ| ≤
      ((3 / 4 : ℝ) * C1 + Real.sqrt (A ^ 2 + B ^ 2)) / (56 * |Ad| * kδ0 * τ ^ 2) := by
  intro C1 A B
  have htrig := abs_linComb_trig_le (-A) B (Real.sqrt 7 * logShift kδ0 kδ)
  have hR : Real.sqrt ((-A) ^ 2 + B ^ 2) = Real.sqrt (A ^ 2 + B ^ 2) := by rw [neg_sq]
  rw [hR] at htrig
  have hden : |56 * Ad * kδ0 * τ ^ 2| = 56 * |Ad| * kδ0 * τ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 56),
      abs_of_pos hk0, abs_of_nonneg (sq_nonneg τ)]
  rw [linCovarianceXiK_def, abs_div, hden]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsplit : -(3 / 4 : ℝ) * C1 - A * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) +
      B * Real.cos (Real.sqrt 7 * logShift kδ0 kδ) =
      -(3 / 4 : ℝ) * C1 +
        ((-A) * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) +
          B * Real.cos (Real.sqrt 7 * logShift kδ0 kδ)) := by ring
  have hnum : |-(3 / 4 : ℝ) * C1 - A * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) +
      B * Real.cos (Real.sqrt 7 * logShift kδ0 kδ)| ≤
      |-(3 / 4 : ℝ) * C1| + |(-A) * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) +
        B * Real.cos (Real.sqrt 7 * logShift kδ0 kδ)| := by
    rw [hsplit]
    exact abs_add_le _ _
  have hC1 : |-(3 / 4 : ℝ) * C1| = (3 / 4 : ℝ) * C1 := by
    rw [show -(3 / 4 : ℝ) * C1 = -((3 / 4 : ℝ) * C1) by ring, abs_neg,
      abs_of_pos (mul_pos (by norm_num) (momentCoeffC1_pos Ad kδ0 τ b0))]
  rw [hC1] at hnum
  dsimp only [C1, A, B] at hnum ⊢
  linarith

/-- Non-ideal spatial variance oscillates strictly about the self-similar curve
`selfSimilarVarXi A_d k_δ`: the lower and upper envelopes satisfy
`v_min * v_max = (selfSimilarVarXi A_d k_δ)^2` and `v_min ≤ selfSimilarVarXi A_d k_δ ≤ v_max`,
with equality if and only if `(τ, b_0)` equals `(selfSimilarTau, selfSimilarChirp)`. -/
theorem linVarianceXi_oscillates_about_selfSimilar {Ad kδ0 τ kδ : ℝ} (hAd : 0 < Ad)
    (hk0 : 0 < kδ0) (hτ : 0 < τ) (b0 : ℝ) (hk : 0 < kδ) :
    let C1 := momentCoeffC1 Ad kδ0 τ b0
    let R := Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2)
    let vmin := ((C1 - R) / (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ)
    let vmax := ((C1 + R) / (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ)
    let vss := selfSimilarVarXi Ad kδ
    vmin * vmax = vss ^ 2 ∧ vmin ≤ vss ∧ vss ≤ vmax ∧
      (vmin = vmax ↔ τ = selfSimilarTau Ad kδ0 ∧ b0 = selfSimilarChirp Ad kδ0) := by
  intro C1 R vmin vmax vss
  have hdisc := momentCoeffC1_sq_sub_C2_C3 Ad kδ0 τ b0
  have hRsq : R ^ 2 = momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hprod_num : (C1 - R) * (C1 + R) = 1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2 := by
    calc (C1 - R) * (C1 + R) = C1 ^ 2 - R ^ 2 := by ring
      _ = 1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2 := by rw [hRsq]; exact hdisc
  have hvmin_pos : 0 < vmin := by
    have hpos := (momentCoeffC1_sub_amp_pos hAd.ne' hk0.ne' hτ.ne' b0).1
    dsimp only [vmin, C1, R]
    positivity
  have hvss_pos : 0 < vss := by dsimp only [vss]; rw [selfSimilarVarXi_def]; positivity
  have hprod : vmin * vmax = vss ^ 2 := by
    dsimp only [vmin, vmax, vss]
    rw [selfSimilarVarXi_def]
    calc (((C1 - R) / (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ)) *
          (((C1 + R) / (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ))
        = ((C1 - R) * (C1 + R)) * (kδ0 / kδ) ^ 2 / (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2) ^ 2 := by
          ring
      _ = (1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2) * (kδ0 / kδ) ^ 2 /
            (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2) ^ 2 := by rw [hprod_num]
      _ = (2 / (Real.sqrt 7 * Ad * kδ)) ^ 2 := by
          field_simp [hAd.ne', hk0.ne', hτ.ne', hk.ne', sqrt7_ne']
          ring_nf; rw [sqrt7_sq']; ring
  have hvle : vmin ≤ vmax := by
    have hRnn : 0 ≤ R := Real.sqrt_nonneg _
    dsimp only [vmin, vmax]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (div_pos hk0 hk).le
  have hle_left : vmin ≤ vss := by
    nlinarith [sq_nonneg vss, hprod]
  have hle_right : vss ≤ vmax := by
    nlinarith [sq_nonneg vss, hprod]
  refine ⟨hprod, hle_left, hle_right, ?_⟩
  constructor
  · intro heq
    have hR0 : R = 0 := by
      have hsub : vmax - vmin = 0 := sub_eq_zero.mpr heq.symm
      have hfac : vmax - vmin = (2 * R / (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ) := by
        dsimp only [vmin, vmax]; ring
      rw [hfac] at hsub
      have hmul := (mul_eq_zero.mp hsub).resolve_right (div_pos hk0 hk).ne'
      linarith [(div_eq_zero_iff.mp hmul).resolve_right (by positivity :
        56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2 ≠ 0)]
    have hsq0 : momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2 = 0 := by
      rw [← hRsq, hR0, zero_pow (by norm_num)]
    have hC2 : momentCoeffC2 Ad kδ0 τ b0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (momentCoeffC3 Ad kδ0 τ b0)])
    have hb0 : b0 = selfSimilarChirp Ad kδ0 := by
      rw [momentCoeffC2_def] at hC2
      have hlin : 4 * Ad * kδ0 * b0 + 3 * Ad ^ 2 * kδ0 ^ 2 = 0 :=
        (mul_eq_zero.mp hC2).resolve_left (mul_ne_zero sqrt7_ne' (pow_ne_zero 4 hτ.ne'))
      rw [selfSimilarChirp_def]
      apply mul_right_cancel₀
        (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (mul_ne_zero hAd.ne' hk0.ne'))
      linarith
    have hC3 : momentCoeffC3 Ad kδ0 τ b0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (momentCoeffC2 Ad kδ0 τ b0)])
    rw [momentCoeffC3_def, hb0, selfSimilarChirp_def] at hC3
    have hτ4 : τ ^ 4 = 256 / (7 * (Ad * kδ0) ^ 2) := by
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) (pow_ne_zero 2
        (mul_ne_zero hAd.ne' hk0.ne')))
      field_simp [hAd.ne', hk0.ne']
      ring_nf at hC3 ⊢
      linarith
    have hτ_eq := (pow_left_inj₀ hτ.le (selfSimilarTau_pos hAd hk0).le
      (by norm_num : (4 : ℕ) ≠ 0)).mp (hτ4.trans (selfSimilarTau_rpow4 hAd hk0).symm)
    exact ⟨hτ_eq, hb0⟩
  · rintro ⟨rfl, rfl⟩
    have hC2 := momentCoeffC2_matched hAd hk0
    have hC3 := momentCoeffC3_matched hAd hk0
    have hR0 : R = 0 := by dsimp only [R]; rw [hC2, hC3]; norm_num
    dsimp only [vmin, vmax]; rw [hR0, sub_zero, add_zero]

/-- Non-ideal spectral variance oscillates strictly about `selfSimilarVarK A_d k_δ`:
`vk_min * vk_max = (selfSimilarVarK A_d k_δ)^2` and `vk_min ≤ selfSimilarVarK A_d k_δ ≤ vk_max`,
with equality if and only if `(τ, b_0)` is the self-similar matched pair. -/
theorem linVarianceK_oscillates_about_selfSimilar {Ad kδ0 τ kδ : ℝ} (hAd : 0 < Ad)
    (hk0 : 0 < kδ0) (hτ : 0 < τ) (b0 : ℝ) (hk : 0 < kδ) :
    let C1 := momentCoeffC1 Ad kδ0 τ b0
    let R := Real.sqrt (momentCoeffC4 Ad kδ0 τ b0 ^ 2 + momentCoeffC5 Ad kδ0 τ b0 ^ 2)
    let vkmin := ((C1 - R) / (56 * τ ^ 2)) * (kδ / kδ0)
    let vkmax := ((C1 + R) / (56 * τ ^ 2)) * (kδ / kδ0)
    let vkss := selfSimilarVarK Ad kδ
    vkmin * vkmax = vkss ^ 2 ∧ vkmin ≤ vkss ∧ vkss ≤ vkmax ∧
      (vkmin = vkmax ↔ τ = selfSimilarTau Ad kδ0 ∧ b0 = selfSimilarChirp Ad kδ0) := by
  intro C1 R vkmin vkmax vkss
  have hdisc := momentCoeffC1_sq_sub_C4_C5 Ad kδ0 τ b0
  have hRsq : R ^ 2 = momentCoeffC4 Ad kδ0 τ b0 ^ 2 + momentCoeffC5 Ad kδ0 τ b0 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hprod_num : (C1 - R) * (C1 + R) = 1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2 := by
    calc (C1 - R) * (C1 + R) = C1 ^ 2 - R ^ 2 := by ring
      _ = 1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2 := by rw [hRsq]; exact hdisc
  have hvkmin_pos : 0 < vkmin := by
    have hpos := (momentCoeffC1_sub_amp_pos hAd.ne' hk0.ne' hτ.ne' b0).2
    dsimp only [vkmin, C1, R]
    positivity
  have hvkss_pos : 0 < vkss := by dsimp only [vkss]; rw [selfSimilarVarK_def]; positivity
  have hprod : vkmin * vkmax = vkss ^ 2 := by
    dsimp only [vkmin, vkmax, vkss]
    rw [selfSimilarVarK_def]
    calc (((C1 - R) / (56 * τ ^ 2)) * (kδ / kδ0)) * (((C1 + R) / (56 * τ ^ 2)) * (kδ / kδ0))
        = ((C1 - R) * (C1 + R)) * (kδ / kδ0) ^ 2 / (56 * τ ^ 2) ^ 2 := by ring
      _ = (1792 * τ ^ 4 * Ad ^ 2 * kδ0 ^ 2) * (kδ / kδ0) ^ 2 / (56 * τ ^ 2) ^ 2 := by
          rw [hprod_num]
      _ = (2 * Ad * kδ / Real.sqrt 7) ^ 2 := by
          field_simp [hAd.ne', hk0.ne', hτ.ne', sqrt7_ne']
          ring_nf; rw [sqrt7_sq']; ring
  have hkle : vkmin ≤ vkmax := by
    have hRnn : 0 ≤ R := Real.sqrt_nonneg _
    dsimp only [vkmin, vkmax]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (div_pos hk hk0).le
  refine ⟨hprod, by nlinarith [sq_nonneg vkss, hprod], by nlinarith [sq_nonneg vkss, hprod], ?_⟩
  constructor
  · intro heq
    have hR0 : R = 0 := by
      have hsub : vkmax - vkmin = 0 := sub_eq_zero.mpr heq.symm
      have hfac : vkmax - vkmin = (2 * R / (56 * τ ^ 2)) * (kδ / kδ0) := by
        dsimp only [vkmin, vkmax]; ring
      rw [hfac] at hsub
      have hmul := (mul_eq_zero.mp hsub).resolve_right (div_pos hk hk0).ne'
      linarith [(div_eq_zero_iff.mp hmul).resolve_right (by positivity : 56 * τ ^ 2 ≠ 0)]
    have hsq0 : momentCoeffC4 Ad kδ0 τ b0 ^ 2 + momentCoeffC5 Ad kδ0 τ b0 ^ 2 = 0 := by
      rw [← hRsq, hR0, zero_pow (by norm_num)]
    have hC4 : momentCoeffC4 Ad kδ0 τ b0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (momentCoeffC5 Ad kδ0 τ b0)])
    have hC5 : momentCoeffC5 Ad kδ0 τ b0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (momentCoeffC4 Ad kδ0 τ b0)])
    rw [momentCoeffC4_def] at hC4
    rw [momentCoeffC5_def] at hC5
    have h4 : 48 + τ ^ 4 * (3 * b0 ^ 2 + 4 * Ad * kδ0 * b0) = 0 :=
      (mul_eq_zero.mp hC4).resolve_left sqrt7_ne'
    have hpoly : 3 * (τ ^ 4 * (b0 ^ 2 + 12 * Ad * kδ0 * b0 + 8 * Ad ^ 2 * kδ0 ^ 2)) -
        τ ^ 4 * (3 * b0 ^ 2 + 4 * Ad * kδ0 * b0) = 0 := by linarith
    have hlin : τ ^ 4 * (Ad * kδ0 * (4 * b0 + 3 * Ad * kδ0)) = 0 := by linarith
    have hfac : 4 * b0 + 3 * Ad * kδ0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (pow_ne_zero 4 hτ.ne'))).resolve_left
        (mul_ne_zero hAd.ne' hk0.ne')
    have hb0 : b0 = selfSimilarChirp Ad kδ0 := by rw [selfSimilarChirp_def]; linarith
    rw [hb0, selfSimilarChirp_def] at h4
    have hτ4 : τ ^ 4 = 256 / (7 * (Ad * kδ0) ^ 2) := by
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (21 : ℝ) ≠ 0) (pow_ne_zero 2
        (mul_ne_zero hAd.ne' hk0.ne')))
      field_simp [hAd.ne', hk0.ne']
      ring_nf at h4 ⊢
      linarith
    have hτ_eq := (pow_left_inj₀ hτ.le (selfSimilarTau_pos hAd hk0).le
      (by norm_num : (4 : ℕ) ≠ 0)).mp (hτ4.trans (selfSimilarTau_rpow4 hAd hk0).symm)
    exact ⟨hτ_eq, hb0⟩
  · rintro ⟨rfl, rfl⟩
    have hC4 := momentCoeffC4_matched hAd hk0
    have hC5 := momentCoeffC5_matched hAd hk0
    have hR0 : R = 0 := by dsimp only [R]; rw [hC4, hC5]; norm_num
    dsimp only [vkmin, vkmax]; rw [hR0, sub_zero, add_zero]

/-- Arbitrarily short pulse compression (`lim_{k_δ → ∞} ⟨Δξ^2⟩ = 0`) for any `(τ, b_0)`. -/
theorem tendsto_linVarianceXi_atTop {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) :
    Filter.Tendsto (fun kδ ↦ linVarianceXi Ad kδ0 τ b0 kδ) Filter.atTop (nhds 0) := by
  let M : ℝ := (momentCoeffC1 Ad kδ0 τ b0 +
      Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2)) /
    (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)
  have hupper : Filter.Tendsto (fun kδ ↦ M * (kδ0 / kδ)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_const_nhds.div_atTop Filter.tendsto_id).const_mul M :
        Filter.Tendsto (fun kδ ↦ M * (kδ0 / kδ)) Filter.atTop (nhds (M * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with kδ hk
    exact (linVarianceXi_pos hAd hk0 hτ b0 hk).le
  · filter_upwards [Filter.eventually_gt_atTop 0] with kδ hk
    exact (linVarianceXi_bounds hAd hk0 hτ b0 hk).2

/-- Pulse duration `√⟨Δξ^2⟩` tends to `0` as `k_δ → ∞` for every initial `(τ, b_0)`. -/
theorem tendsto_sqrt_linVarianceXi_atTop {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) :
    Filter.Tendsto (fun kδ ↦ Real.sqrt (linVarianceXi Ad kδ0 τ b0 kδ)) Filter.atTop (nhds 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp (tendsto_linVarianceXi_atTop hAd hk0 hτ b0)

/-- Spectral broadening (`lim_{k_δ → ∞} ⟨Δk^2⟩ = ∞`) for every initial `(τ, b_0)`. -/
theorem tendsto_linVarianceK_atTop {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) :
    Filter.Tendsto (fun kδ ↦ linVarianceK Ad kδ0 τ b0 kδ) Filter.atTop Filter.atTop := by
  let m : ℝ := (momentCoeffC1 Ad kδ0 τ b0 -
      Real.sqrt (momentCoeffC4 Ad kδ0 τ b0 ^ 2 + momentCoeffC5 Ad kδ0 τ b0 ^ 2)) /
    (56 * τ ^ 2)
  have hm : 0 < m := div_pos (momentCoeffC1_sub_amp_pos hAd hk0.ne' hτ b0).2 (by positivity)
  have hlower : Filter.Tendsto (fun kδ ↦ m * (kδ / kδ0)) Filter.atTop Filter.atTop := by
    rw [show (fun kδ : ℝ ↦ m * (kδ / kδ0)) = fun kδ : ℝ ↦ (m / kδ0) * kδ by ext kδ; ring]
    exact Filter.tendsto_id.const_mul_atTop (div_pos hm hk0)
  exact Filter.tendsto_atTop_mono' _
    (Filter.eventually_gt_atTop 0 |>.mono fun kδ hk ↦ (linVarianceK_bounds hk0 hτ Ad b0 hk).1)
    hlower

/-- Spectral bandwidth `√⟨Δk^2⟩` grows without bound as `k_δ → ∞` for every initial `(τ, b_0)`. -/
theorem tendsto_sqrt_linVarianceK_atTop {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) :
    Filter.Tendsto (fun kδ ↦ Real.sqrt (linVarianceK Ad kδ0 τ b0 kδ)) Filter.atTop
      Filter.atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_linVarianceK_atTop hAd hk0 hτ b0)

/-- General two-sided `(k_δ / k_{δ0})^{3/2}` growth bounds and `atTop` divergence for the peak
spatial intensity envelope `|E(0, k_δ) / E_0|^2` for arbitrary `(τ, b_0)`. -/
theorem peakEnvelope_bounds {Ad kδ0 τ kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) (hk : 0 < kδ) :
    let m := (momentCoeffC1 Ad kδ0 τ b0 -
      Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2)) /
      (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)
    let M := (momentCoeffC1 Ad kδ0 τ b0 +
      Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2)) /
      (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)
    Real.sqrt ((τ ^ 2 / 8) / M) * (kδ / kδ0) ^ ((3 : ℝ) / 2) ≤
      linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ ∧
    linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ ≤
      Real.sqrt ((τ ^ 2 / 8) / m) * (kδ / kδ0) ^ ((3 : ℝ) / 2) := by
  intro m M
  have hm : 0 < m := div_pos (momentCoeffC1_sub_amp_pos hAd hk0.ne' hτ b0).1 (by positivity)
  have hR : 0 ≤ Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2) :=
    Real.sqrt_nonneg _
  have hM : 0 < M := lt_of_lt_of_le hm (by
    dsimp only [m, M]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  obtain ⟨hv_lo, hv_hi⟩ := linVarianceXi_bounds hAd hk0 hτ b0 hk
  have hrpow : Real.sqrt (kδ / kδ0) * (kδ / kδ0) = (kδ / kδ0) ^ ((3 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.rpow_add (div_pos hk hk0),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [linPulseEnvelopeNormSq_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  have hk0_pos : 0 < kδ0 / kδ := div_pos hk0 hk
  have h1 : (τ ^ 2 / 8) / M * (kδ / kδ0) ≤ (τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ := by
    calc (τ ^ 2 / 8) / M * (kδ / kδ0) = (τ ^ 2 / 8) / (M * (kδ0 / kδ)) := by
          field_simp [hM.ne', hk0.ne', hk.ne']
      _ ≤ (τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ :=
          div_le_div_of_nonneg_left (by positivity) hvξ_pos hv_hi
  have h2 : (τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ ≤ (τ ^ 2 / 8) / m * (kδ / kδ0) := by
    calc (τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ ≤ (τ ^ 2 / 8) / (m * (kδ0 / kδ)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hm hk0_pos) hv_lo
      _ = (τ ^ 2 / 8) / m * (kδ / kδ0) := by field_simp [hm.ne', hk0.ne', hk.ne']
  constructor
  · calc Real.sqrt ((τ ^ 2 / 8) / M) * (kδ / kδ0) ^ ((3 : ℝ) / 2)
        = Real.sqrt ((τ ^ 2 / 8) / M) * Real.sqrt (kδ / kδ0) * (kδ / kδ0) := by
          rw [← hrpow]; ring
      _ = Real.sqrt ((τ ^ 2 / 8) / M * (kδ / kδ0)) * (kδ / kδ0) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (div_pos hk hk0).le
  · calc Real.sqrt ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ) * (kδ / kδ0)
        ≤ Real.sqrt ((τ ^ 2 / 8) / m * (kδ / kδ0)) * (kδ / kδ0) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (div_pos hk hk0).le
      _ = Real.sqrt ((τ ^ 2 / 8) / m) * (Real.sqrt (kδ / kδ0) * (kδ / kδ0)) := by
          rw [Real.sqrt_mul (by positivity)]; ring
      _ = Real.sqrt ((τ ^ 2 / 8) / m) * (kδ / kδ0) ^ ((3 : ℝ) / 2) := by rw [hrpow]

/-- Peak intensity amplification `|E(0, k_δ) / E_0|^2 → ∞` as `k_δ → ∞` for every `(τ, b_0)`. -/
theorem tendsto_peakEnvelope_atTop {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) :
    Filter.Tendsto (fun kδ ↦ linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ)
      Filter.atTop Filter.atTop := by
  let M := (momentCoeffC1 Ad kδ0 τ b0 +
    Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2)) /
    (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)
  have hM : 0 < M := by
    dsimp only [M]
    have hC1 := momentCoeffC1_pos Ad kδ0 τ b0
    have hR : 0 ≤ Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2) :=
      Real.sqrt_nonneg _
    positivity
  have hc : 0 < Real.sqrt ((τ ^ 2 / 8) / M) := by positivity
  have hrpow : Filter.Tendsto (fun kδ : ℝ ↦ (kδ / kδ0) ^ ((3 : ℝ) / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (Filter.tendsto_id.atTop_div_const hk0)
  exact Filter.tendsto_atTop_mono' _
    (Filter.eventually_gt_atTop 0 |>.mono fun kδ hk ↦ (peakEnvelope_bounds hAd hk0 hτ b0 hk).1)
    (hrpow.const_mul_atTop hc)

/-- Normalized vector potential `a_0(k_δ) ∝ |E(0, k_δ)| / k_δ` decays as `(k_δ / k_{δ0})^{-1/4} → 0`
as `k_δ → ∞` for arbitrary `(τ, b_0)`. -/
theorem tendsto_normVectorPotential_atTop {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) :
    Filter.Tendsto (fun kδ ↦ Real.sqrt (linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ) / kδ)
      Filter.atTop (nhds 0) := by
  let m := (momentCoeffC1 Ad kδ0 τ b0 -
    Real.sqrt (momentCoeffC2 Ad kδ0 τ b0 ^ 2 + momentCoeffC3 Ad kδ0 τ b0 ^ 2)) /
    (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)
  have hm : 0 < m := div_pos (momentCoeffC1_sub_amp_pos hAd hk0.ne' hτ b0).1 (by positivity)
  let C : ℝ := Real.sqrt (Real.sqrt ((τ ^ 2 / 8) / m)) / kδ0
  have hrpow_zero : Filter.Tendsto (fun kδ : ℝ ↦ C * (kδ / kδ0) ^ (-(1 / 4 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (Filter.tendsto_id.atTop_div_const hk0)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_zero ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with kδ hk
    exact div_nonneg (Real.sqrt_nonneg _) hk.le
  · filter_upwards [Filter.eventually_gt_atTop 0] with kδ hk
    have hhi := (peakEnvelope_bounds hAd hk0 hτ b0 hk).2
    have hs := div_pos hk hk0
    have hsq := Real.sqrt_le_sqrt hhi
    rw [Real.sqrt_mul (by positivity),
      show Real.sqrt ((kδ / kδ0) ^ ((3 : ℝ) / 2)) = (kδ / kδ0) ^ (3 / 4 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]; norm_num] at hsq
    calc Real.sqrt (linPulseEnvelopeNormSq Ad kδ0 τ b0 0 kδ) / kδ
        ≤ Real.sqrt (Real.sqrt ((τ ^ 2 / 8) / m)) * (kδ / kδ0) ^ (3 / 4 : ℝ) / kδ :=
          div_le_div_of_nonneg_right hsq hk.le
      _ = C * ((kδ / kδ0) ^ (3 / 4 : ℝ) * (kδ / kδ0) ^ (-1 : ℝ)) := by
          dsimp only [C]
          rw [Real.rpow_neg_one, inv_div]
          field_simp [hk0.ne', hk.ne']
      _ = C * (kδ / kδ0) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hs]; norm_num

/-- Characterization of chirp vanishing: `linChirpCoeff = 0 ↔ linCovarianceXiK = 0`. -/
theorem linChirpCoeff_eq_zero_iff {Ad kδ0 τ kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) (hk : 0 < kδ) :
    linChirpCoeff Ad kδ0 τ b0 kδ = 0 ↔ linCovarianceXiK Ad kδ0 τ b0 kδ = 0 := by
  rw [linChirpCoeff_def, div_eq_zero_iff]
  exact or_iff_left (linVarianceXi_pos hAd hk0 hτ b0 hk).ne'

/-- Transform-limited condition (Section 2.2.2): whenever `⟨Δξ Δk⟩ = 0`, the chirp vanishes,
Heisenberg uncertainty attains its minimum `√⟨Δξ^2⟩ √⟨Δk^2⟩ = 1 / 2`, and the phase-space
density factors cleanly as uncorrelated spatial and spectral Gaussians. -/
theorem transformLimited_of_linCovarianceXiK_eq_zero (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (b0 : ℝ) (hk : 0 < kδ)
    (hc0 : linCovarianceXiK Ad kδ0 τ b0 kδ = 0) :
    let vξ := linVarianceXi Ad kδ0 τ b0 kδ
    let vk := linVarianceK Ad kδ0 τ b0 kδ
    linChirpCoeff Ad kδ0 τ b0 kδ = 0 ∧
    Real.sqrt vξ * Real.sqrt vk = 1 / 2 ∧
    (∀ Δξ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ =
      (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
        Real.exp (-Δξ ^ 2 / (2 * vξ)) * Real.exp (-Δk ^ 2 / (2 * vk))) := by
  intro vξ vk
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  have hvk_pos := linVarianceK_pos hAd hk0 hτ b0 hk
  have hdet := linGeneralizedVariance_eq hAd hk0 hτ b0 hk
  rw [hc0, zero_pow (by norm_num), sub_zero] at hdet
  have hprod : vξ * vk = 1 / 4 := hdet
  have hb0 : linChirpCoeff Ad kδ0 τ b0 kδ = 0 :=
    (linChirpCoeff_eq_zero_iff hAd hk0 hτ b0 hk).mpr hc0
  refine ⟨hb0, ?_, ?_⟩
  · rw [← Real.sqrt_mul hvξ_pos.le, hprod, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · intro Δξ Δk
    rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ hk b0 Δξ Δk, hb0, zero_mul,
      sub_zero]
    have hcoeff : 2 * vξ = 1 / (2 * vk) := by
      dsimp only [vξ, vk] at *
      rw [eq_div_iff (mul_ne_zero two_ne_zero hvk_pos.ne')]
      linear_combination 4 * hprod
    rw [hcoeff]
    congr 2
    ring

/-! ### Drive-Beam Density (`A_d`) Scaling at Fixed Frequency Shift -/

/-- Zero-chirp (`b_0 = 0`) decomposition of `linVarianceXi` with respect to `A_d` at fixed
frequency shift `k_δ / k_{δ0}`:
`⟨Δξ^2⟩ = c_ξ / A_d^2 + d_ξ` with `c_ξ ≥ 0` and `d_ξ ≥ 0`. -/
theorem linVarianceXi_zeroChirp_Ad_eq {kδ0 τ kδ : ℝ} (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (Ad : ℝ) :
    let α := Real.sqrt 7 * logShift kδ0 kδ
    let cξ := 16 * (1 - Real.cos α) / (7 * τ ^ 2 * kδ0 * kδ)
    let dξ := (τ ^ 2 / 56) * (kδ0 / kδ) * (8 + 3 * Real.sqrt 7 * Real.sin α - Real.cos α)
    0 ≤ cξ ∧ 0 ≤ dξ ∧
    (Ad ≠ 0 → linVarianceXi Ad kδ0 τ 0 kδ = cξ / Ad ^ 2 + dξ) := by
  intro α cξ dξ
  have hcξ : 0 ≤ cξ := by
    have h1c : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
    dsimp only [cξ]
    positivity
  have hdξ : 0 ≤ dξ := by
    have htrig := abs_linComb_trig_le (3 * Real.sqrt 7) (-1) α
    have hnorm : Real.sqrt ((3 * Real.sqrt 7) ^ 2 + (-1 : ℝ) ^ 2) = 8 := by
      rw [show (3 * Real.sqrt 7) ^ 2 + (-1 : ℝ) ^ 2 = 9 * Real.sqrt 7 ^ 2 + 1 by ring,
        sqrt7_sq', show (9 * 7 + 1 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hnorm] at htrig
    have h8 : 0 ≤ 8 + 3 * Real.sqrt 7 * Real.sin α - Real.cos α := by
      linarith [(abs_le.mp htrig).1]
    dsimp only [dξ]
    positivity
  refine ⟨hcξ, hdξ, fun hAd ↦ ?_⟩
  rw [linVarianceXi_def, momentCoeffC1_def, momentCoeffC2_def, momentCoeffC3_def]
  change ((128 + 4 * τ ^ 4 * (2 * 0 ^ 2 + 3 * Ad * kδ0 * 0 + 2 * Ad ^ 2 * kδ0 ^ 2) +
      Real.sqrt 7 * τ ^ 4 * (4 * Ad * kδ0 * 0 + 3 * Ad ^ 2 * kδ0 ^ 2) * Real.sin α -
      (128 + τ ^ 4 * (8 * 0 ^ 2 + 12 * Ad * kδ0 * 0 + Ad ^ 2 * kδ0 ^ 2)) * Real.cos α) /
    (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ) = cξ / Ad ^ 2 + dξ
  dsimp only [cξ, dξ]
  field_simp [hAd, hk0.ne', hτ, hk.ne']
  ring

/-- Zero-chirp (`b_0 = 0`) decomposition of `linVarianceK` with respect to `A_d` at fixed
frequency shift `k_δ / k_{δ0}`:
`⟨Δk^2⟩ = c_k A_d^2 + d_k` with `c_k ≥ 0` and `d_k ≥ 0`. -/
theorem linVarianceK_zeroChirp_Ad_eq {kδ0 τ kδ : ℝ} (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (Ad : ℝ) :
    let α := Real.sqrt 7 * logShift kδ0 kδ
    let ck := (τ ^ 2 * kδ0 * kδ / 7) * (1 - Real.cos α)
    let dk := (kδ / kδ0) * (128 - 48 * Real.sqrt 7 * Real.sin α - 16 * Real.cos α) /
      (56 * τ ^ 2)
    0 ≤ ck ∧ 0 ≤ dk ∧
    linVarianceK Ad kδ0 τ 0 kδ = ck * Ad ^ 2 + dk := by
  intro α ck dk
  have hck : 0 ≤ ck := by
    have h1c : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
    dsimp only [ck]
    positivity
  have hdk : 0 ≤ dk := by
    have htrig := abs_linComb_trig_le (-48 * Real.sqrt 7) (-16) α
    have hnorm : Real.sqrt ((-48 * Real.sqrt 7) ^ 2 + (-16 : ℝ) ^ 2) = 128 := by
      rw [show (-48 * Real.sqrt 7) ^ 2 + (-16 : ℝ) ^ 2 = 2304 * Real.sqrt 7 ^ 2 + 256 by ring,
        sqrt7_sq', show (2304 * 7 + 256 : ℝ) = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hnorm] at htrig
    have h128 : 0 ≤ 128 - 48 * Real.sqrt 7 * Real.sin α - 16 * Real.cos α := by
      linarith [(abs_le.mp htrig).1]
    dsimp only [dk]
    positivity
  refine ⟨hck, hdk, ?_⟩
  rw [linVarianceK_def, momentCoeffC1_def, momentCoeffC4_def, momentCoeffC5_def]
  change ((128 + 4 * τ ^ 4 * (2 * 0 ^ 2 + 3 * Ad * kδ0 * 0 + 2 * Ad ^ 2 * kδ0 ^ 2) -
      Real.sqrt 7 * (48 + τ ^ 4 * (3 * 0 ^ 2 + 4 * Ad * kδ0 * 0)) * Real.sin α -
      (16 + τ ^ 4 * (0 ^ 2 + 12 * Ad * kδ0 * 0 + 8 * Ad ^ 2 * kδ0 ^ 2)) * Real.cos α) /
    (56 * τ ^ 2)) * (kδ / kδ0) = ck * Ad ^ 2 + dk
  dsimp only [ck, dk]
  field_simp [hk0.ne', hτ]
  ring

/-- Strictly decreasing `1 / A_d^2` scaling of `linVarianceXi` with `A_d > 0` for `b_0 = 0`
whenever `cos(√7 θ) ≠ 1`, together with convergence to the `A_d → ∞` asymptote `d_ξ`. -/
theorem linVarianceXi_zeroChirp_strictAntiOn_Ad {kδ0 τ kδ : ℝ} (hk0 : 0 < kδ0) (hτ : τ ≠ 0)
    (hk : 0 < kδ) (hcos : Real.cos (Real.sqrt 7 * logShift kδ0 kδ) ≠ 1) :
    StrictAntiOn (fun Ad ↦ linVarianceXi Ad kδ0 τ 0 kδ) (Set.Ioi 0) ∧
    Filter.Tendsto (fun Ad ↦ linVarianceXi Ad kδ0 τ 0 kδ) Filter.atTop
      (nhds ((τ ^ 2 / 56) * (kδ0 / kδ) *
        (8 + 3 * Real.sqrt 7 * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) -
          Real.cos (Real.sqrt 7 * logShift kδ0 kδ)))) := by
  let α := Real.sqrt 7 * logShift kδ0 kδ
  let cξ := 16 * (1 - Real.cos α) / (7 * τ ^ 2 * kδ0 * kδ)
  let dξ := (τ ^ 2 / 56) * (kδ0 / kδ) * (8 + 3 * Real.sqrt 7 * Real.sin α - Real.cos α)
  have hcξ_pos : 0 < cξ := by
    have h1c : 0 < 1 - Real.cos α :=
      sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one α) hcos)
    dsimp only [cξ]
    positivity
  have hanti : StrictAntiOn (fun Ad ↦ linVarianceXi Ad kδ0 τ 0 kδ) (Set.Ioi 0) := by
    intro A hA B hB hAB
    have hA' : (0 : ℝ) < A := hA
    have hB' : (0 : ℝ) < B := hB
    dsimp only
    rw [(linVarianceXi_zeroChirp_Ad_eq hk0 hτ hk A).2.2 hA'.ne',
      (linVarianceXi_zeroChirp_Ad_eq hk0 hτ hk B).2.2 hB'.ne']
    have hsq : A ^ 2 < B ^ 2 := by nlinarith
    have hinv : cξ / B ^ 2 < cξ / A ^ 2 := div_lt_div_of_pos_left hcξ_pos (sq_pos_of_pos hA') hsq
    linarith
  have htend : Filter.Tendsto (fun Ad : ℝ ↦ cξ / Ad ^ 2 + dξ) Filter.atTop (nhds dξ) := by
    have hpow : Filter.Tendsto (fun Ad : ℝ ↦ Ad ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    simpa [zero_add] using
      ((tendsto_const_nhds (x := cξ)).div_atTop hpow).add (tendsto_const_nhds (x := dξ))
  refine ⟨hanti, htend.congr' (Filter.eventually_gt_atTop 0 |>.mono fun Ad hAd ↦ ?_)⟩
  exact ((linVarianceXi_zeroChirp_Ad_eq hk0 hτ hk Ad).2.2 hAd.ne').symm

/-- Strictly increasing `A_d^2` scaling of `linVarianceK` with `A_d ≥ 0` for `b_0 = 0` whenever
`cos(√7 θ) ≠ 1`, diverging to `∞` as `A_d → ∞`. -/
theorem linVarianceK_zeroChirp_strictMonoOn_Ad {kδ0 τ kδ : ℝ} (hk0 : 0 < kδ0) (hτ : τ ≠ 0)
    (hk : 0 < kδ) (hcos : Real.cos (Real.sqrt 7 * logShift kδ0 kδ) ≠ 1) :
    StrictMonoOn (fun Ad ↦ linVarianceK Ad kδ0 τ 0 kδ) (Set.Ici 0) ∧
    Filter.Tendsto (fun Ad ↦ linVarianceK Ad kδ0 τ 0 kδ) Filter.atTop Filter.atTop := by
  let α := Real.sqrt 7 * logShift kδ0 kδ
  let ck := (τ ^ 2 * kδ0 * kδ / 7) * (1 - Real.cos α)
  let dk := (kδ / kδ0) * (128 - 48 * Real.sqrt 7 * Real.sin α - 16 * Real.cos α) /
    (56 * τ ^ 2)
  have hck_pos : 0 < ck := by
    have h1c : 0 < 1 - Real.cos α :=
      sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one α) hcos)
    dsimp only [ck]
    positivity
  have hmono : StrictMonoOn (fun Ad ↦ linVarianceK Ad kδ0 τ 0 kδ) (Set.Ici 0) := by
    intro A hA B hB hAB
    have hA' : (0 : ℝ) ≤ A := hA
    dsimp only
    rw [(linVarianceK_zeroChirp_Ad_eq hk0 hτ hk A).2.2,
      (linVarianceK_zeroChirp_Ad_eq hk0 hτ hk B).2.2]
    have hsq : A ^ 2 < B ^ 2 := by nlinarith
    dsimp only [ck, α] at hck_pos
    linarith [mul_lt_mul_of_pos_left hsq hck_pos]
  have htend : Filter.Tendsto (fun Ad ↦ ck * Ad ^ 2 + dk) Filter.atTop Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop hck_pos).atTop_add
      tendsto_const_nhds
  refine ⟨hmono, htend.congr fun Ad ↦ (linVarianceK_zeroChirp_Ad_eq hk0 hτ hk Ad).2.2.symm⟩

/-- General-`b_0` Laurent expansion of `linVarianceXi` in `A_d`:
`⟨Δξ^2⟩ = A_ξ / A_d^2 + B_ξ / A_d + D_ξ`, retaining exact `1 / A_d^2` leading growth at fixed
`k_δ / k_{δ0}`. -/
theorem linVarianceXi_general_Ad_eq {Ad kδ0 τ kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 : ℝ) :
    let α := Real.sqrt 7 * logShift kδ0 kδ
    let Aξ := (128 + 8 * τ ^ 4 * b0 ^ 2) * (1 - Real.cos α) / (56 * τ ^ 2 * kδ0 * kδ)
    let Bξ := (12 * τ ^ 4 * b0 * (1 - Real.cos α) +
      4 * Real.sqrt 7 * τ ^ 4 * b0 * Real.sin α) / (56 * τ ^ 2 * kδ)
    let Dξ := (τ ^ 2 / 56) * (kδ0 / kδ) * (8 + 3 * Real.sqrt 7 * Real.sin α - Real.cos α)
    linVarianceXi Ad kδ0 τ b0 kδ = Aξ / Ad ^ 2 + Bξ / Ad + Dξ := by
  intro α Aξ Bξ Dξ
  rw [linVarianceXi_def, momentCoeffC1_def, momentCoeffC2_def, momentCoeffC3_def]
  change ((128 + 4 * τ ^ 4 * (2 * b0 ^ 2 + 3 * Ad * kδ0 * b0 + 2 * Ad ^ 2 * kδ0 ^ 2) +
      Real.sqrt 7 * τ ^ 4 * (4 * Ad * kδ0 * b0 + 3 * Ad ^ 2 * kδ0 ^ 2) * Real.sin α -
      (128 + τ ^ 4 * (8 * b0 ^ 2 + 12 * Ad * kδ0 * b0 + Ad ^ 2 * kδ0 ^ 2)) * Real.cos α) /
    (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ) = Aξ / Ad ^ 2 + Bξ / Ad + Dξ
  dsimp only [Aξ, Bξ, Dξ]
  field_simp [hAd, hk0.ne', hτ, hk.ne']
  ring

/-- General-`b_0` polynomial expansion of `linVarianceK` in `A_d`:
`⟨Δk^2⟩ = c_k A_d^2 + B_k A_d + D_k`, with the `b_0`-independent quadratic coefficient `c_k`. -/
theorem linVarianceK_general_Ad_eq {kδ0 τ kδ : ℝ} (hk0 : 0 < kδ0) (hτ : τ ≠ 0)
    (Ad b0 : ℝ) :
    let α := Real.sqrt 7 * logShift kδ0 kδ
    let ck := (τ ^ 2 * kδ0 * kδ / 7) * (1 - Real.cos α)
    let Bk := (τ ^ 2 * kδ * b0 / 14) * (3 * (1 - Real.cos α) - Real.sqrt 7 * Real.sin α)
    let Dk := (kδ / kδ0) *
      (128 + 8 * τ ^ 4 * b0 ^ 2 - Real.sqrt 7 * (48 + 3 * τ ^ 4 * b0 ^ 2) * Real.sin α -
        (16 + τ ^ 4 * b0 ^ 2) * Real.cos α) / (56 * τ ^ 2)
    linVarianceK Ad kδ0 τ b0 kδ = ck * Ad ^ 2 + Bk * Ad + Dk := by
  intro α ck Bk Dk
  rw [linVarianceK_def, momentCoeffC1_def, momentCoeffC4_def, momentCoeffC5_def]
  change ((128 + 4 * τ ^ 4 * (2 * b0 ^ 2 + 3 * Ad * kδ0 * b0 + 2 * Ad ^ 2 * kδ0 ^ 2) -
      Real.sqrt 7 * (48 + τ ^ 4 * (3 * b0 ^ 2 + 4 * Ad * kδ0 * b0)) * Real.sin α -
      (16 + τ ^ 4 * (b0 ^ 2 + 12 * Ad * kδ0 * b0 + 8 * Ad ^ 2 * kδ0 ^ 2)) * Real.cos α) /
    (56 * τ ^ 2)) * (kδ / kδ0) = ck * Ad ^ 2 + Bk * Ad + Dk
  dsimp only [ck, Bk, Dk]
  field_simp [hk0.ne', hτ]
  ring

/-! ### Linearity Validity Regime and Table II Benchmarks -/

/-- Equivalence of the linearized accuracy conditions `A_d τ ≪ 1` and `k_δ τ ≫ 1` with the
chain `A_d ≪ 1 / τ ≪ k_δ` (Section 2.2.2). -/
theorem linearRegime_iff {Ad kδ τ : ℝ} (hτ : 0 < τ) :
    (Ad * τ < 1 ∧ 1 < kδ * τ) ↔ (Ad < 1 / τ ∧ 1 / τ < kδ) := by
  rw [lt_div_iff₀ hτ, div_lt_iff₀ hτ]

/-- Exact Table II Suite B parameter identities:
`n_d = 0.8`, `L_d = 1`, `k_{δ0} = 10`, `τ = 1`, `b_0 = 0`, giving `A_d = 4 / 5`, exact moment
coefficients, and initial second moments `⟨Δξ^2⟩_0 = 1/8`, `⟨Δk^2⟩_0 = 2`, `⟨Δξ Δk⟩_0 = 0`. -/
theorem suiteB_parameters :
    let nd : ℝ := 4 / 5
    let Ld : ℝ := 1
    let Ad : ℝ := nd * Ld
    let kδ0 : ℝ := 10
    let τ : ℝ := 1
    let b0 : ℝ := 0
    Ad = 4 / 5 ∧
    momentCoeffC1 Ad kδ0 τ b0 = 640 ∧
    momentCoeffC2 Ad kδ0 τ b0 = 192 * Real.sqrt 7 ∧
    momentCoeffC3 Ad kδ0 τ b0 = 192 ∧
    momentCoeffC4 Ad kδ0 τ b0 = 48 * Real.sqrt 7 ∧
    momentCoeffC5 Ad kδ0 τ b0 = 528 ∧
    linVarianceXi Ad kδ0 τ b0 kδ0 = 1 / 8 ∧
    linVarianceK Ad kδ0 τ b0 kδ0 = 2 ∧
    linCovarianceXiK Ad kδ0 τ b0 kδ0 = 0 := by
  intro nd Ld Ad kδ0 τ b0
  have hAd : Ad = 4 / 5 := by dsimp only [Ad, nd, Ld]; norm_num
  refine ⟨hAd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [momentCoeffC1_def, hAd]; norm_num [kδ0, τ, b0]
  · rw [momentCoeffC2_def, hAd]; norm_num [kδ0, τ, b0]; ring
  · rw [momentCoeffC3_def, hAd]; norm_num [kδ0, τ, b0]
  · rw [momentCoeffC4_def, hAd]; norm_num [kδ0, τ, b0]; ring
  · rw [momentCoeffC5_def, hAd]; norm_num [kδ0, τ, b0]
  · rw [linVarianceXi_self (by rw [hAd]; norm_num) (by norm_num) (by norm_num)]; norm_num [τ]
  · rw [linVarianceK_self (by norm_num) (by norm_num)]; norm_num [τ, b0]
  · rw [linCovarianceXiK_self (by rw [hAd]; norm_num) (by norm_num) (by norm_num)]; norm_num [τ, b0]

/-- Exact Table II Suite C self-similar benchmark parameters:
`n_d = 2.37`, `L_d = 0.2`, `k_{δ0} = 3`, giving `A_d = 0.474 = 237 / 500`, exact matched chirp
`b_0 = -1.0665 = -2133 / 2000` (within `< 0.01` of `-1.06`), and matched duration
`τ ∈ (2.06, 2.065)` (within `< 0.01` of `2.06`). -/
theorem suiteC_selfSimilar_parameters :
    let nd : ℝ := 237 / 100
    let Ld : ℝ := 1 / 5
    let Ad : ℝ := nd * Ld
    let kδ0 : ℝ := 3
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    Ad = 237 / 500 ∧
    b0 = -(2133 / 2000 : ℝ) ∧
    |b0 - (-(106 / 100 : ℝ))| < 1 / 100 ∧
    ((206 / 100 : ℝ) < τ ∧ τ < 2065 / 1000) ∧
    |τ - (206 / 100 : ℝ)| < 1 / 100 := by
  intro nd Ld Ad kδ0 τ b0
  have hAd : Ad = 237 / 500 := by dsimp only [Ad, nd, Ld]; norm_num
  have hAd_pos : 0 < Ad := by rw [hAd]; norm_num
  have hk0_pos : 0 < kδ0 := by norm_num
  have hτ_pos : 0 < τ := selfSimilarTau_pos hAd_pos hk0_pos
  have hb0 : b0 = -(2133 / 2000 : ℝ) := by
    dsimp only [b0]; rw [selfSimilarChirp_def, hAd]; norm_num [kδ0]
  have hτ4 : τ ^ 4 = 256 / (7 * (Ad * kδ0) ^ 2) := selfSimilarTau_rpow4 hAd_pos hk0_pos
  have hτ4_lo : (206 / 100 : ℝ) ^ 4 < τ ^ 4 := by
    rw [hτ4, hAd]; norm_num [kδ0]
  have hτ4_hi : τ ^ 4 < (2065 / 1000 : ℝ) ^ 4 := by
    rw [hτ4, hAd]; norm_num [kδ0]
  have hτ_lo : (206 / 100 : ℝ) < τ :=
    (pow_lt_pow_iff_left₀ (by norm_num) hτ_pos.le (by norm_num : (4 : ℕ) ≠ 0)).mp hτ4_lo
  have hτ_hi : τ < 2065 / 1000 :=
    (pow_lt_pow_iff_left₀ hτ_pos.le (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)).mp hτ4_hi
  refine ⟨hAd, hb0, ?_, ⟨hτ_lo, hτ_hi⟩, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  rw [hb0]
  norm_num

end

end Papers.arxiv_2512_08295
