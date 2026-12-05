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

public import Papers.arxiv_2512_08295.KineticTheory
public import Papers.arxiv_2512_08295.PhaseSpaceMoments
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spatial Envelope, Spectral Intensity, and Energy Scaling for Linearized Phase-Space Density

Formalizes the marginal spatial intensity envelope, spectral intensity, and total
electromagnetic pulse energy (`U`) from Section 2.2.2 of
Beri et al., "Photon Phase-Space Dynamics in a Plasma Wakefield Accelerator" (`arXiv:2512.08295v1`),
for the characteristic-evolved linearized photon phase-space density `linPhotonDensity`.

## Main declarations

- `Papers.arxiv_2512_08295.linPulseEnvelopeNormSq`: Normalized spatial intensity envelope
  `|E(Δξ, k_δ) / E_0|^2`.
- `Papers.arxiv_2512_08295.linPulseSpectrumNormSq`: Normalized spectral intensity
  `|Ê(Δk, k_δ) / E_0|^2`.
- `Papers.arxiv_2512_08295.pulseEnvelopeSq1D_linPhotonDensity_eq`: Exact spatial marginal
  integral identity recovering `‖E_0‖^2 * linPulseEnvelopeNormSq`.
- `Papers.arxiv_2512_08295.pulseSpectrumSq1D_linPhotonDensity_eq`: Exact spectral marginal
  integral identity recovering `‖E_0‖^2 * linPulseSpectrumNormSq`.
- `Papers.arxiv_2512_08295.totalPulseEnergy1D_linPhotonDensity`: Total pulse energy
  `U = (√π |E_0|^2 τ / 4) (k_δ / k_{δ0})` under the ultrarelativistic dispersion `ω(k) ≈ k`.

## Source correspondence

- `linPulseEnvelopeNormSq`, `pulseEnvelopeSq1D_linPhotonDensity_eq`:
  Section 2.2.2.
- `linPulseSpectrumNormSq`, `pulseSpectrumSq1D_linPhotonDensity_eq`:
  Section 2.2.2.
- `totalPulseEnergy1D_linPhotonDensity`:
  Section 2.2.2 (total pulse energy `U = √π |E_0|^2 τ / 4 × k_δ / k_{δ0}`).

## Formalization Notes

None in this module (uses the conditional-variance `linPhotonDensity` from
`Papers.arxiv_2512_08295.PhaseSpaceMoments`).
-/

namespace Papers.arxiv_2512_08295

public section

private theorem marginal_integral_shifted_gaussian (a μ : ℝ) :
    ∫ x : ℝ, Real.exp (-a * (x - μ) ^ 2) = Real.sqrt (Real.pi / a) := by
  rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) μ,
    integral_gaussian a]

private theorem marginal_integral_mul_gaussian_eq_zero (a : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2) = 0 := by
  have hneg : (∫ x : ℝ, (-x) * Real.exp (-a * (-x) ^ 2)) =
      ∫ x : ℝ, x * Real.exp (-a * x ^ 2) :=
    MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2)) _
  have hodd : (∫ x : ℝ, (-x) * Real.exp (-a * (-x) ^ 2)) =
      -(∫ x : ℝ, x * Real.exp (-a * x ^ 2)) := by
    have hfun : (fun x : ℝ ↦ (-x) * Real.exp (-a * (-x) ^ 2)) =
        fun x : ℝ ↦ -(x * Real.exp (-a * x ^ 2)) := by ext x; ring
    rw [hfun, MeasureTheory.integral_neg]
  linarith

private theorem marginal_integral_shifted_mul_gaussian {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * (x - μ) ^ 2) = μ * Real.sqrt (Real.pi / a) := by
  have hsub :
      (∫ x : ℝ, x * Real.exp (-a * (x - μ) ^ 2)) =
        ∫ u : ℝ, (u + μ) * Real.exp (-a * u ^ 2) := by
    have h := MeasureTheory.integral_add_right_eq_self
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (fun u : ℝ ↦ (u + μ) * Real.exp (-a * u ^ 2)) (-μ)
    simpa [sub_eq_add_neg] using h
  rw [hsub]
  have hsplit : (fun u : ℝ ↦ (u + μ) * Real.exp (-a * u ^ 2)) =
      fun u : ℝ ↦ u * Real.exp (-a * u ^ 2) + μ * Real.exp (-a * u ^ 2) := by
    ext u; ring
  rw [hsplit, MeasureTheory.integral_add (integrable_mul_exp_neg_mul_sq ha)
    ((integrable_exp_neg_mul_sq ha).const_mul μ),
    marginal_integral_mul_gaussian_eq_zero a, MeasureTheory.integral_const_mul,
    integral_gaussian a, zero_add]

/-- Normalized spatial intensity envelope `|E(Δξ, k_δ) / E_0|^2`. -/
noncomputable def linPulseEnvelopeNormSq (Ad kδ0 τ b0 Δξ kδ : ℝ) : ℝ :=
  Real.sqrt ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ) * (kδ / kδ0) *
    Real.exp (-Δξ ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ))

/-- Definitional expansion of `linPulseEnvelopeNormSq`. -/
theorem linPulseEnvelopeNormSq_def (Ad kδ0 τ b0 Δξ kδ : ℝ) :
    linPulseEnvelopeNormSq Ad kδ0 τ b0 Δξ kδ =
      Real.sqrt ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ) * (kδ / kδ0) *
        Real.exp (-Δξ ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) := by rfl

/-- Normalized spectral intensity `|Ê(Δk, k_δ) / E_0|^2`. -/
noncomputable def linPulseSpectrumNormSq (Ad kδ0 τ b0 Δk kδ : ℝ) : ℝ :=
  Real.sqrt ((τ ^ 2 / 8) / linVarianceK Ad kδ0 τ b0 kδ) * (kδ / kδ0) *
    Real.exp (-Δk ^ 2 / (2 * linVarianceK Ad kδ0 τ b0 kδ))

/-- Definitional expansion of `linPulseSpectrumNormSq`. -/
theorem linPulseSpectrumNormSq_def (Ad kδ0 τ b0 Δk kδ : ℝ) :
    linPulseSpectrumNormSq Ad kδ0 τ b0 Δk kδ =
      Real.sqrt ((τ ^ 2 / 8) / linVarianceK Ad kδ0 τ b0 kδ) * (kδ / kδ0) *
        Real.exp (-Δk ^ 2 / (2 * linVarianceK Ad kδ0 τ b0 kδ)) := by rfl

private theorem marginal_prefactor_simplify (E0 : ℂ) {hbar kδ0 τ kδ v : ℝ}
    (hh : hbar ≠ 0) (hk0 : 0 < kδ0) (hk : 0 < kδ) (hτ : 0 < τ) (hv : 0 < v) :
    ((1 / (8 * hbar)) * (2 / kδ))⁻¹ *
        (((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
          Real.sqrt (Real.pi / (2 * v))) / (2 * Real.pi)) =
      ‖E0‖ ^ 2 * (Real.sqrt ((τ ^ 2 / 8) / v) * (kδ / kδ0)) := by
  have h1 : Real.sqrt Real.pi * Real.sqrt (Real.pi / (2 * v)) =
      Real.pi * Real.sqrt (1 / (2 * v)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le,
      show Real.pi * (Real.pi / (2 * v)) = Real.pi ^ 2 * (1 / (2 * v)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : τ * Real.sqrt (1 / (2 * v)) = 2 * Real.sqrt ((τ ^ 2 / 8) / v) := by
    calc τ * Real.sqrt (1 / (2 * v))
        = Real.sqrt (τ ^ 2) * Real.sqrt (1 / (2 * v)) := by rw [Real.sqrt_sq hτ.le]
      _ = Real.sqrt (4 * ((τ ^ 2 / 8) / v)) := by
          rw [← Real.sqrt_mul (sq_nonneg τ)]; congr 1; ring
      _ = 2 * Real.sqrt ((τ ^ 2 / 8) / v) := by
          rw [Real.sqrt_mul (by norm_num), hsqrt4]
  calc ((1 / (8 * hbar)) * (2 / kδ))⁻¹ *
        (((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
          Real.sqrt (Real.pi / (2 * v))) / (2 * Real.pi))
      = ‖E0‖ ^ 2 * (kδ / kδ0) * (τ * (Real.sqrt Real.pi * Real.sqrt (Real.pi / (2 * v)))) /
          (2 * Real.pi) := by field_simp [hh, hk0.ne', hk.ne', Real.pi_ne_zero]; ring
    _ = ‖E0‖ ^ 2 * (kδ / kδ0) * (Real.pi * (τ * Real.sqrt (1 / (2 * v)))) / (2 * Real.pi) := by
        rw [h1]; ring
    _ = ‖E0‖ ^ 2 * (Real.sqrt ((τ ^ 2 / 8) / v) * (kδ / kδ0)) := by
        rw [h2]; field_simp [Real.pi_ne_zero]

/-- Closed-form 1D Wigner distribution of any shifted linearly chirped Gaussian pulse
`E(x) = E_eff exp(-2 x^2 / τ_eff^2 + i (kδ_c x + (1/2) b x^2))`, valid for all `kδ_c : ℝ`. -/
theorem wignerDist1D_chirpedGaussianField1D (E : ℂ) {τ : ℝ} (hτ : 0 < τ)
    (kδ_c b Δξ k : ℝ) :
    wignerDist1D (chirpedGaussianField1D E τ kδ_c b) Δξ k =
      ((Real.sqrt Real.pi * τ * ‖E‖ ^ 2 *
          Real.exp (-Δξ ^ 2 / (τ / 2) ^ 2) *
          Real.exp (-(k - kδ_c - b * Δξ) ^ 2 / (2 / τ) ^ 2) : ℝ) : ℂ) := by
  rw [wignerDist1D_def]
  have hb_re : (0 : ℝ) < ((1 / τ ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have hker : ∀ s : ℝ,
      chirpedGaussianField1D E τ kδ_c b (Δξ - s / 2) *
          star (chirpedGaussianField1D E τ kδ_c b (Δξ + s / 2)) *
          Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
        (((‖E‖ ^ 2 * Real.exp (-Δξ ^ 2 / (τ / 2) ^ 2) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((k - kδ_c - b * Δξ : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
    intro s
    simp only [chirpedGaussianField1D_def, star_mul, Complex.star_def, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ
            ((((-2 * (Δξ + s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((kδ_c * (Δξ + s / 2) +
                (1 / 2 : ℝ) * b * (Δξ + s / 2) ^ 2 : ℝ) : ℂ))) =
          (((-2 * (Δξ + s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) -
            Complex.I * ((kδ_c * (Δξ + s / 2) +
              (1 / 2 : ℝ) * b * (Δξ + s / 2) ^ 2 : ℝ) : ℂ)) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, neg_mul]
      ring
    have hre : (-2 * (Δξ - s / 2) ^ 2 / τ ^ 2) + (-2 * (Δξ + s / 2) ^ 2 / τ ^ 2) =
        (-Δξ ^ 2 / (τ / 2) ^ 2) + (-(1 / τ ^ 2) * s ^ 2) := by
      field_simp [hτ.ne']; ring
    have him : (kδ_c * (Δξ - s / 2) + (1 / 2 : ℝ) * b * (Δξ - s / 2) ^ 2) -
        (kδ_c * (Δξ + s / 2) + (1 / 2 : ℝ) * b * (Δξ + s / 2) ^ 2) + k * s =
        (k - kδ_c - b * Δξ) * s := by ring
    have hexp_prod :
        Complex.exp (((-Δξ ^ 2 / (τ / 2) ^ 2 : ℝ) : ℂ) +
            (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
              Complex.I * ((k - kδ_c - b * Δξ : ℝ) : ℂ) * (s : ℂ))) =
          Complex.exp ((-Δξ ^ 2 / (τ / 2) ^ 2 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((k - kδ_c - b * Δξ : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
      rw [Complex.exp_add, Complex.exp_add, mul_comm (Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * _))]
    rw [hconj]
    calc E * Complex.exp (((-2 * (Δξ - s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((kδ_c * (Δξ - s / 2) +
                (1 / 2 : ℝ) * b * (Δξ - s / 2) ^ 2 : ℝ) : ℂ)) *
            (Complex.exp (((-2 * (Δξ + s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) -
              Complex.I * ((kδ_c * (Δξ + s / 2) +
                (1 / 2 : ℝ) * b * (Δξ + s / 2) ^ 2 : ℝ) : ℂ)) *
              starRingEnd ℂ E) *
            Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))
        = (E * starRingEnd ℂ E) *
            (Complex.exp (((-2 * (Δξ - s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((kδ_c * (Δξ - s / 2) +
                (1 / 2 : ℝ) * b * (Δξ - s / 2) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (((-2 * (Δξ + s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) -
                Complex.I * ((kδ_c * (Δξ + s / 2) +
                  (1 / 2 : ℝ) * b * (Δξ + s / 2) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) := by ring
      _ = ((‖E‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp ((((-2 * (Δξ - s / 2) ^ 2 / τ ^ 2) +
                (-2 * (Δξ + s / 2) ^ 2 / τ ^ 2) : ℝ) : ℂ) +
              Complex.I * (((kδ_c * (Δξ - s / 2) + (1 / 2 : ℝ) * b * (Δξ - s / 2) ^ 2) -
                (kδ_c * (Δξ + s / 2) + (1 / 2 : ℝ) * b * (Δξ + s / 2) ^ 2) + k * s : ℝ) : ℂ)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = ((‖E‖ ^ 2 : ℝ) : ℂ) *
            (Complex.exp ((-Δξ ^ 2 / (τ / 2) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((k - kδ_c - b * Δξ : ℝ) : ℂ) * (s : ℂ)) *
                Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2))) := by
          rw [hre, him, ← hexp_prod]; congr 2; push_cast; ring
      _ = (((‖E‖ ^ 2 * Real.exp (-Δξ ^ 2 / (τ / 2) ^ 2) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((k - kδ_c - b * Δξ : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
          rw [← Complex.ofReal_exp, Complex.ofReal_mul]; ring
  simp_rw [hker]
  rw [MeasureTheory.integral_const_mul,
    fourierIntegral_gaussian hb_re ((k - kδ_c - b * Δξ : ℝ) : ℂ)]
  have hcpow :
      ((Real.pi : ℂ) / ((1 / τ ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt Real.pi * τ : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((1 / τ ^ 2 : ℝ) : ℂ) = ((Real.pi * τ ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hτ.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hτ.le]
  have hexp_c :
      Complex.exp (-((k - kδ_c - b * Δξ : ℝ) : ℂ) ^ 2 / (4 * ((1 / τ ^ 2 : ℝ) : ℂ))) =
        ((Real.exp (-(k - kδ_c - b * Δξ) ^ 2 / (2 / τ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hτ.ne']; ring
  rw [hcpow, hexp_c, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; ring

/-- Exact electric-field representation of `linPhotonDensity`: the time-dependent linearized
phase-space density coincides identically with `photonDensity1D` of a compressed, amplified,
linearly chirped Gaussian electric field centered at `(ξ_δ, k_{δc})` with effective duration
`τ_eff = √(8 ⟨Δξ^2⟩)` and amplitude scale `c = √(√((τ^2 / 8) / ⟨Δξ^2⟩) (k_δ / k_{δ0}))`. -/
theorem linPhotonDensity_eq_scaled_chirped_photonDensity (E0 : ℂ) (hbar : ℝ)
    {Ad kδ0 τ kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : 0 < τ)
    (hk : 0 < kδ) (b0 ξδ kδ_c : ℝ) :
    let vξ := linVarianceXi Ad kδ0 τ b0 kδ
    let b := linChirpCoeff Ad kδ0 τ b0 kδ
    let τ_eff := Real.sqrt (8 * vξ)
    let c := Real.sqrt (Real.sqrt ((τ ^ 2 / 8) / vξ) * (kδ / kδ0))
    let E_eff := E0 * (c : ℂ)
    ∀ ξ k : ℝ,
      linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ_c) kδ =
        photonDensity1D hbar (2 / kδ)
          (fun x ↦ chirpedGaussianField1D E_eff τ_eff kδ_c b (x - ξδ)) ξ k := by
  intro vξ b τ_eff c E_eff ξ k
  have hvξ_pos : 0 < vξ := linVarianceXi_pos hAd hk0 hτ.ne' b0 hk
  have hvξ_ne : vξ ≠ 0 := hvξ_pos.ne'
  have hτ_eff_pos : 0 < τ_eff := Real.sqrt_pos.mpr (by positivity)
  have hτ_eff_sq : τ_eff ^ 2 = 8 * vξ := Real.sq_sqrt (by positivity)
  have hE_eff_sq : ‖E_eff‖ ^ 2 =
      ‖E0‖ ^ 2 * (Real.sqrt ((τ ^ 2 / 8) / vξ) * (kδ / kδ0)) := by
    dsimp only [E_eff, c]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hshift_wig :
      wignerDist1D (fun x ↦ chirpedGaussianField1D E_eff τ_eff kδ_c b (x - ξδ)) ξ k =
        wignerDist1D (chirpedGaussianField1D E_eff τ_eff kδ_c b) (ξ - ξδ) k := by
    rw [wignerDist1D_def, wignerDist1D_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    ring_nf
  rw [photonDensity1D_def, hshift_wig,
    wignerDist1D_chirpedGaussianField1D E_eff hτ_eff_pos kδ_c b (ξ - ξδ) k,
    Complex.ofReal_re, linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ.ne' hk b0]
  dsimp only [vξ, b] at *
  have hexp1 : -(ξ - ξδ) ^ 2 / (τ_eff / 2) ^ 2 = -(ξ - ξδ) ^ 2 / (2 * vξ) := by
    rw [div_pow, hτ_eff_sq]; ring
  have hexp2 : -(k - kδ_c - b * (ξ - ξδ)) ^ 2 / (2 / τ_eff) ^ 2 =
      -(2 * vξ) * ((k - kδ_c) - b * (ξ - ξδ)) ^ 2 := by
    rw [div_pow, hτ_eff_sq]
    field_simp [hvξ_ne]
    ring
  have hτ_prod : τ_eff * Real.sqrt ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ) = τ := by
    dsimp only [τ_eff, vξ]
    rw [← Real.sqrt_mul (by positivity),
      show 8 * linVarianceXi Ad kδ0 τ b0 kδ * ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ) =
        τ ^ 2 by field_simp [hvξ_ne],
      Real.sqrt_sq hτ.le]
  rw [hexp1, hexp2, hE_eff_sq]
  by_cases hh : hbar = 0
  · simp [hh]
  · have hpref :
        (1 / (8 * hbar)) * (2 / kδ) *
            (Real.sqrt Real.pi * τ_eff *
              (‖E0‖ ^ 2 * (Real.sqrt ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ) *
                (kδ / kδ0)))) =
          Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0) := by
      calc (1 / (8 * hbar)) * (2 / kδ) *
              (Real.sqrt Real.pi * τ_eff *
                (‖E0‖ ^ 2 * (Real.sqrt ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ) *
                  (kδ / kδ0))))
          = (1 / (8 * hbar)) * (2 / kδ) *
              (Real.sqrt Real.pi * ‖E0‖ ^ 2 * (kδ / kδ0) *
                (τ_eff * Real.sqrt ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ))) := by ring
        _ = (1 / (8 * hbar)) * (2 / kδ) *
              (Real.sqrt Real.pi * ‖E0‖ ^ 2 * (kδ / kδ0) * τ) := by rw [hτ_prod]
        _ = Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0) := by
              field_simp [hh, hk.ne', hk0.ne']; ring
    calc Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0) *
            Real.exp (-(ξ - ξδ) ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) *
            Real.exp (-(2 * linVarianceXi Ad kδ0 τ b0 kδ) *
              (k - kδ_c - linChirpCoeff Ad kδ0 τ b0 kδ * (ξ - ξδ)) ^ 2)
        = (1 / (8 * hbar)) * (2 / kδ) *
            (Real.sqrt Real.pi * τ_eff *
              (‖E0‖ ^ 2 * (Real.sqrt ((τ ^ 2 / 8) / linVarianceXi Ad kδ0 τ b0 kδ) *
                (kδ / kδ0)))) *
            Real.exp (-(ξ - ξδ) ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) *
            Real.exp (-(2 * linVarianceXi Ad kδ0 τ b0 kδ) *
              (k - kδ_c - linChirpCoeff Ad kδ0 τ b0 kδ * (ξ - ξδ)) ^ 2) := by rw [hpref]
      _ = _ := by ring

/-- Exact spatial intensity marginal identity: integrating
`linPhotonDensity` over `dk / (2π)` recovers `‖E_0‖^2 * linPulseEnvelopeNormSq`. -/
theorem pulseEnvelopeSq1D_linPhotonDensity_eq (E0 : ℂ) {hbar Ad kδ0 τ kδ : ℝ}
    (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : 0 < τ) (hk : 0 < kδ)
    (b0 ξδ kδ_c ξ : ℝ) :
    pulseEnvelopeSq1D hbar (2 / kδ)
        (fun x k ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (x - ξδ) (k - kδ_c) kδ) ξ =
      ‖E0‖ ^ 2 * linPulseEnvelopeNormSq Ad kδ0 τ b0 (ξ - ξδ) kδ := by
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ.ne' b0 hk
  rw [pulseEnvelopeSq1D_def, MeasureTheory.integral_div]
  have hshift :
      (∫ k : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ_c) kδ) =
        ∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) Δk kδ :=
    MeasureTheory.integral_sub_right_eq_self
      (fun Δk : ℝ ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) Δk kδ) kδ_c
  rw [hshift, linPhotonDensity_inner_integral E0 hbar Ad kδ0 τ b0 kδ hAd hk0 hτ.ne' hk (ξ - ξδ),
    linPulseEnvelopeNormSq_def]
  calc ((1 / (8 * hbar)) * (2 / kδ))⁻¹ *
        ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0) *
            Real.sqrt (Real.pi / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) *
            Real.exp (-(ξ - ξδ) ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ))) /
          (2 * Real.pi))
      = (((1 / (8 * hbar)) * (2 / kδ))⁻¹ *
          (((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * linVarianceXi Ad kδ0 τ b0 kδ))) / (2 * Real.pi))) *
          Real.exp (-(ξ - ξδ) ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) := by ring
    _ = ‖E0‖ ^ 2 *
          (Real.sqrt (τ ^ 2 / 8 / linVarianceXi Ad kδ0 τ b0 kδ) * (kδ / kδ0) *
            Real.exp (-(ξ - ξδ) ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ))) := by
        rw [marginal_prefactor_simplify E0 hh hk0 hk hτ hvξ_pos]; ring

/-- Exact spectral intensity marginal identity: integrating
`linPhotonDensity` over `dx / (2π)` recovers `‖E_0‖^2 * linPulseSpectrumNormSq`. -/
theorem pulseSpectrumSq1D_linPhotonDensity_eq (E0 : ℂ) {hbar Ad kδ0 τ kδ : ℝ}
    (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : 0 < τ) (hk : 0 < kδ)
    (b0 ξδ kδ_c k : ℝ) :
    pulseSpectrumSq1D hbar (2 / kδ)
        (fun x q ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (x - ξδ) (q - kδ_c) kδ) k =
      ‖E0‖ ^ 2 * linPulseSpectrumNormSq Ad kδ0 τ b0 (k - kδ_c) kδ := by
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ.ne' b0 hk
  have hvk_pos := linVarianceK_pos hAd hk0 hτ.ne' b0 hk
  have hdet := linGeneralizedVariance_eq hAd hk0 hτ.ne' b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set vk := linVarianceK Ad kδ0 τ b0 kδ
  set cξk := linCovarianceXiK Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  set Δk := k - kδ_c
  have hquad : ∀ Δξ : ℝ,
      -(Δξ ^ 2 / (2 * vξ)) - (2 * vξ) * (Δk - b * Δξ) ^ 2 =
        -(Δk ^ 2 / (2 * vk)) - (2 * vk) * (Δξ - (cξk / vk) * Δk) ^ 2 := by
    intro Δξ
    rw [show b = cξk / vξ from linChirpCoeff_def Ad kδ0 τ b0 kδ]
    field_simp [hvξ_pos.ne', hvk_pos.ne']
    have h4 : 4 * cξk ^ 2 = 4 * vξ * vk - 1 := by linarith [hdet]
    calc (-Δξ ^ 2 - 2 ^ 2 * (vξ * Δk - Δξ * cξk) ^ 2) * vk
        = -(vk * (1 + 4 * cξk ^ 2) * Δξ ^ 2 - 8 * vξ * vk * cξk * Δξ * Δk +
            4 * vξ ^ 2 * vk * Δk ^ 2) := by ring
      _ = -(vk * (4 * vξ * vk) * Δξ ^ 2 - 8 * vξ * vk * cξk * Δξ * Δk +
            vξ * (4 * vξ * vk) * Δk ^ 2) := by rw [h4]; ring
      _ = -(4 * vξ * vk ^ 2 * Δξ ^ 2 - 8 * vξ * vk * cξk * Δξ * Δk +
            vξ * (1 + 4 * cξk ^ 2) * Δk ^ 2) := by rw [h4]; ring
      _ = vξ * (-Δk ^ 2 - 2 ^ 2 * (Δξ * vk - Δk * cξk) ^ 2) := by ring
  rw [pulseSpectrumSq1D_def, MeasureTheory.integral_div]
  have hshift :
      (∫ x : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 (x - ξδ) Δk kδ) =
        ∫ Δξ : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ :=
    MeasureTheory.integral_sub_right_eq_self
      (fun Δξ : ℝ ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) ξδ
  have hfn :
      (fun Δξ : ℝ ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        fun Δξ : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.exp (-Δk ^ 2 / (2 * vk))) *
          Real.exp (-(2 * vk) * (Δξ - (cξk / vk) * Δk) ^ 2) := by
    ext Δξ
    rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ.ne' hk b0 Δξ Δk,
      mul_assoc, ← Real.exp_add, show -Δξ ^ 2 / (2 * vξ) + -(2 * vξ) * (Δk - b * Δξ) ^ 2 =
        -(Δξ ^ 2 / (2 * vξ)) - (2 * vξ) * (Δk - b * Δξ) ^ 2 by ring,
      hquad Δξ, sub_eq_add_neg, Real.exp_add,
      show -(Δk ^ 2 / (2 * vk)) = -Δk ^ 2 / (2 * vk) by ring,
      show -(2 * vk * (Δξ - cξk / vk * Δk) ^ 2) = -(2 * vk) * (Δξ - cξk / vk * Δk) ^ 2 by ring]
    ring
  rw [hshift, hfn, MeasureTheory.integral_const_mul,
    marginal_integral_shifted_gaussian (2 * vk) ((cξk / vk) * Δk), linPulseSpectrumNormSq_def]
  calc ((1 / (8 * hbar)) * (2 / kδ))⁻¹ *
        ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0) * Real.exp (-Δk ^ 2 / (2 * vk)) *
            Real.sqrt (Real.pi / (2 * vk))) / (2 * Real.pi))
      = (((1 / (8 * hbar)) * (2 / kδ))⁻¹ *
          (((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vk))) / (2 * Real.pi))) * Real.exp (-Δk ^ 2 / (2 * vk)) := by
          ring
    _ = ‖E0‖ ^ 2 * (Real.sqrt (τ ^ 2 / 8 / vk) * (kδ / kδ0) * Real.exp (-Δk ^ 2 / (2 * vk))) := by
          rw [marginal_prefactor_simplify E0 hh hk0 hk hτ hvk_pos]; ring

private theorem linPhotonDensity_integrable_k (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 Δξ shift : ℝ) :
    MeasureTheory.Integrable
      (fun k : ℝ ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ (k - shift) kδ) := by
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  have hfn :
      (fun k : ℝ ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ (k - shift) kδ) =
        fun k : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.exp (-Δξ ^ 2 / (2 * vξ))) *
          Real.exp (-(2 * vξ) * (k - (shift + b * Δξ)) ^ 2) := by
    ext k
    rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ hk b0 Δξ (k - shift),
      show k - shift - b * Δξ = k - (shift + b * Δξ) by ring]
  rw [hfn]
  simpa [sub_eq_add_neg, neg_mul] using
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * vξ)).comp_add_right
      (-(shift + b * Δξ))).const_mul _

private theorem linPhotonDensity_mul_k_integrable (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 Δξ shift : ℝ) :
    MeasureTheory.Integrable
      (fun k : ℝ ↦ k * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ (k - shift) kδ) := by
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  set c := shift + b * Δξ
  have hfn :
      (fun k : ℝ ↦ k * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ (k - shift) kδ) =
        fun k : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.exp (-Δξ ^ 2 / (2 * vξ))) *
          ((k - c) * Real.exp (-(2 * vξ) * (k - c) ^ 2) +
            c * Real.exp (-(2 * vξ) * (k - c) ^ 2)) := by
    ext k
    rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ hk b0 Δξ (k - shift),
      show k - shift - b * Δξ = k - c by dsimp only [c]; ring]
    ring
  rw [hfn]
  have ha_pos : 0 < 2 * vξ := by positivity
  have h1 : MeasureTheory.Integrable
      (fun k : ℝ ↦ (k - c) * Real.exp (-(2 * vξ) * (k - c) ^ 2)) := by
    simpa [sub_eq_add_neg, neg_mul] using (integrable_mul_exp_neg_mul_sq ha_pos).comp_add_right (-c)
  have h2 : MeasureTheory.Integrable
      (fun k : ℝ ↦ c * Real.exp (-(2 * vξ) * (k - c) ^ 2)) := by
    simpa [sub_eq_add_neg, neg_mul] using
      ((integrable_exp_neg_mul_sq ha_pos).comp_add_right (-c)).const_mul c
  exact (h1.add h2).const_mul _

private theorem linPhotonDensity_inner_mul_k (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 Δξ : ℝ) :
    (∫ Δk : ℝ, Δk * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
      (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
        linChirpCoeff Ad kδ0 τ b0 kδ *
        Real.sqrt (Real.pi / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) *
        (Δξ * Real.exp (-(1 / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) * Δξ ^ 2)) := by
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  have hfn :
      (fun Δk : ℝ ↦ Δk * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        fun Δk : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.exp (-Δξ ^ 2 / (2 * vξ))) *
          (Δk * Real.exp (-(2 * vξ) * (Δk - b * Δξ) ^ 2)) := by
    ext Δk
    rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ hk b0 Δξ Δk]
    ring
  rw [hfn, MeasureTheory.integral_const_mul,
    marginal_integral_shifted_mul_gaussian (by positivity : 0 < 2 * vξ) (b * Δξ),
    show -Δξ ^ 2 / (2 * vξ) = -(1 / (2 * vξ)) * Δξ ^ 2 by ring]
  ring

/-- Total electromagnetic pulse energy under the ultrarelativistic dispersion `ω(k) ≈ k`
(Section 2.2.2): `U = (√π |E_0|^2 τ / 4) (k_δ / k_{δ0})`. -/
theorem totalPulseEnergy1D_linPhotonDensity (E0 : ℂ) {hbar Ad kδ0 τ kδ : ℝ}
    (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (b0 ξδ : ℝ) :
    totalPulseEnergy1D hbar (fun _ k ↦ k)
        (fun ξ k ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ) =
      (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / 4) * (kδ / kδ0) := by
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  have hinner : ∀ ξ : ℝ,
      (∫ k : ℝ, k * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ / (2 * Real.pi)) =
        (kδ * (∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) Δk kδ) +
          (∫ Δk : ℝ, Δk * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) Δk kδ)) /
          (2 * Real.pi) := by
    intro ξ
    rw [MeasureTheory.integral_div]
    congr 1
    have hsplit :
        (fun k : ℝ ↦ k * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ) =
          fun k : ℝ ↦ kδ * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ +
            (k - kδ) * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ := by
      ext k; ring
    have hint_k := linPhotonDensity_integrable_k E0 hbar hAd hk0 hτ hk b0 (ξ - ξδ) kδ
    have hint_dk : MeasureTheory.Integrable
        (fun k : ℝ ↦ (k - kδ) * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ) := by
      have hfn :
          (fun k : ℝ ↦ (k - kδ) * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ) =
            fun k : ℝ ↦ k * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ -
              kδ * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) (k - kδ) kδ := by
        ext k; ring
      rw [hfn]
      exact (linPhotonDensity_mul_k_integrable E0 hbar hAd hk0 hτ hk b0 (ξ - ξδ) kδ).sub
        (hint_k.const_mul kδ)
    rw [hsplit, MeasureTheory.integral_add (hint_k.const_mul kδ) hint_dk,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun Δk : ℝ ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) Δk kδ) kδ,
      MeasureTheory.integral_sub_right_eq_self
        (fun Δk : ℝ ↦ Δk * linPhotonDensity E0 hbar Ad kδ0 τ b0 (ξ - ξδ) Δk kδ) kδ]
  have houter_eval : ∀ Δξ : ℝ,
      (kδ * (∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) +
          (∫ Δk : ℝ, Δk * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ)) / (2 * Real.pi) =
        ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vξ)) / (2 * Real.pi)) *
          (kδ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2) +
            b * (Δξ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2))) := by
    intro Δξ
    rw [linPhotonDensity_inner_integral E0 hbar Ad kδ0 τ b0 kδ hAd hk0 hτ hk Δξ,
      linPhotonDensity_inner_mul_k E0 hbar hAd hk0 hτ hk b0 Δξ,
      show -Δξ ^ 2 / (2 * vξ) = -(1 / (2 * vξ)) * Δξ ^ 2 by ring]
    ring
  rw [totalPulseEnergy1D_def]
  simp_rw [hinner, houter_eval]
  have hshift_outer :
      (∫ ξ : ℝ,
        ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vξ)) / (2 * Real.pi)) *
          (kδ * Real.exp (-(1 / (2 * vξ)) * (ξ - ξδ) ^ 2) +
            b * ((ξ - ξδ) * Real.exp (-(1 / (2 * vξ)) * (ξ - ξδ) ^ 2)))) =
        ∫ Δξ : ℝ,
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
              Real.sqrt (Real.pi / (2 * vξ)) / (2 * Real.pi)) *
            (kδ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2) +
              b * (Δξ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2))) :=
    MeasureTheory.integral_sub_right_eq_self
      (fun Δξ : ℝ ↦
        ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vξ)) / (2 * Real.pi)) *
          (kδ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2) +
            b * (Δξ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2)))) ξδ
  have hxi_pos : 0 < 1 / (2 * vξ) := by positivity
  have hint_o1 : MeasureTheory.Integrable
      (fun Δξ : ℝ ↦ kδ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2)) :=
    (integrable_exp_neg_mul_sq hxi_pos).const_mul kδ
  have hint_o2 : MeasureTheory.Integrable
      (fun Δξ : ℝ ↦ b * (Δξ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2))) :=
    (integrable_mul_exp_neg_mul_sq hxi_pos).const_mul b
  rw [hshift_outer, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hint_o1 hint_o2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_gaussian (1 / (2 * vξ)),
    marginal_integral_mul_gaussian_eq_zero (1 / (2 * vξ)), mul_zero, add_zero]
  have hdiv : Real.pi / (1 / (2 * vξ)) = 2 * Real.pi * vξ := by field_simp [hvξ_pos.ne']
  have hsq : Real.sqrt (Real.pi / (2 * vξ)) * Real.sqrt (2 * Real.pi * vξ) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / (2 * vξ) * (2 * Real.pi * vξ) = Real.pi ^ 2 by field_simp [hvξ_pos.ne'],
      Real.sqrt_sq Real.pi_pos.le]
  rw [hdiv]
  calc 2 * hbar *
        ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0) *
            Real.sqrt (Real.pi / (2 * vξ)) / (2 * Real.pi)) *
          (kδ * Real.sqrt (2 * Real.pi * vξ)))
      = 2 * hbar * ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
          (Real.sqrt (Real.pi / (2 * vξ)) * Real.sqrt (2 * Real.pi * vξ)) * kδ /
          (2 * Real.pi)) := by ring
    _ = (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / 4) * (kδ / kδ0) := by
        rw [hsq]
        field_simp [hh, hk0.ne', Real.pi_ne_zero]

end

end Papers.arxiv_2512_08295
