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
public import Papers.arxiv_2512_08295.LinearTrajectories
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linearized Photon Phase-Space Density and Statistical Moments

Formalizes Section 2.2.2 and Appendix A of Beri et al., "Photon Phase-Space Dynamics in a Plasma
Wakefield Accelerator" (`arXiv:2512.08295v1`), including the initial linearly chirped Gaussian
electric field envelope and its Wigner phase-space density, the exact closed-form second moments
`⟨Δξ^2⟩`, `⟨Δk^2⟩`, and `⟨Δξ Δk⟩`, the generalized variance invariant `√|Σ| = 1/2`, the
characteristic-evolved phase-space density `N(Δξ, Δk, k_δ)`, and the exact 2D Gaussian moment
identities. (See `Papers.arxiv_2512_08295.PhaseSpaceMarginals` for the spatial envelope,
spectral intensity, and total pulse energy identities.)

## Main declarations

- `Papers.arxiv_2512_08295.chirpedGaussianField1D` / `fwhmDuration`: Initial linearly chirped
  Gaussian electric field envelope and FWHM relation `τ_FWHM = √(ln 2) τ`.
- `Papers.arxiv_2512_08295.initialPhotonDensity`: Initial Gaussian Wigner phase-space density
  `N_0(Δξ_0, Δk_0)`, derived from `photonDensity1D`.
- `Papers.arxiv_2512_08295.momentCoeffC1`–`momentCoeffC5`: Moment expansion coefficients
  `C_1, …, C_5` (–).
- `Papers.arxiv_2512_08295.linVarianceXi` / `linVarianceK` / `linCovarianceXiK` /
  `linChirpCoeff`: Exact second moments and linear chirp coefficient `b = ⟨Δξ Δk⟩ / ⟨Δξ^2⟩`.
- `Papers.arxiv_2512_08295.linGeneralizedVariance_eq`: Exact generalized variance invariant
  `⟨Δξ^2⟩ ⟨Δk^2⟩ - ⟨Δξ Δk⟩^2 = 1 / 4`.
- `Papers.arxiv_2512_08295.linPhotonDensity`: Characteristic-evolved phase-space density
  `N(Δξ, Δk, k_δ)` ( repaired with conditional variance `1 / (2 ⟨Δξ^2⟩)`),
  satisfying `linPhotonDensity = initialPhotonDensity ∘ linInvFlowMap`.
- `Papers.arxiv_2512_08295.phaseSpaceExpectation2D`: 2D phase-space expectation operator
   and exact moment identities (`integral_linPhotonDensity`,
  `phaseSpaceExpectation2D_one`, `phaseSpaceExpectation2D_xi`, `phaseSpaceExpectation2D_k`,
  `phaseSpaceExpectation2D_xi_sq`, `phaseSpaceExpectation2D_k_sq`,
  `phaseSpaceExpectation2D_xi_mul_k`).

## Source correspondence

- `chirpedGaussianField1D`, `fwhmDuration`, `normSq_chirpedGaussianField1D_half_fwhm`:
  Section 2.2.2 (initial electric field envelope and `τ_FWHM = √(ln 2) τ`).
- `initialPhotonDensity`, `photonDensity1D_chirpedGaussianField1D`:
  Section 2.2.2.
- `momentCoeffC1`–`momentCoeffC5`, `linVarianceXi`, `linVarianceK`, `linCovarianceXiK`,
  `linChirpCoeff`, `linGeneralizedVariance_eq`:
  Section 2.2.2 & Appendix A.
- `linPhotonDensity`, `linPhotonDensity_eq_initial_comp_invFlow`, `linPhotonDensity_self`,
  `linPhotonDensity_printed_eq19_counterexample`: Section 2.2.2.
- `phaseSpaceExpectation2D`, `integral_linPhotonDensity`, `phaseSpaceExpectation2D_one`,
  `phaseSpaceExpectation2D_xi`, `phaseSpaceExpectation2D_k`, `phaseSpaceExpectation2D_xi_sq`,
  `phaseSpaceExpectation2D_k_sq`, `phaseSpaceExpectation2D_xi_mul_k`:
  Appendix A.

## Formalization Notes

- In Eq. `(19)`, the denominator of `(Δk - b Δξ)^2` is printed as
  `2 ⟨Δk^2⟩` instead of the conditional variance
  `2 (⟨Δk^2⟩ - ⟨Δξ Δk⟩^2 / ⟨Δξ^2⟩) = 1 / (2 ⟨Δξ^2⟩)`. Whenever `b ≠ 0`, `2 ⟨Δk^2⟩` disagrees
  with `N_0` at `k_δ = k_{δ0}` (`linPhotonDensity_printed_eq19_counterexample`), whereas the
  conditional-variance denominator matches `N_0 ∘ Φ_{k_δ}^{-1}` identically
  (`linPhotonDensity_eq_initial_comp_invFlow`).
-/

namespace Papers.arxiv_2512_08295

public section

/-! ### Initial Chirped Gaussian Pulse and Wigner Phase-Space Density -/

/-- Initial linearly chirped Gaussian electric field envelope
`E_x(Δξ, z = 0) = E_0 exp(-2 Δξ^2 / τ^2 + i (k_{δ0} Δξ + (1/2) b_0 Δξ^2))`. -/
noncomputable def chirpedGaussianField1D (E0 : ℂ) (τ kδ0 b0 Δξ : ℝ) : ℂ :=
  E0 * Complex.exp
    (((-2 * Δξ ^ 2 / τ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((kδ0 * Δξ + (1 / 2 : ℝ) * b0 * Δξ ^ 2 : ℝ) : ℂ))

/-- Definitional expansion of `chirpedGaussianField1D`. -/
theorem chirpedGaussianField1D_def (E0 : ℂ) (τ kδ0 b0 Δξ : ℝ) :
    chirpedGaussianField1D E0 τ kδ0 b0 Δξ =
      E0 * Complex.exp
        (((-2 * Δξ ^ 2 / τ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((kδ0 * Δξ + (1 / 2 : ℝ) * b0 * Δξ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Full-width-at-half-maximum intensity duration `τ_FWHM = √(ln 2) τ`. -/
noncomputable def fwhmDuration (τ : ℝ) : ℝ :=
  Real.sqrt (Real.log 2) * τ

/-- Definitional expansion of `fwhmDuration`. -/
theorem fwhmDuration_def (τ : ℝ) :
    fwhmDuration τ = Real.sqrt (Real.log 2) * τ := by rfl

/-- At `Δξ = τ_FWHM / 2`, the intensity `‖E_x‖^2` equals half the peak intensity `‖E_0‖^2`. -/
theorem normSq_chirpedGaussianField1D_half_fwhm (E0 : ℂ) {τ : ℝ} (hτ : τ ≠ 0) (kδ0 b0 : ℝ) :
    ‖chirpedGaussianField1D E0 τ kδ0 b0 (fwhmDuration τ / 2)‖ ^ 2 = (1 / 2 : ℝ) * ‖E0‖ ^ 2 := by
  rw [chirpedGaussianField1D_def, norm_mul, mul_pow, Complex.norm_exp]
  have hre :
      ((((-2 * (fwhmDuration τ / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((kδ0 * (fwhmDuration τ / 2) +
          (1 / 2 : ℝ) * b0 * (fwhmDuration τ / 2) ^ 2 : ℝ) : ℂ))).re =
      -2 * (fwhmDuration τ / 2) ^ 2 / τ ^ 2 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
  rw [hre, ← Real.exp_nat_mul]
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp_arg : (2 : ℕ) * (-2 * (fwhmDuration τ / 2) ^ 2 / τ ^ 2) = -Real.log 2 := by
    dsimp [fwhmDuration]
    have hsq : Real.sqrt (Real.log 2) ^ 2 = Real.log 2 := Real.sq_sqrt hlog
    calc (2 : ℕ) * (-2 * (Real.sqrt (Real.log 2) * τ / 2) ^ 2 / τ ^ 2)
        = -(Real.sqrt (Real.log 2) ^ 2 * (τ ^ 2 / τ ^ 2)) := by push_cast; ring
      _ = -Real.log 2 := by rw [hsq, div_self (pow_ne_zero 2 hτ), mul_one]
  rw [hexp_arg, Real.exp_neg, Real.exp_log (by norm_num)]
  ring

/-- Initial Gaussian photon phase-space density `N_0(Δξ_0, Δk_0)`. -/
noncomputable def initialPhotonDensity (E0 : ℂ) (hbar τ kδ0 b0 Δξ0 Δk0 : ℝ) : ℝ :=
  (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
    Real.exp (-Δξ0 ^ 2 / (τ / 2) ^ 2) *
    Real.exp (-(Δk0 - b0 * Δξ0) ^ 2 / (2 / τ) ^ 2)

/-- Definitional expansion of `initialPhotonDensity`. -/
theorem initialPhotonDensity_def (E0 : ℂ) (hbar τ kδ0 b0 Δξ0 Δk0 : ℝ) :
    initialPhotonDensity E0 hbar τ kδ0 b0 Δξ0 Δk0 =
      (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
        Real.exp (-Δξ0 ^ 2 / (τ / 2) ^ 2) *
        Real.exp (-(Δk0 - b0 * Δξ0) ^ 2 / (2 / τ) ^ 2) := by rfl

/-- Exact Wigner transform derivation of : applying `photonDensity1D` with the
underdense dispersion derivative `∂D/∂ω = 2 / k_{δ0}` to `chirpedGaussianField1D` at wavenumber
`k_{δ0} + Δk_0` yields `initialPhotonDensity` identically. -/
theorem photonDensity1D_chirpedGaussianField1D (E0 : ℂ) (hbar : ℝ) {τ kδ0 : ℝ}
    (hτ : 0 < τ) (hk0 : kδ0 ≠ 0) (b0 Δξ0 Δk0 : ℝ) :
    photonDensity1D hbar (2 / kδ0) (chirpedGaussianField1D E0 τ kδ0 b0) Δξ0 (kδ0 + Δk0) =
      initialPhotonDensity E0 hbar τ kδ0 b0 Δξ0 Δk0 := by
  rw [photonDensity1D_def, wignerDist1D_def, initialPhotonDensity_def]
  have hb_re : (0 : ℝ) < ((1 / τ ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have hker : ∀ s : ℝ,
      chirpedGaussianField1D E0 τ kδ0 b0 (Δξ0 - s / 2) *
          star (chirpedGaussianField1D E0 τ kδ0 b0 (Δξ0 + s / 2)) *
          Complex.exp (Complex.I * ((kδ0 + Δk0 : ℝ) : ℂ) * (s : ℂ)) =
        (((‖E0‖ ^ 2 * Real.exp (-Δξ0 ^ 2 / (τ / 2) ^ 2) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((Δk0 - b0 * Δξ0 : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
    intro s
    simp only [chirpedGaussianField1D_def, star_mul, Complex.star_def, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ
            ((((-2 * (Δξ0 + s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((kδ0 * (Δξ0 + s / 2) +
                (1 / 2 : ℝ) * b0 * (Δξ0 + s / 2) ^ 2 : ℝ) : ℂ))) =
          (((-2 * (Δξ0 + s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) -
            Complex.I * ((kδ0 * (Δξ0 + s / 2) +
              (1 / 2 : ℝ) * b0 * (Δξ0 + s / 2) ^ 2 : ℝ) : ℂ)) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, neg_mul]
      ring
    rw [hconj]
    have hre_split :
        (-2 * (Δξ0 - s / 2) ^ 2 / τ ^ 2) + (-2 * (Δξ0 + s / 2) ^ 2 / τ ^ 2) =
          (-Δξ0 ^ 2 / (τ / 2) ^ 2) + (-(1 / τ ^ 2) * s ^ 2) := by
      field_simp [hτ.ne']
      ring
    have him_split :
        (kδ0 * (Δξ0 - s / 2) + (1 / 2 : ℝ) * b0 * (Δξ0 - s / 2) ^ 2) -
          (kδ0 * (Δξ0 + s / 2) + (1 / 2 : ℝ) * b0 * (Δξ0 + s / 2) ^ 2) +
          (kδ0 + Δk0) * s = (Δk0 - b0 * Δξ0) * s := by ring
    have hexp_prod :
        Complex.exp (((-Δξ0 ^ 2 / (τ / 2) ^ 2 : ℝ) : ℂ) +
            (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
              Complex.I * ((Δk0 - b0 * Δξ0 : ℝ) : ℂ) * (s : ℂ))) =
          Complex.exp ((-Δξ0 ^ 2 / (τ / 2) ^ 2 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((Δk0 - b0 * Δξ0 : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
      rw [Complex.exp_add, Complex.exp_add, mul_comm (Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * _))]
    calc E0 * Complex.exp (((-2 * (Δξ0 - s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((kδ0 * (Δξ0 - s / 2) +
                (1 / 2 : ℝ) * b0 * (Δξ0 - s / 2) ^ 2 : ℝ) : ℂ)) *
            (Complex.exp (((-2 * (Δξ0 + s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) -
              Complex.I * ((kδ0 * (Δξ0 + s / 2) +
                (1 / 2 : ℝ) * b0 * (Δξ0 + s / 2) ^ 2 : ℝ) : ℂ)) *
              starRingEnd ℂ E0) *
            Complex.exp (Complex.I * ((kδ0 + Δk0 : ℝ) : ℂ) * (s : ℂ))
        = (E0 * starRingEnd ℂ E0) *
            (Complex.exp (((-2 * (Δξ0 - s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((kδ0 * (Δξ0 - s / 2) +
                (1 / 2 : ℝ) * b0 * (Δξ0 - s / 2) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (((-2 * (Δξ0 + s / 2) ^ 2 / τ ^ 2 : ℝ) : ℂ) -
                Complex.I * ((kδ0 * (Δξ0 + s / 2) +
                  (1 / 2 : ℝ) * b0 * (Δξ0 + s / 2) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((kδ0 + Δk0 : ℝ) : ℂ) * (s : ℂ))) := by ring
      _ = ((‖E0‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp ((((-2 * (Δξ0 - s / 2) ^ 2 / τ ^ 2) +
                (-2 * (Δξ0 + s / 2) ^ 2 / τ ^ 2) : ℝ) : ℂ) +
              Complex.I * (((kδ0 * (Δξ0 - s / 2) + (1 / 2 : ℝ) * b0 * (Δξ0 - s / 2) ^ 2) -
                (kδ0 * (Δξ0 + s / 2) + (1 / 2 : ℝ) * b0 * (Δξ0 + s / 2) ^ 2) +
                (kδ0 + Δk0) * s : ℝ) : ℂ)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
      _ = ((‖E0‖ ^ 2 : ℝ) : ℂ) *
            (Complex.exp ((-Δξ0 ^ 2 / (τ / 2) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((Δk0 - b0 * Δξ0 : ℝ) : ℂ) * (s : ℂ)) *
                Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2))) := by
          rw [hre_split, him_split, ← hexp_prod]
          congr 2
          push_cast
          ring
      _ = (((‖E0‖ ^ 2 * Real.exp (-Δξ0 ^ 2 / (τ / 2) ^ 2) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((Δk0 - b0 * Δξ0 : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-((1 / τ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
          rw [← Complex.ofReal_exp, Complex.ofReal_mul]
          ring
  simp_rw [hker]
  rw [MeasureTheory.integral_const_mul, fourierIntegral_gaussian hb_re ((Δk0 - b0 * Δξ0 : ℝ) : ℂ)]
  have hcpow :
      ((Real.pi : ℂ) / ((1 / τ ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt Real.pi * τ : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((1 / τ ^ 2 : ℝ) : ℂ) = ((Real.pi * τ ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [hτ.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hτ.le]
  have hexp_c :
      Complex.exp (-((Δk0 - b0 * Δξ0 : ℝ) : ℂ) ^ 2 / (4 * ((1 / τ ^ 2 : ℝ) : ℂ))) =
        ((Real.exp (-(Δk0 - b0 * Δξ0) ^ 2 / (2 / τ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [hτ.ne']
    ring
  rw [hcpow, hexp_c, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp [hk0]
  ring

/-! ### Second Moments of the Linearized Phase-Space Density (Appendix A) -/

/-- Moment coefficient `C_1 = 128 + 4 τ^4 (2 b_0^2 + 3 A_d k_{δ0} b_0 + 2 A_d^2 k_{δ0}^2)`. -/
noncomputable def momentCoeffC1 (Ad kδ0 τ b0 : ℝ) : ℝ :=
  128 + 4 * τ ^ 4 * (2 * b0 ^ 2 + 3 * Ad * kδ0 * b0 + 2 * Ad ^ 2 * kδ0 ^ 2)

/-- Moment coefficient `C_2 = √7 τ^4 (4 A_d k_{δ0} b_0 + 3 A_d^2 k_{δ0}^2)`. -/
noncomputable def momentCoeffC2 (Ad kδ0 τ b0 : ℝ) : ℝ :=
  Real.sqrt 7 * τ ^ 4 * (4 * Ad * kδ0 * b0 + 3 * Ad ^ 2 * kδ0 ^ 2)

/-- Moment coefficient `C_3 = 128 + τ^4 (8 b_0^2 + 12 A_d k_{δ0} b_0 + A_d^2 k_{δ0}^2)`. -/
noncomputable def momentCoeffC3 (Ad kδ0 τ b0 : ℝ) : ℝ :=
  128 + τ ^ 4 * (8 * b0 ^ 2 + 12 * Ad * kδ0 * b0 + Ad ^ 2 * kδ0 ^ 2)

/-- Moment coefficient `C_4 = √7 (48 + τ^4 (3 b_0^2 + 4 A_d k_{δ0} b_0))`. -/
noncomputable def momentCoeffC4 (Ad kδ0 τ b0 : ℝ) : ℝ :=
  Real.sqrt 7 * (48 + τ ^ 4 * (3 * b0 ^ 2 + 4 * Ad * kδ0 * b0))

/-- Moment coefficient `C_5 = 16 + τ^4 (b_0^2 + 12 A_d k_{δ0} b_0 + 8 A_d^2 k_{δ0}^2)`. -/
noncomputable def momentCoeffC5 (Ad kδ0 τ b0 : ℝ) : ℝ :=
  16 + τ ^ 4 * (b0 ^ 2 + 12 * Ad * kδ0 * b0 + 8 * Ad ^ 2 * kδ0 ^ 2)

/-- Definitional expansion of `momentCoeffC1`. -/
theorem momentCoeffC1_def (Ad kδ0 τ b0 : ℝ) :
    momentCoeffC1 Ad kδ0 τ b0 =
      128 + 4 * τ ^ 4 * (2 * b0 ^ 2 + 3 * Ad * kδ0 * b0 + 2 * Ad ^ 2 * kδ0 ^ 2) := by rfl

/-- Definitional expansion of `momentCoeffC2`. -/
theorem momentCoeffC2_def (Ad kδ0 τ b0 : ℝ) :
    momentCoeffC2 Ad kδ0 τ b0 =
      Real.sqrt 7 * τ ^ 4 * (4 * Ad * kδ0 * b0 + 3 * Ad ^ 2 * kδ0 ^ 2) := by rfl

/-- Definitional expansion of `momentCoeffC3`. -/
theorem momentCoeffC3_def (Ad kδ0 τ b0 : ℝ) :
    momentCoeffC3 Ad kδ0 τ b0 =
      128 + τ ^ 4 * (8 * b0 ^ 2 + 12 * Ad * kδ0 * b0 + Ad ^ 2 * kδ0 ^ 2) := by rfl

/-- Definitional expansion of `momentCoeffC4`. -/
theorem momentCoeffC4_def (Ad kδ0 τ b0 : ℝ) :
    momentCoeffC4 Ad kδ0 τ b0 =
      Real.sqrt 7 * (48 + τ ^ 4 * (3 * b0 ^ 2 + 4 * Ad * kδ0 * b0)) := by rfl

/-- Definitional expansion of `momentCoeffC5`. -/
theorem momentCoeffC5_def (Ad kδ0 τ b0 : ℝ) :
    momentCoeffC5 Ad kδ0 τ b0 =
      16 + τ ^ 4 * (b0 ^ 2 + 12 * Ad * kδ0 * b0 + 8 * Ad ^ 2 * kδ0 ^ 2) := by rfl

/-- Spatial variance `⟨Δξ^2⟩` of the linearized phase-space density. -/
noncomputable def linVarianceXi (Ad kδ0 τ b0 kδ : ℝ) : ℝ :=
  let θ := logShift kδ0 kδ
  ((momentCoeffC1 Ad kδ0 τ b0 +
      momentCoeffC2 Ad kδ0 τ b0 * Real.sin (Real.sqrt 7 * θ) -
      momentCoeffC3 Ad kδ0 τ b0 * Real.cos (Real.sqrt 7 * θ)) /
    (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ)

/-- Spectral variance `⟨Δk^2⟩` of the linearized phase-space density. -/
noncomputable def linVarianceK (Ad kδ0 τ b0 kδ : ℝ) : ℝ :=
  let θ := logShift kδ0 kδ
  ((momentCoeffC1 Ad kδ0 τ b0 -
      momentCoeffC4 Ad kδ0 τ b0 * Real.sin (Real.sqrt 7 * θ) -
      momentCoeffC5 Ad kδ0 τ b0 * Real.cos (Real.sqrt 7 * θ)) /
    (56 * τ ^ 2)) * (kδ / kδ0)

/-- Phase-space covariance `⟨Δξ Δk⟩` of the linearized phase-space density. -/
noncomputable def linCovarianceXiK (Ad kδ0 τ b0 kδ : ℝ) : ℝ :=
  let θ := logShift kδ0 kδ
  (-(3 / 4 : ℝ) * momentCoeffC1 Ad kδ0 τ b0 -
      (2 / 3 : ℝ) * (momentCoeffC2 Ad kδ0 τ b0 - momentCoeffC4 Ad kδ0 τ b0) *
        Real.sin (Real.sqrt 7 * θ) +
      (2 / 3 : ℝ) * (momentCoeffC3 Ad kδ0 τ b0 + momentCoeffC5 Ad kδ0 τ b0) *
        Real.cos (Real.sqrt 7 * θ)) /
    (56 * Ad * kδ0 * τ ^ 2)

/-- Linear spatial chirp coefficient `b = ⟨Δξ Δk⟩ / ⟨Δξ^2⟩`. -/
noncomputable def linChirpCoeff (Ad kδ0 τ b0 kδ : ℝ) : ℝ :=
  linCovarianceXiK Ad kδ0 τ b0 kδ / linVarianceXi Ad kδ0 τ b0 kδ

/-- Definitional expansion of `linVarianceXi`. -/
theorem linVarianceXi_def (Ad kδ0 τ b0 kδ : ℝ) :
    linVarianceXi Ad kδ0 τ b0 kδ =
      ((momentCoeffC1 Ad kδ0 τ b0 +
          momentCoeffC2 Ad kδ0 τ b0 * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) -
          momentCoeffC3 Ad kδ0 τ b0 * Real.cos (Real.sqrt 7 * logShift kδ0 kδ)) /
        (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2)) * (kδ0 / kδ) := by rfl

/-- Definitional expansion of `linVarianceK`. -/
theorem linVarianceK_def (Ad kδ0 τ b0 kδ : ℝ) :
    linVarianceK Ad kδ0 τ b0 kδ =
      ((momentCoeffC1 Ad kδ0 τ b0 -
          momentCoeffC4 Ad kδ0 τ b0 * Real.sin (Real.sqrt 7 * logShift kδ0 kδ) -
          momentCoeffC5 Ad kδ0 τ b0 * Real.cos (Real.sqrt 7 * logShift kδ0 kδ)) /
        (56 * τ ^ 2)) * (kδ / kδ0) := by rfl

/-- Definitional expansion of `linCovarianceXiK`. -/
theorem linCovarianceXiK_def (Ad kδ0 τ b0 kδ : ℝ) :
    linCovarianceXiK Ad kδ0 τ b0 kδ =
      (-(3 / 4 : ℝ) * momentCoeffC1 Ad kδ0 τ b0 -
          (2 / 3 : ℝ) * (momentCoeffC2 Ad kδ0 τ b0 - momentCoeffC4 Ad kδ0 τ b0) *
            Real.sin (Real.sqrt 7 * logShift kδ0 kδ) +
          (2 / 3 : ℝ) * (momentCoeffC3 Ad kδ0 τ b0 + momentCoeffC5 Ad kδ0 τ b0) *
            Real.cos (Real.sqrt 7 * logShift kδ0 kδ)) /
        (56 * Ad * kδ0 * τ ^ 2) := by rfl

/-- Definitional expansion of `linChirpCoeff`. -/
theorem linChirpCoeff_def (Ad kδ0 τ b0 kδ : ℝ) :
    linChirpCoeff Ad kδ0 τ b0 kδ =
      linCovarianceXiK Ad kδ0 τ b0 kδ / linVarianceXi Ad kδ0 τ b0 kδ := by rfl

@[simp]
theorem linVarianceXi_self {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : kδ0 ≠ 0) (hτ : τ ≠ 0) (b0 : ℝ) :
    linVarianceXi Ad kδ0 τ b0 kδ0 = τ ^ 2 / 8 := by
  rw [linVarianceXi_def, logShift_self hk0, mul_zero, Real.sin_zero, Real.cos_zero,
    div_self hk0, mul_one]
  dsimp [momentCoeffC1, momentCoeffC3]
  field_simp [hAd, hk0, hτ]
  ring

@[simp]
theorem linVarianceK_self {τ kδ0 : ℝ} (hτ : τ ≠ 0) (hk0 : kδ0 ≠ 0) (Ad b0 : ℝ) :
    linVarianceK Ad kδ0 τ b0 kδ0 = 2 / τ ^ 2 + b0 ^ 2 * τ ^ 2 / 8 := by
  rw [linVarianceK_def, logShift_self hk0, mul_zero, Real.sin_zero, Real.cos_zero,
    div_self hk0, mul_one]
  dsimp [momentCoeffC1, momentCoeffC5]
  field_simp [hτ]
  ring

@[simp]
theorem linCovarianceXiK_self {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : kδ0 ≠ 0) (hτ : τ ≠ 0)
    (b0 : ℝ) :
    linCovarianceXiK Ad kδ0 τ b0 kδ0 = b0 * τ ^ 2 / 8 := by
  rw [linCovarianceXiK_def, logShift_self hk0, mul_zero, Real.sin_zero, Real.cos_zero]
  dsimp [momentCoeffC1, momentCoeffC3, momentCoeffC5]
  field_simp [hAd, hk0, hτ]
  ring

@[simp]
theorem linChirpCoeff_self {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : kδ0 ≠ 0) (hτ : τ ≠ 0) (b0 : ℝ) :
    linChirpCoeff Ad kδ0 τ b0 kδ0 = b0 := by
  rw [linChirpCoeff_def, linCovarianceXiK_self hAd hk0 hτ b0, linVarianceXi_self hAd hk0 hτ b0]
  field_simp [hτ]

/-! ### Quadratic Form Decomposition of the Backward Characteristic Map -/

private noncomputable def invJacVXi (kδ0 kδ : ℝ) : ℝ :=
  Real.sqrt (kδ / kδ0) *
    (Real.cos ((Real.sqrt 7 / 2) * logShift kδ0 kδ) -
      (3 / Real.sqrt 7) * Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 kδ))

private noncomputable def invJacUXi (Ad kδ0 kδ : ℝ) : ℝ :=
  -Real.sqrt (kδ / kδ0) *
    (4 / (Ad * Real.sqrt 7 * kδ)) * Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 kδ)

private noncomputable def invJacVK (Ad kδ0 kδ : ℝ) : ℝ :=
  Real.sqrt (kδ0 / kδ) *
    (4 * Ad * kδ / Real.sqrt 7) * Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 kδ)

private noncomputable def invJacUK (kδ0 kδ : ℝ) : ℝ :=
  Real.sqrt (kδ0 / kδ) *
    (Real.cos ((Real.sqrt 7 / 2) * logShift kδ0 kδ) +
      (3 / Real.sqrt 7) * Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 kδ))

private theorem linInvFlowMap_eq_linear {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) (Δξ Δk : ℝ) :
    linInvFlowMap Ad kδ0 kδ (Δξ, Δk) =
      (invJacVXi kδ0 kδ * Δξ + invJacUXi Ad kδ0 kδ * Δk,
       invJacVK Ad kδ0 kδ * Δξ + invJacUK kδ0 kδ * Δk) := by
  have hlog : logShift kδ kδ0 = -logShift kδ0 kδ := by
    rw [logShift_def, logShift_def, ← Real.log_inv, inv_div]
  rw [linInvFlowMap_def, linFlowMap_def, linDeltaXi_eq_expand hAd, linDeltaK_eq_expand]
  simp only [hlog, mul_neg, Real.cos_neg, Real.sin_neg]
  dsimp only [invJacVXi, invJacUXi, invJacVK, invJacUK]
  rw [Prod.mk.injEq]
  constructor
  · field_simp [hAd, hk.ne']
    ring
  · field_simp [hAd, hk.ne']
    ring

private theorem invJac_det_eq_one {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hk : 0 < kδ) :
    invJacVXi kδ0 kδ * invJacUK kδ0 kδ - invJacUXi Ad kδ0 kδ * invJacVK Ad kδ0 kδ = 1 := by
  dsimp only [invJacVXi, invJacUXi, invJacVK, invJacUK]
  have hs : Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ) = 1 := by
    rw [← Real.sqrt_mul (div_pos hk hk0).le, div_mul_div_cancel₀ hk0.ne', div_self hk.ne',
      Real.sqrt_one]
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7_ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  set α := (Real.sqrt 7 / 2) * logShift kδ0 kδ
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hfac :
      Real.sqrt (kδ / kδ0) * (Real.cos α - 3 / Real.sqrt 7 * Real.sin α) *
          (Real.sqrt (kδ0 / kδ) * (Real.cos α + 3 / Real.sqrt 7 * Real.sin α)) -
        -Real.sqrt (kδ / kδ0) * (4 / (Ad * Real.sqrt 7 * kδ)) * Real.sin α *
          (Real.sqrt (kδ0 / kδ) * (4 * Ad * kδ / Real.sqrt 7) * Real.sin α) =
        (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) *
          ((Real.cos α - 3 / Real.sqrt 7 * Real.sin α) *
              (Real.cos α + 3 / Real.sqrt 7 * Real.sin α) +
            (4 / (Ad * Real.sqrt 7 * kδ)) * (4 * Ad * kδ / Real.sqrt 7) * Real.sin α ^ 2) := by
    ring
  rw [hfac, hs]
  field_simp [hAd, hk.ne', h7_ne]
  ring_nf
  rw [h7]
  linarith [hsc]

private theorem sqrt_ratio_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_pos ha hb).le, div_mul_div_cancel₀ hb.ne', div_self ha.ne',
    Real.sqrt_one]

private theorem quadForm_sin (x : ℝ) :
    Real.sin (Real.sqrt 7 * x) =
      2 * Real.sin ((Real.sqrt 7 / 2) * x) * Real.cos ((Real.sqrt 7 / 2) * x) := by
  rw [show Real.sqrt 7 * x = 2 * ((Real.sqrt 7 / 2) * x) by ring, Real.sin_two_mul]

private theorem quadForm_cos (x : ℝ) :
    Real.cos (Real.sqrt 7 * x) = 1 - 2 * Real.sin ((Real.sqrt 7 / 2) * x) ^ 2 := by
  rw [show Real.sqrt 7 * x = 2 * ((Real.sqrt 7 / 2) * x) by ring, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq ((Real.sqrt 7 / 2) * x)]

private theorem cos_sq_eq (x : ℝ) : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq x]

private theorem sqrt_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le

private theorem sqrt7_ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'

private theorem sqrt7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

private theorem sqrt7_cube : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by
  calc Real.sqrt 7 ^ 3 = Real.sqrt 7 ^ 2 * Real.sqrt 7 := by ring
    _ = 7 * Real.sqrt 7 := by rw [sqrt7_sq]

private theorem linVarianceXi_eq_quadForm {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) {kδ : ℝ} (hk : 0 < kδ) :
    2 * linVarianceXi Ad kδ0 τ b0 kδ =
      (4 / τ ^ 2) * invJacUXi Ad kδ0 kδ ^ 2 +
        (τ ^ 2 / 4) * (invJacUK kδ0 kδ - b0 * invJacUXi Ad kδ0 kδ) ^ 2 := by
  rw [linVarianceXi_def, quadForm_sin, quadForm_cos]
  dsimp only [invJacUXi, invJacUK, momentCoeffC1, momentCoeffC2, momentCoeffC3]
  set α := (Real.sqrt 7 / 2) * logShift kδ0 kδ
  have hrew :
      (4 / τ ^ 2) * (-Real.sqrt (kδ / kδ0) * (4 / (Ad * Real.sqrt 7 * kδ)) * Real.sin α) ^ 2 +
        (τ ^ 2 / 4) * (Real.sqrt (kδ0 / kδ) * (Real.cos α + 3 / Real.sqrt 7 * Real.sin α) -
          b0 * (-Real.sqrt (kδ / kδ0) * (4 / (Ad * Real.sqrt 7 * kδ)) * Real.sin α)) ^ 2 =
      (4 / τ ^ 2) * Real.sqrt (kδ / kδ0) ^ 2 * (16 / (Ad ^ 2 * Real.sqrt 7 ^ 2 * kδ ^ 2)) *
          Real.sin α ^ 2 +
        (τ ^ 2 / 4) * (Real.sqrt (kδ0 / kδ) ^ 2 * (Real.cos α + 3 / Real.sqrt 7 * Real.sin α) ^ 2 +
          2 * (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) *
            (Real.cos α + 3 / Real.sqrt 7 * Real.sin α) *
            (4 * b0 / (Ad * Real.sqrt 7 * kδ)) * Real.sin α +
          Real.sqrt (kδ / kδ0) ^ 2 * (16 * b0 ^ 2 / (Ad ^ 2 * Real.sqrt 7 ^ 2 * kδ ^ 2)) *
            Real.sin α ^ 2) := by ring
  rw [hrew, sqrt_div_sq hk hk0, sqrt_div_sq hk0 hk, sqrt_ratio_prod hk hk0, sqrt7_sq]
  field_simp [hAd, hk0.ne', hk.ne', hτ, sqrt7_ne]
  ring_nf; simp only [sqrt7_sq, sqrt7_cube, cos_sq_eq]; ring

private theorem linVarianceK_eq_quadForm (Ad : ℝ) {kδ0 τ : ℝ} (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) {kδ : ℝ} (hk : 0 < kδ) :
    2 * linVarianceK Ad kδ0 τ b0 kδ =
      (4 / τ ^ 2) * invJacVXi kδ0 kδ ^ 2 +
        (τ ^ 2 / 4) * (invJacVK Ad kδ0 kδ - b0 * invJacVXi kδ0 kδ) ^ 2 := by
  rw [linVarianceK_def]
  dsimp only [invJacVXi, invJacVK, momentCoeffC1, momentCoeffC4, momentCoeffC5]
  rw [quadForm_sin, quadForm_cos]
  set α := (Real.sqrt 7 / 2) * logShift kδ0 kδ
  have hrew :
      (4 / τ ^ 2) * (Real.sqrt (kδ / kδ0) * (Real.cos α - 3 / Real.sqrt 7 * Real.sin α)) ^ 2 +
        (τ ^ 2 / 4) * (Real.sqrt (kδ0 / kδ) * (4 * Ad * kδ / Real.sqrt 7) * Real.sin α -
          b0 * (Real.sqrt (kδ / kδ0) * (Real.cos α - 3 / Real.sqrt 7 * Real.sin α))) ^ 2 =
      (4 / τ ^ 2) * Real.sqrt (kδ / kδ0) ^ 2 * (Real.cos α - 3 / Real.sqrt 7 * Real.sin α) ^ 2 +
        (τ ^ 2 / 4) * (Real.sqrt (kδ0 / kδ) ^ 2 * (16 * Ad ^ 2 * kδ ^ 2 / Real.sqrt 7 ^ 2) *
            Real.sin α ^ 2 -
          2 * (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) * b0 * (4 * Ad * kδ / Real.sqrt 7) *
            (Real.cos α - 3 / Real.sqrt 7 * Real.sin α) * Real.sin α +
          Real.sqrt (kδ / kδ0) ^ 2 * b0 ^ 2 *
            (Real.cos α - 3 / Real.sqrt 7 * Real.sin α) ^ 2) := by ring
  rw [sqrt_div_sq hk hk0, sqrt_div_sq hk0 hk, sqrt_ratio_prod hk hk0, sqrt7_sq] at hrew
  rw [hrew]; field_simp [hk0.ne', hk.ne', hτ, sqrt7_ne]
  ring_nf; simp only [sqrt7_sq, sqrt7_cube, cos_sq_eq]; ring

private theorem linCovarianceXiK_eq_quadForm {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hτ : τ ≠ 0) (b0 : ℝ) {kδ : ℝ} (hk : 0 < kδ) :
    2 * linCovarianceXiK Ad kδ0 τ b0 kδ =
      -((4 / τ ^ 2) * invJacVXi kδ0 kδ * invJacUXi Ad kδ0 kδ +
        (τ ^ 2 / 4) * (invJacVK Ad kδ0 kδ - b0 * invJacVXi kδ0 kδ) *
          (invJacUK kδ0 kδ - b0 * invJacUXi Ad kδ0 kδ)) := by
  dsimp only [invJacVXi, invJacUXi, invJacVK, invJacUK]
  rw [linCovarianceXiK_def, quadForm_sin, quadForm_cos]
  dsimp only [momentCoeffC1, momentCoeffC2, momentCoeffC3, momentCoeffC4, momentCoeffC5]
  set α := (Real.sqrt 7 / 2) * logShift kδ0 kδ
  have hrew :
      -((4 / τ ^ 2) * (Real.sqrt (kδ / kδ0) * (Real.cos α - 3 / Real.sqrt 7 * Real.sin α)) *
            (-Real.sqrt (kδ / kδ0) * (4 / (Ad * Real.sqrt 7 * kδ)) * Real.sin α) +
          (τ ^ 2 / 4) * (Real.sqrt (kδ0 / kδ) * (4 * Ad * kδ / Real.sqrt 7) * Real.sin α -
            b0 * (Real.sqrt (kδ / kδ0) * (Real.cos α - 3 / Real.sqrt 7 * Real.sin α))) *
            (Real.sqrt (kδ0 / kδ) * (Real.cos α + 3 / Real.sqrt 7 * Real.sin α) -
              b0 * (-Real.sqrt (kδ / kδ0) * (4 / (Ad * Real.sqrt 7 * kδ)) * Real.sin α))) =
      Real.sqrt (kδ / kδ0) ^ 2 * (16 / (τ ^ 2 * Ad * Real.sqrt 7 * kδ)) *
          (Real.cos α - 3 / Real.sqrt 7 * Real.sin α) * Real.sin α -
        (τ ^ 2 / 4) *
          (Real.sqrt (kδ0 / kδ) ^ 2 * (4 * Ad * kδ / Real.sqrt 7) *
              (Real.cos α + 3 / Real.sqrt 7 * Real.sin α) * Real.sin α +
            (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) *
              (16 * b0 / Real.sqrt 7 ^ 2) * Real.sin α ^ 2 -
            (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) * b0 *
              (Real.cos α - 3 / Real.sqrt 7 * Real.sin α) *
              (Real.cos α + 3 / Real.sqrt 7 * Real.sin α) -
            Real.sqrt (kδ / kδ0) ^ 2 * (4 * b0 ^ 2 / (Ad * Real.sqrt 7 * kδ)) *
              (Real.cos α - 3 / Real.sqrt 7 * Real.sin α) * Real.sin α) := by
    field_simp [hAd, hk.ne', sqrt7_ne]
    ring
  rw [hrew, sqrt_div_sq hk hk0, sqrt_div_sq hk0 hk, sqrt_ratio_prod hk hk0, sqrt7_sq]
  field_simp [hAd, hk0.ne', hk.ne', hτ, sqrt7_ne]
  rw [sqrt7_sq]
  ring_nf
  simp only [sqrt7_sq, cos_sq_eq]
  ring

/-- Exact generalized variance (Heisenberg/Wigner uncertainty) invariant:
`⟨Δξ^2⟩ ⟨Δk^2⟩ - ⟨Δξ Δk⟩^2 = 1 / 4` (`√|Σ| = 1 / 2`). -/
theorem linGeneralizedVariance_eq {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0)
    (b0 : ℝ) {kδ : ℝ} (hk : 0 < kδ) :
    linVarianceXi Ad kδ0 τ b0 kδ * linVarianceK Ad kδ0 τ b0 kδ -
      linCovarianceXiK Ad kδ0 τ b0 kδ ^ 2 = 1 / 4 := by
  have hC := linVarianceXi_eq_quadForm hAd hk0 hτ b0 hk
  have hA := linVarianceK_eq_quadForm Ad hk0 hτ b0 hk
  have hB := linCovarianceXiK_eq_quadForm hAd hk0 hτ b0 hk
  have hdet := invJac_det_eq_one hAd hk0 hk
  set p1 := (2 / τ) * invJacVXi kδ0 kδ
  set p2 := (τ / 2) * (invJacVK Ad kδ0 kδ - b0 * invJacVXi kδ0 kδ)
  set q1 := (2 / τ) * invJacUXi Ad kδ0 kδ
  set q2 := (τ / 2) * (invJacUK kδ0 kδ - b0 * invJacUXi Ad kδ0 kδ)
  have hC' : 2 * linVarianceXi Ad kδ0 τ b0 kδ = q1 ^ 2 + q2 ^ 2 := by
    rw [hC]; dsimp [q1, q2]; ring
  have hA' : 2 * linVarianceK Ad kδ0 τ b0 kδ = p1 ^ 2 + p2 ^ 2 := by
    rw [hA]; dsimp [p1, p2]; ring
  have hB' : 2 * linCovarianceXiK Ad kδ0 τ b0 kδ = -(p1 * q1 + p2 * q2) := by
    rw [hB]; dsimp [p1, p2, q1, q2]; ring
  have hpq : p1 * q2 - q1 * p2 = 1 := by
    have : p1 * q2 - q1 * p2 =
        ((2 / τ) * (τ / 2)) *
          (invJacVXi kδ0 kδ * invJacUK kδ0 kδ - invJacUXi Ad kδ0 kδ * invJacVK Ad kδ0 kδ) := by
      dsimp [p1, p2, q1, q2]; ring
    rw [this, hdet]
    field_simp [hτ]
  have h4 : 4 * (linVarianceXi Ad kδ0 τ b0 kδ * linVarianceK Ad kδ0 τ b0 kδ -
      linCovarianceXiK Ad kδ0 τ b0 kδ ^ 2) = 1 := by
    calc 4 * (linVarianceXi Ad kδ0 τ b0 kδ * linVarianceK Ad kδ0 τ b0 kδ -
          linCovarianceXiK Ad kδ0 τ b0 kδ ^ 2)
        = (2 * linVarianceXi Ad kδ0 τ b0 kδ) * (2 * linVarianceK Ad kδ0 τ b0 kδ) -
            (2 * linCovarianceXiK Ad kδ0 τ b0 kδ) ^ 2 := by ring
      _ = (q1 ^ 2 + q2 ^ 2) * (p1 ^ 2 + p2 ^ 2) - (-(p1 * q1 + p2 * q2)) ^ 2 := by
          rw [hC', hA', hB']
      _ = (p1 * q2 - q1 * p2) ^ 2 := by ring
      _ = 1 := by rw [hpq, one_pow]
  linarith

/-- Strict positivity of the spatial variance `⟨Δξ^2⟩ > 0`. -/
theorem linVarianceXi_pos {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0)
    (b0 : ℝ) {kδ : ℝ} (hk : 0 < kδ) :
    0 < linVarianceXi Ad kδ0 τ b0 kδ := by
  have hC := linVarianceXi_eq_quadForm hAd hk0 hτ b0 hk
  have hnonneg : 0 ≤ linVarianceXi Ad kδ0 τ b0 kδ := by
    have h2 : 0 ≤ 2 * linVarianceXi Ad kδ0 τ b0 kδ := by rw [hC]; positivity
    linarith
  have hne : linVarianceXi Ad kδ0 τ b0 kδ ≠ 0 := by
    intro h0
    have hdet := linGeneralizedVariance_eq hAd hk0 hτ b0 hk
    rw [h0, zero_mul, zero_sub] at hdet
    nlinarith [sq_nonneg (linCovarianceXiK Ad kδ0 τ b0 kδ)]
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Strict positivity of the spectral variance `⟨Δk^2⟩ > 0`. -/
theorem linVarianceK_pos {Ad kδ0 τ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0)
    (b0 : ℝ) {kδ : ℝ} (hk : 0 < kδ) :
    0 < linVarianceK Ad kδ0 τ b0 kδ := by
  have hA := linVarianceK_eq_quadForm Ad hk0 hτ b0 hk
  have hnonneg : 0 ≤ linVarianceK Ad kδ0 τ b0 kδ := by
    have h2 : 0 ≤ 2 * linVarianceK Ad kδ0 τ b0 kδ := by rw [hA]; positivity
    linarith
  have hne : linVarianceK Ad kδ0 τ b0 kδ ≠ 0 := by
    intro h0
    have hdet := linGeneralizedVariance_eq hAd hk0 hτ b0 hk
    rw [h0, mul_zero, zero_sub] at hdet
    nlinarith [sq_nonneg (linCovarianceXiK Ad kδ0 τ b0 kδ)]
  exact lt_of_le_of_ne hnonneg hne.symm

/-! ### Characteristic-Evolved Linearized Phase-Space Density -/

/-- Time-dependent linearized photon phase-space density `N(Δξ, Δk, k_δ)`,
written with the exact conditional wavenumber variance
`2 σ_{k|ξ}^2 = 2 (⟨Δk^2⟩ - b^2 ⟨Δξ^2⟩) = 1 / (2 ⟨Δξ^2⟩)`. -/
noncomputable def linPhotonDensity (E0 : ℂ) (hbar Ad kδ0 τ b0 Δξ Δk kδ : ℝ) : ℝ :=
  let vξ := linVarianceXi Ad kδ0 τ b0 kδ
  let vk := linVarianceK Ad kδ0 τ b0 kδ
  let b := linChirpCoeff Ad kδ0 τ b0 kδ
  (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
    Real.exp (-Δξ ^ 2 / (2 * vξ)) *
    Real.exp (-(Δk - b * Δξ) ^ 2 / (2 * (vk - b ^ 2 * vξ)))

/-- Definitional expansion of `linPhotonDensity`. -/
theorem linPhotonDensity_def (E0 : ℂ) (hbar Ad kδ0 τ b0 Δξ Δk kδ : ℝ) :
    linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ =
      (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
        Real.exp (-Δξ ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) *
        Real.exp (-(Δk - linChirpCoeff Ad kδ0 τ b0 kδ * Δξ) ^ 2 /
          (2 * (linVarianceK Ad kδ0 τ b0 kδ -
            linChirpCoeff Ad kδ0 τ b0 kδ ^ 2 * linVarianceXi Ad kδ0 τ b0 kδ))) := by rfl

/-- Conditional-variance Gaussian kernel form of `linPhotonDensity` using `|Σ| = 1 / 4`. -/
theorem linPhotonDensity_eq_gaussian_kernel (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 Δξ Δk : ℝ) :
    let vξ := linVarianceXi Ad kδ0 τ b0 kδ
    let b := linChirpCoeff Ad kδ0 τ b0 kδ
    linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ =
      (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
        Real.exp (-Δξ ^ 2 / (2 * vξ)) *
        Real.exp (-(2 * vξ) * (Δk - b * Δξ) ^ 2) := by
  intro vξ b
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  have hdet := linGeneralizedVariance_eq hAd hk0 hτ b0 hk
  have hcond : linVarianceK Ad kδ0 τ b0 kδ - b ^ 2 * vξ = 1 / (4 * vξ) := by
    dsimp only [b, vξ] at *
    rw [linChirpCoeff_def]
    calc linVarianceK Ad kδ0 τ b0 kδ -
          (linCovarianceXiK Ad kδ0 τ b0 kδ / linVarianceXi Ad kδ0 τ b0 kδ) ^ 2 *
            linVarianceXi Ad kδ0 τ b0 kδ
        = (linVarianceXi Ad kδ0 τ b0 kδ * linVarianceK Ad kδ0 τ b0 kδ -
            linCovarianceXiK Ad kδ0 τ b0 kδ ^ 2) / linVarianceXi Ad kδ0 τ b0 kδ := by
          field_simp [hvξ_pos.ne']
      _ = 1 / (4 * linVarianceXi Ad kδ0 τ b0 kδ) := by
          rw [hdet]; ring
  rw [linPhotonDensity_def]
  dsimp only [vξ, b]
  rw [hcond]
  have hexp : -(Δk - linChirpCoeff Ad kδ0 τ b0 kδ * Δξ) ^ 2 /
      (2 * (1 / (4 * linVarianceXi Ad kδ0 τ b0 kδ))) =
      -(2 * vξ) * (Δk - b * Δξ) ^ 2 := by
    dsimp only [vξ, b]
    field_simp [hvξ_pos.ne']
    ring
  rw [hexp]

/-- Method-of-characteristics identity: `linPhotonDensity` equals `initialPhotonDensity` composed
with the backward characteristic flow `linInvFlowMap`. -/
theorem linPhotonDensity_eq_initial_comp_invFlow (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (b0 Δξ Δk : ℝ) {kδ : ℝ} (hk : 0 < kδ) :
    linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ =
      initialPhotonDensity E0 hbar τ kδ0 b0
        (linInvFlowMap Ad kδ0 kδ (Δξ, Δk)).1 (linInvFlowMap Ad kδ0 kδ (Δξ, Δk)).2 := by
  rw [linPhotonDensity_def, initialPhotonDensity_def, linInvFlowMap_eq_linear hAd hk0 hk]
  dsimp only
  rw [mul_assoc, ← Real.exp_add]
  have hexp_eq :
      Real.exp (-(invJacVXi kδ0 kδ * Δξ + invJacUXi Ad kδ0 kδ * Δk) ^ 2 / (τ / 2) ^ 2) *
          Real.exp
            (-((invJacVK Ad kδ0 kδ * Δξ + invJacUK kδ0 kδ * Δk) -
              b0 * (invJacVXi kδ0 kδ * Δξ + invJacUXi Ad kδ0 kδ * Δk)) ^ 2 / (2 / τ) ^ 2) =
        Real.exp
          (-(invJacVXi kδ0 kδ * Δξ + invJacUXi Ad kδ0 kδ * Δk) ^ 2 / (τ / 2) ^ 2 +
            -((invJacVK Ad kδ0 kδ * Δξ + invJacUK kδ0 kδ * Δk) -
              b0 * (invJacVXi kδ0 kδ * Δξ + invJacUXi Ad kδ0 kδ * Δk)) ^ 2 / (2 / τ) ^ 2) :=
    (Real.exp_add _ _).symm
  rw [mul_assoc _ (Real.exp _) (Real.exp _), hexp_eq]
  congr 2
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  have hdet := linGeneralizedVariance_eq hAd hk0 hτ b0 hk
  have hC := linVarianceXi_eq_quadForm hAd hk0 hτ b0 hk
  have hA := linVarianceK_eq_quadForm Ad hk0 hτ b0 hk
  have hB := linCovarianceXiK_eq_quadForm hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set vk := linVarianceK Ad kδ0 τ b0 kδ
  set cξk := linCovarianceXiK Ad kδ0 τ b0 kδ
  have hb_eq : linChirpCoeff Ad kδ0 τ b0 kδ = cξk / vξ := linChirpCoeff_def Ad kδ0 τ b0 kδ
  have hcond : vk - (cξk / vξ) ^ 2 * vξ = 1 / (4 * vξ) := by
    calc vk - (cξk / vξ) ^ 2 * vξ
        = (vξ * vk - cξk ^ 2) / vξ := by field_simp [hvξ_pos.ne']
      _ = 1 / (4 * vξ) := by rw [show vξ * vk - cξk ^ 2 = 1 / 4 from hdet]; ring
  rw [hb_eq, hcond]
  have hquad_lhs :
      -Δξ ^ 2 / (2 * vξ) + -(Δk - (cξk / vξ) * Δξ) ^ 2 / (2 * (1 / (4 * vξ))) =
        -((2 * vk) * Δξ ^ 2 - 2 * (2 * cξk) * Δξ * Δk + (2 * vξ) * Δk ^ 2) := by
    field_simp [hvξ_pos.ne']
    nlinarith [hdet]
  have hquad_rhs :
      -(invJacVXi kδ0 kδ * Δξ + invJacUXi Ad kδ0 kδ * Δk) ^ 2 / (τ / 2) ^ 2 +
        -((invJacVK Ad kδ0 kδ * Δξ + invJacUK kδ0 kδ * Δk) -
          b0 * (invJacVXi kδ0 kδ * Δξ + invJacUXi Ad kδ0 kδ * Δk)) ^ 2 / (2 / τ) ^ 2 =
        -(((4 / τ ^ 2) * invJacVXi kδ0 kδ ^ 2 +
            (τ ^ 2 / 4) * (invJacVK Ad kδ0 kδ - b0 * invJacVXi kδ0 kδ) ^ 2) * Δξ ^ 2 -
          2 * (-((4 / τ ^ 2) * invJacVXi kδ0 kδ * invJacUXi Ad kδ0 kδ +
            (τ ^ 2 / 4) * (invJacVK Ad kδ0 kδ - b0 * invJacVXi kδ0 kδ) *
              (invJacUK kδ0 kδ - b0 * invJacUXi Ad kδ0 kδ))) * Δξ * Δk +
          ((4 / τ ^ 2) * invJacUXi Ad kδ0 kδ ^ 2 +
            (τ ^ 2 / 4) * (invJacUK kδ0 kδ - b0 * invJacUXi Ad kδ0 kδ) ^ 2) * Δk ^ 2) := by
    field_simp [hτ]
    ring
  rw [hquad_lhs, hquad_rhs, ← hA, ← hB, ← hC]

/-- Vlasov invariance along linearized trajectories:
`N(Δξ(k_δ), Δk(k_δ), k_δ) = N_0(Δξ_0, Δk_0)`. -/
theorem linPhotonDensity_along_trajectory (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (b0 Δξ0 Δk0 : ℝ) {kδ : ℝ} (hk : 0 < kδ) :
    linPhotonDensity E0 hbar Ad kδ0 τ b0
        (linDeltaXi Ad kδ0 Δξ0 Δk0 kδ) (linDeltaK Ad kδ0 Δξ0 Δk0 kδ) kδ =
      initialPhotonDensity E0 hbar τ kδ0 b0 Δξ0 Δk0 := by
  rw [linPhotonDensity_eq_initial_comp_invFlow E0 hbar hAd hk0 hτ b0 _ _ hk]
  have hinv := linInvFlowMap_linFlowMap hAd hk0 hk (Δξ0, Δk0)
  rw [linFlowMap_def] at hinv
  rw [hinv]

/-- At `k_δ = k_{δ0}`, `linPhotonDensity` reduces identically to `initialPhotonDensity`. -/
theorem linPhotonDensity_self (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (b0 Δξ0 Δk0 : ℝ) :
    linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ0 Δk0 kδ0 =
      initialPhotonDensity E0 hbar τ kδ0 b0 Δξ0 Δk0 := by
  have h := linPhotonDensity_along_trajectory E0 hbar hAd hk0 hτ b0 Δξ0 Δk0 hk0
  rwa [linDeltaXi_self hAd hk0 Δξ0 Δk0, linDeltaK_self hk0 Ad Δξ0 Δk0] at h

/-- Discrepancy witness for printed Eq. `(19)`: at `k_δ = k_{δ0} = 10`,
`τ = 1`, `b_0 = 1`, `Δξ = 1`, `Δk = 2`, the printed denominator `2 ⟨Δk^2⟩ = 17 / 4` differs
from the conditional variance denominator `2 (⟨Δk^2⟩ - b^2 ⟨Δξ^2⟩) = 4`. -/
theorem linPhotonDensity_printed_eq19_counterexample :
    let Ad : ℝ := 1
    let kδ0 : ℝ := 10
    let τ : ℝ := 1
    let b0 : ℝ := 1
    let Δξ : ℝ := 1
    let Δk : ℝ := 2
    let b := linChirpCoeff Ad kδ0 τ b0 kδ0
    let vξ := linVarianceXi Ad kδ0 τ b0 kδ0
    let vk := linVarianceK Ad kδ0 τ b0 kδ0
    2 * vk ≠ 2 * (vk - b ^ 2 * vξ) ∧
    Real.exp (-Δξ ^ 2 / (2 * vξ)) * Real.exp (-(Δk - b * Δξ) ^ 2 / (2 * vk)) ≠
      Real.exp (-Δξ ^ 2 / (2 * vξ)) * Real.exp (-(Δk - b * Δξ) ^ 2 / (2 * (vk - b ^ 2 * vξ))) := by
  intro Ad kδ0 τ b0 Δξ Δk b vξ vk
  have hvξ : linVarianceXi Ad kδ0 τ b0 kδ0 = 1 / 8 := by
    rw [linVarianceXi_self (by norm_num) (by norm_num) (by norm_num)]
    norm_num [τ]
  have hvk : linVarianceK Ad kδ0 τ b0 kδ0 = 17 / 8 := by
    rw [linVarianceK_self (by norm_num) (by norm_num)]
    norm_num [τ, b0]
  have hb : linChirpCoeff Ad kδ0 τ b0 kδ0 = 1 := by
    rw [linChirpCoeff_self (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨?_, ?_⟩
  · dsimp only [vξ, vk, b]
    rw [hb, hvξ, hvk]
    norm_num
  · dsimp only [vξ, vk, b]
    rw [hb, hvξ, hvk]
    intro h
    have hinj := Real.exp_injective (mul_left_cancel₀ (Real.exp_ne_zero _) h)
    norm_num [Δξ, Δk] at hinj

/-! ### 1D Gaussian Moment Lemmas and Phase-Space Expectations (Appendix A) -/

private theorem integral_shifted_gaussian (a μ : ℝ) :
    ∫ x : ℝ, Real.exp (-a * (x - μ) ^ 2) = Real.sqrt (Real.pi / a) := by
  have hsub :
      (∫ x : ℝ, Real.exp (-a * (x - μ) ^ 2)) = ∫ x : ℝ, Real.exp (-a * x ^ 2) := by
    have h := MeasureTheory.integral_add_right_eq_self
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) (-μ)
    simpa [sub_eq_add_neg] using h
  rw [hsub, integral_gaussian a]

private theorem integral_mul_gaussian_eq_zero (a : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2) = 0 := by
  have hneg : (∫ x : ℝ, (-x) * Real.exp (-a * (-x) ^ 2)) =
      ∫ x : ℝ, x * Real.exp (-a * x ^ 2) :=
    MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2)) _
  have hodd : (∫ x : ℝ, (-x) * Real.exp (-a * (-x) ^ 2)) =
      -(∫ x : ℝ, x * Real.exp (-a * x ^ 2)) := by
    have hfun : (fun x : ℝ ↦ (-x) * Real.exp (-a * (-x) ^ 2)) =
        fun x : ℝ ↦ -(x * Real.exp (-a * x ^ 2)) := by ext x; rw [neg_sq]; ring
    rw [hfun, MeasureTheory.integral_neg]
  linarith

private theorem integral_shifted_mul_gaussian {a : ℝ} (ha : 0 < a) (μ : ℝ) :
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
    integral_mul_gaussian_eq_zero a, MeasureTheory.integral_const_mul, integral_gaussian a,
    zero_add]

private theorem integral_sq_mul_gaussian {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  have hint_sq : MeasureTheory.Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)
  have hint_der : MeasureTheory.Integrable
      (fun x : ℝ ↦ (-1 / (2 * a)) * Real.exp (-a * x ^ 2) + x ^ 2 * Real.exp (-a * x ^ 2)) :=
    ((integrable_exp_neg_mul_sq ha).const_mul (-1 / (2 * a))).add hint_sq
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ (-1 / (2 * a)) * u * Real.exp (-a * u ^ 2))
        ((-1 / (2 * a)) * Real.exp (-a * x ^ 2) + x ^ 2 * Real.exp (-a * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ (-1 / (2 * a)) * u) (-1 / (2 * a)) x := by
      simpa using (hasDerivAt_id x).const_mul (-1 / (2 * a))
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u ^ 2))
        ((-a * (2 * x)) * Real.exp (-a * x ^ 2)) x := by
      have hp : HasDerivAt (fun u : ℝ ↦ -a * u ^ 2) (-a * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (-a))
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-a * x ^ 2)).comp x hp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
  have hlim_top :
      Filter.Tendsto (fun u : ℝ ↦ (-1 / (2 * a)) * u * Real.exp (-a * u ^ 2))
        Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ ↦ u * Real.exp (-a * u ^ 2)) Filter.atTop (nhds 0) := by
      have hlo := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha 1
      have hexp0 : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
      simpa using hlo.tendsto_zero_of_tendsto hexp0
    simpa [mul_assoc] using h0.const_mul (-1 / (2 * a))
  have hlim_bot :
      Filter.Tendsto (fun u : ℝ ↦ (-1 / (2 * a)) * u * Real.exp (-a * u ^ 2))
        Filter.atBot (nhds 0) := by
    have hneg : Filter.Tendsto (fun u : ℝ ↦ -((-1 / (2 * a)) * u * Real.exp (-a * u ^ 2)))
        Filter.atTop (nhds 0) := by
      simpa using hlim_top.neg
    have hcomp := hneg.comp Filter.tendsto_neg_atBot_atTop
    have hfun : (fun u : ℝ ↦ -((-1 / (2 * a)) * u * Real.exp (-a * u ^ 2))) ∘ Neg.neg =
        fun u : ℝ ↦ (-1 / (2 * a)) * u * Real.exp (-a * u ^ 2) := by
      ext u; simp [Function.comp_apply]
    rwa [hfun] at hcomp
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint_der hlim_bot hlim_top
  rw [MeasureTheory.integral_add ((integrable_exp_neg_mul_sq ha).const_mul (-1 / (2 * a))) hint_sq,
    MeasureTheory.integral_const_mul, integral_gaussian a, sub_self] at hftc
  have hgoal :
      (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) = -((-1 / (2 * a)) * Real.sqrt (Real.pi / a)) :=
    eq_neg_of_add_eq_zero_right hftc
  rw [hgoal]
  ring

private theorem integral_shifted_sq_mul_gaussian {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * (x - μ) ^ 2) =
      (1 / (2 * a) + μ ^ 2) * Real.sqrt (Real.pi / a) := by
  have hint_sq : MeasureTheory.Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-a * u ^ 2)) := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)
  have hsub :
      (∫ x : ℝ, x ^ 2 * Real.exp (-a * (x - μ) ^ 2)) =
        ∫ u : ℝ, (u + μ) ^ 2 * Real.exp (-a * u ^ 2) := by
    have h := MeasureTheory.integral_add_right_eq_self
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (fun u : ℝ ↦ (u + μ) ^ 2 * Real.exp (-a * u ^ 2)) (-μ)
    simpa [sub_eq_add_neg] using h
  rw [hsub]
  have hsplit : (fun u : ℝ ↦ (u + μ) ^ 2 * Real.exp (-a * u ^ 2)) =
      fun u : ℝ ↦ u ^ 2 * Real.exp (-a * u ^ 2) +
        ((2 * μ) * (u * Real.exp (-a * u ^ 2)) + μ ^ 2 * Real.exp (-a * u ^ 2)) := by
    ext u; ring
  have hint2a : MeasureTheory.Integrable
      (fun u : ℝ ↦ (2 * μ) * (u * Real.exp (-a * u ^ 2))) :=
    (integrable_mul_exp_neg_mul_sq ha).const_mul (2 * μ)
  have hint2b : MeasureTheory.Integrable (fun u : ℝ ↦ μ ^ 2 * Real.exp (-a * u ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).const_mul (μ ^ 2)
  have hint2 : MeasureTheory.Integrable
      (fun u : ℝ ↦ (2 * μ) * (u * Real.exp (-a * u ^ 2)) + μ ^ 2 * Real.exp (-a * u ^ 2)) :=
    hint2a.add hint2b
  rw [hsplit, MeasureTheory.integral_add hint_sq hint2, MeasureTheory.integral_add hint2a hint2b,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_sq_mul_gaussian ha, integral_mul_gaussian_eq_zero a, integral_gaussian a]
  ring

/-- Phase-space statistical expectation `⟨Q⟩ = (∬ Q N dΔξ dΔk) / (∬ N dΔξ dΔk)`. -/
noncomputable def phaseSpaceExpectation2D (N Q : ℝ → ℝ → ℝ) : ℝ :=
  (∫ Δξ : ℝ, ∫ Δk : ℝ, Q Δξ Δk * N Δξ Δk) / (∫ Δξ : ℝ, ∫ Δk : ℝ, N Δξ Δk)

/-- Definitional expansion of `phaseSpaceExpectation2D`. -/
theorem phaseSpaceExpectation2D_def (N Q : ℝ → ℝ → ℝ) :
    phaseSpaceExpectation2D N Q =
      (∫ Δξ : ℝ, ∫ Δk : ℝ, Q Δξ Δk * N Δξ Δk) / (∫ Δξ : ℝ, ∫ Δk : ℝ, N Δξ Δk) := by rfl

private theorem sqrt_pi_div_two_mul_sqrt_two_pi {v : ℝ} (hv : 0 < v) :
    Real.sqrt (Real.pi / (2 * v)) * Real.sqrt (2 * Real.pi * v) = Real.pi := by
  rw [← Real.sqrt_mul (by positivity),
    show Real.pi / (2 * v) * (2 * Real.pi * v) = Real.pi ^ 2 by field_simp [hv.ne'],
    Real.sqrt_sq Real.pi_pos.le]

/-- Inner wavenumber marginal integral of `linPhotonDensity`:
`∫ N(Δξ, Δk, k_δ) dΔk = (√π |E_0|^2 τ / (4 ℏ k_{δ0})) √(π / (2 ⟨Δξ^2⟩)) exp(-Δξ^2 / (2 ⟨Δξ^2⟩))`. -/
theorem linPhotonDensity_inner_integral (E0 : ℂ) (hbar Ad kδ0 τ b0 kδ : ℝ)
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (Δξ : ℝ) :
    (∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
      (Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
        Real.sqrt (Real.pi / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) *
        Real.exp (-Δξ ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ)) := by
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  have hfn :
      (fun Δk : ℝ ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        fun Δk : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.exp (-Δξ ^ 2 / (2 * vξ))) *
          Real.exp (-(2 * vξ) * (Δk - b * Δξ) ^ 2) := by
    ext Δk
    rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ hk b0 Δξ Δk]
  rw [hfn, MeasureTheory.integral_const_mul, integral_shifted_gaussian (2 * vξ) (b * Δξ)]
  ring

/-- Total phase-space integral of `linPhotonDensity`:
`∬ N(Δξ, Δk, k_δ) dΔξ dΔk = (π^{3/2} |E_0|^2 τ) / (4 ℏ k_{δ0})` (photon number conservation). -/
theorem integral_linPhotonDensity (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 : ℝ) :
    (∫ Δξ : ℝ, ∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
      (Real.pi ^ ((3 : ℝ) / 2) * ‖E0‖ ^ 2 * τ) / (4 * hbar * kδ0) := by
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  have hinner :
      (fun Δξ : ℝ ↦ ∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        fun Δξ : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vξ))) *
          Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2) := by
    ext Δξ
    rw [linPhotonDensity_inner_integral E0 hbar Ad kδ0 τ b0 kδ hAd hk0 hτ hk Δξ,
      show -Δξ ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ) = -(1 / (2 * vξ)) * Δξ ^ 2 by
        dsimp only [vξ]; ring]
  rw [hinner, MeasureTheory.integral_const_mul, integral_gaussian (1 / (2 * vξ))]
  have hdiv : Real.pi / (1 / (2 * vξ)) = 2 * Real.pi * vξ := by field_simp [hvξ_pos.ne']
  have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hdiv, mul_assoc, sqrt_pi_div_two_mul_sqrt_two_pi hvξ_pos, hpi32]
  ring

/-- Equivalent `π √π` normalization of `integral_linPhotonDensity`. -/
theorem integral_linPhotonDensity_eq_pi_sqrt (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 : ℝ) :
    (∫ Δξ : ℝ, ∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
      (Real.pi * Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ) / (4 * hbar * kδ0) := by
  rw [integral_linPhotonDensity E0 hbar hAd hk0 hτ hk b0]
  have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpi32]

private theorem norm_pref_ne_zero {E0 : ℂ} {hbar kδ0 τ : ℝ}
    (hE0 : E0 ≠ 0) (hh : hbar ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) :
    Real.pi * Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0) ≠ 0 := by
  have hEn : ‖E0‖ ≠ 0 := norm_ne_zero_iff.mpr hE0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hspi) (pow_ne_zero 2 hEn)) hτ)
    (mul_ne_zero (mul_ne_zero (by norm_num) hh) hk0.ne')

private theorem linPhotonDensity_total_ne_zero {E0 : ℂ} {hbar Ad kδ0 τ kδ : ℝ}
    (hE0 : E0 ≠ 0) (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (b0 : ℝ) :
    (∫ Δξ : ℝ, ∫ Δk : ℝ, linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) ≠ 0 := by
  rw [integral_linPhotonDensity_eq_pi_sqrt E0 hbar hAd hk0 hτ hk b0]
  exact norm_pref_ne_zero hE0 hh hk0 hτ

/-- Normalization of `phaseSpaceExpectation2D`: `⟨1⟩ = 1`. -/
theorem phaseSpaceExpectation2D_one {E0 : ℂ} {hbar Ad kδ0 τ kδ : ℝ}
    (hE0 : E0 ≠ 0) (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (b0 : ℝ) :
    phaseSpaceExpectation2D (fun Δξ Δk ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ)
        (fun _ _ ↦ 1) = 1 := by
  rw [phaseSpaceExpectation2D_def]
  simp only [one_mul]
  exact div_self (linPhotonDensity_total_ne_zero hE0 hh hAd hk0 hτ hk b0)

/-- Vanishing spatial mean: `⟨Δξ⟩ = 0`. -/
theorem phaseSpaceExpectation2D_xi (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 : ℝ) :
    phaseSpaceExpectation2D (fun Δξ Δk ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ)
        (fun Δξ _ ↦ Δξ) = 0 := by
  rw [phaseSpaceExpectation2D_def]
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  have hnum : (∫ Δξ : ℝ, ∫ Δk : ℝ, Δξ * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) = 0 := by
    have hinner :
        (fun Δξ : ℝ ↦ ∫ Δk : ℝ, Δξ * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
          fun Δξ : ℝ ↦
            ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
              Real.sqrt (Real.pi / (2 * vξ))) *
            (Δξ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2)) := by
      ext Δξ
      rw [MeasureTheory.integral_const_mul,
        linPhotonDensity_inner_integral E0 hbar Ad kδ0 τ b0 kδ hAd hk0 hτ hk Δξ,
        show -Δξ ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ) = -(1 / (2 * vξ)) * Δξ ^ 2 by
          dsimp only [vξ]; ring]
      ring
    rw [hinner, MeasureTheory.integral_const_mul, integral_mul_gaussian_eq_zero (1 / (2 * vξ)),
      mul_zero]
  rw [hnum, zero_div]

/-- Vanishing spectral mean: `⟨Δk⟩ = 0`. -/
theorem phaseSpaceExpectation2D_k (E0 : ℂ) (hbar : ℝ) {Ad kδ0 τ kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ) (b0 : ℝ) :
    phaseSpaceExpectation2D (fun Δξ Δk ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ)
        (fun _ Δk ↦ Δk) = 0 := by
  rw [phaseSpaceExpectation2D_def]
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  have hnum : (∫ Δξ : ℝ, ∫ Δk : ℝ, Δk * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) = 0 := by
    have hinner :
        (fun Δξ : ℝ ↦ ∫ Δk : ℝ, Δk * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
          fun Δξ : ℝ ↦
            ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) * b *
              Real.sqrt (Real.pi / (2 * vξ))) *
            (Δξ * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2)) := by
      ext Δξ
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
        integral_shifted_mul_gaussian (by positivity : 0 < 2 * vξ) (b * Δξ),
        show -Δξ ^ 2 / (2 * vξ) = -(1 / (2 * vξ)) * Δξ ^ 2 by ring]
      ring
    rw [hinner, MeasureTheory.integral_const_mul, integral_mul_gaussian_eq_zero (1 / (2 * vξ)),
      mul_zero]
  rw [hnum, zero_div]

/-- Exact spatial second-moment identity:
`⟨Δξ^2⟩ = linVarianceXi Ad kδ0 τ b0 kδ`. -/
theorem phaseSpaceExpectation2D_xi_sq {E0 : ℂ} {hbar Ad kδ0 τ kδ : ℝ}
    (hE0 : E0 ≠ 0) (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (b0 : ℝ) :
    phaseSpaceExpectation2D (fun Δξ Δk ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ)
        (fun Δξ _ ↦ Δξ ^ 2) =
      linVarianceXi Ad kδ0 τ b0 kδ := by
  rw [phaseSpaceExpectation2D_def]
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  have hinner :
      (fun Δξ : ℝ ↦ ∫ Δk : ℝ, Δξ ^ 2 * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        fun Δξ : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vξ))) *
          (Δξ ^ 2 * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2)) := by
    ext Δξ
    rw [MeasureTheory.integral_const_mul,
      linPhotonDensity_inner_integral E0 hbar Ad kδ0 τ b0 kδ hAd hk0 hτ hk Δξ,
      show -Δξ ^ 2 / (2 * linVarianceXi Ad kδ0 τ b0 kδ) = -(1 / (2 * vξ)) * Δξ ^ 2 by
        dsimp only [vξ]; ring]
    ring
  have hnum :
      (∫ Δξ : ℝ, ∫ Δk : ℝ, Δξ ^ 2 * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        vξ * (Real.pi * Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) := by
    rw [hinner, MeasureTheory.integral_const_mul,
      integral_sq_mul_gaussian (by positivity : 0 < 1 / (2 * vξ))]
    have hinv : 1 / (2 * (1 / (2 * vξ))) = vξ := by field_simp [hvξ_pos.ne']
    have hdiv : Real.pi / (1 / (2 * vξ)) = 2 * Real.pi * vξ := by field_simp [hvξ_pos.ne']
    rw [hinv, hdiv]
    calc ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vξ))) * (vξ * Real.sqrt (2 * Real.pi * vξ))
        = vξ * ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            (Real.sqrt (Real.pi / (2 * vξ)) * Real.sqrt (2 * Real.pi * vξ))) := by ring
      _ = vξ * (Real.pi * Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) := by
          rw [sqrt_pi_div_two_mul_sqrt_two_pi hvξ_pos]; ring
  rw [hnum, integral_linPhotonDensity_eq_pi_sqrt E0 hbar hAd hk0 hτ hk b0]
  exact mul_div_cancel_right₀ vξ (norm_pref_ne_zero hE0 hh hk0 hτ)

/-- Exact spectral second-moment identity:
`⟨Δk^2⟩ = linVarianceK Ad kδ0 τ b0 kδ`. -/
theorem phaseSpaceExpectation2D_k_sq {E0 : ℂ} {hbar Ad kδ0 τ kδ : ℝ}
    (hE0 : E0 ≠ 0) (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (b0 : ℝ) :
    phaseSpaceExpectation2D (fun Δξ Δk ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ)
        (fun _ Δk ↦ Δk ^ 2) =
      linVarianceK Ad kδ0 τ b0 kδ := by
  rw [phaseSpaceExpectation2D_def]
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  have hdet := linGeneralizedVariance_eq hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set vk := linVarianceK Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  have hcond : vk - b ^ 2 * vξ = 1 / (4 * vξ) := by
    rw [show b = linCovarianceXiK Ad kδ0 τ b0 kδ / vξ from linChirpCoeff_def Ad kδ0 τ b0 kδ]
    field_simp [hvξ_pos.ne']
    linarith [hdet]
  have hinner :
      (fun Δξ : ℝ ↦ ∫ Δk : ℝ, Δk ^ 2 * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        fun Δξ : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vξ))) *
          ((1 / (4 * vξ)) * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2) +
            b ^ 2 * (Δξ ^ 2 * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2))) := by
    ext Δξ
    have hfn :
        (fun Δk : ℝ ↦ Δk ^ 2 * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
          fun Δk : ℝ ↦
            ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
              Real.exp (-Δξ ^ 2 / (2 * vξ))) *
            (Δk ^ 2 * Real.exp (-(2 * vξ) * (Δk - b * Δξ) ^ 2)) := by
      ext Δk
      rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ hk b0 Δξ Δk]
      ring
    rw [hfn, MeasureTheory.integral_const_mul,
      integral_shifted_sq_mul_gaussian (by positivity : 0 < 2 * vξ) (b * Δξ),
      show 1 / (2 * (2 * vξ)) = 1 / (4 * vξ) by ring,
      show -Δξ ^ 2 / (2 * vξ) = -(1 / (2 * vξ)) * Δξ ^ 2 by ring]
    ring
  have ha_pos : 0 < 1 / (2 * vξ) := by positivity
  have hint1 : MeasureTheory.Integrable
      (fun Δξ : ℝ ↦ (1 / (4 * vξ)) * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2)) :=
    (integrable_exp_neg_mul_sq ha_pos).const_mul _
  have hint2 : MeasureTheory.Integrable
      (fun Δξ : ℝ ↦ b ^ 2 * (Δξ ^ 2 * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2))) := by
    have hsq : MeasureTheory.Integrable
        (fun Δξ : ℝ ↦ Δξ ^ 2 * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2)) := by
      simpa [Real.rpow_two] using
        integrable_rpow_mul_exp_neg_mul_sq ha_pos (by norm_num : (-1 : ℝ) < 2)
    exact hsq.const_mul _
  have hnum :
      (∫ Δξ : ℝ, ∫ Δk : ℝ, Δk ^ 2 * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        vk * (Real.pi * Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) := by
    rw [hinner, MeasureTheory.integral_const_mul]
    have hadd :
        (∫ Δξ : ℝ, (1 / (4 * vξ)) * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2) +
          b ^ 2 * (Δξ ^ 2 * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2))) =
          (1 / (4 * vξ)) * Real.sqrt (2 * Real.pi * vξ) +
          b ^ 2 * (vξ * Real.sqrt (2 * Real.pi * vξ)) := by
      rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, integral_gaussian (1 / (2 * vξ)),
        integral_sq_mul_gaussian ha_pos]
      have hinv : 1 / (2 * (1 / (2 * vξ))) = vξ := by field_simp [hvξ_pos.ne']
      have hdiv : Real.pi / (1 / (2 * vξ)) = 2 * Real.pi * vξ := by field_simp [hvξ_pos.ne']
      rw [hinv, hdiv]
    rw [hadd]
    have hvk_eq : 1 / (4 * vξ) + b ^ 2 * vξ = vk := by linarith [hcond]
    calc ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            Real.sqrt (Real.pi / (2 * vξ))) *
          ((1 / (4 * vξ)) * Real.sqrt (2 * Real.pi * vξ) +
            b ^ 2 * (vξ * Real.sqrt (2 * Real.pi * vξ)))
        = (1 / (4 * vξ) + b ^ 2 * vξ) *
            ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
              (Real.sqrt (Real.pi / (2 * vξ)) * Real.sqrt (2 * Real.pi * vξ))) := by ring
      _ = vk * (Real.pi * Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) := by
          rw [hvk_eq, sqrt_pi_div_two_mul_sqrt_two_pi hvξ_pos]; ring
  rw [hnum, integral_linPhotonDensity_eq_pi_sqrt E0 hbar hAd hk0 hτ hk b0]
  exact mul_div_cancel_right₀ vk (norm_pref_ne_zero hE0 hh hk0 hτ)

/-- Exact phase-space covariance identity:
`⟨Δξ Δk⟩ = linCovarianceXiK Ad kδ0 τ b0 kδ`. -/
theorem phaseSpaceExpectation2D_xi_mul_k {E0 : ℂ} {hbar Ad kδ0 τ kδ : ℝ}
    (hE0 : E0 ≠ 0) (hh : hbar ≠ 0) (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hτ : τ ≠ 0) (hk : 0 < kδ)
    (b0 : ℝ) :
    phaseSpaceExpectation2D (fun Δξ Δk ↦ linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ)
        (fun Δξ Δk ↦ Δξ * Δk) =
      linCovarianceXiK Ad kδ0 τ b0 kδ := by
  rw [phaseSpaceExpectation2D_def]
  have hvξ_pos := linVarianceXi_pos hAd hk0 hτ b0 hk
  set vξ := linVarianceXi Ad kδ0 τ b0 kδ
  set cξk := linCovarianceXiK Ad kδ0 τ b0 kδ
  set b := linChirpCoeff Ad kδ0 τ b0 kδ
  have hinner :
      (fun Δξ : ℝ ↦ ∫ Δk : ℝ, (Δξ * Δk) * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        fun Δξ : ℝ ↦
          ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) * b *
            Real.sqrt (Real.pi / (2 * vξ))) *
          (Δξ ^ 2 * Real.exp (-(1 / (2 * vξ)) * Δξ ^ 2)) := by
    ext Δξ
    have hfn :
        (fun Δk : ℝ ↦ (Δξ * Δk) * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
          fun Δk : ℝ ↦
            ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) * Δξ *
              Real.exp (-Δξ ^ 2 / (2 * vξ))) *
            (Δk * Real.exp (-(2 * vξ) * (Δk - b * Δξ) ^ 2)) := by
      ext Δk
      rw [linPhotonDensity_eq_gaussian_kernel E0 hbar hAd hk0 hτ hk b0 Δξ Δk]
      ring
    rw [hfn, MeasureTheory.integral_const_mul,
      integral_shifted_mul_gaussian (by positivity : 0 < 2 * vξ) (b * Δξ),
      show -Δξ ^ 2 / (2 * vξ) = -(1 / (2 * vξ)) * Δξ ^ 2 by ring]
    ring
  have hnum :
      (∫ Δξ : ℝ, ∫ Δk : ℝ, (Δξ * Δk) * linPhotonDensity E0 hbar Ad kδ0 τ b0 Δξ Δk kδ) =
        cξk * (Real.pi * Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) := by
    rw [hinner, MeasureTheory.integral_const_mul,
      integral_sq_mul_gaussian (by positivity : 0 < 1 / (2 * vξ))]
    have hinv : 1 / (2 * (1 / (2 * vξ))) = vξ := by field_simp [hvξ_pos.ne']
    have hdiv : Real.pi / (1 / (2 * vξ)) = 2 * Real.pi * vξ := by field_simp [hvξ_pos.ne']
    have hbv : b * vξ = cξk := by
      rw [show b = cξk / vξ from linChirpCoeff_def Ad kδ0 τ b0 kδ]
      exact div_mul_cancel₀ cξk hvξ_pos.ne'
    rw [hinv, hdiv]
    calc ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) * b *
            Real.sqrt (Real.pi / (2 * vξ))) * (vξ * Real.sqrt (2 * Real.pi * vξ))
        = (b * vξ) * ((Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) *
            (Real.sqrt (Real.pi / (2 * vξ)) * Real.sqrt (2 * Real.pi * vξ))) := by ring
      _ = cξk * (Real.pi * Real.sqrt Real.pi * ‖E0‖ ^ 2 * τ / (4 * hbar * kδ0)) := by
          rw [hbv, sqrt_pi_div_two_mul_sqrt_two_pi hvξ_pos]; ring
  rw [hnum, integral_linPhotonDensity_eq_pi_sqrt E0 hbar hAd hk0 hτ hk b0]
  exact mul_div_cancel_right₀ cξk (norm_pref_ne_zero hE0 hh hk0 hτ)

end

end Papers.arxiv_2512_08295
