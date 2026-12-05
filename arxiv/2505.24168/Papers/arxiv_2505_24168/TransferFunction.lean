module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Minze Chen,
   Zhanwei Wang, Tianqi Mao, Dezhi Zheng, Kaibin Huang, "Rydberg Atomic Receivers for Multi-Band
   Communications and Sensing", arXiv:2505.24168 (v3), https://arxiv.org/abs/2505.24168. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_24168/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_24168.LindbladSteadyState

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Band Rydberg Transfer Function, Fréchet Linearization, Demodulation, and Noise Model

Transfer-function, strong-reference Fréchet linearization, harmonic quadrature demodulation, and
quantum-plus-thermal noise analysis for multi-band Rydberg atomic receivers from Sections II-B.4,
III-B, III-C, IV-A, and Appendix B of Mingyao Cui, Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi
Mao, Dezhi Zheng, and Kaibin Huang, *Rydberg Atomic Receivers for Multi-Band Communications and
Sensing* (`arXiv:2505.24168v3`, `manuscript_arxiv.tex`), proved under standard Lean axioms:

1. **Nonlinear Intermediate-Frequency Transfer Function**: `chi0`, `probeLaserPower`,
   `outputPhotocurrent`, `probeLaserPower_eq_from_steadyStateRho`,
   `outputPhotocurrent_eq_from_steadyStateRho`, `heterodyne_probeLaserPower_eq`, and
   `heterodyne_outputPhotocurrent_eq`.
2. **Exact Gradient and Input-Scale Witness**: `probeLaserPowerPartial`,
   `hasDerivAt_probeLaserPower_coord`, `hasFDerivAt_probeLaserPower`, and
   `exists_dcBiasCurrent_pin_vs_iin_counterexample`.
3. **Strong-Reference Fréchet Linearization**: `dcBiasPower`, `dcBiasCurrent`,
   `signedBandGain`, `bandGain`, `signedBandGain_eq_neg_bandGain`, `ifModulatedData`,
   `ifModulatedCLM`, `linearizedIfPower`, `linearizedIfPhotocurrent`,
   `linearizedIfPhotocurrent_eq_signed`, `hasFDerivAt_heterodyne_probeLaserPower_zero`, and
   `hasFDerivAt_heterodyne_outputPhotocurrent_zero`.
4. **Harmonic Quadrature Demodulation, Blackbody Derivation, Noise, and SNR**: `iqDemodulate`,
   `iqDemodulate_linearizedIfPower`, `iqDemodulate_linearizedIfPhotocurrent`,
   `digitalBasebandSignal`, `boseEinsteinOccupation`, `modeDensityPerVolFreq`,
   `avgEnergyPerMode`, `extrinsicSpectralEnergyDensity`, `extrinsicFieldSpectralDensity`,
   `intrinsicNoiseVar`, `extrinsicNoiseVar`, `totalNoiseVar`, `bandSNR`,
   `bandSNR_eq_inv_gainRatio`, and `strictMonoOn_bandSNR_gainRatio`.

## Main declarations

- `Papers.arxiv_2505_24168.chi0`, `Papers.arxiv_2505_24168.probeLaserPower`,
  `Papers.arxiv_2505_24168.outputPhotocurrent`,
  `Papers.arxiv_2505_24168.probeLaserPower_eq_from_steadyStateRho`,
  `Papers.arxiv_2505_24168.outputPhotocurrent_eq_from_steadyStateRho`,
  `Papers.arxiv_2505_24168.heterodyne_probeLaserPower_eq`,
  `Papers.arxiv_2505_24168.heterodyne_outputPhotocurrent_eq`
- `Papers.arxiv_2505_24168.probeLaserPowerPartial`,
  `Papers.arxiv_2505_24168.hasDerivAt_probeLaserPower_coord`,
  `Papers.arxiv_2505_24168.hasFDerivAt_probeLaserPower`,
  `Papers.arxiv_2505_24168.exists_dcBiasCurrent_pin_vs_iin_counterexample`
- `Papers.arxiv_2505_24168.dcBiasPower`, `Papers.arxiv_2505_24168.dcBiasCurrent`,
  `Papers.arxiv_2505_24168.signedBandGain`, `Papers.arxiv_2505_24168.bandGain`,
  `Papers.arxiv_2505_24168.ifModulatedData`, `Papers.arxiv_2505_24168.linearizedIfPower`,
  `Papers.arxiv_2505_24168.linearizedIfPhotocurrent`,
  `Papers.arxiv_2505_24168.linearizedIfPhotocurrent_eq_signed`,
  `Papers.arxiv_2505_24168.hasFDerivAt_heterodyne_probeLaserPower_zero`,
  `Papers.arxiv_2505_24168.hasFDerivAt_heterodyne_outputPhotocurrent_zero`
- `Papers.arxiv_2505_24168.iqDemodulate`,
  `Papers.arxiv_2505_24168.iqDemodulate_linearizedIfPower`,
  `Papers.arxiv_2505_24168.iqDemodulate_linearizedIfPhotocurrent`,
  `Papers.arxiv_2505_24168.digitalBasebandSignal`
- `Papers.arxiv_2505_24168.boseEinsteinOccupation`,
  `Papers.arxiv_2505_24168.modeDensityPerVolFreq`,
  `Papers.arxiv_2505_24168.avgEnergyPerMode`,
  `Papers.arxiv_2505_24168.extrinsicSpectralEnergyDensity`,
  `Papers.arxiv_2505_24168.extrinsicFieldSpectralDensity`,
  `Papers.arxiv_2505_24168.intrinsicNoiseVar`,
  `Papers.arxiv_2505_24168.extrinsicNoiseVar`,
  `Papers.arxiv_2505_24168.totalNoiseVar`, `Papers.arxiv_2505_24168.bandSNR`,
  `Papers.arxiv_2505_24168.bandSNR_eq_inv_gainRatio`,
  `Papers.arxiv_2505_24168.strictMonoOn_bandSNR_gainRatio`

## Source correspondence

- Section II-B.4, Eq. (`\label{eq:current}`, `manuscript_arxiv.tex:403-406`) and Section III-B.1,
  Eqs.,,, Eq. (19), and Remark 1
  (`manuscript_arxiv.tex:474-529`): `chi0`, `probeLaserPower`, `outputPhotocurrent`,
  `probeLaserPower_eq_from_steadyStateRho`, `outputPhotocurrent_eq_from_steadyStateRho`,
  `heterodyne_probeLaserPower_eq`, `heterodyne_outputPhotocurrent_eq`, `probeLaserPowerPartial`,
  `hasDerivAt_probeLaserPower_coord`, `hasFDerivAt_probeLaserPower`, `dcBiasPower`,
  `dcBiasCurrent`, `signedBandGain`, `bandGain`, `signedBandGain_eq_neg_bandGain`,
  `ifModulatedData`, `linearizedIfPower`, `linearizedIfPhotocurrent`,
  `linearizedIfPhotocurrent_eq_signed`, `hasFDerivAt_heterodyne_probeLaserPower_zero`,
  `hasFDerivAt_heterodyne_outputPhotocurrent_zero`.
- Section III-B.2, Eq. (20) (`manuscript_arxiv.tex:552-554`): `iqDemodulate`,
  `iqDemodulate_linearizedIfPower`, `iqDemodulate_linearizedIfPhotocurrent`,
  `digitalBasebandSignal`.
- Section III-C, Eqs. (21)–(23) (`manuscript_arxiv.tex:570-592`) and Appendix B
  (`\label{app:bbr}`, `manuscript_arxiv.tex:1255-1269`): `boseEinsteinOccupation`,
  `modeDensityPerVolFreq`, `modeDensityPerVolFreq_eq_freq`, `avgEnergyPerMode`,
  `extrinsicSpectralEnergyDensity`, `extrinsicSpectralEnergyDensity_eq`,
  `extrinsicFieldSpectralDensity`, `extrinsicFieldSpectralDensity_eq_from_energyDensity`,
  `extrinsicFieldSpectralDensity_eq_exp_ratio`, `intrinsicNoiseVar`, `extrinsicNoiseVar`,
  `totalNoiseVar`.
- Section IV-A, Eq. (24) (`manuscript_arxiv.tex:602-606`): `bandSNR`,
  `bandSNR_eq_inv_gainRatio`, `strictMonoOn_bandSNR_gainRatio`.

## Formalization notes

- In `arXiv:2505.24168v3` (`manuscript_arxiv.tex`), Eq. (`\label{eq:current}`, line 404) and
  Section III-B.1 Eqs.,, (lines
  474–490) express the measured photocurrent $I(\boldsymbol{\Omega})$ via the equivalent input
  photocurrent $I_{\mathrm{in}} = q \eta P_{\mathrm{in}} / (\hbar \omega_{\mathrm{p}})$, with
  the leading minus sign present in `\eqref{eq:gradient}` and `\eqref{eq:y2}`. A residual notation
  typo persists in Section IV where `eq:laserpower2` (line 642), `eq:objective` (line 713), and
  `eq:insight_effective` (line 740) substitute $P_{\mathrm{in}}$ in place of $I_{\mathrm{in}}$
  inside $I_{\mathrm{r}} = I(\boldsymbol{\Omega}_{\mathrm{r}})$ and $\varrho_0^2 / I_{\mathrm{r}}$;
  `exists_dcBiasCurrent_pin_vs_iin_counterexample` witnesses this mismatch for strictly positive
  parameters (`ωp = 2`, all others `1`), while `outputPhotocurrent_eq_from_steadyStateRho` gives
  the exact photocurrent formula with `equivInputPhotocurrent` (see
  `Papers/arxiv_2505_24168/README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24168

open Complex MeasureTheory
open scoped BigOperators

/-! ### Nonlinear Intermediate-Frequency Transfer Function -/

/-- Dimensionless optical Beer–Lambert depth parameter `ρ₀ * C₀`. -/
noncomputable def chi0 (ρ₀ C₀ : ℝ) : ℝ := ρ₀ * C₀
/-- Definitional unfolding of `chi0`. -/
theorem chi0_def (ρ₀ C₀ : ℝ) : chi0 ρ₀ C₀ = ρ₀ * C₀ := by rfl
/-- Strict positivity of `chi0 ρ₀ C₀` for `0 < ρ₀` and `0 < C₀`. -/
theorem chi0_pos {ρ₀ C₀ : ℝ} (hρ₀ : 0 < ρ₀) (hC₀ : 0 < C₀) : 0 < chi0 ρ₀ C₀ := mul_pos hρ₀ hC₀

/-- Nonlinear multi-band output probe-laser power
`Pin * exp (-(χ₀ * (∑ n, Ω n ^ 2) / ((∑ n, Ω n ^ 2) + Γ ^ 2)))`. -/
noncomputable def probeLaserPower {N : ℕ} (Pin χ₀ Γ : ℝ) (Ω : Fin N → ℝ) : ℝ :=
  Pin * Real.exp (-(χ₀ * (∑ n : Fin N, Ω n ^ 2) / ((∑ n : Fin N, Ω n ^ 2) + Γ ^ 2)))
/-- Definitional unfolding of `probeLaserPower`. -/
theorem probeLaserPower_def {N : ℕ} (Pin χ₀ Γ : ℝ) (Ω : Fin N → ℝ) :
    probeLaserPower Pin χ₀ Γ Ω =
      Pin * Real.exp (-(χ₀ * (∑ n : Fin N, Ω n ^ 2) / ((∑ n : Fin N, Ω n ^ 2) + Γ ^ 2))) := by rfl
/-- Strict positivity of `probeLaserPower Pin χ₀ Γ Ω` for positive input probe power `0 < Pin`. -/
theorem probeLaserPower_pos {N : ℕ} {Pin : ℝ} (hPin : 0 < Pin) (χ₀ Γ : ℝ) (Ω : Fin N → ℝ) :
    0 < probeLaserPower Pin χ₀ Γ Ω := mul_pos hPin (Real.exp_pos _)

/-- Nonlinear multi-band photodetector output photocurrent
`Iin * exp (-(χ₀ * (∑ n, Ω n ^ 2) / ((∑ n, Ω n ^ 2) + Γ ^ 2)))`. -/
public noncomputable abbrev outputPhotocurrent {N : ℕ} (Iin χ₀ Γ : ℝ) (Ω : Fin N → ℝ) : ℝ :=
  probeLaserPower Iin χ₀ Γ Ω
/-- Definitional unfolding of `outputPhotocurrent`. -/
theorem outputPhotocurrent_def {N : ℕ} (Iin χ₀ Γ : ℝ) (Ω : Fin N → ℝ) :
    outputPhotocurrent Iin χ₀ Γ Ω = probeLaserPower Iin χ₀ Γ Ω := by rfl

/-- Substituting `steadyStateRho Ωp Ωc γ₂ Ω` into `probeLaserPowerFromRho` yields
`probeLaserPower` with depth `chi0 (rho0 Ωp γ₂) C₀` and saturation `saturationGamma Ωp Ωc γ₂`. -/
theorem probeLaserPower_eq_from_steadyStateRho {N : ℕ} (Pin C₀ : ℝ) {Ωp γ₂ : ℝ}
    (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ) (Ω : Fin N → ℝ) :
    probeLaserPowerFromRho Pin C₀ (steadyStateRho Ωp Ωc γ₂ Ω) =
      probeLaserPower Pin (chi0 (rho0 Ωp γ₂) C₀) (saturationGamma Ωp Ωc γ₂) Ω := by
  rw [probeLaserPowerFromRho_def, im_steadyStateRho_zero_one hΩp hγ₂ Ωc Ω, probeLaserPower_def,
    chi0_def]
  congr 2; ring

/-- Substituting `steadyStateRho Ωp Ωc γ₂ Ω` into `photocurrentFromRho` yields
`outputPhotocurrent` with equivalent input photocurrent `equivInputPhotocurrent q η Pin ħ ωp`,
depth `chi0 (rho0 Ωp γ₂) C₀`, and saturation `saturationGamma Ωp Ωc γ₂`. -/
theorem outputPhotocurrent_eq_from_steadyStateRho {N : ℕ} (q η Pin ħ ωp C₀ : ℝ) {Ωp γ₂ : ℝ}
    (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ) (Ω : Fin N → ℝ) :
    photocurrentFromRho q η Pin ħ ωp C₀ (steadyStateRho Ωp Ωc γ₂ Ω) =
      outputPhotocurrent (equivInputPhotocurrent q η Pin ħ ωp)
        (chi0 (rho0 Ωp γ₂) C₀) (saturationGamma Ωp Ωc γ₂) Ω := by
  rw [photocurrentFromRho_eq_equivInput, im_steadyStateRho_zero_one hΩp hγ₂ Ωc Ω,
    outputPhotocurrent_def, probeLaserPower_def, chi0_def]
  congr 2; ring

/-- Phasor expansion of `probeLaserPower` under multi-band heterodyne excitation
`Ω n = rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t` for `0 ≤ μ n` and `0 < ħ`. -/
theorem heterodyne_probeLaserPower_eq {N : ℕ} (Pin χ₀ Γ : ℝ) {μ : Fin N → ℝ} {ħ : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hħ : 0 < ħ) (Er Es : Fin N → ℂ) (δ : Fin N → ℝ) (t : ℝ) :
    let Ωr : Fin N → ℝ := fun n ↦ laserRabiFreq (μ n) ħ (Er n)
    let Ωs : Fin N → ℝ := fun n ↦ laserRabiFreq (μ n) ħ (Es n)
    let φ : Fin N → ℝ := fun n ↦ Complex.arg (Es n) - Complex.arg (Er n)
    probeLaserPower Pin χ₀ Γ (fun n ↦ rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t) =
      Pin * Real.exp
        (-(χ₀ * (∑ n : Fin N,
              ‖(Ωr n : ℂ) + (Ωs n : ℂ) *
                Complex.exp (Complex.I * ((δ n * t + φ n : ℝ) : ℂ))‖ ^ 2) /
          ((∑ n : Fin N,
              ‖(Ωr n : ℂ) + (Ωs n : ℂ) *
                Complex.exp (Complex.I * ((δ n * t + φ n : ℝ) : ℂ))‖ ^ 2) + Γ ^ 2))) := by
  dsimp only; rw [probeLaserPower_def]
  have hsum : (∑ n : Fin N, rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t ^ 2) =
      ∑ n : Fin N,
        ‖(laserRabiFreq (μ n) ħ (Er n) : ℂ) + (laserRabiFreq (μ n) ħ (Es n) : ℂ) *
          Complex.exp
            (Complex.I * ((δ n * t + (Complex.arg (Es n) - Complex.arg (Er n)) : ℝ) : ℂ))‖ ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by rw [rfRabiFreq_eq_rabiPhasor (hμ n) hħ (Er n) (Es n) (δ n) t]
  rw [hsum]

/-- Phasor expansion of `outputPhotocurrent` under multi-band heterodyne excitation
`Ω n = rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t` for `0 ≤ μ n` and `0 < ħ`. -/
theorem heterodyne_outputPhotocurrent_eq {N : ℕ} (Iin χ₀ Γ : ℝ) {μ : Fin N → ℝ} {ħ : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hħ : 0 < ħ) (Er Es : Fin N → ℂ) (δ : Fin N → ℝ) (t : ℝ) :
    let Ωr : Fin N → ℝ := fun n ↦ laserRabiFreq (μ n) ħ (Er n)
    let Ωs : Fin N → ℝ := fun n ↦ laserRabiFreq (μ n) ħ (Es n)
    let φ : Fin N → ℝ := fun n ↦ Complex.arg (Es n) - Complex.arg (Er n)
    outputPhotocurrent Iin χ₀ Γ (fun n ↦ rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t) =
      Iin * Real.exp
        (-(χ₀ * (∑ n : Fin N,
              ‖(Ωr n : ℂ) + (Ωs n : ℂ) *
                Complex.exp (Complex.I * ((δ n * t + φ n : ℝ) : ℂ))‖ ^ 2) /
          ((∑ n : Fin N,
              ‖(Ωr n : ℂ) + (Ωs n : ℂ) *
                Complex.exp (Complex.I * ((δ n * t + φ n : ℝ) : ℂ))‖ ^ 2) + Γ ^ 2))) :=
  heterodyne_probeLaserPower_eq Iin χ₀ Γ hμ hħ Er Es δ t

/-! ### Exact Gradient and Input-Scale Witness -/

/-- Exact partial derivative `-probeLaserPower Pin χ₀ Γ Ω * (2 * χ₀ * Γ ^ 2 * Ω n / (S + Γ ^ 2)^2)`
of `probeLaserPower` with respect to `Ω n`. -/
noncomputable def probeLaserPowerPartial {N : ℕ} (Pin χ₀ Γ : ℝ) (Ω : Fin N → ℝ) (n : Fin N) : ℝ :=
  -probeLaserPower Pin χ₀ Γ Ω *
    (2 * χ₀ * Γ ^ 2 * Ω n / ((∑ m : Fin N, Ω m ^ 2) + Γ ^ 2) ^ 2)
/-- Definitional unfolding of `probeLaserPowerPartial`. -/
theorem probeLaserPowerPartial_def {N : ℕ} (Pin χ₀ Γ : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    probeLaserPowerPartial Pin χ₀ Γ Ω n =
      -probeLaserPower Pin χ₀ Γ Ω *
        (2 * χ₀ * Γ ^ 2 * Ω n / ((∑ m : Fin N, Ω m ^ 2) + Γ ^ 2) ^ 2) := by rfl

private lemma hasDerivAt_power_of_sumSq (Pin χ₀ Γ : ℝ) {s : ℝ} (hden : s + Γ ^ 2 ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Pin * Real.exp (-(χ₀ * u / (u + Γ ^ 2))))
      (-(Pin * Real.exp (-(χ₀ * s / (s + Γ ^ 2)))) * (χ₀ * Γ ^ 2 / (s + Γ ^ 2) ^ 2)) s := by
  have hquot : HasDerivAt (fun u : ℝ ↦ -(χ₀ * u / (u + Γ ^ 2))) _ s :=
    (((hasDerivAt_id s).const_mul χ₀).fun_div ((hasDerivAt_id s).add_const (Γ ^ 2)) hden).fun_neg
  have hmul := ((Real.hasDerivAt_exp (-(χ₀ * s / (s + Γ ^ 2)))).comp s hquot).const_mul Pin
  exact hmul.congr_deriv (by dsimp; field_simp [hden]; ring)

/-- Exact `ℝ`-Fréchet derivative of `probeLaserPower Pin χ₀ Γ` on `Fin N → ℝ` for `0 < Γ`. -/
theorem hasFDerivAt_probeLaserPower {N : ℕ} (Pin χ₀ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) (Ω : Fin N → ℝ) :
    HasFDerivAt (probeLaserPower Pin χ₀ Γ)
      (∑ n : Fin N,
        (ContinuousLinearMap.proj (R := ℝ) n).smulRight (probeLaserPowerPartial Pin χ₀ Γ Ω n))
      Ω := by
  set S : ℝ := ∑ m : Fin N, Ω m ^ 2
  have hden_pos : 0 < S + Γ ^ 2 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun m _ ↦ sq_nonneg (Ω m)) (pow_pos hΓ 2)
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun y : Fin N → ℝ ↦ y m ^ 2)
        ((ContinuousLinearMap.proj (R := ℝ) m).smulRight (2 * Ω m)) Ω := fun m _ ↦ by
    have hp := (hasDerivAt_pow 2 (Ω m)).comp_hasFDerivAt Ω
      (ContinuousLinearMap.proj (R := ℝ) m).hasFDerivAt
    exact hp.congr_fderiv (by ext v; simp; ring)
  have hcomp := (hasDerivAt_power_of_sumSq Pin χ₀ Γ hden_pos.ne').comp_hasFDerivAt Ω
    (HasFDerivAt.fun_sum hterm)
  refine hcomp.congr_fderiv ?_
  ext v
  have hP : Pin * Real.exp (-(χ₀ * S / (S + Γ ^ 2))) = probeLaserPower Pin χ₀ Γ Ω := rfl
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, probeLaserPowerPartial_def, hP, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [S]; ring

/-- Coordinate partial derivative of `probeLaserPower Pin χ₀ Γ` along band `n` for `0 < Γ`. -/
theorem hasDerivAt_probeLaserPower_coord {N : ℕ} (Pin χ₀ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (Ω : Fin N → ℝ) (n : Fin N) :
    HasDerivAt (fun x : ℝ ↦ probeLaserPower Pin χ₀ Γ (Function.update Ω n x))
      (probeLaserPowerPartial Pin χ₀ Γ Ω n) (Ω n) := by
  have hupd := hasFDerivAt_update (𝕜 := ℝ) (i := n) Ω (Ω n)
  have hfd : HasFDerivAt (probeLaserPower Pin χ₀ Γ)
      (∑ m : Fin N,
        (ContinuousLinearMap.proj (R := ℝ) m).smulRight (probeLaserPowerPartial Pin χ₀ Γ Ω m))
      (Function.update Ω n (Ω n)) := by
    rw [Function.update_eq_self]; exact hasFDerivAt_probeLaserPower Pin χ₀ hΓ Ω
  exact ((hfd.comp (Ω n) hupd).hasDerivAt).congr_deriv
    (by simp [sum_apply, Pi.single_apply, apply_ite (fun L : ℝ →L[ℝ] ℝ ↦ L 1)])

/-- Concrete `N = 1` witness (`q = 1`, `η = 1`, `Pin = 1`, `ħ = 1`, `ωp = 2`, `C₀ = 1`, `Ωp = 1`,
`Ωc = 1`, `γ₂ = 1`, `Ω = ![1]`) showing strictly positive physical parameters for which
`photocurrentFromRho` differs from `probeLaserPower Pin ...` (witnessing the residual `P_in` vs.
`I_in` notation typo in Section IV). -/
theorem exists_dcBiasCurrent_pin_vs_iin_counterexample :
    let q : ℝ := 1
    let η : ℝ := 1
    let Pin : ℝ := 1
    let ħ : ℝ := 1
    let ωp : ℝ := 2
    let C₀ : ℝ := 1
    let Ωp : ℝ := 1
    let Ωc : ℝ := 1
    let γ₂ : ℝ := 1
    let Ω : Fin 1 → ℝ := ![1]
    0 < q ∧ 0 < η ∧ 0 < Pin ∧ 0 < ħ ∧ 0 < ωp ∧ 0 < C₀ ∧
      0 < Ωp ∧ 0 < Ωc ∧ 0 < γ₂ ∧ (∀ n, 0 < Ω n) ∧
      photocurrentFromRho q η Pin ħ ωp C₀ (steadyStateRho Ωp Ωc γ₂ Ω) ≠
        probeLaserPower Pin (chi0 (rho0 Ωp γ₂) C₀) (saturationGamma Ωp Ωc γ₂) Ω := by
  intro q η Pin ħ ωp C₀ Ωp Ωc γ₂ Ω
  have hΩ : ∀ n : Fin 1, 0 < Ω n := fun n ↦ by rw [Fin.eq_zero n]; simp [Ω]
  refine ⟨one_pos, one_pos, one_pos, one_pos, two_pos, one_pos,
    one_pos, one_pos, one_pos, hΩ, ?_⟩
  rw [outputPhotocurrent_eq_from_steadyStateRho q η Pin ħ ωp C₀ one_pos one_pos Ωc Ω,
    outputPhotocurrent_def, probeLaserPower_def, probeLaserPower_def, equivInputPhotocurrent_def]
  set e : ℝ := Real.exp
    (-(chi0 (rho0 Ωp γ₂) C₀ * (∑ n : Fin 1, Ω n ^ 2) /
      ((∑ n : Fin 1, Ω n ^ 2) + saturationGamma Ωp Ωc γ₂ ^ 2)))
  have he_pos : 0 < e := Real.exp_pos _
  dsimp only [q, η, Pin, ħ, ωp]
  intro heq
  linarith

/-! ### Strong-Reference Fréchet Linearization -/

/-- Direct-current optical bias power `probeLaserPower Pin χ₀ Γ Ωr` generated by the reference
Rabi frequency vector `Ωr`. -/
noncomputable def dcBiasPower {N : ℕ} (Pin χ₀ Γ : ℝ) (Ωr : Fin N → ℝ) : ℝ :=
  probeLaserPower Pin χ₀ Γ Ωr
/-- Definitional unfolding of `dcBiasPower`. -/
theorem dcBiasPower_def {N : ℕ} (Pin χ₀ Γ : ℝ) (Ωr : Fin N → ℝ) :
    dcBiasPower Pin χ₀ Γ Ωr = probeLaserPower Pin χ₀ Γ Ωr := by rfl

/-- Direct-current photodetector bias current `dcBiasPower Iin χ₀ Γ Ωr` generated by the reference
Rabi frequency vector `Ωr`. -/
public noncomputable abbrev dcBiasCurrent {N : ℕ} (Iin χ₀ Γ : ℝ) (Ωr : Fin N → ℝ) : ℝ :=
  dcBiasPower Iin χ₀ Γ Ωr
/-- Definitional unfolding of `dcBiasCurrent`. -/
theorem dcBiasCurrent_def {N : ℕ} (Iin χ₀ Γ : ℝ) (Ωr : Fin N → ℝ) :
    dcBiasCurrent Iin χ₀ Γ Ωr = dcBiasPower Iin χ₀ Γ Ωr := by rfl

/-- Exact signed band-specific conversion gain `probeLaserPowerPartial Pin χ₀ Γ Ωr n * (μ n / ħ)`
in the first-order Taylor expansion of the heterodyne probe-laser power. -/
noncomputable def signedBandGain {N : ℕ} (Pin χ₀ Γ ħ : ℝ) (μ Ωr : Fin N → ℝ) (n : Fin N) : ℝ :=
  probeLaserPowerPartial Pin χ₀ Γ Ωr n * (μ n / ħ)
/-- Definitional unfolding of `signedBandGain`. -/
theorem signedBandGain_def {N : ℕ} (Pin χ₀ Γ ħ : ℝ) (μ Ωr : Fin N → ℝ) (n : Fin N) :
    signedBandGain Pin χ₀ Γ ħ μ Ωr n = probeLaserPowerPartial Pin χ₀ Γ Ωr n * (μ n / ħ) := by rfl

/-- Unsigned positive band-specific gain magnitude
`probeLaserPower Pin χ₀ Γ Ωr * (2 * χ₀ * Γ ^ 2 * Ωr n / (S + Γ ^ 2) ^ 2) * (μ n / ħ)`. -/
noncomputable def bandGain {N : ℕ} (Pin χ₀ Γ ħ : ℝ) (μ Ωr : Fin N → ℝ) (n : Fin N) : ℝ :=
  probeLaserPower Pin χ₀ Γ Ωr *
    (2 * χ₀ * Γ ^ 2 * Ωr n / ((∑ m : Fin N, Ωr m ^ 2) + Γ ^ 2) ^ 2) * (μ n / ħ)
/-- Definitional unfolding of `bandGain`. -/
theorem bandGain_def {N : ℕ} (Pin χ₀ Γ ħ : ℝ) (μ Ωr : Fin N → ℝ) (n : Fin N) :
    bandGain Pin χ₀ Γ ħ μ Ωr n =
      probeLaserPower Pin χ₀ Γ Ωr *
        (2 * χ₀ * Γ ^ 2 * Ωr n / ((∑ m : Fin N, Ωr m ^ 2) + Γ ^ 2) ^ 2) * (μ n / ħ) := by rfl

/-- Exact sign relation `signedBandGain = -bandGain` between the signed Fréchet gain and the
positive gain magnitude. -/
theorem signedBandGain_eq_neg_bandGain {N : ℕ} (Pin χ₀ Γ ħ : ℝ) (μ Ωr : Fin N → ℝ) (n : Fin N) :
    signedBandGain Pin χ₀ Γ ħ μ Ωr n = -bandGain Pin χ₀ Γ ħ μ Ωr n := by
  rw [signedBandGain_def, probeLaserPowerPartial_def, bandGain_def]; ring

/-- Strict positivity of `bandGain Pin χ₀ Γ ħ μ Ωr n` for positive physical parameters and
`0 < Ωr n`. -/
theorem bandGain_pos {N : ℕ} {Pin χ₀ Γ ħ : ℝ} {μ Ωr : Fin N → ℝ} {n : Fin N}
    (hPin : 0 < Pin) (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) (hħ : 0 < ħ)
    (hμ : 0 < μ n) (hΩr : 0 < Ωr n) :
    0 < bandGain Pin χ₀ Γ ħ μ Ωr n := by
  rw [bandGain_def]
  have hden : 0 < ((∑ m : Fin N, Ωr m ^ 2) + Γ ^ 2) ^ 2 :=
    pow_pos (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun m _ ↦ sq_nonneg (Ωr m))
      (pow_pos hΓ 2)) 2
  exact mul_pos (mul_pos (probeLaserPower_pos hPin χ₀ Γ Ωr)
    (div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hχ₀) (pow_pos hΓ 2)) hΩr) hden)) (div_pos hμ hħ)

/-- Down-converted intermediate-frequency modulated data waveform
`Re (Es * exp (I * (δ * t - arg Er)))`. -/
noncomputable def ifModulatedData (Er Es : ℂ) (δ t : ℝ) : ℝ :=
  (Es * Complex.exp (Complex.I * ((δ * t - Complex.arg Er : ℝ) : ℂ))).re
/-- Definitional unfolding of `ifModulatedData`. -/
theorem ifModulatedData_def (Er Es : ℂ) (δ t : ℝ) :
    ifModulatedData Er Es δ t =
      (Es * Complex.exp (Complex.I * ((δ * t - Complex.arg Er : ℝ) : ℂ))).re := by rfl

/-- Continuous `ℝ`-linear quadrature functional `Es ↦ ifModulatedData Er Es δ t` on `ℂ`. -/
noncomputable def ifModulatedCLM (Er : ℂ) (δ t : ℝ) : ℂ →L[ℝ] ℝ :=
  let u : ℂ := Complex.exp (Complex.I * ((δ * t - Complex.arg Er : ℝ) : ℂ))
  u.re • Complex.reCLM - u.im • Complex.imCLM
/-- Evaluation of `ifModulatedCLM` as `ifModulatedData`. -/
@[simp]
theorem ifModulatedCLM_apply (Er Es : ℂ) (δ t : ℝ) :
    ifModulatedCLM Er δ t Es = ifModulatedData Er Es δ t := by
  simp only [ifModulatedCLM, ifModulatedData_def, sub_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, Complex.mul_re]; ring

/-- First-order linearized multi-band intermediate-frequency probe-laser power
`Pr + ∑ n, κ n * ifModulatedData (Er n) (Es n) (δ n) t`. -/
noncomputable def linearizedIfPower {N : ℕ} (Pr : ℝ) (κ : Fin N → ℝ) (Er Es : Fin N → ℂ)
    (δ : Fin N → ℝ) (t : ℝ) : ℝ :=
  Pr + ∑ n : Fin N, κ n * ifModulatedData (Er n) (Es n) (δ n) t
/-- Definitional unfolding of `linearizedIfPower`. -/
theorem linearizedIfPower_def {N : ℕ} (Pr : ℝ) (κ : Fin N → ℝ) (Er Es : Fin N → ℂ)
    (δ : Fin N → ℝ) (t : ℝ) :
    linearizedIfPower Pr κ Er Es δ t =
      Pr + ∑ n : Fin N, κ n * ifModulatedData (Er n) (Es n) (δ n) t := by rfl

/-- First-order linearized multi-band intermediate-frequency photocurrent
`Ir - ∑ n, κ n * ifModulatedData (Er n) (Es n) (δ n) t`. -/
noncomputable def linearizedIfPhotocurrent {N : ℕ} (Ir : ℝ) (κ : Fin N → ℝ) (Er Es : Fin N → ℂ)
    (δ : Fin N → ℝ) (t : ℝ) : ℝ :=
  Ir - ∑ n : Fin N, κ n * ifModulatedData (Er n) (Es n) (δ n) t
/-- Definitional unfolding of `linearizedIfPhotocurrent`. -/
theorem linearizedIfPhotocurrent_def {N : ℕ} (Ir : ℝ) (κ : Fin N → ℝ) (Er Es : Fin N → ℂ)
    (δ : Fin N → ℝ) (t : ℝ) :
    linearizedIfPhotocurrent Ir κ Er Es δ t =
      Ir - ∑ n : Fin N, κ n * ifModulatedData (Er n) (Es n) (δ n) t := by rfl

/-- Equivalence between `linearizedIfPhotocurrent` and `linearizedIfPower` with negated gains. -/
theorem linearizedIfPhotocurrent_eq_linearizedIfPower_neg {N : ℕ} (Ir : ℝ) (κ : Fin N → ℝ)
    (Er Es : Fin N → ℂ) (δ : Fin N → ℝ) (t : ℝ) :
    linearizedIfPhotocurrent Ir κ Er Es δ t =
      linearizedIfPower Ir (fun n ↦ -κ n) Er Es δ t := by
  rw [linearizedIfPhotocurrent_def, linearizedIfPower_def, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Equivalence between `linearizedIfPhotocurrent` with positive gains `bandGain` and
`linearizedIfPower` with signed Fréchet gains `signedBandGain`. -/
theorem linearizedIfPhotocurrent_eq_signed {N : ℕ} (Iin χ₀ Γ ħ : ℝ) (μ Ωr : Fin N → ℝ)
    (Er Es : Fin N → ℂ) (δ : Fin N → ℝ) (t : ℝ) :
    linearizedIfPhotocurrent (dcBiasCurrent Iin χ₀ Γ Ωr) (bandGain Iin χ₀ Γ ħ μ Ωr)
        Er Es δ t =
      linearizedIfPower (dcBiasPower Iin χ₀ Γ Ωr) (signedBandGain Iin χ₀ Γ ħ μ Ωr)
        Er Es δ t := by
  rw [linearizedIfPhotocurrent_eq_linearizedIfPower_neg, dcBiasCurrent_def, linearizedIfPower_def,
    linearizedIfPower_def]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [signedBandGain_eq_neg_bandGain]

private lemma hasFDerivAt_norm_add_zero {Er : ℂ} (hEr : Er ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ‖Er + w‖)
      ((Er.re / ‖Er‖) • Complex.reCLM + (Er.im / ‖Er‖) • Complex.imCLM) 0 := by
  have hpos : 0 < ‖Er‖ := norm_pos_iff.mpr hEr
  have hsq_eq : Er.re ^ 2 + Er.im ^ 2 = ‖Er‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq_ne : (Er.re + (0 : ℂ).re) ^ 2 + (Er.im + (0 : ℂ).im) ^ 2 ≠ 0 := by
    simp only [Complex.zero_re, Complex.zero_im, add_zero, hsq_eq]; exact pow_ne_zero 2 hpos.ne'
  have hre1 : HasFDerivAt (fun w : ℂ ↦ Er.re + w.re) _ 0 :=
    (hasFDerivAt_const Er.re (0 : ℂ)).fun_add Complex.reCLM.hasFDerivAt
  have him1 : HasFDerivAt (fun w : ℂ ↦ Er.im + w.im) _ 0 :=
    (hasFDerivAt_const Er.im (0 : ℂ)).fun_add Complex.imCLM.hasFDerivAt
  have hre := (hasDerivAt_pow 2 (Er.re + (0 : ℂ).re)).comp_hasFDerivAt (0 : ℂ) hre1
  have him := (hasDerivAt_pow 2 (Er.im + (0 : ℂ).im)).comp_hasFDerivAt (0 : ℂ) him1
  have hquad : HasFDerivAt (fun w : ℂ ↦ (Er.re + w.re) ^ 2 + (Er.im + w.im) ^ 2) _ 0 :=
    hre.fun_add him
  have hsqrt := (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt (0 : ℂ) hquad
  have hfun : (fun w : ℂ ↦ ‖Er + w‖) =
      fun w : ℂ ↦ Real.sqrt ((Er.re + w.re) ^ 2 + (Er.im + w.im) ^ 2) := by
    ext w; rw [Complex.norm_def, Complex.normSq_apply]
    congr 1; simp only [Complex.add_re, Complex.add_im]; ring
  rw [hfun]; refine hsqrt.congr_fderiv ?_; ext w
  simp only [add_apply, smul_apply, zero_add, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.zero_re, Complex.zero_im, add_zero, hsq_eq, Real.sqrt_sq hpos.le, smul_eq_mul]
  norm_num; field_simp [hpos.ne']

private lemma hasFDerivAt_rfRabiFreq_zero (μ ħ : ℝ) {Er : ℂ} (hEr : Er ≠ 0) (δ t : ℝ) :
    HasFDerivAt (fun Es : ℂ ↦ rfRabiFreq μ ħ Er Es δ t)
      ((μ / ħ) • ifModulatedCLM Er δ t) 0 := by
  have hpos : 0 < ‖Er‖ := norm_pos_iff.mpr hEr
  have hEr_c : (‖Er‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  let v : ℂ := Complex.exp (Complex.I * ((δ * t : ℝ) : ℂ))
  let M : ℂ →L[ℝ] ℂ := (v • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hnorm := hasFDerivAt_norm_add_zero hEr
  rw [← map_zero M] at hnorm
  have hcomp := (hnorm.comp (0 : ℂ) M.hasFDerivAt).const_mul (μ / ħ)
  have hfun : (fun Es : ℂ ↦ rfRabiFreq μ ħ Er Es δ t) = fun Es : ℂ ↦ (μ / ħ) * ‖Er + M Es‖ := by
    ext Es; simp [rfRabiFreq_def, heterodyneBaseband_def, M, v, mul_comm]
  rw [hfun]; refine hcomp.congr_fderiv ?_; ext Es
  simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply, ifModulatedCLM_apply,
    ifModulatedData_def, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, M]
  congr 1
  have hM_apply : ((v • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Es = Es * v := by
    simp [mul_comm]
  have hstar_mul : (Er.re / ‖Er‖) * (Es * v).re + (Er.im / ‖Er‖) * (Es * v).im =
      ((star Er / (‖Er‖ : ℂ)) * (Es * v)).re := by
    simp only [div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hpolar : star Er / (‖Er‖ : ℂ) = Complex.exp (-Complex.I * ((Complex.arg Er : ℝ) : ℂ)) := by
    rw [div_eq_iff hEr_c, Complex.star_def]
    have h1 := congrArg star (Complex.norm_mul_exp_arg_mul_I Er)
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, mul_neg] at h1
    rw [← h1]; congr 2; ring
  rw [hM_apply, hstar_mul, hpolar]; congr 1; dsimp only [v]
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Exact `ℝ`-Fréchet differentiability of the multi-band heterodyne probe-laser power map at
`Es = 0` when `0 < Γ` and `∀ n, Er n ≠ 0`: its first-order Taylor expansion around `Es = 0` equals
`linearizedIfPower` with DC bias `dcBiasPower Pin χ₀ Γ Ωr` and gain vector
`signedBandGain Pin χ₀ Γ ħ μ Ωr`, where `Ωr n = laserRabiFreq (μ n) ħ (Er n)`. -/
theorem hasFDerivAt_heterodyne_probeLaserPower_zero {N : ℕ} (Pin χ₀ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (ħ : ℝ) (μ : Fin N → ℝ) {Er : Fin N → ℂ} (hEr : ∀ n, Er n ≠ 0) (δ : Fin N → ℝ) (t : ℝ) :
    let Ωr : Fin N → ℝ := fun n ↦ laserRabiFreq (μ n) ħ (Er n)
    let L : (Fin N → ℂ) →L[ℝ] ℝ :=
      ∑ n : Fin N, signedBandGain Pin χ₀ Γ ħ μ Ωr n •
        (ifModulatedCLM (Er n) (δ n) t).comp (ContinuousLinearMap.proj (R := ℝ) n)
    HasFDerivAt
      (fun Es : Fin N → ℂ ↦
        probeLaserPower Pin χ₀ Γ (fun n ↦ rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t))
      L 0 ∧
    ∀ Es : Fin N → ℂ,
      probeLaserPower Pin χ₀ Γ (fun n ↦ rfRabiFreq (μ n) ħ (Er n) 0 (δ n) t) + L Es =
        linearizedIfPower (dcBiasPower Pin χ₀ Γ Ωr) (signedBandGain Pin χ₀ Γ ħ μ Ωr) Er Es δ t := by
  intro Ωr L
  have hΩr_zero : (fun n : Fin N ↦ rfRabiFreq (μ n) ħ (Er n) 0 (δ n) t) = Ωr := by
    ext n; exact rfRabiFreq_zero_data (μ n) ħ (Er n) (δ n) t
  have hinner : HasFDerivAt
      (fun Es : Fin N → ℂ ↦ fun n : Fin N ↦ rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t)
      (ContinuousLinearMap.pi fun n : Fin N ↦
        ((μ n / ħ) • ifModulatedCLM (Er n) (δ n) t).comp (ContinuousLinearMap.proj (R := ℝ) n))
      0 := by
    rw [hasFDerivAt_pi]
    intro n
    have hn := (hasFDerivAt_rfRabiFreq_zero (μ n) ħ (hEr n) (δ n) t).comp (0 : Fin N → ℂ)
      (ContinuousLinearMap.proj (R := ℝ) n).hasFDerivAt
    exact hn
  have houter : HasFDerivAt (probeLaserPower Pin χ₀ Γ)
      (∑ n : Fin N,
        (ContinuousLinearMap.proj (R := ℝ) n).smulRight (probeLaserPowerPartial Pin χ₀ Γ Ωr n))
      (fun n : Fin N ↦ rfRabiFreq (μ n) ħ (Er n) ((0 : Fin N → ℂ) n) (δ n) t) := by
    simpa only [Pi.zero_apply, hΩr_zero] using hasFDerivAt_probeLaserPower Pin χ₀ hΓ Ωr
  have hcomp0 := houter.comp (0 : Fin N → ℂ) hinner
  have hcomp : HasFDerivAt
      (fun Es : Fin N → ℂ ↦
        probeLaserPower Pin χ₀ Γ (fun n ↦ rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t)) L 0 := by
    refine hcomp0.congr_fderiv ?_
    ext Es
    simp only [L, ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, smul_apply, signedBandGain_def,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  refine ⟨hcomp, fun Es ↦ ?_⟩
  rw [hΩr_zero, ← dcBiasPower_def]
  simp [L, linearizedIfPower_def]

/-- Exact `ℝ`-Fréchet differentiability of the multi-band heterodyne output photocurrent map at
`Es = 0` when `0 < Γ` and `∀ n, Er n ≠ 0`: its first-order Taylor expansion around `Es = 0`
equals `linearizedIfPhotocurrent` with DC bias `dcBiasCurrent Iin χ₀ Γ Ωr` and positive gain
vector `bandGain Iin χ₀ Γ ħ μ Ωr`, where `Ωr n = laserRabiFreq (μ n) ħ (Er n)`. -/
theorem hasFDerivAt_heterodyne_outputPhotocurrent_zero {N : ℕ} (Iin χ₀ : ℝ) {Γ : ℝ}
    (hΓ : 0 < Γ) (ħ : ℝ) (μ : Fin N → ℝ) {Er : Fin N → ℂ} (hEr : ∀ n, Er n ≠ 0)
    (δ : Fin N → ℝ) (t : ℝ) :
    let Ωr : Fin N → ℝ := fun n ↦ laserRabiFreq (μ n) ħ (Er n)
    let L : (Fin N → ℂ) →L[ℝ] ℝ :=
      ∑ n : Fin N, signedBandGain Iin χ₀ Γ ħ μ Ωr n •
        (ifModulatedCLM (Er n) (δ n) t).comp (ContinuousLinearMap.proj (R := ℝ) n)
    HasFDerivAt
      (fun Es : Fin N → ℂ ↦
        outputPhotocurrent Iin χ₀ Γ (fun n ↦ rfRabiFreq (μ n) ħ (Er n) (Es n) (δ n) t))
      L 0 ∧
    ∀ Es : Fin N → ℂ,
      outputPhotocurrent Iin χ₀ Γ (fun n ↦ rfRabiFreq (μ n) ħ (Er n) 0 (δ n) t) + L Es =
        linearizedIfPhotocurrent (dcBiasCurrent Iin χ₀ Γ Ωr) (bandGain Iin χ₀ Γ ħ μ Ωr)
          Er Es δ t := by
  intro Ωr L
  obtain ⟨hfd, hlin⟩ := hasFDerivAt_heterodyne_probeLaserPower_zero Iin χ₀ hΓ ħ μ hEr δ t
  refine ⟨hfd, fun Es ↦ ?_⟩
  exact (hlin Es).trans (linearizedIfPhotocurrent_eq_signed Iin χ₀ Γ ħ μ Ωr Er Es δ t).symm

/-! ### Digital Baseband Harmonic Quadrature Demodulation and Noise/SNR -/

/-- Finite-window complex quadrature (I/Q) demodulator
`(2 / T) * ∫ t in 0..T, y t * exp (-I * (δ * t - θ))`. -/
noncomputable def iqDemodulate (y : ℝ → ℝ) (δ θ T : ℝ) : ℂ :=
  ((2 / T : ℝ) : ℂ) *
    ∫ t in (0 : ℝ)..T, (y t : ℂ) * Complex.exp (-Complex.I * ((δ * t - θ : ℝ) : ℂ))

/-- Definitional unfolding of `iqDemodulate`. -/
theorem iqDemodulate_def (y : ℝ → ℝ) (δ θ T : ℝ) :
    iqDemodulate y δ θ T =
      ((2 / T : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..T, (y t : ℂ) * Complex.exp (-Complex.I * ((δ * t - θ : ℝ) : ℂ)) := by
  rfl

private lemma continuous_cexp_add (a b : ℝ) (s : ℂ) :
    Continuous (fun t : ℝ ↦ Complex.exp (s * ((a * t + b : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_id).add continuous_const)))

private lemma continuous_cexp_sub (a b : ℝ) (s : ℂ) :
    Continuous (fun t : ℝ ↦ Complex.exp (s * ((a * t - b : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_id).sub continuous_const)))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj_int := hf j (Finset.mem_insert_self j s)
    simp only [Finset.sum_insert hj]
    exact ⟨hj_int.add hint_s, by rw [intervalIntegral.integral_add hj_int hint_s, heq_s]⟩

private lemma integral_exp_int_period {T : ℝ} (hT : 0 < T) {m : ℤ} (hm : m ≠ 0) (φ : ℝ) :
    (∫ t in (0 : ℝ)..T,
      Complex.exp (Complex.I * ((((2 * Real.pi / T) * (m : ℝ)) * t + φ : ℝ) : ℂ))) = 0 := by
  set ω : ℝ := (2 * Real.pi / T) * (m : ℝ)
  have hω : ω ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT.ne')
    (Int.cast_ne_zero.mpr hm)
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  let F : ℝ → ℂ := fun t ↦
    (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * ((ω * t + φ : ℝ) : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (Complex.exp (Complex.I * ((ω * t + φ : ℝ) : ℂ))) t := fun t _ ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ Complex.I * ((ω * u + φ : ℝ) : ℂ))
        (Complex.I * (ω : ℂ)) t :=
      ((((hasDerivAt_id t).const_mul ω).add_const φ).congr_deriv (by ring)).ofReal_comp.const_mul
        Complex.I
    have hF := ((Complex.hasDerivAt_exp _).comp t hmul).const_mul (Complex.I * (ω : ℂ))⁻¹
    exact hF.congr_deriv (by field_simp [Complex.I_ne_zero, hω_c])
  have hint : IntervalIntegrable _ volume 0 T :=
    (continuous_cexp_add ω φ Complex.I).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFT : Complex.exp (Complex.I * ((ω * T + φ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((ω * 0 + φ : ℝ) : ℂ)) := by
    have hωT : ω * T = (m : ℝ) * (2 * Real.pi) := by dsimp only [ω]; field_simp [hT.ne']
    have harg : Complex.I * ((ω * T + φ : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + Complex.I * (φ : ℂ) := by
      rw [hωT]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, mul_zero, zero_add]
  dsimp only [F]; rw [hFT, sub_self]

/-- Exact multi-band quadrature demodulation: when the intermediate frequencies
`δ m = (2 * π / T) * k m` lie on distinct positive integer harmonics (`0 < k m`, `Injective k`) of
the integration window `0 < T`, `iqDemodulate` applied to `linearizedIfPower Pr κ Er Es δ` at
frequency `δ n` and phase `arg (Er n)` recovers `(κ n : ℂ) * Es n`. -/
theorem iqDemodulate_linearizedIfPower {N : ℕ} {T : ℝ} (hT : 0 < T) (Pr : ℝ)
    (κ : Fin N → ℝ) (Er Es : Fin N → ℂ) {δ : Fin N → ℝ} {k : Fin N → ℕ}
    (hk_pos : ∀ m, 0 < k m) (hk_inj : Function.Injective k)
    (hδ : ∀ m, δ m = (2 * Real.pi / T) * (k m : ℝ)) (n : Fin N) :
    iqDemodulate (linearizedIfPower Pr κ Er Es δ) (δ n) (Complex.arg (Er n)) T =
      (κ n : ℂ) * Es n := by
  rw [iqDemodulate_def]
  set θ : Fin N → ℝ := fun m ↦ Complex.arg (Er m)
  let dcFun : ℝ → ℂ := fun t ↦ (Pr : ℂ) * Complex.exp (-Complex.I * ((δ n * t - θ n : ℝ) : ℂ))
  let bandFun : Fin N → ℝ → ℂ := fun m t ↦
    (κ m : ℂ) * (ifModulatedData (Er m) (Es m) (δ m) t : ℂ) *
      Complex.exp (-Complex.I * ((δ n * t - θ n : ℝ) : ℂ))
  have hdc_int : IntervalIntegrable dcFun volume 0 T :=
    (continuous_const.mul (continuous_cexp_sub (δ n) (θ n) (-Complex.I))).intervalIntegrable 0 T
  have hband_int : ∀ m ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (bandFun m) volume 0 T := fun m _ ↦
    ((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_const.mul (continuous_cexp_sub (δ m) (θ m) Complex.I))))).mul
      (continuous_cexp_sub (δ n) (θ n) (-Complex.I))).intervalIntegrable 0 T
  obtain ⟨hsum_int, hsum_eq⟩ := intervalIntegral_finset_sum Finset.univ hband_int
  have hexpand : (fun t : ℝ ↦ (linearizedIfPower Pr κ Er Es δ t : ℂ) *
        Complex.exp (-Complex.I * ((δ n * t - θ n : ℝ) : ℂ))) =
      fun t : ℝ ↦ dcFun t + ∑ m : Fin N, bandFun m t := by
    ext t; simp only [linearizedIfPower_def, dcFun, bandFun, θ, Complex.ofReal_add,
      Complex.ofReal_sum, Complex.ofReal_mul, add_mul, Finset.sum_mul]
  rw [hexpand, intervalIntegral.integral_add hdc_int hsum_int, hsum_eq]
  have hdc_zero : (∫ t in (0 : ℝ)..T, dcFun t) = 0 := by
    have hrew : dcFun = fun t : ℝ ↦ (Pr : ℂ) * Complex.exp (Complex.I *
        ((((2 * Real.pi / T) * ((-(k n : ℤ) : ℤ) : ℝ)) * t + θ n : ℝ) : ℂ)) := by
      ext t; dsimp only [dcFun]; rw [hδ n]; congr 2; push_cast; ring
    have hm_ne : (-(k n : ℤ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (hk_pos n).ne')
    rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_period hT hm_ne (θ n), mul_zero]
  have hband_eval : ∀ m : Fin N, (∫ t in (0 : ℝ)..T, bandFun m t) =
      if m = n then ((T / 2 : ℝ) : ℂ) * ((κ n : ℂ) * Es n) else 0 := fun m ↦ by
    let coFun : ℝ → ℂ := fun t ↦ ((κ m : ℂ) * Es m / 2) * Complex.exp (Complex.I *
      ((((2 * Real.pi / T) * (((k m : ℤ) - (k n : ℤ) : ℤ) : ℝ)) * t + (θ n - θ m) : ℝ) : ℂ))
    let imFun : ℝ → ℂ := fun t ↦ ((κ m : ℂ) * star (Es m) / 2) * Complex.exp (Complex.I *
      ((((2 * Real.pi / T) * ((-((k m : ℤ) + (k n : ℤ)) : ℤ) : ℝ)) * t + (θ m + θ n) : ℝ) : ℂ))
    have hsplit : ∀ t : ℝ, bandFun m t = coFun t + imFun t := fun t ↦ by
      dsimp only [bandFun, coFun, imFun]
      rw [ifModulatedData_def, show Complex.arg (Er m) = θ m from rfl, Complex.re_eq_add_conj]
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal,
        Complex.star_def, neg_mul]
      have h1 : Complex.exp (Complex.I * ((δ m * t - θ m : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((δ n * t - θ n : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((((2 * Real.pi / T) * (((k m : ℤ) - (k n : ℤ) : ℤ) : ℝ)) * t +
            (θ n - θ m) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, hδ m, hδ n]; congr 1; push_cast; ring
      have h2 : Complex.exp (-(Complex.I * ((δ m * t - θ m : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * ((δ n * t - θ n : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((((2 * Real.pi / T) * ((-((k m : ℤ) + (k n : ℤ)) : ℤ) : ℝ)) *
            t + (θ m + θ n) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, hδ m, hδ n]; congr 1; push_cast; ring
      calc (κ m : ℂ) * ((Es m * Complex.exp (Complex.I * ((δ m * t - θ m : ℝ) : ℂ)) +
              (starRingEnd ℂ) (Es m) *
                Complex.exp (-(Complex.I * ((δ m * t - θ m : ℝ) : ℂ)))) / 2) *
              Complex.exp (-(Complex.I * ((δ n * t - θ n : ℝ) : ℂ)))
          = ((κ m : ℂ) * Es m / 2) * (Complex.exp (Complex.I * ((δ m * t - θ m : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((δ n * t - θ n : ℝ) : ℂ)))) +
            ((κ m : ℂ) * (starRingEnd ℂ) (Es m) / 2) *
              (Complex.exp (-(Complex.I * ((δ m * t - θ m : ℝ) : ℂ))) *
                Complex.exp (-(Complex.I * ((δ n * t - θ n : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [h1, h2]
    have hco_int : IntervalIntegrable coFun volume 0 T :=
      (continuous_const.mul (continuous_cexp_add _ _ Complex.I)).intervalIntegrable 0 T
    have him_int : IntervalIntegrable imFun volume 0 T :=
      (continuous_const.mul (continuous_cexp_add _ _ Complex.I)).intervalIntegrable 0 T
    simp_rw [hsplit]; rw [intervalIntegral.integral_add hco_int him_int]
    have him_zero : (∫ t in (0 : ℝ)..T, imFun t) = 0 := by
      have hsum_ne : (-((k m : ℤ) + (k n : ℤ))) ≠ 0 :=
        neg_ne_zero.mpr (add_pos (Nat.cast_pos.mpr (hk_pos m)) (Nat.cast_pos.mpr (hk_pos n))).ne'
      dsimp only [imFun]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_period hT hsum_ne (θ m + θ n),
        mul_zero]
    rw [him_zero, add_zero]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]
      have hco_const : coFun = fun _ : ℝ ↦ (κ m : ℂ) * Es m / 2 := by ext t; simp [coFun]
      rw [hco_const, intervalIntegral.integral_const]; simp only [sub_zero, Complex.real_smul]
      push_cast; ring
    · simp only [hmn, ↓reduceIte]
      have hdiff_ne : ((k m : ℤ) - (k n : ℤ)) ≠ 0 := fun h0 ↦
        hmn (hk_inj (Nat.cast_injective (sub_eq_zero.mp h0)))
      dsimp only [coFun]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_period hT hdiff_ne (θ n - θ m),
        mul_zero]
  rw [hdc_zero, zero_add, Finset.sum_congr rfl fun m _ ↦ hband_eval m]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  push_cast; field_simp [hT_c]

/-- Exact multi-band quadrature demodulation of `linearizedIfPhotocurrent Ir κ Er Es δ`:
when `δ m = (2 * π / T) * k m` for distinct positive integer harmonics `k m` (`0 < T`),
`iqDemodulate` yields `-((κ n : ℂ) * Es n)`, and sign-inverting recovers `(κ n : ℂ) * Es n`. -/
theorem iqDemodulate_linearizedIfPhotocurrent {N : ℕ} {T : ℝ} (hT : 0 < T) (Ir : ℝ)
    (κ : Fin N → ℝ) (Er Es : Fin N → ℂ) {δ : Fin N → ℝ} {k : Fin N → ℕ}
    (hk_pos : ∀ m, 0 < k m) (hk_inj : Function.Injective k)
    (hδ : ∀ m, δ m = (2 * Real.pi / T) * (k m : ℝ)) (n : Fin N) :
    iqDemodulate (linearizedIfPhotocurrent Ir κ Er Es δ) (δ n) (Complex.arg (Er n)) T =
        -((κ n : ℂ) * Es n) ∧
      -iqDemodulate (linearizedIfPhotocurrent Ir κ Er Es δ) (δ n) (Complex.arg (Er n)) T =
        (κ n : ℂ) * Es n := by
  have hfun : linearizedIfPhotocurrent Ir κ Er Es δ =
      linearizedIfPower Ir (fun m ↦ -κ m) Er Es δ := by
    ext t
    exact linearizedIfPhotocurrent_eq_linearizedIfPower_neg Ir κ Er Es δ t
  have h1 : iqDemodulate (linearizedIfPhotocurrent Ir κ Er Es δ) (δ n)
      (Complex.arg (Er n)) T = -((κ n : ℂ) * Es n) := by
    rw [hfun, iqDemodulate_linearizedIfPower hT Ir (fun m ↦ -κ m) Er Es hk_pos hk_inj hδ n]
    simp
  exact ⟨h1, by rw [h1, neg_neg]⟩

/-- Noisy digital baseband output `(κ : ℂ) * Es + z` of a single band. -/
noncomputable def digitalBasebandSignal (κ : ℝ) (Es z : ℂ) : ℂ := (κ : ℂ) * Es + z
/-- Definitional unfolding of `digitalBasebandSignal`. -/
theorem digitalBasebandSignal_def (κ : ℝ) (Es z : ℂ) :
    digitalBasebandSignal κ Es z = (κ : ℂ) * Es + z := by rfl

/-! ### Appendix B Blackbody Derivation, Multi-Band Noise Variances, and Band SNR -/

/-- Bose–Einstein thermal photon occupation number `1 / (exp (ħ * ω / (kB * Ta)) - 1)`. -/
noncomputable def boseEinsteinOccupation (ħ ω kB Ta : ℝ) : ℝ :=
  1 / (Real.exp (ħ * ω / (kB * Ta)) - 1)
/-- Definitional unfolding of `boseEinsteinOccupation`. -/
theorem boseEinsteinOccupation_def (ħ ω kB Ta : ℝ) :
    boseEinsteinOccupation ħ ω kB Ta = 1 / (Real.exp (ħ * ω / (kB * Ta)) - 1) := by rfl
/-- Strict positivity of `boseEinsteinOccupation` for positive physical parameters and `0 < Ta`. -/
theorem boseEinsteinOccupation_pos {ħ ω kB Ta : ℝ}
    (hħ : 0 < ħ) (hω : 0 < ω) (hkB : 0 < kB) (hTa : 0 < Ta) :
    0 < boseEinsteinOccupation ħ ω kB Ta := by
  rw [boseEinsteinOccupation_def]
  exact one_div_pos.mpr
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hħ hω) (mul_pos hkB hTa))))

/-- Electromagnetic mode density per unit volume per unit bandwidth `2 * ω ^ 2 / (π * c ^ 3)`. -/
noncomputable def modeDensityPerVolFreq (ω c : ℝ) : ℝ :=
  2 * ω ^ 2 / (Real.pi * c ^ 3)
/-- Definitional unfolding of `modeDensityPerVolFreq`. -/
theorem modeDensityPerVolFreq_def (ω c : ℝ) :
    modeDensityPerVolFreq ω c = 2 * ω ^ 2 / (Real.pi * c ^ 3) := by rfl
/-- Equivalence `modeDensityPerVolFreq (2 * π * f) c = 8 * π * f ^ 2 / c ^ 3` in cyclic
frequency `f`. -/
theorem modeDensityPerVolFreq_eq_freq (f c : ℝ) :
    modeDensityPerVolFreq (2 * Real.pi * f) c = 8 * Real.pi * f ^ 2 / c ^ 3 := by
  rw [modeDensityPerVolFreq_def]
  have hnum : 2 * (2 * Real.pi * f) ^ 2 = Real.pi * (8 * Real.pi * f ^ 2) := by ring
  rw [hnum, mul_div_mul_left _ _ Real.pi_ne_zero]

/-- Average electromagnetic energy per mode `(1 / 2 + boseEinsteinOccupation ħ ω kB Ta) * (ħ * ω)`
combining vacuum zero-point fluctuation and thermal blackbody radiation. -/
noncomputable def avgEnergyPerMode (ħ ω kB Ta : ℝ) : ℝ :=
  (1 / 2 + boseEinsteinOccupation ħ ω kB Ta) * (ħ * ω)
/-- Definitional unfolding of `avgEnergyPerMode`. -/
theorem avgEnergyPerMode_def (ħ ω kB Ta : ℝ) :
    avgEnergyPerMode ħ ω kB Ta = (1 / 2 + boseEinsteinOccupation ħ ω kB Ta) * (ħ * ω) := by rfl

/-- Total extrinsic blackbody-plus-vacuum spectral energy density
`modeDensityPerVolFreq ω c * avgEnergyPerMode ħ ω kB Ta`. -/
noncomputable def extrinsicSpectralEnergyDensity (ħ ω c kB Ta : ℝ) : ℝ :=
  modeDensityPerVolFreq ω c * avgEnergyPerMode ħ ω kB Ta
/-- Definitional unfolding of `extrinsicSpectralEnergyDensity`. -/
theorem extrinsicSpectralEnergyDensity_def (ħ ω c kB Ta : ℝ) :
    extrinsicSpectralEnergyDensity ħ ω c kB Ta =
      modeDensityPerVolFreq ω c * avgEnergyPerMode ħ ω kB Ta := by rfl
/-- Closed-form expression `ħ * ω ^ 3 * (2 * boseEinsteinOccupation ħ ω kB Ta + 1) / (π * c ^ 3)`
of `extrinsicSpectralEnergyDensity`. -/
theorem extrinsicSpectralEnergyDensity_eq (ħ ω c kB Ta : ℝ) :
    extrinsicSpectralEnergyDensity ħ ω c kB Ta =
      ħ * ω ^ 3 * (2 * boseEinsteinOccupation ħ ω kB Ta + 1) / (Real.pi * c ^ 3) := by
  rw [extrinsicSpectralEnergyDensity_def, modeDensityPerVolFreq_def, avgEnergyPerMode_def]
  ring

/-- Extrinsic electric-field noise spectral density
`ħ * ω ^ 3 * (2 * boseEinsteinOccupation ħ ω kB Ta + 1) / (π * ε₀ * c ^ 3)` (in
`V^2 * m^-2 * Hz^-1`). -/
noncomputable def extrinsicFieldSpectralDensity (ħ ω ε₀ c kB Ta : ℝ) : ℝ :=
  ħ * ω ^ 3 * (2 * boseEinsteinOccupation ħ ω kB Ta + 1) / (Real.pi * ε₀ * c ^ 3)
/-- Definitional unfolding of `extrinsicFieldSpectralDensity`. -/
theorem extrinsicFieldSpectralDensity_def (ħ ω ε₀ c kB Ta : ℝ) :
    extrinsicFieldSpectralDensity ħ ω ε₀ c kB Ta =
      ħ * ω ^ 3 * (2 * boseEinsteinOccupation ħ ω kB Ta + 1) / (Real.pi * ε₀ * c ^ 3) := by rfl

/-- Derivation of `extrinsicFieldSpectralDensity` from `extrinsicSpectralEnergyDensity` by
electric/magnetic equipartition `(1 / 2) * ε₀ * S_E = (1 / 2) * u_ext`. -/
theorem extrinsicFieldSpectralDensity_eq_from_energyDensity (ħ ω ε₀ c kB Ta : ℝ) :
    extrinsicFieldSpectralDensity ħ ω ε₀ c kB Ta =
      extrinsicSpectralEnergyDensity ħ ω c kB Ta / ε₀ := by
  rw [extrinsicFieldSpectralDensity_def, extrinsicSpectralEnergyDensity_eq, div_div,
    mul_right_comm Real.pi (c ^ 3) ε₀]

/-- Equivalent exponential-ratio form of `extrinsicFieldSpectralDensity` for positive `ħ, ω, kB`
and `Ta`. -/
theorem extrinsicFieldSpectralDensity_eq_exp_ratio {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (ε₀ c : ℝ) {kB Ta : ℝ} (hkB : 0 < kB) (hTa : 0 < Ta) :
    extrinsicFieldSpectralDensity ħ ω ε₀ c kB Ta =
      ħ * ω ^ 3 * (Real.exp (ħ * ω / (kB * Ta)) + 1) /
        (Real.pi * ε₀ * c ^ 3 * (Real.exp (ħ * ω / (kB * Ta)) - 1)) := by
  rw [extrinsicFieldSpectralDensity_def, boseEinsteinOccupation_def]
  have hexp_ne : Real.exp (ħ * ω / (kB * Ta)) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hħ hω) (mul_pos hkB hTa)))).ne'
  field_simp [hexp_ne]
  ring

/-- Strict positivity of `extrinsicFieldSpectralDensity` for positive physical parameters and
`0 < Ta`. -/
theorem extrinsicFieldSpectralDensity_pos {ħ ω ε₀ c kB Ta : ℝ}
    (hħ : 0 < ħ) (hω : 0 < ω) (hε₀ : 0 < ε₀) (hc : 0 < c) (hkB : 0 < kB) (hTa : 0 < Ta) :
    0 < extrinsicFieldSpectralDensity ħ ω ε₀ c kB Ta := by
  rw [extrinsicFieldSpectralDensity_def]
  have hbe := boseEinsteinOccupation_pos hħ hω hkB hTa
  positivity

/-- Intrinsic photodetector photon shot-noise variance `q * Ir * B`. -/
noncomputable def intrinsicNoiseVar (q Ir B : ℝ) : ℝ := q * Ir * B
/-- Definitional unfolding of `intrinsicNoiseVar`. -/
theorem intrinsicNoiseVar_def (q Ir B : ℝ) : intrinsicNoiseVar q Ir B = q * Ir * B := by rfl

/-- Extrinsic amplified blackbody-plus-vacuum noise variance `κ ^ 2 * B * Sn`. -/
noncomputable def extrinsicNoiseVar (κ B Sn : ℝ) : ℝ := κ ^ 2 * B * Sn
/-- Definitional unfolding of `extrinsicNoiseVar`. -/
theorem extrinsicNoiseVar_def (κ B Sn : ℝ) : extrinsicNoiseVar κ B Sn = κ ^ 2 * B * Sn := by rfl

/-- Total baseband additive noise variance
`intrinsicNoiseVar q Ir B + extrinsicNoiseVar κ B Sn`. -/
noncomputable def totalNoiseVar (q Ir κ B Sn : ℝ) : ℝ :=
  intrinsicNoiseVar q Ir B + extrinsicNoiseVar κ B Sn
/-- Definitional unfolding of `totalNoiseVar`. -/
theorem totalNoiseVar_def (q Ir κ B Sn : ℝ) :
    totalNoiseVar q Ir κ B Sn = intrinsicNoiseVar q Ir B + extrinsicNoiseVar κ B Sn := by rfl
/-- Strict positivity of `totalNoiseVar q Ir κ B Sn` when `0 < q`, `0 < Ir`, `0 < B`, and
`0 ≤ Sn`. -/
theorem totalNoiseVar_pos {q Ir B Sn : ℝ} (hq : 0 < q) (hIr : 0 < Ir)
    (hB : 0 < B) (hSn : 0 ≤ Sn) (κ : ℝ) :
    0 < totalNoiseVar q Ir κ B Sn := by
  rw [totalNoiseVar_def, intrinsicNoiseVar_def, extrinsicNoiseVar_def]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hq hIr) hB)
    (mul_nonneg (mul_nonneg (sq_nonneg κ) hB.le) hSn)

/-- Baseband signal-to-noise ratio `κ ^ 2 * ‖Es‖ ^ 2 / (κ ^ 2 * B * Sn + q * Ir * B)`. -/
noncomputable def bandSNR (κ : ℝ) (Es : ℂ) (B q Sn Ir : ℝ) : ℝ :=
  κ ^ 2 * ‖Es‖ ^ 2 / (κ ^ 2 * B * Sn + q * Ir * B)
/-- Definitional unfolding of `bandSNR`. -/
theorem bandSNR_def (κ : ℝ) (Es : ℂ) (B q Sn Ir : ℝ) :
    bandSNR κ Es B q Sn Ir = κ ^ 2 * ‖Es‖ ^ 2 / (κ ^ 2 * B * Sn + q * Ir * B) := by rfl

/-- Identification of `bandSNR` denominator with `totalNoiseVar`. -/
theorem bandSNR_eq_div_totalNoiseVar (κ : ℝ) (Es : ℂ) (B q Sn Ir : ℝ) :
    bandSNR κ Es B q Sn Ir = κ ^ 2 * ‖Es‖ ^ 2 / totalNoiseVar q Ir κ B Sn := by
  rw [bandSNR_def, totalNoiseVar_def, intrinsicNoiseVar_def, extrinsicNoiseVar_def]; ring_nf

/-- Equivalent gain-ratio form `‖Es‖ ^ 2 / (B * Sn + (Ir / κ ^ 2) * q * B)` of `bandSNR` whenever
`κ ≠ 0`. -/
theorem bandSNR_eq_inv_gainRatio {κ : ℝ} (hκ : κ ≠ 0) (Es : ℂ) (B q Sn Ir : ℝ) :
    bandSNR κ Es B q Sn Ir = ‖Es‖ ^ 2 / (B * Sn + (Ir / κ ^ 2) * q * B) := by
  rw [bandSNR_def]
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hden : κ ^ 2 * B * Sn + q * Ir * B = κ ^ 2 * (B * Sn + (Ir / κ ^ 2) * q * B) := by
    field_simp [hκ2]
  rw [hden, mul_div_mul_left _ _ hκ2]

/-- Strict monotonicity of the band SNR with respect to the normalized squared-gain-to-bias ratio
`r = κ ^ 2 / Ir` on `(0, ∞)` when `Es ≠ 0`, `0 < B`, `0 < q`, and `0 ≤ Sn`. -/
theorem strictMonoOn_bandSNR_gainRatio {Es : ℂ} (hEs : Es ≠ 0) {B q Sn : ℝ}
    (hB : 0 < B) (hq : 0 < q) (hSn : 0 ≤ Sn) :
    StrictMonoOn (fun r : ℝ ↦ ‖Es‖ ^ 2 / (B * Sn + (1 / r) * q * B)) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := hr₁
  have hr₂_pos : 0 < r₂ := hr₂
  have hterm_lt : (1 / r₂) * (q * B) < (1 / r₁) * (q * B) :=
    mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hr₁_pos hlt) (mul_pos hq hB)
  have hden₂_pos : 0 < B * Sn + (1 / r₂) * q * B :=
    add_pos_of_nonneg_of_pos (mul_nonneg hB.le hSn)
      (mul_pos (mul_pos (one_div_pos.mpr hr₂_pos) hq) hB)
  exact div_lt_div_of_pos_left (pow_pos (norm_pos_iff.mpr hEs) 2) hden₂_pos (by linarith)

end Papers.arxiv_2505_24168
