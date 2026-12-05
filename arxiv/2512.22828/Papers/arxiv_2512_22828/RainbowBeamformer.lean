module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Ian P. Roberts, Wonjae Shin,
   "Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow
   Beamforming", arXiv:2512.22828 (v1), https://arxiv.org/abs/2512.22828v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DirichletKernel.Bounds
public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2512_22828.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Closed-Form Doppler-Aware Rainbow Beamformer (`arXiv:2512.22828v1`, Section III)

This module formalizes the frequency-dependent beamforming gain, exact feasibility impossibility,
closed-form rainbow beamformer `(τ⋆, φ⋆)`, and non-asymptotic beamforming gain loss analysis
(Proposition 1) from Section III of Park, Roberts, and Shin (`arXiv:2512.22828v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22828.bfGain`: Frequency-dependent JPTA beamforming gain `G(f, θ, τ, φ)`
  and periodicity/nonnegativity lemmas.
- `Papers.arxiv_2512_22828.phaseResidual`: Progressive phase residual across adjacent elements
  for Doppler-shifted pilot signals.
- `Papers.arxiv_2512_22828.bfGain_doppler_eq_normalizedPhaseGain`,
  `Papers.arxiv_2512_22828.bfGain_doppler_eq_sin_div`, `Papers.arxiv_2512_22828.bfGain_le`,
  `Papers.arxiv_2512_22828.bfGain_doppler_eq_max_iff`: Fejér–Dirichlet closed forms and peak
  gain characterization `G = N ↔ phaseResidual ∈ 2πℤ` for `2 ≤ N`.
- `Papers.arxiv_2512_22828.not_exists_exact_rainbow_beamformer`: Proof that no constant pair
  `(τ, φ)` achieves exact maximum gain `N` simultaneously across the entire field of view `fov β`
  when `2 ≤ N`.
- `Papers.arxiv_2512_22828.optimalDelay`, `Papers.arxiv_2512_22828.optimalPhase`,
  `Papers.arxiv_2512_22828.optimalPhaseMod`, `Papers.arxiv_2512_22828.bfGain_optimal_eq`:
  Closed-form rainbow beamformer `(τ⋆, φ⋆)` cancelling the linear `sin θ` phase term.
- `Papers.arxiv_2512_22828.bfGainLoss`, `Papers.arxiv_2512_22828.bfGainLossApprox`,
  `Papers.arxiv_2512_22828.bfGainLoss_le_worst_case`,
  `Papers.arxiv_2512_22828.bfGainLoss_le_quadratic`,
  `Papers.arxiv_2512_22828.abs_bfGainLoss_sub_quadratic_le`,
  `Papers.arxiv_2512_22828.bfGainLoss_le_approx`,
  `Papers.arxiv_2512_22828.abs_bfGainLoss_sub_approx_le`: Non-asymptotic gain-loss bounds,
  worst-case attainment at `±(π / 2 - β)` under the main-lobe condition, intermediate
  `N (N² - 1) / 12` quadratic enclosure, and quartic error bounds (Proposition 1).
- `Papers.arxiv_2512_22828.simLink_main_lobe_condition`,
  `Papers.arxiv_2512_22828.simLink_worst_case_bfGainLoss_lt`,
  `Papers.arxiv_2512_22828.simLink_uniform_bfGain_gt`: Rigorous verification on `simLink`
  that the worst-case beamforming gain loss is `< 2 × 10⁻⁴` and gain exceeds `63.999` across
  `fov β`.

## Source correspondence

- Section III, Eq. (8): `bfGain`, `bfGain_def`, `bfGain_nonneg`, `bfGain_add_two_pi`,
  `bfGain_add_int_mul_two_pi`.
- Section III, Eq. (9): `phaseResidual`, `phaseResidual_def`,
  `bfGain_doppler_eq_normalizedPhaseGain`, `bfGain_doppler_eq_sin_div`, `bfGain_le`.
- Section III, Eq. (10): `bfGain_doppler_eq_max_iff`.
- Section III, Eqs. (11)–(12): `phaseResidual_expanded`,
  `not_exists_exact_rainbow_beamformer`.
- Section III, Eqs. (13)–(15): `optimalDelay`, `optimalDelay_def`, `optimalDelay_eq`,
  `optimalPhase`, `optimalPhase_def`, `optimalPhase_eq`, `optimalPhaseMod`, `optimalPhaseMod_def`,
  `optimalPhaseMod_mem_Ico`, `bfGain_optimalPhaseMod_eq`, `phaseResidual_optimal`,
  `bfGain_optimal_eq`.
- Section III, Proposition 1, Eqs. (16)–(17): `bfGainLoss`, `bfGainLoss_def`, `bfGainLossApprox`,
  `bfGainLossApprox_def`, `bfGainLoss_eq_phaseGainLoss`, `bfGainLoss_eq_of_int`,
  `bfGainLoss_nonneg`, `bfGainLoss_neg`, `bfGainLoss_le_worst_case`, `bfGainLoss_neg_edge_eq`,
  `bfGainLossApprox_eq`, `bfGainLossApprox_le_worst_case`, `bfGainLoss_le_quadratic`,
  `abs_bfGainLoss_sub_quadratic_le`, `bfGainLoss_le_approx`, `abs_bfGainLoss_sub_approx_le`.
- Section III / Section V benchmark verification: `simLink_main_lobe_condition`,
  `simLink_worst_case_bfGainLoss_lt`, `simLink_uniform_bfGain_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_22828

noncomputable section

/-! ### 1. Frequency-Dependent Beamforming Gain and Fejér–Dirichlet Reduction -/

/-- Frequency-dependent JPTA beamforming gain `‖w(f, τ, φ)^H a(f, θ)‖² / N`. -/
def bfGain (p : SatelliteLink) (f θ τ φ : ℝ) : ℝ :=
  ‖star (jptaBeamformer p.N f τ φ) ⬝ᵥ arrayResponse p.N p.f_c f θ‖ ^ 2 / p.N

/-- Definitional unfolding of `bfGain`. -/
theorem bfGain_def (p : SatelliteLink) (f θ τ φ : ℝ) :
    bfGain p f θ τ φ =
      ‖star (jptaBeamformer p.N f τ φ) ⬝ᵥ arrayResponse p.N p.f_c f θ‖ ^ 2 / p.N :=
  rfl

/-- Nonnegativity of the frequency-dependent JPTA beamforming gain. -/
theorem bfGain_nonneg (p : SatelliteLink) (f θ τ φ : ℝ) :
    0 ≤ bfGain p f θ τ φ := by
  rw [bfGain_def]
  positivity

/-- Periodicity of `bfGain` under adding `2π` to the progressive phase shift `φ`. -/
@[simp]
theorem bfGain_add_two_pi (p : SatelliteLink) (f θ τ φ : ℝ) :
    bfGain p f θ τ (φ + 2 * Real.pi) = bfGain p f θ τ φ := by
  rw [bfGain_def, bfGain_def, jptaBeamformer_add_two_pi]

/-- Invariance of `bfGain` under shifting `φ` by an integer multiple of `2π`. -/
@[simp]
theorem bfGain_add_int_mul_two_pi (p : SatelliteLink) (f θ τ φ : ℝ) (γ : ℤ) :
    bfGain p f θ τ (φ + 2 * γ * Real.pi) = bfGain p f θ τ φ := by
  rw [bfGain_def, bfGain_def, jptaBeamformer_add_int_mul_two_pi]

/-- Progressive phase residual across adjacent ULA elements at angle `θ` under Doppler shift. -/
def phaseResidual (p : SatelliteLink) (θ τ φ : ℝ) : ℝ :=
  φ - 2 * Real.pi * (p.f_p + dopplerFreq p θ) * τ -
    Real.pi * ((p.f_p + dopplerFreq p θ) / p.f_c) * Real.sin θ

/-- Definitional unfolding of `phaseResidual`. -/
theorem phaseResidual_def (p : SatelliteLink) (θ τ φ : ℝ) :
    phaseResidual p θ τ φ =
      φ - 2 * Real.pi * (p.f_p + dopplerFreq p θ) * τ -
        Real.pi * ((p.f_p + dopplerFreq p θ) / p.f_c) * Real.sin θ :=
  rfl

/-- Expression of general JPTA beamforming gain via `Fourier.normalizedPhaseGain`. -/
theorem bfGain_eq_normalizedPhaseGain (p : SatelliteLink) (f θ τ φ : ℝ) :
    bfGain p f θ τ φ =
      Fourier.normalizedPhaseGain p.N
        (φ - 2 * Real.pi * f * τ - Real.pi * (f / p.f_c) * Real.sin θ) := by
  rw [bfGain_def, Fourier.normalizedPhaseGain_def, Fourier.phaseSum_def]
  congr 3
  change ∑ n : Fin p.N, star (jptaBeamformer p.N f τ φ n) * arrayResponse p.N p.f_c f θ n = _
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_jptaBeamformer_apply, arrayResponse_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Expression of Doppler-shifted JPTA beamforming gain via `Fourier.normalizedPhaseGain`. -/
theorem bfGain_doppler_eq_normalizedPhaseGain (p : SatelliteLink) (θ τ φ : ℝ) :
    bfGain p (p.f_p + dopplerFreq p θ) θ τ φ =
      Fourier.normalizedPhaseGain p.N (phaseResidual p θ τ φ) :=
  bfGain_eq_normalizedPhaseGain p (p.f_p + dopplerFreq p θ) θ τ φ

/-- Fejér–Dirichlet sine-squared quotient formula for Doppler-shifted beamforming gain. -/
theorem bfGain_doppler_eq_sin_div (p : SatelliteLink) (θ τ φ : ℝ)
    (hsin : Real.sin (phaseResidual p θ τ φ / 2) ≠ 0) :
    bfGain p (p.f_p + dopplerFreq p θ) θ τ φ =
      Real.sin (p.N * phaseResidual p θ τ φ / 2) ^ 2 /
        (p.N * Real.sin (phaseResidual p θ τ φ / 2) ^ 2) := by
  rw [bfGain_doppler_eq_normalizedPhaseGain, Fourier.normalizedPhaseGain_eq_sin_div_sin hsin]

/-- Global upper bound `bfGain p f θ τ φ ≤ p.N` on the JPTA beamforming gain. -/
theorem bfGain_le (p : SatelliteLink) (f θ τ φ : ℝ) :
    bfGain p f θ τ φ ≤ p.N := by
  rw [bfGain_eq_normalizedPhaseGain]
  exact Fourier.normalizedPhaseGain_le p.N_pos _

/-- Characterization of maximum beamforming gain `G = N` for arrays with `2 ≤ N`. -/
theorem bfGain_doppler_eq_max_iff (p : SatelliteLink) (hN : 2 ≤ p.N) (θ τ φ : ℝ) :
    bfGain p (p.f_p + dopplerFreq p θ) θ τ φ = p.N ↔
      ∃ γ : ℤ, phaseResidual p θ τ φ = 2 * γ * Real.pi := by
  rw [bfGain_doppler_eq_normalizedPhaseGain, Fourier.normalizedPhaseGain_eq_self_iff hN]

/-! ### 2. Quadratic Phase Expansion and Exact Feasibility Impossibility -/

/-- Expansion of the progressive phase residual as a quadratic polynomial in `sin θ`. -/
theorem phaseResidual_expanded (p : SatelliteLink) (θ τ φ : ℝ) :
    phaseResidual p θ τ φ =
      (φ - 2 * Real.pi * p.f_p * τ) +
        (2 * Real.pi * dopplerCoeff p * τ - Real.pi * (p.f_p / p.f_c)) * Real.sin θ +
        (Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2 := by
  rw [phaseResidual_def, dopplerFreq_def]
  ring

private lemma phaseResidual_eq_on_fov_of_two_pi_int (p : SatelliteLink) (τ φ : ℝ)
    (hγ : ∀ θ ∈ fov p.beta, ∃ γ : ℤ, phaseResidual p θ τ φ = 2 * γ * Real.pi)
    {a b : ℝ} (ha : a ∈ fov p.beta) (hb : b ∈ fov p.beta) (hab : a ≤ b) :
    phaseResidual p a τ φ = phaseResidual p b τ φ := by
  obtain ⟨γa, hga⟩ := hγ a ha
  obtain ⟨γb, hgb⟩ := hγ b hb
  have hcont : Continuous (fun θ ↦ phaseResidual p θ τ φ) := by
    simp_rw [phaseResidual_expanded]
    fun_prop
  have hsub : Set.Icc a b ⊆ fov p.beta := by
    intro x hx
    rw [mem_fov_iff] at ha hb ⊢
    rw [Set.mem_Icc] at hx
    constructor <;> linarith
  rcases lt_trichotomy γa γb with hlt | rfl | hgt
  · let m : ℝ := (2 * (γa : ℝ) + 1) * Real.pi
    have hle1 : phaseResidual p a τ φ ≤ m := by
      have hpi : 0 ≤ Real.pi := Real.pi_nonneg
      rw [hga]
      dsimp [m]
      linarith
    have hle2 : m ≤ phaseResidual p b τ φ := by
      have hab1 : (γa : ℝ) + 1 ≤ (γb : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hpi : 0 ≤ Real.pi := Real.pi_nonneg
      rw [hgb]
      dsimp [m]
      nlinarith
    obtain ⟨c, hcIcc, hgc⟩ :=
      intermediate_value_Icc hab hcont.continuousOn ⟨hle1, hle2⟩
    obtain ⟨γc, hgc'⟩ := hγ c (hsub hcIcc)
    have hmul : (2 * (γc : ℝ)) * Real.pi = (2 * (γa : ℝ) + 1) * Real.pi := by
      linarith
    have hcast : (2 * γc : ℤ) = 2 * γa + 1 := by
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
    omega
  · rw [hga, hgb]
  · let m : ℝ := (2 * (γb : ℝ) + 1) * Real.pi
    have hle1 : phaseResidual p b τ φ ≤ m := by
      have hpi : 0 ≤ Real.pi := Real.pi_nonneg
      rw [hgb]
      dsimp [m]
      linarith
    have hle2 : m ≤ phaseResidual p a τ φ := by
      have hba1 : (γb : ℝ) + 1 ≤ (γa : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hpi : 0 ≤ Real.pi := Real.pi_nonneg
      rw [hga]
      dsimp [m]
      nlinarith
    obtain ⟨c, hcIcc, hgc⟩ :=
      intermediate_value_Icc' hab hcont.continuousOn ⟨hle1, hle2⟩
    obtain ⟨γc, hgc'⟩ := hγ c (hsub hcIcc)
    have hmul : (2 * (γc : ℝ)) * Real.pi = (2 * (γb : ℝ) + 1) * Real.pi := by
      linarith
    have hcast : (2 * γc : ℤ) = 2 * γb + 1 := by
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
    omega

/-- No constant JPTA delay-phase pair `(τ, φ)` can achieve maximum beamforming gain `N`
simultaneously across the entire angular field of view when `2 ≤ N`. -/
theorem not_exists_exact_rainbow_beamformer (p : SatelliteLink) (hN : 2 ≤ p.N) :
    ¬ ∃ τ φ : ℝ, ∀ θ ∈ fov p.beta, bfGain p (p.f_p + dopplerFreq p θ) θ τ φ = p.N := by
  rintro ⟨τ, φ, hmax⟩
  have hγ : ∀ θ ∈ fov p.beta, ∃ γ : ℤ, phaseResidual p θ τ φ = 2 * γ * Real.pi :=
    fun θ hθ ↦ (bfGain_doppler_eq_max_iff p hN θ τ φ).mp (hmax θ hθ)
  let θ_edge : ℝ := Real.pi / 2 - p.beta
  have h0_mem : 0 ∈ fov p.beta := zero_mem_fov p.beta_lt_half_pi.le
  have hedge_mem : θ_edge ∈ fov p.beta := by
    rw [mem_fov_iff]
    dsimp [θ_edge]
    constructor <;> linarith [p.beta_lt_half_pi]
  have hneg_mem : -θ_edge ∈ fov p.beta := neg_mem_fov_iff.mpr hedge_mem
  have h0_le : 0 ≤ θ_edge := sub_nonneg.mpr p.beta_lt_half_pi.le
  have hneg_le : -θ_edge ≤ 0 := neg_nonpos.mpr h0_le
  have heq_pos : phaseResidual p 0 τ φ = phaseResidual p θ_edge τ φ :=
    phaseResidual_eq_on_fov_of_two_pi_int p τ φ hγ h0_mem hedge_mem h0_le
  have heq_neg : phaseResidual p (-θ_edge) τ φ = phaseResidual p 0 τ φ :=
    phaseResidual_eq_on_fov_of_two_pi_int p τ φ hγ hneg_mem h0_mem hneg_le
  have hsin_edge : Real.sin θ_edge = Real.cos p.beta := Real.sin_pi_div_two_sub p.beta
  have hsin_neg : Real.sin (-θ_edge) = -Real.cos p.beta := by
    rw [Real.sin_neg, hsin_edge]
  have h0_val : phaseResidual p 0 τ φ = φ - 2 * Real.pi * p.f_p * τ := by
    rw [phaseResidual_expanded]
    simp
  have hedge_val :
      phaseResidual p θ_edge τ φ =
        (φ - 2 * Real.pi * p.f_p * τ) +
          (2 * Real.pi * dopplerCoeff p * τ - Real.pi * (p.f_p / p.f_c)) * Real.cos p.beta +
          (Real.pi * dopplerCoeff p / p.f_c) * Real.cos p.beta ^ 2 := by
    rw [phaseResidual_expanded, hsin_edge]
  have hneg_val :
      phaseResidual p (-θ_edge) τ φ =
        (φ - 2 * Real.pi * p.f_p * τ) -
          (2 * Real.pi * dopplerCoeff p * τ - Real.pi * (p.f_p / p.f_c)) * Real.cos p.beta +
          (Real.pi * dopplerCoeff p / p.f_c) * Real.cos p.beta ^ 2 := by
    rw [phaseResidual_expanded, hsin_neg]
    ring
  have hquad_zero : (Real.pi * dopplerCoeff p / p.f_c) * Real.cos p.beta ^ 2 = 0 := by
    linarith
  have hcos_pos : 0 < Real.cos p.beta := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, p.beta_lt_half_pi⟩
    linarith [p.beta_nonneg, Real.pi_pos]
  have hcoeff_pos : 0 < Real.pi * dopplerCoeff p / p.f_c :=
    div_pos (mul_pos Real.pi_pos (dopplerCoeff_pos p)) p.f_c_pos
  have hprod_pos : 0 < (Real.pi * dopplerCoeff p / p.f_c) * Real.cos p.beta ^ 2 :=
    mul_pos hcoeff_pos (sq_pos_of_pos hcos_pos)
  linarith

/-! ### 3. Closed-Form Optimal Rainbow Beamformer -/

/-- Closed-form optimal progressive time delay `τ⋆ = f_p / (2 f_c α)` cancelling the linear
`sin θ` phase residual term. -/
def optimalDelay (p : SatelliteLink) : ℝ :=
  p.f_p / (2 * p.f_c * dopplerCoeff p)

/-- Definitional unfolding of `optimalDelay`. -/
theorem optimalDelay_def (p : SatelliteLink) :
    optimalDelay p = p.f_p / (2 * p.f_c * dopplerCoeff p) :=
  rfl

/-- Equivalent physical-parameter formula `τ⋆ = c (r_E + a_sat) / (2 f_c v_sat r_E)`. -/
theorem optimalDelay_eq (p : SatelliteLink) :
    optimalDelay p = p.c * (p.r_E + p.a_sat) / (2 * p.f_c * p.v_sat * p.r_E) := by
  rw [optimalDelay_def, dopplerCoeff_def]
  have hfp : p.f_p ≠ 0 := p.f_p_pos.ne'
  have hfc : p.f_c ≠ 0 := p.f_c_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have hv : p.v_sat ≠ 0 := p.v_sat_pos.ne'
  have hr : p.r_E ≠ 0 := p.r_E_pos.ne'
  have hra : p.r_E + p.a_sat ≠ 0 := (add_pos p.r_E_pos p.a_sat_pos).ne'
  field_simp

/-- Closed-form optimal progressive phase shift `φ⋆ = π f_p² / (α f_c) + 2 γ π` indexed by
integer branch `γ : ℤ`. -/
def optimalPhase (p : SatelliteLink) (γ : ℤ) : ℝ :=
  Real.pi * p.f_p ^ 2 / (dopplerCoeff p * p.f_c) + 2 * γ * Real.pi

/-- Definitional unfolding of `optimalPhase`. -/
theorem optimalPhase_def (p : SatelliteLink) (γ : ℤ) :
    optimalPhase p γ = Real.pi * p.f_p ^ 2 / (dopplerCoeff p * p.f_c) + 2 * γ * Real.pi :=
  rfl

/-- Equivalent physical-parameter formula for `optimalPhase`. -/
theorem optimalPhase_eq (p : SatelliteLink) (γ : ℤ) :
    optimalPhase p γ =
      Real.pi * p.f_p * p.c * (p.r_E + p.a_sat) / (p.f_c * p.v_sat * p.r_E) +
        2 * γ * Real.pi := by
  rw [optimalPhase_def, dopplerCoeff_def]
  have hfp : p.f_p ≠ 0 := p.f_p_pos.ne'
  have hfc : p.f_c ≠ 0 := p.f_c_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have hv : p.v_sat ≠ 0 := p.v_sat_pos.ne'
  have hr : p.r_E ≠ 0 := p.r_E_pos.ne'
  have hra : p.r_E + p.a_sat ≠ 0 := (add_pos p.r_E_pos p.a_sat_pos).ne'
  field_simp

/-- Principal-branch optimal progressive phase shift reduced modulo `2π` into `[0, 2π)`. -/
def optimalPhaseMod (p : SatelliteLink) : ℝ :=
  2 * Real.pi * Int.fract (p.f_p ^ 2 / (2 * dopplerCoeff p * p.f_c))

/-- Definitional unfolding of `optimalPhaseMod`. -/
theorem optimalPhaseMod_def (p : SatelliteLink) :
    optimalPhaseMod p = 2 * Real.pi * Int.fract (p.f_p ^ 2 / (2 * dopplerCoeff p * p.f_c)) :=
  rfl

/-- The principal-branch optimal progressive phase shift lies in `[0, 2π)`. -/
theorem optimalPhaseMod_mem_Ico (p : SatelliteLink) :
    optimalPhaseMod p ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [optimalPhaseMod_def, Set.mem_Ico]
  refine ⟨mul_nonneg Real.two_pi_pos.le (Int.fract_nonneg _), ?_⟩
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one _) Real.two_pi_pos

/-- Equivalence of beamforming gain under `optimalPhaseMod p` and `optimalPhase p 0`. -/
theorem bfGain_optimalPhaseMod_eq (p : SatelliteLink) (f θ τ : ℝ) :
    bfGain p f θ τ (optimalPhaseMod p) = bfGain p f θ τ (optimalPhase p 0) := by
  let u : ℝ := p.f_p ^ 2 / (2 * dopplerCoeff p * p.f_c)
  have hmod :
      optimalPhaseMod p = optimalPhase p 0 + 2 * ((-⌊u⌋ : ℤ) : ℝ) * Real.pi := by
    rw [optimalPhaseMod_def, optimalPhase_def, ← Int.self_sub_floor u]
    push_cast
    ring
  rw [hmod, bfGain_add_int_mul_two_pi]

/-- Residual phase under the closed-form optimal rainbow beamformer `(τ⋆, φ⋆)`. -/
theorem phaseResidual_optimal (p : SatelliteLink) (θ : ℝ) (γ : ℤ) :
    phaseResidual p θ (optimalDelay p) (optimalPhase p γ) =
      2 * γ * Real.pi + (Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2 := by
  rw [phaseResidual_expanded, optimalDelay_def, optimalPhase_def]
  have hfc : p.f_c ≠ 0 := p.f_c_pos.ne'
  have hα : dopplerCoeff p ≠ 0 := (dopplerCoeff_pos p).ne'
  field_simp
  ring

/-- Exact Fejér–Dirichlet expression for the beamforming gain under `(τ⋆, φ⋆)`. -/
theorem bfGain_optimal_eq (p : SatelliteLink) (θ : ℝ) (γ : ℤ) :
    bfGain p (p.f_p + dopplerFreq p θ) θ (optimalDelay p) (optimalPhase p γ) =
      Fourier.normalizedPhaseGain p.N ((Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2) := by
  rw [bfGain_doppler_eq_normalizedPhaseGain, phaseResidual_optimal, add_comm,
    Fourier.normalizedPhaseGain_add_int_mul_two_pi]

/-! ### 4. Beamforming Gain Loss and Worst-Case Analysis (Proposition 1) -/

/-- Beamforming gain loss `|N - G(f_p + f_D(θ), θ, τ⋆, φ⋆)|` relative to the coherent peak `N`. -/
def bfGainLoss (p : SatelliteLink) (θ : ℝ) : ℝ :=
  |(p.N : ℝ) - bfGain p (p.f_p + dopplerFreq p θ) θ (optimalDelay p) (optimalPhase p 0)|

/-- Definitional unfolding of `bfGainLoss`. -/
theorem bfGainLoss_def (p : SatelliteLink) (θ : ℝ) :
    bfGainLoss p θ =
      |(p.N : ℝ) - bfGain p (p.f_p + dopplerFreq p θ) θ (optimalDelay p) (optimalPhase p 0)| :=
  rfl

/-- Leading-order quartic-sine approximation to the rainbow beamforming gain loss. -/
def bfGainLossApprox (p : SatelliteLink) (θ : ℝ) : ℝ :=
  (Real.pi ^ 2 * p.f_p ^ 2 * p.v_sat ^ 2 * p.r_E ^ 2 /
      (12 * p.f_c ^ 2 * p.c ^ 2 * (p.r_E + p.a_sat) ^ 2)) *
    (p.N : ℝ) ^ 3 * Real.sin θ ^ 4

/-- Definitional unfolding of `bfGainLossApprox`. -/
theorem bfGainLossApprox_def (p : SatelliteLink) (θ : ℝ) :
    bfGainLossApprox p θ =
      (Real.pi ^ 2 * p.f_p ^ 2 * p.v_sat ^ 2 * p.r_E ^ 2 /
          (12 * p.f_c ^ 2 * p.c ^ 2 * (p.r_E + p.a_sat) ^ 2)) *
        (p.N : ℝ) ^ 3 * Real.sin θ ^ 4 :=
  rfl

/-- Exact identification of `bfGainLoss p θ` with `Fourier.phaseGainLoss`. -/
theorem bfGainLoss_eq_phaseGainLoss (p : SatelliteLink) (θ : ℝ) :
    bfGainLoss p θ =
      Fourier.phaseGainLoss p.N ((Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2) := by
  rw [bfGainLoss_def, bfGain_optimal_eq, ← Fourier.phaseGainLoss_def]
  exact abs_of_nonneg (Fourier.phaseGainLoss_nonneg p.N_pos _)

/-- Independence of the beamforming gain loss from the integer branch `γ` in `optimalPhase p γ`. -/
theorem bfGainLoss_eq_of_int (p : SatelliteLink) (θ : ℝ) (γ : ℤ) :
    |(p.N : ℝ) - bfGain p (p.f_p + dopplerFreq p θ) θ (optimalDelay p) (optimalPhase p γ)| =
      bfGainLoss p θ := by
  rw [bfGain_optimal_eq, ← bfGain_optimal_eq p θ 0, bfGainLoss_def]

/-- Nonnegativity of the beamforming gain loss. -/
theorem bfGainLoss_nonneg (p : SatelliteLink) (θ : ℝ) : 0 ≤ bfGainLoss p θ := by
  rw [bfGainLoss_def]
  exact abs_nonneg _

/-- Even symmetry of the beamforming gain loss with respect to off-boresight angle `θ`. -/
theorem bfGainLoss_neg (p : SatelliteLink) (θ : ℝ) :
    bfGainLoss p (-θ) = bfGainLoss p θ := by
  rw [bfGainLoss_eq_phaseGainLoss, bfGainLoss_eq_phaseGainLoss, Real.sin_neg, neg_sq]

/-- Under the main-lobe condition at the FOV boundary, the beamforming gain loss over `fov p.beta`
attains its maximum at `θ = π / 2 - β`. -/
theorem bfGainLoss_le_worst_case (p : SatelliteLink)
    (hml : (p.N : ℝ) * (Real.pi * dopplerCoeff p / p.f_c) * Real.cos p.beta ^ 2 ≤ Real.pi)
    {θ : ℝ} (hθ : θ ∈ fov p.beta) :
    bfGainLoss p θ ≤ bfGainLoss p (Real.pi / 2 - p.beta) := by
  rw [bfGainLoss_eq_phaseGainLoss, bfGainLoss_eq_phaseGainLoss, Real.sin_pi_div_two_sub]
  have hcoeff : 0 ≤ Real.pi * dopplerCoeff p / p.f_c :=
    div_pos (mul_pos Real.pi_pos (dopplerCoeff_pos p)) p.f_c_pos |>.le
  have hx : 0 ≤ (Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2 := by positivity
  have hxy :
      (Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2 ≤
        (Real.pi * dopplerCoeff p / p.f_c) * Real.cos p.beta ^ 2 :=
    mul_le_mul_of_nonneg_left (sin_sq_le_cos_sq_of_mem_fov p.beta_nonneg hθ) hcoeff
  have hy :
      (p.N : ℝ) * ((Real.pi * dopplerCoeff p / p.f_c) * Real.cos p.beta ^ 2) ≤ Real.pi := by
    linarith
  exact Fourier.phaseGainLoss_mono_on p.N_pos hx hxy hy

/-- Equality of the beamforming gain loss at the two symmetric FOV boundary angles
`-(π / 2 - β)` and `π / 2 - β`. -/
theorem bfGainLoss_neg_edge_eq (p : SatelliteLink) :
    bfGainLoss p (-(Real.pi / 2 - p.beta)) = bfGainLoss p (Real.pi / 2 - p.beta) :=
  bfGainLoss_neg p (Real.pi / 2 - p.beta)

/-- Compact expression of `bfGainLossApprox p θ` in terms of `dopplerCoeff p`. -/
theorem bfGainLossApprox_eq (p : SatelliteLink) (θ : ℝ) :
    bfGainLossApprox p θ =
      (p.N : ℝ) ^ 3 / 12 * ((Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2) ^ 2 := by
  rw [bfGainLossApprox_def, dopplerCoeff_def]
  have hfc : p.f_c ≠ 0 := p.f_c_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have hra : p.r_E + p.a_sat ≠ 0 := (add_pos p.r_E_pos p.a_sat_pos).ne'
  field_simp

/-- The approximate beamforming gain loss attains its maximum over `fov p.beta` at
`θ = π / 2 - β`. -/
theorem bfGainLossApprox_le_worst_case (p : SatelliteLink) {θ : ℝ} (hθ : θ ∈ fov p.beta) :
    bfGainLossApprox p θ ≤ bfGainLossApprox p (Real.pi / 2 - p.beta) := by
  rw [bfGainLossApprox_def, bfGainLossApprox_def, Real.sin_pi_div_two_sub]
  have hsin2 : Real.sin θ ^ 2 ≤ Real.cos p.beta ^ 2 :=
    sin_sq_le_cos_sq_of_mem_fov p.beta_nonneg hθ
  have hsin4 : Real.sin θ ^ 4 ≤ Real.cos p.beta ^ 4 := by
    have h0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    nlinarith
  have hpref :
      0 ≤ (Real.pi ^ 2 * p.f_p ^ 2 * p.v_sat ^ 2 * p.r_E ^ 2 /
          (12 * p.f_c ^ 2 * p.c ^ 2 * (p.r_E + p.a_sat) ^ 2)) * (p.N : ℝ) ^ 3 := by
    positivity
  exact mul_le_mul_of_nonneg_left hsin4 hpref

/-- Sharp intermediate quadratic upper bound `bfGainLoss p θ ≤ N (N² - 1) / 12 * x²` prior to
replacing `N (N² - 1)` by `N³`. -/
theorem bfGainLoss_le_quadratic (p : SatelliteLink) (θ : ℝ) :
    bfGainLoss p θ ≤
      (p.N : ℝ) * ((p.N : ℝ) ^ 2 - 1) / 12 *
        ((Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2) ^ 2 := by
  rw [bfGainLoss_eq_phaseGainLoss]
  exact Fourier.phaseGainLoss_le_quadratic p.N_pos _

/-- Purely quartic-in-`x` error bound between `bfGainLoss p θ` and the intermediate curvature term
`N (N² - 1) / 12 * x²`. -/
theorem abs_bfGainLoss_sub_quadratic_le (p : SatelliteLink) (θ : ℝ) :
    |bfGainLoss p θ -
        (p.N : ℝ) * ((p.N : ℝ) ^ 2 - 1) / 12 *
          ((Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2) ^ 2| ≤
      (p.N : ℝ) * ((p.N : ℝ) ^ 2 - 1) * (2 * (p.N : ℝ) ^ 2 - 3) / 720 *
        ((Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2) ^ 4 := by
  set x : ℝ := (Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2
  have hup : bfGainLoss p θ ≤ (p.N : ℝ) * ((p.N : ℝ) ^ 2 - 1) / 12 * x ^ 2 :=
    bfGainLoss_le_quadratic p θ
  have hlow :
      (p.N : ℝ) * ((p.N : ℝ) ^ 2 - 1) / 12 * x ^ 2 -
          (p.N : ℝ) * ((p.N : ℝ) ^ 2 - 1) * (2 * (p.N : ℝ) ^ 2 - 3) / 720 * x ^ 4 ≤
        bfGainLoss p θ := by
    rw [bfGainLoss_eq_phaseGainLoss]
    exact Fourier.quadratic_sub_quartic_le_phaseGainLoss p.N_pos x
  have hrem_nonneg :
      0 ≤ (p.N : ℝ) * ((p.N : ℝ) ^ 2 - 1) * (2 * (p.N : ℝ) ^ 2 - 3) / 720 * x ^ 4 := by
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Non-asymptotic upper bound `bfGainLoss p θ ≤ bfGainLossApprox p θ` for all `θ : ℝ`. -/
theorem bfGainLoss_le_approx (p : SatelliteLink) (θ : ℝ) :
    bfGainLoss p θ ≤ bfGainLossApprox p θ := by
  rw [bfGainLoss_eq_phaseGainLoss, bfGainLossApprox_eq]
  exact Fourier.phaseGainLoss_le_cubic_mul_sq p.N_pos _

/-- Explicit non-asymptotic error bound between `bfGainLoss p θ` and `bfGainLossApprox p θ`. -/
theorem abs_bfGainLoss_sub_approx_le (p : SatelliteLink) (θ : ℝ) :
    |bfGainLoss p θ - bfGainLossApprox p θ| ≤
      (p.N : ℝ) / 12 * ((Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2) ^ 2 +
        (p.N : ℝ) ^ 5 / 360 * ((Real.pi * dopplerCoeff p / p.f_c) * Real.sin θ ^ 2) ^ 4 := by
  rw [bfGainLoss_eq_phaseGainLoss, bfGainLossApprox_eq]
  exact Fourier.abs_phaseGainLoss_sub_cubic_le p.N_pos _

/-! ### 5. Benchmark LEO Simulation Verification -/

/-- Verification of the main-lobe condition on the benchmark link `simLink`. -/
theorem simLink_main_lobe_condition :
    (simLink.N : ℝ) * (Real.pi * dopplerCoeff simLink / simLink.f_c) *
      Real.cos simLink.beta ^ 2 ≤ Real.pi := by
  have hratio := simLink_dopplerCoeff_div_fc
  have hcos : Real.cos simLink.beta ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have hcoeff :
      (simLink.N : ℝ) * (Real.pi * dopplerCoeff simLink / simLink.f_c) =
        Real.pi * (64 * (16175969 / 687100000000)) := by
    rw [simLink_N]
    push_cast
    linear_combination Real.pi * 64 * hratio
  rw [hcoeff]
  nlinarith

/-- Rigorous upper bound `< 2 × 10⁻⁴` on the worst-case beamforming gain loss for `simLink`. -/
theorem simLink_worst_case_bfGainLoss_lt :
    bfGainLoss simLink (Real.pi / 2 - simLink.beta) < 2 / 10000 := by
  refine lt_of_le_of_lt (bfGainLoss_le_approx simLink (Real.pi / 2 - simLink.beta)) ?_
  rw [bfGainLossApprox_eq, Real.sin_pi_div_two_sub]
  have hratio := simLink_dopplerCoeff_div_fc
  have hcos4 : Real.cos simLink.beta ^ 4 ≤ 1 := by
    have hcos2 : Real.cos simLink.beta ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have h0 : 0 ≤ Real.cos simLink.beta ^ 2 := sq_nonneg _
    nlinarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
  have hexpr :
      (simLink.N : ℝ) ^ 3 / 12 *
          ((Real.pi * dopplerCoeff simLink / simLink.f_c) * Real.cos simLink.beta ^ 2) ^ 2 =
        Real.pi ^ 2 * ((16175969 / 687100000000 : ℝ) ^ 2 * (64 ^ 3 / 12)) *
          Real.cos simLink.beta ^ 4 := by
    rw [simLink_N, show Real.pi * dopplerCoeff simLink / simLink.f_c =
        Real.pi * (dopplerCoeff simLink / simLink.f_c) by ring, hratio]
    push_cast
    ring
  rw [hexpr]
  have h0 : 0 ≤ Real.pi ^ 2 * ((16175969 / 687100000000 : ℝ) ^ 2 * (64 ^ 3 / 12)) := by
    positivity
  have hstep1 :
      Real.pi ^ 2 * ((16175969 / 687100000000 : ℝ) ^ 2 * (64 ^ 3 / 12)) *
          Real.cos simLink.beta ^ 4 ≤
        Real.pi ^ 2 * ((16175969 / 687100000000 : ℝ) ^ 2 * (64 ^ 3 / 12)) :=
    mul_le_of_le_one_right h0 hcos4
  have hstep2 :
      Real.pi ^ 2 * ((16175969 / 687100000000 : ℝ) ^ 2 * (64 ^ 3 / 12)) <
        16 * ((16175969 / 687100000000 : ℝ) ^ 2 * (64 ^ 3 / 12)) :=
    mul_lt_mul_of_pos_right hpi2 (by norm_num)
  have hstep3 :
      (16 : ℝ) * ((16175969 / 687100000000 : ℝ) ^ 2 * (64 ^ 3 / 12)) < 2 / 10000 := by
    norm_num
  linarith

/-- Uniform near-maximum beamforming gain `> 63.999` across the entire field of view `fov β`
for `simLink` and any integer phase branch `γ : ℤ`. -/
theorem simLink_uniform_bfGain_gt {θ : ℝ} (hθ : θ ∈ fov simLink.beta) (γ : ℤ) :
    63999 / 1000 <
      bfGain simLink (simLink.f_p + dopplerFreq simLink θ) θ
        (optimalDelay simLink) (optimalPhase simLink γ) := by
  have hloss : bfGainLoss simLink θ < 2 / 10000 :=
    lt_of_le_of_lt
      (bfGainLoss_le_worst_case simLink simLink_main_lobe_condition hθ)
      simLink_worst_case_bfGainLoss_lt
  have hgain_le :
      bfGain simLink (simLink.f_p + dopplerFreq simLink θ) θ
        (optimalDelay simLink) (optimalPhase simLink γ) ≤ 64 := by
    simpa using
      bfGain_le simLink (simLink.f_p + dopplerFreq simLink θ) θ
        (optimalDelay simLink) (optimalPhase simLink γ)
  have heq_loss :
      (64 : ℝ) - bfGain simLink (simLink.f_p + dopplerFreq simLink θ) θ
          (optimalDelay simLink) (optimalPhase simLink γ) =
        bfGainLoss simLink θ := by
    rw [← bfGainLoss_eq_of_int simLink θ γ, simLink_N]
    push_cast
    exact (abs_of_nonneg (sub_nonneg.mpr hgain_le)).symm
  linarith

end

end Papers.arxiv_2512_22828

end
