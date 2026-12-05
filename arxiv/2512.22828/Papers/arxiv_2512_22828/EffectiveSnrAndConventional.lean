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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2512_22828.RainbowBeamformer

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Effective SNR and Conventional vs. Rainbow Beamforming (`arXiv:2512.22828v1`, Section V & V-A)

This module formalizes the effective signal-to-noise ratio (Eq. (25)), post-beamforming SNR
factorization, and the angular coverage comparison between conventional frequency-independent
phase-shifter beamforming and Doppler-aware rainbow beamforming (Subsection V-A) from Section V of
Park, Roberts, and Shin (`arXiv:2512.22828v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22828.effectiveSNR`, `Papers.arxiv_2512_22828.probEffectiveSNR`,
  `Papers.arxiv_2512_22828.postBeamformingSNR`,
  `Papers.arxiv_2512_22828.postBeamformingSNR_eq_bfGain_mul`,
  `Papers.arxiv_2512_22828.simLink_rainbow_postBF_SNR_gt`: Effective SNR, Bochner-expectation
  probabilistic SNR, post-beamforming SNR factorization `(G / N) * SNR_k`, and uniform rainbow
  post-beamforming SNR preservation on `simLink`.
- `Papers.arxiv_2512_22828.convBeamformer`, `Papers.arxiv_2512_22828.convBFGain`,
  `Papers.arxiv_2512_22828.convBFGain_first_null`,
  `Papers.arxiv_2512_22828.simLink_convBFGain_dual_angle_failure`,
  `Papers.arxiv_2512_22828.simLink_rainbow_dual_angle_gain_gt`: Conventional phase-shifter
  beamforming, first-null cancellation, simultaneous dual-angle (`0` and `π / 6`) gain failure
  `< 1` for every fixed conventional steering angle on `simLink`, and simultaneous rainbow gain
  `> 63.999`.

## Source correspondence

- Section V, Eq. (25): `effectiveSNR`, `probEffectiveSNR`, `postBeamformingSNR`,
  `postBeamformingSNR_eq_bfGain_mul`, `postBeamformingSNR_le_effectiveSNR`,
  `simLink_rainbow_postBF_SNR_ratio_gt`, `simLink_rainbow_postBF_SNR_gt`.
- Subsection V-A: `convBeamformer`, `convBFGain`, `convBFGain_eq_normalizedPhaseGain`,
  `convBFGain_zero_zero`, `convBFGain_boresight_peak`, `convBFGain_first_null`,
  `simLink_convBFGain_dual_angle_failure`, `simLink_rainbow_dual_angle_gain_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_22828

noncomputable section

/-! ### 1. Effective Signal-to-Noise Ratio (Section V, Eq. 25) -/

/-- Effective signal-to-noise ratio `E[|g_k|²] E[|x_k|²] N L / σ²` for channel second moment
`expectedGainSq`, pilot second moment `expectedPilotSq`, and noise variance `noiseVar`. -/
def effectiveSNR (p : SatelliteLink) (expectedGainSq expectedPilotSq noiseVar : ℝ) : ℝ :=
  expectedGainSq * expectedPilotSq * (p.N : ℝ) * (p.L : ℝ) / noiseVar

/-- Definitional unfolding of `effectiveSNR`. -/
theorem effectiveSNR_def (p : SatelliteLink) (expectedGainSq expectedPilotSq noiseVar : ℝ) :
    effectiveSNR p expectedGainSq expectedPilotSq noiseVar =
      expectedGainSq * expectedPilotSq * (p.N : ℝ) * (p.L : ℝ) / noiseVar := rfl

/-- Effective SNR vanishes when `noiseVar = 0` under zero-division totalization. -/
@[simp] theorem effectiveSNR_zero_noise (p : SatelliteLink) (expectedGainSq expectedPilotSq : ℝ) :
    effectiveSNR p expectedGainSq expectedPilotSq 0 = 0 := by simp [effectiveSNR_def]

/-- Nonnegativity of `effectiveSNR` for nonnegative second moments and noise variance. -/
theorem effectiveSNR_nonneg (p : SatelliteLink) {expectedGainSq expectedPilotSq noiseVar : ℝ}
    (hg : 0 ≤ expectedGainSq) (hx : 0 ≤ expectedPilotSq) (hσ : 0 ≤ noiseVar) :
    0 ≤ effectiveSNR p expectedGainSq expectedPilotSq noiseVar := by
  rw [effectiveSNR_def]; positivity

/-- Probabilistic effective SNR `E[‖g_rv‖²] E[‖x_rv‖²] N L / σ²` via Bochner expectations. -/
def probEffectiveSNR {Ω : Type*} [MeasureTheory.MeasureSpace Ω] (p : SatelliteLink)
    (g_rv x_rv : Ω → ℂ) (noiseVar : ℝ) : ℝ :=
  (∫ ω, ‖g_rv ω‖ ^ 2) * (∫ ω, ‖x_rv ω‖ ^ 2) * (p.N : ℝ) * (p.L : ℝ) / noiseVar

/-- Definitional unfolding of `probEffectiveSNR`. -/
theorem probEffectiveSNR_def {Ω : Type*} [MeasureTheory.MeasureSpace Ω] (p : SatelliteLink)
    (g_rv x_rv : Ω → ℂ) (noiseVar : ℝ) :
    probEffectiveSNR p g_rv x_rv noiseVar =
      (∫ ω, ‖g_rv ω‖ ^ 2) * (∫ ω, ‖x_rv ω‖ ^ 2) * (p.N : ℝ) * (p.L : ℝ) / noiseVar := rfl

/-- Reduction of `probEffectiveSNR` to `effectiveSNR` on the Bochner second moments. -/
@[simp] theorem probEffectiveSNR_eq_effectiveSNR {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    (p : SatelliteLink) (g_rv x_rv : Ω → ℂ) (noiseVar : ℝ) :
    probEffectiveSNR p g_rv x_rv noiseVar =
      effectiveSNR p (∫ ω, ‖g_rv ω‖ ^ 2) (∫ ω, ‖x_rv ω‖ ^ 2) noiseVar := rfl

/-- Nonnegativity of `probEffectiveSNR` whenever `0 ≤ noiseVar`. -/
theorem probEffectiveSNR_nonneg {Ω : Type*} [MeasureTheory.MeasureSpace Ω] (p : SatelliteLink)
    (g_rv x_rv : Ω → ℂ) {noiseVar : ℝ} (hσ : 0 ≤ noiseVar) :
    0 ≤ probEffectiveSNR p g_rv x_rv noiseVar :=
  effectiveSNR_nonneg p (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) hσ

/-- Post-beamforming received SNR `‖g̃_k x_k‖² L / (N σ²)` under unit-norm receive combining
`(1 / √N) w(f_p + f_D(θ), τ, φ)` for channel gain `g_val`, pilot symbol `x_val`, angle `θ`,
and per-antenna noise variance `noiseVar`. -/
def postBeamformingSNR (p : SatelliteLink) (g_val x_val : ℂ) (θ τ φ noiseVar : ℝ) : ℝ :=
  (‖effectiveChannel p (fun _ ↦ g_val) θ τ φ * x_val‖ ^ 2 * (p.L : ℝ)) /
    ((p.N : ℝ) * noiseVar)

/-- Definitional unfolding of `postBeamformingSNR`. -/
theorem postBeamformingSNR_def (p : SatelliteLink) (g_val x_val : ℂ) (θ τ φ noiseVar : ℝ) :
    postBeamformingSNR p g_val x_val θ τ φ noiseVar =
      (‖effectiveChannel p (fun _ ↦ g_val) θ τ φ * x_val‖ ^ 2 * (p.L : ℝ)) /
        ((p.N : ℝ) * noiseVar) := rfl

/-- Post-beamforming SNR vanishes under zero-division totalization when `noiseVar = 0`. -/
@[simp] theorem postBeamformingSNR_zero_noise (p : SatelliteLink) (g_val x_val : ℂ) (θ τ φ : ℝ) :
    postBeamformingSNR p g_val x_val θ τ φ 0 = 0 := by simp [postBeamformingSNR_def]

/-- Factorization of post-beamforming SNR as `(G(f_p + f_D(θ), θ, τ, φ) / N) * SNR_k`. -/
theorem postBeamformingSNR_eq_bfGain_mul (p : SatelliteLink) (g_val x_val : ℂ)
    (θ τ φ noiseVar : ℝ) :
    postBeamformingSNR p g_val x_val θ τ φ noiseVar =
      (bfGain p (p.f_p + dopplerFreq p θ) θ τ φ / p.N) *
        effectiveSNR p (‖g_val‖ ^ 2) (‖x_val‖ ^ 2) noiseVar := by
  rw [postBeamformingSNR_def, effectiveChannel_def, bfGain_def, effectiveSNR_def]
  set s : ℂ := star (jptaBeamformer p.N (p.f_p + dopplerFreq p θ) τ φ) ⬝ᵥ
    arrayResponse p.N p.f_c (p.f_p + dopplerFreq p θ) θ
  rw [show ‖(g_val * s) * x_val‖ ^ 2 = ‖g_val‖ ^ 2 * ‖s‖ ^ 2 * ‖x_val‖ ^ 2 by
      rw [norm_mul, norm_mul]; ring,
    div_div, div_mul_div_comm,
    show ‖s‖ ^ 2 * (‖g_val‖ ^ 2 * ‖x_val‖ ^ 2 * (p.N : ℝ) * (p.L : ℝ)) =
      (‖g_val‖ ^ 2 * ‖s‖ ^ 2 * ‖x_val‖ ^ 2 * (p.L : ℝ)) * (p.N : ℝ) by ring,
    show (p.N : ℝ) * (p.N : ℝ) * noiseVar = ((p.N : ℝ) * noiseVar) * (p.N : ℝ) by ring,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr p.N_pos.ne')]

/-- Post-beamforming SNR is bounded above by `effectiveSNR` for `0 < noiseVar`. -/
theorem postBeamformingSNR_le_effectiveSNR (p : SatelliteLink) (g_val x_val : ℂ)
    (θ τ φ : ℝ) {noiseVar : ℝ} (hσ : 0 < noiseVar) :
    postBeamformingSNR p g_val x_val θ τ φ noiseVar ≤
      effectiveSNR p (‖g_val‖ ^ 2) (‖x_val‖ ^ 2) noiseVar := by
  rw [postBeamformingSNR_eq_bfGain_mul]
  exact mul_le_of_le_one_left (effectiveSNR_nonneg p (sq_nonneg _) (sq_nonneg _) hσ.le)
    ((div_le_one (Nat.cast_pos.mpr p.N_pos)).mpr (bfGain_le p _ θ τ φ))

/-- On `simLink`, the rainbow beamformer achieves normalized gain `G / N > 63999 / 64000`
uniformly across `fov simLink.beta`. -/
theorem simLink_rainbow_postBF_SNR_ratio_gt {θ : ℝ} (hθ : θ ∈ fov simLink.beta) (γ : ℤ) :
    63999 / 64000 <
      bfGain simLink (simLink.f_p + dopplerFreq simLink θ) θ
        (optimalDelay simLink) (optimalPhase simLink γ) / simLink.N := by
  have hgt := simLink_uniform_bfGain_gt hθ γ
  rw [simLink_N]; push_cast; linarith

/-- On `simLink`, the rainbow beamformer achieves post-beamforming SNR strictly exceeding
`(63999 / 64000) * effectiveSNR` across `fov simLink.beta`. -/
theorem simLink_rainbow_postBF_SNR_gt {g_val x_val : ℂ} (hg : g_val ≠ 0) (hx : x_val ≠ 0)
    {θ : ℝ} (hθ : θ ∈ fov simLink.beta) (γ : ℤ) {noiseVar : ℝ} (hσ : 0 < noiseVar) :
    (63999 / 64000) * effectiveSNR simLink (‖g_val‖ ^ 2) (‖x_val‖ ^ 2) noiseVar <
      postBeamformingSNR simLink g_val x_val θ
        (optimalDelay simLink) (optimalPhase simLink γ) noiseVar := by
  rw [postBeamformingSNR_eq_bfGain_mul]
  have hsnr_pos : 0 < effectiveSNR simLink (‖g_val‖ ^ 2) (‖x_val‖ ^ 2) noiseVar := by
    rw [effectiveSNR_def, simLink_N, simLink_L]
    have _ := sq_pos_of_pos (norm_pos_iff.mpr hg)
    have _ := sq_pos_of_pos (norm_pos_iff.mpr hx)
    positivity
  exact mul_lt_mul_of_pos_right (simLink_rainbow_postBF_SNR_ratio_gt hθ γ) hsnr_pos

/-! ### 2. Conventional Beamforming vs. Rainbow Beamforming (Subsection V-A) -/

/-- Conventional frequency-independent phase-shifter beamformer steered to angle `θ₀` (`τ = 0`,
`φ = π sin θ₀`). -/
def convBeamformer (N : ℕ) (θ₀ : ℝ) : Fin N → ℂ := jptaBeamformer N 0 0 (Real.pi * Real.sin θ₀)

/-- Definitional unfolding of `convBeamformer`. -/
theorem convBeamformer_def (N : ℕ) (θ₀ : ℝ) :
    convBeamformer N θ₀ = jptaBeamformer N 0 0 (Real.pi * Real.sin θ₀) := rfl

/-- Element-wise evaluation of `convBeamformer`. -/
@[simp, grind =] theorem convBeamformer_apply (N : ℕ) (θ₀ : ℝ) (n : Fin N) :
    convBeamformer N θ₀ n =
      Complex.exp (-Complex.I * ((n : ℕ) : ℝ) * (Real.pi * Real.sin θ₀)) := by
  rw [convBeamformer_def, jptaBeamformer_apply]; simp

/-- At boresight steering `θ₀ = 0`, all entries of `convBeamformer` equal `1`. -/
theorem convBeamformer_zero (N : ℕ) (n : Fin N) : convBeamformer N 0 n = 1 := by simp

/-- Frequency-dependent beamforming gain of a conventional phase-shifter array steered to `θ₀`
for a signal arriving from angle `θ` at frequency `f`. -/
def convBFGain (p : SatelliteLink) (f θ θ₀ : ℝ) : ℝ := bfGain p f θ 0 (Real.pi * Real.sin θ₀)

/-- Definitional unfolding of `convBFGain`. -/
theorem convBFGain_def (p : SatelliteLink) (f θ θ₀ : ℝ) :
    convBFGain p f θ θ₀ = bfGain p f θ 0 (Real.pi * Real.sin θ₀) := rfl

/-- Global upper bound `convBFGain p f θ θ₀ ≤ p.N`. -/
theorem convBFGain_le (p : SatelliteLink) (f θ θ₀ : ℝ) : convBFGain p f θ θ₀ ≤ p.N :=
  bfGain_le p f θ 0 (Real.pi * Real.sin θ₀)

/-- Fejér–Dirichlet expression for conventional beamforming gain. -/
theorem convBFGain_eq_normalizedPhaseGain (p : SatelliteLink) (f θ θ₀ : ℝ) :
    convBFGain p f θ θ₀ =
      Fourier.normalizedPhaseGain p.N
        (Real.pi * Real.sin θ₀ - Real.pi * (f / p.f_c) * Real.sin θ) := by
  rw [convBFGain_def, bfGain_eq_normalizedPhaseGain]
  congr 2; ring

/-- At boresight arrival and boresight steering (`θ = θ₀ = 0`), conventional beamforming achieves
full array gain `p.N`. -/
@[simp] theorem convBFGain_zero_zero (p : SatelliteLink) (f : ℝ) : convBFGain p f 0 0 = p.N := by
  rw [convBFGain_eq_normalizedPhaseGain]; simp [Fourier.normalizedPhaseGain_at_zero p.N_pos]

/-- Boresight peak attainment `convBFGain p (p.f_p + dopplerFreq p 0) 0 0 = p.N`. -/
theorem convBFGain_boresight_peak (p : SatelliteLink) :
    convBFGain p (p.f_p + dopplerFreq p 0) 0 0 = p.N := convBFGain_zero_zero p _

/-- First-null cancellation of the conventional boresight-steered beamformer (`θ₀ = 0`) for
arrays with `2 ≤ p.N` when `N * ((f_p + f_D(θ)) / f_c) * sin θ = 2`. -/
theorem convBFGain_first_null (p : SatelliteLink) (hN : 2 ≤ p.N) (θ : ℝ)
    (hnull : (p.N : ℝ) * ((p.f_p + dopplerFreq p θ) / p.f_c) * Real.sin θ = 2) :
    convBFGain p (p.f_p + dopplerFreq p θ) θ 0 = 0 := by
  rw [convBFGain_def, bfGain_doppler_eq_normalizedPhaseGain]
  set x : ℝ := phaseResidual p θ 0 (Real.pi * Real.sin 0)
  have hx_eq : x = -Real.pi * ((p.f_p + dopplerFreq p θ) / p.f_c) * Real.sin θ := by
    dsimp [x]; rw [phaseResidual_def, Real.sin_zero]; ring
  have hN_pos : (0 : ℝ) < p.N := Nat.cast_pos.mpr p.N_pos
  have hN_ne : (p.N : ℝ) ≠ 0 := hN_pos.ne'
  have hNx : (p.N : ℝ) * x = -2 * Real.pi := by
    rw [hx_eq, show (p.N : ℝ) * (-Real.pi * ((p.f_p + dopplerFreq p θ) / p.f_c) * Real.sin θ) =
      -Real.pi * ((p.N : ℝ) * ((p.f_p + dopplerFreq p θ) / p.f_c) * Real.sin θ) by ring, hnull]
    ring
  have harg1 : x / 2 = -(Real.pi / (p.N : ℝ)) := by field_simp; linarith
  have hpi_div_lt : Real.pi / (p.N : ℝ) < Real.pi := by
    have hle := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (Nat.ofNat_le_cast.mpr hN : (2 : ℝ) ≤ p.N)
    linarith [Real.pi_pos]
  have hsin_ne : Real.sin (x / 2) ≠ 0 := by
    rw [harg1, Real.sin_neg]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hN_pos) hpi_div_lt).ne'
  rw [Fourier.normalizedPhaseGain_eq_sin_div_sin hsin_ne,
    show (p.N : ℝ) * x / 2 = -Real.pi by linarith, Real.sin_neg, Real.sin_pi]; norm_num

private lemma normalizedPhaseGain_64_lt_one_of_half_bounds {x lo hi : ℝ}
    (hlo_pos : 0 < lo) (hlo : lo ≤ (x / 2) ^ 2) (hhi : (x / 2) ^ 2 ≤ hi)
    (hc : 1 / 64 < lo * (1 - hi / 3)) : Fourier.normalizedPhaseGain 64 x < 1 := by
  set u : ℝ := x / 2
  have hfac_pos : 0 < 1 - hi / 3 := pos_of_mul_pos_right (by linarith) hlo_pos.le
  have hu2_pos : 0 < u ^ 2 := by linarith
  have hu4 : u ^ 4 ≤ hi * u ^ 2 := by nlinarith
  have hsin2_ge : lo * (1 - hi / 3) ≤ Real.sin u ^ 2 := by
    have ht := Fourier.sq_sub_pow_four_div_three_le_sin_sq u
    have hmul := mul_le_mul_of_nonneg_right hlo hfac_pos.le; linarith
  have hsin_ne : Real.sin u ≠ 0 := by intro h0; rw [h0] at hsin2_ge; linarith
  rw [Fourier.normalizedPhaseGain_eq_sin_div_sin hsin_ne]
  have hnum := Real.sin_sq_le_one (64 * x / 2)
  have hden_ge : 64 * (lo * (1 - hi / 3)) ≤ 64 * Real.sin u ^ 2 := by linarith
  calc Real.sin (64 * x / 2) ^ 2 / (64 * Real.sin u ^ 2)
      ≤ 1 / (64 * (lo * (1 - hi / 3))) := div_le_div₀ zero_le_one hnum (by positivity) hden_ge
    _ < 1 := by rw [div_lt_one (by positivity)]; linarith

/-- On `simLink` (`N = 64`), for every fixed conventional steering angle `θ₀ : ℝ`, the minimum
of the conventional gains at `θ = 0` and `θ = π / 6` is strictly less than `1`. -/
theorem simLink_convBFGain_dual_angle_failure (θ₀ : ℝ) :
    min (convBFGain simLink (simLink.f_p + dopplerFreq simLink 0) 0 θ₀)
      (convBFGain simLink (simLink.f_p + dopplerFreq simLink (Real.pi / 6))
        (Real.pi / 6) θ₀) < 1 := by
  have hpi_gt := Real.pi_gt_d2; have hpi_lt := Real.pi_lt_d2
  rcases le_or_gt (1 / 3 : ℝ) |Real.sin θ₀| with hsin_ge | hsin_lt
  · refine min_lt_of_left_lt ?_; rw [convBFGain_eq_normalizedPhaseGain, simLink_N]
    set x₀ : ℝ := Real.pi * Real.sin θ₀ -
      Real.pi * ((simLink.f_p + dopplerFreq simLink 0) / simLink.f_c) * Real.sin 0
    have hu_eq : x₀ / 2 = (Real.pi / 2) * Real.sin θ₀ := by dsimp [x₀]; rw [Real.sin_zero]; ring
    have habs_sin_le := Real.abs_sin_le_one θ₀
    have habs_u : |x₀ / 2| = (Real.pi / 2) * |Real.sin θ₀| := by
      rw [hu_eq, abs_mul, abs_of_pos (by positivity)]
    have hu_lo : (1 / 2 : ℝ) < |x₀ / 2| := by nlinarith
    have hu_hi : |x₀ / 2| < 8 / 5 := by nlinarith
    have hsq := sq_abs (x₀ / 2)
    exact normalizedPhaseGain_64_lt_one_of_half_bounds (by norm_num) (lo := 1 / 4) (hi := 64 / 25)
      (by nlinarith) (by nlinarith [abs_nonneg (x₀ / 2)]) (by norm_num)
  · refine min_lt_of_right_lt ?_; rw [convBFGain_eq_normalizedPhaseGain, simLink_N]
    set r : ℝ := ((simLink.f_p + dopplerFreq simLink (Real.pi / 6)) / simLink.f_c) *
      Real.sin (Real.pi / 6)
    have hr_val : r = 1374183824031 / 2748400000000 := by
      change ((simLink.f_p + dopplerFreq simLink (Real.pi / 6)) / simLink.f_c) *
        Real.sin (Real.pi / 6) = _
      rw [dopplerFreq_def, Real.sin_pi_div_six,
        show ((simLink.f_p + -dopplerCoeff simLink * (1 / 2)) / simLink.f_c) * (1 / 2) =
          (simLink.f_p / simLink.f_c - (dopplerCoeff simLink / simLink.f_c) / 2) *
            (1 / 2) by ring, simLink_dopplerCoeff_div_fc, simLink_f_p, simLink_f_c]
      norm_num
    have hr_lo : (49999 / 100000 : ℝ) < r := by rw [hr_val]; norm_num
    have hr_hi : r < 1 / 2 := by rw [hr_val]; norm_num
    set x₁ : ℝ := Real.pi * Real.sin θ₀ -
      Real.pi * ((simLink.f_p + dopplerFreq simLink (Real.pi / 6)) / simLink.f_c) *
        Real.sin (Real.pi / 6)
    have hu_eq : x₁ / 2 = (Real.pi / 2) * (Real.sin θ₀ - r) := by dsimp [x₁, r]; ring
    have hsin_bounds := abs_lt.mp hsin_lt
    have hdiff_hi : Real.sin θ₀ - r < -(1 / 7 : ℝ) := by linarith
    have hdiff_lo : -(5 / 6 : ℝ) < Real.sin θ₀ - r := by linarith
    have hu_hi : x₁ / 2 < -(1 / 5 : ℝ) := by nlinarith
    have hu_lo : -(4 / 3 : ℝ) < x₁ / 2 := by nlinarith
    exact normalizedPhaseGain_64_lt_one_of_half_bounds (by norm_num) (lo := 1 / 25) (hi := 16 / 9)
      (by nlinarith) (by nlinarith) (by norm_num)

/-- The closed-form rainbow beamformer achieves gain `> 63.999` simultaneously at `θ = 0` and
`θ = π / 6` on `simLink`. -/
theorem simLink_rainbow_dual_angle_gain_gt (γ : ℤ) :
    63999 / 1000 <
        bfGain simLink (simLink.f_p + dopplerFreq simLink 0) 0
          (optimalDelay simLink) (optimalPhase simLink γ) ∧
      63999 / 1000 <
        bfGain simLink (simLink.f_p + dopplerFreq simLink (Real.pi / 6)) (Real.pi / 6)
          (optimalDelay simLink) (optimalPhase simLink γ) := by
  have h0_mem := zero_mem_fov simLink.beta_lt_half_pi.le
  have h30_mem : Real.pi / 6 ∈ fov simLink.beta := by
    rw [mem_fov_iff, simLink_beta]
    have hpi := Real.pi_pos; constructor <;> linarith
  exact ⟨simLink_uniform_bfGain_gt h0_mem γ, simLink_uniform_bfGain_gt h30_mem γ⟩

end

end Papers.arxiv_2512_22828

end
