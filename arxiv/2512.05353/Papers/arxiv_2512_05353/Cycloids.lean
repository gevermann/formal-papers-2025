module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew D Irving, Ebrahim L Patel, "A
   Kinematic and Geometric Analysis of Trochoidal Waves", arXiv:2512.05353 (v1),
   https://arxiv.org/abs/2512.05353v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05353.Basic
public import PaperLib.Geometry.DifferentialGeometry.SurfaceFlex.Basic
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cycloids, Trochoidal Arc Lengths, Equal-Length Pairs, and Wave Stability

This module formalizes the arc-length and stability results of Irving and Patel
(`arXiv:2512.05353v1`), proved under standard Lean axioms on `EuclideanSpace ℝ (Fin 2)` using
`Manifold.curveArcLength`, `TauCeti.Real.ellipticEParam`, and `TauCeti.Real.legendreEc`.

## Main declarations

- `rolling_pure_iff`, `rolling_slipping_iff`, `rolling_skidding_iff`,
  `arcLength_gerstnerSurfacePos`, `rolling_mode_cycle_lengths_iff`: mechanical rolling mode
  characterization comparing fixed-frame particle speed `‖D‖` with phase speed `‖P‖` and orbital
  circumference `2 * π * r` with wavelength `2 * π / G`.
- `curveArcLength_trochoidCurve_eq_intervalIntegral`, `hasDerivAt_arcLength_lag`,
  `arcLength_lag_strictAnti_on_rising`, `arcLength_lag_strictAnti_on_rising_flank`,
  `arcLength_lag_strictMono_on_falling`, `arcLength_lag_strictMono_on_falling_flank`,
  `arcLength_peak_window_lt_trough_window`: monotonicity of fixed-time-lag inter-particle arc
  length along rising and falling wave flanks, and symmetric peak vs. trough window comparison.
- `norm_deriv_trochoidCurve`, `arcLength_trochoidCurve_period_shift`,
  `arcLength_trochoidCurve_eq_arclength`, `arcLength_trochoidCurve_eq_arclen3`,
  `arcLength_cycloid`, `arcLength_trochoidCurve_eq_arclenellip`,
  `arcLength_trochoidCurve_eq_ellipticEParam`, `arcLength_trochoidCurve_eq_legendreEc`:
  period-shift invariance, elementary cycloid length `8 * r`, and canonical elliptic-integral
  formulas for general trochoids.
- `equal_arcLength_system_iff`, `arcLength_trochoidCurve_eq_of_system`,
  `arcLength_trochoidCurve_eq_of_dual`, `equal_arcLength_fig8_instance`,
  `equal_arcLength_fig8_two_cycles`, `equal_arcLength_reduced_cond_counterexample`,
  `equal_arcLength_reduced_cond_witness`: sharp resolution of the simultaneous equal-arc-length
  system (`r₁ = 1 / G₂ ∧ r₂ = 1 / G₁`), Figure 8 one- and two-cycle instances, and counterexample
  with zero-hypothesis witness showing `r₁ / G₁ = r₂ / G₂` alone is insufficient.
- `wavelength`, `steepnessRatio_eq_speed_ratio`, `steepnessRatio_gt_one_iff_particle_faster`,
  `steepnessRatio_eq_mul_two_pi_div_wavelength`,
  `steepnessRatio_gt_one_iff_height_gt_wavelength_div_pi`: Section 8 stability threshold
  equivalences.

## Source correspondence

- `Gerstnerarx.tex:4385-4480` (Section 3) and `Gerstnerarx.tex:13591-13607` (Section 9):
  `hasDerivAt_arcLength_lag`, `arcLength_lag_strictAnti_on_rising`,
  `arcLength_lag_strictAnti_on_rising_flank`, `arcLength_lag_strictMono_on_falling`,
  `arcLength_lag_strictMono_on_falling_flank`, `arcLength_peak_window_lt_trough_window`.
- `Gerstnerarx.tex:12461-12683` (Section 7): `rolling_pure_iff`, `rolling_slipping_iff`,
  `rolling_skidding_iff`, `arcLength_gerstnerSurfacePos`, `rolling_mode_cycle_lengths_iff`.
- `\label{arclength}`, `\label{arclenellip}`
  (`Gerstnerarx.tex:12826-13123`): `arcLength_trochoidCurve_period_shift`,
  `arcLength_trochoidCurve_eq_arclength`, `arcLength_trochoidCurve_eq_arclen3`,
  `arcLength_cycloid`, `arcLength_trochoidCurve_eq_arclenellip`,
  `arcLength_trochoidCurve_eq_ellipticEParam`, `arcLength_trochoidCurve_eq_legendreEc`.
- `Gerstnerarx.tex:13155-13265` (Section 7, Figure 8): `equal_arcLength_system_iff`,
  `arcLength_trochoidCurve_eq_of_system`, `arcLength_trochoidCurve_eq_of_dual`,
  `equal_arcLength_fig8_instance`, `equal_arcLength_fig8_two_cycles`,
  `equal_arcLength_reduced_cond_counterexample`, `equal_arcLength_reduced_cond_witness`.
- `\label{stability}`, `\label{stabgeom}` (`Gerstnerarx.tex:14142-14260`, Section 8):
  `wavelength`, `steepnessRatio_eq_speed_ratio`, `steepnessRatio_gt_one_iff_particle_faster`,
  `steepnessRatio_eq_mul_two_pi_div_wavelength`,
  `steepnessRatio_gt_one_iff_height_gt_wavelength_div_pi`.

## Formalization notes

- `Gerstnerarx.tex:13169-13208`: the simultaneous equal-arc-length system
  `2 * r₁ / G₁ = 2 * r₂ / G₂ ∧ r₁ ^ 2 + 1 / G₁ ^ 2 = r₂ ^ 2 + 1 / G₂ ^ 2` for prolate
  (`r₁ * G₁ > 1`) and curtate (`r₂ * G₂ < 1`) waves yields `r₁ = 1 / G₂ ∧ r₂ = 1 / G₁`
  (`equal_arcLength_system_iff`), whereas the reduced single condition `r₁ / G₁ = r₂ / G₂`
  (equivalently `2 * π * r₁ * λ₁ = 2 * π * r₂ * λ₂`) is necessary but not sufficient for equal
  cycle arc lengths (`equal_arcLength_reduced_cond_counterexample`).
-/

public section

namespace Papers.arxiv_2512_05353

open Real MeasureTheory

/-! ### Private Helpers -/

private lemma norm_deriv_trochoidCurve_sq (r G ω b t : ℝ) :
    ‖deriv (trochoidCurve r G ω b) t‖ ^ 2 =
      ω ^ 2 * (r ^ 2 + 1 / G ^ 2 - (2 * r / G) * Real.cos (ω * t)) := by
  rw [deriv_trochoidCurve, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  have hsc := Real.sin_sq_add_cos_sq (ω * t)
  linear_combination ω ^ 2 * r ^ 2 * hsc

private lemma trochoid_radicand_nonneg (r G θ : ℝ) :
    0 ≤ r ^ 2 + 1 / G ^ 2 - (2 * r / G) * Real.cos θ := by
  have hsq : 0 ≤ (1 / G - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by positivity
  have hsc := Real.sin_sq_add_cos_sq θ
  linarith [show (1 / G - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
      r ^ 2 + 1 / G ^ 2 - (2 * r / G) * Real.cos θ by linear_combination r ^ 2 * hsc]

private lemma continuous_norm_deriv_trochoidCurve (r G ω b : ℝ) :
    Continuous fun t ↦ ‖deriv (trochoidCurve r G ω b) t‖ := by
  have heq : (fun t ↦ ‖deriv (trochoidCurve r G ω b) t‖) =
      fun t ↦ ‖(!₂[ω * (1 / G - r * Real.cos (ω * t)),
        -r * ω * Real.sin (ω * t)] : EuclideanSpace ℝ (Fin 2))‖ := by
    ext t
    rw [deriv_trochoidCurve]
  rw [heq]
  exact Continuous.norm (by fun_prop)

private lemma strictMonoOn_cos_neg_pi_zero : StrictMonoOn Real.cos (Set.Icc (-Real.pi) 0) := by
  intro x hx y hy hxy
  have hy' : -x ∈ Set.Icc 0 Real.pi := ⟨neg_nonneg.mpr hx.2, by linarith [hx.1]⟩
  have h1 : Real.cos (-x) < Real.cos (-y) :=
    Real.strictAntiOn_cos ⟨neg_nonneg.mpr hy.2, by linarith [hy.1]⟩ hy' (neg_lt_neg hxy)
  simpa only [Real.cos_neg] using h1

/-! ### Section 7 (Part 1): Three Mechanical Rolling Modes -/

/-- Pure rolling mode (`Gerstnerarx.tex:12461-12496`): fixed-frame particle speed `‖D‖` equals
wave phase speed `‖P‖` if and only if `r * G = 1` (the cycloidal case). -/
theorem rolling_pure_iff {r G ω b t : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    ‖particleVelocity r G ω b t‖ = ‖wavePhaseVelocity G ω‖ ↔ r * G = 1 := by
  rw [norm_particleVelocity, norm_wavePhaseVelocity, abs_mul, abs_div,
    abs_of_pos hr, abs_of_pos hG]
  have hωpos : 0 < |ω| := abs_pos.mpr hω
  constructor
  · intro h
    have h1 : r * G * |ω| = |ω| := by
      calc r * G * |ω| = (r * |ω|) * G := by ring
        _ = (|ω| / G) * G := by rw [h]
        _ = |ω| := div_mul_cancel₀ _ hG.ne'
    exact mul_right_cancel₀ hωpos.ne' (by simpa using h1)
  · intro hrG
    calc r * |ω| = (r * G) * (|ω| / G) := by field_simp [hG.ne']
      _ = |ω| / G := by rw [hrG, one_mul]

/-- Slipping mode (`Gerstnerarx.tex:12552-12587`): fixed-frame particle speed `‖D‖` strictly
exceeds wave phase speed `‖P‖` if and only if `1 < r * G` (the prolate trochoidal case). -/
theorem rolling_slipping_iff {r G ω b t : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    ‖wavePhaseVelocity G ω‖ < ‖particleVelocity r G ω b t‖ ↔ 1 < r * G := by
  rw [norm_particleVelocity, norm_wavePhaseVelocity, abs_mul, abs_div,
    abs_of_pos hr, abs_of_pos hG]
  have hωpos : 0 < |ω| := abs_pos.mpr hω
  constructor
  · intro h
    have h1 : |ω| < r * G * |ω| := by
      have h2 := mul_lt_mul_of_pos_right h hG
      rw [div_mul_cancel₀ _ hG.ne'] at h2
      linarith
    exact (lt_mul_iff_one_lt_left hωpos).mp h1
  · intro hrG
    have h1 : |ω| < (r * G) * |ω| := (lt_mul_iff_one_lt_left hωpos).mpr hrG
    have h2 : |ω| / G < (r * G * |ω|) / G := div_lt_div_of_pos_right h1 hG
    rwa [show r * G * |ω| / G = r * |ω| by field_simp [hG.ne']] at h2

/-- Skidding mode (`Gerstnerarx.tex:12648-12683`): fixed-frame particle speed `‖D‖` is strictly
less than wave phase speed `‖P‖` if and only if `r * G < 1` (the curtate trochoidal case). -/
theorem rolling_skidding_iff {r G ω b t : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    ‖particleVelocity r G ω b t‖ < ‖wavePhaseVelocity G ω‖ ↔ r * G < 1 := by
  rw [norm_particleVelocity, norm_wavePhaseVelocity, abs_mul, abs_div,
    abs_of_pos hr, abs_of_pos hG]
  have hωpos : 0 < |ω| := abs_pos.mpr hω
  constructor
  · intro h
    have h1 : r * G * |ω| < |ω| := by
      have h2 := mul_lt_mul_of_pos_right h hG
      rw [div_mul_cancel₀ _ hG.ne'] at h2
      linarith
    exact (mul_lt_iff_lt_one_left hωpos).mp h1
  · intro hrG
    have h1 : (r * G) * |ω| < |ω| := (mul_lt_iff_lt_one_left hωpos).mpr hrG
    have h2 : (r * G * |ω|) / G < |ω| / G := div_lt_div_of_pos_right h1 hG
    rwa [show r * G * |ω| / G = r * |ω| by field_simp [hG.ne']] at h2

/-- Full-cycle orbital arc length (`Gerstnerarx.tex:12469-12475`): over one wave period
`2 * π / ω`, a surface fluid particle traces a circle of circumference `2 * π * r`. -/
theorem arcLength_gerstnerSurfacePos {r G ω b : ℝ} (hr : 0 ≤ r) (hω : 0 < ω) :
    Manifold.curveArcLength (gerstnerSurfacePos r G ω b) 0 (2 * Real.pi / ω) =
      2 * Real.pi * r := by
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  rw [Manifold.curveArcLength_eq_integral_deriv, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT]
  have hcongr : ∫ t in (0 : ℝ)..2 * Real.pi / ω, ‖deriv (gerstnerSurfacePos r G ω b) t‖ =
      ∫ _ in (0 : ℝ)..2 * Real.pi / ω, r * ω := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [deriv_gerstnerSurfacePos, norm_particleVelocity, abs_of_nonneg (mul_nonneg hr hω.le)]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hω.ne']

/-- Cycle-length characterization of the three rolling modes (`Gerstnerarx.tex:12469-12683`):
comparing the particle's orbital circumference `2 * π * r` with the wavelength `2 * π / G`
recovers pure rolling (`r * G = 1`), slipping (`1 < r * G`), and skidding (`r * G < 1`). -/
theorem rolling_mode_cycle_lengths_iff {r G : ℝ} (hr : 0 < r) (hG : 0 < G) :
    (2 * Real.pi * r = 2 * Real.pi / G ↔ r * G = 1) ∧
      (2 * Real.pi / G < 2 * Real.pi * r ↔ 1 < r * G) ∧
      (2 * Real.pi * r < 2 * Real.pi / G ↔ r * G < 1) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hp : ‖particleVelocity r G 1 0 0‖ = r := by
    rw [norm_particleVelocity, mul_one, abs_of_pos hr]
  have hw : ‖wavePhaseVelocity G 1‖ = 1 / G := by
    rw [norm_wavePhaseVelocity, abs_of_pos (div_pos zero_lt_one hG)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← rolling_pure_iff hr hG (b := 0) (t := 0) one_ne_zero, hp, hw,
      show 2 * Real.pi / G = 2 * Real.pi * (1 / G) by ring, mul_left_cancel_iff_of_pos h2pi]
  · rw [← rolling_slipping_iff hr hG (b := 0) (t := 0) one_ne_zero, hp, hw,
      show 2 * Real.pi / G = 2 * Real.pi * (1 / G) by ring, mul_lt_mul_iff_right₀ h2pi]
  · rw [← rolling_skidding_iff hr hG (b := 0) (t := 0) one_ne_zero, hp, hw,
      show 2 * Real.pi / G = 2 * Real.pi * (1 / G) by ring, mul_lt_mul_iff_right₀ h2pi]

/-! ### Speed Norm and Inter-Particle Arc-Length Monotonicity -/

/-- Exact speed norm of `trochoidCurve`: for `0 < ω`,
`‖deriv (trochoidCurve r G ω b) t‖ = ω * √(r² + 1 / G² - (2 r / G) cos(ω t))`. -/
theorem norm_deriv_trochoidCurve {r G ω b t : ℝ} (hω : 0 < ω) :
    ‖deriv (trochoidCurve r G ω b) t‖ =
      ω * Real.sqrt (r ^ 2 + 1 / G ^ 2 - (2 * r / G) * Real.cos (ω * t)) := by
  have hrad : 0 ≤ r ^ 2 + 1 / G ^ 2 - (2 * r / G) * Real.cos (ω * t) :=
    trochoid_radicand_nonneg r G (ω * t)
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hω.le (Real.sqrt_nonneg _)),
    norm_deriv_trochoidCurve_sq, mul_pow, Real.sq_sqrt hrad]

/-- For `a ≤ b`, `Manifold.curveArcLength (trochoidCurve r G ω b₀) a b` equals the interval
integral `∫ t in a..b, ‖deriv (trochoidCurve r G ω b₀) t‖`. -/
theorem curveArcLength_trochoidCurve_eq_intervalIntegral {r G ω b₀ a b : ℝ} (hab : a ≤ b) :
    Manifold.curveArcLength (trochoidCurve r G ω b₀) a b =
      ∫ t in a..b, ‖deriv (trochoidCurve r G ω b₀) t‖ := by
  rw [Manifold.curveArcLength_eq_integral_deriv, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Time derivative of fixed-lag trochoidal arc length: for `0 ≤ Δ`,
`d/ds L(s, s + Δ) = ‖γ'(t + Δ)‖ - ‖γ'(t)‖`. -/
theorem hasDerivAt_arcLength_lag {r G ω b Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℝ) :
    HasDerivAt (fun s ↦ Manifold.curveArcLength (trochoidCurve r G ω b) s (s + Δ))
      (‖deriv (trochoidCurve r G ω b) (t + Δ)‖ - ‖deriv (trochoidCurve r G ω b) t‖) t := by
  let g : ℝ → ℝ := fun u ↦ ‖deriv (trochoidCurve r G ω b) u‖
  have hcont : Continuous g := continuous_norm_deriv_trochoidCurve r G ω b
  have hint : ∀ a b' : ℝ, IntervalIntegrable g volume a b' :=
    fun a b' ↦ hcont.intervalIntegrable a b'
  have heq : (fun s ↦ Manifold.curveArcLength (trochoidCurve r G ω b) s (s + Δ)) =
      fun s ↦ (∫ u in (0 : ℝ)..s + Δ, g u) - ∫ u in (0 : ℝ)..s, g u := by
    ext s
    rw [curveArcLength_trochoidCurve_eq_intervalIntegral (by linarith),
      intervalIntegral.integral_interval_sub_left (hint 0 (s + Δ)) (hint 0 s)]
  rw [heq]
  have hF : ∀ x : ℝ, HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hint 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h1 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s + Δ, g u) (g (t + Δ)) t := by
    have hcomp := (hF (t + Δ)).comp t ((hasDerivAt_id t).add_const Δ)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  exact h1.sub (hF t)

private lemma norm_deriv_trochoidCurve_lt_of_height_lt {r G ω b t₁ t₂ : ℝ}
    (hG : 0 < G) (hω : 0 < ω)
    (hz : trochoidCurve r G ω b t₁ 1 < trochoidCurve r G ω b t₂ 1) :
    ‖deriv (trochoidCurve r G ω b) t₂‖ < ‖deriv (trochoidCurve r G ω b) t₁‖ := by
  rw [norm_deriv_trochoidCurve hω, norm_deriv_trochoidCurve hω]
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (trochoid_radicand_nonneg r G _) ?_) hω
  simp only [trochoidCurve_apply_one] at hz
  have h2G : 0 < 2 / G := div_pos zero_lt_two hG
  have hmul : (2 / G) * (r * Real.cos (ω * t₁)) < (2 / G) * (r * Real.cos (ω * t₂)) :=
    mul_lt_mul_of_pos_left hz h2G
  linarith [show (2 * r / G) * Real.cos (ω * t₁) = (2 / G) * (r * Real.cos (ω * t₁)) by ring,
    show (2 * r / G) * Real.cos (ω * t₂) = (2 / G) * (r * Real.cos (ω * t₂)) by ring]

/-- Rising-flank inter-particle arc-length monotonicity (`Gerstnerarx.tex:4385-4433`): if the
leading particle at `t + Δ` is strictly higher than the trailing particle at `t` on `[a, c]`,
then the connecting trochoidal arc length is strictly decreasing on `[a, c]`. -/
theorem arcLength_lag_strictAnti_on_rising {r G ω b Δ a c : ℝ}
    (hG : 0 < G) (hω : 0 < ω) (hΔ : 0 < Δ)
    (hrise : ∀ t ∈ Set.Icc a c, trochoidCurve r G ω b t 1 < trochoidCurve r G ω b (t + Δ) 1) :
    StrictAntiOn (fun s ↦ Manifold.curveArcLength (trochoidCurve r G ω b) s (s + Δ))
      (Set.Icc a c) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a c)
    (fun s _ ↦ (hasDerivAt_arcLength_lag hΔ.le s).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [(hasDerivAt_arcLength_lag hΔ.le t).deriv]
  exact sub_neg.mpr (norm_deriv_trochoidCurve_lt_of_height_lt hG hω (hrise t (interior_subset ht)))

/-- Concrete rising-flank corollary on the nontrivial interval `[-π / ω, -Δ]` when
`0 < Δ < π / ω`. -/
theorem arcLength_lag_strictAnti_on_rising_flank {r G ω b Δ : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) (hΔ : 0 < Δ) (hΔ' : Δ < Real.pi / ω) :
    (-Real.pi / ω < -Δ) ∧
      StrictAntiOn (fun s ↦ Manifold.curveArcLength (trochoidCurve r G ω b) s (s + Δ))
        (Set.Icc (-Real.pi / ω) (-Δ)) := by
  refine ⟨by rw [neg_div]; exact neg_lt_neg hΔ', ?_⟩
  refine arcLength_lag_strictAnti_on_rising hG hω hΔ fun t ht ↦ ?_
  simp only [trochoidCurve_apply_one]
  have h1 : -Real.pi ≤ ω * t := by
    have := mul_le_mul_of_nonneg_left ht.1 hω.le
    rwa [show ω * (-Real.pi / ω) = -Real.pi by field_simp [hω.ne']] at this
  have h2 : ω * (t + Δ) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left ht.2 hω.le
    linarith
  have hlt : ω * t < ω * (t + Δ) := by nlinarith
  have hcos : Real.cos (ω * t) < Real.cos (ω * (t + Δ)) :=
    strictMonoOn_cos_neg_pi_zero ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ hlt
  exact mul_lt_mul_of_pos_left hcos hr

/-- Falling-flank inter-particle arc-length monotonicity (`Gerstnerarx.tex:4434-4480`): if the
leading particle at `t + Δ` is strictly lower than the trailing particle at `t` throughout `[a, c]`,
then the connecting trochoidal arc length is strictly increasing on `[a, c]`. -/
theorem arcLength_lag_strictMono_on_falling {r G ω b Δ a c : ℝ}
    (hG : 0 < G) (hω : 0 < ω) (hΔ : 0 < Δ)
    (hfall : ∀ t ∈ Set.Icc a c, trochoidCurve r G ω b (t + Δ) 1 < trochoidCurve r G ω b t 1) :
    StrictMonoOn (fun s ↦ Manifold.curveArcLength (trochoidCurve r G ω b) s (s + Δ))
      (Set.Icc a c) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a c)
    (fun s _ ↦ (hasDerivAt_arcLength_lag hΔ.le s).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [(hasDerivAt_arcLength_lag hΔ.le t).deriv]
  exact sub_pos.mpr (norm_deriv_trochoidCurve_lt_of_height_lt hG hω (hfall t (interior_subset ht)))

/-- Concrete falling-flank corollary on the nontrivial interval `[0, π / ω - Δ]` when
`0 < Δ < π / ω`. -/
theorem arcLength_lag_strictMono_on_falling_flank {r G ω b Δ : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) (hΔ : 0 < Δ) (hΔ' : Δ < Real.pi / ω) :
    0 < Real.pi / ω - Δ ∧
      StrictMonoOn (fun s ↦ Manifold.curveArcLength (trochoidCurve r G ω b) s (s + Δ))
        (Set.Icc 0 (Real.pi / ω - Δ)) := by
  refine ⟨sub_pos.mpr hΔ', ?_⟩
  refine arcLength_lag_strictMono_on_falling hG hω hΔ fun t ht ↦ ?_
  simp only [trochoidCurve_apply_one]
  have h1 : 0 ≤ ω * t := mul_nonneg hω.le ht.1
  have h2 : ω * (t + Δ) ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left ht.2 hω.le
    rw [show ω * (Real.pi / ω - Δ) = Real.pi - ω * Δ by field_simp [hω.ne']] at this
    linarith
  have hlt : ω * t < ω * (t + Δ) := by nlinarith
  have hcos : Real.cos (ω * (t + Δ)) < Real.cos (ω * t) :=
    Real.strictAntiOn_cos ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ hlt
  exact mul_lt_mul_of_pos_left hcos hr

/-- Peak vs. trough symmetric window comparison (`Gerstnerarx.tex:13591-13607`): for
`0 < Δ < π / ω`, the trochoidal arc length over the peak-centered window `[-Δ / 2, Δ / 2]`
is strictly smaller than over the trough-centered window `[π / ω - Δ / 2, π / ω + Δ / 2]`. -/
theorem arcLength_peak_window_lt_trough_window {r G ω b Δ : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) (hΔ : 0 < Δ) (hΔ' : Δ < Real.pi / ω) :
    Manifold.curveArcLength (trochoidCurve r G ω b) (-Δ / 2) (Δ / 2) <
      Manifold.curveArcLength (trochoidCurve r G ω b)
        (Real.pi / ω - Δ / 2) (Real.pi / ω + Δ / 2) := by
  have hle1 : -Δ / 2 ≤ Δ / 2 := by linarith
  have hle2 : Real.pi / ω - Δ / 2 ≤ Real.pi / ω + Δ / 2 := by linarith
  rw [curveArcLength_trochoidCurve_eq_intervalIntegral hle1,
    curveArcLength_trochoidCurve_eq_intervalIntegral hle2]
  have hshift :
      ∫ t in (-Δ / 2)..(Δ / 2), ‖deriv (trochoidCurve r G ω b) (t + Real.pi / ω)‖ =
        ∫ t in (Real.pi / ω - Δ / 2)..(Real.pi / ω + Δ / 2),
          ‖deriv (trochoidCurve r G ω b) t‖ := by
    have h := intervalIntegral.integral_comp_add_right
      (fun t ↦ ‖deriv (trochoidCurve r G ω b) t‖) (Real.pi / ω) (a := -Δ / 2) (b := Δ / 2)
    rw [show -Δ / 2 + Real.pi / ω = Real.pi / ω - Δ / 2 by ring,
      show Δ / 2 + Real.pi / ω = Real.pi / ω + Δ / 2 by ring] at h
    exact h
  rw [← hshift]
  have hlt_end : -Δ / 2 < Δ / 2 := by linarith
  have hcont1 : ContinuousOn (fun t ↦ ‖deriv (trochoidCurve r G ω b) t‖)
      (Set.Icc (-Δ / 2) (Δ / 2)) :=
    (continuous_norm_deriv_trochoidCurve r G ω b).continuousOn
  have hcont2 : ContinuousOn (fun t ↦ ‖deriv (trochoidCurve r G ω b) (t + Real.pi / ω)‖)
      (Set.Icc (-Δ / 2) (Δ / 2)) :=
    ((continuous_norm_deriv_trochoidCurve r G ω b).comp
      (continuous_id.add continuous_const)).continuousOn
  have hpt : ∀ t ∈ Set.Icc (-Δ / 2) (Δ / 2),
      ‖deriv (trochoidCurve r G ω b) t‖ <
        ‖deriv (trochoidCurve r G ω b) (t + Real.pi / ω)‖ := by
    intro t ht
    have hωΔ : ω * Δ < Real.pi := (lt_div_iff₀' hω).mp hΔ'
    have hlo : -(Real.pi / 2) < ω * t := by
      have : ω * (-Δ / 2) ≤ ω * t := mul_le_mul_of_nonneg_left ht.1 hω.le
      linarith
    have hhi : ω * t < Real.pi / 2 := by
      have : ω * t ≤ ω * (Δ / 2) := mul_le_mul_of_nonneg_left ht.2 hω.le
      linarith
    have hcos_pos : 0 < Real.cos (ω * t) := Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
    have harg : ω * (t + Real.pi / ω) = ω * t + Real.pi := by
      field_simp [hω.ne']
    have hz : trochoidCurve r G ω b (t + Real.pi / ω) 1 < trochoidCurve r G ω b t 1 := by
      simp only [trochoidCurve_apply_one, harg, Real.cos_add_pi]
      nlinarith
    exact norm_deriv_trochoidCurve_lt_of_height_lt hG hω hz
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt_end
    hcont1 hcont2 (fun t ht ↦ (hpt t (Set.Ioc_subset_Icc_self ht)).le) ?_
  exact ⟨0, ⟨by linarith, by linarith⟩, hpt 0 ⟨by linarith, by linarith⟩⟩

/-! ### Section 7 (Part 2): Full-Cycle Arc Length and Elliptic Integrals -/

/-- Period-shift invariance (`Gerstnerarx.tex:12826-12829`): the arc length of a full cycle of
`trochoidCurve` is independent of the starting time `t₀`. -/
theorem arcLength_trochoidCurve_period_shift {r G ω b : ℝ} (hω : 0 < ω) (t₀ : ℝ) :
    Manifold.curveArcLength (trochoidCurve r G ω b) t₀ (t₀ + 2 * Real.pi / ω) =
      Manifold.curveArcLength (trochoidCurve r G ω b) 0 (2 * Real.pi / ω) := by
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  rw [curveArcLength_trochoidCurve_eq_intervalIntegral (by linarith),
    curveArcLength_trochoidCurve_eq_intervalIntegral hT]
  have hper : Function.Periodic (fun t ↦ ‖deriv (trochoidCurve r G ω b) t‖) (2 * Real.pi / ω) := by
    intro t
    dsimp only
    have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
      field_simp [hω.ne']
    rw [deriv_trochoidCurve, deriv_trochoidCurve, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simpa only [zero_add] using hper.intervalIntegral_add_eq t₀ 0

/-- Full-cycle arc-length integral (`\label{arclength}`, `Gerstnerarx.tex:12874-12886`):
`L = ω ∫₀^{2π/ω} √(r² + 1 / G² - (2 r / G) cos(ω t)) dt`. -/
theorem arcLength_trochoidCurve_eq_arclength {r G ω b : ℝ} (hω : 0 < ω) :
    Manifold.curveArcLength (trochoidCurve r G ω b) 0 (2 * Real.pi / ω) =
      ω * ∫ t in (0 : ℝ)..2 * Real.pi / ω,
        Real.sqrt (r ^ 2 + 1 / G ^ 2 - (2 * r / G) * Real.cos (ω * t)) := by
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  rw [curveArcLength_trochoidCurve_eq_intervalIntegral hT, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ norm_deriv_trochoidCurve hω

/-- Half-angle full-cycle integral (`\label{arclen3}`, `Gerstnerarx.tex:12929-12952`):
`L = 2 r ∫₀^π √(1 + 1 / (r G)² - 2 / (r G) + (4 / (r G)) sin² T) dT`. -/
theorem arcLength_trochoidCurve_eq_arclen3 {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) :
    Manifold.curveArcLength (trochoidCurve r G ω b) 0 (2 * Real.pi / ω) =
      2 * r * ∫ T in (0 : ℝ)..Real.pi,
        Real.sqrt (1 + 1 / (r * G) ^ 2 - 2 / (r * G) + (4 / (r * G)) * Real.sin T ^ 2) := by
  rw [arcLength_trochoidCurve_eq_arclength hω]
  let g : ℝ → ℝ :=
    fun T ↦ Real.sqrt (1 + 1 / (r * G) ^ 2 - 2 / (r * G) + (4 / (r * G)) * Real.sin T ^ 2)
  have hsub : (ω / 2) * ∫ t in (0 : ℝ)..2 * Real.pi / ω, g ((ω / 2) * t) =
      ∫ T in (0 : ℝ)..Real.pi, g T := by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi / ω)
      (f := g) (c := ω / 2)
    rwa [mul_zero, show (ω / 2) * (2 * Real.pi / ω) = Real.pi by field_simp [hω.ne']] at h
  have hint : ∫ t in (0 : ℝ)..2 * Real.pi / ω,
        Real.sqrt (r ^ 2 + 1 / G ^ 2 - (2 * r / G) * Real.cos (ω * t)) =
      r * ∫ t in (0 : ℝ)..2 * Real.pi / ω, g ((ω / 2) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hcos : Real.cos (ω * t) = 1 - 2 * Real.sin ((ω / 2) * t) ^ 2 := by
      have h2 := Real.cos_two_mul ((ω / 2) * t)
      rw [show 2 * ((ω / 2) * t) = ω * t by ring, Real.cos_sq'] at h2
      linarith
    have hrad : r ^ 2 + 1 / G ^ 2 - (2 * r / G) * Real.cos (ω * t) =
        r ^ 2 * (1 + 1 / (r * G) ^ 2 - 2 / (r * G) +
          (4 / (r * G)) * Real.sin ((ω / 2) * t) ^ 2) := by
      rw [hcos]
      field_simp [hr.ne', hG.ne']
      ring
    rw [hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [hint]
  linear_combination 2 * r * hsub

/-- Exact arc length of a cycloidal wave cycle (`\label{arclencyc}`, `Gerstnerarx.tex:12982-13031`):
when `r * G = 1`, `L = 8 * r`. -/
theorem arcLength_cycloid {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) (hrG : r * G = 1) :
    Manifold.curveArcLength (trochoidCurve r G ω b) 0 (2 * Real.pi / ω) = 8 * r := by
  rw [arcLength_trochoidCurve_eq_arclen3 hr hG hω, hrG]
  have hcongr : ∫ T in (0 : ℝ)..Real.pi,
        Real.sqrt (1 + 1 / (1 : ℝ) ^ 2 - 2 / 1 + 4 / 1 * Real.sin T ^ 2) =
      2 * ∫ T in (0 : ℝ)..Real.pi, Real.sin T := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun T hT ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hT
    have hsin : 0 ≤ Real.sin T := Real.sin_nonneg_of_nonneg_of_le_pi hT.1 hT.2
    have hsq : (1 : ℝ) + 1 / 1 ^ 2 - 2 / 1 + 4 / 1 * Real.sin T ^ 2 = (2 * Real.sin T) ^ 2 := by
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hcongr, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/-- Non-cycloidal elliptic integral reduction (`\label{arclenellip}`,
`Gerstnerarx.tex:13093-13123`): when `r * G ≠ 1`, setting `h = r * G`, `Q = 1 - 2 / h + 1 / h ^ 2`,
and `m = -(4 / h) / Q`, `L = 2 * r * √Q * ∫₀^π √(1 - m sin² T) dT`. -/
theorem arcLength_trochoidCurve_eq_arclenellip {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) (hrG : r * G ≠ 1) :
    let h := r * G
    let Q := 1 - 2 / h + 1 / h ^ 2
    let m := -(4 / h) / Q
    Manifold.curveArcLength (trochoidCurve r G ω b) 0 (2 * Real.pi / ω) =
      2 * r * Real.sqrt Q *
        ∫ T in (0 : ℝ)..Real.pi, Real.sqrt (1 - m * Real.sin T ^ 2) := by
  intro h Q m
  have hh0 : h ≠ 0 := (mul_pos hr hG).ne'
  have hQpos : 0 < Q := by
    have hsub : 1 - 1 / h ≠ 0 := by
      intro heq
      apply hrG
      have : (1 : ℝ) / h = 1 := by linarith
      exact (div_eq_one_iff_eq hh0).mp this |>.symm
    have hQeq : Q = (1 - 1 / h) ^ 2 := by dsimp only [Q]; ring
    rw [hQeq]
    exact sq_pos_of_ne_zero hsub
  rw [arcLength_trochoidCurve_eq_arclen3 hr hG hω, mul_assoc (2 * r),
    ← intervalIntegral.integral_const_mul (r := Real.sqrt Q)]
  refine congrArg (2 * r * ·) (intervalIntegral.integral_congr fun T _ ↦ ?_)
  have hfac : 1 + 1 / h ^ 2 - 2 / h + 4 / h * Real.sin T ^ 2 =
      Q * (1 - m * Real.sin T ^ 2) := by
    dsimp only [m]
    field_simp [hQpos.ne']
    dsimp only [Q]
    field_simp [hh0]
    ring
  rw [hfac, Real.sqrt_mul hQpos.le]

/-- Canonical parameter-form elliptic integral formula for non-cycloidal trochoids (`r * G ≠ 1`):
`L = 4 * r * √Q * TauCeti.Real.ellipticEParam m`. -/
theorem arcLength_trochoidCurve_eq_ellipticEParam {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) (hrG : r * G ≠ 1) :
    let h := r * G
    let Q := 1 - 2 / h + 1 / h ^ 2
    let m := -(4 / h) / Q
    Manifold.curveArcLength (trochoidCurve r G ω b) 0 (2 * Real.pi / ω) =
      4 * r * Real.sqrt Q * TauCeti.Real.ellipticEParam m := by
  intro h Q m
  rw [arcLength_trochoidCurve_eq_arclenellip hr hG hω hrG]
  have hint : ∀ a b' : ℝ,
      IntervalIntegrable (fun T ↦ Real.sqrt (1 - m * Real.sin T ^ 2)) volume a b' :=
    fun a b' ↦ (Continuous.sqrt (by fun_prop)).intervalIntegrable a b'
  have hsymm : ∫ T in Real.pi / 2..Real.pi, Real.sqrt (1 - m * Real.sin T ^ 2) =
      ∫ T in (0 : ℝ)..Real.pi / 2, Real.sqrt (1 - m * Real.sin T ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun T ↦ Real.sqrt (1 - m * Real.sin T ^ 2)) Real.pi (a := 0) (b := Real.pi / 2)
    simp only [Real.sin_pi_sub, sub_zero] at hcomp
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    exact hcomp.symm
  have hsplit : ∫ T in (0 : ℝ)..Real.pi, Real.sqrt (1 - m * Real.sin T ^ 2) =
      2 * TauCeti.Real.ellipticEParam m := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
      (hint (Real.pi / 2) Real.pi), hsymm, TauCeti.Real.ellipticEParam_def]
    have hcongr : ∫ T in (0 : ℝ)..Real.pi / 2, Real.sqrt (1 - m * Real.sin T ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi / 2, (1 - m * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun θ _ ↦ Real.sqrt_eq_rpow _
    rw [hcongr]
    ring
  rw [hsplit]
  ring

/-- Unified Legendre complete elliptic integral formula for every trochoidal wave (`0 < r`,
`0 < G`, `0 < ω`), covering cycloids (`r * G = 1`), prolate (`r * G > 1`), and curtate
(`r * G < 1`) profiles:
`L = 4 * (r + 1 / G) * TauCeti.Real.legendreEc (2 * √(r / G) / (r + 1 / G))`. -/
theorem arcLength_trochoidCurve_eq_legendreEc {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) :
    Manifold.curveArcLength (trochoidCurve r G ω b) 0 (2 * Real.pi / ω) =
      4 * (r + 1 / G) * TauCeti.Real.legendreEc (2 * Real.sqrt (r / G) / (r + 1 / G)) := by
  rcases eq_or_ne (r * G) 1 with hrG | hrG
  · have h1G : 1 / G = r := (div_eq_iff hG.ne').mpr hrG.symm
    have hmod : 2 * Real.sqrt (r / G) / (r + 1 / G) = 1 := by
      rw [show r / G = r * (1 / G) by ring, h1G, ← sq, Real.sqrt_sq hr.le]
      field_simp [hr.ne']
      ring
    have hEc1 : TauCeti.Real.legendreEc 1 = 1 := by
      have h := TauCeti.Real.ellipticEParam_eq_legendreEc (zero_le_one' ℝ)
      rw [TauCeti.Real.ellipticEParam_one, Real.sqrt_one] at h
      exact h.symm
    rw [arcLength_cycloid hr hG hω hrG, hmod, hEc1, h1G]
    ring
  · rw [arcLength_trochoidCurve_eq_ellipticEParam hr hG hω hrG]
    let h := r * G
    let Q := 1 - 2 / h + 1 / h ^ 2
    let m := -(4 / h) / Q
    have hh0 : h ≠ 0 := (mul_pos hr hG).ne'
    have hQeq : Q = (1 - 1 / h) ^ 2 := by dsimp only [Q]; ring
    have hsub_ne : 1 - 1 / h ≠ 0 := by
      intro heq
      apply hrG
      have : (1 : ℝ) / h = 1 := by linarith
      exact (div_eq_one_iff_eq hh0).mp this |>.symm
    have hQpos : 0 < Q := by rw [hQeq]; exact sq_pos_of_ne_zero hsub_ne
    have hdiff_ne : r - 1 / G ≠ 0 := by
      intro heq
      apply hrG
      exact (eq_div_iff hG.ne').mp (sub_eq_zero.mp heq)
    let c : ℝ := 2 * Real.sqrt (r / G) / |r - 1 / G|
    have hc_sq : c ^ 2 = -m := by
      have hm_neg : -m = (4 / h) / Q := by dsimp only [m]; ring
      rw [hm_neg]
      dsimp only [c]
      rw [div_pow, mul_pow, Real.sq_sqrt (div_pos hr hG).le, sq_abs]
      field_simp [hdiff_ne, hQpos.ne']
      dsimp only [Q, h]
      field_simp [hr.ne', hG.ne']
      ring
    have hm_eq : m = -(c ^ 2) := by linarith
    have h1c : 1 + c ^ 2 = (r + 1 / G) ^ 2 / (r - 1 / G) ^ 2 := by
      dsimp only [c]
      rw [div_pow, mul_pow, Real.sq_sqrt (div_pos hr hG).le, sq_abs]
      field_simp [hdiff_ne]
      ring
    have hsqrt_1c : Real.sqrt (1 + c ^ 2) = (r + 1 / G) / |r - 1 / G| := by
      rw [h1c, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
    have hrQ : r * Real.sqrt Q = |r - 1 / G| := by
      rw [hQeq, Real.sqrt_sq_eq_abs, ← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
      congr 1
      dsimp only [h]
      field_simp [hr.ne', hG.ne']
    have hmod_c : c / Real.sqrt (1 + c ^ 2) = 2 * Real.sqrt (r / G) / (r + 1 / G) := by
      rw [hsqrt_1c]
      dsimp only [c]
      field_simp [abs_ne_zero.mpr hdiff_ne]
    change 4 * r * Real.sqrt Q * TauCeti.Real.ellipticEParam m = _
    rw [hm_eq, TauCeti.Real.ellipticEParam_neg_sq, hmod_c]
    calc 4 * r * Real.sqrt Q *
          (Real.sqrt (1 + c ^ 2) * TauCeti.Real.legendreEc (2 * Real.sqrt (r / G) / (r + 1 / G)))
        = 4 * (r * Real.sqrt Q * Real.sqrt (1 + c ^ 2)) *
            TauCeti.Real.legendreEc (2 * Real.sqrt (r / G) / (r + 1 / G)) := by ring
      _ = 4 * (|r - 1 / G| * ((r + 1 / G) / |r - 1 / G|)) *
            TauCeti.Real.legendreEc (2 * Real.sqrt (r / G) / (r + 1 / G)) := by
          rw [hrQ, hsqrt_1c]
      _ = 4 * (r + 1 / G) * TauCeti.Real.legendreEc (2 * Real.sqrt (r / G) / (r + 1 / G)) := by
          rw [mul_div_cancel₀ _ (abs_ne_zero.mpr hdiff_ne)]

/-! ### Section 7 (Part 3): Equal-Arc-Length Pairs, Sharp Repair, and Counterexample -/

/-- Sharp characterization of equal-arc-length prolate/curtate pairs
(`Gerstnerarx.tex:13169-13182`): for `1 < r₁ * G₁` and `r₂ * G₂ < 1` with positive parameters,
the matched-coefficient system `2 * r₁ / G₁ = 2 * r₂ / G₂ ∧ r₁² + 1 / G₁² = r₂² + 1 / G₂²` holds if
and only if `r₁ = 1 / G₂ ∧ r₂ = 1 / G₁`. -/
theorem equal_arcLength_system_iff {r₁ G₁ r₂ G₂ : ℝ}
    (hr₁ : 0 < r₁) (hG₁ : 0 < G₁) (hr₂ : 0 < r₂) (hG₂ : 0 < G₂)
    (hpro : 1 < r₁ * G₁) (hcurt : r₂ * G₂ < 1) :
    (2 * r₁ / G₁ = 2 * r₂ / G₂ ∧ r₁ ^ 2 + 1 / G₁ ^ 2 = r₂ ^ 2 + 1 / G₂ ^ 2) ↔
      (r₁ = 1 / G₂ ∧ r₂ = 1 / G₁) := by
  constructor
  · rintro ⟨hcross, hsum⟩
    have hadd_sq : (r₁ + 1 / G₁) ^ 2 = (r₂ + 1 / G₂) ^ 2 := by
      have h1 : (r₁ + 1 / G₁) ^ 2 = r₁ ^ 2 + 1 / G₁ ^ 2 + 2 * r₁ / G₁ := by ring
      have h2 : (r₂ + 1 / G₂) ^ 2 = r₂ ^ 2 + 1 / G₂ ^ 2 + 2 * r₂ / G₂ := by ring
      linarith
    have hadd : r₁ + 1 / G₁ = r₂ + 1 / G₂ := by
      have hpos1 : 0 < r₁ + 1 / G₁ := by positivity
      have hpos2 : 0 < r₂ + 1 / G₂ := by positivity
      nlinarith
    have hsub_sq : (r₁ - 1 / G₁) ^ 2 = (r₂ - 1 / G₂) ^ 2 := by
      have h1 : (r₁ - 1 / G₁) ^ 2 = r₁ ^ 2 + 1 / G₁ ^ 2 - 2 * r₁ / G₁ := by ring
      have h2 : (r₂ - 1 / G₂) ^ 2 = r₂ ^ 2 + 1 / G₂ ^ 2 - 2 * r₂ / G₂ := by ring
      linarith
    have h1pos : 0 < r₁ - 1 / G₁ := sub_pos.mpr ((div_lt_iff₀ hG₁).mpr (by linarith))
    have h2neg : r₂ - 1 / G₂ < 0 := sub_neg.mpr ((lt_div_iff₀ hG₂).mpr hcurt)
    have hsub : r₁ - 1 / G₁ = -(r₂ - 1 / G₂) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsub_sq with heq | hneg
      · linarith
      · exact hneg
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    constructor
    · field_simp [hG₁.ne', hG₂.ne']
    · field_simp [hG₁.ne', hG₂.ne']
      ring

/-- Equal-arc-length sufficiency (`Gerstnerarx.tex:13165-13172`): any two trochoidal waves
whose parameters satisfy `2 * r₁ / G₁ = 2 * r₂ / G₂` and
`r₁ ^ 2 + 1 / G₁ ^ 2 = r₂ ^ 2 + 1 / G₂ ^ 2` have equal full-cycle arc lengths. -/
theorem arcLength_trochoidCurve_eq_of_system {r₁ G₁ ω₁ b₁ r₂ G₂ ω₂ b₂ : ℝ}
    (hr₁ : 0 < r₁) (hG₁ : 0 < G₁) (hω₁ : 0 < ω₁)
    (hr₂ : 0 < r₂) (hG₂ : 0 < G₂) (hω₂ : 0 < ω₂)
    (hcross : 2 * r₁ / G₁ = 2 * r₂ / G₂)
    (hsum : r₁ ^ 2 + 1 / G₁ ^ 2 = r₂ ^ 2 + 1 / G₂ ^ 2) :
    Manifold.curveArcLength (trochoidCurve r₁ G₁ ω₁ b₁) 0 (2 * Real.pi / ω₁) =
      Manifold.curveArcLength (trochoidCurve r₂ G₂ ω₂ b₂) 0 (2 * Real.pi / ω₂) := by
  have hrat : r₁ / G₁ = r₂ / G₂ := by linear_combination hcross / 2
  have hadd_sq : (r₁ + 1 / G₁) ^ 2 = (r₂ + 1 / G₂) ^ 2 := by
    have h1 : (r₁ + 1 / G₁) ^ 2 = r₁ ^ 2 + 1 / G₁ ^ 2 + 2 * r₁ / G₁ := by ring
    have h2 : (r₂ + 1 / G₂) ^ 2 = r₂ ^ 2 + 1 / G₂ ^ 2 + 2 * r₂ / G₂ := by ring
    linarith
  have hadd : r₁ + 1 / G₁ = r₂ + 1 / G₂ := by
    have hpos1 : 0 < r₁ + 1 / G₁ := by positivity
    have hpos2 : 0 < r₂ + 1 / G₂ := by positivity
    nlinarith
  rw [arcLength_trochoidCurve_eq_legendreEc hr₁ hG₁ hω₁,
    arcLength_trochoidCurve_eq_legendreEc hr₂ hG₂ hω₂, hadd, hrat]

/-- Any dual pair `(r₁, G₁)`, `(r₂, G₂)` satisfying `r₁ = 1 / G₂` and `r₂ = 1 / G₁` has equal
full-cycle arc length (independent of frequency `ω₁, ω₂ > 0`). -/
theorem arcLength_trochoidCurve_eq_of_dual {r₁ G₁ ω₁ b₁ r₂ G₂ ω₂ b₂ : ℝ}
    (hr₁ : 0 < r₁) (hG₁ : 0 < G₁) (hr₂ : 0 < r₂) (hG₂ : 0 < G₂)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (h₁ : r₁ = 1 / G₂) (h₂ : r₂ = 1 / G₁) :
    Manifold.curveArcLength (trochoidCurve r₁ G₁ ω₁ b₁) 0 (2 * Real.pi / ω₁) =
      Manifold.curveArcLength (trochoidCurve r₂ G₂ ω₂ b₂) 0 (2 * Real.pi / ω₂) := by
  rw [arcLength_trochoidCurve_eq_legendreEc hr₁ hG₁ hω₁,
    arcLength_trochoidCurve_eq_legendreEc hr₂ hG₂ hω₂, h₁, h₂]
  have hsum : 1 / G₂ + 1 / G₁ = 1 / G₁ + 1 / G₂ := add_comm _ _
  have hrat : 1 / G₂ / G₁ = 1 / G₁ / G₂ := by field_simp [hG₁.ne', hG₂.ne']
  rw [hsum, hrat]

/-- Figure 8 verification (`Gerstnerarx.tex:13248-13265`): the prolate wave `(r₁, G₁) = (1/2, 4)`
and curtate wave `(r₂, G₂) = (1/4, 2)` have equal full-cycle arc length. -/
theorem equal_arcLength_fig8_instance {ω₁ ω₂ b₁ b₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    1 < (1 / 2 : ℝ) * 4 ∧ (1 / 4 : ℝ) * 2 < 1 ∧
      Manifold.curveArcLength (trochoidCurve (1 / 2) 4 ω₁ b₁) 0 (2 * Real.pi / ω₁) =
        Manifold.curveArcLength (trochoidCurve (1 / 4) 2 ω₂ b₂) 0 (2 * Real.pi / ω₂) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact arcLength_trochoidCurve_eq_of_dual (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hω₁ hω₂ (by norm_num) (by norm_num)

/-- Two-cycle Figure 8 caption identity (`Gerstnerarx.tex:13260-13262`): over `[0, 4π / ω]`,
the prolate wave `(r₁, G₁) = (1/2, 4)` and curtate wave `(r₂, G₂) = (1/4, 2)` have equal
two-cycle arc length. -/
theorem equal_arcLength_fig8_two_cycles {ω₁ ω₂ b₁ b₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    Manifold.curveArcLength (trochoidCurve (1 / 2) 4 ω₁ b₁) 0 (4 * Real.pi / ω₁) =
      Manifold.curveArcLength (trochoidCurve (1 / 4) 2 ω₂ b₂) 0 (4 * Real.pi / ω₂) := by
  have htwo : ∀ (r G ω b : ℝ), 0 < ω →
      Manifold.curveArcLength (trochoidCurve r G ω b) 0 (4 * Real.pi / ω) =
        2 * Manifold.curveArcLength (trochoidCurve r G ω b) 0 (2 * Real.pi / ω) := by
    intro r G ω b hω
    have hT : 0 ≤ 2 * Real.pi / ω := by positivity
    have h2T : 0 ≤ 4 * Real.pi / ω := by positivity
    have hcont := continuous_norm_deriv_trochoidCurve r G ω b
    rw [curveArcLength_trochoidCurve_eq_intervalIntegral h2T,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (2 * Real.pi / ω))
        (hcont.intervalIntegrable (2 * Real.pi / ω) (4 * Real.pi / ω)),
      ← curveArcLength_trochoidCurve_eq_intervalIntegral hT,
      show (4 * Real.pi / ω) = 2 * Real.pi / ω + 2 * Real.pi / ω by ring,
      ← curveArcLength_trochoidCurve_eq_intervalIntegral (by linarith),
      arcLength_trochoidCurve_period_shift hω (2 * Real.pi / ω)]
    ring
  rw [htwo (1 / 2) 4 ω₁ b₁ hω₁, htwo (1 / 4) 2 ω₂ b₂ hω₂,
    (equal_arcLength_fig8_instance hω₁ hω₂).2.2]

/-- Counterexample showing the reduced condition `r₁ / G₁ = r₂ / G₂` (equivalently
`2 * π * r₁ * λ₁ = 2 * π * r₂ * λ₂`, `Gerstnerarx.tex:13178-13208`) is insufficient for equal
cycle arc length: `(r₁, G₁) = (2, 1)` (`r₁ * G₁ > 1`) and `(r₂, G₂) = (1/2, 1/4)` (`r₂ * G₂ < 1`)
agree in `r / G` and `2πr * λ`, yet `L(2, 1) < L(1/2, 1/4)`. -/
theorem equal_arcLength_reduced_cond_counterexample {ω₁ ω₂ b₁ b₂ : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    let r₁ : ℝ := 2
    let G₁ : ℝ := 1
    let r₂ : ℝ := 1 / 2
    let G₂ : ℝ := 1 / 4
    1 < r₁ * G₁ ∧ r₂ * G₂ < 1 ∧ r₁ / G₁ = r₂ / G₂ ∧
      (2 * Real.pi * r₁) * (2 * Real.pi / G₁) = (2 * Real.pi * r₂) * (2 * Real.pi / G₂) ∧
      Manifold.curveArcLength (trochoidCurve r₁ G₁ ω₁ b₁) 0 (2 * Real.pi / ω₁) <
        Manifold.curveArcLength (trochoidCurve r₂ G₂ ω₂ b₂) 0 (2 * Real.pi / ω₂) := by
  intro r₁ G₁ r₂ G₂
  refine ⟨by norm_num, by norm_num, by norm_num, by ring, ?_⟩
  rw [arcLength_trochoidCurve_eq_arclen3 (by norm_num) (by norm_num) hω₁,
    arcLength_trochoidCurve_eq_arclen3 (by norm_num) (by norm_num) hω₂]
  have hL1 : 2 * r₁ * ∫ T in (0 : ℝ)..Real.pi,
        Real.sqrt (1 + 1 / (r₁ * G₁) ^ 2 - 2 / (r₁ * G₁) + 4 / (r₁ * G₁) * Real.sin T ^ 2) =
      2 * ∫ T in (0 : ℝ)..Real.pi, Real.sqrt (1 + 8 * Real.sin T ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun T _ ↦ ?_
    have hrad : (1 : ℝ) + 1 / (r₁ * G₁) ^ 2 - 2 / (r₁ * G₁) + 4 / (r₁ * G₁) * Real.sin T ^ 2 =
        (1 / 4 : ℝ) * (1 + 8 * Real.sin T ^ 2) := by
      dsimp only [r₁, G₁]; norm_num; ring
    rw [hrad, Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp only [r₁]; ring
  have hL2 : 2 * r₂ * ∫ T in (0 : ℝ)..Real.pi,
        Real.sqrt (1 + 1 / (r₂ * G₂) ^ 2 - 2 / (r₂ * G₂) + 4 / (r₂ * G₂) * Real.sin T ^ 2) =
      2 * ∫ T in (0 : ℝ)..Real.pi, Real.sqrt (49 / 4 + 8 * Real.sin T ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun T _ ↦ ?_
    have hrad : (1 : ℝ) + 1 / (r₂ * G₂) ^ 2 - 2 / (r₂ * G₂) + 4 / (r₂ * G₂) * Real.sin T ^ 2 =
        4 * (49 / 4 + 8 * Real.sin T ^ 2) := by
      dsimp only [r₂, G₂]; norm_num; ring
    rw [hrad, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp only [r₂]; ring
  rw [hL1, hL2]
  refine mul_lt_mul_of_pos_left ?_ zero_lt_two
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.pi_pos
    (Continuous.sqrt (by fun_prop)).continuousOn
    (Continuous.sqrt (by fun_prop)).continuousOn ?_ ?_
  · intro T _
    exact Real.sqrt_le_sqrt (by linarith)
  · refine ⟨0, Set.left_mem_Icc.mpr Real.pi_pos.le, Real.sqrt_lt_sqrt (by positivity) ?_⟩
    linarith

/-- Concrete zero-hypothesis witness instantiating `equal_arcLength_reduced_cond_counterexample`
at `ω₁ = 1`, `ω₂ = 1`, `b₁ = 0`, and `b₂ = 0`. -/
theorem equal_arcLength_reduced_cond_witness :
    let r₁ : ℝ := 2
    let G₁ : ℝ := 1
    let r₂ : ℝ := 1 / 2
    let G₂ : ℝ := 1 / 4
    1 < r₁ * G₁ ∧ r₂ * G₂ < 1 ∧ r₁ / G₁ = r₂ / G₂ ∧
      (2 * Real.pi * r₁) * (2 * Real.pi / G₁) = (2 * Real.pi * r₂) * (2 * Real.pi / G₂) ∧
      Manifold.curveArcLength (trochoidCurve r₁ G₁ 1 0) 0 (2 * Real.pi / 1) <
        Manifold.curveArcLength (trochoidCurve r₂ G₂ 1 0) 0 (2 * Real.pi / 1) :=
  equal_arcLength_reduced_cond_counterexample (b₁ := 0) (b₂ := 0) zero_lt_one zero_lt_one

/-! ### Section 8: Wave Stability Characterization -/

/-- Wavelength `λ = 2 π / G` associated with wave number `G`. -/
noncomputable def wavelength (G : ℝ) : ℝ := 2 * Real.pi / G

/-- Definitional expansion of `wavelength`. -/
theorem wavelength_def (G : ℝ) : wavelength G = 2 * Real.pi / G := by rfl

/-- Evaluation of `wavelength`. -/
@[simp, grind =]
theorem wavelength_apply (G : ℝ) : wavelength G = 2 * Real.pi / G := by rfl

/-- Steepness ratio equals speed ratio (`\label{stability}`, `Gerstnerarx.tex:14175-14185`):
for `0 < r`, `0 < G`, and `ω ≠ 0`, `r * G = ‖D‖ / ‖P‖`. -/
theorem steepnessRatio_eq_speed_ratio {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    r * G = ‖particleVelocity r G ω b t‖ / ‖wavePhaseVelocity G ω‖ := by
  rw [norm_particleVelocity, norm_wavePhaseVelocity, abs_mul, abs_div,
    abs_of_pos hr, abs_of_pos hG]
  field_simp [(abs_pos.mpr hω).ne', hG.ne']

/-- Instability speed criterion (`Gerstnerarx.tex:14186-14240`): a Gerstner wave breaks
(`1 < r * G`) if and only if particle speed exceeds wave phase speed (`‖P‖ < ‖D‖`). -/
theorem steepnessRatio_gt_one_iff_particle_faster {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    1 < r * G ↔ ‖wavePhaseVelocity G ω‖ < ‖particleVelocity r G ω b t‖ :=
  (rolling_slipping_iff hr hG hω).symm

/-- Steepness ratio in terms of wavelength (`\label{stabgeom}`, `Gerstnerarx.tex:14254-14260`):
`r * (2 π / λ) = r * G` for `G ≠ 0`. -/
theorem steepnessRatio_eq_mul_two_pi_div_wavelength {G : ℝ} (r : ℝ) (hG : G ≠ 0) :
    r * (2 * Real.pi / wavelength G) = r * G := by
  rw [wavelength_apply]
  field_simp [Real.pi_pos.ne', hG]

/-- Geometric instability threshold (`\label{stabgeom}`, `Gerstnerarx.tex:14254-14260`):
for `0 < G`, `1 < r * G ↔ wavelength G / π < 2 * r` (wave height `2 r` exceeds `λ / π`). -/
theorem steepnessRatio_gt_one_iff_height_gt_wavelength_div_pi {r G : ℝ} (hG : 0 < G) :
    1 < r * G ↔ wavelength G / Real.pi < 2 * r := by
  rw [wavelength_apply, show (2 * Real.pi / G) / Real.pi = 2 / G by
    field_simp [Real.pi_pos.ne', hG.ne']]
  rw [div_lt_iff₀ hG]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2512_05353
