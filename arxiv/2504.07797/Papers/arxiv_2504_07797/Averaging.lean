module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, "Event-Triggered Source Seeking Control for Nonholonomic Systems",
   arXiv:2504.07797, https://arxiv.org/abs/2504.07797. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Averaging
public import Papers.arxiv_2504_07797.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Trigonometric Expansions, Period Averaging, and Proximity Bounds

Exact trigonometric identities, quadratic map expansions, period averages over `T = 2π / ω₃`,
Euclidean bounds on the dither and average disturbance vectors, and global `O(1 / ω₃)` averaging
proximity for event-triggered source seeking control.

## Main declarations

- Trigonometric velocity kinematics: `unicycleRhs_linearVel_zero`, `unicycleRhs_linearVel_one`,
  `erratum_dotX_expansion_counterexample`, `erratum_dotY_expansion_counterexample`.
- Quadratic field & demodulation decomposition: `signalField_add_dither_eq`,
  `gradientEstimate_eq_periodicGain_add_disturbance`, `demodulatedClosedLoopRhs_eq_expanded`.
- Period averages over `T = 2π / ω₃`: `periodAverage_periodicGainMatrix`,
  `periodAverage_zeroStateDemodDisturbance_zero`, `periodAverage_zeroStateDemodDisturbance_one`,
  `periodAverage_zeroStateDemodDisturbance_two`,
  `erratum_zeroStateDemodDisturbance_average_nonzero`, `IsZeroMeanPeriodicPerturbation`,
  `isZeroMeanPeriodicPerturbation_zero`.
- Euclidean bounds: `norm_ditherVector_le`, `norm_ditherVector_le_three_halves`,
  `norm_avgDisturbance_le`.
- Global averaging proximity: `averaging_proximity_global`.

## Source correspondence

- `ROK_CDC2025_v1.tex`, Section 2 (`L126`–`L679`) and
  Appendix (`L970`–`L986`):
  - Eqs. (8)–(9) (`L128`–`L131`):
    `unicycleRhs_linearVel_zero`, `unicycleRhs_linearVel_one`.
  - Eq. (38) (`L370`–`L373`): `signalField_add_dither_eq`.
  - Eq. (41) (`L385`), Eqs. (53)–(54) (`L579`–`L580`):
    `gradientEstimate_eq_periodicGain_add_disturbance`, `demodulatedClosedLoopRhs_eq_expanded`.
  - Eqs. (67)–(68) (`L667`–`L672`), `L281`:
    `periodAverage_periodicGainMatrix`, `periodAverage_zeroStateDemodDisturbance_zero`,
    `periodAverage_zeroStateDemodDisturbance_one`, `periodAverage_zeroStateDemodDisturbance_two`,
    `IsZeroMeanPeriodicPerturbation`.
  - Appendix bounds (`L868`, `L985`):
    `norm_avgDisturbance_le`, `norm_ditherVector_le`, `norm_ditherVector_le_three_halves`.
  - Appendix Plotnikov averaging (`L972`): `averaging_proximity_global`.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2504_07797

noncomputable section

/-! ### 1. Exact Trigonometric Expansion of Unicycle Kinematics -/

/-- Exact trigonometric expansion of `ẋ(t) = v(t) cos θ(t)` under `eq:vt_ETSSC_v1`. -/
theorem unicycleRhs_linearVel_zero (a₁ a₂ ω₁ ω₂ ω₃ a₃ θ u₁ u₂ t : ℝ) :
    unicycleRhs (unicycleLinearVel a₁ a₂ ω₁ ω₂ θ u₁ t) (unicycleAngularVel a₃ ω₃ u₂ t) θ 0 =
      (a₁ * ω₁ / 2) * Real.cos (ω₁ * t) +
        (1 / 2 : ℝ) * (1 + Real.sin (2 * θ) + Real.cos (2 * θ)) * u₁ +
        (a₁ * ω₁ / 2) * Real.cos (ω₁ * t) * Real.cos (2 * θ) +
        (a₂ * ω₂ / 2) * Real.sin (ω₂ * t) * Real.sin (2 * θ) := by
  simp only [unicycleRhs_apply_zero, unicycleLinearVel_apply]
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  rw [hcos2, hsin2]
  ring

/-- Exact trigonometric expansion of `ẏ(t) = v(t) sin θ(t)` under `eq:vt_ETSSC_v1`. -/
theorem unicycleRhs_linearVel_one (a₁ a₂ ω₁ ω₂ ω₃ a₃ θ u₁ u₂ t : ℝ) :
    unicycleRhs (unicycleLinearVel a₁ a₂ ω₁ ω₂ θ u₁ t) (unicycleAngularVel a₃ ω₃ u₂ t) θ 1 =
      (a₂ * ω₂ / 2) * Real.sin (ω₂ * t) +
        (1 / 2 : ℝ) * (1 + Real.sin (2 * θ) - Real.cos (2 * θ)) * u₁ +
        (a₁ * ω₁ / 2) * Real.cos (ω₁ * t) * Real.sin (2 * θ) -
        (a₂ * ω₂ / 2) * Real.sin (ω₂ * t) * Real.cos (2 * θ) := by
  simp only [unicycleRhs_apply_one, unicycleLinearVel_apply]
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  rw [hcos2, hsin2]
  ring

/-- Counterexample showing that the expanded formula in `eq:dotX_ETSSC_v2` (`L128`–`L129`)
differs from `v(t) cos θ(t)` when `a₁ = a₂ = ω₁ = ω₂ = 1`, `ω₃ = 1 / 2` (`ω₁ = ω₂ = 2 ω₃`),
`u₁ = 0`, `t = 0`, `θ = π / 4`. -/
theorem erratum_dotX_expansion_counterexample :
    let θ := Real.pi / 4
    let rhsPaper :=
      (1 * 1 / 2 : ℝ) * Real.cos (1 * 0) +
        (1 / 2 : ℝ) * (1 + Real.sin (2 * θ) + Real.cos (2 * θ)) * 0 +
        ((1 * 1 / 2 : ℝ) * Real.cos (1 * 0) + (1 * 1 / 2 : ℝ) * Real.sin (1 * 0)) *
          (Real.sin (2 * θ) + Real.cos (2 * θ))
    unicycleRhs (unicycleLinearVel 1 1 1 1 θ 0 0) (unicycleAngularVel 1 (1 / 2) 0 0) θ 0 ≠
      rhsPaper := by
  dsimp only
  rw [unicycleRhs_linearVel_zero]
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h2, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

/-- Counterexample showing that the expanded formula in `eq:dotY_ETSSC_v2` (`L130`–`L131`)
differs from `v(t) sin θ(t)` when `a₁ = a₂ = ω₁ = ω₂ = 1`, `ω₃ = 1 / 2` (`ω₁ = ω₂ = 2 ω₃`),
`u₁ = 0`, `t = 0`, `θ = 0`. -/
theorem erratum_dotY_expansion_counterexample :
    let θ : ℝ := 0
    let rhsPaper : ℝ :=
      (1 * 1 / 2 : ℝ) * Real.sin (1 * 0) +
        (1 / 2 : ℝ) * (1 + Real.sin (2 * θ) - Real.cos (2 * θ)) * 0 +
        ((1 * 1 / 2 : ℝ) * Real.cos (1 * 0) + (1 * 1 / 2 : ℝ) * Real.sin (1 * 0)) *
          (Real.sin (2 * θ) - Real.cos (2 * θ))
    unicycleRhs (unicycleLinearVel 1 1 1 1 θ 0 0) (unicycleAngularVel 1 (1 / 2) 0 0) θ 1 ≠
      rhsPaper := by
  dsimp only
  rw [unicycleRhs_linearVel_one]
  norm_num

/-! ### 2. Quadratic Signal Field Expansion and Demodulation Decomposition -/

/-- Exact expansion of `Q(q* + q̃ + S(t))` (`eq:Q_ETSSC_v3` plus the neglected quadratic
residual `-(1/2) (q̃₀² + q̃₁² + q̃₂²)`). -/
theorem signalField_add_dither_eq (qStar qTilde : EuclideanSpace ℝ (Fin 3))
    (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    signalField qStar QStar (qStar + qTilde + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t) =
      linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t qTilde -
        (1 / 2 : ℝ) * (qTilde 0 ^ 2 + qTilde 1 ^ 2 + qTilde 2 ^ 2) := by
  simp only [signalField_apply, linearizedSignalField_apply, PiLp.add_apply,
    ditherVector_apply_zero, ditherVector_apply_one, ditherVector_apply_two]
  have hc1 : Real.cos (2 * ω₁ * t) = 1 - 2 * Real.sin (ω₁ * t) ^ 2 := by
    have h := Real.cos_two_mul (ω₁ * t)
    have hsq := Real.sin_sq_add_cos_sq (ω₁ * t)
    have heq : 2 * (ω₁ * t) = 2 * ω₁ * t := by ring
    rw [heq] at h; linarith
  have hc2 : Real.cos (2 * ω₂ * t) = 2 * Real.cos (ω₂ * t) ^ 2 - 1 := by
    have h := Real.cos_two_mul (ω₂ * t)
    have heq : 2 * (ω₂ * t) = 2 * ω₂ * t := by ring
    rwa [heq] at h
  have hc3 : Real.cos (2 * ω₃ * t) = 1 - 2 * Real.sin (ω₃ * t) ^ 2 := by
    have h := Real.cos_two_mul (ω₃ * t)
    have hsq := Real.sin_sq_add_cos_sq (ω₃ * t)
    have heq : 2 * (ω₃ * t) = 2 * ω₃ * t := by ring
    rw [heq] at h; linarith
  rw [hc1, hc2, hc3]
  ring

/-- Exact decomposition `Ĝ(t) = ℋ(t) q̃ + Δ̂(t)` (`eq:hatG_ETSSC_v2`). -/
theorem gradientEstimate_eq_periodicGain_add_disturbance
    (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (qTilde : EuclideanSpace ℝ (Fin 3)) :
    gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t qTilde =
      Matrix.toEuclideanLin (periodicGainMatrix a₁ a₂ a₃ ω₁ ω₂ ω₃ t) qTilde +
        zeroStateDemodDisturbance QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t := by
  ext i
  fin_cases i <;>
    simp only [gradientEstimate_apply, zeroStateDemodDisturbance_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, periodicGainMatrix_apply, demodulationVector_apply_zero,
      demodulationVector_apply_one, demodulationVector_apply_two, linearizedSignalField_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, smul_eq_mul] <;>
    field_simp [ha₁, ha₂, ha₃] <;>
    ring

/-- Exact closed-loop demodulated expansion (`eq:dotq_ETSSC_v2`–`eq:tildeDelta_ETSSC_v1`,
`L579`–`L580`): substituting `Ĝ(s) = ℋ(s) q̃ + Δ̂(s)` (`eq:hatG_ETSSC_v2`) into
`demodulatedClosedLoopRhs` yields `(A(s) - B(s) K ℋ(s)) q̃ - B(s) K e + (-B(s) K Δ̂(s) + Δ(s))`. -/
theorem demodulatedClosedLoopRhs_eq_expanded
    (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar : ℝ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (ΔA : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΔB : ℝ → Matrix (Fin 3) (Fin 2) ℝ)
    (ΔOsc : ℝ → EuclideanSpace ℝ (Fin 3))
    (K : Matrix (Fin 2) (Fin 3) ℝ) (qTilde e : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    let As := avgStateMatrix a₁ a₃ ω₃ thetaStar + ΔA s
    let Bs := avgInputMatrix a₃ thetaStar + ΔB s
    let Hs := periodicGainMatrix a₁ a₂ a₃ ω₁ ω₂ ω₃ s
    demodulatedClosedLoopRhs QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar ΔA ΔB ΔOsc K qTilde e s =
      Matrix.toEuclideanLin (As - Bs * K * Hs) qTilde -
        Matrix.toEuclideanLin (Bs * K) e +
        (-Matrix.toEuclideanLin (Bs * K) (zeroStateDemodDisturbance QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s) +
          (avgDisturbance a₁ a₃ ω₃ thetaStar + ΔOsc s)) := by
  dsimp only
  rw [demodulatedClosedLoopRhs_apply,
    gradientEstimate_eq_periodicGain_add_disturbance QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s ha₁ ha₂ ha₃]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Fin.sum_univ_two]
  ring

/-! ### 3. Period Averages over `T = 2π / ω₃` -/

private lemma two_sin_mul_sin_eq (a b : ℝ) :
    2 * Real.sin a * Real.sin b = Real.cos (a - b) - Real.cos (a + b) := by
  linarith [Real.cos_sub a b, Real.cos_add a b]

private lemma two_sin_mul_cos_eq (a b : ℝ) :
    2 * Real.sin a * Real.cos b = Real.sin (a + b) + Real.sin (a - b) := by
  linarith [Real.sin_add a b, Real.sin_sub a b]

private lemma two_cos_mul_cos_eq (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (a + b) + Real.cos (a - b) := by
  linarith [Real.cos_add a b, Real.cos_sub a b]

private lemma integral_cos_mul_period_zero {k ω₃ : ℝ} (hk : k ≠ 0) (hω : 0 < ω₃)
    (hsin : Real.sin (k * (2 * Real.pi)) = 0) :
    ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), Real.cos (k * ω₃ * γ) = 0 := by
  have hkω : k * ω₃ ≠ 0 := mul_ne_zero hk hω.ne'
  have hd : ∀ γ ∈ uIcc (0 : ℝ) (2 * Real.pi / ω₃),
      HasDerivAt (fun s ↦ Real.sin (k * ω₃ * s) / (k * ω₃)) (Real.cos (k * ω₃ * γ)) γ := by
    intro γ _
    have h1 : HasDerivAt (fun s ↦ k * ω₃ * s) (k * ω₃) γ := by
      simpa using (hasDerivAt_id γ).const_mul (k * ω₃)
    have h2 : HasDerivAt (fun s ↦ Real.sin (k * ω₃ * s) / (k * ω₃))
        (Real.cos (k * ω₃ * γ) * (k * ω₃) / (k * ω₃)) γ :=
      (Real.hasDerivAt_sin (k * ω₃ * γ) |>.comp γ h1).div_const (k * ω₃)
    exact h2.congr_deriv (by field_simp [hkω])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  have harg : k * ω₃ * (2 * Real.pi / ω₃) = k * (2 * Real.pi) := by field_simp [hω.ne']
  rw [harg, hsin, zero_div]

private lemma integral_sin_mul_period_zero {k ω₃ : ℝ} (hk : k ≠ 0) (hω : 0 < ω₃)
    (hcos : Real.cos (k * (2 * Real.pi)) = 1) :
    ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), Real.sin (k * ω₃ * γ) = 0 := by
  have hkω : k * ω₃ ≠ 0 := mul_ne_zero hk hω.ne'
  have hd : ∀ γ ∈ uIcc (0 : ℝ) (2 * Real.pi / ω₃),
      HasDerivAt (fun s ↦ -Real.cos (k * ω₃ * s) / (k * ω₃)) (Real.sin (k * ω₃ * γ)) γ := by
    intro γ _
    have h1 : HasDerivAt (fun s ↦ k * ω₃ * s) (k * ω₃) γ := by
      simpa using (hasDerivAt_id γ).const_mul (k * ω₃)
    have h2 : HasDerivAt (fun s ↦ -Real.cos (k * ω₃ * s) / (k * ω₃))
        (-(-Real.sin (k * ω₃ * γ) * (k * ω₃)) / (k * ω₃)) γ :=
      ((Real.hasDerivAt_cos (k * ω₃ * γ) |>.comp γ h1).neg).div_const (k * ω₃)
    exact h2.congr_deriv (by field_simp [hkω])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.cos_zero]
  have harg : k * ω₃ * (2 * Real.pi / ω₃) = k * (2 * Real.pi) := by field_simp [hω.ne']
  rw [harg, hcos]
  ring

private lemma sin_and_cos_nat_two_pi (n : ℕ) :
    Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 ∧ Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
      have harg : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_add, Real.cos_add, Real.sin_two_pi, Real.cos_two_pi, ih.1, ih.2]
      constructor <;> ring

private lemma sin_nat_two_pi (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 :=
  (sin_and_cos_nat_two_pi n).1

private lemma cos_nat_two_pi (n : ℕ) : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 :=
  (sin_and_cos_nat_two_pi n).2

/-- Entrywise period average `(1 / T) ∫_0^T ℋ(γ) dγ = I₃` (`eq:Mav_event`) for `T = 2π / ω₃`
and `ω₁ = ω₂ = 2 ω₃` (`assum:w`). -/
theorem periodAverage_periodicGainMatrix (a₁ a₂ a₃ ω₁ ω₂ ω₃ : ℝ)
    (hω₁ : ω₁ = 2 * ω₃) (hω₂ : ω₂ = 2 * ω₃) (hω₃ : 0 < ω₃) (i j : Fin 3) :
    (1 / (2 * Real.pi / ω₃)) *
        ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), periodicGainMatrix a₁ a₂ a₃ ω₁ ω₂ ω₃ γ i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  subst hω₁ hω₂
  have hT : 2 * Real.pi / ω₃ ≠ 0 := (div_pos Real.two_pi_pos hω₃).ne'
  have hc1 : IntervalIntegrable (fun γ ↦ Real.cos (1 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun γ ↦ Real.cos (2 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun γ ↦ Real.cos (3 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun γ ↦ Real.cos (4 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hs1 : IntervalIntegrable (fun γ ↦ Real.sin (1 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hs3 : IntervalIntegrable (fun γ ↦ Real.sin (3 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hs4 : IntervalIntegrable (fun γ ↦ Real.sin (4 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hcos1 : Real.cos (1 * (2 * Real.pi)) = 1 := by simp
  have hcos3 : Real.cos (3 * (2 * Real.pi)) = 1 := by simpa using cos_nat_two_pi 3
  have hcos4 : Real.cos (4 * (2 * Real.pi)) = 1 := by simpa using cos_nat_two_pi 4
  have hsin1 : Real.sin (1 * (2 * Real.pi)) = 0 := by simp
  have hsin2 : Real.sin (2 * (2 * Real.pi)) = 0 := by simpa using sin_nat_two_pi 2
  have hsin3 : Real.sin (3 * (2 * Real.pi)) = 0 := by simpa using sin_nat_two_pi 3
  have hsin4 : Real.sin (4 * (2 * Real.pi)) = 0 := by simpa using sin_nat_two_pi 4
  fin_cases i <;> fin_cases j <;> simp only [periodicGainMatrix_apply, Matrix.one_apply,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  · have hid : (fun γ ↦ 2 * Real.sin (2 * ω₃ * γ) ^ 2) =
        (fun γ ↦ (1 : ℝ) - Real.cos (4 * ω₃ * γ)) := by
      ext γ
      have h := Real.cos_two_mul (2 * ω₃ * γ)
      have hsq := Real.sin_sq_add_cos_sq (2 * ω₃ * γ)
      have heq : 2 * (2 * ω₃ * γ) = 4 * ω₃ * γ := by ring
      rw [heq] at h; linarith
    rw [hid, intervalIntegral.integral_sub intervalIntegrable_const hc4,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      integral_cos_mul_period_zero (by norm_num) hω₃ hsin4, sub_zero]
    field_simp [hT]; ring
  · have hid : (fun γ ↦ -(2 * a₂ / a₁) * Real.sin (2 * ω₃ * γ) * Real.cos (2 * ω₃ * γ)) =
        (fun γ ↦ -(a₂ / a₁) * Real.sin (4 * ω₃ * γ)) := by
      ext γ
      have := Real.sin_two_mul (2 * ω₃ * γ)
      have heq : 2 * (2 * ω₃ * γ) = 4 * ω₃ * γ := by ring
      rw [heq] at this
      calc -(2 * a₂ / a₁) * Real.sin (2 * ω₃ * γ) * Real.cos (2 * ω₃ * γ)
          = -(a₂ / a₁) * (2 * Real.sin (2 * ω₃ * γ) * Real.cos (2 * ω₃ * γ)) := by ring
        _ = -(a₂ / a₁) * Real.sin (4 * ω₃ * γ) := by rw [← this]
    rw [hid, intervalIntegral.integral_const_mul,
      integral_sin_mul_period_zero (by norm_num) hω₃ hcos4, mul_zero, mul_zero]
  · have hid : (fun γ ↦ (2 * a₃ / a₁) * Real.sin (2 * ω₃ * γ) * Real.sin (ω₃ * γ)) =
        (fun γ ↦ (a₃ / a₁) * (Real.cos (1 * ω₃ * γ) - Real.cos (3 * ω₃ * γ))) := by
      ext γ
      have := two_sin_mul_sin_eq (2 * ω₃ * γ) (ω₃ * γ)
      have hsub : 2 * ω₃ * γ - ω₃ * γ = 1 * ω₃ * γ := by ring
      have hadd : 2 * ω₃ * γ + ω₃ * γ = 3 * ω₃ * γ := by ring
      rw [hsub, hadd] at this
      calc (2 * a₃ / a₁) * Real.sin (2 * ω₃ * γ) * Real.sin (ω₃ * γ)
          = (a₃ / a₁) * (2 * Real.sin (2 * ω₃ * γ) * Real.sin (ω₃ * γ)) := by ring
        _ = (a₃ / a₁) * (Real.cos (1 * ω₃ * γ) - Real.cos (3 * ω₃ * γ)) := by rw [this]
    rw [hid, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hc1 hc3,
      integral_cos_mul_period_zero (by norm_num) hω₃ hsin1,
      integral_cos_mul_period_zero (by norm_num) hω₃ hsin3, sub_zero, mul_zero, mul_zero]
  · have hid : (fun γ ↦ -(2 * a₁ / a₂) * Real.cos (2 * ω₃ * γ) * Real.sin (2 * ω₃ * γ)) =
        (fun γ ↦ -(a₁ / a₂) * Real.sin (4 * ω₃ * γ)) := by
      ext γ
      have := Real.sin_two_mul (2 * ω₃ * γ)
      have heq : 2 * (2 * ω₃ * γ) = 4 * ω₃ * γ := by ring
      rw [heq] at this
      calc -(2 * a₁ / a₂) * Real.cos (2 * ω₃ * γ) * Real.sin (2 * ω₃ * γ)
          = -(a₁ / a₂) * (2 * Real.sin (2 * ω₃ * γ) * Real.cos (2 * ω₃ * γ)) := by ring
        _ = -(a₁ / a₂) * Real.sin (4 * ω₃ * γ) := by rw [← this]
    rw [hid, intervalIntegral.integral_const_mul,
      integral_sin_mul_period_zero (by norm_num) hω₃ hcos4, mul_zero, mul_zero]
  · have hid : (fun γ ↦ 2 * Real.cos (2 * ω₃ * γ) ^ 2) =
        (fun γ ↦ (1 : ℝ) + Real.cos (4 * ω₃ * γ)) := by
      ext γ
      have := Real.cos_two_mul (2 * ω₃ * γ)
      have heq : 2 * (2 * ω₃ * γ) = 4 * ω₃ * γ := by ring
      rw [heq] at this; linarith
    rw [hid, intervalIntegral.integral_add intervalIntegrable_const hc4,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      integral_cos_mul_period_zero (by norm_num) hω₃ hsin4, add_zero]
    field_simp [hT]; ring
  · have hid : (fun γ ↦ -(2 * a₃ / a₂) * Real.cos (2 * ω₃ * γ) * Real.sin (ω₃ * γ)) =
        (fun γ ↦ -(a₃ / a₂) * (Real.sin (3 * ω₃ * γ) - Real.sin (1 * ω₃ * γ))) := by
      ext γ
      have := two_sin_mul_cos_eq (ω₃ * γ) (2 * ω₃ * γ)
      have hadd : ω₃ * γ + 2 * ω₃ * γ = 3 * ω₃ * γ := by ring
      have hsub : ω₃ * γ - 2 * ω₃ * γ = -(1 * ω₃ * γ) := by ring
      rw [hadd, hsub, Real.sin_neg] at this
      calc -(2 * a₃ / a₂) * Real.cos (2 * ω₃ * γ) * Real.sin (ω₃ * γ)
          = -(a₃ / a₂) * (2 * Real.sin (ω₃ * γ) * Real.cos (2 * ω₃ * γ)) := by ring
        _ = -(a₃ / a₂) * (Real.sin (3 * ω₃ * γ) + -Real.sin (1 * ω₃ * γ)) := by rw [this]
        _ = -(a₃ / a₂) * (Real.sin (3 * ω₃ * γ) - Real.sin (1 * ω₃ * γ)) := by ring
    rw [hid, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hs3 hs1,
      integral_sin_mul_period_zero (by norm_num) hω₃ hcos3,
      integral_sin_mul_period_zero (by norm_num) hω₃ hcos1, sub_zero, mul_zero, mul_zero]
  · have hid : (fun γ ↦ (2 * a₁ / a₃) * Real.sin (ω₃ * γ) * Real.sin (2 * ω₃ * γ)) =
        (fun γ ↦ (a₁ / a₃) * (Real.cos (1 * ω₃ * γ) - Real.cos (3 * ω₃ * γ))) := by
      ext γ
      have := two_sin_mul_sin_eq (2 * ω₃ * γ) (ω₃ * γ)
      have hsub : 2 * ω₃ * γ - ω₃ * γ = 1 * ω₃ * γ := by ring
      have hadd : 2 * ω₃ * γ + ω₃ * γ = 3 * ω₃ * γ := by ring
      rw [hsub, hadd] at this
      calc (2 * a₁ / a₃) * Real.sin (ω₃ * γ) * Real.sin (2 * ω₃ * γ)
          = (a₁ / a₃) * (2 * Real.sin (2 * ω₃ * γ) * Real.sin (ω₃ * γ)) := by ring
        _ = (a₁ / a₃) * (Real.cos (1 * ω₃ * γ) - Real.cos (3 * ω₃ * γ)) := by rw [this]
    rw [hid, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hc1 hc3,
      integral_cos_mul_period_zero (by norm_num) hω₃ hsin1,
      integral_cos_mul_period_zero (by norm_num) hω₃ hsin3, sub_zero, mul_zero, mul_zero]
  · have hid : (fun γ ↦ -(2 * a₂ / a₃) * Real.sin (ω₃ * γ) * Real.cos (2 * ω₃ * γ)) =
        (fun γ ↦ -(a₂ / a₃) * (Real.sin (3 * ω₃ * γ) - Real.sin (1 * ω₃ * γ))) := by
      ext γ
      have := two_sin_mul_cos_eq (ω₃ * γ) (2 * ω₃ * γ)
      have hadd : ω₃ * γ + 2 * ω₃ * γ = 3 * ω₃ * γ := by ring
      have hsub : ω₃ * γ - 2 * ω₃ * γ = -(1 * ω₃ * γ) := by ring
      rw [hadd, hsub, Real.sin_neg] at this
      calc -(2 * a₂ / a₃) * Real.sin (ω₃ * γ) * Real.cos (2 * ω₃ * γ)
          = -(a₂ / a₃) * (2 * Real.sin (ω₃ * γ) * Real.cos (2 * ω₃ * γ)) := by ring
        _ = -(a₂ / a₃) * (Real.sin (3 * ω₃ * γ) + -Real.sin (1 * ω₃ * γ)) := by rw [this]
        _ = -(a₂ / a₃) * (Real.sin (3 * ω₃ * γ) - Real.sin (1 * ω₃ * γ)) := by ring
    rw [hid, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hs3 hs1,
      integral_sin_mul_period_zero (by norm_num) hω₃ hcos3,
      integral_sin_mul_period_zero (by norm_num) hω₃ hcos1, sub_zero, mul_zero, mul_zero]
  · have hid : (fun γ ↦ 2 * Real.sin (ω₃ * γ) ^ 2) =
        (fun γ ↦ (1 : ℝ) - Real.cos (2 * ω₃ * γ)) := by
      ext γ
      have h := Real.cos_two_mul (ω₃ * γ)
      have hsq := Real.sin_sq_add_cos_sq (ω₃ * γ)
      have heq : 2 * (ω₃ * γ) = 2 * ω₃ * γ := by ring
      rw [heq] at h; linarith
    rw [hid, intervalIntegral.integral_sub intervalIntegrable_const hc2,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      integral_cos_mul_period_zero (by norm_num) hω₃ hsin2, sub_zero]
    field_simp [hT]; ring

/-- First component of the period average of `Δ̂(γ)` vanishes over `T = 2π / ω₃`. -/
theorem periodAverage_zeroStateDemodDisturbance_zero (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ : ℝ)
    (hω₁ : ω₁ = 2 * ω₃) (hω₂ : ω₂ = 2 * ω₃) (hω₃ : 0 < ω₃) :
    (1 / (2 * Real.pi / ω₃)) *
        ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃),
          zeroStateDemodDisturbance QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ γ 0 = 0 := by
  subst hω₁ hω₂
  set c₀ := QStar - a₁ ^ 2 / 16 - a₂ ^ 2 / 16 - a₃ ^ 2 / 16
  set c₄ := a₁ ^ 2 / 16 - a₂ ^ 2 / 16
  set c₂ := a₃ ^ 2 / 16
  have hid : (fun γ ↦ zeroStateDemodDisturbance QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ γ 0) =
      (fun γ ↦ -(4 / a₁) * c₀ * Real.sin (2 * ω₃ * γ) -
        (2 / a₁) * c₄ * Real.sin (6 * ω₃ * γ) + (2 / a₁) * c₄ * Real.sin (2 * ω₃ * γ) -
        (2 / a₁) * c₂ * Real.sin (4 * ω₃ * γ)) := by
    ext γ
    simp only [zeroStateDemodDisturbance_apply, PiLp.smul_apply, demodulationVector_apply_zero,
      linearizedSignalField_apply, PiLp.zero_apply, smul_eq_mul]
    have h24 := two_sin_mul_cos_eq (2 * ω₃ * γ) (4 * ω₃ * γ)
    have h22 := Real.sin_two_mul (2 * ω₃ * γ)
    have ha1 : 2 * ω₃ * γ + 4 * ω₃ * γ = 6 * ω₃ * γ := by ring
    have hs1 : 2 * ω₃ * γ - 4 * ω₃ * γ = -(2 * ω₃ * γ) := by ring
    have ha2 : 2 * (2 * ω₃ * γ) = 4 * ω₃ * γ := by ring
    rw [ha1, hs1, Real.sin_neg] at h24
    rw [ha2] at h22
    have h4eq : 2 * (2 * ω₃) * γ = 4 * ω₃ * γ := by ring
    rw [h4eq]
    have hsin6 : Real.sin (6 * ω₃ * γ) =
        2 * Real.sin (2 * ω₃ * γ) * Real.cos (4 * ω₃ * γ) + Real.sin (2 * ω₃ * γ) := by
      linarith [h24]
    rw [hsin6, h22]
    dsimp [c₀, c₄, c₂]
    ring
  have hs2 : IntervalIntegrable (fun γ ↦ Real.sin (2 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hs4 : IntervalIntegrable (fun γ ↦ Real.sin (4 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hs6 : IntervalIntegrable (fun γ ↦ Real.sin (6 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hcos2 : Real.cos (2 * (2 * Real.pi)) = 1 := by simpa using cos_nat_two_pi 2
  have hcos4 : Real.cos (4 * (2 * Real.pi)) = 1 := by simpa using cos_nat_two_pi 4
  have hcos6 : Real.cos (6 * (2 * Real.pi)) = 1 := by simpa using cos_nat_two_pi 6
  rw [hid,
    intervalIntegral.integral_sub
      ((hs2.const_mul _).sub (hs6.const_mul _) |>.add (hs2.const_mul _)) (hs4.const_mul _),
    intervalIntegral.integral_add ((hs2.const_mul _).sub (hs6.const_mul _)) (hs2.const_mul _),
    intervalIntegral.integral_sub (hs2.const_mul _) (hs6.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_mul_period_zero (by norm_num) hω₃ hcos2,
    integral_sin_mul_period_zero (by norm_num) hω₃ hcos6,
    integral_sin_mul_period_zero (by norm_num) hω₃ hcos4]
  ring

/-- Second component of the period average of `Δ̂(γ)` equals `a₃² / (8 a₂)` under
`ω₁ = ω₂ = 2 ω₃` and `a₂ ≠ 0`. -/
theorem periodAverage_zeroStateDemodDisturbance_one (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ : ℝ)
    (ha₂ : a₂ ≠ 0) (hω₁ : ω₁ = 2 * ω₃) (hω₂ : ω₂ = 2 * ω₃) (hω₃ : 0 < ω₃) :
    (1 / (2 * Real.pi / ω₃)) *
        ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃),
          zeroStateDemodDisturbance QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ γ 1 = a₃ ^ 2 / (8 * a₂) := by
  subst hω₁ hω₂
  have hT : 2 * Real.pi / ω₃ ≠ 0 := (div_pos Real.two_pi_pos hω₃).ne'
  set c₀ := QStar - a₁ ^ 2 / 16 - a₂ ^ 2 / 16 - a₃ ^ 2 / 16
  set c₄ := a₁ ^ 2 / 16 - a₂ ^ 2 / 16
  set c₂ := a₃ ^ 2 / 16
  have hid : (fun γ ↦ zeroStateDemodDisturbance QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ γ 1) =
      (fun γ ↦ (2 / a₂) * c₂ + (4 / a₂) * c₀ * Real.cos (2 * ω₃ * γ) +
        (2 / a₂) * c₄ * Real.cos (6 * ω₃ * γ) + (2 / a₂) * c₄ * Real.cos (2 * ω₃ * γ) +
        (2 / a₂) * c₂ * Real.cos (4 * ω₃ * γ)) := by
    ext γ
    simp only [zeroStateDemodDisturbance_apply, PiLp.smul_apply, demodulationVector_apply_one,
      linearizedSignalField_apply, PiLp.zero_apply, smul_eq_mul]
    have h24 := two_cos_mul_cos_eq (2 * ω₃ * γ) (4 * ω₃ * γ)
    have h22 := Real.cos_two_mul (2 * ω₃ * γ)
    have ha1 : 2 * ω₃ * γ + 4 * ω₃ * γ = 6 * ω₃ * γ := by ring
    have hs1 : 2 * ω₃ * γ - 4 * ω₃ * γ = -(2 * ω₃ * γ) := by ring
    have ha2 : 2 * (2 * ω₃ * γ) = 4 * ω₃ * γ := by ring
    rw [ha1, hs1, Real.cos_neg] at h24
    rw [ha2] at h22
    have h4eq : 2 * (2 * ω₃) * γ = 4 * ω₃ * γ := by ring
    rw [h4eq]
    have hcos6 : Real.cos (6 * ω₃ * γ) =
        2 * Real.cos (2 * ω₃ * γ) * Real.cos (4 * ω₃ * γ) - Real.cos (2 * ω₃ * γ) := by
      linarith [h24]
    rw [hcos6, h22]
    dsimp [c₀, c₄, c₂]
    ring
  have hc2 : IntervalIntegrable (fun γ ↦ Real.cos (2 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun γ ↦ Real.cos (4 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc6 : IntervalIntegrable (fun γ ↦ Real.cos (6 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsin2 : Real.sin (2 * (2 * Real.pi)) = 0 := by simpa using sin_nat_two_pi 2
  have hsin4 : Real.sin (4 * (2 * Real.pi)) = 0 := by simpa using sin_nat_two_pi 4
  have hsin6 : Real.sin (6 * (2 * Real.pi)) = 0 := by simpa using sin_nat_two_pi 6
  rw [hid,
    intervalIntegral.integral_add
      ((intervalIntegrable_const.add (hc2.const_mul _)).add (hc6.const_mul _) |>.add
        (hc2.const_mul _)) (hc4.const_mul _),
    intervalIntegral.integral_add
      ((intervalIntegrable_const.add (hc2.const_mul _)).add (hc6.const_mul _)) (hc2.const_mul _),
    intervalIntegral.integral_add
      (intervalIntegrable_const.add (hc2.const_mul _)) (hc6.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hc2.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_period_zero (by norm_num) hω₃ hsin2,
    integral_cos_mul_period_zero (by norm_num) hω₃ hsin6,
    integral_cos_mul_period_zero (by norm_num) hω₃ hsin4]
  dsimp [c₂]
  field_simp [ha₂, hT]
  ring

/-- Third component of the period average of `Δ̂(γ)` vanishes over `T = 2π / ω₃`. -/
theorem periodAverage_zeroStateDemodDisturbance_two (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ : ℝ)
    (hω₁ : ω₁ = 2 * ω₃) (hω₂ : ω₂ = 2 * ω₃) (hω₃ : 0 < ω₃) :
    (1 / (2 * Real.pi / ω₃)) *
        ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃),
          zeroStateDemodDisturbance QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ γ 2 = 0 := by
  subst hω₁ hω₂
  set c₀ := QStar - a₁ ^ 2 / 16 - a₂ ^ 2 / 16 - a₃ ^ 2 / 16
  set c₄ := a₁ ^ 2 / 16 - a₂ ^ 2 / 16
  set c₂ := a₃ ^ 2 / 16
  have hid : (fun γ ↦ zeroStateDemodDisturbance QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ γ 2) =
      (fun γ ↦ -(4 / a₃) * c₀ * Real.sin (1 * ω₃ * γ) -
        (2 / a₃) * c₄ * Real.sin (5 * ω₃ * γ) + (2 / a₃) * c₄ * Real.sin (3 * ω₃ * γ) -
        (2 / a₃) * c₂ * Real.sin (3 * ω₃ * γ) + (2 / a₃) * c₂ * Real.sin (1 * ω₃ * γ)) := by
    ext γ
    simp only [zeroStateDemodDisturbance_apply, PiLp.smul_apply, demodulationVector_apply_two,
      linearizedSignalField_apply, PiLp.zero_apply, smul_eq_mul]
    have h14 := two_sin_mul_cos_eq (ω₃ * γ) (4 * ω₃ * γ)
    have h12 := two_sin_mul_cos_eq (ω₃ * γ) (2 * ω₃ * γ)
    have ha1 : ω₃ * γ + 4 * ω₃ * γ = 5 * ω₃ * γ := by ring
    have hs1 : ω₃ * γ - 4 * ω₃ * γ = -(3 * ω₃ * γ) := by ring
    have ha2 : ω₃ * γ + 2 * ω₃ * γ = 3 * ω₃ * γ := by ring
    have hs2 : ω₃ * γ - 2 * ω₃ * γ = -(1 * ω₃ * γ) := by ring
    have h1eq : ω₃ * γ = 1 * ω₃ * γ := by ring
    rw [ha1, hs1, Real.sin_neg] at h14
    rw [ha2, hs2, Real.sin_neg] at h12
    have h4eq : 2 * (2 * ω₃) * γ = 4 * ω₃ * γ := by ring
    rw [h4eq]
    have hsin5 : Real.sin (5 * ω₃ * γ) =
        2 * Real.sin (ω₃ * γ) * Real.cos (4 * ω₃ * γ) + Real.sin (3 * ω₃ * γ) := by
      linarith [h14]
    have hsin3 : Real.sin (3 * ω₃ * γ) =
        2 * Real.sin (ω₃ * γ) * Real.cos (2 * ω₃ * γ) + Real.sin (1 * ω₃ * γ) := by
      linarith [h12]
    rw [hsin5, hsin3, ← h1eq]
    dsimp [c₀, c₄, c₂]
    ring
  have hs1 : IntervalIntegrable (fun γ ↦ Real.sin (1 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hs3 : IntervalIntegrable (fun γ ↦ Real.sin (3 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hs5 : IntervalIntegrable (fun γ ↦ Real.sin (5 * ω₃ * γ)) volume 0 (2 * Real.pi / ω₃) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hcos1 : Real.cos (1 * (2 * Real.pi)) = 1 := by simp
  have hcos3 : Real.cos (3 * (2 * Real.pi)) = 1 := by simpa using cos_nat_two_pi 3
  have hcos5 : Real.cos (5 * (2 * Real.pi)) = 1 := by simpa using cos_nat_two_pi 5
  rw [hid,
    intervalIntegral.integral_add
      (((hs1.const_mul _).sub (hs5.const_mul _) |>.add (hs3.const_mul _)).sub (hs3.const_mul _))
      (hs1.const_mul _),
    intervalIntegral.integral_sub
      ((hs1.const_mul _).sub (hs5.const_mul _) |>.add (hs3.const_mul _)) (hs3.const_mul _),
    intervalIntegral.integral_add ((hs1.const_mul _).sub (hs5.const_mul _)) (hs3.const_mul _),
    intervalIntegral.integral_sub (hs1.const_mul _) (hs5.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sin_mul_period_zero (by norm_num) hω₃ hcos1,
    integral_sin_mul_period_zero (by norm_num) hω₃ hcos5,
    integral_sin_mul_period_zero (by norm_num) hω₃ hcos3]
  ring

/-- Counterexample showing `eq:Deltaav_event` (`L672`, `(1 / T) ∫_0^T Δ̂(γ) dγ = 0`) fails for
`a₁ = a₂ = a₃ = 1`, `ω₃ = 1`, `ω₁ = ω₂ = 2`, `QStar = 0`, where the second component averages
to `1 / 8 ≠ 0`. -/
theorem erratum_zeroStateDemodDisturbance_average_nonzero :
    (1 / (2 * Real.pi / 1)) *
        ∫ γ in (0 : ℝ)..(2 * Real.pi / 1),
          zeroStateDemodDisturbance 0 1 1 1 2 2 1 γ 1 ≠ 0 := by
  rw [periodAverage_zeroStateDemodDisturbance_one 0 1 1 1 2 2 1 one_ne_zero (by norm_num)
    (by norm_num) zero_lt_one]
  norm_num

/-- Zero-mean `T`-periodic plant perturbation predicate (`L281`, `T = 2π / ω₃`): `0 < ω₃`, and
`ΔA`, `ΔB`, and `ΔOsc` are `(2π / ω₃)`-periodic, interval-integrable on `[0, 2π / ω₃]`, and
have zero entrywise integral over `[0, 2π / ω₃]`. -/
@[expose] def IsZeroMeanPeriodicPerturbation (ω₃ : ℝ)
    (ΔA : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΔB : ℝ → Matrix (Fin 3) (Fin 2) ℝ)
    (ΔOsc : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < ω₃ ∧
  (∀ s : ℝ, ΔA (s + 2 * Real.pi / ω₃) = ΔA s ∧
    ΔB (s + 2 * Real.pi / ω₃) = ΔB s ∧
    ΔOsc (s + 2 * Real.pi / ω₃) = ΔOsc s) ∧
  (∀ i j : Fin 3,
    IntervalIntegrable (fun γ ↦ ΔA γ i j) volume 0 (2 * Real.pi / ω₃) ∧
    ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), ΔA γ i j = 0) ∧
  (∀ (i : Fin 3) (j : Fin 2),
    IntervalIntegrable (fun γ ↦ ΔB γ i j) volume 0 (2 * Real.pi / ω₃) ∧
    ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), ΔB γ i j = 0) ∧
  (∀ i : Fin 3,
    IntervalIntegrable (fun γ ↦ ΔOsc γ i) volume 0 (2 * Real.pi / ω₃) ∧
    ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), ΔOsc γ i = 0)

lemma isZeroMeanPeriodicPerturbation_def (ω₃ : ℝ)
    (ΔA : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΔB : ℝ → Matrix (Fin 3) (Fin 2) ℝ)
    (ΔOsc : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsZeroMeanPeriodicPerturbation ω₃ ΔA ΔB ΔOsc =
      (0 < ω₃ ∧
      (∀ s : ℝ, ΔA (s + 2 * Real.pi / ω₃) = ΔA s ∧
        ΔB (s + 2 * Real.pi / ω₃) = ΔB s ∧
        ΔOsc (s + 2 * Real.pi / ω₃) = ΔOsc s) ∧
      (∀ i j : Fin 3,
        IntervalIntegrable (fun γ ↦ ΔA γ i j) volume 0 (2 * Real.pi / ω₃) ∧
        ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), ΔA γ i j = 0) ∧
      (∀ (i : Fin 3) (j : Fin 2),
        IntervalIntegrable (fun γ ↦ ΔB γ i j) volume 0 (2 * Real.pi / ω₃) ∧
        ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), ΔB γ i j = 0) ∧
      (∀ i : Fin 3,
        IntervalIntegrable (fun γ ↦ ΔOsc γ i) volume 0 (2 * Real.pi / ω₃) ∧
        ∫ γ in (0 : ℝ)..(2 * Real.pi / ω₃), ΔOsc γ i = 0)) := rfl

/-- The constant-plant perturbation `(0, 0, 0)` satisfies `IsZeroMeanPeriodicPerturbation`
whenever `0 < ω₃`. -/
theorem isZeroMeanPeriodicPerturbation_zero (ω₃ : ℝ) (hω₃ : 0 < ω₃) :
    IsZeroMeanPeriodicPerturbation ω₃ 0 0 0 := by
  refine ⟨hω₃, fun _ ↦ ⟨rfl, rfl, rfl⟩,
    fun _ _ ↦ ⟨intervalIntegrable_const, ?_⟩,
    fun _ _ ↦ ⟨intervalIntegrable_const, ?_⟩,
    fun _ ↦ ⟨intervalIntegrable_const, ?_⟩⟩ <;>
    simp

/-! ### 4. Uniform Euclidean Bounds on `S(t)` and `Δ̄` -/

/-- Uniform Euclidean norm bound `‖S(t)‖ ≤ (1 / 2) √(a₁² + a₂² + a₃²)` (`eq:S_v2`). -/
theorem norm_ditherVector_le (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    ‖ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t‖ ≤ (1 / 2 : ℝ) * Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
  have hsq : ‖ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t‖ ^ 2 ≤
      ((1 / 2 : ℝ) * Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [ditherVector_apply_zero, ditherVector_apply_one, ditherVector_apply_two,
      Real.norm_eq_abs, sq_abs]
    have hs1 : Real.sin (ω₁ * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hc2 : Real.cos (ω₂ * t) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hs3 : Real.sin (ω₃ * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hsum_nn : 0 ≤ a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := by positivity
    rw [mul_pow (1 / 2 : ℝ), Real.sq_sqrt hsum_nn]
    nlinarith [sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Simplified bound `‖S(t)‖ ≤ (3 / 2) a₃` when `0 ≤ a₁, a₂ ≤ a₃` (`eq:normQ_thm`, `L746`). -/
theorem norm_ditherVector_le_three_halves {a₁ a₂ a₃ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ a₃) (ha₂0 : 0 ≤ a₂) (ha₂ : a₂ ≤ a₃) (ha₃ : 0 ≤ a₃)
    (ω₁ ω₂ ω₃ t : ℝ) :
    ‖ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t‖ ≤ (3 / 2 : ℝ) * a₃ := by
  have h1 : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ (3 * a₃) ^ 2 := by nlinarith
  calc ‖ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t‖
      ≤ (1 / 2 : ℝ) * Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) :=
        norm_ditherVector_le a₁ a₂ a₃ ω₁ ω₂ ω₃ t
    _ ≤ (1 / 2 : ℝ) * Real.sqrt ((3 * a₃) ^ 2) := by gcongr
    _ = (3 / 2 : ℝ) * a₃ := by rw [Real.sqrt_sq (by positivity)]; ring

/-- Euclidean norm bound `‖Δ̄‖ ≤ a₁ ω₃ |J₂(a₃)|` (`eq:barDelta_v2`). -/
theorem norm_avgDisturbance_le {a₁ ω₃ : ℝ} (ha₁ : 0 ≤ a₁) (hω₃ : 0 ≤ ω₃) (a₃ thetaStar : ℝ) :
    ‖avgDisturbance a₁ a₃ ω₃ thetaStar‖ ≤ a₁ * ω₃ * |Real.besselJ 2 a₃| := by
  have hsq : ‖avgDisturbance a₁ a₃ ω₃ thetaStar‖ ^ 2 ≤ (a₁ * ω₃ * |Real.besselJ 2 a₃|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [avgDisturbance_apply_zero, avgDisturbance_apply_one, avgDisturbance_apply_two,
      Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    have hcos : Real.cos (2 * thetaStar - Real.pi / 4) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hsqrt : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcalc :
        ((Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
            Real.besselJ 2 a₃) ^ 2 +
          (-((Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
            Real.besselJ 2 a₃)) ^ 2 =
        (a₁ * ω₃ * Real.besselJ 2 a₃) ^ 2 * Real.cos (2 * thetaStar - Real.pi / 4) ^ 2 := by
      calc _ = 2 * (Real.sqrt 2 / 2) ^ 2 *
            (a₁ * ω₃ * Real.besselJ 2 a₃) ^ 2 *
            Real.cos (2 * thetaStar - Real.pi / 4) ^ 2 := by ring
        _ = (a₁ * ω₃ * Real.besselJ 2 a₃) ^ 2 * Real.cos (2 * thetaStar - Real.pi / 4) ^ 2 := by
          rw [hsqrt]; ring
    rw [hcalc]
    have hsq_nn : 0 ≤ a₁ ^ 2 * ω₃ ^ 2 * Real.besselJ 2 a₃ ^ 2 := by positivity
    have hprod : (a₁ * ω₃ * |Real.besselJ 2 a₃|) ^ 2 = a₁ ^ 2 * ω₃ ^ 2 * Real.besselJ 2 a₃ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    have hprod2 : (a₁ * ω₃ * Real.besselJ 2 a₃) ^ 2 = a₁ ^ 2 * ω₃ ^ 2 * Real.besselJ 2 a₃ ^ 2 := by
      ring
    rw [hprod, hprod2]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-! ### 5. Global `O(1 / ω₃)` Averaging Proximity -/

/-- Infinite-horizon `O(1 / ω₃)` averaging proximity (`eq:plotnikov`): if on every block
`[n * T₀, (n + 1) * T₀]` (`T₀ > 0`) of physical time the discrepancy between `q̃` and the
re-initialized averaged trajectory grows by at most `C₀ / ω₃` while the averaged flow contracts by
a factor `ρ ∈ [0, 1)`, then `‖q̃(t) - q̃_av(ω₃ t)‖ ≤ (2 * C₀ / (1 - ρ)) / ω₃` for all `t ≥ 0`. -/
theorem averaging_proximity_global {E : Type*} [NormedAddCommGroup E]
    {qTilde : ℝ → E} {qAv : ℝ → E} {qAvBlock : ℕ → ℝ → E}
    {T₀ ω₃ C₀ ρ : ℝ} (hT₀ : 0 < T₀) (hω₃ : 0 < ω₃) (hC₀ : 0 ≤ C₀)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hinit : qTilde 0 = qAv 0)
    (hblock_avg : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * T₀) ((n + 1 : ℝ) * T₀),
      ‖qTilde t - qAvBlock n t‖ ≤ C₀ / ω₃)
    (hblock_contract : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * T₀) ((n + 1 : ℝ) * T₀),
      ‖qAvBlock n t - qAv (ω₃ * t)‖ ≤
        (if t = (n + 1 : ℝ) * T₀ then ρ else 1) * ‖qTilde (n * T₀) - qAv (ω₃ * (n * T₀))‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖qTilde t - qAv (ω₃ * t)‖ ≤ (2 * C₀ / (1 - ρ)) / ω₃ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgrid : ∀ n : ℕ, ‖qTilde (n * T₀) - qAv (ω₃ * (n * T₀))‖ ≤ (C₀ / (1 - ρ)) / ω₃ := by
    intro n
    induction n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, mul_zero, hinit, sub_self, norm_zero]
        positivity
    | succ k ih =>
        have hmem : ((k + 1 : ℕ) : ℝ) * T₀ ∈ Icc ((k : ℝ) * T₀) ((k + 1 : ℝ) * T₀) := by
          push_cast; constructor <;> linarith
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (qTilde (((k + 1 : ℕ) : ℝ) * T₀)) (qAvBlock k (((k + 1 : ℕ) : ℝ) * T₀))
          (qAv (ω₃ * (((k + 1 : ℕ) : ℝ) * T₀)))
        have h1 := hblock_avg k (((k + 1 : ℕ) : ℝ) * T₀) hmem
        have h2 := hblock_contract k (((k + 1 : ℕ) : ℝ) * T₀) hmem
        have heq : (((k + 1 : ℕ) : ℝ) * T₀) = (k + 1 : ℝ) * T₀ := by push_cast; ring
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h] at h2
        have hstep : ‖qTilde (((k + 1 : ℕ) : ℝ) * T₀) - qAv (ω₃ * (((k + 1 : ℕ) : ℝ) * T₀))‖ ≤
            C₀ / ω₃ + ρ * ((C₀ / (1 - ρ)) / ω₃) := by
          nlinarith
        have hid : C₀ / ω₃ + ρ * ((C₀ / (1 - ρ)) / ω₃) = (C₀ / (1 - ρ)) / ω₃ := by
          field_simp [hω₃.ne', h1ρ.ne']; ring
        linarith
  let n : ℕ := ⌊t / T₀⌋₊
  have hn_le : (n : ℝ) * T₀ ≤ t := (le_div_iff₀ hT₀).mp (Nat.floor_le (div_nonneg ht hT₀.le))
  have ht_lt : t < (n + 1 : ℝ) * T₀ := (div_lt_iff₀ hT₀).mp (Nat.lt_floor_add_one (t / T₀))
  have hmem : t ∈ Icc ((n : ℝ) * T₀) ((n + 1 : ℝ) * T₀) := ⟨hn_le, ht_lt.le⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub (qTilde t) (qAvBlock n t) (qAv (ω₃ * t))
  have h1 := hblock_avg n t hmem
  have h2 := hblock_contract n t hmem
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_lt.ne] at h2
  have h3 := hgrid n
  have hle_sum : C₀ / ω₃ + 1 * ((C₀ / (1 - ρ)) / ω₃) ≤ (2 * C₀ / (1 - ρ)) / ω₃ := by
    have h1' : C₀ / ω₃ + 1 * ((C₀ / (1 - ρ)) / ω₃) = (C₀ * (2 - ρ) / (1 - ρ)) / ω₃ := by
      field_simp [hω₃.ne', h1ρ.ne']; ring
    rw [h1', div_le_div_iff_of_pos_right hω₃, div_le_div_iff_of_pos_right h1ρ]
    nlinarith
  linarith

end

end Papers.arxiv_2504_07797
