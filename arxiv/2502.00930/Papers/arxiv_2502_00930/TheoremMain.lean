/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, Paulo Tabuada, "Event-Triggered Newton-Based Extremum Seeking
   Control", arXiv:2502.00930, https://arxiv.org/abs/2502.00930v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00930.AveragingBridge
public import Papers.arxiv_2502_00930.ZenoAvoidance

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Practical Exponential Stability of Newton-Based Extremum Seeking

Proves the main closed-loop stability results of
`arXiv:2502.00930v1` under standard Lean axioms by combining the 2D Carathéodory periodic
averaging bridge (`AveragingBridge`), window-reset infinite-horizon periodic averaging
(`ODE.BanachPeriodicAveraging.norm_sub_equilibrium_le_of_periodicAveraging`), guarded `limsup`
demodulation asymptotics (`ODE.HasGuardedLimsupAbsLe`), and Zeno-free event-triggered
dwell-time and practical-deadband bounds (`EventTriggeredControl`, `ZenoAvoidance`).

## Main declarations

- `Papers.arxiv_2502_00930.theorem1DecayRate`, `theorem1WindowConst`,
  `theorem1ErrorWindowConst`, `theorem1WindowResidual`, `samplingBallErrorBound`,
  `practicalSamplingBallErrorBound`, `abs_theta_sub_thetaStar_le`, `abs_plantOutput_sub_qStar_le`:
  `ω`-independent exponential decay rate, window averaging constants, closed-ball sampling-error
  bounds, and dithered input/output conversion bounds.
- `Papers.arxiv_2502_00930.continuousNewtonES_ball_invariant_on_Icc`,
  `theorem1_continuousNewtonES`, `theorem1_continuousNewtonES_asymptotic_order`: finite-horizon
  ball invariance, infinite-horizon practical exponential stability, and guarded `limsup`
  asymptotic order for continuous-time Newton-ES (`e ≡ 0`, arbitrary `Q^* ∈ ℝ`).
- `Papers.arxiv_2502_00930.theorem1_averaged_setNewtonES`,
  `IsPracticalClosedLoopSETNewtonESSol.intervalIntegrable_samplingError`,
  `practicalClosedLoop_ball_invariant_on_Icc`, `theorem1_setNewtonES_practicalClosedLoop`,
  `theorem1_setNewtonES_practicalClosedLoop_asymptotic_order`: global exponential stability and
  exact minimum dwell time `tauDwellExact` for the averaged `SET-NewtonES` system, plus
  unconditional Zeno exclusion, infinite-horizon practical exponential stability, and guarded
  `limsup` asymptotic order for the unaveraged sampled-data `SET-NewtonES` closed-loop system
  (constructive parameter and full trajectory witnesses plus statement-discrepancy counterexamples
  are proved in `ClosedLoopTrajectories.lean`).

## Source correspondence

- Compiled source: `alcos2025.tex` (`arXiv:2502.00930v1`),
  Section 5, Theorem `\label{thm:NETESC_1_siso}`
  (`(eq:normTheta_thm1_siso)`–`(eq:normGamma_thm1_siso)`, lines 467–479) and Appendix
  `\label{goldenglobe}` Part A (`(eq:hatG_6_siso)`–`(tildeY_event_4_siso)`, lines 777–811):
  - Averaged closed-loop stability & Zeno exclusion: `theorem1_averaged_setNewtonES`.
  - Continuous-time & sampled-data closed-loop stability `(eq:normTheta_thm1_siso)`–
    `(eq:normGamma_thm1_siso)`: `theorem1_continuousNewtonES`,
    `theorem1_continuousNewtonES_asymptotic_order`, `theorem1_setNewtonES_practicalClosedLoop`,
    `theorem1_setNewtonES_practicalClosedLoop_asymptotic_order`.
  - Input/output inequalities `(eq:theta_3_event_siso)`–`(tildeY_event_4_siso)`:
    `abs_theta_sub_thetaStar_le`, `abs_plantOutput_sub_qStar_le`.

## Formalization Notes

- In `(eq:normY_thm1_siso)` (`alcos2025.tex` line 474) and `(tildeY_event_4_siso)` (line 808),
  squaring `|θ(t) - θ^*| ≤ exp(-r * t) * |θ(0) - θ^*| + a * |sin(ω * t)| + O(1 / ω)` omits the
  `O(a)` cross-term `|H^*| * a * exp(-r * t) * |θ(0) - θ^*| * |sin(ω * t)|`; applying
  `(A + B)^2 ≤ 2 * A^2 + 2 * B^2` cancels `/ 2` in `|H^*| / 2` to yield the valid prefactor-`2`
  bound (`abs_plantOutput_sub_qStar_le`).
- In the unaveraged sampled-data loop, `Ĝ(t) = a * sin(ω * t) * y(t)` vanishes at `t = n * π / ω`
  while having `O(a)` oscillation amplitude even at `θtilde = 0`; adding a positive practical
  trigger deadband `ν > 0` (`IsPracticalClosedLoopSETNewtonESSol`) unconditionally excludes Zeno
  accumulation while small `(σ / β, ν / β)` guarantees infinite-horizon practical exponential
  stability (`theorem1_setNewtonES_practicalClosedLoop`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Real Topology intervalIntegral

namespace Papers.arxiv_2502_00930

/-! ### 1. Decay Rate, Window Constants, and Input/Output Conversion Bounds -/

/-- Frequency-independent coupled exponential decay rate
`min ((1 - δ) * a^2 * K / 2) ((1 - δ) * ω_r)` of the 2D nonlinear averaged comparison flow on a
Riccati ball `|H^* * γ - 1| ≤ δ < 1`. -/
noncomputable def theorem1DecayRate (d : DitherSignal) (c : NewtonController) (δ : ℝ) : ℝ :=
  min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR)

/-- Definitional equation for `theorem1DecayRate`. -/
theorem theorem1DecayRate_def :
    theorem1DecayRate = fun (d : DitherSignal) (c : NewtonController) (δ : ℝ) ↦
      min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR) := by rfl

/-- Pointwise evaluation formula for `theorem1DecayRate`. -/
@[simp, grind =]
theorem theorem1DecayRate_apply (d : DitherSignal) (c : NewtonController) (δ : ℝ) :
    theorem1DecayRate d c δ = min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR) := by
  rfl

/-- Strict positivity of `theorem1DecayRate d c δ` whenever `δ < 1`. -/
theorem theorem1DecayRate_pos (d : DitherSignal) (c : NewtonController) {δ : ℝ} (hδ1 : δ < 1) :
    0 < theorem1DecayRate d c δ := by
  rw [theorem1DecayRate_apply]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have ha := d.amp_pos; have hK := c.gain_pos; have hωr := c.omegaR_pos
  exact lt_min (by positivity) (by positivity)

/-- Frequency independence of `theorem1DecayRate`: depends on `d` only via `d.amp`. -/
theorem theorem1DecayRate_indep_omega {d₁ d₂ : DitherSignal} (ha : d₁.amp = d₂.amp)
    (c : NewtonController) (δ : ℝ) :
    theorem1DecayRate d₁ c δ = theorem1DecayRate d₂ c δ := by
  simp only [theorem1DecayRate_apply, ha]

/-- Frequency-independent window periodic-averaging constant on a half-life window
`L = log 2 / lam` for unperturbed (`e ≡ 0`) continuous-time Newton extremum seeking. -/
noncomputable def theorem1WindowConst (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R δ : ℝ) : ℝ :=
  let lam := theorem1DecayRate d c δ
  let L := Real.log 2 / lam
  let L_Z := reducedLipZ m d c R
  let M_F := reducedBound m d c R
  (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * M_F * (2 * Real.pi)) * Real.exp (L_Z * L)

/-- Definitional equation for `theorem1WindowConst`. -/
theorem theorem1WindowConst_def :
    theorem1WindowConst =
      fun (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) (R δ : ℝ) ↦
        let lam := theorem1DecayRate d c δ
        let L := Real.log 2 / lam
        let L_Z := reducedLipZ m d c R
        let M_F := reducedBound m d c R
        (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * M_F * (2 * Real.pi)) *
          Real.exp (L_Z * L) := by rfl

/-- Pointwise evaluation formula for `theorem1WindowConst`. -/
@[simp, grind =]
theorem theorem1WindowConst_apply (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R δ : ℝ) :
    theorem1WindowConst m d c R δ =
      let lam := theorem1DecayRate d c δ
      let L := Real.log 2 / lam
      let L_Z := reducedLipZ m d c R
      let M_F := reducedBound m d c R
      (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * M_F * (2 * Real.pi)) * Real.exp (L_Z * L) := by
  rfl

/-- Nonnegativity of `theorem1WindowConst m d c R δ` for `δ < 1`. -/
theorem theorem1WindowConst_nonneg (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R : ℝ) {δ : ℝ} (hδ1 : δ < 1) :
    0 ≤ theorem1WindowConst m d c R δ := by
  rw [theorem1WindowConst_apply]
  have hlam := theorem1DecayRate_pos d c hδ1
  have hL : 0 < Real.log 2 / theorem1DecayRate d c δ :=
    div_pos (Real.log_pos (by norm_num)) hlam
  have hLZ := reducedLipZ_nonneg m d c R
  have hMF := reducedBound_nonneg m d c R
  positivity

/-- Frequency independence of `theorem1WindowConst`: depends on `d` only via `d.amp`. -/
theorem theorem1WindowConst_indep_omega (m : ExtremumMap) {d₁ d₂ : DitherSignal}
    (ha : d₁.amp = d₂.amp) (c : NewtonController) (R δ : ℝ) :
    theorem1WindowConst m d₁ c R δ = theorem1WindowConst m d₂ c R δ := by
  simp only [theorem1WindowConst_apply, theorem1DecayRate_indep_omega ha,
    reducedLipZ_indep_omega m ha, reducedBound_indep_omega m ha]

/-- Frequency-independent window periodic-averaging constant on a half-life window
`L = log 2 / lam` when the sampling error satisfies `|e| ≤ M_e`. -/
noncomputable def theorem1ErrorWindowConst (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R δ M_e : ℝ) : ℝ :=
  let lam := theorem1DecayRate d c δ
  let L := Real.log 2 / lam
  let L_Z := reducedLipZ m d c R
  let M_F := reducedBound m d c R + c.gain * M_e
  (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * M_F * (2 * Real.pi)) * Real.exp (L_Z * L)

/-- Definitional equation for `theorem1ErrorWindowConst`. -/
theorem theorem1ErrorWindowConst_def :
    theorem1ErrorWindowConst =
      fun (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) (R δ M_e : ℝ) ↦
        let lam := theorem1DecayRate d c δ
        let L := Real.log 2 / lam
        let L_Z := reducedLipZ m d c R
        let M_F := reducedBound m d c R + c.gain * M_e
        (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * M_F * (2 * Real.pi)) *
          Real.exp (L_Z * L) := by rfl

/-- Pointwise evaluation formula for `theorem1ErrorWindowConst`. -/
@[simp, grind =]
theorem theorem1ErrorWindowConst_apply (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R δ M_e : ℝ) :
    theorem1ErrorWindowConst m d c R δ M_e =
      let lam := theorem1DecayRate d c δ
      let L := Real.log 2 / lam
      let L_Z := reducedLipZ m d c R
      let M_F := reducedBound m d c R + c.gain * M_e
      (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * M_F * (2 * Real.pi)) * Real.exp (L_Z * L) := by
  rfl

/-- At `M_e = 0`, `theorem1ErrorWindowConst` reduces to `theorem1WindowConst`. -/
theorem theorem1ErrorWindowConst_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R δ : ℝ) :
    theorem1ErrorWindowConst m d c R δ 0 = theorem1WindowConst m d c R δ := by
  simp [theorem1ErrorWindowConst_apply, theorem1WindowConst_apply]

/-- Nonnegativity of `theorem1ErrorWindowConst m d c R δ M_e` for `δ < 1` and `0 ≤ M_e`. -/
theorem theorem1ErrorWindowConst_nonneg (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R : ℝ) {δ M_e : ℝ} (hδ1 : δ < 1) (hMe : 0 ≤ M_e) :
    0 ≤ theorem1ErrorWindowConst m d c R δ M_e := by
  rw [theorem1ErrorWindowConst_apply]
  have hlam := theorem1DecayRate_pos d c hδ1
  have hL : 0 < Real.log 2 / theorem1DecayRate d c δ :=
    div_pos (Real.log_pos (by norm_num)) hlam
  have hLZ := reducedLipZ_nonneg m d c R
  have hMF : 0 ≤ reducedBound m d c R + c.gain * M_e :=
    add_nonneg (reducedBound_nonneg m d c R) (mul_nonneg c.gain_pos.le hMe)
  positivity

/-- Frequency independence of `theorem1ErrorWindowConst`: depends on `d` only via `d.amp`. -/
theorem theorem1ErrorWindowConst_indep_omega (m : ExtremumMap) {d₁ d₂ : DitherSignal}
    (ha : d₁.amp = d₂.amp) (c : NewtonController) (R δ M_e : ℝ) :
    theorem1ErrorWindowConst m d₁ c R δ M_e = theorem1ErrorWindowConst m d₂ c R δ M_e := by
  simp only [theorem1ErrorWindowConst_apply, theorem1DecayRate_indep_omega ha,
    reducedLipZ_indep_omega m ha, reducedBound_indep_omega m ha]

/-- Combined half-life window averaging and actuation-error tracking residual
`K * η_e * exp (L_Z * L) + C_win_e / ω` (`L = log 2 / lam`). -/
noncomputable def theorem1WindowResidual (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R δ M_e η_e : ℝ) : ℝ :=
  let L := Real.log 2 / theorem1DecayRate d c δ
  c.gain * η_e * Real.exp (reducedLipZ m d c R * L) +
    theorem1ErrorWindowConst m d c R δ M_e / d.omega

/-- Definitional equation for `theorem1WindowResidual`. -/
theorem theorem1WindowResidual_def :
    theorem1WindowResidual =
      fun (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) (R δ M_e η_e : ℝ) ↦
        let L := Real.log 2 / theorem1DecayRate d c δ
        c.gain * η_e * Real.exp (reducedLipZ m d c R * L) +
          theorem1ErrorWindowConst m d c R δ M_e / d.omega := by rfl

/-- Pointwise evaluation formula for `theorem1WindowResidual`. -/
@[simp, grind =]
theorem theorem1WindowResidual_apply (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R δ M_e η_e : ℝ) :
    theorem1WindowResidual m d c R δ M_e η_e =
      let L := Real.log 2 / theorem1DecayRate d c δ
      c.gain * η_e * Real.exp (reducedLipZ m d c R * L) +
        theorem1ErrorWindowConst m d c R δ M_e / d.omega := by rfl

/-- At `M_e = 0` and `η_e = 0`, `theorem1WindowResidual` reduces to
`theorem1WindowConst m d c R δ / d.omega`. -/
theorem theorem1WindowResidual_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R δ : ℝ) :
    theorem1WindowResidual m d c R δ 0 0 = theorem1WindowConst m d c R δ / d.omega := by
  simp [theorem1WindowResidual_apply]

/-- Nonnegativity of `theorem1WindowResidual` when `δ < 1`, `0 ≤ M_e`, and `0 ≤ η_e`. -/
theorem theorem1WindowResidual_nonneg (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R : ℝ) {δ M_e η_e : ℝ} (hδ1 : δ < 1) (hMe : 0 ≤ M_e)
    (hη : 0 ≤ η_e) :
    0 ≤ theorem1WindowResidual m d c R δ M_e η_e := by
  rw [theorem1WindowResidual_apply]
  exact add_nonneg (mul_nonneg (mul_nonneg c.gain_pos.le hη) (Real.exp_pos _).le)
    (div_nonneg (theorem1ErrorWindowConst_nonneg m d c R hδ1 hMe) d.omega_pos.le)

/-- Frequency-independent closed-loop sampling-error bound `(σ / β) * a * (|Q^*| + (|H^*| / 2) *
(max R 0 + a)^2)` induced by the static event-triggering rule on `closedBall (0, 1 / H^*) R`. -/
noncomputable def samplingBallErrorBound (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R : ℝ) : ℝ :=
  (c.sigma / c.beta) * (d.amp * (|m.qStar| + (|m.hStar| / 2) * (max R 0 + d.amp) ^ 2))

/-- Definitional equation for `samplingBallErrorBound`. -/
theorem samplingBallErrorBound_def :
    samplingBallErrorBound =
      fun (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) (R : ℝ) ↦
        (c.sigma / c.beta) * (d.amp * (|m.qStar| + (|m.hStar| / 2) * (max R 0 + d.amp) ^ 2)) := by
  rfl

/-- Pointwise evaluation formula for `samplingBallErrorBound`. -/
@[simp, grind =]
theorem samplingBallErrorBound_apply (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R : ℝ) :
    samplingBallErrorBound m d c R =
      (c.sigma / c.beta) * (d.amp * (|m.qStar| + (|m.hStar| / 2) * (max R 0 + d.amp) ^ 2)) := by
  rfl

/-- Nonnegativity of `samplingBallErrorBound m d c R`. -/
theorem samplingBallErrorBound_nonneg (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R : ℝ) :
    0 ≤ samplingBallErrorBound m d c R := by
  rw [samplingBallErrorBound_apply]
  have hσ := c.sigma_pos.le; have hβ := c.beta_pos.le; have ha := d.amp_pos.le
  positivity

/-- Frequency independence of `samplingBallErrorBound`: depends on `d` only via `d.amp`. -/
theorem samplingBallErrorBound_indep_omega (m : ExtremumMap) {d₁ d₂ : DitherSignal}
    (ha : d₁.amp = d₂.amp) (c : NewtonController) (R : ℝ) :
    samplingBallErrorBound m d₁ c R = samplingBallErrorBound m d₂ c R := by
  simp only [samplingBallErrorBound_apply, ha]

/-- Frequency-independent closed-loop sampling-error bound `samplingBallErrorBound m d c R +
ν / β` induced by the practical static event trigger `Ξ_ν(Ĝ, e) = σ * |Ĝ| + ν - β * |e|` on
`closedBall (0, 1 / H^*) R`. -/
noncomputable def practicalSamplingBallErrorBound (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (nu R : ℝ) : ℝ :=
  samplingBallErrorBound m d c R + nu / c.beta

/-- Definitional equation for `practicalSamplingBallErrorBound`. -/
theorem practicalSamplingBallErrorBound_def :
    practicalSamplingBallErrorBound =
      fun (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) (nu R : ℝ) ↦
        samplingBallErrorBound m d c R + nu / c.beta := by rfl

/-- Pointwise evaluation formula for `practicalSamplingBallErrorBound`. -/
@[simp, grind =]
theorem practicalSamplingBallErrorBound_apply (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (nu R : ℝ) :
    practicalSamplingBallErrorBound m d c nu R =
      samplingBallErrorBound m d c R + nu / c.beta := by rfl

/-- At `ν = 0`, `practicalSamplingBallErrorBound` reduces to `samplingBallErrorBound`. -/
theorem practicalSamplingBallErrorBound_zero_nu (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (R : ℝ) :
    practicalSamplingBallErrorBound m d c 0 R = samplingBallErrorBound m d c R := by
  simp [practicalSamplingBallErrorBound_apply]

/-- Nonnegativity of `practicalSamplingBallErrorBound` whenever `0 ≤ ν`. -/
theorem practicalSamplingBallErrorBound_nonneg (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) {nu : ℝ} (hν : 0 ≤ nu) (R : ℝ) :
    0 ≤ practicalSamplingBallErrorBound m d c nu R :=
  add_nonneg (samplingBallErrorBound_nonneg m d c R) (div_nonneg hν c.beta_pos.le)

/-- Frequency independence of `practicalSamplingBallErrorBound`: depends on `d` only via `d.amp`.
-/
theorem practicalSamplingBallErrorBound_indep_omega (m : ExtremumMap) {d₁ d₂ : DitherSignal}
    (ha : d₁.amp = d₂.amp) (c : NewtonController) (nu R : ℝ) :
    practicalSamplingBallErrorBound m d₁ c nu R =
      practicalSamplingBallErrorBound m d₂ c nu R := by
  simp only [practicalSamplingBallErrorBound_apply, samplingBallErrorBound_indep_omega m ha]

/-- Dithered plant-input bound: from `|θtilde t| ≤ exp (-r * t) * E₀ + C`, deduce
`|θ(t) - θ^*| ≤ exp (-r * t) * E₀ + (a + C)`. -/
theorem abs_theta_sub_thetaStar_le (m : ExtremumMap) (d : DitherSignal)
    {θtilde : ℝ → ℝ} {r E₀ C t : ℝ}
    (hθ : |θtilde t| ≤ Real.exp (-r * t) * E₀ + C) :
    |inputFromError m d (θtilde t) t - m.thetaStar| ≤
      Real.exp (-r * t) * E₀ + (d.amp + C) := by
  rw [inputFromError_apply, add_sub_cancel_right]
  have hdith : |d.amp * Real.sin (d.omega * t)| ≤ d.amp := by
    rw [abs_mul, abs_of_pos d.amp_pos]
    exact mul_le_of_le_one_right d.amp_pos.le (Real.abs_sin_le_one _)
  linarith [abs_add_le (θtilde t) (d.amp * Real.sin (d.omega * t))]

/-- Quadratic plant-output bound: from `|θ(t) - θ^*| ≤ A + B`, using `(A + B)^2 ≤ 2 * A^2 + 2 * B^2`
cancels `/ 2` in `|H^*| / 2` to give `|y(t) - Q^*| ≤ |H^*| * A^2 + |H^*| * B^2`. -/
theorem abs_plantOutput_sub_qStar_le (m : ExtremumMap) (d : DitherSignal)
    {θtilde : ℝ → ℝ} {A B t : ℝ}
    (hθ : |inputFromError m d (θtilde t) t - m.thetaStar| ≤ A + B) :
    |plantOutput m (inputFromError m d (θtilde t) t) - m.qStar| ≤
      |m.hStar| * A ^ 2 + |m.hStar| * B ^ 2 := by
  rw [plantOutput_apply, add_sub_cancel_left, abs_mul, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
  have hsq : |inputFromError m d (θtilde t) t - m.thetaStar| ^ 2 ≤ (A + B) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have h2ab : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
  calc (|m.hStar| / 2) * |inputFromError m d (θtilde t) t - m.thetaStar| ^ 2
      ≤ (|m.hStar| / 2) * (2 * A ^ 2 + 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_left (hsq.trans h2ab) (div_nonneg (abs_nonneg _) (by norm_num))
    _ = |m.hStar| * A ^ 2 + |m.hStar| * B ^ 2 := by ring

private lemma abs_plantOutput_sub_qStar_le_exp (m : ExtremumMap) (d : DitherSignal)
    {θtilde : ℝ → ℝ} {r E₀ C t : ℝ}
    (hθ : |inputFromError m d (θtilde t) t - m.thetaStar| ≤
      Real.exp (-r * t) * E₀ + (d.amp + C)) :
    |plantOutput m (inputFromError m d (θtilde t) t) - m.qStar| ≤
      |m.hStar| * Real.exp (-2 * r * t) * E₀ ^ 2 + 2 * |m.hStar| * (d.amp ^ 2 + C ^ 2) := by
  have hout := abs_plantOutput_sub_qStar_le m d hθ
  have hexp_sq : (Real.exp (-r * t) * E₀) ^ 2 = Real.exp (-2 * r * t) * E₀ ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hsum_sq : (d.amp + C) ^ 2 ≤ 2 * (d.amp ^ 2 + C ^ 2) := by
    nlinarith [sq_nonneg (d.amp - C)]
  calc |plantOutput m (inputFromError m d (θtilde t) t) - m.qStar|
      ≤ |m.hStar| * (Real.exp (-r * t) * E₀) ^ 2 + |m.hStar| * (d.amp + C) ^ 2 := hout
    _ ≤ |m.hStar| * (Real.exp (-2 * r * t) * E₀ ^ 2) +
          |m.hStar| * (2 * (d.amp ^ 2 + C ^ 2)) := by
        rw [hexp_sq]; gcongr
    _ = |m.hStar| * Real.exp (-2 * r * t) * E₀ ^ 2 + 2 * |m.hStar| * (d.amp ^ 2 + C ^ 2) := by
        ring

/-! ### 2. Master Window-Reset Averaging Engine and Continuous-Time Theorem 1 -/

private lemma reducedFastState_eq_basis (a b : ℝ) :
    reducedFastState a b =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  refine PiLp.ext fun i ↦ ?_; match i with | 0 => simp | 1 => simp

private lemma abs_sub_le_norm_reducedFastState_sub (a₁ b₁ a₂ b₂ : ℝ) :
    |a₁ - a₂| ≤ ‖reducedFastState a₁ b₁ - reducedFastState a₂ b₂‖ ∧
    |b₁ - b₂| ≤ ‖reducedFastState a₁ b₁ - reducedFastState a₂ b₂‖ := by
  have h0 := PiLp.norm_apply_le (reducedFastState a₁ b₁ - reducedFastState a₂ b₂) 0
  have h1 := PiLp.norm_apply_le (reducedFastState a₁ b₁ - reducedFastState a₂ b₂) 1
  simpa only [PiLp.sub_apply, reducedFastState_zero, reducedFastState_one,
    Real.norm_eq_abs] using And.intro h0 h1

private lemma intervalIntegrable_smul_basis {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (v : EuclideanSpace ℝ (Fin 2)) :
    IntervalIntegrable (fun s ↦ f s • v) volume a b :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hf).smul_const v)

private lemma norm_sub_equilibrium_le_on_Icc_of_periodicAveraging
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xStar : E} {B R lam C_win ε : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R) (hlam : 0 < lam) (hC : 0 ≤ C_win) (hε : 0 < ε)
    (h_small : 4 * C_win * ε < R)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Set.Icc 0 B))
    (hx₀ : ‖x 0 - xStar‖ ≤ R / 2)
    (hwin : ∀ (k : ℕ) (t₁ : ℝ),
      t₁ ∈ Set.Icc ((k : ℝ) * (Real.log 2 / lam / ε))
        (((k + 1 : ℕ) : ℝ) * (Real.log 2 / lam / ε)) →
      t₁ ≤ B →
      (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / lam / ε)) t₁, ‖x s - xStar‖ ≤ R) →
      ∃ y : ℝ → E,
        (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / lam / ε)) t₁,
          ‖y s - xStar‖ ≤
            Real.exp (-lam * ε * (s - (k : ℝ) * (Real.log 2 / lam / ε))) *
              ‖x ((k : ℝ) * (Real.log 2 / lam / ε)) - xStar‖) ∧
        (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / lam / ε)) t₁, ‖x s - y s‖ ≤ C_win * ε)) :
    ∀ t ∈ Set.Icc 0 B,
      ‖x t - xStar‖ ≤ R ∧
      ‖x t - xStar‖ ≤ Real.exp (-lam * ε * t) * ‖x 0 - xStar‖ + 3 * C_win * ε := by
  let g : ℝ → E := fun s ↦ xStar + Real.exp (-lam * ε * (s - B)) • (x B - xStar)
  let x_ext : ℝ → E := fun s ↦ if s ≤ B then x s else g s
  have hg_cont : Continuous g :=
    continuous_const.add (((continuous_const.mul (continuous_id.sub continuous_const)).rexp).smul
      continuous_const)
  have hgB : g B = x B := by simp [g]
  have hx_ext_ge : ∀ u ≥ B, x_ext u = g u := fun u hu ↦ by
    rcases hu.eq_or_lt with rfl | hgt
    · simp [x_ext, hgB]
    · exact ite_eq_right (not_le.mpr hgt)
  have hx_ext_cont : ContinuousOn x_ext (Set.Ici 0) := fun s hs ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro δ₀ hδ₀
    rcases lt_trichotomy s B with hlt | rfl | hgt
    · obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.continuousWithinAt_iff.mp (hx_cont s ⟨hs, hlt.le⟩) δ₀ hδ₀
      refine ⟨min r₁ (B - s), lt_min hr₁ (sub_pos.mpr hlt), fun u hu hdist ↦ ?_⟩
      have huB : u < B := by
        rw [Real.dist_eq] at hdist
        linarith [(abs_lt.mp (hdist.trans_le (min_le_right _ _))).2]
      simpa only [x_ext, ite_eq_left huB.le, ite_eq_left hlt.le] using
        hball₁ ⟨hu, huB.le⟩ (hdist.trans_le (min_le_left _ _))
    · obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.continuousWithinAt_iff.mp (hx_cont s ⟨hB, le_rfl⟩) δ₀ hδ₀
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt δ₀ hδ₀
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u hu hdist ↦ ?_⟩
      by_cases huB : u ≤ s
      · simpa only [x_ext, ite_eq_left huB, ite_eq_left le_rfl] using
          hball₁ ⟨hu, huB⟩ (hdist.trans_le (min_le_left _ _))
      · simpa only [x_ext, ite_eq_right huB, ite_eq_left le_rfl, ← hgB] using
          hball₂ (hdist.trans_le (min_le_right _ _))
    · obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt δ₀ hδ₀
      refine ⟨min r₂ (s - B), lt_min hr₂ (sub_pos.mpr hgt), fun u _ hdist ↦ ?_⟩
      have huB : B < u := by
        rw [Real.dist_eq] at hdist
        linarith [(abs_lt.mp (hdist.trans_le (min_le_right _ _))).1]
      simpa only [x_ext, ite_eq_right (not_le.mpr huB), ite_eq_right (not_le.mpr hgt)] using
        hball₂ (hdist.trans_le (min_le_left _ _))
  have havg := ODE.BanachPeriodicAveraging.norm_sub_equilibrium_le_of_periodicAveraging
    (xStar := xStar) (R := R) (lam := lam) (C_win := C_win) (ε := ε)
    hR hlam hC hε h_small hx_ext_cont (by simpa only [x_ext, ite_eq_left hB] using hx₀) ?_
  · intro t ht
    simpa only [x_ext, ite_eq_left ht.2, ite_eq_left hB] using havg t ht.1
  · intro k t₁ ht₁ hball
    let τw := Real.log 2 / lam / ε
    rcases le_or_gt t₁ B with ht₁B | hBt₁
    · obtain ⟨y, hy1, hy2⟩ := hwin k t₁ ht₁ ht₁B fun s hs ↦ by
        simpa only [x_ext, ite_eq_left (hs.2.trans ht₁B)] using hball s hs
      have hkB : (k : ℝ) * (Real.log 2 / lam / ε) ≤ B := ht₁.1.trans ht₁B
      refine ⟨y, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · simpa only [x_ext, ite_eq_left hkB] using hy1 s hs
      · simpa only [x_ext, ite_eq_left (hs.2.trans ht₁B)] using hy2 s hs
    · rcases le_or_gt B ((k : ℝ) * (Real.log 2 / lam / ε)) with hBk | hkB
      · refine ⟨x_ext, fun s hs ↦ ?_, fun s _ ↦ by simp [mul_nonneg hC hε.le]⟩
        rw [hx_ext_ge s (hBk.trans hs.1), hx_ext_ge ((k : ℝ) * (Real.log 2 / lam / ε)) hBk]
        dsimp only [g]
        rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← mul_assoc, ← Real.exp_add]
        exact le_of_eq (by congr 2; ring)
      · obtain ⟨y₀, hy₀1, hy₀2⟩ := hwin k B ⟨hkB.le, hBt₁.le.trans ht₁.2⟩ le_rfl fun s hs ↦ by
          simpa only [x_ext, ite_eq_left hs.2] using hball s ⟨hs.1, hs.2.trans hBt₁.le⟩
        let y : ℝ → E := fun s ↦ if s ≤ B then y₀ s
          else xStar + Real.exp (-lam * ε * (s - B)) • (y₀ B - xStar)
        refine ⟨y, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · by_cases hsB : s ≤ B
          · simpa only [y, x_ext, ite_eq_left hsB, ite_eq_left hkB.le] using hy₀1 s ⟨hs.1, hsB⟩
          · have hgt : B < s := not_le.mp hsB
            have hyB := hy₀1 B ⟨hkB.le, le_rfl⟩
            simp only [y, x_ext, ite_eq_right hsB, ite_eq_left hkB.le, add_sub_cancel_left,
              norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            calc Real.exp (-lam * ε * (s - B)) * ‖y₀ B - xStar‖
                ≤ Real.exp (-lam * ε * (s - B)) *
                    (Real.exp (-lam * ε * (B - (k : ℝ) * τw)) * ‖x ((k : ℝ) * τw) - xStar‖) :=
                  mul_le_mul_of_nonneg_left hyB (Real.exp_pos _).le
              _ = Real.exp (-lam * ε * (s - (k : ℝ) * τw)) * ‖x ((k : ℝ) * τw) - xStar‖ := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        · by_cases hsB : s ≤ B
          · simpa only [y, x_ext, ite_eq_left hsB] using hy₀2 s ⟨hs.1, hsB⟩
          · have hgt : B < s := not_le.mp hsB
            have hxB := hy₀2 B ⟨hkB.le, le_rfl⟩
            have hexp_le1 : Real.exp (-lam * ε * (s - B)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hε.le)
                (sub_nonneg.mpr hgt.le))
            simp only [y, x_ext, ite_eq_right hsB, g]
            rw [show (xStar + Real.exp (-lam * ε * (s - B)) • (x B - xStar)) -
                (xStar + Real.exp (-lam * ε * (s - B)) • (y₀ B - xStar)) =
                Real.exp (-lam * ε * (s - B)) • (x B - y₀ B) by
              rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right],
              norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact (mul_le_of_le_one_left (norm_nonneg _) hexp_le1).trans hxB

private lemma norm_reduced_on_Icc_of_error_bounds {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {T R δ M_e η_e : ℝ} {θhat gamma e : ℝ → ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ)
    (hMe : 0 ≤ M_e) (hη : 0 ≤ η_e)
    (hθ_cont : ContinuousOn θhat (Set.Icc 0 T))
    (hγ_cont : ContinuousOn gamma (Set.Icc 0 T))
    (hθ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt θhat
      (-c.gain * gamma t *
        gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t -
        c.gain * e (d.omega * t)) (Set.Ici t) t)
    (hγ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt gamma
      (riccatiFilterRHS c.omegaR
        (hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
        (gamma t)) (Set.Ici t) t)
    (he_int : IntervalIntegrable e volume 0 (T * d.omega))
    (hx₀ : ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2)
    (h_small : 4 * theorem1WindowResidual m d c R δ M_e η_e < R)
    (he_win : ∀ (k : ℕ) (t₁ : ℝ),
      let L := Real.log 2 / theorem1DecayRate d c δ
      t₁ ∈ Set.Icc ((k : ℝ) * (L * d.omega)) (((k + 1 : ℕ) : ℝ) * (L * d.omega)) →
      t₁ ≤ T * d.omega →
      (∀ s ∈ Set.Icc ((k : ℝ) * (L * d.omega)) t₁,
        ‖reducedFastState (θhat (s / d.omega) - m.thetaStar) (gamma (s / d.omega)) -
          reducedFastState 0 (1 / m.hStar)‖ ≤ R) →
      (∀ s ∈ Set.Icc ((k : ℝ) * (L * d.omega)) t₁, |e s| ≤ M_e) ∧
        d.omega⁻¹ * ∫ s in ((k : ℝ) * (L * d.omega))..t₁, |e s| ≤ η_e)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R ∧
    ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
        reducedFastState 0 (1 / m.hStar)‖ ≤
      Real.exp (-theorem1DecayRate d c δ * t) *
        ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
          reducedFastState 0 (1 / m.hStar)‖ +
        3 * theorem1WindowResidual m d c R δ M_e η_e := by
  let lam := theorem1DecayRate d c δ
  let L := Real.log 2 / lam
  let L_Z := reducedLipZ m d c R
  let C_res := theorem1WindowResidual m d c R δ M_e η_e
  let E₀ := ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
    reducedFastState 0 (1 / m.hStar)‖
  have hω_pos := d.omega_pos
  have hB : 0 ≤ T * d.omega := mul_nonneg hT hω_pos.le
  have hlam : 0 < lam := theorem1DecayRate_pos d c hδ1
  have hL_pos : 0 < L := div_pos (Real.log_pos (by norm_num)) hlam
  have hCres_nn : 0 ≤ C_res := theorem1WindowResidual_nonneg m d c R hδ1 hMe hη
  let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ reducedFastState (θhat (s / d.omega) - m.thetaStar) (gamma (s / d.omega))
  let xStar : EuclideanSpace ℝ (Fin 2) := reducedFastState 0 (1 / m.hStar)
  have hx_cont : ContinuousOn x (Set.Icc 0 (T * d.omega)) := by
    have hmap : Set.MapsTo (fun s : ℝ ↦ s / d.omega) (Set.Icc 0 (T * d.omega)) (Set.Icc 0 T) :=
      fun s hs ↦ ⟨div_nonneg hs.1 hω_pos.le, (div_le_iff₀ hω_pos).mpr hs.2⟩
    simp_rw [x, reducedFastState_eq_basis]
    exact (((hθ_cont.comp (continuousOn_id.div_const d.omega) hmap).sub
      continuousOn_const).smul continuousOn_const).add
      ((hγ_cont.comp (continuousOn_id.div_const d.omega) hmap).smul continuousOn_const)
  let C_win := C_res * d.omega
  have hCwin_nn : 0 ≤ C_win := mul_nonneg hCres_nn hω_pos.le
  have hCwin_mul : C_win * d.omega⁻¹ = C_res := mul_inv_cancel_right₀ hω_pos.ne' C_res
  have hτw_eq : Real.log 2 / lam / d.omega⁻¹ = L * d.omega := div_inv_eq_mul L d.omega
  have havg := norm_sub_equilibrium_le_on_Icc_of_periodicAveraging
    (xStar := xStar) (B := T * d.omega) (R := R) (lam := lam) (C_win := C_win) (ε := d.omega⁻¹)
    hB hR hlam hCwin_nn (inv_pos.mpr hω_pos) (by rwa [mul_assoc, hCwin_mul]) hx_cont
    (by simpa [x, xStar] using hx₀) ?_
  · obtain ⟨hb1, hb2⟩ := havg (d.omega * t)
      ⟨mul_nonneg hω_pos.le ht.1, mul_comm d.omega t ▸ mul_le_mul_of_nonneg_right ht.2 hω_pos.le⟩
    have hdiv : d.omega * t / d.omega = t := mul_div_cancel_left₀ t hω_pos.ne'
    have hexp : -lam * d.omega⁻¹ * (d.omega * t) = -lam * t := by field_simp [hω_pos.ne']
    have hx0_eq : ‖x 0 - xStar‖ = E₀ := by simp [x, xStar, E₀]
    refine ⟨by simpa only [x, xStar, hdiv] using hb1, ?_⟩
    simpa only [x, xStar, hdiv, hexp, hx0_eq, mul_assoc, hCwin_mul] using hb2
  · intro k t₁ ht₁ ht₁B hball
    rw [hτw_eq] at ht₁ hball ⊢
    let s₀ := (k : ℝ) * (L * d.omega)
    have hs₀_nn : 0 ≤ s₀ := mul_nonneg (Nat.cast_nonneg k) (mul_pos hL_pos hω_pos).le
    have hs₀_le : s₀ ≤ t₁ := ht₁.1
    have ht₁_nn : 0 ≤ t₁ := hs₀_nn.trans hs₀_le
    let L₁ := (t₁ - s₀) / d.omega
    have hL₁_nn : 0 ≤ L₁ := div_nonneg (sub_nonneg.mpr hs₀_le) hω_pos.le
    have hL₁_mul : L₁ * d.omega = t₁ - s₀ := div_mul_cancel₀ (t₁ - s₀) hω_pos.ne'
    have hL₁_le : L₁ ≤ L := (div_le_iff₀ hω_pos).mpr (by
      have h1 : ((k + 1 : ℕ) : ℝ) * (L * d.omega) - s₀ = L * d.omega := by
        dsimp [s₀]; rw [Nat.cast_succ]; ring
      linarith [ht₁.2])
    have hs₀_ball : ‖x s₀ - xStar‖ ≤ R := hball s₀ ⟨le_rfl, hs₀_le⟩
    have hγ_s₀ : |x s₀ 1 - 1 / m.hStar| ≤ R := by
      rw [show x s₀ 1 = gamma (s₀ / d.omega) from reducedFastState_one _ _]
      exact (abs_sub_le_norm_reducedFastState_sub (θhat (s₀ / d.omega) - m.thetaStar)
        (gamma (s₀ / d.omega)) 0 (1 / m.hStar)).2.trans hs₀_ball
    have hδ_s₀ : |m.hStar * x s₀ 1 - 1| ≤ δ := by
      rw [show m.hStar * x s₀ 1 - 1 = m.hStar * (x s₀ 1 - 1 / m.hStar) by field_simp [m.hStar_ne],
        abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right hγ_s₀ (abs_nonneg _)).trans hRh
    have hpos_s₀ : 0 < m.hStar * x s₀ 1 := by linarith [(abs_le.mp hδ_s₀).1, hδ1]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := reducedAvgCurve m d c s₀ (x s₀ 0) (x s₀ 1)
    refine ⟨y, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hcontr := norm_reducedAvgCurve_sub_equilibrium_le (m := m) (d := d) (c := c)
        (s₀ := s₀) (θ₀ := x s₀ 0) (γ₀ := x s₀ 1) hδ_s₀ hδ1 hs.1
      simpa only [y, xStar, lam, theorem1DecayRate_apply, reducedFastState_eta] using hcontr
    · obtain ⟨he_bd_win, he_L1_win⟩ := he_win k t₁ ht₁ ht₁B hball
      let Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ x (s₀ + r)
      let Z_av : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ y (s₀ + r)
      let e_sh : ℝ → ℝ := fun r ↦ e (s₀ + r)
      have hZ_cont : ContinuousOn Z (Set.Icc 0 (L₁ * d.omega)) :=
        hx_cont.comp (continuousOn_const.add continuousOn_id)
          fun r hr ↦ ⟨add_nonneg hs₀_nn hr.1, by linarith [hr.2, hL₁_mul, ht₁B]⟩
      have hZav_cont : ContinuousOn Z_av (Set.Icc 0 (L₁ * d.omega)) := by
        have hy_cont : ContinuousOn y (Set.Ici s₀) := fun u hu ↦
          (hasDerivWithinAt_reducedAvgCurve hpos_s₀ hu).continuousWithinAt
        exact hy_cont.comp (continuousOn_const.add continuousOn_id) fun r hr ↦
          le_add_of_nonneg_right hr.1
      have hZ_mem : ∀ r ∈ Set.Icc 0 (L₁ * d.omega), Z r ∈ Metric.closedBall xStar R :=
        fun r hr ↦ Metric.mem_closedBall.mpr <| by
          rw [dist_eq_norm]
          exact hball (s₀ + r) ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, hL₁_mul]⟩
      have hZav_mem : ∀ r ∈ Set.Icc 0 (L₁ * d.omega), Z_av r ∈ Metric.closedBall xStar R :=
        fun r hr ↦ Metric.mem_closedBall.mpr <| by
          rw [dist_eq_norm]
          have hcontr := norm_reducedAvgCurve_sub_equilibrium_le (m := m) (d := d) (c := c)
            (s₀ := s₀) (θ₀ := x s₀ 0) (γ₀ := x s₀ 1) hδ_s₀ hδ1 (le_add_of_nonneg_right hr.1)
          dsimp only at hcontr
          rw [reducedFastState_eta] at hcontr
          have hexp_le : Real.exp (-min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR) *
              d.omega⁻¹ * (s₀ + r - s₀)) ≤ 1 := by
            rw [add_sub_cancel_left, Real.exp_le_one_iff]
            have hlam_def : min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR) = lam :=
              (theorem1DecayRate_apply d c δ).symm
            rw [hlam_def]
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
                (inv_nonneg.mpr hω_pos.le)) hr.1
          exact hcontr.trans ((mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans hs₀_ball)
      have het₁_int : IntervalIntegrable e volume 0 t₁ :=
        he_int.mono_set (by
          rw [Set.uIcc_of_le ht₁_nn, Set.uIcc_of_le hB]
          exact Set.Icc_subset_Icc_right ht₁B)
      have hglob_sol : ∀ u ∈ Set.Icc 0 t₁,
          x u = x 0 + d.omega⁻¹ • ∫ v in (0 : ℝ)..u,
            reducedFastVectorField m d c v (x v) (e v) := by
        let T_top := t₁ / d.omega
        have hT_nn : 0 ≤ T_top := div_nonneg ht₁_nn hω_pos.le
        have hT_mul : T_top * d.omega = t₁ := div_mul_cancel₀ t₁ hω_pos.ne'
        have hT_le : T_top ≤ T := (div_le_iff₀ hω_pos).mpr ht₁B
        have hsol := integral_eq_of_hasDerivWithinAt_reduced (m := m) (d := d) (c := c)
          (θhat := θhat) (gamma := gamma) (e := e) hT_nn
          (hθ_cont.mono (Set.Icc_subset_Icc_right hT_le))
          (hγ_cont.mono (Set.Icc_subset_Icc_right hT_le))
          (fun v hv ↦ hθ_deriv v ⟨hv.1, hv.2.trans_le hT_le⟩)
          (fun v hv ↦ hγ_deriv v ⟨hv.1, hv.2.trans_le hT_le⟩)
          (hT_mul ▸ het₁_int)
        simpa only [x, hT_mul] using hsol
      have hF_int_t₁ : IntervalIntegrable
          (fun v ↦ reducedFastVectorField m d c v (x v) (e v)) volume 0 t₁ := by
        have h0_cont : ContinuousOn (fun v ↦ reducedFastVectorField m d c v (x v) 0)
            (Set.Icc 0 t₁) :=
          (continuous_reducedFastVectorField m d c).comp_continuousOn
            (continuousOn_id.prodMk
              ((hx_cont.mono (Set.Icc_subset_Icc_right ht₁B)).prodMk continuousOn_const))
        have hsplit : ∀ v, reducedFastVectorField m d c v (x v) (e v) =
            reducedFastVectorField m d c v (x v) 0 +
              (-c.gain * e v) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := fun v ↦ by
          refine PiLp.ext fun i ↦ ?_; match i with | 0 => simp; ring | 1 => simp
        simp_rw [hsplit]
        exact (h0_cont.intervalIntegrable_of_Icc ht₁_nn).add
          (intervalIntegrable_smul_basis (het₁_int.const_mul (-c.gain)) _)
      have hZ_sol : ∀ r ∈ Set.Icc 0 (L₁ * d.omega),
          Z r = Z 0 +
            d.omega⁻¹ • ∫ v in (0 : ℝ)..r, reducedFastVectorField m d c (s₀ + v) (Z v) (e_sh v) :=
        fun r hr ↦ by
          have hsr_le : s₀ + r ≤ t₁ := by linarith [hr.2, hL₁_mul]
          have h1 := hglob_sol s₀ ⟨hs₀_nn, hs₀_le⟩
          have h2 := hglob_sol (s₀ + r) ⟨add_nonneg hs₀_nn hr.1, hsr_le⟩
          have h0s : IntervalIntegrable (fun v ↦ reducedFastVectorField m d c v (x v) (e v))
              volume 0 s₀ := hF_int_t₁.mono_set (by
            rw [Set.uIcc_of_le hs₀_nn, Set.uIcc_of_le ht₁_nn]
            exact Set.Icc_subset_Icc_right hs₀_le)
          have hsr : IntervalIntegrable (fun v ↦ reducedFastVectorField m d c v (x v) (e v))
              volume s₀ (s₀ + r) := hF_int_t₁.mono_set (by
            rw [Set.uIcc_of_le (le_add_of_nonneg_right hr.1), Set.uIcc_of_le ht₁_nn]
            exact Set.Icc_subset_Icc hs₀_nn hsr_le)
          rw [← intervalIntegral.integral_add_adjacent_intervals h0s hsr, smul_add, ← add_assoc,
            ← h1] at h2
          have hcomp := intervalIntegral.integral_comp_add_left
            (fun v ↦ reducedFastVectorField m d c v (x v) (e v)) s₀ (a := 0) (b := r)
          simp only [add_zero] at hcomp
          dsimp only [Z, e_sh]
          rwa [add_zero, hcomp]
      have hZav_sol : ∀ r ∈ Set.Icc 0 (L₁ * d.omega),
          Z_av r = Z_av 0 +
            d.omega⁻¹ • ∫ v in (0 : ℝ)..r, reducedAveragedVectorField m d c (Z_av v) 0 :=
        fun r hr ↦ integral_eq_reducedAvgCurve_shift hpos_s₀ hr.1
      have he_sh_int : IntervalIntegrable e_sh volume 0 (L₁ * d.omega) := by
        have hsub : IntervalIntegrable e volume s₀ (s₀ + L₁ * d.omega) :=
          het₁_int.mono_set (by
            rw [Set.uIcc_of_le (le_add_of_nonneg_right (mul_nonneg hL₁_nn hω_pos.le)),
              Set.uIcc_of_le ht₁_nn]
            exact Set.Icc_subset_Icc hs₀_nn (by linarith [hL₁_mul]))
        simpa [e_sh, add_zero] using hsub.comp_add_left s₀
      have he_sh_L1 : d.omega⁻¹ * ∫ v in (0 : ℝ)..(L₁ * d.omega), |e_sh v - 0| ≤ η_e := by
        have hcomp := intervalIntegral.integral_comp_add_left (fun v ↦ |e v|) s₀
          (a := 0) (b := L₁ * d.omega)
        simp only [sub_zero, e_sh, hcomp, add_zero, show s₀ + L₁ * d.omega = t₁ by linarith]
        exact he_L1_win
      have hshift_bd := norm_reducedFastState_sub_averaged_le_on_Icc_shift (m := m) (d := d)
        (c := c) (R := R) (L := L₁) (M_e := M_e) (η_e := η_e) (t₀ := s₀) (e := e_sh) (e_av := 0)
        hL₁_nn hMe hZ_cont hZav_cont hZ_mem hZav_mem hZ_sol hZav_sol he_sh_int
        (fun r hr ↦ he_bd_win (s₀ + r) ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, hL₁_mul]⟩)
        (fun _ _ ↦ by simpa using hMe) he_sh_L1
        (k_m := 1) (τ := fun j ↦ if j = 0 then 0 else L₁ * d.omega) (e_val := fun _ ↦ 0)
        rfl rfl (fun j hj ↦ by
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simp [mul_nonneg hL₁_nn hω_pos.le])
        (fun _ _ _ _ ↦ rfl) (s - s₀) ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, hL₁_mul]⟩
      have hZ0_eq : Z 0 = Z_av 0 := by
        dsimp [Z, Z_av, y]; rw [add_zero, reducedAvgCurve_self, reducedFastState_eta]
      rw [hZ0_eq, sub_self, norm_zero, zero_add, Nat.cast_one, mul_one] at hshift_bd
      have hZ_s : Z (s - s₀) = x s := by dsimp [Z]; rw [add_sub_cancel]
      have hZav_s : Z_av (s - s₀) = y s := by dsimp [Z_av]; rw [add_sub_cancel]
      rw [hZ_s, hZav_s] at hshift_bd
      let M_F := reducedBound m d c R + c.gain * M_e
      have hLZ_nn := reducedLipZ_nonneg m d c R
      have hMF_nn : 0 ≤ M_F := add_nonneg (reducedBound_nonneg m d c R)
        (mul_nonneg c.gain_pos.le hMe)
      have hnum_le : 2 * L_Z * M_F * L₁ * (2 * Real.pi) + 2 * M_F * (2 * Real.pi) ≤
          2 * L_Z * M_F * L * (2 * Real.pi) + 2 * M_F * (2 * Real.pi) := by gcongr
      have hexp_le : Real.exp (L_Z * L₁) ≤ Real.exp (L_Z * L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL₁_le hLZ_nn)
      have hprod_le : (c.gain * η_e + (2 * L_Z * M_F * L₁ * (2 * Real.pi) +
            2 * M_F * (2 * Real.pi)) / d.omega) * Real.exp (L_Z * L₁) ≤ C_win * d.omega⁻¹ := by
        have hc_nn := c.gain_pos.le
        rw [hCwin_mul]
        calc (c.gain * η_e + (2 * L_Z * M_F * L₁ * (2 * Real.pi) +
                2 * M_F * (2 * Real.pi)) / d.omega) * Real.exp (L_Z * L₁)
            ≤ (c.gain * η_e + (2 * L_Z * M_F * L * (2 * Real.pi) +
                2 * M_F * (2 * Real.pi)) / d.omega) * Real.exp (L_Z * L) :=
              mul_le_mul (add_le_add le_rfl (div_le_div_of_nonneg_right hnum_le hω_pos.le))
                hexp_le (Real.exp_pos _).le (by positivity)
          _ = C_res := by
              dsimp only [C_res, L, L_Z, M_F]
              rw [theorem1WindowResidual_apply, theorem1ErrorWindowConst_apply]
              ring
      exact hshift_bd.trans hprod_le

private lemma bundle_practical_bounds {m : ExtremumMap} {d : DitherSignal}
    {θhat gamma : ℝ → ℝ} {R lam E₀ res t : ℝ}
    (h1 : ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R)
    (h2 : ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ Real.exp (-lam * t) * E₀ + res) :
    ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R ∧
    |θhat t - m.thetaStar| ≤ Real.exp (-lam * t) * E₀ + res ∧
    |gamma t - 1 / m.hStar| ≤ Real.exp (-lam * t) * E₀ + res ∧
    |inputFromError m d (θhat t - m.thetaStar) t - m.thetaStar| ≤
      Real.exp (-lam * t) * E₀ + (d.amp + res) ∧
    |plantOutput m (inputFromError m d (θhat t - m.thetaStar) t) - m.qStar| ≤
      |m.hStar| * Real.exp (-2 * lam * t) * E₀ ^ 2 +
        2 * |m.hStar| * (d.amp ^ 2 + res ^ 2) := by
  have hcoord := abs_sub_le_norm_reducedFastState_sub (θhat t - m.thetaStar) (gamma t) 0
    (1 / m.hStar)
  have hθ : |θhat t - m.thetaStar| ≤ Real.exp (-lam * t) * E₀ + res :=
    (sub_zero (θhat t - m.thetaStar) ▸ hcoord.1).trans h2
  have hγ : |gamma t - 1 / m.hStar| ≤ Real.exp (-lam * t) * E₀ + res :=
    hcoord.2.trans h2
  have hinp := abs_theta_sub_thetaStar_le m d (θtilde := fun s ↦ θhat s - m.thetaStar) hθ
  have hout := abs_plantOutput_sub_qStar_le_exp m d (θtilde := fun s ↦ θhat s - m.thetaStar) hinp
  exact ⟨h1, hθ, hγ, hinp, hout⟩

private lemma mem_nhdsWithin_Ici_of_Ico_main {a b s : ℝ} (hs : s ∈ Set.Ico a b) :
    Set.Icc a b ∈ 𝓝[≥] s := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio b, IsOpen.mem_nhds isOpen_Iio hs.2, fun _ hy ↦ ⟨hs.1.trans hy.2, hy.1.le⟩⟩

/-- **Finite-horizon closed-ball invariance for continuous-time Newton-ES**: along any local
solution `IsContinuousNewtonESSolOn m d c θhat gamma (Set.Icc 0 T)` (`0 ≤ T`) starting within
`R / 2` of `(0, 1 / H^*)` under `4 * C_w / ω < R`, the reduced state remains inside
`closedBall (0, 1 / H^*) R` throughout `[0, T]`. -/
theorem continuousNewtonES_ball_invariant_on_Icc {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {T R δ : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (hδ1 : δ < 1)
    (hRh : R * |m.hStar| ≤ δ) (hω : 4 * theorem1WindowConst m d c R δ / d.omega < R)
    {θhat gamma : ℝ → ℝ} (hsol : IsContinuousNewtonESSolOn m d c θhat gamma (Set.Icc 0 T))
    (hx₀ : ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    ∀ t ∈ Set.Icc 0 T,
      ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
          reducedFastState 0 (1 / m.hStar)‖ ≤ R := fun t ht ↦
  (norm_reduced_on_Icc_of_error_bounds (m := m) (d := d) (c := c) (T := T) (R := R) (δ := δ)
    (M_e := 0) (η_e := 0) (θhat := θhat) (gamma := gamma) (e := 0)
    hT hR hδ1 hRh le_rfl le_rfl
    (fun s hs ↦ (hsol s hs).1.continuousWithinAt)
    (fun s hs ↦ (hsol s hs).2.continuousWithinAt)
    (fun s hs ↦ by
      simpa only [Pi.zero_apply, mul_zero, sub_zero] using
        (hsol s (Set.Ico_subset_Icc_self hs)).1.mono_of_mem_nhdsWithin
          (mem_nhdsWithin_Ici_of_Ico_main hs))
    (fun s hs ↦ (hsol s (Set.Ico_subset_Icc_self hs)).2.mono_of_mem_nhdsWithin
      (mem_nhdsWithin_Ici_of_Ico_main hs))
    IntervalIntegrable.zero hx₀
    (by simpa only [theorem1WindowResidual_zero, mul_div_assoc'] using hω)
    (fun _ _ _ _ _ ↦ ⟨fun _ _ ↦ by simp, by simp⟩) ht).1

/-- **Infinite-horizon practical exponential stability for continuous-time Newton-ES** (`e ≡ 0`,
arbitrary `Q^* ∈ ℝ`): for any `0 < R`, `δ < 1` with `R * |H^*| ≤ δ`, and probing frequency `ω`
satisfying `4 * C_w / ω < R` (`C_w = theorem1WindowConst m d c R δ`), every trajectory on
`[0, ∞)` starting within `R / 2` of `(0, 1 / H^*)` remains in `closedBall (0, 1 / H^*) R` for all
`t ≥ 0` and satisfies explicit exponential + `O(a + 1 / ω)` / `O(a^2 + 1 / ω^2)` bounds on
`θhat - θ^*`, `Γ - 1 / H^*`, `θ - θ^*`, and `y - Q^*`. -/
theorem theorem1_continuousNewtonES {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {R δ : ℝ} (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ)
    (hω : 4 * theorem1WindowConst m d c R δ / d.omega < R)
    {θhat gamma : ℝ → ℝ} (hsol : IsContinuousNewtonESSolOn m d c θhat gamma (Set.Ici 0))
    (hx₀ : ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    let E₀ := ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
      reducedFastState 0 (1 / m.hStar)‖
    let C_w := theorem1WindowConst m d c R δ
    let lam := theorem1DecayRate d c δ
    ∀ t ≥ 0,
      ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
          reducedFastState 0 (1 / m.hStar)‖ ≤ R ∧
      |θhat t - m.thetaStar| ≤ Real.exp (-lam * t) * E₀ + 3 * C_w / d.omega ∧
      |gamma t - 1 / m.hStar| ≤ Real.exp (-lam * t) * E₀ + 3 * C_w / d.omega ∧
      |inputFromError m d (θhat t - m.thetaStar) t - m.thetaStar| ≤
        Real.exp (-lam * t) * E₀ + (d.amp + 3 * C_w / d.omega) ∧
      |plantOutput m (inputFromError m d (θhat t - m.thetaStar) t) - m.qStar| ≤
        |m.hStar| * Real.exp (-2 * lam * t) * E₀ ^ 2 +
          2 * |m.hStar| * (d.amp ^ 2 + (3 * C_w / d.omega) ^ 2) := by
  intro E₀ C_w lam t ht
  have hθ_cont : ContinuousOn θhat (Set.Icc 0 t) :=
    fun s hs ↦ (hsol s hs.1).1.continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hγ_cont : ContinuousOn gamma (Set.Icc 0 t) :=
    fun s hs ↦ (hsol s hs.1).2.continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hmaster := norm_reduced_on_Icc_of_error_bounds (m := m) (d := d) (c := c)
    (T := t) (R := R) (δ := δ) (M_e := 0) (η_e := 0) (θhat := θhat) (gamma := gamma) (e := 0)
    ht hR hδ1 hRh le_rfl le_rfl hθ_cont hγ_cont
    (fun s hs ↦ by
      simpa only [Pi.zero_apply, mul_zero, sub_zero] using
        (hsol s hs.1).1.mono (Set.Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ (hsol s hs.1).2.mono (Set.Ici_subset_Ici.mpr hs.1))
    IntervalIntegrable.zero hx₀
    (by simpa only [theorem1WindowResidual_zero, mul_div_assoc'] using hω)
    (fun _ _ _ _ _ ↦ ⟨fun _ _ ↦ by simp, by simp⟩) ⟨ht, le_rfl⟩
  simp only [theorem1WindowResidual_zero, ← mul_div_assoc] at hmaster
  exact bundle_practical_bounds (d := d) hmaster.1 hmaster.2

private lemma hasGuardedLimsupAbsLe_of_exp_decay_add {f : ℝ → ℝ} {lam E₀ B : ℝ}
    (hlam : 0 < lam) (hE₀ : 0 ≤ E₀) (hB : 0 ≤ B)
    (hbd : ∀ t ≥ 0, |f t| ≤ Real.exp (-lam * t) * E₀ + B) :
    ODE.HasGuardedLimsupAbsLe f B ∧
      ∃ fPi : ℝ → ℝ, Tendsto (fun t ↦ f t - fPi t) atTop (𝓝 0) ∧
        ODE.HasGuardedLimsupAbsLe fPi B := by
  let fPi : ℝ → ℝ := fun t ↦ max (-B) (min B (f t))
  have hfPi_bd : ∀ t, |fPi t| ≤ B := fun t ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hfPi_guard : ODE.HasGuardedLimsupAbsLe fPi B :=
    ODE.hasGuardedLimsupAbsLe_of_eventually_le (Filter.Eventually.of_forall hfPi_bd)
  have hdiff_le : ∀ t ≥ 0, |f t - fPi t| ≤ Real.exp (-lam * t) * E₀ := fun t ht ↦ by
    obtain ⟨hlow, hup⟩ := abs_le.mp (hbd t ht)
    have hexp_nn : 0 ≤ Real.exp (-lam * t) * E₀ := mul_nonneg (Real.exp_pos _).le hE₀
    dsimp [fPi]
    rcases le_or_gt (f t) B with hleB | hgtB
    · rw [min_eq_right hleB]
      rcases le_or_gt (-B) (f t) with hgeB | hltB
      · rw [max_eq_right hgeB, sub_self, abs_zero]
        exact hexp_nn
      · rw [max_eq_left hltB.le, abs_of_nonpos (by linarith)]
        linarith
    · rw [min_eq_left hgtB.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * E₀) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    simpa only [Function.comp_def, id_eq, zero_mul] using h1.mul_const E₀
  have hsub_zero : Tendsto (fun t ↦ f t - fPi t) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Filter.Eventually.of_forall fun t ↦ by simp)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
          simpa only [sub_zero, Real.norm_eq_abs] using hdiff_le t ht)
  exact ⟨ODE.hasGuardedLimsupAbsLe_of_tendsto_sub_zero hsub_zero hfPi_guard,
    fPi, hsub_zero, hfPi_guard⟩

/-- Guarded `limsup` asymptotic order corollary for continuous-time Newton-ES: as `t → ∞`, the
exponential transients vanish, leaving guarded asymptotic bounds `3 * C_w / ω` on `|θtilde|` and
`|Γ - 1 / H^*|`, `3 * C_w / ω + a` on `|θ - θ^*|`, and `|H^*| * ((3 * C_w / ω)^2 + a^2)` on
`|y - Q^*|`. -/
theorem theorem1_continuousNewtonES_asymptotic_order {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {R δ : ℝ} (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ)
    (hω : 4 * theorem1WindowConst m d c R δ / d.omega < R)
    {θhat gamma : ℝ → ℝ} (hsol : IsContinuousNewtonESSolOn m d c θhat gamma (Set.Ici 0))
    (hx₀ : ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    let C_w := theorem1WindowConst m d c R δ
    ODE.HasGuardedLimsupAbsLe (fun t ↦ θhat t - m.thetaStar) (3 * C_w / d.omega) ∧
    ODE.HasGuardedLimsupAbsLe (fun t ↦ gamma t - 1 / m.hStar) (3 * C_w / d.omega) ∧
    ODE.HasGuardedLimsupAbsLe
      (fun t ↦ inputFromError m d (θhat t - m.thetaStar) t - m.thetaStar)
      (3 * C_w / d.omega + d.amp) ∧
    ODE.HasGuardedLimsupAbsLe
      (fun t ↦ plantOutput m (inputFromError m d (θhat t - m.thetaStar) t) - m.qStar)
      (|m.hStar| * ((3 * C_w / d.omega) ^ 2 + d.amp ^ 2)) := by
  intro C_w
  have hmain := theorem1_continuousNewtonES hR hδ1 hRh hω hsol hx₀
  have hlam := theorem1DecayRate_pos d c hδ1
  have hB : 0 ≤ 3 * C_w / d.omega := by
    have := theorem1WindowConst_nonneg m d c R hδ1
    have := d.omega_pos.le
    positivity
  obtain ⟨hθ_lim, ϑPi, hθ_sub, hϑPi⟩ := hasGuardedLimsupAbsLe_of_exp_decay_add hlam
    (norm_nonneg _) hB (fun t ht ↦ (hmain t ht).2.1)
  obtain ⟨hγ_lim, _⟩ := hasGuardedLimsupAbsLe_of_exp_decay_add hlam
    (norm_nonneg _) hB (fun t ht ↦ (hmain t ht).2.2.1)
  have hinp_eq : (fun t ↦ inputFromError m d (θhat t - m.thetaStar) t - m.thetaStar) =
      fun t ↦ (θhat t - m.thetaStar) + ODE.sinusoidalDither d.amp d.omega t := by
    ext t; simp [inputFromError_apply, ODE.sinusoidalDither_apply]
  have hout_eq : (fun t ↦ plantOutput m (inputFromError m d (θhat t - m.thetaStar) t) - m.qStar) =
      fun t ↦ ODE.ditheredQuadraticOutput m.qStar m.hStar (θhat t - m.thetaStar)
        d.amp d.omega t - m.qStar := by
    ext t; simp [plantOutput_apply, inputFromError_apply, ODE.ditheredQuadraticOutput_apply]
  refine ⟨hθ_lim, hγ_lim, ?_, ?_⟩
  · rw [hinp_eq]
    simpa only [abs_of_pos d.amp_pos] using
      ODE.hasGuardedLimsupAbsLe_add_sinusoidalDither (a := d.amp) (ω := d.omega) hθ_sub hϑPi
  · rw [hout_eq]
    exact ODE.hasGuardedLimsupAbsLe_quadratic_dithered_sq_sum hθ_sub hϑPi

/-! ### 3. Averaged and Sampled-Data Closed-Loop SET-NewtonES Theorem 1 -/

/-- Global exponential stability and uniform minimum dwell time `tauDwellExact` for the
linearized averaged closed-loop `SET-NewtonES` system driven by `IsAveragedSETNewtonESSchedule`:
whenever `|H^*| < β` and `Ĝ_av(0) ≠ 0`, the averaged event schedule has original-time dwell time
`tauDwellExact m d c > 0` (excluding Zeno behavior) and `Ĝ_av`, `θtilde_av`, and `Γtilde_av`
converge exponentially to zero. -/
theorem theorem1_averaged_setNewtonES {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv uAv : ℝ → ℝ} {tBar : ℕ → ℝ}
    (hsched : IsAveragedSETNewtonESSchedule c (fun _ ↦ 1 / m.hStar) gHatAv uAv tBar)
    (hg_cont : ContinuousOn gHatAv (Set.Ici 0))
    (hθ_cont : ContinuousOn θtildeAv (Set.Ici 0))
    (hγ_cont : ContinuousOn gammaTildeAv (Set.Ici 0))
    (hg_d : ∀ s ≥ 0, HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
          samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv s) (Set.Ici s) s)
    (hθ_d : ∀ s ≥ 0, HasDerivWithinAt θtildeAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv s -
        (1 / d.omega) * c.gain *
          samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv s) (Set.Ici s) s)
    (hγ_d : ∀ s ≥ 0, HasDerivWithinAt gammaTildeAv
      (-(c.omegaR / d.omega) * gammaTildeAv s) (Set.Ici s) s)
    (hH : |m.hStar| < c.beta)
    (h0 : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0)
    (hg0 : gHatAv 0 ≠ 0) :
    Dynamics.HasDwellTime (fun k ↦ tBar k / d.omega) (tauDwellExact m d c) ∧
    ¬ Dynamics.IsZenoSchedule tBar ∧
    (∀ t ≥ 0,
      |gHatAv (d.omega * t)| ≤
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t) * |gHatAv 0| ∧
      |θtildeAv (d.omega * t)| ≤
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t) * |θtildeAv 0| ∧
      |gammaTildeAv (d.omega * t)| ≤
        Real.exp (-c.omegaR * t) * |gammaTildeAv 0|) := by
  obtain ⟨hdwell_tBar, hdwell_orig, _, hnotZeno, _⟩ :=
    linearized_hasDwellTime_and_not_isZenoSchedule hsched.isStaticEventTriggeredSchedule
      hg_cont hg_d hg0
  have he_bd := (hsched.isStaticEventTriggeredSchedule.abs_error_le_of_dwellTime
    hdwell_tBar c.beta_pos).2
  refine ⟨hdwell_orig, hnotZeno, fun t ht ↦ ?_⟩
  let s := d.omega * t
  have hs : 0 ≤ s := mul_nonneg d.omega_pos.le ht
  let eAv := samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv
  have hV_d : ∀ u ∈ Set.Ico 0 s,
      HasDerivWithinAt (fun v ↦ gHatAv v ^ 2)
        (2 * gHatAv u * (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv u -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv u)) (Set.Ici u) u :=
    fun u hu ↦ ((hg_d u hu.1).pow 2).congr_deriv (by ring)
  have hV_le : ∀ u ∈ Set.Ico 0 s,
      2 * gHatAv u * (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv u -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv u) ≤
        -((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * gHatAv u ^ 2 := fun u hu ↦ by
    have hc_nn : 0 ≤ d.amp ^ 2 * c.gain / d.omega :=
      div_nonneg (mul_nonneg (sq_nonneg _) c.gain_pos.le) d.omega_pos.le
    have hge : -(m.hStar * gHatAv u * eAv u) ≤ c.sigma * gHatAv u ^ 2 := by
      have h1 : |m.hStar * gHatAv u * eAv u| ≤
          c.beta * |gHatAv u| * ((c.sigma / c.beta) * |gHatAv u|) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hH.le (abs_nonneg _)) (he_bd u hu.1)
          (abs_nonneg _) (mul_nonneg c.beta_pos.le (abs_nonneg _))
      have h2 : c.beta * |gHatAv u| * ((c.sigma / c.beta) * |gHatAv u|) =
          c.sigma * gHatAv u ^ 2 := by
        rw [← sq_abs (gHatAv u)]; field_simp [c.beta_pos.ne']
      linarith [neg_le_abs (m.hStar * gHatAv u * eAv u)]
    rw [show 2 * gHatAv u * (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv u -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv u) =
        (d.amp ^ 2 * c.gain / d.omega) * (-gHatAv u ^ 2 + -(m.hStar * gHatAv u * eAv u)) by ring,
      show -((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * gHatAv u ^ 2 =
        (d.amp ^ 2 * c.gain / d.omega) * (-gHatAv u ^ 2 + c.sigma * gHatAv u ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hc_nn
  have hg_sq := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun v ↦ gHatAv v ^ 2)
    (ContinuousOn.pow (hg_cont.mono Set.Icc_subset_Ici_self) 2) hV_d hV_le ⟨hs, le_rfl⟩
  rw [sub_zero] at hg_sq
  have hg_abs : |gHatAv s| ≤
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t) * |gHatAv 0| := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    have hexp2 : (Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t)) ^ 2 =
        Real.exp (-(((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * s)) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [s]; field_simp [d.omega_pos.ne']
    rw [sq_abs, mul_pow, sq_abs, hexp2, mul_comm]
    exact hg_sq
  let diffG : ℝ → ℝ := fun v ↦ gHatAv v - (d.amp ^ 2 * m.hStar / 2) * θtildeAv v
  have hdiff_cont : ContinuousOn (fun v ↦ diffG v ^ 2) (Set.Icc 0 s) :=
    ContinuousOn.pow ((hg_cont.sub (continuousOn_const.mul hθ_cont)).mono Set.Icc_subset_Ici_self) 2
  have hdiff_d : ∀ u ∈ Set.Ico 0 s, HasDerivWithinAt (fun v ↦ diffG v ^ 2)
      (2 * diffG u * (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * diffG u)) (Set.Ici u) u :=
    fun u hu ↦ ((((hg_d u hu.1).sub
      ((hθ_d u hu.1).const_mul (d.amp ^ 2 * m.hStar / 2))).pow 2).congr_deriv
      (by dsimp [diffG]; ring))
  have hdiff_sq := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun v ↦ diffG v ^ 2) (lam := (d.amp ^ 2 / d.omega) * c.gain) hdiff_cont hdiff_d
    (fun u _ ↦ by dsimp [diffG]; exact le_of_eq (by ring)) ⟨hs, le_rfl⟩
  have hdiff0 : diffG 0 = 0 := by simp [diffG, h0]
  rw [hdiff0, zero_pow two_ne_zero, zero_mul] at hdiff_sq
  have hdiff_s : gHatAv s = (d.amp ^ 2 * m.hStar / 2) * θtildeAv s :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _)))
  have hθ_abs : |θtildeAv s| ≤
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t) * |θtildeAv 0| := by
    rw [hdiff_s, h0, abs_mul, abs_mul] at hg_abs
    have hk_pos : 0 < |d.amp ^ 2 * m.hStar / 2| :=
      abs_pos.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 2 d.amp_pos.ne') m.hStar_ne)
        (by norm_num))
    exact le_of_mul_le_mul_left (by linarith) hk_pos
  have hγ_d2 : ∀ u ∈ Set.Ico 0 s, HasDerivWithinAt (fun v ↦ gammaTildeAv v ^ 2)
      (-(2 * (c.omegaR / d.omega)) * gammaTildeAv u ^ 2) (Set.Ici u) u :=
    fun u hu ↦ ((hγ_d u hu.1).pow 2).congr_deriv (by ring)
  have hγ_sq := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun v ↦ gammaTildeAv v ^ 2) (lam := 2 * (c.omegaR / d.omega))
    (ContinuousOn.pow (hγ_cont.mono Set.Icc_subset_Ici_self) 2)
    hγ_d2 (fun _ _ ↦ le_rfl) ⟨hs, le_rfl⟩
  rw [sub_zero] at hγ_sq
  have hγ_abs : |gammaTildeAv s| ≤ Real.exp (-c.omegaR * t) * |gammaTildeAv 0| := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    have hexp2 : (Real.exp (-c.omegaR * t)) ^ 2 =
        Real.exp (-(2 * (c.omegaR / d.omega) * s)) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [s]; field_simp [d.omega_pos.ne']
    rw [sq_abs, mul_pow, sq_abs, hexp2, mul_comm]
    exact hγ_sq
  exact ⟨hg_abs, hθ_abs, hγ_abs⟩

private lemma intervalIntegrable_of_piecewise_const {f : ℝ → ℝ} {B : ℝ} {N : ℕ} {τ : ℕ → ℝ}
    {val : ℕ → ℝ} (hτ_zero : τ 0 = 0) (hτ_end : τ N = B) (hτ_mono : ∀ j < N, τ j ≤ τ (j + 1))
    (hpc : ∀ j < N, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)), f s = val j) :
    IntervalIntegrable f volume 0 B := by
  have hprefix : ∀ j ≤ N, IntervalIntegrable f volume 0 (τ j) := fun j hj ↦ by
    induction j with
    | zero => rw [hτ_zero]
    | succ j ih =>
      have hae : (fun _ : ℝ ↦ val j) =ᵐ[volume.restrict (Set.uIoc (τ j) (τ (j + 1)))] f := by
        have hne : ∀ᵐ r ∂volume, r ≠ τ (j + 1) := ae_iff.mpr (by simp)
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with r hr hr_ne
        rw [Set.uIoc_of_le (hτ_mono j hj)] at hr
        exact (hpc j hj r ⟨hr.1, lt_of_le_of_ne hr.2 hr_ne⟩).symm
      exact (ih (Nat.le_of_succ_le hj)).trans (intervalIntegrable_const.congr_ae hae)
  simpa [hτ_end] using hprefix N le_rfl

private lemma abs_gradEstimate_le_on_ball {m : ExtremumMap} {d : DitherSignal} {R u : ℝ}
    {θhat gamma : ℝ → ℝ}
    (hball : ‖reducedFastState (θhat u - m.thetaStar) (gamma u) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R) :
    |gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u| ≤
      d.amp * (|m.qStar| + (|m.hStar| / 2) * (max R 0 + d.amp) ^ 2) := by
  have hcoord := abs_sub_le_norm_reducedFastState_sub (θhat u - m.thetaStar) (gamma u) 0
    (1 / m.hStar)
  have hθ_bd : |θhat u - m.thetaStar| ≤ max R 0 :=
    ((sub_zero (θhat u - m.thetaStar) ▸ hcoord.1).trans hball).trans (le_max_left R 0)
  have hdith : |d.amp * Real.sin (d.omega * u)| ≤ d.amp := by
    rw [abs_mul, abs_of_pos d.amp_pos]
    exact mul_le_of_le_one_right d.amp_pos.le (Real.abs_sin_le_one _)
  have hinp : |(θhat u - m.thetaStar) + d.amp * Real.sin (d.omega * u)| ≤ max R 0 + d.amp :=
    (abs_add_le _ _).trans (add_le_add hθ_bd hdith)
  have hy_bd : |plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)| ≤
      |m.qStar| + (|m.hStar| / 2) * (max R 0 + d.amp) ^ 2 := by
    rw [plantOutput_apply, inputFromError_apply, add_sub_cancel_right]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hinp 2)
      (div_nonneg (abs_nonneg _) (by norm_num))
  rw [gradEstimate_apply, mul_assoc, abs_mul, abs_mul, abs_of_pos d.amp_pos]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)) d.amp_pos.le).trans
    (mul_le_mul_of_nonneg_left hy_bd d.amp_pos.le)

private lemma intervalIntegrable_samplingError_of_cov {m : ExtremumMap} {d : DitherSignal}
    {T : ℝ} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ} (hT : 0 ≤ T)
    (hθ_cont : ContinuousOn θhat (Set.Icc 0 T)) (hγ_cont : ContinuousOn gamma (Set.Icc 0 T))
    (hts_zero : ts 0 = 0) (hts_mono : Monotone ts)
    (hts_cov : (∃ K : ℕ, ∀ m ≥ K, ts m = ts K) ∨ ∃ N : ℕ, T ≤ ts N) :
    let gHat := fun t ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
    IntervalIntegrable (fun s ↦ samplingError ts gamma gHat (s / d.omega)) volume 0
      (T * d.omega) := by
  intro gHat
  have hω_pos := d.omega_pos
  let B := T * d.omega
  have hB : 0 ≤ B := mul_nonneg hT hω_pos.le
  have hmap : Set.MapsTo (fun s : ℝ ↦ s / d.omega) (Set.Icc 0 B) (Set.Icc 0 T) :=
    fun s hs ↦ ⟨div_nonneg hs.1 hω_pos.le, (div_le_iff₀ hω_pos).mpr hs.2⟩
  have hg_cont : ContinuousOn gHat (Set.Icc 0 T) := by
    simp only [gHat, gradEstimate_apply, plantOutput_apply, inputFromError_apply]
    have hsin : ContinuousOn (fun t ↦ Real.sin (d.omega * t)) (Set.Icc 0 T) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    exact (continuousOn_const.mul hsin).mul
      (continuousOn_const.add (continuousOn_const.mul
        (ContinuousOn.pow ((((hθ_cont.sub continuousOn_const).add
          (continuousOn_const.mul hsin)).add continuousOn_const).sub continuousOn_const) 2)))
  have hprod_int : IntervalIntegrable
      (fun s ↦ gamma (s / d.omega) * gHat (s / d.omega)) volume 0 B :=
    (((hγ_cont.comp (continuousOn_id.div_const d.omega) hmap).mul
      (hg_cont.comp (continuousOn_id.div_const d.omega) hmap)).intervalIntegrable_of_Icc hB)
  have hhold_int : IntervalIntegrable
      (fun s ↦ gamma (ts (samplingEpoch ts (s / d.omega))) *
        gHat (ts (samplingEpoch ts (s / d.omega)))) volume 0 B := by
    rcases hts_cov with ⟨K, hterm⟩ | ⟨N, hN⟩
    · let τ : ℕ → ℝ := fun j ↦ if j ≤ K then min (d.omega * ts j) B else B
      refine intervalIntegrable_of_piecewise_const (N := K + 1) (τ := τ)
        (val := fun j ↦ gamma (ts j) * gHat (ts j))
        (by dsimp [τ]; rw [hts_zero, mul_zero, min_eq_left hB])
        (by simp only [τ, Nat.not_succ_le_self K, ↓reduceIte])
        (fun j hj ↦ ?_) (fun j hj s hs ↦ ?_)
      · dsimp [τ]
        split_ifs with h1 h2 h2
        · exact min_le_min (mul_le_mul_of_nonneg_left (hts_mono (Nat.le_succ j)) hω_pos.le) le_rfl
        · exact min_le_right _ _
        · omega
        · exact le_rfl
      · dsimp [τ] at hs
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
        · have hj1 : j + 1 ≤ K := hj_lt
          simp only [hj_lt.le, hj1, ↓reduceIte] at hs
          have htsj_lt : d.omega * ts j < s :=
            (min_lt_iff.mp hs.1).resolve_right (not_lt.mpr (hs.2.le.trans (min_le_right _ _)))
          have hs_lt : s < d.omega * ts (j + 1) := hs.2.trans_le (min_le_left _ _)
          have hmem : s / d.omega ∈ Set.Ico (ts j) (ts (j + 1)) :=
            ⟨((lt_div_iff₀ hω_pos).mpr (mul_comm (ts j) d.omega ▸ htsj_lt)).le,
              (div_lt_iff₀ hω_pos).mpr (mul_comm (ts (j + 1)) d.omega ▸ hs_lt)⟩
          rw [samplingEpoch_eq_of_mem_Ico hts_mono hmem]
        · subst hj_eq
          simp only [le_rfl, Nat.not_succ_le_self j, ↓reduceIte] at hs
          have htsK_lt : d.omega * ts j < s :=
            (min_lt_iff.mp hs.1).resolve_right (not_lt.mpr hs.2.le)
          have hge : ts j ≤ s / d.omega :=
            ((lt_div_iff₀ hω_pos).mpr (mul_comm (ts j) d.omega ▸ htsK_lt)).le
          rw [ts_samplingEpoch_of_terminal hts_mono hterm hge]
    · have hBN : B ≤ d.omega * ts N := by
        dsimp [B]
        exact (mul_comm T d.omega).trans_le (mul_le_mul_of_nonneg_left hN hω_pos.le)
      let τ : ℕ → ℝ := fun j ↦ min (d.omega * ts j) B
      refine intervalIntegrable_of_piecewise_const (N := N) (τ := τ)
        (val := fun j ↦ gamma (ts j) * gHat (ts j))
        (by dsimp [τ]; rw [hts_zero, mul_zero, min_eq_left hB]) (min_eq_right hBN)
        (fun j _ ↦ min_le_min (mul_le_mul_of_nonneg_left (hts_mono (Nat.le_succ j)) hω_pos.le)
          le_rfl) (fun j _ s hs ↦ ?_)
      change min (d.omega * ts j) B < s ∧ s < min (d.omega * ts (j + 1)) B at hs
      have htsj_lt : d.omega * ts j < s :=
        (min_lt_iff.mp hs.1).resolve_right (not_lt.mpr (hs.2.le.trans (min_le_right _ _)))
      have hs_lt : s < d.omega * ts (j + 1) := hs.2.trans_le (min_le_left _ _)
      have hmem : s / d.omega ∈ Set.Ico (ts j) (ts (j + 1)) :=
        ⟨((lt_div_iff₀ hω_pos).mpr (mul_comm (ts j) d.omega ▸ htsj_lt)).le,
          (div_lt_iff₀ hω_pos).mpr (mul_comm (ts (j + 1)) d.omega ▸ hs_lt)⟩
      rw [samplingEpoch_eq_of_mem_Ico hts_mono hmem]
  simpa only [samplingError_apply] using hhold_int.sub hprod_int

/-- Along any closed-loop trajectory `IsPracticalClosedLoopSETNewtonESSol` with positive practical
deadband `0 < ν`, the stretched-time sampling error `s ↦ samplingError ts gamma gHat (s / ω)` is
unconditionally interval integrable on every compact interval `[0, B]` (`0 ≤ B`). -/
theorem IsPracticalClosedLoopSETNewtonESSol.intervalIntegrable_samplingError {m : ExtremumMap}
    {d : DitherSignal} {c : NewtonController} {nu : ℝ} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) (hν : 0 < nu)
    {B : ℝ} (hB : 0 ≤ B) :
    let gHat := fun t ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
    IntervalIntegrable (fun s ↦ samplingError ts gamma gHat (s / d.omega)) volume 0 B := by
  have hω_pos := d.omega_pos
  let T := B / d.omega
  have hT : 0 ≤ T := div_nonneg hB hω_pos.le
  have hcov : (∃ K : ℕ, ∀ m ≥ K, ts m = ts K) ∨ ∃ N : ℕ, T ≤ ts N := by
    rcases h.not_zeno_or_terminal hν with ⟨_, _, htop⟩ | hterm
    · exact Or.inr (tendsto_atTop.mp htop T).exists
    · exact Or.inl hterm
  have hint := intervalIntegrable_samplingError_of_cov (m := m) (d := d) hT
    (h.continuousOn_thetaHat.mono Set.Icc_subset_Ici_self)
    (h.continuousOn_gamma.mono Set.Icc_subset_Ici_self)
    h.isPracticalEventTriggeredSchedule.zero_eq h.isPracticalEventTriggeredSchedule.monotone hcov
  simpa only [T, div_mul_cancel₀ B hω_pos.ne'] using hint

/-- **Finite-horizon closed-ball invariance and exponential bound for sampled-data `SET-NewtonES`**:
along any local sampled-data trajectory `(θhat, gamma, ts)` on `[0, T]` (`0 ≤ T`) starting within
`R / 2` of `(0, 1 / H^*)` whose schedule satisfies `0 ≤ Ξ_ν(Ĝ(t), e(t))` (`0 ≤ ν`) throughout
`[0, T]` under `4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R` (`M_e =
practicalSamplingBallErrorBound m d c nu R`), the reduced state remains in
`closedBall (0, 1 / H^*) R` throughout `[0, T]`. -/
theorem practicalClosedLoop_ball_invariant_on_Icc {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {nu T R δ : ℝ} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ) (hν : 0 ≤ nu)
    (hθ_cont : ContinuousOn θhat (Set.Icc 0 T))
    (hγ_cont : ContinuousOn gamma (Set.Icc 0 T))
    (hθ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt θhat
      (zohControl c.gain ts gamma
        (fun u ↦ gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u) t)
      (Set.Ici t) t)
    (hγ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt gamma
      (riccatiFilterRHS c.omegaR
        (hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
        (gamma t)) (Set.Ici t) t)
    (hts_zero : ts 0 = 0) (hts_mono : Monotone ts)
    (hts_cov : (∃ K : ℕ, ∀ m ≥ K, ts m = ts K) ∨ ∃ N : ℕ, T ≤ ts N)
    (htrig : ∀ t ∈ Set.Icc 0 T,
      let gHat := fun u ↦
        gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u
      0 ≤ practicalTriggerFunction c.sigma c.beta nu (gHat t) (samplingError ts gamma gHat t))
    (h_small :
      let L := Real.log 2 / theorem1DecayRate d c δ
      let M_e := practicalSamplingBallErrorBound m d c nu R
      4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R)
    (hx₀ : ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    let lam := theorem1DecayRate d c δ
    let L := Real.log 2 / lam
    let M_e := practicalSamplingBallErrorBound m d c nu R
    let C_res := theorem1WindowResidual m d c R δ M_e (L * M_e)
    let E₀ := ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
      reducedFastState 0 (1 / m.hStar)‖
    ∀ t ∈ Set.Icc 0 T,
      ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
          reducedFastState 0 (1 / m.hStar)‖ ≤ R ∧
      ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
          reducedFastState 0 (1 / m.hStar)‖ ≤
        Real.exp (-lam * t) * E₀ + 3 * C_res := by
  intro lam L M_e C_res E₀ t ht
  have hω_pos := d.omega_pos
  have hlam : 0 < lam := theorem1DecayRate_pos d c hδ1
  have hL_pos : 0 < L := div_pos (Real.log_pos (by norm_num)) hlam
  have hMe_nn := practicalSamplingBallErrorBound_nonneg m d c hν R
  let gHat := fun u ↦
    gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u
  let e := fun s ↦ samplingError ts gamma gHat (s / d.omega)
  have he_int : IntervalIntegrable e volume 0 (T * d.omega) :=
    intervalIntegrable_samplingError_of_cov hT hθ_cont hγ_cont hts_zero hts_mono hts_cov
  refine norm_reduced_on_Icc_of_error_bounds (m := m) (d := d) (c := c)
    (T := T) (R := R) (δ := δ) (M_e := M_e) (η_e := L * M_e) (θhat := θhat) (gamma := gamma)
    (e := e) hT hR hδ1 hRh hMe_nn (mul_nonneg hL_pos.le hMe_nn) hθ_cont hγ_cont
    (fun u hu ↦ by
      have hd := hθ_deriv u hu
      rw [zohControl_eq_continuous_add_error] at hd
      simpa only [e, gHat, mul_div_cancel_left₀ u hω_pos.ne'] using hd)
    hγ_deriv he_int hx₀ h_small (fun k t₁ ht₁ ht₁B hball ↦ ?_) ht
  let s₀ := (k : ℝ) * (L * d.omega)
  have hs₀_nn : 0 ≤ s₀ := mul_nonneg (Nat.cast_nonneg k) (mul_pos hL_pos hω_pos).le
  have hpt : ∀ s ∈ Set.Icc s₀ t₁, |e s| ≤ M_e := fun s hs ↦ by
    have hs_mem : s / d.omega ∈ Set.Icc 0 T :=
      ⟨div_nonneg (hs₀_nn.trans hs.1) hω_pos.le,
        (div_le_iff₀ hω_pos).mpr (hs.2.trans ht₁B)⟩
    have herr := abs_error_le_of_practicalTrigger_nonneg (htrig (s / d.omega) hs_mem) c.beta_pos
    have hg_bd := abs_gradEstimate_le_on_ball (d := d) (hball s hs)
    rw [show M_e = (c.sigma / c.beta) *
        (d.amp * (|m.qStar| + (|m.hStar| / 2) * (max R 0 + d.amp) ^ 2)) + nu / c.beta by
      dsimp only [M_e]; rw [practicalSamplingBallErrorBound_apply, samplingBallErrorBound_apply]]
    exact herr.trans (add_le_add
      (mul_le_mul_of_nonneg_left hg_bd (div_pos c.sigma_pos c.beta_pos).le) le_rfl)
  refine ⟨hpt, ?_⟩
  have hint_abs : IntervalIntegrable (fun s ↦ |e s|) volume s₀ t₁ :=
    (he_int.mono_set (by
      rw [Set.uIcc_of_le ht₁.1, Set.uIcc_of_le (mul_nonneg hT hω_pos.le)]
      exact Set.Icc_subset_Icc hs₀_nn ht₁B)).norm
  have hint_le := intervalIntegral.integral_mono_on ht₁.1 hint_abs intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hlen : t₁ - s₀ ≤ L * d.omega := by
    have : ((k + 1 : ℕ) : ℝ) * (L * d.omega) - s₀ = L * d.omega := by
      dsimp [s₀]; rw [Nat.cast_succ]; ring
    linarith [ht₁.2]
  change d.omega⁻¹ * ∫ s in s₀..t₁, |e s| ≤ L * M_e
  calc d.omega⁻¹ * ∫ s in s₀..t₁, |e s|
      ≤ d.omega⁻¹ * ((t₁ - s₀) * M_e) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hω_pos.le)
    _ ≤ d.omega⁻¹ * ((L * d.omega) * M_e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hMe_nn)
          (inv_nonneg.mpr hω_pos.le)
    _ = L * M_e := by field_simp [hω_pos.ne']

/-- **Unconditional closed-loop `SET-NewtonES` Theorem 1** (arbitrary `Q^* ∈ ℝ`, positive practical
trigger deadband `0 < ν`, zero external Zeno or error-integrability assumptions): along any
closed-loop trajectory `IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts` starting within
`R / 2` of `(0, 1 / H^*)`, whenever `4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R` holds
(`M_e = practicalSamplingBallErrorBound m d c nu R`), the event schedule is unconditionally
Zeno-free (finitely many active triggers on every bounded horizon) and all five infinite-horizon
practical exponential stability bounds hold for all `t ≥ 0`. -/
theorem theorem1_setNewtonES_practicalClosedLoop {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {nu R δ : ℝ} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}
    (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ) (hν : 0 < nu)
    (hsol : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts)
    (h_small :
      let L := Real.log 2 / theorem1DecayRate d c δ
      let M_e := practicalSamplingBallErrorBound m d c nu R
      4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R)
    (hx₀ : ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    let lam := theorem1DecayRate d c δ
    let L := Real.log 2 / lam
    let M_e := practicalSamplingBallErrorBound m d c nu R
    let C_res := theorem1WindowResidual m d c R δ M_e (L * M_e)
    let E₀ := ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
      reducedFastState 0 (1 / m.hStar)‖
    ((¬ Dynamics.IsZenoSchedule ts ∧ StrictMono ts ∧ Tendsto ts atTop atTop) ∨
      ∃ K : ℕ, ∀ m ≥ K, ts m = ts K) ∧
    (∀ B : ℝ, {k : ℕ | ts k < ts (k + 1) ∧ ts k ≤ B}.Finite) ∧
    ∀ t ≥ 0,
      ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
          reducedFastState 0 (1 / m.hStar)‖ ≤ R ∧
      |θhat t - m.thetaStar| ≤ Real.exp (-lam * t) * E₀ + 3 * C_res ∧
      |gamma t - 1 / m.hStar| ≤ Real.exp (-lam * t) * E₀ + 3 * C_res ∧
      |inputFromError m d (θhat t - m.thetaStar) t - m.thetaStar| ≤
        Real.exp (-lam * t) * E₀ + (d.amp + 3 * C_res) ∧
      |plantOutput m (inputFromError m d (θhat t - m.thetaStar) t) - m.qStar| ≤
        |m.hStar| * Real.exp (-2 * lam * t) * E₀ ^ 2 +
          2 * |m.hStar| * (d.amp ^ 2 + (3 * C_res) ^ 2) := by
  intro lam L M_e C_res E₀
  have hzeno := hsol.not_zeno_or_terminal hν
  refine ⟨hzeno, hsol.finite_active_on_Iic hν, fun t ht ↦ ?_⟩
  have hcov : (∃ K : ℕ, ∀ m ≥ K, ts m = ts K) ∨ ∃ N : ℕ, t ≤ ts N := by
    rcases hzeno with ⟨_, _, htop⟩ | hterm
    · exact Or.inr (tendsto_atTop.mp htop t).exists
    · exact Or.inl hterm
  have htrig : ∀ u ∈ Set.Icc 0 t,
      let gHat := fun v ↦
        gradEstimate d (plantOutput m (inputFromError m d (θhat v - m.thetaStar) v)) v
      0 ≤ practicalTriggerFunction c.sigma c.beta nu (gHat u) (samplingError ts gamma gHat u) :=
    fun u hu ↦ by
      dsimp only
      have herr := hsol.abs_samplingError_le hν hu.1
      dsimp only at herr
      rw [practicalTriggerFunction_apply]
      have hmul : c.beta *
          |samplingError ts gamma
            (fun v ↦ gradEstimate d (plantOutput m (inputFromError m d (θhat v - m.thetaStar) v)) v)
            u| ≤
          c.sigma *
            |gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u| +
            nu :=
        (mul_le_mul_of_nonneg_left herr c.beta_pos.le).trans_eq (by field_simp [c.beta_pos.ne'])
      linarith
  have hmaster := practicalClosedLoop_ball_invariant_on_Icc ht hR hδ1 hRh hν.le
    (hsol.continuousOn_thetaHat.mono Set.Icc_subset_Ici_self)
    (hsol.continuousOn_gamma.mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ hsol.2.1 u hu.1)
    (fun u hu ↦ hsol.hasDerivWithinAt_gamma hu.1)
    hsol.isPracticalEventTriggeredSchedule.zero_eq
    hsol.isPracticalEventTriggeredSchedule.monotone
    hcov htrig h_small hx₀ t ⟨ht, le_rfl⟩
  exact bundle_practical_bounds (d := d) hmaster.1 hmaster.2

/-- Guarded `limsup` asymptotic order corollary for sampled-data `SET-NewtonES`: as `t → ∞`, the
exponential transients vanish, leaving guarded asymptotic bounds `3 * C_res` on `|θtilde|` and
`|Γ - 1 / H^*|`, `3 * C_res + a` on `|θ - θ^*|`, and `|H^*| * ((3 * C_res)^2 + a^2)` on
`|y - Q^*|`. -/
theorem theorem1_setNewtonES_practicalClosedLoop_asymptotic_order {m : ExtremumMap}
    {d : DitherSignal} {c : NewtonController} {nu R δ : ℝ} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}
    (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ) (hν : 0 < nu)
    (hsol : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts)
    (h_small :
      let L := Real.log 2 / theorem1DecayRate d c δ
      let M_e := practicalSamplingBallErrorBound m d c nu R
      4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R)
    (hx₀ : ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    let L := Real.log 2 / theorem1DecayRate d c δ
    let M_e := practicalSamplingBallErrorBound m d c nu R
    let C_res := theorem1WindowResidual m d c R δ M_e (L * M_e)
    ODE.HasGuardedLimsupAbsLe (fun t ↦ θhat t - m.thetaStar) (3 * C_res) ∧
    ODE.HasGuardedLimsupAbsLe (fun t ↦ gamma t - 1 / m.hStar) (3 * C_res) ∧
    ODE.HasGuardedLimsupAbsLe
      (fun t ↦ inputFromError m d (θhat t - m.thetaStar) t - m.thetaStar)
      (3 * C_res + d.amp) ∧
    ODE.HasGuardedLimsupAbsLe
      (fun t ↦ plantOutput m (inputFromError m d (θhat t - m.thetaStar) t) - m.qStar)
      (|m.hStar| * ((3 * C_res) ^ 2 + d.amp ^ 2)) := by
  intro L M_e C_res
  have hmain := (theorem1_setNewtonES_practicalClosedLoop hR hδ1 hRh hν hsol h_small hx₀).2.2
  have hlam := theorem1DecayRate_pos d c hδ1
  have hL_pos : 0 < L := div_pos (Real.log_pos (by norm_num)) hlam
  have hMe_nn := practicalSamplingBallErrorBound_nonneg m d c hν.le R
  have hB : 0 ≤ 3 * C_res :=
    mul_nonneg (by norm_num) (theorem1WindowResidual_nonneg m d c R hδ1 hMe_nn
      (mul_nonneg hL_pos.le hMe_nn))
  obtain ⟨hθ_lim, ϑPi, hθ_sub, hϑPi⟩ := hasGuardedLimsupAbsLe_of_exp_decay_add hlam
    (norm_nonneg _) hB (fun t ht ↦ (hmain t ht).2.1)
  obtain ⟨hγ_lim, _⟩ := hasGuardedLimsupAbsLe_of_exp_decay_add hlam
    (norm_nonneg _) hB (fun t ht ↦ (hmain t ht).2.2.1)
  have hinp_eq : (fun t ↦ inputFromError m d (θhat t - m.thetaStar) t - m.thetaStar) =
      fun t ↦ (θhat t - m.thetaStar) + ODE.sinusoidalDither d.amp d.omega t := by
    ext t; simp [inputFromError_apply, ODE.sinusoidalDither_apply]
  have hout_eq : (fun t ↦ plantOutput m (inputFromError m d (θhat t - m.thetaStar) t) - m.qStar) =
      fun t ↦ ODE.ditheredQuadraticOutput m.qStar m.hStar (θhat t - m.thetaStar)
        d.amp d.omega t - m.qStar := by
    ext t; simp [plantOutput_apply, inputFromError_apply, ODE.ditheredQuadraticOutput_apply]
  refine ⟨hθ_lim, hγ_lim, ?_, ?_⟩
  · rw [hinp_eq]
    simpa only [abs_of_pos d.amp_pos] using
      ODE.hasGuardedLimsupAbsLe_add_sinusoidalDither (a := d.amp) (ω := d.omega) hθ_sub hϑPi
  · rw [hout_eq]
    exact ODE.hasGuardedLimsupAbsLe_quadratic_dithered_sq_sum hθ_sub hϑPi

end Papers.arxiv_2502_00930
