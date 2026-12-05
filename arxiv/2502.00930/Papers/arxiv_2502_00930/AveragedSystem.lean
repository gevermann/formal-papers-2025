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

public import Papers.arxiv_2502_00930.ProblemFormulation
public import PaperLib.Analysis.ODE.BanachPeriodicAveraging
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Scaling, Closed-Loop Averaged System, and Exact Riccati Trajectory

Formalizes Section 4 ("Time-Scaling and Closed-Loop Average System") of `arXiv:2502.00930v1`:
stretched fast-time rescaling `tBar = ω * t`, exact single-period averaging via
`ODE.BanachPeriodicAveraging.averagedField`, the inverse-Hessian error coordinate equivalence
`Γtilde_av = Γ_av - 1 / H^*`, and the closed-form averaged Riccati trajectory with its global
non-explosion vs finite-time blowup dichotomy.

## Main declarations

- `Papers.arxiv_2502_00930.fastTimeState`, `fastTimeVectorField`, `averagedVectorField`,
  `averagedField_fastTimeVectorField`, `periodAvgVec_gradEstimate`: stretched fast-time state and
  vector field, `2 * π`-periodicity, exact single-period averaging over `[0, 2 * π]`, and exact
  untruncated single-period average of the multiplicative gradient estimate.
- `Papers.arxiv_2502_00930.IsAveragedClosedLoopSolOn`, `IsNonlinearAveragedSolOn`,
  `IsLinearizedAveragedSolOn`, `isAveragedClosedLoopSolOn_iff_isNonlinearAveragedSolOn`,
  `gradAvg_eq_iff_thetaTildeAvg_eq`: averaged closed-loop ODEs in original and inverse-Hessian
  error coordinates `Γtilde_av = Γ_av - 1 / H^*`, exact coordinate equivalence, and linearization.
- `Papers.arxiv_2502_00930.riccatiAvgExact`, `riccatiErrExact`, `riccatiAvgDenom_ge_min`,
  `hasDerivAt_riccatiAvgExact`, `abs_riccatiErrExact_le`,
  `integral_abs_hStar_mul_riccatiErrExact_le`, `eq_riccatiAvgExact_of_hasDerivWithinAt`,
  `riccati_finite_time_blowup`, `nonlinear_riccati_requires_prefactor`: closed-form Riccati averaged
  solution, denominator lower bound, exponential error decay with sharp pre-factor, `L¹` transient
  bound, global uniqueness, and finite-time blowup when `H^* * Γ(0) < 0`.

## Source correspondence

- Compiled source: `alcos2025.tex` (`arXiv:2502.00930v1`),
  Section 4:
  - `(eq:omega_event_1_siso)`–`(eq:mathcalFav_event_siso)`: `fastTimeState`,
    `fastTimeVectorField`, `periodic_fastTimeVectorField`, `averagedVectorField`,
    `averagedField_fastTimeVectorField`.
  - `(eq:dotHatGav_event_1_siso)`–`(eq:tildeThetaAv_event_1_siso)`: `IsAveragedClosedLoopSolOn`,
    `IsNonlinearAveragedSolOn`, `IsLinearizedAveragedSolOn`,
    `isAveragedClosedLoopSolOn_iff_isNonlinearAveragedSolOn`, `gradAvg_eq_iff_thetaTildeAvg_eq`.
  - Exact averaged Riccati filter dynamics `(eq:dotGammaAv_event_1_siso)`: `riccatiAvgExact`,
    `riccatiErrExact`, `riccatiAvgDenom_ge_min`, `hasDerivAt_riccatiAvgExact`,
    `abs_riccatiErrExact_le`, `integral_abs_hStar_mul_riccatiErrExact_le`,
    `eq_riccatiAvgExact_of_hasDerivWithinAt`, `riccati_finite_time_blowup`.

## Formalization Notes

- In Section 4 (`(eq:hatMathcalG_siso)`–`(eq:mathcalGamma_v1)`), under `tBar = ω * t`
  (`t = tBar / ω`), the trigonometric arguments `ω * t` equal `tBar` rather than `ω * tBar`,
  `F_3` carries the `1 / ω` chain-rule factor restored in `(eq:dotGammaAv_event_1_siso)`, and
  `(eq:hatMathcalG_siso)` repeats the `a^2` vs `a^3` factor from `(eq:dotHatG_event_siso)`.
- At equilibrium `θtilde = 0`, the unaveraged gradient demodulator `Ĝ(t)` retains zero-mean
  carrier oscillations of amplitude `a * Q^* + (a^3 / 2) * H^*`
  (`gradEstimate_fastTime_oscillation_eq`, `benchmark_gradEstimate_oscillation_ne_zero`), so
  `|Ĝ(t) - Ĝ_av(tBar)| = O(a + 1 / ω)`.
- Along the exact nonlinear averaged Riccati trajectory, `|Γ(t) - 1 / H^*|` satisfies the tight
  transient pre-factor bound `max 1 (H^* * Γ(0))⁻¹` (`abs_riccatiErrExact_le`), which cannot be
  replaced by `1` (`nonlinear_riccati_requires_prefactor`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology intervalIntegral

namespace Papers.arxiv_2502_00930

private lemma gradEstimateLinear_eq (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) :
    gradEstimateLinear m d θtilde t =
      (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * θtilde +
        (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * t) -
        (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * t) := rfl

private lemma gradEstimateLinearDeriv_eq (m : ExtremumMap) (d : DitherSignal) (θtilde u t : ℝ) :
    gradEstimateLinearDeriv m d θtilde u t =
      (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * u +
        d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde +
        (d.amp * d.omega * m.qStar + 3 * d.amp ^ 3 * d.omega * m.hStar / 8) *
          Real.cos (d.omega * t) -
        (3 * d.amp ^ 3 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t) := rfl

private lemma gradEstimateHarmonic_eq (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) :
    gradEstimateHarmonic m d θtilde t =
      (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * θtilde +
        (d.amp * m.hStar / 2) * Real.sin (d.omega * t) * θtilde ^ 2 +
        (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * t) -
        (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * t) := rfl

private lemma hessianEstimateHarmonic_eq (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) :
    hessianEstimateHarmonic m d θtilde t =
      m.hStar * (1 + Real.cos (4 * d.omega * t) - 2 * Real.cos (2 * d.omega * t)) -
        (8 * m.qStar / d.amp ^ 2) * Real.cos (2 * d.omega * t) -
        (4 * m.hStar / d.amp) * (Real.sin (3 * d.omega * t) - Real.sin (d.omega * t)) * θtilde -
        (4 * m.hStar / d.amp ^ 2) * Real.cos (2 * d.omega * t) * θtilde ^ 2 := rfl

private lemma riccatiFilterRHS_eq (omegaR hHat gamma : ℝ) :
    riccatiFilterRHS omegaR hHat gamma = omegaR * gamma - omegaR * hHat * gamma ^ 2 := rfl

private lemma ditherPeriod_eq_ode (d : DitherSignal) :
    ditherPeriod d = ODE.ditherPeriod d.omega := rfl

/-! ### 1. Fast-Time Rescaling and Single-Period Averaging -/

/-- Three-dimensional augmented state vector `(Ĝ, θtilde, Γ)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def fastTimeState (gHat θtilde gamma : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[gHat, θtilde, gamma]

/-- Definitional equation for `fastTimeState`. -/
theorem fastTimeState_def (gHat θtilde gamma : ℝ) :
    fastTimeState gHat θtilde gamma = !₂[gHat, θtilde, gamma] := rfl

/-- Zero-th coordinate (`Ĝ`) of `fastTimeState`. -/
@[simp, grind =] theorem fastTimeState_zero (gHat θtilde gamma : ℝ) :
    fastTimeState gHat θtilde gamma 0 = gHat := rfl

/-- First coordinate (`θtilde`) of `fastTimeState`. -/
@[simp, grind =] theorem fastTimeState_one (gHat θtilde gamma : ℝ) :
    fastTimeState gHat θtilde gamma 1 = θtilde := rfl

/-- Second coordinate (`Γ`) of `fastTimeState`. -/
@[simp, grind =] theorem fastTimeState_two (gHat θtilde gamma : ℝ) :
    fastTimeState gHat θtilde gamma 2 = gamma := rfl

/-- Eta-expansion for `EuclideanSpace ℝ (Fin 3)` via `fastTimeState`. -/
@[simp] theorem fastTimeState_eta (X : EuclideanSpace ℝ (Fin 3)) :
    fastTimeState (X 0) (X 1) (X 2) = X := by
  refine PiLp.ext fun i ↦ ?_; match i with | 0 => rfl | 1 => rfl | 2 => rfl

/-- Stretched fast-time (`tBar = ω * t`, `t = tBar / ω`) closed-loop vector field
`F(tBar, X, e)` on `EuclideanSpace ℝ (Fin 3)` for `X = (Ĝ, θtilde, Γ)` and error input `e`. -/
noncomputable def fastTimeVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let t := tBar / d.omega
  let y := plantOutput m (inputFromError m d (X 1) t)
  fastTimeState
    (gradEstimateLinearDeriv m d (X 1) (-c.gain * X 2 * X 0 - c.gain * e) t)
    (-c.gain * X 2 * gradEstimateLinear m d (X 1) t - c.gain * e)
    (riccatiFilterRHS c.omegaR (hessianEstimate d y t) (X 2))

/-- Coordinate `0` (`Ĝ`) of `fastTimeVectorField`. -/
@[simp, grind =] theorem fastTimeVectorField_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    fastTimeVectorField m d c tBar X e 0 =
      gradEstimateLinearDeriv m d (X 1) (-c.gain * X 2 * X 0 - c.gain * e) (tBar / d.omega) := rfl

/-- Coordinate `1` (`θtilde`) of `fastTimeVectorField`. -/
@[simp, grind =] theorem fastTimeVectorField_one (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    fastTimeVectorField m d c tBar X e 1 =
      -c.gain * X 2 * gradEstimateLinear m d (X 1) (tBar / d.omega) - c.gain * e := rfl

/-- Coordinate `2` (`Γ`) of `fastTimeVectorField`. -/
@[simp, grind =] theorem fastTimeVectorField_two (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    fastTimeVectorField m d c tBar X e 2 =
      riccatiFilterRHS c.omegaR
        (hessianEstimate d (plantOutput m (inputFromError m d (X 1) (tBar / d.omega)))
          (tBar / d.omega)) (X 2) := rfl

private lemma omega_div_cancel (d : DitherSignal) (tBar : ℝ) :
    d.omega * (tBar / d.omega) = tBar ∧ 2 * d.omega * (tBar / d.omega) = 2 * tBar ∧
    3 * d.omega * (tBar / d.omega) = 3 * tBar ∧ 4 * d.omega * (tBar / d.omega) = 4 * tBar := by
  have h : d.omega * (tBar / d.omega) = tBar := mul_div_cancel₀ tBar d.omega_pos.ne'
  refine ⟨h, ?_, ?_, ?_⟩ <;> rw [mul_assoc, h]

private lemma trig_add_two_pi (x : ℝ) :
    Real.cos (2 * (x + 2 * Real.pi)) = Real.cos (2 * x) ∧
    Real.cos (3 * (x + 2 * Real.pi)) = Real.cos (3 * x) ∧
    Real.cos (4 * (x + 2 * Real.pi)) = Real.cos (4 * x) ∧
    Real.sin (2 * (x + 2 * Real.pi)) = Real.sin (2 * x) ∧
    Real.sin (3 * (x + 2 * Real.pi)) = Real.sin (3 * x) := by
  have hc : ∀ n : ℕ, Real.cos ((n : ℝ) * (x + 2 * Real.pi)) = Real.cos ((n : ℝ) * x) := fun n ↦ by
    rw [show (n : ℝ) * (x + 2 * Real.pi) = (n : ℝ) * x + (n : ℤ) * (2 * Real.pi) by
      simp [mul_add], Real.cos_add_int_mul_two_pi]
  have hs : ∀ n : ℕ, Real.sin ((n : ℝ) * (x + 2 * Real.pi)) = Real.sin ((n : ℝ) * x) := fun n ↦ by
    rw [show (n : ℝ) * (x + 2 * Real.pi) = (n : ℝ) * x + (n : ℤ) * (2 * Real.pi) by
      simp [mul_add], Real.sin_add_int_mul_two_pi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [simpa using hc 2; simpa using hc 3; simpa using hc 4;
    simpa using hs 2; simpa using hs 3]

/-- In stretched fast time `tBar`, `tBar ↦ fastTimeVectorField m d c tBar X e` is `2 * π`-periodic
for every state `X` and input `e`. -/
theorem periodic_fastTimeVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    Function.Periodic (fun tBar ↦ fastTimeVectorField m d c tBar X e) (2 * Real.pi) := by
  intro tBar
  obtain ⟨h1a, h2a, h3a, h4a⟩ := omega_div_cancel d (tBar + 2 * Real.pi)
  obtain ⟨h1b, h2b, h3b, h4b⟩ := omega_div_cancel d tBar
  obtain ⟨hc2, hc3, hc4, hs2, hs3⟩ := trig_add_two_pi tBar
  refine PiLp.ext fun i ↦ ?_; match i with
  | 0 => rw [fastTimeVectorField_zero, fastTimeVectorField_zero, gradEstimateLinearDeriv_eq,
      gradEstimateLinearDeriv_eq, h1a, h2a, h3a, h1b, h2b, h3b, Real.cos_add_two_pi, hc2, hs2, hc3]
  | 1 => rw [fastTimeVectorField_one, fastTimeVectorField_one, gradEstimateLinear_eq,
      gradEstimateLinear_eq, h1a, h2a, h3a, h1b, h2b, h3b, Real.sin_add_two_pi, hc2, hs3]
  | 2 => rw [fastTimeVectorField_two, fastTimeVectorField_two, riccatiFilterRHS_eq,
      riccatiFilterRHS_eq, hessianEstimate_eq_harmonic, hessianEstimate_eq_harmonic,
      hessianEstimateHarmonic_eq, hessianEstimateHarmonic_eq,
      h1a, h2a, h3a, h4a, h1b, h2b, h3b, h4b, Real.sin_add_two_pi, hc4, hc2, hs3]

/-- Continuity of `tBar ↦ fastTimeVectorField m d c tBar X e` on `ℝ`. -/
theorem continuous_fastTimeVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    Continuous (fun tBar ↦ fastTimeVectorField m d c tBar X e) := by
  have h0 : Continuous (fun tBar ↦ fastTimeVectorField m d c tBar X e 0) := by
    simp_rw [fastTimeVectorField_zero, gradEstimateLinearDeriv_eq]; fun_prop
  have h1 : Continuous (fun tBar ↦ fastTimeVectorField m d c tBar X e 1) := by
    simp_rw [fastTimeVectorField_one, gradEstimateLinear_eq]; fun_prop
  have h2 : Continuous (fun tBar ↦ fastTimeVectorField m d c tBar X e 2) := by
    simp_rw [fastTimeVectorField_two, riccatiFilterRHS_eq, hessianEstimate_apply,
      plantOutput_apply, inputFromError_apply]; fun_prop
  rw [show (fun tBar ↦ fastTimeVectorField m d c tBar X e) =
      fun tBar ↦ WithLp.toLp 2 ![fastTimeVectorField m d c tBar X e 0,
        fastTimeVectorField m d c tBar X e 1, fastTimeVectorField m d c tBar X e 2] from by
      ext s i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> assumption

private lemma phaseAverage_add_mul_zero {f g : ℝ → ℝ} (a : ℝ) (hf : Continuous f)
    (hg : Continuous g) (h0 : Dynamics.phaseAverage g = 0) :
    Dynamics.phaseAverage (fun θ ↦ f θ + a * g θ) = Dynamics.phaseAverage f := by
  rw [Dynamics.phaseAverage_add (hf.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    ((hg.const_mul a).intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
    Dynamics.phaseAverage_smul, h0, mul_zero, add_zero]

private lemma phaseAverage_trigPoly (c₀ c₁ c₂ c₃ c₄ s₁ s₂ s₃ : ℝ) :
    Dynamics.phaseAverage (fun θ ↦
      c₀ + c₁ * Real.cos θ + c₂ * Real.cos (2 * θ) + c₃ * Real.cos (3 * θ) +
      c₄ * Real.cos (4 * θ) + s₁ * Real.sin θ + s₂ * Real.sin (2 * θ) +
      s₃ * Real.sin (3 * θ)) = c₀ := by
  rw [phaseAverage_add_mul_zero s₃ (by fun_prop) (by fun_prop)
      (by simpa using ODE.phaseAverage_sin_int_mul (k := 3) (by decide)),
    phaseAverage_add_mul_zero s₂ (by fun_prop) (by fun_prop)
      (by simpa using ODE.phaseAverage_sin_int_mul (k := 2) (by decide)),
    phaseAverage_add_mul_zero s₁ (by fun_prop) (by fun_prop) Dynamics.phaseAverage_sin,
    phaseAverage_add_mul_zero c₄ (by fun_prop) (by fun_prop)
      (by simpa using ODE.phaseAverage_cos_int_mul (k := 4) (by decide)),
    phaseAverage_add_mul_zero c₃ (by fun_prop) (by fun_prop)
      (by simpa using ODE.phaseAverage_cos_int_mul (k := 3) (by decide)),
    phaseAverage_add_mul_zero c₂ (by fun_prop) (by fun_prop)
      (by simpa using ODE.phaseAverage_cos_int_mul (k := 2) (by decide)),
    phaseAverage_add_mul_zero c₁ (by fun_prop) (by fun_prop) Dynamics.phaseAverage_cos,
    Dynamics.phaseAverage_const]

/-- Exact single-period phase average over `[0, 2 * π]` of the untruncated multiplicative gradient
estimate `Ĝ` in stretched fast time `tBar = ω * t` (`(eq:hatGav_event_1_siso)`), proved directly
from the full harmonic expansion without discarding the quadratic `θtilde ^ 2` term. -/
theorem phaseAverage_gradEstimate (m : ExtremumMap) (d : DitherSignal) (θtilde : ℝ) :
    Dynamics.phaseAverage
      (fun tBar ↦ gradEstimate d (plantOutput m (inputFromError m d θtilde (tBar / d.omega)))
        (tBar / d.omega)) = (d.amp ^ 2 * m.hStar / 2) * θtilde := by
  rw [show (fun tBar ↦ gradEstimate d (plantOutput m (inputFromError m d θtilde (tBar / d.omega)))
      (tBar / d.omega)) = fun tBar ↦
        (d.amp ^ 2 * m.hStar / 2) * θtilde + 0 * Real.cos tBar +
        (-(d.amp ^ 2 * m.hStar / 2) * θtilde) * Real.cos (2 * tBar) +
        0 * Real.cos (3 * tBar) + 0 * Real.cos (4 * tBar) +
        ((d.amp * m.hStar / 2) * θtilde ^ 2 +
          (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8)) * Real.sin tBar +
        0 * Real.sin (2 * tBar) + (-(d.amp ^ 3 * m.hStar / 8)) * Real.sin (3 * tBar) from by
      ext tBar; obtain ⟨h1, h2, h3, _⟩ := omega_div_cancel d tBar
      rw [gradEstimate_eq_harmonic, gradEstimateHarmonic_eq, h1, h2, h3]; ring]
  exact phaseAverage_trigPoly _ _ _ _ _ _ _ _

/-- Residual carrier oscillation of `Ĝ(t)` at equilibrium `θtilde = 0` and quarter-period
`tBar = π / 2`: `Ĝ(π / (2 * ω)) = a * Q^* + (a^3 / 2) * H^*`, whereas `Ĝ_av = 0`. -/
theorem gradEstimate_fastTime_oscillation_eq (m : ExtremumMap) (d : DitherSignal) :
    gradEstimate d (plantOutput m (inputFromError m d 0 ((Real.pi / 2) / d.omega)))
        ((Real.pi / 2) / d.omega) =
      d.amp * m.qStar + d.amp ^ 3 * m.hStar / 2 := by
  obtain ⟨h1, _, h3, _⟩ := omega_div_cancel d (Real.pi / 2)
  rw [gradEstimate_eq_harmonic, gradEstimateHarmonic_eq, h1, h3,
    show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]
  ring

/-- Benchmark counterexample showing that the unaveraged gradient demodulator `Ĝ(π / (2 * ω))`
at `θtilde = 0` is strictly nonzero (`7 / 10 - 3 / 40000 ≠ 0`) while `Ĝ_av = 0`, confirming the
`O(a)` zero-mean carrier oscillation term in `|Ĝ(t) - Ĝ_av(tBar)| = O(a + 1 / ω)`. -/
theorem benchmark_gradEstimate_oscillation_ne_zero :
    gradEstimate benchmarkDitherSignal (plantOutput benchmarkExtremumMap
        (inputFromError benchmarkExtremumMap benchmarkDitherSignal 0
          ((Real.pi / 2) / benchmarkDitherSignal.omega)))
        ((Real.pi / 2) / benchmarkDitherSignal.omega) ≠ 0 := by
  rw [gradEstimate_fastTime_oscillation_eq]
  simp only [benchmarkExtremumMap_qStar, benchmarkExtremumMap_hStar, benchmarkDitherSignal_amp]
  norm_num

/-- Single-period vector average (`ODE.BanachPeriodicAveraging.periodAvgVec (2 * Real.pi)`)
of the untruncated gradient estimate `Ĝ` over `[0, 2 * π]` (`(eq:hatGav_event_1_siso)`). -/
theorem periodAvgVec_gradEstimate (m : ExtremumMap) (d : DitherSignal) (θtilde : ℝ) :
    ODE.BanachPeriodicAveraging.periodAvgVec (2 * Real.pi)
      (fun tBar ↦ gradEstimate d (plantOutput m (inputFromError m d θtilde (tBar / d.omega)))
        (tBar / d.omega)) = (d.amp ^ 2 * m.hStar / 2) * θtilde := by
  rw [ODE.BanachPeriodicAveraging.periodAvgVec_real_eq]; exact phaseAverage_gradEstimate m d θtilde

/-- Exact single-period average of `Ĝ(t)` over `[0, 2 * π / ω]` in original time `t`. -/
theorem periodAverage_gradEstimate (m : ExtremumMap) (d : DitherSignal) (θtilde : ℝ) :
    Dynamics.periodAverage (ditherPeriod d)
      (fun t ↦ gradEstimate d (plantOutput m (inputFromError m d θtilde t)) t) =
      (d.amp ^ 2 * m.hStar / 2) * θtilde := by
  let g : ℝ → ℝ := fun tBar ↦
    gradEstimate d (plantOutput m (inputFromError m d θtilde (tBar / d.omega))) (tBar / d.omega)
  rw [show (fun t ↦ gradEstimate d (plantOutput m (inputFromError m d θtilde t)) t) =
      fun t ↦ g (d.omega * t) from by
        ext t; dsimp only [g]; rw [mul_div_cancel_left₀ t d.omega_pos.ne'],
    ditherPeriod_eq_ode, ODE.periodAverage_comp_mul_ditherPeriod d.omega_pos.ne' g]
  exact phaseAverage_gradEstimate m d θtilde

/-- Exact single-period phase average over `[0, 2 * π]` of the multiplicative Hessian estimate `Ĥ`
in stretched fast time `tBar = ω * t`. -/
theorem phaseAverage_hessianEstimate (m : ExtremumMap) (d : DitherSignal) (θtilde : ℝ) :
    Dynamics.phaseAverage
      (fun tBar ↦ hessianEstimate d (plantOutput m (inputFromError m d θtilde (tBar / d.omega)))
        (tBar / d.omega)) = m.hStar := by
  rw [show (fun tBar ↦ hessianEstimate d
      (plantOutput m (inputFromError m d θtilde (tBar / d.omega))) (tBar / d.omega)) = fun tBar ↦
        m.hStar + 0 * Real.cos tBar +
        (-2 * m.hStar - 8 * m.qStar / d.amp ^ 2 -
          (4 * m.hStar / d.amp ^ 2) * θtilde ^ 2) * Real.cos (2 * tBar) +
        0 * Real.cos (3 * tBar) + m.hStar * Real.cos (4 * tBar) +
        ((4 * m.hStar / d.amp) * θtilde) * Real.sin tBar + 0 * Real.sin (2 * tBar) +
        (-(4 * m.hStar / d.amp) * θtilde) * Real.sin (3 * tBar) from by
      ext tBar; obtain ⟨h1, h2, h3, h4⟩ := omega_div_cancel d tBar
      rw [hessianEstimate_eq_harmonic, hessianEstimateHarmonic_eq, h1, h2, h3, h4]; ring]
  exact phaseAverage_trigPoly _ _ _ _ _ _ _ _

/-- Exact single-period average of `Ĥ(t)` over `[0, 2 * π / ω]` in original time `t`. -/
theorem periodAverage_hessianEstimate (m : ExtremumMap) (d : DitherSignal) (θtilde : ℝ) :
    Dynamics.periodAverage (ditherPeriod d)
      (fun t ↦ hessianEstimate d (plantOutput m (inputFromError m d θtilde t)) t) = m.hStar := by
  let g : ℝ → ℝ := fun tBar ↦
    hessianEstimate d (plantOutput m (inputFromError m d θtilde (tBar / d.omega))) (tBar / d.omega)
  rw [show (fun t ↦ hessianEstimate d (plantOutput m (inputFromError m d θtilde t)) t) =
      fun t ↦ g (d.omega * t) from by
        ext t; dsimp only [g]; rw [mul_div_cancel_left₀ t d.omega_pos.ne'],
    ditherPeriod_eq_ode, ODE.periodAverage_comp_mul_ditherPeriod d.omega_pos.ne' g]
  exact phaseAverage_hessianEstimate m d θtilde

/-- Exact averaged vector field `F_av(X, e)` (`(eq:mathcalFav_event_siso)`) on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def averagedVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  fastTimeState
    (-(d.amp ^ 2 / 2) * m.hStar * c.gain * X 2 * X 0 - (d.amp ^ 2 / 2) * m.hStar * c.gain * e)
    (-(d.amp ^ 2 / 2) * c.gain * X 2 * m.hStar * X 1 - c.gain * e)
    (c.omegaR * X 2 - c.omegaR * m.hStar * X 2 ^ 2)

/-- Definitional equation for `averagedVectorField`. -/
theorem averagedVectorField_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    averagedVectorField m d c X e = fastTimeState
      (-(d.amp ^ 2 / 2) * m.hStar * c.gain * X 2 * X 0 - (d.amp ^ 2 / 2) * m.hStar * c.gain * e)
      (-(d.amp ^ 2 / 2) * c.gain * X 2 * m.hStar * X 1 - c.gain * e)
      (c.omegaR * X 2 - c.omegaR * m.hStar * X 2 ^ 2) := rfl

/-- Coordinate `0` (`Ĝ_av`) of `averagedVectorField`. -/
@[simp, grind =] theorem averagedVectorField_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    averagedVectorField m d c X e 0 =
      -(d.amp ^ 2 / 2) * m.hStar * c.gain * X 2 * X 0 -
        (d.amp ^ 2 / 2) * m.hStar * c.gain * e := rfl

/-- Coordinate `1` (`θtilde_av`) of `averagedVectorField`. -/
@[simp, grind =] theorem averagedVectorField_one (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    averagedVectorField m d c X e 1 =
      -(d.amp ^ 2 / 2) * c.gain * X 2 * m.hStar * X 1 - c.gain * e := rfl

/-- Coordinate `2` (`Γ_av`) of `averagedVectorField`. -/
@[simp, grind =] theorem averagedVectorField_two (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    averagedVectorField m d c X e 2 = c.omegaR * X 2 - c.omegaR * m.hStar * X 2 ^ 2 := rfl

private lemma proj_averagedField_eq (i : Fin 3) (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c) X e i =
      Dynamics.phaseAverage (fun tBar ↦ fastTimeVectorField m d c tBar X e i) := by
  rw [ODE.BanachPeriodicAveraging.averagedField_def, Dynamics.phaseAverage_def]
  have hint := (continuous_fastTimeVectorField m d c X e).intervalIntegrable
    (μ := volume) 0 (2 * Real.pi)
  have hcomm := (EuclideanSpace.proj i).intervalIntegral_comp_comm hint
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] at hcomm ⊢
  rw [hcomm]

/-- Exact evaluation of `ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi)` on
`(fastTimeVectorField m d c) X e`
(`(eq:mathcalFav_event_siso)` and `(eq:dotHatGav_event_1_siso)`–`(eq:dotGammaAv_event_1_siso)`). -/
theorem averagedField_fastTimeVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c) X e =
      averagedVectorField m d c X e := by
  refine PiLp.ext fun i ↦ ?_; match i with
  | 0 =>
    rw [proj_averagedField_eq 0 m d c X e, averagedVectorField_zero,
      show (fun tBar ↦ fastTimeVectorField m d c tBar X e 0) = fun tBar ↦
        (-(d.amp ^ 2 / 2) * m.hStar * c.gain * X 2 * X 0 -
          (d.amp ^ 2 / 2) * m.hStar * c.gain * e) +
        (d.amp * d.omega * m.qStar + 3 * d.amp ^ 3 * d.omega * m.hStar / 8) * Real.cos tBar +
        (-(d.amp ^ 2 * m.hStar / 2) * (-c.gain * X 2 * X 0 - c.gain * e)) * Real.cos (2 * tBar) +
        (-(3 * d.amp ^ 3 * d.omega * m.hStar / 8)) * Real.cos (3 * tBar) + 0 * Real.cos (4 * tBar) +
        0 * Real.sin tBar + (d.amp ^ 2 * d.omega * m.hStar * X 1) * Real.sin (2 * tBar) +
        0 * Real.sin (3 * tBar) from by
          ext tBar; obtain ⟨h1, h2, h3, _⟩ := omega_div_cancel d tBar
          rw [fastTimeVectorField_zero, gradEstimateLinearDeriv_eq, h1, h2, h3]; ring]
    exact phaseAverage_trigPoly _ _ _ _ _ _ _ _
  | 1 =>
    rw [proj_averagedField_eq 1 m d c X e, averagedVectorField_one,
      show (fun tBar ↦ fastTimeVectorField m d c tBar X e 1) = fun tBar ↦
        (-(d.amp ^ 2 / 2) * c.gain * X 2 * m.hStar * X 1 - c.gain * e) + 0 * Real.cos tBar +
        ((d.amp ^ 2 * m.hStar / 2) * X 1 * c.gain * X 2) * Real.cos (2 * tBar) +
        0 * Real.cos (3 * tBar) + 0 * Real.cos (4 * tBar) +
        (-(d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * c.gain * X 2) * Real.sin tBar +
        0 * Real.sin (2 * tBar) +
        ((d.amp ^ 3 * m.hStar / 8) * c.gain * X 2) * Real.sin (3 * tBar) from by
          ext tBar; obtain ⟨h1, h2, h3, _⟩ := omega_div_cancel d tBar
          rw [fastTimeVectorField_one, gradEstimateLinear_eq, h1, h2, h3]; ring]
    exact phaseAverage_trigPoly _ _ _ _ _ _ _ _
  | 2 =>
    rw [proj_averagedField_eq 2 m d c X e, averagedVectorField_two]
    have hc2 : Continuous (fun tBar ↦ c.omegaR * X 2 ^ 2 *
        hessianEstimate d (plantOutput m (inputFromError m d (X 1) (tBar / d.omega)))
          (tBar / d.omega)) := by
      simp_rw [hessianEstimate_apply, plantOutput_apply, inputFromError_apply]; fun_prop
    rw [show (fun tBar ↦ fastTimeVectorField m d c tBar X e 2) = fun tBar ↦
          c.omegaR * X 2 - c.omegaR * X 2 ^ 2 *
            hessianEstimate d (plantOutput m (inputFromError m d (X 1) (tBar / d.omega)))
              (tBar / d.omega) from by
          ext tBar; rw [fastTimeVectorField_two, riccatiFilterRHS_eq]; ring,
      Dynamics.phaseAverage_sub (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        (hc2.intervalIntegrable 0 (2 * Real.pi)),
      Dynamics.phaseAverage_const, Dynamics.phaseAverage_smul, phaseAverage_hessianEstimate]
    ring

/-- Coordinate `0` of
`ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c) X e`
(`(eq:dotHatGav_event_1_siso)`). -/
@[simp] theorem averagedField_fastTimeVectorField_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c) X e 0 =
      -(d.amp ^ 2 / 2) * m.hStar * c.gain * X 2 * X 0 -
        (d.amp ^ 2 / 2) * m.hStar * c.gain * e := by
  rw [averagedField_fastTimeVectorField, averagedVectorField_zero]

/-- Coordinate `1` of
`ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c) X e`
(`(eq:dotTildeThetaAv_event_1_siso)`). -/
@[simp] theorem averagedField_fastTimeVectorField_one (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c) X e 1 =
      -(d.amp ^ 2 / 2) * c.gain * X 2 * m.hStar * X 1 - c.gain * e := by
  rw [averagedField_fastTimeVectorField, averagedVectorField_one]

/-- Coordinate `2` of
`ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c) X e`
(`(eq:dotGammaAv_event_1_siso)`). -/
@[simp] theorem averagedField_fastTimeVectorField_two (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (X : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c) X e 2 =
      c.omegaR * X 2 - c.omegaR * m.hStar * X 2 ^ 2 := by
  rw [averagedField_fastTimeVectorField, averagedVectorField_two]

/-! ### 2. Averaged Closed-Loop Systems in Original, Error, and Linearized Coordinates -/

/-- Closed-loop averaged system `(eq:dotHatGav_event_1_siso)`–`(eq:dotGammaAv_event_1_siso)` on
`S ⊆ ℝ` in stretched fast time `tBar`, expressed in `(Ĝ_av, θtilde_av, Γ_av)`. -/
def IsAveragedClosedLoopSolOn (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (gHatAv θtildeAv gammaAv eAv : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ tBar ∈ S,
    HasDerivWithinAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
      gammaAv tBar * gHatAv tBar - (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar)
      S tBar ∧
    HasDerivWithinAt θtildeAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gammaAv tBar *
      m.hStar * θtildeAv tBar - (1 / d.omega) * c.gain * eAv tBar) S tBar ∧
    HasDerivWithinAt gammaAv ((c.omegaR / d.omega) * gammaAv tBar -
      (c.omegaR / d.omega) * m.hStar * gammaAv tBar ^ 2) S tBar

/-- Characterization of `IsAveragedClosedLoopSolOn`. -/
@[simp, grind =] theorem isAveragedClosedLoopSolOn_iff (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (gHatAv θtildeAv gammaAv eAv : ℝ → ℝ) (S : Set ℝ) :
    IsAveragedClosedLoopSolOn m d c gHatAv θtildeAv gammaAv eAv S ↔
      ∀ tBar ∈ S,
        HasDerivWithinAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
          gammaAv tBar * gHatAv tBar - (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar)
          S tBar ∧
        HasDerivWithinAt θtildeAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gammaAv tBar *
          m.hStar * θtildeAv tBar - (1 / d.omega) * c.gain * eAv tBar) S tBar ∧
        HasDerivWithinAt gammaAv ((c.omegaR / d.omega) * gammaAv tBar -
          (c.omegaR / d.omega) * m.hStar * gammaAv tBar ^ 2) S tBar := Iff.rfl

/-- Subset monotonicity for `IsAveragedClosedLoopSolOn`. -/
theorem IsAveragedClosedLoopSolOn.mono {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaAv eAv : ℝ → ℝ} {S T : Set ℝ}
    (h : IsAveragedClosedLoopSolOn m d c gHatAv θtildeAv gammaAv eAv T) (hST : S ⊆ T) :
    IsAveragedClosedLoopSolOn m d c gHatAv θtildeAv gammaAv eAv S := fun tBar htBar ↦
  ⟨(h tBar (hST htBar)).1.mono hST, (h tBar (hST htBar)).2.1.mono hST,
    (h tBar (hST htBar)).2.2.mono hST⟩

/-- Equivalence between `IsAveragedClosedLoopSolOn` and the vector-valued averaged ODE
`dX_av/dtBar = (1 / ω) • averagedField (2 * π) (fastTimeVectorField m d c) X_av e_av`. -/
theorem isAveragedClosedLoopSolOn_iff_averagedField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (gHatAv θtildeAv gammaAv eAv : ℝ → ℝ) (S : Set ℝ) :
    IsAveragedClosedLoopSolOn m d c gHatAv θtildeAv gammaAv eAv S ↔
      ∀ tBar ∈ S,
        HasDerivWithinAt (fun s ↦ fastTimeState (gHatAv s) (θtildeAv s) (gammaAv s))
          ((d.omega)⁻¹ •
            ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (fastTimeVectorField m d c)
              (fastTimeState (gHatAv tBar) (θtildeAv tBar) (gammaAv tBar)) (eAv tBar))
          S tBar := by
  constructor
  · intro h tBar htBar; rcases (isAveragedClosedLoopSolOn_iff ..).mp h tBar htBar with ⟨hg, hθ, hγ⟩
    let b0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let b1 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let b2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    rw [show (fun s ↦ fastTimeState (gHatAv s) (θtildeAv s) (gammaAv s)) =
        fun s ↦ gHatAv s • b0 + θtildeAv s • b1 + gammaAv s • b2 from by
      ext s i; fin_cases i <;> simp [b0, b1, b2]]
    refine ((hg.smul_const b0).add (hθ.smul_const b1)).add (hγ.smul_const b2) |>.congr_deriv ?_
    ext i; fin_cases i <;> · simp [b0, b1, b2]; ring
  · intro h; refine (isAveragedClosedLoopSolOn_iff ..).mpr fun tBar htBar ↦ ?_
    have hv := h tBar htBar
    have hproj (i : Fin 3) := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt tBar hv
    refine ⟨(hproj 0).congr_deriv ?_, (hproj 1).congr_deriv ?_, (hproj 2).congr_deriv ?_⟩ <;>
      · simp [smul_eq_mul]; ring

/-- Nonlinear averaged closed-loop system `(eq:dotHatGav_20250115_1_siso)`–
`(eq:dotTildeGamma_20250115_1_siso)` on `S ⊆ ℝ` in the inverse-Hessian error coordinate
`Γtilde_av = Γ_av - 1 / H^*`. -/
def IsNonlinearAveragedSolOn (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ tBar ∈ S,
    HasDerivWithinAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv tBar -
      (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar -
      (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaTildeAv tBar * gHatAv tBar)
      S tBar ∧
    HasDerivWithinAt θtildeAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv tBar -
      (1 / d.omega) * c.gain * eAv tBar -
      (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar * gammaTildeAv tBar * θtildeAv tBar)
      S tBar ∧
    HasDerivWithinAt gammaTildeAv (-(c.omegaR / d.omega) * gammaTildeAv tBar -
      (c.omegaR / d.omega) * m.hStar * gammaTildeAv tBar ^ 2) S tBar

/-- Characterization of `IsNonlinearAveragedSolOn`. -/
@[simp, grind =] theorem isNonlinearAveragedSolOn_iff (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ) (S : Set ℝ) :
    IsNonlinearAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv S ↔
      ∀ tBar ∈ S,
        HasDerivWithinAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv tBar -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaTildeAv tBar * gHatAv tBar)
          S tBar ∧
        HasDerivWithinAt θtildeAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv tBar -
          (1 / d.omega) * c.gain * eAv tBar -
          (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar * gammaTildeAv tBar * θtildeAv tBar)
          S tBar ∧
        HasDerivWithinAt gammaTildeAv (-(c.omegaR / d.omega) * gammaTildeAv tBar -
          (c.omegaR / d.omega) * m.hStar * gammaTildeAv tBar ^ 2) S tBar := Iff.rfl

/-- Subset monotonicity for `IsNonlinearAveragedSolOn`. -/
theorem IsNonlinearAveragedSolOn.mono {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ} {S T : Set ℝ}
    (h : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv T) (hST : S ⊆ T) :
    IsNonlinearAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv S := fun tBar htBar ↦
  ⟨(h tBar (hST htBar)).1.mono hST, (h tBar (hST htBar)).2.1.mono hST,
    (h tBar (hST htBar)).2.2.mono hST⟩

/-- Exact equivalence between `(Ĝ_av, θtilde_av, Γ_av)` solving
`(eq:dotHatGav_event_1_siso)`–`(eq:dotGammaAv_event_1_siso)` and `(Ĝ_av, θtilde_av, Γtilde_av)`
with `Γtilde_av = Γ_av - 1 / H^*` (`(eq:GammaTilde_v1)`) solving
`(eq:dotHatGav_20250115_1_siso)`–`(eq:dotTildeGamma_20250115_1_siso)`. -/
theorem isAveragedClosedLoopSolOn_iff_isNonlinearAveragedSolOn
    (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (gHatAv θtildeAv gammaAv eAv : ℝ → ℝ) (S : Set ℝ) :
    IsAveragedClosedLoopSolOn m d c gHatAv θtildeAv gammaAv eAv S ↔
      IsNonlinearAveragedSolOn m d c gHatAv θtildeAv
        (fun tBar ↦ gammaAv tBar - 1 / m.hStar) eAv S := by
  have hH : m.hStar ≠ 0 := m.hStar_ne
  simp only [isAveragedClosedLoopSolOn_iff, isNonlinearAveragedSolOn_iff]
  refine forall₂_congr fun tBar _ ↦ ?_
  have h1 : -(d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaAv tBar * gHatAv tBar -
      (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar =
      -(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv tBar -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * (gammaAv tBar - 1 / m.hStar) *
          gHatAv tBar := by field_simp [hH]; ring
  have h2 : -(d.amp ^ 2 / (2 * d.omega)) * c.gain * gammaAv tBar * m.hStar * θtildeAv tBar -
      (1 / d.omega) * c.gain * eAv tBar =
      -(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv tBar - (1 / d.omega) * c.gain * eAv tBar -
        (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar * (gammaAv tBar - 1 / m.hStar) *
          θtildeAv tBar := by field_simp [hH]; ring
  have h3 : (c.omegaR / d.omega) * gammaAv tBar -
      (c.omegaR / d.omega) * m.hStar * gammaAv tBar ^ 2 =
      -(c.omegaR / d.omega) * (gammaAv tBar - 1 / m.hStar) -
        (c.omegaR / d.omega) * m.hStar * (gammaAv tBar - 1 / m.hStar) ^ 2 := by
    field_simp [hH]; ring
  exact ⟨fun ⟨hg, hθ, hγ⟩ ↦
      ⟨hg.congr_deriv h1, hθ.congr_deriv h2, (hγ.sub_const (1 / m.hStar)).congr_deriv h3⟩,
    fun ⟨hg, hθ, hγ⟩ ↦ ⟨hg.congr_deriv h1.symm, hθ.congr_deriv h2.symm,
      by simpa only [sub_add_cancel] using (hγ.add_const (1 / m.hStar)).congr_deriv h3.symm⟩⟩

/-- Linearized averaged closed-loop system `(eq:dotHatGav_20250115_2_siso)`–
`(eq:dotTildeGamma_20250115_2_siso)` on `S ⊆ ℝ` around the equilibrium `(0, 0, 0)`. -/
def IsLinearizedAveragedSolOn (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ tBar ∈ S,
    HasDerivWithinAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv tBar -
      (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar) S tBar ∧
    HasDerivWithinAt θtildeAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv tBar -
      (1 / d.omega) * c.gain * eAv tBar) S tBar ∧
    HasDerivWithinAt gammaTildeAv (-(c.omegaR / d.omega) * gammaTildeAv tBar) S tBar

/-- Characterization of `IsLinearizedAveragedSolOn`. -/
@[simp, grind =] theorem isLinearizedAveragedSolOn_iff (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ) (S : Set ℝ) :
    IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv S ↔
      ∀ tBar ∈ S,
        HasDerivWithinAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv tBar -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar) S tBar ∧
        HasDerivWithinAt θtildeAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv tBar -
          (1 / d.omega) * c.gain * eAv tBar) S tBar ∧
        HasDerivWithinAt gammaTildeAv (-(c.omegaR / d.omega) * gammaTildeAv tBar) S tBar := Iff.rfl

/-- Subset monotonicity for `IsLinearizedAveragedSolOn`. -/
theorem IsLinearizedAveragedSolOn.mono {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ} {S T : Set ℝ}
    (h : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv T) (hST : S ⊆ T) :
    IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv S := fun tBar htBar ↦
  ⟨(h tBar (hST htBar)).1.mono hST, (h tBar (hST htBar)).2.1.mono hST,
    (h tBar (hST htBar)).2.2.mono hST⟩

/-- At the exact inverse-Hessian equilibrium `Γtilde_av ≡ 0` (`Γ_av ≡ 1 / H^*`), the nonlinear and
linearized averaged systems coincide identically. -/
theorem isNonlinearAveragedSolOn_zero_iff_isLinearizedAveragedSolOn
    (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (gHatAv θtildeAv eAv : ℝ → ℝ) (S : Set ℝ) :
    IsNonlinearAveragedSolOn m d c gHatAv θtildeAv 0 eAv S ↔
      IsLinearizedAveragedSolOn m d c gHatAv θtildeAv 0 eAv S := by
  simp [isNonlinearAveragedSolOn_iff, isLinearizedAveragedSolOn_iff]

/-- Equivalence between `Ĝ_av = (a^2 * H^* / 2) * θtilde_av` (`(eq:hatGav_event_1_siso)`) and
`θtilde_av = (2 / (a^2 * H^*)) * Ĝ_av` (`(eq:tildeThetaAv_event_1_siso)`). -/
theorem gradAvg_eq_iff_thetaTildeAvg_eq (m : ExtremumMap) (d : DitherSignal) (gHat θtilde : ℝ) :
    gHat = (d.amp ^ 2 * m.hStar / 2) * θtilde ↔ θtilde = (2 / (d.amp ^ 2 * m.hStar)) * gHat := by
  have ha : d.amp ≠ 0 := d.amp_pos.ne'; have hH : m.hStar ≠ 0 := m.hStar_ne
  constructor <;> intro h <;> rw [h] <;> field_simp [ha, hH]

private lemma mem_nhdsWithin_Ici_of_Ico {a b s : ℝ} (hs : s ∈ Set.Ico a b) :
    Set.Ico a b ∈ 𝓝[≥] s := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio b, IsOpen.mem_nhds isOpen_Iio hs.2, fun y hy ↦ ⟨hs.1.trans hy.2, hy.1⟩⟩

private lemma hasDerivWithinAt_Ici_of_Ico {f : ℝ → ℝ} {f' T_end s : ℝ}
    (hs : s ∈ Set.Ico 0 T_end) (hf : HasDerivWithinAt f f' (Set.Ico 0 T_end) s) :
    HasDerivWithinAt f f' (Set.Ici s) s :=
  (hf.mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico hs)).mono (fun _ hy ↦ hy)

private lemma eqOn_zero_of_hasDerivWithinAt_mul_Ico {z r : ℝ → ℝ} {T_end : ℝ}
    (hz_cont : ContinuousOn z (Set.Ico 0 T_end))
    (hzd : ∀ s ∈ Set.Ico 0 T_end, HasDerivWithinAt z (r s * z s) (Set.Ico 0 T_end) s)
    (hr_cont : ContinuousOn r (Set.Ico 0 T_end)) (hz0 : z 0 = 0) :
    ∀ t ∈ Set.Ico 0 T_end, z t = 0 := by
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T_end := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hV_deriv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun u ↦ z u ^ 2) (2 * r s * z s ^ 2) (Set.Ici s) s := fun s hs ↦
    ((hasDerivWithinAt_Ici_of_Ico (hsub (Set.Ico_subset_Icc_self hs))
      (hzd s (hsub (Set.Ico_subset_Icc_self hs)))).pow 2).congr_deriv (by ring)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.image_of_continuousOn ((hr_cont.mono hsub).const_mul 2)).bddAbove
  let M : ℝ := max M₀ 0
  have hV_le : ∀ s ∈ Set.Ico 0 t, 2 * r s * z s ^ 2 ≤ -(-M) * (z s ^ 2) := fun s hs ↦ by
    have hrs : 2 * r s ≤ M := (hM₀ ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩).trans (le_max_left M₀ 0)
    rw [neg_neg]; exact mul_le_mul_of_nonneg_right hrs (sq_nonneg _)
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (ContinuousOn.pow (hz_cont.mono hsub) 2) hV_deriv hV_le ⟨ht.1, le_rfl⟩
  dsimp only [Pi.pow_apply] at hbound; rw [hz0, zero_pow (by decide), zero_mul] at hbound
  exact sq_eq_zero_iff.mp (le_antisymm hbound (sq_nonneg _))

/-- Consistency of `(eq:hatGav_event_1_siso)` along trajectories of the linearized averaged system
on `[0, T_end)`: if `Ĝ_av(0) = (a^2 * H^* / 2) * θtilde_av(0)`, then
`Ĝ_av(tBar) = (a^2 * H^* / 2) * θtilde_av(tBar)` for all `tBar ∈ [0, T_end)`. -/
theorem eqOn_gradAvg_of_isLinearizedAveragedSolOn {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ} {T_end : ℝ}
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv (Set.Ico 0 T_end))
    (h0 : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0) :
    ∀ tBar ∈ Set.Ico 0 T_end, gHatAv tBar = (d.amp ^ 2 * m.hStar / 2) * θtildeAv tBar :=
  fun tBar htBar ↦ sub_eq_zero.mp (eqOn_zero_of_hasDerivWithinAt_mul_Ico
    (r := fun _ ↦ -(d.amp ^ 2 / (2 * d.omega)) * c.gain)
    (fun s hs ↦ (hsol s hs).1.continuousWithinAt.sub
      ((hsol s hs).2.1.continuousWithinAt.const_mul (d.amp ^ 2 * m.hStar / 2)))
    (fun s hs ↦
      ((hsol s hs).1.sub ((hsol s hs).2.1.const_mul (d.amp ^ 2 * m.hStar / 2))).congr_deriv
        (by dsimp; ring))
    continuousOn_const (by simp [h0]) tBar htBar)

/-- Consistency of `(eq:hatGav_event_1_siso)` along trajectories of the nonlinear averaged system
on `[0, T_end)`: if `Ĝ_av(0) = (a^2 * H^* / 2) * θtilde_av(0)`, then
`Ĝ_av(tBar) = (a^2 * H^* / 2) * θtilde_av(tBar)` for all `tBar ∈ [0, T_end)`. -/
theorem eqOn_gradAvg_of_isNonlinearAveragedSolOn {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ} {T_end : ℝ}
    (hsol : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv (Set.Ico 0 T_end))
    (h0 : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0) :
    ∀ tBar ∈ Set.Ico 0 T_end, gHatAv tBar = (d.amp ^ 2 * m.hStar / 2) * θtildeAv tBar :=
  fun tBar htBar ↦ sub_eq_zero.mp (eqOn_zero_of_hasDerivWithinAt_mul_Ico
    (r := fun s ↦ -(d.amp ^ 2 / (2 * d.omega)) * c.gain * (1 + m.hStar * gammaTildeAv s))
    (fun s hs ↦ (hsol s hs).1.continuousWithinAt.sub
      ((hsol s hs).2.1.continuousWithinAt.const_mul (d.amp ^ 2 * m.hStar / 2)))
    (fun s hs ↦
      ((hsol s hs).1.sub ((hsol s hs).2.1.const_mul (d.amp ^ 2 * m.hStar / 2))).congr_deriv
        (by dsimp; ring))
    (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul (fun s hs ↦ (hsol s hs).2.2.continuousWithinAt))))
    (by simp [h0]) tBar htBar)

/-! ### 3. Closed-Form Riccati Solution and Global Stability vs Finite-Time Blowup Dichotomy -/

/-- Exact closed-form solution of the averaged Riccati ODE `Γ' = ω_r * Γ - ω_r * H^* * Γ^2`
with initial value `Γ(0) = γ₀`:
`Γ(t) = γ₀ * exp (ω_r * t) / (1 + H^* * γ₀ * (exp (ω_r * t) - 1))`. -/
noncomputable def riccatiAvgExact (hStar omegaR gamma0 t : ℝ) : ℝ :=
  gamma0 * Real.exp (omegaR * t) / (1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1))

/-- Definitional equation for `riccatiAvgExact`. -/
theorem riccatiAvgExact_def (hStar omegaR gamma0 : ℝ) :
    riccatiAvgExact hStar omegaR gamma0 = fun t ↦
      gamma0 * Real.exp (omegaR * t) / (1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1)) := rfl

/-- Initial value `riccatiAvgExact hStar omegaR gamma0 0 = gamma0`. -/
@[simp, grind =] theorem riccatiAvgExact_zero (hStar omegaR gamma0 : ℝ) :
    riccatiAvgExact hStar omegaR gamma0 0 = gamma0 := by simp [riccatiAvgExact]

/-- Exact closed-form inverse-Hessian estimation error
`Γtilde(t) = riccatiAvgExact(t) - 1 / H^*`. -/
noncomputable def riccatiErrExact (hStar omegaR gamma0 t : ℝ) : ℝ :=
  riccatiAvgExact hStar omegaR gamma0 t - 1 / hStar

/-- Definitional equation for `riccatiErrExact`. -/
theorem riccatiErrExact_def (hStar omegaR gamma0 : ℝ) :
    riccatiErrExact hStar omegaR gamma0 = fun t ↦
      riccatiAvgExact hStar omegaR gamma0 t - 1 / hStar := rfl

/-- Initial value `riccatiErrExact hStar omegaR gamma0 0 = gamma0 - 1 / hStar`. -/
@[simp, grind =] theorem riccatiErrExact_zero (hStar omegaR gamma0 : ℝ) :
    riccatiErrExact hStar omegaR gamma0 0 = gamma0 - 1 / hStar := by simp [riccatiErrExact]

/-- Global denominator lower bound for `0 < H^* * γ₀`, `0 < ω_r`, and `0 ≤ t`:
`min 1 (H^* * γ₀) ≤ 1 + H^* * γ₀ * (exp (ω_r * t) - 1)`. -/
theorem riccatiAvgDenom_ge_min {hStar omegaR gamma0 t : ℝ}
    (hpos : 0 < hStar * gamma0) (hω : 0 < omegaR) (ht : 0 ≤ t) :
    min 1 (hStar * gamma0) ≤ 1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1) := by
  have hexp : 1 ≤ Real.exp (omegaR * t) := Real.one_le_exp (mul_nonneg hω.le ht)
  exact (min_le_left 1 (hStar * gamma0)).trans (by nlinarith [sub_nonneg.mpr hexp])

/-- Strict positivity of the Riccati denominator for all `t ≥ 0` whenever `0 < H^* * γ₀` and
`0 < ω_r` (global non-explosion). -/
theorem riccatiAvgDenom_pos {hStar omegaR gamma0 t : ℝ}
    (hpos : 0 < hStar * gamma0) (hω : 0 < omegaR) (ht : 0 ≤ t) :
    0 < 1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1) :=
  (lt_min zero_lt_one hpos).trans_le (riccatiAvgDenom_ge_min hpos hω ht)

/-- Pointwise derivative of `riccatiAvgExact` wherever its denominator is nonzero. -/
theorem hasDerivAt_riccatiAvgExact_of_ne_zero {hStar omegaR gamma0 t : ℝ}
    (hden : 1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1) ≠ 0) :
    HasDerivAt (riccatiAvgExact hStar omegaR gamma0)
      (omegaR * riccatiAvgExact hStar omegaR gamma0 t -
        omegaR * hStar * riccatiAvgExact hStar omegaR gamma0 t ^ 2) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (omegaR * s)) (omegaR * Real.exp (omegaR * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul omegaR).exp
  change HasDerivAt (fun s ↦ gamma0 * Real.exp (omegaR * s) /
    (1 + hStar * gamma0 * (Real.exp (omegaR * s) - 1))) _ t
  refine ((hexp.const_mul gamma0).div
    (((hexp.sub_const 1).const_mul (hStar * gamma0)).const_add 1) hden).congr_deriv ?_
  dsimp [riccatiAvgExact]; field_simp [hden]

/-- Global ODE verification: when `0 < H^* * γ₀` and `0 < ω_r`, `riccatiAvgExact` solves
`Γ'(t) = ω_r * Γ(t) - ω_r * H^* * Γ(t)^2` for all `t ≥ 0`. -/
theorem hasDerivAt_riccatiAvgExact {hStar omegaR gamma0 t : ℝ}
    (hpos : 0 < hStar * gamma0) (hω : 0 < omegaR) (ht : 0 ≤ t) :
    HasDerivAt (riccatiAvgExact hStar omegaR gamma0)
      (omegaR * riccatiAvgExact hStar omegaR gamma0 t -
        omegaR * hStar * riccatiAvgExact hStar omegaR gamma0 t ^ 2) t :=
  hasDerivAt_riccatiAvgExact_of_ne_zero (riccatiAvgDenom_pos hpos hω ht).ne'

/-- Global ODE verification for `riccatiErrExact` on `[0, ∞)` when `0 < H^* * γ₀` and `0 < ω_r`. -/
theorem hasDerivAt_riccatiErrExact {hStar omegaR gamma0 t : ℝ}
    (hpos : 0 < hStar * gamma0) (hω : 0 < omegaR) (ht : 0 ≤ t) :
    HasDerivAt (riccatiErrExact hStar omegaR gamma0)
      (-omegaR * riccatiErrExact hStar omegaR gamma0 t -
        omegaR * hStar * riccatiErrExact hStar omegaR gamma0 t ^ 2) t := by
  have hH : hStar ≠ 0 := left_ne_zero_of_mul hpos.ne'
  change HasDerivAt (fun s ↦ riccatiAvgExact hStar omegaR gamma0 s - 1 / hStar) _ t
  refine ((hasDerivAt_riccatiAvgExact hpos hω ht).sub_const (1 / hStar)).congr_deriv ?_
  dsimp [riccatiErrExact]; field_simp [hH]; ring

/-- `riccatiAvgExact` solves the constant-Hessian Riccati filter ODE on `Set.Ici 0`. -/
theorem isRiccatiFilterSolOn_riccatiAvgExact (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) {gamma0 : ℝ} (hpos : 0 < m.hStar * gamma0) :
    IsRiccatiFilterSolOn (c.omegaR / d.omega) (fun _ ↦ m.hStar)
      (riccatiAvgExact m.hStar (c.omegaR / d.omega) gamma0) (Set.Ici 0) :=
  fun _ htBar ↦ riccatiFilterRHS_eq _ _ _ ▸
    (hasDerivAt_riccatiAvgExact hpos (div_pos c.omegaR_pos d.omega_pos) htBar).hasDerivWithinAt

/-- Exact decaying-exponential representation of `riccatiErrExact`:
`Γtilde(t) = (γ₀ - 1 / H^*) * exp (-ω_r * t) /`
`(1 + H^* * (γ₀ - 1 / H^*) * (1 - exp (-ω_r * t)))`. -/
theorem riccatiErrExact_eq_neg_exp {hStar omegaR gamma0 t : ℝ}
    (hpos : 0 < hStar * gamma0) (hω : 0 < omegaR) (ht : 0 ≤ t) :
    riccatiErrExact hStar omegaR gamma0 t =
      (gamma0 - 1 / hStar) * Real.exp (-omegaR * t) /
        (1 + hStar * (gamma0 - 1 / hStar) * (1 - Real.exp (-omegaR * t))) := by
  have hH : hStar ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hden1 : 1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1) ≠ 0 :=
    (riccatiAvgDenom_pos hpos hω ht).ne'
  have hexp_mul : Real.exp (omegaR * t) * Real.exp (-omegaR * t) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hden2 : 1 + hStar * (gamma0 - 1 / hStar) * (1 - Real.exp (-omegaR * t)) =
      Real.exp (-omegaR * t) * (1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1)) := by
    rw [show 1 + hStar * (gamma0 - 1 / hStar) * (1 - Real.exp (-omegaR * t)) =
        Real.exp (-omegaR * t) + hStar * gamma0 *
          (Real.exp (omegaR * t) * Real.exp (-omegaR * t) - Real.exp (-omegaR * t)) by
      rw [hexp_mul]; field_simp [hH]; ring]
    ring
  rw [show riccatiErrExact hStar omegaR gamma0 t =
      (gamma0 - 1 / hStar) / (1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1)) from by
    dsimp [riccatiErrExact, riccatiAvgExact]
    rw [div_sub_div _ _ hden1 hH, div_eq_div_iff (mul_ne_zero hden1 hH) hden1]
    field_simp [hH]; ring,
    ← mul_div_mul_right _ _ (Real.exp_ne_zero (-omegaR * t)),
    mul_comm (1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1)), ← hden2]

/-- Convex-combination denominator lower bound for `riccatiErrExact` on `[0, ∞)`:
`min 1 (H^* * γ₀) ≤ 1 + H^* * (γ₀ - 1 / H^*) * (1 - exp (-ω_r * t))`. -/
theorem riccatiErrDenom_ge_min {hStar omegaR gamma0 t : ℝ}
    (hpos : 0 < hStar * gamma0) (hω : 0 < omegaR) (ht : 0 ≤ t) :
    min 1 (hStar * gamma0) ≤ 1 + hStar * (gamma0 - 1 / hStar) * (1 - Real.exp (-omegaR * t)) := by
  have hH : hStar ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hexp_nn : 0 ≤ Real.exp (-omegaR * t) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-omegaR * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) ht)
  rw [show 1 + hStar * (gamma0 - 1 / hStar) * (1 - Real.exp (-omegaR * t)) =
      Real.exp (-omegaR * t) * 1 + (1 - Real.exp (-omegaR * t)) * (hStar * gamma0) by
    field_simp [hH]; ring]
  linarith [mul_le_mul_of_nonneg_left (min_le_left 1 (hStar * gamma0)) hexp_nn,
    mul_le_mul_of_nonneg_left (min_le_right 1 (hStar * gamma0)) (sub_nonneg.mpr hexp_le)]

/-- Global exponential decay bound for `riccatiErrExact` on `[0, ∞)`:
`|Γtilde(t)| ≤ max 1 (H^* * γ₀)⁻¹ * |γ₀ - 1 / H^*| * exp (-ω_r * t)`. -/
theorem abs_riccatiErrExact_le {hStar omegaR gamma0 t : ℝ}
    (hpos : 0 < hStar * gamma0) (hω : 0 < omegaR) (ht : 0 ≤ t) :
    |riccatiErrExact hStar omegaR gamma0 t| ≤
      max 1 (hStar * gamma0)⁻¹ * |gamma0 - 1 / hStar| * Real.exp (-omegaR * t) := by
  rw [riccatiErrExact_eq_neg_exp hpos hω ht, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos (-omegaR * t))]
  have hinv_le : |1 + hStar * (gamma0 - 1 / hStar) * (1 - Real.exp (-omegaR * t))|⁻¹ ≤
      max 1 (hStar * gamma0)⁻¹ := by
    have h1 := inv_anti₀ (lt_min zero_lt_one hpos)
      ((riccatiErrDenom_ge_min hpos hω ht).trans (le_abs_self _))
    have h2 : (min 1 (hStar * gamma0))⁻¹ = max 1 (hStar * gamma0)⁻¹ := by
      rcases le_total 1 (hStar * gamma0) with h | h
      · rw [min_eq_left h, inv_one, max_eq_left (inv_le_one_of_one_le₀ h)]
      · rw [min_eq_right h, max_eq_right (one_le_inv₀ hpos |>.mpr h)]
    exact h1.trans_eq h2
  rw [div_eq_mul_inv, mul_comm _ (|1 + _ * _ * _|⁻¹), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)) (Real.exp_pos _).le

/-- Sharpness counterexample for the transient pre-factor on `|Γ(t) - 1 / H^*|`: when
`H^* = 1`, `ω_r = 1`, and `γ₀ = 1 / 2` (so `0 < H^* * γ₀ < 1`), `|riccatiErrExact 1 1 (1/2) t| >
exp(-t) * |1/2 - 1|` for all `t > 0`, proving that the pre-factor `max 1 (H^* * γ₀)⁻¹` in
`abs_riccatiErrExact_le` cannot be dropped to `1`. -/
theorem nonlinear_riccati_requires_prefactor {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) * |(1 / 2 : ℝ) - 1 / 1| < |riccatiErrExact 1 1 (1 / 2) t| := by
  rw [riccatiErrExact_eq_neg_exp (by norm_num) (by norm_num) ht.le, neg_one_mul, one_mul, div_one,
    show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hden_pos : 0 < 1 + -(1 / 2 : ℝ) * (1 - Real.exp (-t)) := by linarith
  have hden_lt : 1 + -(1 / 2 : ℝ) * (1 - Real.exp (-t)) < 1 := by linarith
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos hexp_pos, abs_of_pos hden_pos, mul_comm (Real.exp (-t)) (1 / 2)]
  exact (lt_div_iff₀ hden_pos).mpr (by nlinarith)

/-- Sharp `L¹` transient integral bound on `[0, t]` (`t ≥ 0`): whenever `|H^* * γ₀ - 1| ≤ δ` with
`δ < 1` and `0 < ω_r`,
`∫ s in 0..t, |H^* * riccatiErrExact H^* ω_r γ₀ s| ≤ (δ / (1 - δ)) / ω_r`. -/
theorem integral_abs_hStar_mul_riccatiErrExact_le {hStar omegaR gamma0 δ t : ℝ}
    (hδ : |hStar * gamma0 - 1| ≤ δ) (hδ1 : δ < 1) (hω : 0 < omegaR) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, |hStar * riccatiErrExact hStar omegaR gamma0 s| ≤
      (δ / (1 - δ)) / omegaR := by
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans hδ
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hpos : 0 < hStar * gamma0 := by linarith [(abs_le.mp hδ).1]
  have hH : hStar ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
      |hStar * riccatiErrExact hStar omegaR gamma0 s| ≤ (δ / (1 - δ)) * Real.exp (-omegaR * s) := by
    intro s hs; rw [riccatiErrExact_eq_neg_exp hpos hω hs.1]
    rw [show hStar * ((gamma0 - 1 / hStar) * Real.exp (-omegaR * s) /
        (1 + hStar * (gamma0 - 1 / hStar) * (1 - Real.exp (-omegaR * s)))) =
        (hStar * gamma0 - 1) * Real.exp (-omegaR * s) /
          (1 + (hStar * gamma0 - 1) * (1 - Real.exp (-omegaR * s))) by field_simp [hH],
      abs_div, abs_mul, abs_of_pos (Real.exp_pos (-omegaR * s))]
    have hexp_pos : 0 < Real.exp (-omegaR * s) := Real.exp_pos _
    have h1s_nn : 0 ≤ 1 - Real.exp (-omegaR * s) := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) hs.1))
    have hprod_le : |(hStar * gamma0 - 1) * (1 - Real.exp (-omegaR * s))| ≤ δ := by
      rw [abs_mul, abs_of_nonneg h1s_nn]
      exact (mul_le_mul_of_nonneg_right hδ h1s_nn).trans
        (mul_le_of_le_one_right hδ_nn (sub_le_self 1 hexp_pos.le))
    have hden_abs : 1 - δ ≤ |1 + (hStar * gamma0 - 1) * (1 - Real.exp (-omegaR * s))| :=
      (by linarith [(abs_le.mp hprod_le).1] :
        1 - δ ≤ 1 + (hStar * gamma0 - 1) * (1 - Real.exp (-omegaR * s))).trans (le_abs_self _)
    rw [show (δ / (1 - δ)) * Real.exp (-omegaR * s) = δ * Real.exp (-omegaR * s) / (1 - δ) by ring]
    exact div_le_div₀ (mul_nonneg hδ_nn hexp_pos.le)
      (mul_le_mul_of_nonneg_right hδ hexp_pos.le) h1δ_pos hden_abs
  have hf_cont : ContinuousOn
      (fun s ↦ |hStar * riccatiErrExact hStar omegaR gamma0 s|) (Set.Icc 0 t) :=
    ContinuousOn.abs (ContinuousOn.mul continuousOn_const
      (ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
        (riccatiAvgDenom_pos hpos hω hs.1).ne') continuousOn_const))
  have hmono := intervalIntegral.integral_mono_on ht
    (hf_cont.intervalIntegrable_of_Icc (μ := volume) ht)
    ((by fun_prop : ContinuousOn (fun s ↦ (δ / (1 - δ)) * Real.exp (-omegaR * s))
      (Set.Icc 0 t)).intervalIntegrable_of_Icc (μ := volume) ht) hpt
  have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (-omegaR * s) =
      (1 - Real.exp (-omegaR * t)) / omegaR := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((((hasDerivAt_id' s).const_mul (-omegaR)).exp.div_const omegaR).neg).congr_deriv
        (by simp only [mul_one]; field_simp [hω.ne']))
      ((by fun_prop : ContinuousOn (fun s ↦ Real.exp (-omegaR * s)) (Set.Icc 0 t)
        ).intervalIntegrable_of_Icc (μ := volume) ht)]
    dsimp; rw [mul_zero, Real.exp_zero]; ring
  rw [intervalIntegral.integral_const_mul, hexp_int] at hmono
  refine hmono.trans ?_
  rw [show (δ / (1 - δ)) / omegaR = (δ / (1 - δ)) * (1 / omegaR) by ring]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-omegaR * t)]) hω.le)
    (div_nonneg hδ_nn h1δ_pos.le)

/-- Fundamental bilinear invariant
`Γ(t) * (1 + H^* * γ₀ * (exp (ω_r * t) - 1)) = γ₀ * exp (ω_r * t)`
satisfied by every solution of `Γ' = ω_r * Γ - ω_r * H^* * Γ^2` on `[0, T]` with `Γ(0) = γ₀`. -/
theorem riccati_sol_mul_denom_eq {hStar omegaR gamma0 T : ℝ} (hT : 0 ≤ T)
    {Γ : ℝ → ℝ} (hΓ0 : Γ 0 = gamma0)
    (hΓ : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt Γ (omegaR * Γ t - omegaR * hStar * Γ t ^ 2) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T,
      Γ t * (1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1)) =
        gamma0 * Real.exp (omegaR * t) := by
  let D : ℝ → ℝ := fun s ↦ 1 + hStar * gamma0 * (Real.exp (omegaR * s) - 1)
  let F : ℝ → ℝ := fun s ↦ Γ s * D s - gamma0 * Real.exp (omegaR * s)
  have hΓ_cont : ContinuousOn Γ (Set.Icc 0 T) := fun s hs ↦ (hΓ s hs).continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := (hΓ_cont.mul (by fun_prop)).sub (by fun_prop)
  have hFd : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt F ((omegaR * (1 - hStar * Γ s)) * F s) (Set.Ico 0 T) s := fun s hs ↦ by
    have hΓs := (hΓ s (Set.Ico_subset_Icc_self hs)).mono Set.Ico_subset_Icc_self
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (omegaR * u))
        (omegaR * Real.exp (omegaR * s)) (Set.Ico 0 T) s :=
      (((hasDerivAt_id' s).const_mul omegaR).exp.hasDerivWithinAt).congr_deriv
        (by simp only [mul_one]; ring)
    refine ((hΓs.mul (((hexp.sub_const 1).const_mul (hStar * gamma0)).const_add 1)).sub
      (hexp.const_mul gamma0)).congr_deriv ?_; dsimp [F, D]; ring
  have hF0 : F 0 = 0 := by simp [F, D, hΓ0]
  have hzero := eqOn_zero_of_hasDerivWithinAt_mul_Ico
    (hF_cont.mono Set.Ico_subset_Icc_self) hFd
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul
      (hΓ_cont.mono Set.Ico_subset_Icc_self)))) hF0
  intro t ht
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · rw [ht_eq]
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact sub_eq_zero.mp hF0
    · have hne : (𝓝[Set.Ico 0 T] T).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hT_pos]; infer_instance
      exact sub_eq_zero.mp (tendsto_nhds_unique
        ((hF_cont T ⟨hT, le_rfl⟩).mono Set.Ico_subset_Icc_self)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hzero s hs).symm)))
  · exact sub_eq_zero.mp (hzero t ⟨ht.1, ht_lt⟩)

/-- Global uniqueness of the Riccati trajectory on `[0, ∞)` when `0 < H^* * γ₀` and `0 < ω_r`. -/
theorem eq_riccatiAvgExact_of_hasDerivWithinAt {hStar omegaR gamma0 : ℝ}
    (hpos : 0 < hStar * gamma0) (hω : 0 < omegaR) {Γ : ℝ → ℝ} (hΓ0 : Γ 0 = gamma0)
    (hΓ : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt Γ (omegaR * Γ t - omegaR * hStar * Γ t ^ 2) (Set.Ici 0) t) :
    ∀ t ≥ 0, Γ t = riccatiAvgExact hStar omegaR gamma0 t := fun t ht ↦ by
  dsimp [riccatiAvgExact]; rw [eq_div_iff (riccatiAvgDenom_pos hpos hω ht).ne']
  exact riccati_sol_mul_denom_eq ht hΓ0
    (fun s hs ↦ (hΓ s hs.1).mono Set.Icc_subset_Ici_self) t ⟨ht, le_rfl⟩

/-- **Finite-time Riccati blowup dichotomy**: whenever `H^* * γ₀ < 0` and `ω_r > 0`, let
`t_blow := ω_r⁻¹ * log (1 - (H^* * γ₀)⁻¹) > 0`. Then no trajectory `Γ` with `Γ(0) = γ₀` solves
`Γ'(t) = ω_r * Γ(t) - ω_r * H^* * Γ(t)^2` on `[0, t_blow]`. -/
theorem riccati_finite_time_blowup {hStar omegaR gamma0 : ℝ}
    (hneg : hStar * gamma0 < 0) (hω : 0 < omegaR) :
    let tBlow : ℝ := omegaR⁻¹ * Real.log (1 - (hStar * gamma0)⁻¹)
    0 < tBlow ∧
      ¬ ∃ Γ : ℝ → ℝ, Γ 0 = gamma0 ∧
        ∀ t ∈ Set.Icc 0 tBlow,
          HasDerivWithinAt Γ (omegaR * Γ t - omegaR * hStar * Γ t ^ 2) (Set.Icc 0 tBlow) t := by
  intro tBlow
  have harg_gt : 1 < 1 - (hStar * gamma0)⁻¹ := by linarith [inv_neg''.mpr hneg]
  have htBlow_pos : 0 < tBlow := mul_pos (inv_pos.mpr hω) (Real.log_pos harg_gt)
  refine ⟨htBlow_pos, fun ⟨Γ, hΓ0, hΓ⟩ ↦ ?_⟩
  have hmul := riccati_sol_mul_denom_eq htBlow_pos.le hΓ0 hΓ tBlow ⟨htBlow_pos.le, le_rfl⟩
  rw [show 1 + hStar * gamma0 * (Real.exp (omegaR * tBlow) - 1) = 0 from by
      rw [show Real.exp (omegaR * tBlow) = 1 - (hStar * gamma0)⁻¹ from by
          rw [show omegaR * tBlow = Real.log (1 - (hStar * gamma0)⁻¹) from by
              dsimp [tBlow]; rw [← mul_assoc, mul_inv_cancel₀ hω.ne', one_mul],
            Real.exp_log (zero_lt_one.trans harg_gt)],
        show (1 : ℝ) - (hStar * gamma0)⁻¹ - 1 = -(hStar * gamma0)⁻¹ by ring,
        mul_neg, mul_inv_cancel₀ hneg.ne, add_neg_cancel],
    mul_zero] at hmul
  exact mul_ne_zero (right_ne_zero_of_mul hneg.ne) (Real.exp_ne_zero _) hmul.symm

end Papers.arxiv_2502_00930
