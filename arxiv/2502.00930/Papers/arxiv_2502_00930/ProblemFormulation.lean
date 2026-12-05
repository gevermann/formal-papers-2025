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

public import PaperLib.Analysis.ODE.ExtremumDemodulation
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Problem Formulation: Continuous-Time Newton-Based Extremum Seeking and Riccati Filter

Formalizes the quadratic static map, sinusoidal probing and demodulation signals, exact
harmonic expansions of the gradient and Hessian estimates, and dynamic Riccati inverse-Hessian
filter (`arXiv:2502.00930v1`, Section 2).

## Main declarations

- `Papers.arxiv_2502_00930.ExtremumMap`, `Papers.arxiv_2502_00930.DitherSignal`,
  `Papers.arxiv_2502_00930.NewtonController`, `Papers.arxiv_2502_00930.IsNewtonWellPosed`:
  unknown quadratic static map, sinusoidal dither parameters, controller gains, and well-posedness
  predicates, instantiated on the benchmark parameters (`benchmarkExtremumMap`,
  `benchmarkDitherSignal`, `benchmarkNewtonController`).
- `Papers.arxiv_2502_00930.plantOutput`, `Papers.arxiv_2502_00930.inputFromError`,
  `Papers.arxiv_2502_00930.plantOutputHarmonic`,
  `Papers.arxiv_2502_00930.plantOutput_inputFromError_eq_harmonic`: static quadratic plant and
  its second-harmonic expansion.
- `Papers.arxiv_2502_00930.gradEstimate`,
  `Papers.arxiv_2502_00930.gradEstimateHarmonic`,
  `Papers.arxiv_2502_00930.gradEstimateLinear`,
  `Papers.arxiv_2502_00930.gradEstimate_eq_harmonic`,
  `Papers.arxiv_2502_00930.gradEstimateLinearDeriv`,
  `Papers.arxiv_2502_00930.paperPrintedGradDeriv`,
  `Papers.arxiv_2502_00930.hasDerivAt_gradEstimateLinear`: multiplicative gradient demodulator,
  exact third-harmonic expansion, local linearization, and time derivative.
- `Papers.arxiv_2502_00930.hessianEstimate`,
  `Papers.arxiv_2502_00930.hessianEstimateHarmonic`,
  `Papers.arxiv_2502_00930.paperPrintedHessianHarmonic`,
  `Papers.arxiv_2502_00930.hessianEstimate_eq_harmonic`,
  `Papers.arxiv_2502_00930.riccatiFilterRHS`, `Papers.arxiv_2502_00930.IsRiccatiFilterSolOn`,
  `Papers.arxiv_2502_00930.IsContinuousNewtonESSolOn`: multiplicative Hessian demodulator,
  Riccati inverse-Hessian filter, and continuous-time Newton-based extremum seeking ODE.

## Source correspondence

- Compiled source: `alcos2025.tex` (`arXiv:2502.00930v1`),
  Section `\label{sec:prblFrm_siso}`:
  - `(eq:y_event_siso)`–`(eq:y_1_event_siso)`: `plantOutput`, `inputFromError`,
    `plantOutputHarmonic`, `plantOutput_inputFromError_eq_harmonic`.
  - `(eq:thetaTilde_event_siso)`–`(eq:hatG_4_event_siso)`: `gradEstimate`,
    `gradEstimateHarmonic`, `gradEstimate_eq_harmonic`, `gradEstimateLinear`,
    `gradEstimate_sub_gradEstimateLinear`.
  - `(eq:dotTildeTheta_1_event_siso)`–`(eq:dotHatG_event_siso)`: `gradEstimateLinearDeriv`,
    `paperPrintedGradDeriv`, `hasDerivAt_gradEstimateLinear`, `IsContinuousNewtonESSolOn`.
  - `(eqhatH)`–`(eq:Gamma)`: `hessianEstimate`, `hessianEstimateHarmonic`,
    `paperPrintedHessianHarmonic`, `hessianEstimate_eq_harmonic`, `riccatiFilterRHS`,
    `IsRiccatiFilterSolOn`.
  - Section `\label{sec:sim_siso}`: `benchmarkExtremumMap`, `benchmarkDitherSignal`,
    `benchmarkNewtonController`.

## Formalization Notes

- In `(eq:dotHatG_event_siso)` (and repeated in `(eq:dotHatGav_event_3_siso)` and
  `(eq:hatMathcalG_siso)`), differentiating `(3 a^3 H^* / 8) sin(ω t) - (a^3 H^* / 8) sin(3 ω t)`
  produces `(3 a^3 ω H^* / 8) cos(ω t) - (3 a^3 ω H^* / 8) cos(3 ω t)` rather than the printed
  `a^2` factor (`hasDerivAt_gradEstimateLinear` vs `paperPrintedGradDeriv`, counterexample
  `gradEstimateLinearDeriv_ne_paperPrinted`).
- In `(eqhatH)`, expanding `-(8 / a^2) cos(2 ω t) y(t)` yields `-(4 H^* / a)(sin(3 ω t) -
  sin(ω t)) θtilde - (4 H^* / a^2) cos(2 ω t) θtilde^2` (`hessianEstimate_eq_harmonic`) rather
  than the printed `+ sin(ω t)` sign and `4 H^* / a` denominator (`paperPrintedHessianHarmonic`,
  counterexample `hessianEstimateHarmonic_ne_paperPrinted`).
-/

@[expose] public section

open scoped Real

namespace Papers.arxiv_2502_00930

/-! ### 1. Plant, Dither, and Controller Parameters -/

/-- Unknown single-input quadratic static map `Q(θ) = Q^* + (H^* / 2) * (θ - θ^*)^2` with
nonzero Hessian `H^* ≠ 0`. -/
@[ext]
structure ExtremumMap where
  /-- Extremum value `Q^*` at the optimizer `θ^*`. -/
  qStar : ℝ
  /-- Unknown unique optimizer `θ^*`. -/
  thetaStar : ℝ
  /-- Unknown nonzero scalar Hessian `H^*`. -/
  hStar : ℝ
  /-- Nondegeneracy assumption `H^* ≠ 0`. -/
  hStar_ne : hStar ≠ 0

/-- Sinusoidal probing and demodulation dither signal `t ↦ a * sin(ω * t)` with positive
amplitude `a > 0` and frequency `ω > 0`. -/
@[ext]
structure DitherSignal where
  /-- Probing amplitude `a > 0`. -/
  amp : ℝ
  /-- Probing angular frequency `ω > 0`. -/
  omega : ℝ
  /-- Positivity of probing amplitude `a > 0`. -/
  amp_pos : 0 < amp
  /-- Positivity of probing frequency `ω > 0`. -/
  omega_pos : 0 < omega

/-- Controller and static event-trigger parameters `(K, ω_r, σ, β)`. -/
@[ext]
structure NewtonController where
  /-- Positive feedback adaptation gain `K > 0`. -/
  gain : ℝ
  /-- Positive Riccati filter cutoff rate `ω_r > 0`. -/
  omegaR : ℝ
  /-- Event-trigger relative threshold parameter `σ ∈ (0, 1)`. -/
  sigma : ℝ
  /-- Event-trigger error weight `β > 0`. -/
  beta : ℝ
  /-- Positivity of feedback gain `K > 0`. -/
  gain_pos : 0 < gain
  /-- Positivity of Riccati filter rate `ω_r > 0`. -/
  omegaR_pos : 0 < omegaR
  /-- Lower bound `0 < σ` on the trigger threshold. -/
  sigma_pos : 0 < sigma
  /-- Upper bound `σ < 1` preserving exponential Lyapunov decay. -/
  sigma_lt_one : sigma < 1
  /-- Positivity of event-trigger error weight `β > 0`. -/
  beta_pos : 0 < beta

/-- Well-posedness conditions `β > |H^*|` and `H^* * Γ(0) > 0` ensuring closed-loop Lyapunov
descent and global Riccati inverse-Hessian existence without finite-time escape. -/
class IsNewtonWellPosed (m : ExtremumMap) (c : NewtonController) (gamma0 : ℝ) : Prop where
  /-- Event-trigger error weight dominates the unknown Hessian magnitude (`β > |H^*|`). -/
  beta_gt_abs_hStar : |m.hStar| < c.beta
  /-- Initial Riccati state shares the sign of `H^*` (`H^* * Γ(0) > 0`). -/
  hStar_mul_gamma0_pos : 0 < m.hStar * gamma0

/-- Numerical simulation plant parameters from the paper (`Q^* = 7`, `θ^* = 5`,
`H^* = -0.15`). -/
noncomputable def benchmarkExtremumMap : ExtremumMap where
  qStar := 7
  thetaStar := 5
  hStar := -3 / 20
  hStar_ne := by norm_num

@[simp]
theorem benchmarkExtremumMap_qStar : benchmarkExtremumMap.qStar = 7 := rfl

@[simp]
theorem benchmarkExtremumMap_thetaStar : benchmarkExtremumMap.thetaStar = 5 := rfl

@[simp]
theorem benchmarkExtremumMap_hStar : benchmarkExtremumMap.hStar = -3 / 20 := rfl

/-- Numerical simulation dither parameters from the paper (`a = 0.1`, `ω = 3`). -/
noncomputable def benchmarkDitherSignal : DitherSignal where
  amp := 1 / 10
  omega := 3
  amp_pos := by norm_num
  omega_pos := by norm_num

@[simp]
theorem benchmarkDitherSignal_amp : benchmarkDitherSignal.amp = 1 / 10 := rfl

@[simp]
theorem benchmarkDitherSignal_omega : benchmarkDitherSignal.omega = 3 := rfl

/-- Numerical simulation controller parameters (`K = 18`, `ω_r = 1`, `σ = 0.9`, `β = 1`). -/
noncomputable def benchmarkNewtonController : NewtonController where
  gain := 18
  omegaR := 1
  sigma := 9 / 10
  beta := 1
  gain_pos := by norm_num
  omegaR_pos := by norm_num
  sigma_pos := by norm_num
  sigma_lt_one := by norm_num
  beta_pos := by norm_num

@[simp]
theorem benchmarkNewtonController_gain : benchmarkNewtonController.gain = 18 := rfl

@[simp]
theorem benchmarkNewtonController_omegaR : benchmarkNewtonController.omegaR = 1 := rfl

@[simp]
theorem benchmarkNewtonController_sigma : benchmarkNewtonController.sigma = 9 / 10 := rfl

@[simp]
theorem benchmarkNewtonController_beta : benchmarkNewtonController.beta = 1 := rfl

/-- Verification that the benchmark simulation parameters (`Γ(0) = -0.1`) satisfy
`IsNewtonWellPosed`. -/
scoped instance instIsNewtonWellPosedBenchmark :
    IsNewtonWellPosed benchmarkExtremumMap benchmarkNewtonController (-1 / 10) where
  beta_gt_abs_hStar := by
    simp only [benchmarkExtremumMap_hStar, benchmarkNewtonController_beta]
    norm_num
  hStar_mul_gamma0_pos := by
    simp only [benchmarkExtremumMap_hStar]
    norm_num

/-! ### 2. Static Plant Map and Harmonic Expansions -/

/-- Nonlinear static quadratic plant output `Q(θ) = Q^* + (H^* / 2) * (θ - θ^*)^2`. -/
noncomputable def plantOutput (m : ExtremumMap) (θ : ℝ) : ℝ :=
  ODE.quadraticExtremumMap m.qStar m.thetaStar m.hStar θ

/-- Explicit defining formula for `plantOutput`. -/
theorem plantOutput_def (m : ExtremumMap) :
    plantOutput m = fun θ ↦ m.qStar + (m.hStar / 2) * (θ - m.thetaStar) ^ 2 := by
  ext θ
  simp [plantOutput, ODE.quadraticExtremumMap_apply]

/-- Pointwise evaluation formula for `plantOutput`. -/
@[simp, grind =]
theorem plantOutput_apply (m : ExtremumMap) (θ : ℝ) :
    plantOutput m θ = m.qStar + (m.hStar / 2) * (θ - m.thetaStar) ^ 2 := rfl

/-- Derivative of the static quadratic map `Q'(θ) = H^* * (θ - θ^*)`. -/
theorem hasDerivAt_plantOutput (m : ExtremumMap) (θ : ℝ) :
    HasDerivAt (plantOutput m) (m.hStar * (θ - m.thetaStar)) θ :=
  ODE.hasDerivAt_quadraticExtremumMap m.qStar m.thetaStar m.hStar θ

/-- Additive sinusoidal probing perturbation `a * sin(ω * t)`. -/
noncomputable def ditherPerturbation (d : DitherSignal) (t : ℝ) : ℝ :=
  ODE.sinusoidalDither d.amp d.omega t

/-- Explicit defining formula for `ditherPerturbation`. -/
theorem ditherPerturbation_def (d : DitherSignal) :
    ditherPerturbation d = fun t ↦ d.amp * Real.sin (d.omega * t) := rfl

/-- Pointwise evaluation formula for `ditherPerturbation`. -/
@[simp, grind =]
theorem ditherPerturbation_apply (d : DitherSignal) (t : ℝ) :
    ditherPerturbation d t = d.amp * Real.sin (d.omega * t) := rfl

/-- Fundamental period `T = 2 * π / ω > 0` of the probing signal. -/
noncomputable def ditherPeriod (d : DitherSignal) : ℝ :=
  ODE.ditherPeriod d.omega

/-- Positivity of `ditherPeriod d`. -/
theorem ditherPeriod_pos (d : DitherSignal) : 0 < ditherPeriod d :=
  ODE.ditherPeriod_pos d.omega_pos

/-- Periodicity of `ditherPerturbation d` with period `ditherPeriod d`. -/
theorem periodic_ditherPerturbation (d : DitherSignal) :
    Function.Periodic (ditherPerturbation d) (ditherPeriod d) :=
  ODE.periodic_sinusoidalDither d.omega_pos.ne' d.amp

/-- Plant input `θ(t) = θtilde(t) + a * sin(ω * t) + θ^*` expressed in terms of the estimation
error `θtilde = θhat - θ^*`. -/
noncomputable def inputFromError (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) : ℝ :=
  θtilde + ditherPerturbation d t + m.thetaStar

/-- Pointwise evaluation formula for `inputFromError`. -/
@[simp, grind =]
theorem inputFromError_apply (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) :
    inputFromError m d θtilde t = θtilde + d.amp * Real.sin (d.omega * t) + m.thetaStar := rfl

/-- Second-harmonic expansion of the plant output `y(t)` at error `θtilde`. -/
noncomputable def plantOutputHarmonic (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) : ℝ :=
  m.qStar + m.hStar * d.amp ^ 2 / 4 + (m.hStar / 2) * θtilde ^ 2 +
    d.amp * Real.sin (d.omega * t) * m.hStar * θtilde -
    (m.hStar * d.amp ^ 2 / 4) * Real.cos (2 * d.omega * t)

/-- Exact trigonometric identity equating `plantOutput m (inputFromError m d θtilde t)` to its
harmonic decomposition `plantOutputHarmonic m d θtilde t`. -/
theorem plantOutput_inputFromError_eq_harmonic (m : ExtremumMap) (d : DitherSignal)
    (θtilde t : ℝ) :
    plantOutput m (inputFromError m d θtilde t) = plantOutputHarmonic m d θtilde t := by
  simp only [plantOutput_apply, inputFromError_apply, plantOutputHarmonic]
  have hsq : Real.sin (d.omega * t) ^ 2 = (1 - Real.cos (2 * (d.omega * t))) / 2 := by
    linarith [ODE.two_mul_sin_sq (d.omega * t)]
  rw [add_sub_cancel_right]
  have hexp : (θtilde + d.amp * Real.sin (d.omega * t)) ^ 2 =
      θtilde ^ 2 + 2 * d.amp * Real.sin (d.omega * t) * θtilde +
        d.amp ^ 2 * Real.sin (d.omega * t) ^ 2 := by ring
  rw [hexp, hsq, show 2 * (d.omega * t) = 2 * d.omega * t by ring]
  ring

/-! ### 3. Gradient Estimate, Harmonic Expansion, and Time Derivative -/

/-- Unnormalized multiplicative gradient estimate `Ĝ(t) = a * sin(ω * t) * y(t)`. -/
noncomputable def gradEstimate (d : DitherSignal) (y t : ℝ) : ℝ :=
  ditherPerturbation d t * y

/-- Pointwise evaluation formula for `gradEstimate`. -/
@[simp, grind =]
theorem gradEstimate_apply (d : DitherSignal) (y t : ℝ) :
    gradEstimate d y t = d.amp * Real.sin (d.omega * t) * y := rfl

/-- Exact harmonic expansion of `Ĝ(t)` in powers of `θtilde` and harmonics of `ω * t`. -/
noncomputable def gradEstimateHarmonic (m : ExtremumMap) (d : DitherSignal)
    (θtilde t : ℝ) : ℝ :=
  (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * θtilde +
    (d.amp * m.hStar / 2) * Real.sin (d.omega * t) * θtilde ^ 2 +
    (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * t) -
    (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * t)

/-- Exact identity `gradEstimate d (plantOutput m (inputFromError m d θtilde t)) t =
gradEstimateHarmonic m d θtilde t`. -/
theorem gradEstimate_eq_harmonic (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) :
    gradEstimate d (plantOutput m (inputFromError m d θtilde t)) t =
      gradEstimateHarmonic m d θtilde t := by
  rw [plantOutput_inputFromError_eq_harmonic, gradEstimate_apply, plantOutputHarmonic,
    gradEstimateHarmonic]
  have h1 : Real.sin (d.omega * t) ^ 2 = (1 - Real.cos (2 * d.omega * t)) / 2 := by
    rw [show 2 * d.omega * t = 2 * (d.omega * t) by ring]
    linarith [ODE.two_mul_sin_sq (d.omega * t)]
  have h2 : Real.sin (d.omega * t) * Real.cos (2 * d.omega * t) =
      (Real.sin (3 * d.omega * t) - Real.sin (d.omega * t)) / 2 := by
    rw [show 2 * d.omega * t = 2 * (d.omega * t) by ring,
      show 3 * d.omega * t = 3 * (d.omega * t) by ring]
    linarith [ODE.two_mul_sin_mul_cos_two (d.omega * t)]
  calc d.amp * Real.sin (d.omega * t) *
        (m.qStar + m.hStar * d.amp ^ 2 / 4 + m.hStar / 2 * θtilde ^ 2 +
          d.amp * Real.sin (d.omega * t) * m.hStar * θtilde -
          m.hStar * d.amp ^ 2 / 4 * Real.cos (2 * d.omega * t))
      = (d.amp * m.qStar + m.hStar * d.amp ^ 3 / 4) * Real.sin (d.omega * t) +
          (d.amp * m.hStar / 2) * Real.sin (d.omega * t) * θtilde ^ 2 +
          d.amp ^ 2 * m.hStar * Real.sin (d.omega * t) ^ 2 * θtilde -
          (m.hStar * d.amp ^ 3 / 4) * (Real.sin (d.omega * t) * Real.cos (2 * d.omega * t)) := by
          ring
    _ = (d.amp * m.qStar + m.hStar * d.amp ^ 3 / 4) * Real.sin (d.omega * t) +
          (d.amp * m.hStar / 2) * Real.sin (d.omega * t) * θtilde ^ 2 +
          d.amp ^ 2 * m.hStar * ((1 - Real.cos (2 * d.omega * t)) / 2) * θtilde -
          (m.hStar * d.amp ^ 3 / 4) *
            ((Real.sin (3 * d.omega * t) - Real.sin (d.omega * t)) / 2) := by
          rw [h1, h2]
    _ = (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * θtilde +
          (d.amp * m.hStar / 2) * Real.sin (d.omega * t) * θtilde ^ 2 +
          (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * t) -
          (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * t) := by
          ring

/-- Locally linearized gradient estimate retaining only the affine-in-`θtilde` and pure-harmonic
terms. -/
noncomputable def gradEstimateLinear (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) : ℝ :=
  (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * θtilde +
    (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * t) -
    (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * t)

/-- Quadratic truncation residual `Ĝ(t) - Ĝ_lin(t) = (a * H^* / 2) * sin(ω * t) * θtilde^2`. -/
theorem gradEstimate_sub_gradEstimateLinear (m : ExtremumMap) (d : DitherSignal)
    (θtilde t : ℝ) :
    gradEstimate d (plantOutput m (inputFromError m d θtilde t)) t -
        gradEstimateLinear m d θtilde t =
      (d.amp * m.hStar / 2) * Real.sin (d.omega * t) * θtilde ^ 2 := by
  rw [gradEstimate_eq_harmonic, gradEstimateHarmonic, gradEstimateLinear]
  ring

/-- Exact time derivative of `t ↦ gradEstimateLinear m d (θtilde t) t` along `θtilde'(t) = u`. -/
noncomputable def gradEstimateLinearDeriv (m : ExtremumMap) (d : DitherSignal)
    (θtilde u t : ℝ) : ℝ :=
  (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * u +
    d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde +
    (d.amp * d.omega * m.qStar + 3 * d.amp ^ 3 * d.omega * m.hStar / 8) *
      Real.cos (d.omega * t) -
    (3 * d.amp ^ 3 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t)

/-- Printed right-hand side for `dĜ/dt` in `arXiv:2502.00930v1`, which writes `a^2` instead of
`a^3` in the `cos(ω * t)` and `cos(3 * ω * t)` coefficients. -/
noncomputable def paperPrintedGradDeriv (m : ExtremumMap) (d : DitherSignal)
    (θtilde u t : ℝ) : ℝ :=
  (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * u +
    d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde +
    (d.amp * d.omega * m.qStar + 3 * d.amp ^ 2 * d.omega * m.hStar / 8) *
      Real.cos (d.omega * t) -
    (3 * d.amp ^ 2 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t)

/-- Exact chain-rule time derivative of the linearized gradient estimate along any differentiable
error trajectory `θtilde` with `HasDerivAt θtilde u t`. -/
theorem hasDerivAt_gradEstimateLinear (m : ExtremumMap) (d : DitherSignal)
    {θtilde : ℝ → ℝ} {u t : ℝ} (hθ : HasDerivAt θtilde u t) :
    HasDerivAt (fun s ↦ gradEstimateLinear m d (θtilde s) s)
      (gradEstimateLinearDeriv m d (θtilde t) u t) t := by
  simp only [gradEstimateLinear, gradEstimateLinearDeriv]
  have hcos2 : HasDerivAt (fun s ↦ Real.cos (2 * d.omega * s))
      (-(2 * d.omega * Real.sin (2 * d.omega * t))) t :=
    ((Real.hasDerivAt_cos (2 * d.omega * t)).comp t
      ((hasDerivAt_id' t).const_mul (2 * d.omega))).congr_deriv (by ring)
  have hsin1 : HasDerivAt (fun s ↦ Real.sin (d.omega * s))
      (d.omega * Real.cos (d.omega * t)) t :=
    ((Real.hasDerivAt_sin (d.omega * t)).comp t
      ((hasDerivAt_id' t).const_mul d.omega)).congr_deriv (by ring)
  have hsin3 : HasDerivAt (fun s ↦ Real.sin (3 * d.omega * s))
      (3 * d.omega * Real.cos (3 * d.omega * t)) t :=
    ((Real.hasDerivAt_sin (3 * d.omega * t)).comp t
      ((hasDerivAt_id' t).const_mul (3 * d.omega))).congr_deriv (by ring)
  have hterm1 : HasDerivAt (fun s ↦ (d.amp ^ 2 * m.hStar / 2) *
      (1 - Real.cos (2 * d.omega * s)) * θtilde s)
      ((d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * u +
        d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde t) t := by
    refine ((hcos2.const_sub 1).const_mul (d.amp ^ 2 * m.hStar / 2) |>.mul hθ).congr_deriv ?_
    ring
  have hterm2 : HasDerivAt
      (fun s ↦ (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * s))
      ((d.amp * d.omega * m.qStar + 3 * d.amp ^ 3 * d.omega * m.hStar / 8) *
        Real.cos (d.omega * t)) t := by
    refine (hsin1.const_mul (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8)).congr_deriv ?_
    ring
  have hterm3 : HasDerivAt
      (fun s ↦ (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * s))
      ((3 * d.amp ^ 3 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t)) t := by
    refine (hsin3.const_mul (d.amp ^ 3 * m.hStar / 8)).congr_deriv ?_
    ring
  refine ((hterm1.add hterm2).sub hterm3).congr_deriv ?_
  ring

/-! ### 4. Hessian Estimate and Dynamic Riccati Inverse-Hessian Filter -/

/-- Multiplicative Hessian demodulator `Ĥ(t) = -(8 / a^2) * cos(2 * ω * t) * y(t)`. -/
noncomputable def hessianEstimate (d : DitherSignal) (y t : ℝ) : ℝ :=
  ODE.hessianDemodulator d.amp d.omega t * y

/-- Pointwise evaluation formula for `hessianEstimate`. -/
@[simp, grind =]
theorem hessianEstimate_apply (d : DitherSignal) (y t : ℝ) :
    hessianEstimate d y t = -(8 / d.amp ^ 2) * Real.cos (2 * d.omega * t) * y := rfl

/-- Exact harmonic expansion of `Ĥ(t)` around `H^*` at error `θtilde`. -/
noncomputable def hessianEstimateHarmonic (m : ExtremumMap) (d : DitherSignal)
    (θtilde t : ℝ) : ℝ :=
  m.hStar * (1 + Real.cos (4 * d.omega * t) - 2 * Real.cos (2 * d.omega * t)) -
    (8 * m.qStar / d.amp ^ 2) * Real.cos (2 * d.omega * t) -
    (4 * m.hStar / d.amp) * (Real.sin (3 * d.omega * t) - Real.sin (d.omega * t)) * θtilde -
    (4 * m.hStar / d.amp ^ 2) * Real.cos (2 * d.omega * t) * θtilde ^ 2

/-- Printed harmonic expansion of `Ĥ(t)` in `arXiv:2502.00930v1`, which carries `+ sin(ω * t)` and
`4 * H^* / a` on the quadratic `θtilde^2` term. -/
noncomputable def paperPrintedHessianHarmonic (m : ExtremumMap) (d : DitherSignal)
    (θtilde t : ℝ) : ℝ :=
  m.hStar * (1 + Real.cos (4 * d.omega * t) - 2 * Real.cos (2 * d.omega * t)) -
    (8 * m.qStar / d.amp ^ 2) * Real.cos (2 * d.omega * t) -
    (4 * m.hStar / d.amp) * (Real.sin (3 * d.omega * t) + Real.sin (d.omega * t)) * θtilde -
    (4 * m.hStar / d.amp) * Real.cos (2 * d.omega * t) * θtilde ^ 2

/-- Exact identity equating `hessianEstimate d (plantOutput m (inputFromError m d θtilde t)) t`
to `hessianEstimateHarmonic m d θtilde t`. -/
theorem hessianEstimate_eq_harmonic (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) :
    hessianEstimate d (plantOutput m (inputFromError m d θtilde t)) t =
      hessianEstimateHarmonic m d θtilde t := by
  have h1 : plantOutput m (inputFromError m d θtilde t) =
      ODE.ditheredQuadraticOutput m.qStar m.hStar θtilde d.amp d.omega t := by
    simp only [plantOutput_apply, inputFromError_apply, ODE.ditheredQuadraticOutput_apply]
    ring
  rw [hessianEstimate, h1,
    ODE.hessianDemodulator_mul_ditheredQuadraticOutput d.amp_pos.ne'
      m.qStar m.hStar θtilde d.omega t,
    hessianEstimateHarmonic]
  have ha : d.amp ≠ 0 := d.amp_pos.ne'
  field_simp [ha]
  ring

/-- Right-hand side `ω_r * Γ - ω_r * Ĥ * Γ^2` of the dynamic Riccati filter estimating
`(H^*)⁻¹`. -/
noncomputable def riccatiFilterRHS (omegaR hHat gamma : ℝ) : ℝ :=
  omegaR * gamma - omegaR * hHat * gamma ^ 2

/-- Predicate stating that `gamma` solves the Riccati filter ODE
`Γ'(t) = ω_r * Γ(t) - ω_r * Ĥ(t) * Γ(t)^2` within `S ⊆ ℝ`. -/
def IsRiccatiFilterSolOn (omegaR : ℝ) (hHat gamma : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt gamma (riccatiFilterRHS omegaR (hHat t) (gamma t)) S t

/-- Equivalence between `IsRiccatiFilterSolOn` and `ODE.IsRiccatiSolOn`. -/
theorem isRiccatiFilterSolOn_iff_isRiccatiSolOn (omegaR : ℝ) (hHat gamma : ℝ → ℝ) (S : Set ℝ) :
    IsRiccatiFilterSolOn omegaR hHat gamma S ↔
      ODE.IsRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ omegaR) (fun t ↦ -omegaR * hHat t) gamma S := by
  simp only [IsRiccatiFilterSolOn, ODE.isRiccatiSolOn_iff, riccatiFilterRHS]
  refine forall₂_congr fun t _ ↦ ?_
  rw [show 0 + omegaR * gamma t + -omegaR * hHat t * gamma t ^ 2 =
    omegaR * gamma t - omegaR * hHat t * gamma t ^ 2 by ring]

/-- Continuous-time Newton-based extremum seeking closed-loop trajectory predicate on `S ⊆ ℝ`
(`θtilde'(t) = -K * Γ(t) * Ĝ(t)` and `Γ'(t) = ω_r * Γ(t) - ω_r * Ĥ(t) * Γ(t)^2`). -/
def IsContinuousNewtonESSolOn (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (θhat gamma : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    let θtilde := θhat t - m.thetaStar
    let y := plantOutput m (inputFromError m d θtilde t)
    HasDerivWithinAt θhat (-c.gain * gamma t * gradEstimate d y t) S t ∧
      HasDerivWithinAt gamma (riccatiFilterRHS c.omegaR (hessianEstimate d y t) (gamma t)) S t

/-- Counterexample on the benchmark plant and dither parameters (`a = 0.1`, `ω = 3`,
`H^* = -0.15`) showing that the exact time derivative `gradEstimateLinearDeriv` differs from
the printed `(eq:dotHatG_event_siso)` right-hand side `paperPrintedGradDeriv` (`a^3` vs `a^2`
factor) at `t = π / (3 * ω)`. -/
theorem gradEstimateLinearDeriv_ne_paperPrinted :
    gradEstimateLinearDeriv benchmarkExtremumMap benchmarkDitherSignal 0 0
        (Real.pi / (3 * benchmarkDitherSignal.omega)) ≠
      paperPrintedGradDeriv benchmarkExtremumMap benchmarkDitherSignal 0 0
        (Real.pi / (3 * benchmarkDitherSignal.omega)) := by
  simp only [gradEstimateLinearDeriv, paperPrintedGradDeriv, benchmarkExtremumMap_qStar,
    benchmarkExtremumMap_hStar, benchmarkDitherSignal_amp, benchmarkDitherSignal_omega]
  rw [show (3 : ℝ) * 3 * (Real.pi / (3 * 3)) = Real.pi by ring,
    show (3 : ℝ) * (Real.pi / (3 * 3)) = Real.pi / 3 by ring,
    Real.cos_pi_div_three, Real.cos_pi]
  norm_num

/-- Counterexample on the benchmark plant and dither parameters (`a = 0.1`, `ω = 3`,
`H^* = -0.15`) showing that the exact harmonic expansion `hessianEstimateHarmonic` differs
from the printed `(eqhatH)` expansion `paperPrintedHessianHarmonic` both at `t = 0` (`4 * H^* /
a^2` vs `4 * H^* / a` quadratic coefficient) and at `t = π / (2 * ω)` (`-sin(ω * t)` vs
`+sin(ω * t)` linear sign). -/
theorem hessianEstimateHarmonic_ne_paperPrinted :
    hessianEstimateHarmonic benchmarkExtremumMap benchmarkDitherSignal 1 0 ≠
      paperPrintedHessianHarmonic benchmarkExtremumMap benchmarkDitherSignal 1 0 ∧
    hessianEstimateHarmonic benchmarkExtremumMap benchmarkDitherSignal 1
        (Real.pi / (2 * benchmarkDitherSignal.omega)) ≠
      paperPrintedHessianHarmonic benchmarkExtremumMap benchmarkDitherSignal 1
        (Real.pi / (2 * benchmarkDitherSignal.omega)) := by
  refine ⟨?_, ?_⟩
  · simp only [hessianEstimateHarmonic, paperPrintedHessianHarmonic, benchmarkExtremumMap_qStar,
      benchmarkExtremumMap_hStar, benchmarkDitherSignal_amp, benchmarkDitherSignal_omega]
    norm_num
  · simp only [hessianEstimateHarmonic, paperPrintedHessianHarmonic, benchmarkExtremumMap_qStar,
      benchmarkExtremumMap_hStar, benchmarkDitherSignal_amp, benchmarkDitherSignal_omega]
    rw [show (3 : ℝ) * 3 * (Real.pi / (2 * 3)) = Real.pi / 2 + Real.pi by ring,
      show (3 : ℝ) * (Real.pi / (2 * 3)) = Real.pi / 2 by ring,
      show (2 : ℝ) * 3 * (Real.pi / (2 * 3)) = Real.pi by ring,
      show (4 : ℝ) * 3 * (Real.pi / (2 * 3)) = 2 * Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num

end Papers.arxiv_2502_00930
