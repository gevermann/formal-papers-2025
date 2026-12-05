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

public import Papers.arxiv_2502_00930.AveragedStability
public import Papers.arxiv_2502_00930.EventTriggeredControl
public import PaperLib.Analysis.ODE.BanachPeriodicAveraging

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# 2D Stretched Fast-Time Carathéodory Periodic Averaging Bridge

Connects `IsContinuousNewtonESSolOn` and `IsClosedLoopSETNewtonESSol` to
`ODE.BanachPeriodicAveraging.norm_sub_averaged_le_on_Icc` on `EuclideanSpace ℝ (Fin 2)` with
`d.omega`-independent Lipschitz and bound constants, and constructs the closed-form nonlinear
averaged comparison curve with unit-prefactor exponential contraction (`arXiv:2502.00930v1`,
Section 4 and Appendix A).

## Main declarations

- `Papers.arxiv_2502_00930.reducedFastState`, `reducedFastVectorField`,
  `reducedFastVectorField_eq_phase`, `periodic_reducedFastVectorField`,
  `reducedAveragedVectorField`, `averagedField_reducedFastVectorField`: 2D stretched fast-time
  state `(θtilde, Γ)`, exact `2 * π`-periodic untruncated vector field, and exact single-period
  average.
- `Papers.arxiv_2502_00930.reducedLipZ`, `reducedLipE`, `reducedBound`,
  `norm_reducedFastVectorField_sub_le_Z`, `norm_reducedFastVectorField_sub_le_E`,
  `norm_reducedFastVectorField_le`: explicit `ω`-independent Lipschitz and supremum bounds on
  `Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R`.
- `Papers.arxiv_2502_00930.integral_eq_of_hasDerivWithinAt_reduced`,
  `integral_eq_of_isClosedLoopSETNewtonESSol`,
  `norm_reducedFastState_sub_averaged_le_on_Icc_shift`,
  `norm_reducedFastState_sub_averaged_le_on_Icc`,
  `norm_continuousNewtonES_sub_averaged_le_on_Icc`: Carathéodory integral-equation equivalence and
  finite-horizon `O(1 / ω + η_e)` periodic averaging bounds.
- `Papers.arxiv_2502_00930.reducedAvgGamma`, `reducedAvgTheta`, `reducedAvgCurve`,
  `hasDerivWithinAt_reducedAvgCurve`, `integral_eq_reducedAvgCurve`,
  `integral_eq_reducedAvgCurve_shift`, `norm_reducedAvgCurve_sub_equilibrium_le`,
  `norm_reducedAvgCurve_sub_equilibrium_orig_le`: closed-form nonlinear averaged comparison curve
  with unit-prefactor exponential contraction when `|H^* * γ₀ - 1| ≤ δ < 1`.

## Source correspondence

- Compiled source: `alcos2025.tex` (`arXiv:2502.00930v1`),
  Section 4 (`(eq:omega_event_1_siso)`–`(eq:dotGammaAv_event_1_siso)`) and Appendix
  `\label{goldenglobe}` Part A (`(eq:nomrTildeTheta_siso)`–`(eq:normTildeGamma_siso)`).

## Formalization Notes

- Because the 3D augmented gradient-estimate ODE `(eq:dotHatGav_event_3_siso)` carries explicit
  `ω`-proportional carrier terms, rigorous Carathéodory periodic averaging operates on the
  equivalent 2D reduced system `(θtilde, Γ)` whose stretched fast-time vector field
  `reducedFastVectorField` is independent of `ω` (`reducedFastVectorField_eq_phase`,
  `reducedLipZ_indep_omega`, `reducedBound_indep_omega`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Real Topology intervalIntegral

namespace Papers.arxiv_2502_00930

private lemma riccatiFilterRHS_eq (omegaR hHat gamma : ℝ) :
    riccatiFilterRHS omegaR hHat gamma = omegaR * gamma - omegaR * hHat * gamma ^ 2 := rfl

/-! ### 1. 2D Fast-Time State and Vector Field -/

/-- Two-dimensional reduced fast-time state `(θtilde, Γ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reducedFastState (θtilde γ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[θtilde, γ]

/-- Definitional equation for `reducedFastState`. -/
theorem reducedFastState_def (θtilde γ : ℝ) : reducedFastState θtilde γ = !₂[θtilde, γ] := by rfl

/-- Zero-th coordinate (`θtilde`) of `reducedFastState`. -/
@[simp, grind =]
theorem reducedFastState_zero (θtilde γ : ℝ) : reducedFastState θtilde γ 0 = θtilde := by rfl

/-- First coordinate (`Γ`) of `reducedFastState`. -/
@[simp, grind =]
theorem reducedFastState_one (θtilde γ : ℝ) : reducedFastState θtilde γ 1 = γ := by rfl

/-- Eta-expansion for `EuclideanSpace ℝ (Fin 2)` via `reducedFastState`. -/
@[simp]
theorem reducedFastState_eta (Z : EuclideanSpace ℝ (Fin 2)) :
    reducedFastState (Z 0) (Z 1) = Z := by
  refine PiLp.ext fun i ↦ ?_; match i with | 0 => rfl | 1 => rfl

private lemma norm_sq_fin2 (Z : EuclideanSpace ℝ (Fin 2)) : ‖Z‖ ^ 2 = Z 0 ^ 2 + Z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Triangle upper bound `‖reducedFastState a b‖ ≤ |a| + |b|`. -/
theorem norm_reducedFastState_le (a b : ℝ) : ‖reducedFastState a b‖ ≤ |a| + |b| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_fin2, reducedFastState_zero, reducedFastState_one, add_pow_two, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]

private lemma reducedFastState_eq_smul_basis (a b : ℝ) :
    reducedFastState a b =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  refine PiLp.ext fun i ↦ ?_; match i with | 0 => simp | 1 => simp

private lemma continuousOn_reducedFastState {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s ↦ reducedFastState (f s) (g s)) S := by
  simp_rw [reducedFastState_eq_smul_basis]
  exact (hf.smul continuousOn_const).add (hg.smul continuousOn_const)

/-- Stretched fast-time (`tBar = ω * t`) 2D closed-loop vector field using untruncated
`gradEstimate` and `hessianEstimate`. -/
noncomputable def reducedFastVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let t := tBar / d.omega; let y := plantOutput m (inputFromError m d (Z 0) t)
  reducedFastState (-c.gain * Z 1 * gradEstimate d y t - c.gain * e)
    (riccatiFilterRHS c.omegaR (hessianEstimate d y t) (Z 1))

/-- Definitional equation for `reducedFastVectorField`. -/
theorem reducedFastVectorField_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) :
    reducedFastVectorField m d c = fun tBar Z e ↦
      let t := tBar / d.omega; let y := plantOutput m (inputFromError m d (Z 0) t)
      reducedFastState (-c.gain * Z 1 * gradEstimate d y t - c.gain * e)
        (riccatiFilterRHS c.omegaR (hessianEstimate d y t) (Z 1)) := by rfl

/-- Zero-th coordinate (`θtilde`) of `reducedFastVectorField`. -/
@[simp, grind =]
theorem reducedFastVectorField_zero (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (tBar : ℝ) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    reducedFastVectorField m d c tBar Z e 0 =
      -c.gain * Z 1 * gradEstimate d (plantOutput m (inputFromError m d (Z 0) (tBar / d.omega)))
        (tBar / d.omega) - c.gain * e := by rfl

/-- First coordinate (`Γ`) of `reducedFastVectorField`. -/
@[simp, grind =]
theorem reducedFastVectorField_one (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (tBar : ℝ) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    reducedFastVectorField m d c tBar Z e 1 =
      riccatiFilterRHS c.omegaR (hessianEstimate d (plantOutput m
        (inputFromError m d (Z 0) (tBar / d.omega))) (tBar / d.omega)) (Z 1) := by rfl

/-- Phase reduction of `reducedFastVectorField` eliminating `d.omega`. -/
theorem reducedFastVectorField_eq_phase (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    reducedFastVectorField m d c tBar Z e =
      reducedFastState
        (-c.gain * Z 1 * (d.amp * Real.sin tBar *
            (m.qStar + (m.hStar / 2) * (Z 0 + d.amp * Real.sin tBar) ^ 2)) - c.gain * e)
        (c.omegaR * Z 1 - c.omegaR * (-(8 / d.amp ^ 2) * Real.cos (2 * tBar) *
            (m.qStar + (m.hStar / 2) * (Z 0 + d.amp * Real.sin tBar) ^ 2)) * Z 1 ^ 2) := by
  have hω : d.omega * (tBar / d.omega) = tBar := mul_div_cancel₀ tBar d.omega_pos.ne'
  have h2ω : 2 * d.omega * (tBar / d.omega) = 2 * tBar := by rw [mul_assoc, hω]
  refine PiLp.ext fun i ↦ ?_; match i with
  | 0 => simp [gradEstimate_apply, plantOutput_apply, inputFromError_apply, hω]
  | 1 => simp [riccatiFilterRHS_eq, hessianEstimate_apply, plantOutput_apply,
      inputFromError_apply, hω, h2ω]

/-- `2 * π`-periodicity of `tBar ↦ reducedFastVectorField m d c tBar Z e`. -/
theorem periodic_reducedFastVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    Function.Periodic (fun tBar ↦ reducedFastVectorField m d c tBar Z e) (2 * Real.pi) := by
  intro tBar; dsimp only
  rw [reducedFastVectorField_eq_phase, reducedFastVectorField_eq_phase, Real.sin_add_two_pi,
    show 2 * (tBar + 2 * Real.pi) = 2 * tBar + 2 * Real.pi + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- Joint continuity of `(tBar, Z, e) ↦ reducedFastVectorField m d c tBar Z e`. -/
theorem continuous_reducedFastVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦
      reducedFastVectorField m d c p.1 p.2.1 p.2.2) := by
  have hZ0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_fst.comp continuous_snd)
  have hZ1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_fst.comp continuous_snd)
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦
      reducedFastVectorField m d c p.1 p.2.1 p.2.2) = fun p ↦
        (-c.gain * p.2.1 1 * (d.amp * Real.sin p.1 *
            (m.qStar + (m.hStar / 2) * (p.2.1 0 + d.amp * Real.sin p.1) ^ 2)) - c.gain * p.2.2) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (c.omegaR * p.2.1 1 - c.omegaR * (-(8 / d.amp ^ 2) * Real.cos (2 * p.1) *
              (m.qStar + (m.hStar / 2) * (p.2.1 0 + d.amp * Real.sin p.1) ^ 2)) *
              p.2.1 1 ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by
    ext p i; rw [reducedFastVectorField_eq_phase, reducedFastState_eq_smul_basis]]
  fun_prop

/-- Time continuity of `tBar ↦ reducedFastVectorField m d c tBar Z e`. -/
theorem continuous_reducedFastVectorField_time (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    Continuous (fun tBar ↦ reducedFastVectorField m d c tBar Z e) :=
  (continuous_reducedFastVectorField m d c).comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))

/-- Reduced 2D averaged vector field on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reducedAveragedVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  reducedFastState (-(d.amp ^ 2 / 2) * c.gain * Z 1 * m.hStar * Z 0 - c.gain * e)
    (c.omegaR * Z 1 - c.omegaR * m.hStar * Z 1 ^ 2)

/-- Definitional equation for `reducedAveragedVectorField`. -/
theorem reducedAveragedVectorField_def (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) :
    reducedAveragedVectorField m d c = fun Z e ↦
      reducedFastState (-(d.amp ^ 2 / 2) * c.gain * Z 1 * m.hStar * Z 0 - c.gain * e)
        (c.omegaR * Z 1 - c.omegaR * m.hStar * Z 1 ^ 2) := by rfl

/-- Zero-th coordinate (`θtilde`) of `reducedAveragedVectorField`. -/
@[simp, grind =]
theorem reducedAveragedVectorField_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    reducedAveragedVectorField m d c Z e 0 =
      -(d.amp ^ 2 / 2) * c.gain * Z 1 * m.hStar * Z 0 - c.gain * e := by rfl

/-- First coordinate (`Γ`) of `reducedAveragedVectorField`. -/
@[simp, grind =]
theorem reducedAveragedVectorField_one (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    reducedAveragedVectorField m d c Z e 1 =
      c.omegaR * Z 1 - c.omegaR * m.hStar * Z 1 ^ 2 := by rfl

/-- Single-period average `ODE.BanachPeriodicAveraging.averagedField (2 * π)` of
`reducedFastVectorField m d c`. -/
theorem averagedField_reducedFastVectorField (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (Z : EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (reducedFastVectorField m d c) Z e =
      reducedAveragedVectorField m d c Z e := by
  have hint := (continuous_reducedFastVectorField_time m d c Z e).intervalIntegrable
    (μ := volume) 0 (2 * Real.pi)
  refine PiLp.ext fun i ↦ ?_
  rw [ODE.BanachPeriodicAveraging.averagedField_def, PiLp.smul_apply, smul_eq_mul,
    show (∫ s in (0 : ℝ)..(2 * Real.pi), reducedFastVectorField m d c s Z e) i =
      ∫ s in (0 : ℝ)..(2 * Real.pi), reducedFastVectorField m d c s Z e i from
      ((EuclideanSpace.proj i).intervalIntegral_comp_comm hint).symm,
    ← Dynamics.phaseAverage_def]
  match i with
  | 0 =>
    have hc : Continuous (fun tBar ↦ gradEstimate d (plantOutput m
        (inputFromError m d (Z 0) (tBar / d.omega))) (tBar / d.omega)) := by
      simp_rw [gradEstimate_apply, plantOutput_apply, inputFromError_apply]; fun_prop
    rw [reducedAveragedVectorField_zero, show (fun tBar ↦ reducedFastVectorField m d c tBar Z e 0) =
        fun tBar ↦ (-c.gain * Z 1) * gradEstimate d (plantOutput m
          (inputFromError m d (Z 0) (tBar / d.omega))) (tBar / d.omega) + (-c.gain * e) from by
          ext tBar; simp; ring,
      Dynamics.phaseAverage_add ((hc.const_mul _).intervalIntegrable 0 (2 * Real.pi))
        (continuous_const.intervalIntegrable 0 (2 * Real.pi)),
      Dynamics.phaseAverage_smul, Dynamics.phaseAverage_const, phaseAverage_gradEstimate]; ring
  | 1 =>
    have hc : Continuous (fun tBar ↦ hessianEstimate d (plantOutput m
        (inputFromError m d (Z 0) (tBar / d.omega))) (tBar / d.omega)) := by
      simp_rw [hessianEstimate_apply, plantOutput_apply, inputFromError_apply]; fun_prop
    rw [reducedAveragedVectorField_one, show (fun tBar ↦ reducedFastVectorField m d c tBar Z e 1) =
        fun tBar ↦ c.omegaR * Z 1 - (c.omegaR * Z 1 ^ 2) * hessianEstimate d (plantOutput m
          (inputFromError m d (Z 0) (tBar / d.omega))) (tBar / d.omega) from by
          ext tBar; simp [riccatiFilterRHS_eq]; ring,
      Dynamics.phaseAverage_sub (continuous_const.intervalIntegrable 0 (2 * Real.pi))
        ((hc.const_mul _).intervalIntegrable 0 (2 * Real.pi)),
      Dynamics.phaseAverage_const, Dynamics.phaseAverage_smul, phaseAverage_hessianEstimate]; ring

/-! ### 2. Frequency-Independent Lipschitz and Bound Estimates -/

/-- Explicit `ω`-independent state Lipschitz constant on `closedBall (0, 1 / H^*) R`. -/
noncomputable def reducedLipZ (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (R : ℝ) : ℝ :=
  let B := |m.hStar|⁻¹ + max R 0
  let M_y := |m.qStar| + (|m.hStar| / 2) * (B + d.amp) ^ 2
  let L_y := |m.hStar| * (B + d.amp)
  c.gain * d.amp * M_y + c.gain * B * d.amp * L_y + c.omegaR +
    c.omegaR * (8 / d.amp ^ 2) * L_y * B ^ 2 + 2 * c.omegaR * (8 / d.amp ^ 2) * M_y * B

/-- Definitional equation for `reducedLipZ`. -/
theorem reducedLipZ_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) (R : ℝ) :
    reducedLipZ m d c R =
      let B := |m.hStar|⁻¹ + max R 0
      let M_y := |m.qStar| + (|m.hStar| / 2) * (B + d.amp) ^ 2
      let L_y := |m.hStar| * (B + d.amp)
      c.gain * d.amp * M_y + c.gain * B * d.amp * L_y + c.omegaR +
        c.omegaR * (8 / d.amp ^ 2) * L_y * B ^ 2 +
        2 * c.omegaR * (8 / d.amp ^ 2) * M_y * B := by rfl

/-- Nonnegativity of `reducedLipZ m d c R`. -/
theorem reducedLipZ_nonneg (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) (R : ℝ) :
    0 ≤ reducedLipZ m d c R := by
  rw [reducedLipZ_def]
  have hc := c.gain_pos.le; have hωr := c.omegaR_pos.le; have ha := d.amp_pos.le; positivity

/-- Frequency independence of `reducedLipZ`: depends on `d` only via `d.amp`. -/
theorem reducedLipZ_indep_omega (m : ExtremumMap) {d₁ d₂ : DitherSignal}
    (ha : d₁.amp = d₂.amp) (c : NewtonController) (R : ℝ) :
    reducedLipZ m d₁ c R = reducedLipZ m d₂ c R := by simp only [reducedLipZ_def, ha]

/-- Explicit `ω`-independent error-input Lipschitz constant `c.gain`. -/
def reducedLipE (c : NewtonController) : ℝ := c.gain

/-- Definitional equation for `reducedLipE`. -/
theorem reducedLipE_def (c : NewtonController) : reducedLipE c = c.gain := by rfl

/-- Evaluation formula for `reducedLipE`. -/
@[simp, grind =]
theorem reducedLipE_apply (c : NewtonController) : reducedLipE c = c.gain := by rfl

/-- Explicit `ω`-independent supremum bound for `reducedFastVectorField m d c tBar Z 0` on
`Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R`. -/
noncomputable def reducedBound (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (R : ℝ) : ℝ :=
  let B := |m.hStar|⁻¹ + max R 0
  let M_y := |m.qStar| + (|m.hStar| / 2) * (B + d.amp) ^ 2
  c.gain * B * d.amp * M_y + c.omegaR * B + c.omegaR * (8 / d.amp ^ 2) * M_y * B ^ 2

/-- Definitional equation for `reducedBound`. -/
theorem reducedBound_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) (R : ℝ) :
    reducedBound m d c R =
      let B := |m.hStar|⁻¹ + max R 0
      let M_y := |m.qStar| + (|m.hStar| / 2) * (B + d.amp) ^ 2
      c.gain * B * d.amp * M_y + c.omegaR * B +
        c.omegaR * (8 / d.amp ^ 2) * M_y * B ^ 2 := by rfl

/-- Nonnegativity of `reducedBound m d c R`. -/
theorem reducedBound_nonneg (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (R : ℝ) : 0 ≤ reducedBound m d c R := by
  rw [reducedBound_def]
  have hc := c.gain_pos.le; have hωr := c.omegaR_pos.le; have ha := d.amp_pos.le; positivity

/-- Frequency independence of `reducedBound`: depends on `d` only via `d.amp`. -/
theorem reducedBound_indep_omega (m : ExtremumMap) {d₁ d₂ : DitherSignal}
    (ha : d₁.amp = d₂.amp) (c : NewtonController) (R : ℝ) :
    reducedBound m d₁ c R = reducedBound m d₂ c R := by simp only [reducedBound_def, ha]

private lemma coords_abs_le_of_mem_closedBall (m : ExtremumMap) {R : ℝ}
    {Z : EuclideanSpace ℝ (Fin 2)}
    (hZ : Z ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R) :
    |Z 0| ≤ |m.hStar|⁻¹ + max R 0 ∧ |Z 1| ≤ |m.hStar|⁻¹ + max R 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hZ
  have h0 := (PiLp.norm_apply_le (Z - reducedFastState 0 (1 / m.hStar)) 0).trans hZ
  have h1 := (PiLp.norm_apply_le (Z - reducedFastState 0 (1 / m.hStar)) 1).trans hZ
  simp only [PiLp.sub_apply, reducedFastState_zero, reducedFastState_one, sub_zero, one_div,
    Real.norm_eq_abs] at h0 h1
  have hR : R ≤ max R 0 := le_max_left R 0
  have hinv : 0 ≤ |m.hStar|⁻¹ := inv_nonneg.mpr (abs_nonneg m.hStar)
  have h1' : |Z 1| ≤ |Z 1 - m.hStar⁻¹| + |m.hStar⁻¹| := by
    simpa [sub_add_cancel] using abs_add_le (Z 1 - m.hStar⁻¹) m.hStar⁻¹
  rw [abs_inv] at h1'; exact ⟨by linarith, by linarith⟩

private lemma abs_amp_sin_le (d : DitherSignal) (tBar : ℝ) : |d.amp * Real.sin tBar| ≤ d.amp := by
  rw [abs_mul, abs_of_nonneg d.amp_pos.le]
  exact mul_le_of_le_one_right d.amp_pos.le (Real.abs_sin_le_one tBar)

private lemma abs_hess_cos_le (d : DitherSignal) (tBar : ℝ) :
    |-(8 / d.amp ^ 2) * Real.cos (2 * tBar)| ≤ 8 / d.amp ^ 2 := by
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma abs_phasePlant_le (m : ExtremumMap) (d : DitherSignal) {B : ℝ} (hB : 0 ≤ B)
    {θ : ℝ} (tBar : ℝ) (hθ : |θ| ≤ B) :
    |m.qStar + (m.hStar / 2) * (θ + d.amp * Real.sin tBar) ^ 2| ≤
      |m.qStar| + (|m.hStar| / 2) * (B + d.amp) ^ 2 := by
  have ha := d.amp_pos.le; have hsin := abs_amp_sin_le d tBar
  have hsq : (θ + d.amp * Real.sin tBar) ^ 2 ≤ (B + d.amp) ^ 2 := by
    rw [← sq_abs (θ + d.amp * Real.sin tBar)]
    exact sq_le_sq' (by linarith [abs_nonneg (θ + d.amp * Real.sin tBar)])
      ((abs_add_le _ _).trans (add_le_add hθ hsin))
  have h2 : |m.hStar / 2| = |m.hStar| / 2 := by rw [abs_div]; norm_num
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, h2, abs_of_nonneg (sq_nonneg (θ + d.amp * Real.sin tBar))]; gcongr

private lemma abs_phasePlant_sub_le (m : ExtremumMap) (d : DitherSignal) {B : ℝ}
    {θ₁ θ₂ : ℝ} (tBar : ℝ) (hθ₁ : |θ₁| ≤ B) (hθ₂ : |θ₂| ≤ B) :
    |(m.qStar + (m.hStar / 2) * (θ₁ + d.amp * Real.sin tBar) ^ 2) -
        (m.qStar + (m.hStar / 2) * (θ₂ + d.amp * Real.sin tBar) ^ 2)| ≤
      |m.hStar| * (B + d.amp) * |θ₁ - θ₂| := by
  have h2a : 0 ≤ 2 * d.amp := mul_nonneg two_pos.le d.amp_pos.le
  have hsin : |2 * d.amp * Real.sin tBar| ≤ 2 * d.amp := by
    rw [abs_mul, abs_of_nonneg h2a]; exact mul_le_of_le_one_right h2a (Real.abs_sin_le_one tBar)
  have hsum : |θ₁ + θ₂ + 2 * d.amp * Real.sin tBar| ≤ 2 * (B + d.amp) :=
    (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hθ₁ hθ₂)) hsin).trans_eq
      (by ring))
  have h2 : |m.hStar / 2| = |m.hStar| / 2 := by rw [abs_div]; norm_num
  rw [show (m.qStar + (m.hStar / 2) * (θ₁ + d.amp * Real.sin tBar) ^ 2) -
      (m.qStar + (m.hStar / 2) * (θ₂ + d.amp * Real.sin tBar) ^ 2) =
      (m.hStar / 2) * (θ₁ + θ₂ + 2 * d.amp * Real.sin tBar) * (θ₁ - θ₂) by ring,
    abs_mul, abs_mul, h2]
  exact (by gcongr : (|m.hStar| / 2) * |θ₁ + θ₂ + 2 * d.amp * Real.sin tBar| * |θ₁ - θ₂| ≤
    (|m.hStar| / 2) * (2 * (B + d.amp)) * |θ₁ - θ₂|).trans_eq (by ring)

/-- State Lipschitz bound for `reducedFastVectorField` on `closedBall (0, 1 / H^*) R` with
`ω`-independent constant `reducedLipZ m d c R`. -/
theorem norm_reducedFastVectorField_sub_le_Z (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) {R : ℝ} (tBar : ℝ) {Z W : EuclideanSpace ℝ (Fin 2)}
    (hZ : Z ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R)
    (hW : W ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R) (e : ℝ) :
    ‖reducedFastVectorField m d c tBar Z e - reducedFastVectorField m d c tBar W e‖ ≤
      reducedLipZ m d c R * ‖Z - W‖ := by
  set B := |m.hStar|⁻¹ + max R 0
  set M_y := |m.qStar| + (|m.hStar| / 2) * (B + d.amp) ^ 2
  set L_y := |m.hStar| * (B + d.amp)
  have hB : 0 ≤ B := by positivity
  have ha := d.amp_pos.le; have hc := c.gain_pos.le; have hωr := c.omegaR_pos.le
  obtain ⟨hZ0, hZ1⟩ := coords_abs_le_of_mem_closedBall m hZ
  obtain ⟨hW0, hW1⟩ := coords_abs_le_of_mem_closedBall m hW
  have hd0 : |Z 0 - W 0| ≤ ‖Z - W‖ := PiLp.norm_apply_le (Z - W) 0
  have hd1 : |Z 1 - W 1| ≤ ‖Z - W‖ := PiLp.norm_apply_le (Z - W) 1
  let yZ := m.qStar + (m.hStar / 2) * (Z 0 + d.amp * Real.sin tBar) ^ 2
  let yW := m.qStar + (m.hStar / 2) * (W 0 + d.amp * Real.sin tBar) ^ 2
  have hyZ := abs_phasePlant_le m d hB tBar hZ0; have hyW := abs_phasePlant_le m d hB tBar hW0
  have hy_diff : |yZ - yW| ≤ L_y * ‖Z - W‖ :=
    (abs_phasePlant_sub_le m d tBar hZ0 hW0).trans (mul_le_mul_of_nonneg_left hd0 (by positivity))
  have hsin := abs_amp_sin_le d tBar; have hcos := abs_hess_cos_le d tBar
  have hc0 : |reducedFastVectorField m d c tBar Z e 0 -
      reducedFastVectorField m d c tBar W e 0| ≤
      (c.gain * d.amp * M_y + c.gain * B * d.amp * L_y) * ‖Z - W‖ := by
    rw [reducedFastVectorField_eq_phase, reducedFastVectorField_eq_phase,
      reducedFastState_zero, reducedFastState_zero,
      show (-c.gain * Z 1 * (d.amp * Real.sin tBar * yZ) - c.gain * e) -
        (-c.gain * W 1 * (d.amp * Real.sin tBar * yW) - c.gain * e) =
        -c.gain * (d.amp * Real.sin tBar) * ((Z 1 - W 1) * yZ + W 1 * (yZ - yW)) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg hc]
    have htri : |(Z 1 - W 1) * yZ + W 1 * (yZ - yW)| ≤ ‖Z - W‖ * M_y + B * (L_y * ‖Z - W‖) :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
    have hbd : c.gain * (|d.amp * Real.sin tBar| * |(Z 1 - W 1) * yZ + W 1 * (yZ - yW)|) ≤
        c.gain * (d.amp * (‖Z - W‖ * M_y + B * (L_y * ‖Z - W‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsin htri (abs_nonneg _) ha) hc
    rw [mul_assoc]; exact hbd.trans_eq (by ring)
  have hc1 : |reducedFastVectorField m d c tBar Z e 1 -
      reducedFastVectorField m d c tBar W e 1| ≤
      (c.omegaR + c.omegaR * (8 / d.amp ^ 2) * L_y * B ^ 2 +
        2 * c.omegaR * (8 / d.amp ^ 2) * M_y * B) * ‖Z - W‖ := by
    rw [reducedFastVectorField_eq_phase, reducedFastVectorField_eq_phase,
      reducedFastState_one, reducedFastState_one]
    let kH := -(8 / d.amp ^ 2) * Real.cos (2 * tBar)
    have hZ1sq : Z 1 ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (Z 1)]; exact sq_le_sq' (by linarith [abs_nonneg (Z 1)]) hZ1
    have hsum1 : |Z 1 + W 1| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
    rw [show (c.omegaR * Z 1 - c.omegaR * (kH * yZ) * Z 1 ^ 2) -
        (c.omegaR * W 1 - c.omegaR * (kH * yW) * W 1 ^ 2) =
        c.omegaR * (Z 1 - W 1) - c.omegaR * kH *
          ((yZ - yW) * Z 1 ^ 2 + yW * (Z 1 + W 1) * (Z 1 - W 1)) by ring]
    refine (abs_sub _ _).trans ?_
    have hp : c.omegaR * |Z 1 - W 1| + c.omegaR * |kH| *
          (|yZ - yW| * Z 1 ^ 2 + |yW| * |Z 1 + W 1| * |Z 1 - W 1|) ≤
        (c.omegaR + c.omegaR * (8 / d.amp ^ 2) * L_y * B ^ 2 +
          2 * c.omegaR * (8 / d.amp ^ 2) * M_y * B) * ‖Z - W‖ :=
      (by gcongr : c.omegaR * |Z 1 - W 1| + c.omegaR * |kH| *
          (|yZ - yW| * Z 1 ^ 2 + |yW| * |Z 1 + W 1| * |Z 1 - W 1|) ≤
        c.omegaR * ‖Z - W‖ + c.omegaR * (8 / d.amp ^ 2) *
          (L_y * ‖Z - W‖ * B ^ 2 + M_y * (2 * B) * ‖Z - W‖)).trans_eq (by ring)
    refine (add_le_add (by rw [abs_mul, abs_of_nonneg hωr]) ?_).trans hp
    rw [abs_mul, abs_mul, abs_of_nonneg hωr]; gcongr
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg (sq_nonneg (Z 1))])
      (by rw [abs_mul, abs_mul]))
  rw [← reducedFastState_eta (reducedFastVectorField m d c tBar Z e -
    reducedFastVectorField m d c tBar W e)]
  exact (norm_reducedFastState_le _ _).trans
    ((add_le_add hc0 hc1).trans_eq (by rw [reducedLipZ_def]; ring))

/-- Global input Lipschitz bound in `e` with constant `reducedLipE c = c.gain`. -/
theorem norm_reducedFastVectorField_sub_le_E (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) (Z : EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : ℝ) :
    ‖reducedFastVectorField m d c tBar Z e₁ - reducedFastVectorField m d c tBar Z e₂‖ ≤
      reducedLipE c * ‖e₁ - e₂‖ := by
  have hdiff : reducedFastVectorField m d c tBar Z e₁ - reducedFastVectorField m d c tBar Z e₂ =
      reducedFastState (-c.gain * (e₁ - e₂)) 0 := by
    refine PiLp.ext fun i ↦ ?_; match i with | 0 => simp; ring | 1 => simp
  rw [hdiff]; refine (norm_reducedFastState_le _ _).trans ?_
  rw [abs_zero, add_zero, abs_mul, abs_neg, abs_of_nonneg c.gain_pos.le, Real.norm_eq_abs,
    reducedLipE_apply]

/-- Uniform `ω`-independent norm bound for `reducedFastVectorField m d c tBar Z e` on
`Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R`. -/
theorem norm_reducedFastVectorField_le (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) {R : ℝ} (tBar : ℝ) {Z : EuclideanSpace ℝ (Fin 2)}
    (hZ : Z ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R) (e : ℝ) :
    ‖reducedFastVectorField m d c tBar Z e‖ ≤ reducedBound m d c R + c.gain * |e| := by
  set B := |m.hStar|⁻¹ + max R 0; set M_y := |m.qStar| + (|m.hStar| / 2) * (B + d.amp) ^ 2
  have hB : 0 ≤ B := by positivity
  have ha := d.amp_pos.le; have hc := c.gain_pos.le; have hωr := c.omegaR_pos.le
  obtain ⟨hZ0, hZ1⟩ := coords_abs_le_of_mem_closedBall m hZ
  let yZ := m.qStar + (m.hStar / 2) * (Z 0 + d.amp * Real.sin tBar) ^ 2
  have hyZ := abs_phasePlant_le m d hB tBar hZ0
  have hsin := abs_amp_sin_le d tBar; have hcos := abs_hess_cos_le d tBar
  have hZ1sq : Z 1 ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (Z 1)]; exact sq_le_sq' (by linarith [abs_nonneg (Z 1)]) hZ1
  have h0 : |reducedFastVectorField m d c tBar Z e 0| ≤
      c.gain * B * d.amp * M_y + c.gain * |e| := by
    rw [reducedFastVectorField_eq_phase, reducedFastState_zero]
    have htri : |-c.gain * Z 1 * (d.amp * Real.sin tBar * yZ) - c.gain * e| ≤
        c.gain * |Z 1| * (|d.amp * Real.sin tBar| * |yZ|) + c.gain * |e| :=
      (abs_sub _ _).trans (add_le_add (by simp [abs_mul, abs_of_nonneg hc])
        (by rw [abs_mul, abs_of_nonneg hc]))
    exact htri.trans (by
      calc c.gain * |Z 1| * (|d.amp * Real.sin tBar| * |yZ|) + c.gain * |e|
          ≤ c.gain * B * (d.amp * M_y) + c.gain * |e| := by gcongr
        _ = _ := by ring)
  have h1 : |reducedFastVectorField m d c tBar Z e 1| ≤
      c.omegaR * B + c.omegaR * (8 / d.amp ^ 2) * M_y * B ^ 2 := by
    rw [reducedFastVectorField_eq_phase, reducedFastState_one]
    have htri : |c.omegaR * Z 1 - c.omegaR * (-(8 / d.amp ^ 2) * Real.cos (2 * tBar) * yZ) *
          Z 1 ^ 2| ≤
        c.omegaR * |Z 1| +
          c.omegaR * (|-(8 / d.amp ^ 2) * Real.cos (2 * tBar)| * |yZ|) * Z 1 ^ 2 :=
      (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg hωr])
        (by simp [abs_mul, abs_of_nonneg hωr, abs_of_nonneg (sq_nonneg (Z 1))]))
    exact htri.trans (by
      calc c.omegaR * |Z 1| +
              c.omegaR * (|-(8 / d.amp ^ 2) * Real.cos (2 * tBar)| * |yZ|) * Z 1 ^ 2
          ≤ c.omegaR * B + c.omegaR * ((8 / d.amp ^ 2) * M_y) * B ^ 2 := by gcongr
        _ = _ := by ring)
  rw [← reducedFastState_eta (reducedFastVectorField m d c tBar Z e)]
  exact (norm_reducedFastState_le _ _).trans
    ((add_le_add h0 h1).trans_eq (by rw [reducedBound_def]; ring))

/-! ### 3. Integral-Equation Equivalence and Finite-Horizon Periodic Averaging Bridge -/

private lemma intervalIntegrable_smul_const {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (v : EuclideanSpace ℝ (Fin 2)) :
    IntervalIntegrable (fun s ↦ f s • v) volume a b :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hf).smul_const v)

/-- Converts pointwise right-derivatives on `[0, L)` into the Carathéodory integral equation for
`Z tBar = reducedFastState (θhat (tBar / ω) - θ^*) (gamma (tBar / ω))` on `[0, L * ω]`. -/
theorem integral_eq_of_hasDerivWithinAt_reduced {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {θhat gamma e : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hθ_cont : ContinuousOn θhat (Set.Icc 0 L))
    (hγ_cont : ContinuousOn gamma (Set.Icc 0 L))
    (hθ_deriv : ∀ t ∈ Set.Ico 0 L,
      HasDerivWithinAt θhat (-c.gain * gamma t *
        gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t -
        c.gain * e (d.omega * t)) (Set.Ici t) t)
    (hγ_deriv : ∀ t ∈ Set.Ico 0 L,
      HasDerivWithinAt gamma (riccatiFilterRHS c.omegaR
        (hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
        (gamma t)) (Set.Ici t) t)
    (he_int : IntervalIntegrable e volume 0 (L * d.omega)) :
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun tBar ↦ reducedFastState (θhat (tBar / d.omega) - m.thetaStar) (gamma (tBar / d.omega))
    ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      Z tBar = Z 0 +
        d.omega⁻¹ • ∫ s in (0 : ℝ)..tBar, reducedFastVectorField m d c s (Z s) (e s) := by
  intro Z tBar htBar
  have hω_pos := d.omega_pos
  have hdiv_mem : Set.MapsTo (fun s ↦ s / d.omega) (Set.Icc 0 (L * d.omega)) (Set.Icc 0 L) :=
    fun s hs ↦ ⟨div_nonneg hs.1 hω_pos.le, (div_le_iff₀ hω_pos).mpr hs.2⟩
  have hZ_cont : ContinuousOn Z (Set.Icc 0 (L * d.omega)) := continuousOn_reducedFastState
    ((hθ_cont.comp (continuousOn_id.div_const d.omega) hdiv_mem).sub continuousOn_const)
    (hγ_cont.comp (continuousOn_id.div_const d.omega) hdiv_mem)
  have hZ_deriv : ∀ s ∈ Set.Ioo 0 tBar,
      HasDerivWithinAt Z (d.omega⁻¹ • reducedFastVectorField m d c s (Z s) (e s))
        (Set.Ioi s) s := fun s hs ↦ by
    have hs_mem : s / d.omega ∈ Set.Ico 0 L :=
      ⟨div_nonneg hs.1.le hω_pos.le, (div_lt_iff₀ hω_pos).mpr (hs.2.trans_le htBar.2)⟩
    have hdiv_d : HasDerivAt (fun u : ℝ ↦ u / d.omega) d.omega⁻¹ s := by
      simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' s).mul_const d.omega⁻¹
    have hmap : Set.MapsTo (fun u : ℝ ↦ u / d.omega) (Set.Ioi s) (Set.Ici (s / d.omega)) :=
      fun _ hu ↦ div_le_div_of_nonneg_right (le_of_lt hu) hω_pos.le
    have h0_d := ((hθ_deriv (s / d.omega) hs_mem).comp s hdiv_d.hasDerivWithinAt hmap).sub_const
      m.thetaStar
    have h1_d := (hγ_deriv (s / d.omega) hs_mem).comp s hdiv_d.hasDerivWithinAt hmap
    let b0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let b1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    rw [show Z = fun u ↦ (θhat (u / d.omega) - m.thetaStar) • b0 + gamma (u / d.omega) • b1 from
      funext fun u ↦ reducedFastState_eq_smul_basis _ _]
    refine ((h0_d.smul_const b0).add (h1_d.smul_const b1)).congr_deriv ?_
    have hωs : d.omega * (s / d.omega) = s := mul_div_cancel₀ s hω_pos.ne'
    refine PiLp.ext fun i ↦ ?_; match i with
    | 0 => simp [b0, b1, hωs, smul_eq_mul]; ring
    | 1 => simp [b0, b1, smul_eq_mul]; ring
  have hF0_cont : ContinuousOn (fun s ↦ reducedFastVectorField m d c s (Z s) 0)
      (Set.Icc 0 (L * d.omega)) :=
    (continuous_reducedFastVectorField m d c).comp_continuousOn
      (continuousOn_id.prodMk (hZ_cont.prodMk continuousOn_const))
  have h0_int : IntervalIntegrable (fun s ↦ reducedFastVectorField m d c s (Z s) 0)
      volume 0 tBar := (hF0_cont.mono (by
    rw [Set.uIcc_of_le htBar.1]; exact Set.Icc_subset_Icc_right htBar.2)).intervalIntegrable
  have he_t : IntervalIntegrable e volume 0 tBar := he_int.mono_set (by
    rw [Set.uIcc_of_le htBar.1, Set.uIcc_of_le (mul_nonneg hL hω_pos.le)]
    exact Set.Icc_subset_Icc_right htBar.2)
  have hadd : ∀ s, reducedFastVectorField m d c s (Z s) (e s) =
      reducedFastVectorField m d c s (Z s) 0 +
        (-c.gain * e s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := fun s ↦ by
    refine PiLp.ext fun i ↦ ?_; match i with | 0 => simp; ring | 1 => simp
  have hF_int : IntervalIntegrable
      (fun s ↦ d.omega⁻¹ • reducedFastVectorField m d c s (Z s) (e s)) volume 0 tBar := by
    simp_rw [hadd]
    exact (h0_int.add (intervalIntegrable_smul_const (he_t.const_mul (-c.gain)) _)).smul d.omega⁻¹
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hZ_cont.mono (by rw [Set.uIcc_of_le htBar.1]; exact Set.Icc_subset_Icc_right htBar.2))
    (fun s hs ↦ hZ_deriv s (by rw [min_eq_left htBar.1, max_eq_right htBar.1] at hs; exact hs))
    hF_int
  rw [intervalIntegral.integral_smul] at hftc; exact eq_add_of_sub_eq' hftc.symm

/-- Integral-equation characterization for `IsClosedLoopSETNewtonESSol` on `[0, L * ω]`. -/
theorem integral_eq_of_isClosedLoopSETNewtonESSol {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts)
    (he_int : IntervalIntegrable (fun s ↦ samplingError ts gamma (fun t ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
      (s / d.omega)) volume 0 (L * d.omega)) :
    let e : ℝ → ℝ := fun s ↦ samplingError ts gamma (fun t ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
      (s / d.omega)
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun tBar ↦ reducedFastState (θhat (tBar / d.omega) - m.thetaStar) (gamma (tBar / d.omega))
    ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      Z tBar = Z 0 +
        d.omega⁻¹ • ∫ s in (0 : ℝ)..tBar, reducedFastVectorField m d c s (Z s) (e s) :=
  integral_eq_of_hasDerivWithinAt_reduced hL
    (h.continuousOn_thetaHat.mono fun _ ht ↦ ht.1)
    (h.continuousOn_gamma.mono fun _ ht ↦ ht.1)
    (fun t ht ↦ by
      simpa only [mul_div_cancel_left₀ t d.omega_pos.ne'] using
        h.hasDerivWithinAt_thetaHat_iss ht.1)
    (fun t ht ↦ h.hasDerivWithinAt_gamma ht.1) he_int

private noncomputable def clampError (M_e u : ℝ) : ℝ := max (-M_e) (min M_e u)

private lemma abs_clampError_le {M_e : ℝ} (hMe : 0 ≤ M_e) (u : ℝ) : |clampError M_e u| ≤ M_e :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampError_eq_self {M_e u : ℝ} (hu : |u| ≤ M_e) : clampError M_e u = u := by
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu; rw [clampError, min_eq_right hu2, max_eq_right hu1]

private lemma abs_clampError_sub_le (M_e u v : ℝ) :
    |clampError M_e u - clampError M_e v| ≤ |u - v| :=
  (abs_max_sub_max_le_max (-M_e) _ (-M_e) _).trans
    (max_le (by simp [sub_self, abs_zero])
      ((abs_min_sub_min_le_max M_e u M_e v).trans (by simp [sub_self, abs_zero])))

private lemma partition_mem_Icc {B : ℝ} {k_m : ℕ} {τ : ℕ → ℝ}
    (hτ_zero : τ 0 = 0) (hτ_end : τ k_m = B) (hτ_mono : ∀ j < k_m, τ j ≤ τ (j + 1)) :
    ∀ j ≤ k_m, τ j ∈ Set.Icc 0 B := by
  intro j hj
  have h0j : τ 0 ≤ τ j := by
    induction j with
    | zero => exact le_rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hj)).trans (hτ_mono k hj)
  have hjm : τ j ≤ τ k_m := by
    have hdiff : ∀ d, j + d ≤ k_m → τ j ≤ τ (j + d) := fun d ↦ by
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd => intro hd; exact (ihd (Nat.le_of_succ_le hd)).trans (hτ_mono (j + d) hd)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact hdiff d le_rfl
  exact ⟨hτ_zero ▸ h0j, hjm.trans_eq hτ_end⟩

private lemma continuousOn_reducedAvg_zero {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {X : ℝ → EuclideanSpace ℝ (Fin 2)} {S : Set ℝ}
    (hX : ContinuousOn X S) :
    ContinuousOn (fun r ↦ reducedAveragedVectorField m d c (X r) 0) S := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hX
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hX
  exact continuousOn_reducedFastState
    ((((continuousOn_const.mul h1).mul continuousOn_const).mul h0).sub continuousOn_const)
    ((continuousOn_const.mul h1).sub (continuousOn_const.mul (h1.pow 2)))

/-- Shifted finite-horizon `O(1 / ω + η_e)` averaging bound on `[0, L * ω]` via
`ODE.BanachPeriodicAveraging.norm_sub_averaged_le_on_Icc` with phase offset `t₀`. -/
theorem norm_reducedFastState_sub_averaged_le_on_Icc_shift {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {R L M_e η_e t₀ : ℝ} (hL : 0 ≤ L) (hMe : 0 ≤ M_e)
    {Z Z_av : ℝ → EuclideanSpace ℝ (Fin 2)} {e e_av : ℝ → ℝ}
    (hZ_cont : ContinuousOn Z (Set.Icc 0 (L * d.omega)))
    (hZav_cont : ContinuousOn Z_av (Set.Icc 0 (L * d.omega)))
    (hZ_mem : ∀ s ∈ Set.Icc 0 (L * d.omega),
      Z s ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R)
    (hZav_mem : ∀ s ∈ Set.Icc 0 (L * d.omega),
      Z_av s ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R)
    (hZ_sol : ∀ s ∈ Set.Icc 0 (L * d.omega),
      Z s = Z 0 + d.omega⁻¹ • ∫ r in (0 : ℝ)..s, reducedFastVectorField m d c (t₀ + r) (Z r) (e r))
    (hZav_sol : ∀ s ∈ Set.Icc 0 (L * d.omega),
      Z_av s = Z_av 0 +
        d.omega⁻¹ • ∫ r in (0 : ℝ)..s, reducedAveragedVectorField m d c (Z_av r) (e_av r))
    (he_int : IntervalIntegrable e volume 0 (L * d.omega))
    (he_bd : ∀ s ∈ Set.Icc 0 (L * d.omega), |e s| ≤ M_e)
    (heav_bd : ∀ s ∈ Set.Icc 0 (L * d.omega), |e_av s| ≤ M_e)
    (he_L1 : d.omega⁻¹ * ∫ s in (0 : ℝ)..(L * d.omega), |e s - e_av s| ≤ η_e)
    {k_m : ℕ} {τ : ℕ → ℝ} {e_val : ℕ → ℝ}
    (hτ_zero : τ 0 = 0) (hτ_end : τ k_m = L * d.omega) (hτ_mono : ∀ j < k_m, τ j ≤ τ (j + 1))
    (heav_pc : ∀ j < k_m, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)), e_av s = e_val j) :
    let L_Z := reducedLipZ m d c R
    let M_F := reducedBound m d c R + c.gain * M_e
    ∀ s ∈ Set.Icc 0 (L * d.omega),
      ‖Z s - Z_av s‖ ≤
        (‖Z 0 - Z_av 0‖ + c.gain * η_e +
          (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * (k_m : ℝ) * M_F * (2 * Real.pi)) / d.omega) *
          Real.exp (L_Z * L) := by
  intro L_Z M_F s hs
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r W u ↦ reducedFastVectorField m d c (t₀ + r) W (clampError M_e u)
  have hω_pos := d.omega_pos; have hB : 0 ≤ L * d.omega := mul_nonneg hL hω_pos.le
  have hB_eq : L / d.omega⁻¹ = L * d.omega := by field_simp [hω_pos.ne']
  have hcl0 : clampError M_e 0 = 0 := clampError_eq_self (by simpa using hMe)
  have hF_per : ∀ r W u, F (r + 2 * Real.pi) W u = F r W u := fun r W u ↦ by
    dsimp [F]; rw [show t₀ + (r + 2 * Real.pi) = (t₀ + r) + 2 * Real.pi by ring]
    exact periodic_reducedFastVectorField m d c W (clampError M_e u) (t₀ + r)
  have hF_int : ∀ W u, IntervalIntegrable (fun r ↦ F r W u) volume 0 (2 * Real.pi) :=
    fun W u ↦ ((continuous_reducedFastVectorField_time m d c W (clampError M_e u)).comp
      (continuous_const.add continuous_id)).intervalIntegrable 0 (2 * Real.pi)
  have hF_avg : ∀ W u, ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) F W u =
      reducedAveragedVectorField m d c W (clampError M_e u) := fun W u ↦ by
    rw [ODE.BanachPeriodicAveraging.averagedField_def, show (fun r ↦ F r W u) =
        fun r ↦ reducedFastVectorField m d c (t₀ + r) W (clampError M_e u) from rfl,
      intervalIntegral.integral_comp_add_left (fun r ↦ reducedFastVectorField m d c r W
        (clampError M_e u)) t₀ (a := 0) (b := 2 * Real.pi),
      add_zero, (periodic_reducedFastVectorField m d c W
        (clampError M_e u)).intervalIntegral_add_eq t₀ 0, zero_add]
    simpa [ODE.BanachPeriodicAveraging.averagedField_def] using
      averagedField_reducedFastVectorField m d c W (clampError M_e u)
  have hF_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ F p.1 p.2.1 p.2.2) :=
    (continuous_reducedFastVectorField m d c).comp
      ((continuous_const.add continuous_fst).prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_const.max (continuous_const.min continuous_id)).comp
          (continuous_snd.comp continuous_snd))))
  have hF_lipX : ∀ r, ∀ W₁ ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R,
      ∀ W₂ ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R, ∀ u,
      ‖F r W₁ u - F r W₂ u‖ ≤ L_Z * ‖W₁ - W₂‖ :=
    fun r W₁ hW₁ W₂ hW₂ u ↦ norm_reducedFastVectorField_sub_le_Z m d c (t₀ + r) hW₁ hW₂ _
  have hF_lipU : ∀ r, ∀ W ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R, ∀ u v,
      ‖F r W u - F r W v‖ ≤ c.gain * ‖u - v‖ := fun r W _ u v ↦
    (norm_reducedFastVectorField_sub_le_E m d c (t₀ + r) W _ _).trans <| by
      rw [reducedLipE_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_clampError_sub_le M_e u v) c.gain_pos.le
  have hF_bd : ∀ r, ∀ W ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R, ∀ u,
      ‖F r W u‖ ≤ M_F := fun r W hW u ↦
    (norm_reducedFastVectorField_le m d c (t₀ + r) hW (clampError M_e u)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_clampError_le hMe u) c.gain_pos.le))
  have heav_int : IntervalIntegrable e_av volume 0 (L * d.omega) := by
    have hprefix : ∀ j ≤ k_m, IntervalIntegrable e_av volume 0 (τ j) := fun j hj ↦ by
      induction j with
      | zero => rw [hτ_zero]
      | succ j ih =>
        have hae : (fun _ : ℝ ↦ e_val j) =ᵐ[volume.restrict (Set.uIoc (τ j) (τ (j + 1)))]
            e_av := by
          have hne : ∀ᵐ r ∂volume, r ≠ τ (j + 1) := ae_iff.mpr (by simp)
          filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne]
            with r hr hr_ne
          rw [Set.uIoc_of_le (hτ_mono j hj)] at hr
          exact (heav_pc j hj r ⟨hr.1, lt_of_le_of_ne hr.2 hr_ne⟩).symm
        exact (ih (Nat.le_of_succ_le hj)).trans (intervalIntegrable_const.congr_ae hae)
    simpa [hτ_end] using hprefix k_m le_rfl
  have hcl_int : ∀ {u : ℝ → ℝ}, IntervalIntegrable u volume 0 (L * d.omega) →
      (∀ r ∈ Set.Icc 0 (L * d.omega), |u r| ≤ M_e) →
      IntervalIntegrable (fun r ↦ clampError M_e (u r)) volume 0 (L * d.omega) :=
    fun hu hub ↦ hu.congr fun r hr ↦ by
      rw [Set.uIoc_of_le hB] at hr; exact (clampError_eq_self (hub r ⟨hr.1.le, hr.2⟩)).symm
  have hF_split : ∀ (X : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ),
      ContinuousOn X (Set.Icc 0 (L * d.omega)) →
      IntervalIntegrable (fun r ↦ clampError M_e (u r)) volume 0 (L * d.omega) →
      IntervalIntegrable (fun r ↦ F r (X r) (u r)) volume 0 (L * d.omega) := fun X u hX hu ↦ by
    have h0 := (hF_cont.comp_continuousOn (continuousOn_id.prodMk
      (hX.prodMk (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ))
        (Set.Icc 0 (L * d.omega)))))).intervalIntegrable_of_Icc (μ := volume) hB
    rw [show (fun r ↦ F r (X r) (u r)) = fun r ↦ F r (X r) 0 +
        (-c.gain * clampError M_e (u r)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from by
      ext r i; match i with | 0 => simp [F, hcl0]; ring | 1 => simp [F]]
    exact h0.add (intervalIntegrable_smul_const (hu.const_mul (-c.gain)) _)
  have hZav_avg0 := continuousOn_reducedAvg_zero (m := m) (d := d) (c := c) hZav_cont
  have hFav_int : IntervalIntegrable
      (fun r ↦ ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) F (Z_av r) (e_av r))
      volume 0 (L * d.omega) := by
    rw [show
        (fun r ↦ ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) F (Z_av r) (e_av r)) =
        fun r ↦ reducedAveragedVectorField m d c (Z_av r) 0 +
          (-c.gain * clampError M_e (e_av r)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from by
      ext r i; rw [hF_avg]; match i with | 0 => simp; ring | 1 => simp]
    exact (hZav_avg0.intervalIntegrable_of_Icc hB).add
      (intervalIntegrable_smul_const ((hcl_int heav_int heav_bd).const_mul (-c.gain)) _)
  have hτ_mem := partition_mem_Icc hτ_zero hτ_end hτ_mono
  have hcell_int : ∀ j < k_m, IntervalIntegrable
      (fun r ↦ F r (Z_av r) (e_val j) -
        ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) F (Z_av r) (e_val j))
      volume (τ j) (τ (j + 1)) := fun j hj ↦ by
    have hτ_sub : Set.Icc (τ j) (τ (j + 1)) ⊆ Set.Icc 0 (L * d.omega) :=
      Set.Icc_subset_Icc (hτ_mem j (Nat.le_of_succ_le hj)).1 (hτ_mem (j + 1) hj).2
    have h1 : ContinuousOn (fun r ↦ F r (Z_av r) (e_val j)) (Set.Icc (τ j) (τ (j + 1))) :=
      hF_cont.comp_continuousOn (continuousOn_id.prodMk ((hZav_cont.mono hτ_sub).prodMk
        (continuousOn_const : ContinuousOn (fun _ ↦ e_val j) (Set.Icc (τ j) (τ (j + 1))))))
    have h2 : ContinuousOn
        (fun r ↦ ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) F (Z_av r) (e_val j))
        (Set.Icc (τ j) (τ (j + 1))) := by
      rw [show
          (fun r ↦ ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) F (Z_av r) (e_val j)) =
          fun r ↦ reducedAveragedVectorField m d c (Z_av r) 0 +
            (-c.gain * clampError M_e (e_val j)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from by
        ext r i; rw [hF_avg]; match i with | 0 => simp; ring | 1 => simp]
      exact (hZav_avg0.mono hτ_sub).add continuousOn_const
    exact (h1.sub h2).intervalIntegrable_of_Icc (μ := volume) (hτ_mono j hj)
  have hmain := ODE.BanachPeriodicAveraging.norm_sub_averaged_le_on_Icc
    (T := 2 * Real.pi) (ε := d.omega⁻¹) (L := L)
    (L_x := L_Z) (L_u := c.gain) (M_F := M_F) (η_u := η_e) Real.two_pi_pos (inv_pos.mpr hω_pos)
    hL (reducedLipZ_nonneg m d c R) c.gain_pos.le
    (add_nonneg (reducedBound_nonneg m d c R) (mul_nonneg c.gain_pos.le hMe))
    hF_per hF_int hF_lipX hF_lipU hF_bd
    (by simpa only [hB_eq] using hZ_cont) (by simpa only [hB_eq] using hZav_cont)
    (by simpa only [hB_eq] using hZ_mem) (by simpa only [hB_eq] using hZav_mem)
    (fun r hr ↦ by
      rw [hB_eq] at hr; rw [hZ_sol r hr]; congr 2
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hu; dsimp only [F]
      rw [clampError_eq_self (he_bd u ⟨hu.1, hu.2.trans hr.2⟩)])
    (fun r hr ↦ by
      rw [hB_eq] at hr; rw [hZav_sol r hr]; congr 2
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hu
      rw [hF_avg, clampError_eq_self (heav_bd u ⟨hu.1, hu.2.trans hr.2⟩)])
    (by simpa only [hB_eq] using hF_split Z e hZ_cont (hcl_int he_int he_bd))
    (by simpa only [hB_eq] using hFav_int)
    (by simpa only [hB_eq] using hF_split Z_av e hZav_cont (hcl_int he_int he_bd))
    (by simpa only [hB_eq] using hF_split Z_av e_av hZav_cont (hcl_int heav_int heav_bd))
    (by simpa only [hB_eq] using (he_int.sub heav_int).norm)
    (by simpa only [hB_eq, Real.norm_eq_abs] using he_L1)
    hτ_zero (by rw [hB_eq, hτ_end]) hτ_mono heav_pc hcell_int s (by rwa [hB_eq])
  simpa only [div_eq_mul_inv] using hmain

/-- Finite-horizon `O(1 / ω + η_e)` averaging bound on `[0, L * ω]` via
`ODE.BanachPeriodicAveraging.norm_sub_averaged_le_on_Icc`. -/
theorem norm_reducedFastState_sub_averaged_le_on_Icc {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {R L M_e η_e : ℝ} (hL : 0 ≤ L) (hMe : 0 ≤ M_e)
    {Z Z_av : ℝ → EuclideanSpace ℝ (Fin 2)} {e e_av : ℝ → ℝ}
    (hZ_cont : ContinuousOn Z (Set.Icc 0 (L * d.omega)))
    (hZav_cont : ContinuousOn Z_av (Set.Icc 0 (L * d.omega)))
    (hZ_mem : ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      Z tBar ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R)
    (hZav_mem : ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      Z_av tBar ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R)
    (hZ_sol : ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      Z tBar = Z 0 + d.omega⁻¹ • ∫ s in (0 : ℝ)..tBar, reducedFastVectorField m d c s (Z s) (e s))
    (hZav_sol : ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      Z_av tBar = Z_av 0 +
        d.omega⁻¹ • ∫ s in (0 : ℝ)..tBar, reducedAveragedVectorField m d c (Z_av s) (e_av s))
    (he_int : IntervalIntegrable e volume 0 (L * d.omega))
    (he_bd : ∀ tBar ∈ Set.Icc 0 (L * d.omega), |e tBar| ≤ M_e)
    (heav_bd : ∀ tBar ∈ Set.Icc 0 (L * d.omega), |e_av tBar| ≤ M_e)
    (he_L1 : d.omega⁻¹ * ∫ s in (0 : ℝ)..(L * d.omega), |e s - e_av s| ≤ η_e)
    {k_m : ℕ} {τ : ℕ → ℝ} {e_val : ℕ → ℝ}
    (hτ_zero : τ 0 = 0) (hτ_end : τ k_m = L * d.omega) (hτ_mono : ∀ j < k_m, τ j ≤ τ (j + 1))
    (heav_pc : ∀ j < k_m, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)), e_av s = e_val j) :
    let L_Z := reducedLipZ m d c R
    let M_F := reducedBound m d c R + c.gain * M_e
    ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      ‖Z tBar - Z_av tBar‖ ≤
        (‖Z 0 - Z_av 0‖ + c.gain * η_e +
          (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * (k_m : ℝ) * M_F * (2 * Real.pi)) / d.omega) *
          Real.exp (L_Z * L) :=
  norm_reducedFastState_sub_averaged_le_on_Icc_shift (t₀ := 0) hL hMe hZ_cont hZav_cont hZ_mem
    hZav_mem (by simpa only [zero_add] using hZ_sol) hZav_sol he_int he_bd heav_bd he_L1 hτ_zero
    hτ_end hτ_mono heav_pc

private lemma mem_nhdsWithin_Ici_of_Ico_bridge {a b s : ℝ} (hs : s ∈ Set.Ico a b) :
    Set.Icc a b ∈ 𝓝[≥] s := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio b, IsOpen.mem_nhds isOpen_Iio hs.2, fun _ hy ↦ ⟨hs.1.trans hy.2, hy.1.le⟩⟩

/-- Finite-horizon `O(1 / ω)` averaging bound on `[0, L * ω]` for continuous-time Newton-ES
(`IsContinuousNewtonESSolOn`, `e = 0`, `η_e = 0`, `k_m = 1`). -/
theorem norm_continuousNewtonES_sub_averaged_le_on_Icc {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {R L : ℝ} (hL : 0 ≤ L)
    {θhat gamma : ℝ → ℝ} {Z_av : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsContinuousNewtonESSolOn m d c θhat gamma (Set.Icc 0 L))
    (hZav_cont : ContinuousOn Z_av (Set.Icc 0 (L * d.omega)))
    (hZ_mem : ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      reducedFastState (θhat (tBar / d.omega) - m.thetaStar) (gamma (tBar / d.omega)) ∈
        Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R)
    (hZav_mem : ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      Z_av tBar ∈ Metric.closedBall (reducedFastState 0 (1 / m.hStar)) R)
    (hZav_sol : ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      Z_av tBar = Z_av 0 +
        d.omega⁻¹ • ∫ s in (0 : ℝ)..tBar, reducedAveragedVectorField m d c (Z_av s) 0) :
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun tBar ↦ reducedFastState (θhat (tBar / d.omega) - m.thetaStar) (gamma (tBar / d.omega))
    let L_Z := reducedLipZ m d c R
    let M_F := reducedBound m d c R
    ∀ tBar ∈ Set.Icc 0 (L * d.omega),
      ‖Z tBar - Z_av tBar‖ ≤
        (‖Z 0 - Z_av 0‖ +
          (2 * L_Z * M_F * L * (2 * Real.pi) + 2 * M_F * (2 * Real.pi)) / d.omega) *
          Real.exp (L_Z * L) := by
  intro Z L_Z M_F tBar htBar
  have hω_pos := d.omega_pos
  have hθ_cont : ContinuousOn θhat (Set.Icc 0 L) := fun t ht ↦ (hsol t ht).1.continuousWithinAt
  have hγ_cont : ContinuousOn gamma (Set.Icc 0 L) := fun t ht ↦ (hsol t ht).2.continuousWithinAt
  have hdiv_mem : Set.MapsTo (fun s ↦ s / d.omega) (Set.Icc 0 (L * d.omega)) (Set.Icc 0 L) :=
    fun s hs ↦ ⟨div_nonneg hs.1 hω_pos.le, (div_le_iff₀ hω_pos).mpr hs.2⟩
  have hZ_cont : ContinuousOn Z (Set.Icc 0 (L * d.omega)) := continuousOn_reducedFastState
    ((hθ_cont.comp (continuousOn_id.div_const d.omega) hdiv_mem).sub continuousOn_const)
    (hγ_cont.comp (continuousOn_id.div_const d.omega) hdiv_mem)
  have hZ_sol := integral_eq_of_hasDerivWithinAt_reduced (e := 0) hL hθ_cont hγ_cont
    (fun t ht ↦ by simpa only [Pi.zero_apply, mul_zero, sub_zero] using
      ((hsol t (Set.Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin
        (mem_nhdsWithin_Ici_of_Ico_bridge ht)).mono (fun _ h ↦ h))
    (fun t ht ↦ ((hsol t (Set.Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin
      (mem_nhdsWithin_Ici_of_Ico_bridge ht)).mono (fun _ h ↦ h)) IntervalIntegrable.zero
  have hb := norm_reducedFastState_sub_averaged_le_on_Icc (R := R) (L := L) (M_e := 0) (η_e := 0)
    (e := 0) (e_av := 0) hL le_rfl hZ_cont hZav_cont hZ_mem hZav_mem hZ_sol hZav_sol
    IntervalIntegrable.zero (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (by simp)
    (k_m := 1) (τ := fun j ↦ if j = 0 then 0 else L * d.omega) (e_val := fun _ ↦ 0)
    rfl rfl (fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simp [mul_nonneg hL hω_pos.le])
    (fun _ _ _ _ ↦ rfl) tBar htBar
  simpa only [mul_zero, add_zero, Nat.cast_one, mul_one] using hb

/-! ### 4. Explicit Closed-Form Nonlinear Averaged Comparison Curve -/

/-- Closed-form inverse-Hessian coordinate `γ_av(s)` on `[s₀, ∞)` starting at `γ₀`. -/
noncomputable def reducedAvgGamma (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ γ₀ s : ℝ) : ℝ :=
  riccatiAvgExact m.hStar (c.omegaR / d.omega) γ₀ (s - s₀)

/-- Definitional equation for `reducedAvgGamma`. -/
theorem reducedAvgGamma_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ γ₀ : ℝ) :
    reducedAvgGamma m d c s₀ γ₀ = fun s ↦
      riccatiAvgExact m.hStar (c.omegaR / d.omega) γ₀ (s - s₀) := by rfl

/-- Pointwise evaluation formula for `reducedAvgGamma`. -/
@[simp, grind =]
theorem reducedAvgGamma_apply (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ γ₀ s : ℝ) :
    reducedAvgGamma m d c s₀ γ₀ s =
      riccatiAvgExact m.hStar (c.omegaR / d.omega) γ₀ (s - s₀) := by rfl

/-- Initial value `reducedAvgGamma m d c s₀ γ₀ s₀ = γ₀`. -/
theorem reducedAvgGamma_self (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ γ₀ : ℝ) : reducedAvgGamma m d c s₀ γ₀ s₀ = γ₀ := by simp

/-- Closed-form parameter-error coordinate `θ_av(s)` on `[s₀, ∞)` for `e_av = 0`. -/
noncomputable def reducedAvgTheta (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ s : ℝ) : ℝ :=
  θ₀ * Real.exp (-∫ u in s₀..s,
    (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar * reducedAvgGamma m d c s₀ γ₀ u)

/-- Definitional equation for `reducedAvgTheta`. -/
theorem reducedAvgTheta_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ : ℝ) :
    reducedAvgTheta m d c s₀ θ₀ γ₀ = fun s ↦
      θ₀ * Real.exp (-∫ u in s₀..s,
        (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar *
          reducedAvgGamma m d c s₀ γ₀ u) := by rfl

/-- Pointwise evaluation formula for `reducedAvgTheta`. -/
@[simp, grind =]
theorem reducedAvgTheta_apply (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ s : ℝ) :
    reducedAvgTheta m d c s₀ θ₀ γ₀ s =
      θ₀ * Real.exp (-∫ u in s₀..s,
        (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar *
          reducedAvgGamma m d c s₀ γ₀ u) := by rfl

/-- Initial value `reducedAvgTheta m d c s₀ θ₀ γ₀ s₀ = θ₀`. -/
theorem reducedAvgTheta_self (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ : ℝ) : reducedAvgTheta m d c s₀ θ₀ γ₀ s₀ = θ₀ := by simp

/-- Explicit 2D nonlinear averaged comparison curve `(θ_av, γ_av)` on `[s₀, ∞)` for `e_av = 0`. -/
noncomputable def reducedAvgCurve (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  reducedFastState (reducedAvgTheta m d c s₀ θ₀ γ₀ s) (reducedAvgGamma m d c s₀ γ₀ s)

/-- Definitional equation for `reducedAvgCurve`. -/
theorem reducedAvgCurve_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ : ℝ) :
    reducedAvgCurve m d c s₀ θ₀ γ₀ = fun s ↦
      reducedFastState (reducedAvgTheta m d c s₀ θ₀ γ₀ s)
        (reducedAvgGamma m d c s₀ γ₀ s) := by rfl

/-- Zero-th coordinate of `reducedAvgCurve`. -/
@[simp, grind =]
theorem reducedAvgCurve_zero (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ s : ℝ) :
    reducedAvgCurve m d c s₀ θ₀ γ₀ s 0 = reducedAvgTheta m d c s₀ θ₀ γ₀ s := by rfl

/-- First coordinate of `reducedAvgCurve`. -/
@[simp, grind =]
theorem reducedAvgCurve_one (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ s : ℝ) :
    reducedAvgCurve m d c s₀ θ₀ γ₀ s 1 = reducedAvgGamma m d c s₀ γ₀ s := by rfl

/-- Initial state `reducedAvgCurve m d c s₀ θ₀ γ₀ s₀ = reducedFastState θ₀ γ₀`. -/
theorem reducedAvgCurve_self (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (s₀ θ₀ γ₀ : ℝ) : reducedAvgCurve m d c s₀ θ₀ γ₀ s₀ = reducedFastState θ₀ γ₀ := by
  refine PiLp.ext fun i ↦ ?_; match i with | 0 => simp | 1 => simp

/-- Riccati contraction invariant: `|H^* * γ₀ - 1| ≤ δ < 1` implies `|H^* * γ_av(s) - 1| ≤ δ`. -/
theorem abs_hStar_mul_reducedAvgGamma_sub_one_le {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {s₀ γ₀ δ s : ℝ}
    (hδ : |m.hStar * γ₀ - 1| ≤ δ) (hδ1 : δ < 1) (hs : s₀ ≤ s) :
    |m.hStar * reducedAvgGamma m d c s₀ γ₀ s - 1| ≤ δ := by
  set E := Real.exp ((c.omegaR / d.omega) * (s - s₀))
  have hexp_ge : 1 ≤ E :=
    Real.one_le_exp (mul_nonneg (div_pos c.omegaR_pos d.omega_pos).le (sub_nonneg.mpr hs))
  have hpos : 0 < m.hStar * γ₀ := by linarith [(abs_le.mp hδ).1, hδ1]
  have hden_ge : 1 ≤ 1 + m.hStar * γ₀ * (E - 1) := by nlinarith [sub_nonneg.mpr hexp_ge]
  have hden_pos : 0 < 1 + m.hStar * γ₀ * (E - 1) := zero_lt_one.trans_le hden_ge
  rw [reducedAvgGamma_apply, riccatiAvgExact_def, mul_div_assoc', div_sub_one hden_pos.ne',
    show m.hStar * (γ₀ * E) - (1 + m.hStar * γ₀ * (E - 1)) = m.hStar * γ₀ - 1 by ring,
    abs_div, abs_of_pos hden_pos]
  exact (div_le_self (abs_nonneg _) hden_ge).trans hδ

/-- Lower bound `1 - δ ≤ H^* * γ_av(s)` for `s ≥ s₀` when `|H^* * γ₀ - 1| ≤ δ < 1`. -/
theorem one_sub_le_hStar_mul_reducedAvgGamma {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {s₀ γ₀ δ s : ℝ}
    (hδ : |m.hStar * γ₀ - 1| ≤ δ) (hδ1 : δ < 1) (hs : s₀ ≤ s) :
    1 - δ ≤ m.hStar * reducedAvgGamma m d c s₀ γ₀ s := by
  have h := abs_hStar_mul_reducedAvgGamma_sub_one_le (d := d) (c := c) hδ hδ1 hs
  linarith [(abs_le.mp h).1]

private lemma continuousOn_reducedAvgGamma {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {s₀ γ₀ : ℝ} (hpos : 0 < m.hStar * γ₀) :
    ContinuousOn (reducedAvgGamma m d c s₀ γ₀) (Set.Ici s₀) := by
  simp_rw [reducedAvgGamma_def, riccatiAvgExact_def]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦
    (riccatiAvgDenom_pos hpos (div_pos c.omegaR_pos d.omega_pos) (sub_nonneg.mpr hu)).ne'

/-- Explicit ODE verification: `reducedAvgCurve` solves
`d.omega⁻¹ • ODE.BanachPeriodicAveraging.averagedField` on `[s₀, ∞)`. -/
theorem hasDerivWithinAt_reducedAvgCurve {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {s₀ θ₀ γ₀ : ℝ} (hpos : 0 < m.hStar * γ₀)
    {s : ℝ} (hs : s₀ ≤ s) :
    HasDerivWithinAt (reducedAvgCurve m d c s₀ θ₀ γ₀)
      (d.omega⁻¹ • ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi)
        (reducedFastVectorField m d c) (reducedAvgCurve m d c s₀ θ₀ γ₀ s) 0)
      (Set.Ici s₀) s := by
  have hω_pos := d.omega_pos
  have hγ_d : HasDerivAt (reducedAvgGamma m d c s₀ γ₀)
      ((c.omegaR / d.omega) * reducedAvgGamma m d c s₀ γ₀ s -
        (c.omegaR / d.omega) * m.hStar * reducedAvgGamma m d c s₀ γ₀ s ^ 2) s := by
    simpa [Function.comp_def, reducedAvgGamma_def] using
      (hasDerivAt_riccatiAvgExact hpos (div_pos c.omegaR_pos hω_pos) (sub_nonneg.mpr hs)).comp s
        ((hasDerivAt_id' s).sub_const s₀)
  let g : ℝ → ℝ := fun u ↦
    (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar * reducedAvgGamma m d c s₀ γ₀ u
  have hg_cont : ContinuousOn g (Set.Icc s₀ (s + 1)) :=
    continuousOn_const.mul ((continuousOn_reducedAvgGamma hpos).mono fun _ hu ↦ hu.1)
  have hftc : Fact (s ∈ Set.Icc s₀ (s + 1)) := ⟨⟨hs, by linarith⟩⟩
  have hΦ_icc : HasDerivWithinAt (fun u ↦ ∫ v in s₀..u, g v) (g s) (Set.Icc s₀ (s + 1)) s :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hg_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hs)
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
      (hg_cont s ⟨hs, by linarith⟩)
  have hnhds : Set.Icc s₀ (s + 1) ∈ 𝓝[Set.Ici s₀] s := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio (s + 1), IsOpen.mem_nhds isOpen_Iio (lt_add_one s), fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩
  have hθ_d : HasDerivWithinAt (reducedAvgTheta m d c s₀ θ₀ γ₀)
      (-g s * reducedAvgTheta m d c s₀ θ₀ γ₀ s) (Set.Ici s₀) s := by
    rw [reducedAvgTheta_def]
    refine (((hΦ_icc.mono_of_mem_nhdsWithin hnhds).mono (fun _ h ↦ h)).neg.exp.const_mul
      θ₀).congr_deriv ?_
    dsimp only [Pi.neg_apply, reducedAvgTheta]; ring
  let b0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let b1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  rw [show reducedAvgCurve m d c s₀ θ₀ γ₀ = fun u ↦
      reducedAvgTheta m d c s₀ θ₀ γ₀ u • b0 + reducedAvgGamma m d c s₀ γ₀ u • b1 from
    funext fun u ↦ by rw [reducedAvgCurve_def]; exact reducedFastState_eq_smul_basis _ _]
  refine ((hθ_d.smul_const b0).add (hγ_d.hasDerivWithinAt.smul_const b1)).congr_deriv ?_
  refine PiLp.ext fun i ↦ ?_; match i with
  | 0 => simp [b0, b1, g, averagedField_reducedFastVectorField]; field_simp [hω_pos.ne']
  | 1 => simp [b0, b1, averagedField_reducedFastVectorField]; ring

/-- Integral-equation characterization for `reducedAvgCurve` on `[s₀, s]`. -/
theorem integral_eq_reducedAvgCurve {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {s₀ θ₀ γ₀ s : ℝ} (hpos : 0 < m.hStar * γ₀) (hs : s₀ ≤ s) :
    reducedAvgCurve m d c s₀ θ₀ γ₀ s =
      reducedAvgCurve m d c s₀ θ₀ γ₀ s₀ + d.omega⁻¹ • ∫ u in s₀..s,
        ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (reducedFastVectorField m d c)
          (reducedAvgCurve m d c s₀ θ₀ γ₀ u) 0 := by
  have hcont : ContinuousOn (reducedAvgCurve m d c s₀ θ₀ γ₀) (Set.Icc s₀ s) := fun u hu ↦
    ((hasDerivWithinAt_reducedAvgCurve hpos hu.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hcont_rhs : ContinuousOn (fun u ↦ d.omega⁻¹ •
      ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi) (reducedFastVectorField m d c)
        (reducedAvgCurve m d c s₀ θ₀ γ₀ u) 0) (Set.Icc s₀ s) := by
    rw [show (fun u ↦ d.omega⁻¹ • ODE.BanachPeriodicAveraging.averagedField (2 * Real.pi)
        (reducedFastVectorField m d c) (reducedAvgCurve m d c s₀ θ₀ γ₀ u) 0) =
        fun u ↦ d.omega⁻¹ • reducedAveragedVectorField m d c
          (reducedAvgCurve m d c s₀ θ₀ γ₀ u) 0 from by
      ext u i; rw [PiLp.smul_apply, PiLp.smul_apply, averagedField_reducedFastVectorField]]
    exact (continuousOn_const : ContinuousOn (fun _ ↦ d.omega⁻¹) (Set.Icc s₀ s)).smul
      (continuousOn_reducedAvg_zero hcont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hcont.mono (by rw [Set.uIcc_of_le hs]))
    (fun u hu ↦ by
      rw [min_eq_left hs, max_eq_right hs] at hu
      exact (hasDerivWithinAt_reducedAvgCurve hpos hu.1.le).mono fun _ hv ↦ hu.1.le.trans hv.le)
    (hcont_rhs.intervalIntegrable_of_Icc hs)
  rw [intervalIntegral.integral_smul] at hftc; exact eq_add_of_sub_eq' hftc.symm

/-- Shifted integral equation on `[0, r]` (`r ≥ 0`) for
`u ↦ reducedAvgCurve m d c s₀ θ₀ γ₀ (s₀ + u)`. -/
theorem integral_eq_reducedAvgCurve_shift {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {s₀ θ₀ γ₀ r : ℝ} (hpos : 0 < m.hStar * γ₀) (hr : 0 ≤ r) :
    let Z_av : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ reducedAvgCurve m d c s₀ θ₀ γ₀ (s₀ + u)
    Z_av r = Z_av 0 +
      d.omega⁻¹ • ∫ u in (0 : ℝ)..r, reducedAveragedVectorField m d c (Z_av u) 0 := by
  intro Z_av
  have heq := integral_eq_reducedAvgCurve (m := m) (d := d) (c := c) (θ₀ := θ₀) hpos
    (show s₀ ≤ s₀ + r by linarith)
  simp_rw [averagedField_reducedFastVectorField] at heq
  rw [show ∫ u in (0 : ℝ)..r, reducedAveragedVectorField m d c (Z_av u) 0 =
      ∫ u in s₀..(s₀ + r), reducedAveragedVectorField m d c
        (reducedAvgCurve m d c s₀ θ₀ γ₀ u) 0 by
    simpa [Z_av, add_zero] using intervalIntegral.integral_comp_add_left
      (fun u ↦ reducedAveragedVectorField m d c (reducedAvgCurve m d c s₀ θ₀ γ₀ u) 0)
      s₀ (a := 0) (b := r)]
  simpa only [Z_av, add_zero] using heq

/-- Unit-prefactor exponential contraction in `EuclideanSpace ℝ (Fin 2)` for `reducedAvgCurve`
when `|H^* * γ₀ - 1| ≤ δ < 1`, at rate `lam = min ((1 - δ) * a^2 * K / 2) ((1 - δ) * ω_r)`. -/
theorem norm_reducedAvgCurve_sub_equilibrium_le {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {s₀ θ₀ γ₀ δ s : ℝ}
    (hδ : |m.hStar * γ₀ - 1| ≤ δ) (hδ1 : δ < 1) (hs : s₀ ≤ s) :
    let lam := min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR)
    ‖reducedAvgCurve m d c s₀ θ₀ γ₀ s - reducedFastState 0 (1 / m.hStar)‖ ≤
      Real.exp (-lam * d.omega⁻¹ * (s - s₀)) *
        ‖reducedFastState θ₀ γ₀ - reducedFastState 0 (1 / m.hStar)‖ := by
  intro lam
  have hω_pos := d.omega_pos; have ha := d.amp_pos; have hc := c.gain_pos
  have hpos : 0 < m.hStar * γ₀ := by linarith [(abs_le.mp hδ).1, hδ1]
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans hδ; have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hθ_bd : |reducedAvgTheta m d c s₀ θ₀ γ₀ s| ≤
      Real.exp (-lam * d.omega⁻¹ * (s - s₀)) * |θ₀| := by
    rw [reducedAvgTheta_apply, abs_mul, mul_comm |θ₀|, abs_of_pos (Real.exp_pos _)]
    have hpt : ∀ u ∈ Set.Icc s₀ s, lam * d.omega⁻¹ ≤
        (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar * reducedAvgGamma m d c s₀ γ₀ u := by
      intro u hu
      have h1δ := one_sub_le_hStar_mul_reducedAvgGamma (d := d) (c := c) hδ hδ1 hu.1
      have hrate : lam * d.omega⁻¹ ≤ ((d.amp ^ 2 / (2 * d.omega)) * c.gain) * (1 - δ) :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hω_pos.le)).trans_eq
          (by ring)
      exact hrate.trans ((mul_le_mul_of_nonneg_left h1δ (by positivity)).trans_eq (by ring))
    have hint : ContinuousOn (fun u ↦ (d.amp ^ 2 / (2 * d.omega)) * c.gain * m.hStar *
        reducedAvgGamma m d c s₀ γ₀ u) (Set.Icc s₀ s) :=
      continuousOn_const.mul ((continuousOn_reducedAvgGamma hpos).mono fun _ hu ↦ hu.1)
    have hmono := intervalIntegral.integral_mono_on hs
      intervalIntegrable_const (hint.intervalIntegrable_of_Icc (μ := volume) hs) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  have hγ_bd : |reducedAvgGamma m d c s₀ γ₀ s - 1 / m.hStar| ≤
      Real.exp (-lam * d.omega⁻¹ * (s - s₀)) * |γ₀ - 1 / m.hStar| := by
    set x := (c.omegaR / d.omega) * (s - s₀)
    have hωeff_pos : 0 < c.omegaR / d.omega := div_pos c.omegaR_pos hω_pos
    have hx_nn : 0 ≤ x := mul_nonneg hωeff_pos.le (sub_nonneg.mpr hs)
    rw [show reducedAvgGamma m d c s₀ γ₀ s - 1 / m.hStar =
        riccatiErrExact m.hStar (c.omegaR / d.omega) γ₀ (s - s₀) from rfl,
      riccatiErrExact_eq_neg_exp hpos hωeff_pos (sub_nonneg.mpr hs),
      abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1x_nn : 0 ≤ 1 - Real.exp (-x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nn))
    have hconv : Real.exp (-δ * x) ≤ (1 - δ) + δ * Real.exp (-x) := by
      simpa using convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-x))
        h1δ_pos.le hδ_nn (by ring)
    have hden_ge : Real.exp (-δ * x) ≤
        |1 + m.hStar * (γ₀ - 1 / m.hStar) * (1 - Real.exp (-x))| := by
      have hrew : m.hStar * (γ₀ - 1 / m.hStar) = m.hStar * γ₀ - 1 := by field_simp [m.hStar_ne]
      have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hδ).1 h1x_nn
      have hlow : Real.exp (-δ * x) ≤ 1 + m.hStar * (γ₀ - 1 / m.hStar) * (1 - Real.exp (-x)) := by
        rw [hrew]; linarith
      exact hlow.trans (le_abs_self _)
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (abs_nonneg (γ₀ - 1 / m.hStar)) (Real.exp_pos (-x)).le)
      (Real.exp_pos (-δ * x)) hden_ge
    have hx_le : lam * d.omega⁻¹ * (s - s₀) ≤ (1 - δ) * x :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (inv_nonneg.mpr hω_pos.le)) (sub_nonneg.mpr hs)).trans_eq (by dsimp [x]; ring)
    rw [show |γ₀ - 1 / m.hStar| * Real.exp (-(c.omegaR / d.omega) * (s - s₀)) /
          |1 + m.hStar * (γ₀ - 1 / m.hStar) * (1 - Real.exp (-(c.omegaR / d.omega) * (s - s₀)))| =
        |γ₀ - 1 / m.hStar| * Real.exp (-x) /
          |1 + m.hStar * (γ₀ - 1 / m.hStar) * (1 - Real.exp (-x))| from by simp only [x, neg_mul]]
    refine hdiv.trans ?_
    rw [mul_div_assoc, ← Real.exp_sub, mul_comm, show -x - -δ * x = -(1 - δ) * x by ring]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_fin2]
  simp only [PiLp.sub_apply, reducedAvgCurve_zero, reducedAvgCurve_one,
    reducedFastState_zero, reducedFastState_one, sub_zero]
  set E := Real.exp (-lam * d.omega⁻¹ * (s - s₀))
  have hθ_sq : reducedAvgTheta m d c s₀ θ₀ γ₀ s ^ 2 ≤ (E * |θ₀|) ^ 2 := by
    rw [← sq_abs (reducedAvgTheta m d c s₀ θ₀ γ₀ s)]
    exact sq_le_sq' (by linarith [abs_nonneg (reducedAvgTheta m d c s₀ θ₀ γ₀ s)]) hθ_bd
  have hγ_sq : (reducedAvgGamma m d c s₀ γ₀ s - 1 / m.hStar) ^ 2 ≤
      (E * |γ₀ - 1 / m.hStar|) ^ 2 := by
    rw [← sq_abs (reducedAvgGamma m d c s₀ γ₀ s - 1 / m.hStar)]
    exact sq_le_sq' (by linarith [abs_nonneg (reducedAvgGamma m d c s₀ γ₀ s - 1 / m.hStar)]) hγ_bd
  calc reducedAvgTheta m d c s₀ θ₀ γ₀ s ^ 2 + (reducedAvgGamma m d c s₀ γ₀ s - 1 / m.hStar) ^ 2
      ≤ (E * |θ₀|) ^ 2 + (E * |γ₀ - 1 / m.hStar|) ^ 2 := add_le_add hθ_sq hγ_sq
    _ = E ^ 2 * (θ₀ ^ 2 + (γ₀ - 1 / m.hStar) ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    _ = (E * ‖reducedFastState θ₀ γ₀ - reducedFastState 0 (1 / m.hStar)‖) ^ 2 := by
      rw [mul_pow, norm_sq_fin2]; simp

/-- Original-time (`t = s / ω`) specialization of `norm_reducedAvgCurve_sub_equilibrium_le`. -/
theorem norm_reducedAvgCurve_sub_equilibrium_orig_le {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {t₀ θ₀ γ₀ δ t : ℝ}
    (hδ : |m.hStar * γ₀ - 1| ≤ δ) (hδ1 : δ < 1) (ht : t₀ ≤ t) :
    let lam := min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR)
    ‖reducedAvgCurve m d c (d.omega * t₀) θ₀ γ₀ (d.omega * t) -
        reducedFastState 0 (1 / m.hStar)‖ ≤
      Real.exp (-lam * (t - t₀)) *
        ‖reducedFastState θ₀ γ₀ - reducedFastState 0 (1 / m.hStar)‖ := by
  dsimp only
  have hb := norm_reducedAvgCurve_sub_equilibrium_le (m := m) (d := d) (c := c)
    (s₀ := d.omega * t₀) (θ₀ := θ₀) (s := d.omega * t) hδ hδ1
    (mul_le_mul_of_nonneg_left ht d.omega_pos.le)
  dsimp only at hb
  rwa [show -min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR) * d.omega⁻¹ *
      (d.omega * t - d.omega * t₀) =
      -min ((1 - δ) * d.amp ^ 2 * c.gain / 2) ((1 - δ) * c.omegaR) * (t - t₀) by
    field_simp [d.omega_pos.ne']] at hb

end Papers.arxiv_2502_00930
