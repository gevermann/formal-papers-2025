module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan DeBoskey, Parham Oveissi, Venkat
   Narayanaswamy, Ankit Goel, "An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation
   Framework Using Neural Networks and Adaptive Control", arXiv:2506.08157,
   https://arxiv.org/abs/2506.08157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2506_08157.AdaptiveRCAC
public import Papers.arxiv_2506_08157.SFRJModel
public import Papers.arxiv_2506_08157.ThrustANN

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Loop SFRJ Adaptive Control Architecture and Simulation Setups (`arXiv:2506.08157`)

Formalization of Section 4 and the closed-loop Figure `\label{fig:BSL}`
integration of `SFRJModel`, `ThrustANN`, and `AdaptiveRCAC` for DeBoskey, Oveissi,
Narayanaswamy, and Goel, *An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation Framework
Using Neural Networks and Adaptive Control* (`arXiv:2506.08157`).

**Scope disclosure**: The open-loop quasi-1D Cantera chemical-equilibrium solver (1,3-butadiene
kinetics), the TensorFlow ADAM training run over 125,000 samples, and the closed-loop time-domain
plots (Figures 1, 3–8) are numerical computational runs external to Lean; here we formalize the
exact discrete-time closed-loop rollout dynamics via `Dynamics.stateRollout`, multi-step
equivalence with `rcacCov`, `rcacTheta`, `pidControl`, and `rcacControlUpdate` for all `k : ℕ`,
all algebraic properties of Eq. `(21)`, the four command-following reference signals, the
$3 \times 4 = 12$ hyperparameter sensitivity grid, and covariance Loewner monotonicity in $p$.

## Main declarations

- **Actuation map & causal closed-loop architecture (Eq. `(21)`, Fig. `\label{fig:BSL}`)**:
  `nominalCaptureRadius`, `cowlModulationGain`, `captureRadiusOfControl`,
  `captureRadiusOfControl_strictMono`, `captureRadius_mem_nominal_iff`, `ClosedLoopState`,
  `closedLoopStep`, `closedLoopRollout` (via `Dynamics.stateRollout`), `closedLoopMeasThrust`,
  `closedLoopTrackingError`, `closedLoopPidRegressor`, `closedLoopControlSignal`,
  `closedLoopRollout_causal`, `closedLoopMeasThrust_causal`, `closedLoopRollout_invariant`,
  `closedLoopRollout_eq_rcac`, `closedLoopControlSignal_succ_eq_rcacControlUpdate`.
- **Command-following setups & $3 \times 4$ sensitivity grid (Section 4)**:
  `nominalRcacGainN1`, `nominalRcacCovScale`, `nominalRcacP0`, `rcacP0_posDef`, `stepCommand`,
  `doubletCommand`, `rampCommand`, `harmonicCommand`, `rcacSensitivityN1Grid`,
  `rcacSensitivityPScaleGrid`, `rcacSensitivityGrid_posDef`, `rcac_cov_loewner_mono_p`,
  `closedLoop_nominal_witness`.

## Source correspondence

From `main_2025_01_29.tex` (Sections `\label{sec:control}` and
`\label{sec:results}`):

- Figure `\label{fig:BSL}`: `ClosedLoopState`, `closedLoopStep`, `closedLoopRollout`,
  `closedLoopMeasThrust`, `closedLoopTrackingError`, `closedLoopPidRegressor`,
  `closedLoopControlSignal`, `closedLoopRollout_causal`, `closedLoopMeasThrust_causal`,
  `closedLoopRollout_invariant`, `closedLoopRollout_eq_rcac`,
  `closedLoopControlSignal_succ_eq_rcacControlUpdate`.
- Equation `(21)` ($r_0 = \overline{r}_0 + 0.001 u_k$, $\overline{r}_0 = 53.58\text{ mm}$):
  `nominalCaptureRadius`, `cowlModulationGain`, `captureRadiusOfControl`,
  `nominalCaptureRadius_eq_midpoint`, `captureRadiusOfControl_strictMono`,
  `captureRadius_mem_nominal_iff`.
- Nominal RCAC tuning ($P_0 = 10^{-5} I_3$, $N_1 = 1$): `nominalRcacGainN1`,
  `nominalRcacCovScale`, `nominalRcacP0`, `rcacP0_posDef`.
- Section 4.1 (`Command Following` — Step, Doublet, Ramp, Harmonic):
  `stepCommand` (`100 N`), `doubletCommand`, `rampCommand`, `harmonicCommand`,
  `doubletCommand_bounds`, `rampCommand_endpoints`, `harmonicCommand_bounds`.
- Section 4.2 (`Effect of Hyperparameters`, $3 \times 4 = 12$ grid):
  `rcacSensitivityN1Grid`, `rcacSensitivityPScaleGrid`, `rcacSensitivityGrid_posDef`,
  `rcac_cov_loewner_mono_p`, `closedLoop_nominal_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_08157

open scoped Matrix

/-! ### 1. Variable-Cowl Capture Radius Actuation Map (Eq. (21)) -/

section CowlActuation

/-- Nominal freestream capture radius $\overline{r}_0 = 53.58\text{ mm}$ in Eq. `(21)`. -/
def nominalCaptureRadius : ℝ := 53.58

/-- Cowl control-scaling factor $0.001$ in Eq. `(21)` ($r_0 = \overline{r}_0 + 0.001 u_k$). -/
def cowlModulationGain : ℝ := 0.001

/-- Modulated capture radius $r_0(u_k) = \overline{r}_0 + 0.001 u_k$ (Eq. `(21)`). -/
def captureRadiusOfControl (u : ℝ) : ℝ :=
  nominalCaptureRadius + cowlModulationGain * u

lemma captureRadiusOfControl_def (u : ℝ) :
    captureRadiusOfControl u = nominalCaptureRadius + cowlModulationGain * u := rfl

@[simp, grind =]
lemma captureRadiusOfControl_zero : captureRadiusOfControl 0 = nominalCaptureRadius := by
  simp [captureRadiusOfControl_def]

/-- `nominalCaptureRadius = 53.58` lies strictly inside the Table 2 cowl interval
`[47.88, 59.28]` and equals its exact midpoint `(47.88 + 59.28) / 2`. -/
theorem nominalCaptureRadius_eq_midpoint :
    nominalCaptureRadius = (nominalGeometry.r0Min + nominalGeometry.r0Max) / 2 ∧
      nominalCaptureRadius ∈ Set.Ioo nominalGeometry.r0Min nominalGeometry.r0Max := by
  simp only [nominalCaptureRadius, nominalGeometry_r0Min, nominalGeometry_r0Max, Set.mem_Ioo]
  norm_num

/-- Strict monotonicity of Eq. `(21)` in the adaptive control signal $u_k$. -/
theorem captureRadiusOfControl_strictMono : StrictMono captureRadiusOfControl := by
  intro u₁ u₂ hu
  rw [captureRadiusOfControl_def, captureRadiusOfControl_def, cowlModulationGain]
  linarith

/-- Exact physical admissibility interval for the adaptive control input:
$r_0(u_k) \in [47.88, 59.28]\text{ mm}$ iff $|u_k| \le 5700$. -/
theorem captureRadius_mem_nominal_iff (u : ℝ) :
    captureRadiusOfControl u ∈ Set.Icc nominalGeometry.r0Min nominalGeometry.r0Max ↔
      u ∈ Set.Icc (-5700) 5700 := by
  simp only [captureRadiusOfControl_def, nominalCaptureRadius, cowlModulationGain,
    nominalGeometry_r0Min, nominalGeometry_r0Max, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨by linarith, by linarith⟩

end CowlActuation

/-! ### 2. Closed-Loop Feedback Rollout (Figure `\label{fig:BSL}`) -/

section ClosedLoopArchitecture

/-- Discrete-time state of the Figure `\label{fig:BSL}` closed-loop adaptive SFRJ architecture
at step `k`: current solid-fuel port radius `r3` (`r_{3,k}` in `mm`), previous control signal
`uPrev` (`u_{k-1}`), previous tracking error `zPrev` (`z_{k-1}`), cumulative discrete integral
error `gammaPrev` (`\gamma_{k-1}`), previous PID regressor `phiPrev` (`\Phi_{k-1}`), RCAC
covariance matrix `covP` (`P_k`), and adaptive PID gain vector `theta` (`\theta_k`). -/
@[ext]
structure ClosedLoopState where
  /-- Current solid-fuel port radius `r_{3,k}` in `mm`. -/
  r3 : ℝ
  /-- Previous scalar control input `u_{k-1}` (`0` prior to step `0`). -/
  uPrev : ℝ
  /-- Previous tracking error `z_{k-1}` (`0` prior to step `0`). -/
  zPrev : ℝ
  /-- Cumulative discrete integral error `\gamma_{k-1}` (`0` prior to step `0`). -/
  gammaPrev : ℝ
  /-- Previous PID regressor `\Phi_{k-1}` (`0` prior to step `0`). -/
  phiPrev : Matrix (Fin 1) (Fin 3) ℝ
  /-- Current RCAC covariance matrix `P_k`. -/
  covP : Matrix (Fin 3) (Fin 3) ℝ
  /-- Current adaptive PID gain vector `\theta_k = [K_{P,k}, K_{I,k}, K_{D,k}]^\top`. -/
  theta : Fin 3 → ℝ

/-- Closed-loop transition step integrating Eq. `(21)` (`captureRadiusOfControl`), Eqs. `(11)–(13)`
(`zCurr`, `gammaCurr`, `phiCurr`, `uCurr`), Eqs. `(14)–(15)` (`phiF = N1 * s.phiPrev`,
`uFiltered = N1 *ᵥ uPrev`), Proposition 1 Eqs. `(18)–(19)` (`covNext`, `thetaNext`), and repaired
Eq. `(3)` (`portRadiusStep`), given in-situ ANN thrust prediction `yHatFn` and regression rate
`rDotFn` under step-`k` command `cmdCurr`. -/
noncomputable def closedLoopStep (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) (_k : ℕ) (s : ClosedLoopState) (cmdCurr : ℝ) :
    ClosedLoopState :=
  let yHat := yHatFn (captureRadiusOfControl s.uPrev) s.r3
  let zCurr := cmdCurr - yHat
  let gammaCurr := s.gammaPrev + zCurr
  let phiCurr : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun _ j ↦ match j with
      | 0 => zCurr
      | 1 => gammaCurr
      | 2 => zCurr - s.zPrev
  let uCurr := (phiCurr *ᵥ s.theta) 0
  let r0Curr := captureRadiusOfControl uCurr
  let rDotCurr := rDotFn r0Curr s.r3
  let phiF := N1 * s.phiPrev
  let uFiltered := N1 *ᵥ (fun _ ↦ s.uPrev)
  let covNext := s.covP - s.covP * phiFᵀ * (Rz⁻¹ + phiF * s.covP * phiFᵀ)⁻¹ * phiF * s.covP
  let thetaNext :=
    s.theta - covNext *ᵥ (phiFᵀ *ᵥ (Rz *ᵥ ((fun _ ↦ zCurr) + phiF *ᵥ s.theta - uFiltered)))
  { r3 := portRadiusStep s.r3 rDotCurr dt
    uPrev := uCurr
    zPrev := zCurr
    gammaPrev := gammaCurr
    phiPrev := phiCurr
    covP := covNext
    theta := thetaNext }

/-- Canonical `Dynamics.stateRollout` closed-loop trajectory over `k : ℕ` for Figure
`\label{fig:BSL}` with exogenous command sequence `cmd`. -/
noncomputable def closedLoopRollout (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) (s0 : ClosedLoopState) (cmd : ℕ → ℝ) : ℕ → ClosedLoopState :=
  Dynamics.stateRollout (closedLoopStep Rz N1 dt rDotFn yHatFn) s0 cmd

/-- Causal rolled-out ANN predicted thrust readout `y_k = yHat(r_0(u_{k-1}), r_{3,k})` along
`closedLoopRollout` via `Dynamics.rolledOutOutput`. -/
noncomputable def closedLoopMeasThrust (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) (s0 : ClosedLoopState) (cmd : ℕ → ℝ) (k : ℕ) : ℝ :=
  Dynamics.rolledOutOutput
    (fun _ s _ ↦ yHatFn (captureRadiusOfControl s.uPrev) s.r3)
    (closedLoopStep Rz N1 dt rDotFn yHatFn)
    s0 cmd k

/-- Closed-loop tracking error `z_k = r_k - y_k` along `closedLoopRollout`. -/
noncomputable def closedLoopTrackingError (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) (s0 : ClosedLoopState) (cmd : ℕ → ℝ) (k : ℕ) : ℝ :=
  trackingError cmd (closedLoopMeasThrust Rz N1 dt rDotFn yHatFn s0 cmd) k

/-- Closed-loop PID regressor `\Phi_k` along `closedLoopRollout`. -/
noncomputable def closedLoopPidRegressor (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) (s0 : ClosedLoopState) (cmd : ℕ → ℝ) (k : ℕ) :
    Matrix (Fin 1) (Fin 3) ℝ :=
  pidRegressor (closedLoopTrackingError Rz N1 dt rDotFn yHatFn s0 cmd) k

/-- Closed-loop adaptive PID control signal `u_k = (\Phi_k \theta_k)_0` along `closedLoopRollout`.
-/
noncomputable def closedLoopControlSignal (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) (s0 : ClosedLoopState) (cmd : ℕ → ℝ) (k : ℕ) : ℝ :=
  (closedLoopPidRegressor Rz N1 dt rDotFn yHatFn s0 cmd k *ᵥ
    (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd k).theta) 0

/-- **Strict causality of closed-loop SFRJ trajectories**: commands `cmd₁` and `cmd₂` agreeing
prior to step `k` produce identical closed-loop states at step `k`. -/
theorem closedLoopRollout_causal (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) (s0 : ClosedLoopState) {cmd₁ cmd₂ : ℕ → ℝ} {k : ℕ}
    (hcmd : ∀ t < k, cmd₁ t = cmd₂ t) :
    closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd₁ k =
      closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd₂ k :=
  Dynamics.stateRollout_congr_control hcmd

/-- **Causal readout congruence**: commands agreeing on `t ≤ k` yield equal rolled-out
in-situ ANN thrust measurements at step `k`. -/
theorem closedLoopMeasThrust_causal (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) (s0 : ClosedLoopState) {cmd₁ cmd₂ : ℕ → ℝ} {k : ℕ}
    (hcmd : ∀ t ≤ k, cmd₁ t = cmd₂ t) :
    closedLoopMeasThrust Rz N1 dt rDotFn yHatFn s0 cmd₁ k =
      closedLoopMeasThrust Rz N1 dt rDotFn yHatFn s0 cmd₂ k :=
  Dynamics.rolledOutOutput_congr_control hcmd

/-- **Physical port-radius monotonicity & SPD covariance invariant along closed-loop rollouts**:
if $\dot{r} > 0$, $\Delta t > 0$, $P_0 \succ 0$, and $R_z \succ 0$, then along every step $k$ of
`closedLoopRollout`, the fuel port radius strictly increases (`s_k.r3 < s_{k+1}.r3`) and the
adaptive covariance matrix remains symmetric positive definite. -/
theorem closedLoopRollout_invariant (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (hRz : Rz.PosDef)
    {dt : ℝ} (hdt : 0 < dt) {rDotFn : ℝ → ℝ → ℝ} (hrDot : ∀ r0 r3, 0 < rDotFn r0 r3)
    (yHatFn : ℝ → ℝ → ℝ) {s0 : ClosedLoopState} (hP0 : s0.covP.PosDef) (cmd : ℕ → ℝ) :
    ∀ k : ℕ,
      (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd k).covP.PosDef ∧
        (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd k).r3 <
          (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd (k + 1)).r3 := by
  have hcov : ∀ m, (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd m).covP.PosDef := by
    intro m
    induction m with
    | zero => exact hP0
    | succ m ihm =>
      let s := closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd m
      let phiF := N1 * s.phiPrev
      have hcov_eq :
          (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd (m + 1)).covP =
            s.covP - s.covP * phiFᵀ * (Rz⁻¹ + phiF * s.covP * phiFᵀ)⁻¹ * phiF * s.covP := rfl
      have hwb := Matrix.PosDef.woodbury_inv_eq_sub ihm.inv hRz phiF
      have hinvP : s.covP⁻¹⁻¹ = s.covP :=
        Matrix.nonsing_inv_nonsing_inv s.covP ((Matrix.isUnit_iff_isUnit_det _).mp ihm.isUnit)
      have hwb' :
          (s.covP⁻¹ + phiFᵀ * Rz * phiF)⁻¹ =
            s.covP - s.covP * phiFᵀ * (Rz⁻¹ + phiF * s.covP * phiFᵀ)⁻¹ * phiF * s.covP := by
        change (s.covP⁻¹ + phiFᴴ * Rz * phiF)⁻¹ =
          s.covP⁻¹⁻¹ - s.covP⁻¹⁻¹ * phiFᴴ * (Rz⁻¹ + phiF * s.covP⁻¹⁻¹ * phiFᴴ)⁻¹ *
            phiF * s.covP⁻¹⁻¹ at hwb
        simp only [Matrix.conjTranspose_eq_transpose_of_trivial, hinvP] at hwb
        exact hwb
      rw [hcov_eq, ← hwb']
      exact (Matrix.PosDef.woodbury_posDef ihm.inv hRz phiF).inv
  intro k
  exact ⟨hcov k, portRadiusStep_gt_of_pos (hrDot _ _) hdt⟩

private lemma closedLoopRollout_history_aux (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) {s0 : ClosedLoopState}
    (hz0 : s0.zPrev = 0) (hg0 : s0.gammaPrev = 0) (cmd : ℕ → ℝ) :
    ∀ k : ℕ,
      (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd (k + 1)).zPrev =
        closedLoopTrackingError Rz N1 dt rDotFn yHatFn s0 cmd k ∧
      (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd (k + 1)).gammaPrev =
        integralError (closedLoopTrackingError Rz N1 dt rDotFn yHatFn s0 cmd) k ∧
      (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd (k + 1)).phiPrev =
        closedLoopPidRegressor Rz N1 dt rDotFn yHatFn s0 cmd k ∧
      (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd (k + 1)).uPrev =
        closedLoopControlSignal Rz N1 dt rDotFn yHatFn s0 cmd k := by
  let s := closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd
  let z := closedLoopTrackingError Rz N1 dt rDotFn yHatFn s0 cmd
  let Φ := closedLoopPidRegressor Rz N1 dt rDotFn yHatFn s0 cmd
  let u := closedLoopControlSignal Rz N1 dt rDotFn yHatFn s0 cmd
  have hrec : ∀ k : ℕ,
      (s (k + 1)).zPrev = z k ∧
      (s (k + 1)).gammaPrev = integralError z k ∧
      (s (k + 1)).phiPrev = Φ k := by
    intro k
    induction k with
    | zero =>
      have hz : (s 1).zPrev = z 0 := rfl
      have hg : (s 1).gammaPrev = integralError z 0 := by
        change s0.gammaPrev + z 0 = integralError z 0
        rw [hg0, zero_add, integralError_zero]
      have hphi : (s 1).phiPrev = Φ 0 := by
        ext i j
        fin_cases i; fin_cases j
        · rfl
        · exact hg
        · change z 0 - s0.zPrev = derivError z 0
          rw [hz0, sub_zero, derivError_zero]
      exact ⟨hz, hg, hphi⟩
    | succ k ih =>
      obtain ⟨hz_ih, hg_ih, _⟩ := ih
      have hz : (s (k + 2)).zPrev = z (k + 1) := rfl
      have hg : (s (k + 2)).gammaPrev = integralError z (k + 1) := by
        change (s (k + 1)).gammaPrev + z (k + 1) = integralError z (k + 1)
        rw [hg_ih, integralError_succ]
      have hphi : (s (k + 2)).phiPrev = Φ (k + 1) := by
        ext i j
        fin_cases i; fin_cases j
        · rfl
        · exact hg
        · change z (k + 1) - (s (k + 1)).zPrev = derivError z (k + 1)
          rw [hz_ih, derivError_succ]
      exact ⟨hz, hg, hphi⟩
  intro k
  obtain ⟨hz, hg, hphi⟩ := hrec k
  refine ⟨hz, hg, hphi, ?_⟩
  change ((s (k + 1)).phiPrev *ᵥ (s k).theta) 0 = (Φ k *ᵥ (s k).theta) 0
  rw [hphi]

/-- **Multi-step closed-loop equivalence with Section 3 RCAC (`rcacCov`, `rcacTheta`)**:
when initialized with zero pre-horizon history (`uPrev = 0, zPrev = 0, gammaPrev = 0, phiPrev = 0`),
at **every** step `k : ℕ`, the covariance `covP` and PID gain vector `theta` of
`closedLoopRollout` coincide identically with `rcacCov` and `rcacTheta` driven by the closed-loop
tracking error `closedLoopTrackingError`, PID regressor `closedLoopPidRegressor`, and PID control
signal `closedLoopControlSignal`. -/
theorem closedLoopRollout_eq_rcac (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ) (dt : ℝ)
    (rDotFn yHatFn : ℝ → ℝ → ℝ) {s0 : ClosedLoopState}
    (hu0 : s0.uPrev = 0) (hz0 : s0.zPrev = 0) (hg0 : s0.gammaPrev = 0) (hphi0 : s0.phiPrev = 0)
    (cmd : ℕ → ℝ) (k : ℕ) :
    let s := closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd
    let z := closedLoopTrackingError Rz N1 dt rDotFn yHatFn s0 cmd
    let Φ := closedLoopPidRegressor Rz N1 dt rDotFn yHatFn s0 cmd
    let u := closedLoopControlSignal Rz N1 dt rDotFn yHatFn s0 cmd
    (s k).covP = rcacCov s0.covP Rz (fun _ : Fin 1 ↦ N1) Φ k ∧
      (s k).theta = rcacTheta s0.covP Rz s0.theta (fun _ : Fin 1 ↦ N1)
        (fun t _ ↦ z t) Φ (fun t _ ↦ u t) k := by
  intro s z Φ u
  have hhist := closedLoopRollout_history_aux Rz N1 dt rDotFn yHatFn hz0 hg0 cmd
  have hphiF : ∀ m : ℕ,
      N1 * (s m).phiPrev = filteredRegressor (fun _ : Fin 1 ↦ N1) Φ m := by
    intro m
    cases m with
    | zero =>
      change N1 * s0.phiPrev = filteredRegressor (fun _ : Fin 1 ↦ N1) Φ 0
      rw [hphi0, Matrix.mul_zero, filteredRegressor_zero]
    | succ m =>
      rw [(hhist m).2.2.1, filteredRegressor_oneTap]
  have huF : ∀ m : ℕ,
      N1 *ᵥ (fun _ ↦ (s m).uPrev) = filteredControl (fun _ : Fin 1 ↦ N1) (fun t _ ↦ u t) m := by
    intro m
    cases m with
    | zero =>
      have hzero : (fun _ : Fin 1 ↦ s0.uPrev) = 0 := by ext i; exact hu0
      change N1 *ᵥ (fun _ ↦ s0.uPrev) =
        filteredControl (fun _ : Fin 1 ↦ N1) (fun t _ ↦ u t) 0
      rw [hzero, Matrix.mulVec_zero, filteredControl_zero]
    | succ m =>
      rw [(hhist m).2.2.2, filteredControl_oneTap]
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hcov_k, htheta_k⟩ := ih
    have hcov_succ : (s (k + 1)).covP = rcacCov s0.covP Rz (fun _ : Fin 1 ↦ N1) Φ (k + 1) := by
      rw [rcacCov_succ, ← hcov_k, ← hphiF k]
      rfl
    refine ⟨hcov_succ, ?_⟩
    rw [rcacTheta_succ, ← htheta_k, ← hcov_succ, ← hphiF k, ← huF k]
    rfl

/-- Exact recovery of Eq. `(20)` ($u_{k+1} = \Phi_{k+1} \theta_{k+1}$) along `closedLoopRollout`:
the step-`(k + 1)` closed-loop control signal equals `(rcacControlUpdate Φ θ k) 0`. -/
theorem closedLoopControlSignal_succ_eq_rcacControlUpdate (Rz N1 : Matrix (Fin 1) (Fin 1) ℝ)
    (dt : ℝ) (rDotFn yHatFn : ℝ → ℝ → ℝ) (s0 : ClosedLoopState) (cmd : ℕ → ℝ) (k : ℕ) :
    closedLoopControlSignal Rz N1 dt rDotFn yHatFn s0 cmd (k + 1) =
      (rcacControlUpdate (closedLoopPidRegressor Rz N1 dt rDotFn yHatFn s0 cmd)
        (fun t ↦ (closedLoopRollout Rz N1 dt rDotFn yHatFn s0 cmd t).theta) k) 0 := rfl

end ClosedLoopArchitecture

/-! ### 3. Section 4 Hyperparameters, Command Signals, and 12-Run Sensitivity Grid -/

section SimulationConfigs

/-- Nominal RCAC filter coefficient $N_1 = 1$ in Section 4 (`main_2025_01_29.tex:589`). -/
def nominalRcacGainN1 : ℝ := 1

/-- Nominal RCAC covariance scale $p = 10^{-5}$ in Section 4 (`main_2025_01_29.tex:589`). -/
def nominalRcacCovScale : ℝ := 1e-5

/-- Nominal initial RCAC covariance matrix $P_0 = p I_3$ in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def nominalRcacP0 (p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  p • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Positive definiteness of $P_0 = p I_3$ whenever $p > 0$ (in particular for nominal
$p = 10^{-5}$ and all four Section 4.2 sensitivity scales $10^{-4}, 10^{-5}, 10^{-6}, 10^{-7}$).
-/
theorem rcacP0_posDef {p : ℝ} (hp : 0 < p) : (nominalRcacP0 p).PosDef :=
  (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).smul hp

/-- Loewner monotonicity of `nominalRcacP0`: $p_1 \le p_2 \implies P_0(p_2) - P_0(p_1) \succeq 0$,
explaining why larger $p$ yields stronger early gain updates in Section 4.2. -/
theorem rcac_cov_loewner_mono_p {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    (nominalRcacP0 p₂ - nominalRcacP0 p₁).PosSemidef := by
  have hdiff :
      nominalRcacP0 p₂ - nominalRcacP0 p₁ = (p₂ - p₁) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    simp only [nominalRcacP0, ← sub_smul]
  rw [hdiff]
  exact (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).posSemidef.smul (sub_nonneg.mpr hp)

/-- Step command of $100\text{ N}$ from Section 4.1.1 (`main_2025_01_29.tex:605`). -/
def stepCommand (_k : ℕ) : ℝ := 100

/-- Doublet (square-wave) command alternating around baseline thrust `base` by `± amp` with
half-period `halfPeriod > 0` (`Section 4.1.2`). -/
def doubletCommand (base amp : ℝ) (halfPeriod k : ℕ) : ℝ :=
  if (k / halfPeriod) % 2 = 0 then base + amp else base - amp

/-- Piecewise linear ramp-up / ramp-down command (`Section 4.1.3`) rising at slope `slope` up to
`peakStep` and descending thereafter. -/
def rampCommand (base slope : ℝ) (peakStep k : ℕ) : ℝ :=
  if k ≤ peakStep then base + slope * (k : ℝ) else base + slope * (peakStep : ℝ) -
    slope * ((k - peakStep : ℕ) : ℝ)

/-- Harmonic sinusoidal command $r_k = \mathrm{base} + \mathrm{amp} \sin(\omega k \Delta t)$
(`Section 4.1.4`). -/
noncomputable def harmonicCommand (base amp omega dt : ℝ) (k : ℕ) : ℝ :=
  base + amp * Real.sin (omega * (k : ℝ) * dt)

/-- Uniform envelope bound for `doubletCommand`. -/
theorem doubletCommand_bounds (base amp : ℝ) (halfPeriod k : ℕ) :
    |doubletCommand base amp halfPeriod k - base| = |amp| := by
  rw [doubletCommand]
  split_ifs <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg]

/-- Endpoint and peak values of `rampCommand` at `0`, `peakStep`, and `2 * peakStep`. -/
theorem rampCommand_endpoints (base slope : ℝ) (peakStep : ℕ) :
    rampCommand base slope peakStep 0 = base ∧
      rampCommand base slope peakStep peakStep = base + slope * (peakStep : ℝ) ∧
      rampCommand base slope peakStep (2 * peakStep) = base := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rampCommand]
  · simp [rampCommand]
  · by_cases h0 : peakStep = 0
    · subst h0; simp [rampCommand]
    · have hgt : ¬ (2 * peakStep ≤ peakStep) := by omega
      have hsub : 2 * peakStep - peakStep = peakStep := by omega
      simp only [rampCommand, hgt, ↓reduceIte, hsub]
      ring

/-- Uniform envelope bound for `harmonicCommand`. -/
theorem harmonicCommand_bounds (base amp omega dt : ℝ) (k : ℕ) :
    |harmonicCommand base amp omega dt k - base| ≤ |amp| := by
  rw [harmonicCommand, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg amp) (Real.abs_sin_le_one _)

/-- Section 4.2 grid of FIR gains $n \in \{0.1, 1, 10\}$ (`main_2025_01_29.tex:719`). -/
def rcacSensitivityN1Grid : Fin 3 → ℝ
  | 0 => 0.1
  | 1 => 1
  | 2 => 10

/-- Section 4.2 grid of covariance scales $p \in \{10^{-4}, 10^{-5}, 10^{-6}, 10^{-7}\}$
(`main_2025_01_29.tex:719`). -/
def rcacSensitivityPScaleGrid : Fin 4 → ℝ
  | 0 => 1e-4
  | 1 => 1e-5
  | 2 => 1e-6
  | 3 => 1e-7

/-- All 12 hyperparameter combinations $(N_1, P_0) = (n I_1, p I_3)$ in the Section 4.2 grid,
together with positivity of `(nominalRcacP0 (rcacSensitivityPScaleGrid j)).PosDef`. -/
theorem rcacSensitivityGrid_posDef :
    Fintype.card (Fin 3 × Fin 4) = 12 ∧
      ∀ (i : Fin 3) (j : Fin 4),
        0 < rcacSensitivityN1Grid i ∧
          (nominalRcacP0 (rcacSensitivityPScaleGrid j)).PosDef := by
  refine ⟨by norm_num, fun i j ↦ ⟨?_, rcacP0_posDef ?_⟩⟩
  · fin_cases i <;> simp only [rcacSensitivityN1Grid] <;> norm_num
  · fin_cases j <;> simp only [rcacSensitivityPScaleGrid] <;> norm_num

/-- Non-degenerate intended-domain witness instantiating the nominal closed-loop rollout with
$P_0 = 10^{-5} I_3$, $N_1 = [1]$, $R_z = [1]$, $100\text{ N}$ step command, Table 2 initial
port radius `r3Min = 59.2 mm`, and `evalThrustANN`-normalized thrust prediction: verifies initial
and rolled-out SPD covariance, strict fuel-grain port growth, normalized ANN readout inside
`(0, 1)`, and exact multi-step equivalence with `rcacCov` and `rcacTheta`. -/
theorem closedLoop_nominal_witness :
    let Rz : Matrix (Fin 1) (Fin 1) ℝ := 1
    let N1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let s0 : ClosedLoopState :=
      { r3 := nominalGeometry.r3Min
        uPrev := 0
        zPrev := 0
        gammaPrev := 0
        phiPrev := 0
        covP := nominalRcacP0 nominalRcacCovScale
        theta := 0 }
    let rDotFn : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let W₁ : Matrix (Fin 20) (Fin 4) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let yHatFn : ℝ → ℝ → ℝ := fun r0 _ ↦
      evalThrustANN W₁ (fun _ ↦ 0) (fun _ ↦ 0) 0 r0 500000 0.02 30
    (closedLoopRollout Rz N1 0.1 rDotFn yHatFn s0 stepCommand 2).covP.PosDef ∧
      nominalGeometry.r3Min <
        (closedLoopRollout Rz N1 0.1 rDotFn yHatFn s0 stepCommand 1).r3 ∧
      closedLoopMeasThrust Rz N1 0.1 rDotFn yHatFn s0 stepCommand 0 ∈ Set.Ioo 0 1 ∧
      (closedLoopRollout Rz N1 0.1 rDotFn yHatFn s0 stepCommand 2).covP =
        rcacCov s0.covP Rz (fun _ : Fin 1 ↦ N1)
          (closedLoopPidRegressor Rz N1 0.1 rDotFn yHatFn s0 stepCommand) 2 := by
  intro Rz N1 s0 rDotFn W₁ yHatFn
  have hP₀ : s0.covP.PosDef := rcacP0_posDef (by simp only [nominalRcacCovScale]; norm_num)
  have hRz : Rz.PosDef := Matrix.PosDef.one (n := Fin 1) (R := ℝ)
  have hinv := closedLoopRollout_invariant Rz N1 hRz (dt := 0.1) (by norm_num)
    (rDotFn := rDotFn) (fun _ _ ↦ by norm_num) yHatFn hP₀ stepCommand
  have hrcac := closedLoopRollout_eq_rcac Rz N1 0.1 rDotFn yHatFn
    (s0 := s0) rfl rfl rfl rfl stepCommand 2
  refine ⟨(hinv 2).1, (hinv 0).2, ?_, hrcac.1⟩
  simpa only [closedLoopMeasThrust, Dynamics.rolledOutOutput_apply, Dynamics.stateRollout_zero]
    using evalThrustANN_mem_Ioo W₁ (fun _ ↦ 0) (fun _ ↦ 0) 0
      (captureRadiusOfControl s0.uPrev) 500000 0.02 30

end SimulationConfigs

end Papers.arxiv_2506_08157
