module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingjian Li, Kelvin Kan, Deepanshu Verma,
   Krishna Kumar, Stanley Osher, and Ján Drgoňa, "Zero-Shot Transferable Solution Method for
   Parametric Optimal Control Problems", arXiv:2509.18404 (2026-03-11),
   https://arxiv.org/abs/2509.18404. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18404.ParametricControl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parametric Optimal Control Benchmark Systems (Section 5)

This module formalizes the three continuous-time parametric optimal control models studied in
Section 5 of *Zero-Shot Transferable Solution Method for Parametric Optimal Control Problems*
(`arXiv:2509.18404` (`2026-03-11`)):

1. **2D Path Planning with Different Targets and Fixed Gaussian Obstacle (`sec:example_2d`)**:
   `OptimalControl.pathPlanning2DObstacle`, `OptimalControl.pathPlanning2DProblem`, smoothness,
   nonnegativity, exact obstacle peak `Q(0) = 50`, and quadratic LQR control cost decomposition and
   lower bound.
2. **12D Quadcopter Path Planning with Different Targets (`sec:example_quad`)**:
   `OptimalControl.quadcopterDynamics`, `OptimalControl.quadcopterTargetState`,
   `OptimalControl.quadcopterProblem`, `C^∞` smoothness, cost nonnegativity, hover equilibrium at
   thrust `u = m * g` and zero torques, and the second-order ODE equivalence
   `\eqref{eq:quad_dynamics}`.
3. **4D Kinematic Bicycle Control with Single and Double Gaussian Obstacles (`sec:example_bike`)**:
   `OptimalControl.bicycleDynamics`, `OptimalControl.bicyclePlanarPos`,
   `OptimalControl.bicycleTargetState`, `OptimalControl.bicycleSingleObstacleProblem`,
   `OptimalControl.bicycleDoubleObstacleProblem`, `ContDiffAt` smoothness away from `cos δ = 0`,
   stationary equilibrium at `v = 0, a = 0`, cost nonnegativity, and double-obstacle running-cost
   superposition.

## Main declarations

- `OptimalControl.pathPlanning2DObstacle`, `OptimalControl.pathPlanning2DObstacle_eval_eq`,
  `OptimalControl.pathPlanning2DObstacle_zero`, `OptimalControl.pathPlanning2DProblem`,
  `OptimalControl.pathPlanning2DProblem_runningCost_eq_control_add_obstacle`,
  `OptimalControl.pathPlanning2DProblem_runningCost_ge_control`,
  `OptimalControl.pathPlanning2DProblem_runningCost_nonneg`,
  `OptimalControl.pathPlanning2DProblem_terminalCost_nonneg`,
  `OptimalControl.contDiff_pathPlanning2DProblem_runningCost`
- `OptimalControl.quadcopterDynamics`, `OptimalControl.quadcopterTargetState`,
  `OptimalControl.quadcopterProblem`, `OptimalControl.quadcopterProblem_runningCost_nonneg`,
  `OptimalControl.quadcopterProblem_terminalCost_nonneg`,
  `OptimalControl.quadcopterDynamics_hover_eq_zero`, `OptimalControl.contDiff_quadcopterDynamics`,
  `OptimalControl.quadcopterDynamics_secondOrder_eq_on`,
  `OptimalControl.quadcopterDynamics_secondOrder_eq`,
  `OptimalControl.witness_quadcopter_verticalClimb_secondOrder`
- `OptimalControl.bicycleDynamics`, `OptimalControl.bicyclePlanarPos`,
  `OptimalControl.bicycleTargetState`, `OptimalControl.bicycleSingleObstacleProblem`,
  `OptimalControl.bicycleDoubleObstacleProblem`, `OptimalControl.contDiffAt_bicycleDynamics`,
  `OptimalControl.bicycleSingleObstacleProblem_runningCost_nonneg`,
  `OptimalControl.bicycleDoubleObstacleProblem_runningCost_nonneg`,
  `OptimalControl.bicycleSingleObstacleProblem_terminalCost_nonneg`,
  `OptimalControl.bicycleDynamics_stationary_eq_zero`,
  `OptimalControl.bicycleDoubleObstacleProblem_runningCost_eq_add`

## Source correspondence

From `arxiv-ver.tex`:
- Section 5.1 (`\label{sec:example_2d}`, L356-370):
  `OptimalControl.pathPlanning2DObstacle`, `OptimalControl.pathPlanning2DProblem`,
  `OptimalControl.pathPlanning2DObstacle_zero`,
  `OptimalControl.pathPlanning2DProblem_runningCost_eq_control_add_obstacle`,
  `OptimalControl.pathPlanning2DProblem_runningCost_ge_control`.
- Section 5.2 (`\label{sec:example_quad}`, `\eqref{eq:quad_dynamics}`, L442-472):
  `OptimalControl.quadcopterDynamics`, `OptimalControl.quadcopterTargetState`,
  `OptimalControl.quadcopterProblem`, `OptimalControl.contDiff_quadcopterDynamics`,
  `OptimalControl.quadcopterDynamics_hover_eq_zero`,
  `OptimalControl.quadcopterDynamics_secondOrder_eq_on`,
  `OptimalControl.quadcopterDynamics_secondOrder_eq`.
- Section 5.3 (`\label{sec:example_bike}`, `\eqref{eq:bike_dynamics}`, L566-654):
  `OptimalControl.bicycleDynamics`, `OptimalControl.bicyclePlanarPos`,
  `OptimalControl.bicycleTargetState`, `OptimalControl.bicycleSingleObstacleProblem`,
  `OptimalControl.bicycleDoubleObstacleProblem`, `OptimalControl.contDiffAt_bicycleDynamics`,
  `OptimalControl.bicycleDynamics_stationary_eq_zero`,
  `OptimalControl.bicycleDoubleObstacleProblem_runningCost_eq_add`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_18404

namespace OptimalControl

private def coordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  { toFun := fun x ↦ x.ofLp i
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i }

/-! ### Section 5.1: 2D Path Planning with Different Targets -/

section PathPlanning2D

/-- Fixed Gaussian obstacle `Q(x) = 50 * exp (-1.25 * ‖x‖ ^ 2)` centered at the origin with
amplitude `50` and width `σ = Real.sqrt (2 / 5)` (so `1 / (2 * σ ^ 2) = 5 / 4 = 1.25`). -/
noncomputable def pathPlanning2DObstacle : GaussianObstacle 2 where
  amplitude := 50
  center := 0
  spread := Real.sqrt (2 / 5)

/-- Explicit exponent simplification
`pathPlanning2DObstacle.eval x = 50 * exp (-(5 / 4) * ‖x‖ ^ 2)`. -/
theorem pathPlanning2DObstacle_eval_eq (x : EuclideanSpace ℝ (Fin 2)) :
    pathPlanning2DObstacle.eval x = 50 * Real.exp (-(5 / 4 : ℝ) * ‖x‖ ^ 2) := by
  rw [GaussianObstacle.eval_apply]
  dsimp only [pathPlanning2DObstacle]
  rw [sub_zero, Real.sq_sqrt (by norm_num)]
  congr 2
  ring

/-- At the origin, the 2D path-planning obstacle attains its peak penalty `50`. -/
theorem pathPlanning2DObstacle_zero : pathPlanning2DObstacle.eval 0 = 50 :=
  pathPlanning2DObstacle.eval_center

/-- 2D path-planning parametric optimal control problem (`T = 1`, `f(x, u, t) = u`,
`L(x, u) = (1 / 2) * ‖u‖ ^ 2 + Q(x)`, `G(x; y) = 50 * ‖x - y‖ ^ 2`). -/
noncomputable def pathPlanning2DProblem :
    ParametricControlProblem 2 2 (EuclideanSpace ℝ (Fin 2)) where
  horizon := 1
  dynamics := fun _ u _ ↦ u
  controlConstraint := Set.univ
  runningCost := fun _ x u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + pathPlanning2DObstacle.eval x
  terminalCost := fun y x ↦ 50 * ‖x - y‖ ^ 2

/-- Running cost of `pathPlanning2DProblem` decomposes into the quadratic LQR control cost
`(1 / 2) * ‖u‖ ^ 2` plus the Gaussian obstacle penalty `pathPlanning2DObstacle.eval x`. -/
theorem pathPlanning2DProblem_runningCost_eq_control_add_obstacle
    (y x u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    pathPlanning2DProblem.runningCost y x u t =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + pathPlanning2DObstacle.eval x :=
  rfl

/-- Obstacle-free LQR control cost lower bound: the running cost of `pathPlanning2DProblem` is
bounded below by the quadratic control effort `(1 / 2) * ‖u‖ ^ 2`. -/
theorem pathPlanning2DProblem_runningCost_ge_control
    (y x u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ pathPlanning2DProblem.runningCost y x u t := by
  dsimp only [pathPlanning2DProblem]
  have hobs : 0 ≤ pathPlanning2DObstacle.eval x :=
    pathPlanning2DObstacle.eval_nonneg (by dsimp only [pathPlanning2DObstacle]; norm_num) x
  linarith

/-- Running cost of `pathPlanning2DProblem` is nonnegative everywhere. -/
theorem pathPlanning2DProblem_runningCost_nonneg
    (y x u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ pathPlanning2DProblem.runningCost y x u t := by
  dsimp only [pathPlanning2DProblem]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
  have h2 : 0 ≤ pathPlanning2DObstacle.eval x :=
    pathPlanning2DObstacle.eval_nonneg (by dsimp only [pathPlanning2DObstacle]; norm_num) x
  linarith

/-- Terminal cost of `pathPlanning2DProblem` is nonnegative everywhere. -/
theorem pathPlanning2DProblem_terminalCost_nonneg
    (y x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ pathPlanning2DProblem.terminalCost y x := by
  dsimp only [pathPlanning2DProblem]
  positivity

/-- Smoothness (`ContDiff ℝ m`) of the running cost `x ↦ pathPlanning2DProblem.runningCost y x u t`.
-/
theorem contDiff_pathPlanning2DProblem_runningCost
    (y u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x ↦ pathPlanning2DProblem.runningCost y x u t) :=
  contDiff_const.add (pathPlanning2DObstacle.contDiff_eval m)

end PathPlanning2D

/-! ### Section 5.2: 12D Quadcopter Path Planning with Different Targets -/

section Quadcopter12D

/-- First-order 12D quadcopter dynamics `\eqref{eq:quad_dynamics}` on state
`x = (x, y, z, vx, vy, vz, ψ, θ, φ, ωψ, ωθ, ωφ) ∈ ℝ^12` and control
`u = (thrust, τψ, τθ, τφ) ∈ ℝ^4` with mass `m` and gravitational acceleration `g`. -/
noncomputable def quadcopterDynamics (m g : ℝ)
    (x : EuclideanSpace ℝ (Fin 12)) (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 ![
    x.ofLp 3,
    x.ofLp 4,
    x.ofLp 5,
    (u.ofLp 0 / m) *
      (Real.sin (x.ofLp 6) * Real.sin (x.ofLp 8) +
        Real.cos (x.ofLp 6) * Real.sin (x.ofLp 7) * Real.cos (x.ofLp 8)),
    (u.ofLp 0 / m) *
      (-Real.cos (x.ofLp 6) * Real.sin (x.ofLp 8) +
        Real.sin (x.ofLp 6) * Real.sin (x.ofLp 7) * Real.cos (x.ofLp 8)),
    (u.ofLp 0 / m) * Real.cos (x.ofLp 7) * Real.cos (x.ofLp 8) - g,
    x.ofLp 9,
    x.ofLp 10,
    x.ofLp 11,
    u.ofLp 1,
    u.ofLp 2,
    u.ofLp 3
  ]

/-- Stationary quadcopter target state `y = [y₁, y₂, y₃, 0, ..., 0]ᵀ ∈ ℝ^12` with zero target
velocities, Euler angles, and angular rates (`Section 5.2`). -/
def quadcopterTargetState (y₁ y₂ y₃ : ℝ) : EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 ![y₁, y₂, y₃, 0, 0, 0, 0, 0, 0, 0, 0, 0]

@[simp, grind =]
lemma quadcopterTargetState_ofLp (y₁ y₂ y₃ : ℝ) :
    (quadcopterTargetState y₁ y₂ y₃).ofLp = ![y₁, y₂, y₃, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  rfl

/-- Parametric 12D quadcopter optimal control problem (`T = 2`, `m = 1`, `g = 9.8`,
`L(x, u) = (1 / 2) * ‖u‖ ^ 2`, `G(x; y) = 500 * ‖x - y‖ ^ 2`). -/
noncomputable def quadcopterProblem :
    ParametricControlProblem 12 4 (EuclideanSpace ℝ (Fin 12)) where
  horizon := 2
  dynamics := fun x u _ ↦ quadcopterDynamics 1 (9.8 : ℝ) x u
  controlConstraint := Set.univ
  runningCost := fun _ _ u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  terminalCost := fun y x ↦ 500 * ‖x - y‖ ^ 2

/-- Running cost of `quadcopterProblem` is nonnegative everywhere. -/
theorem quadcopterProblem_runningCost_nonneg
    (y x : EuclideanSpace ℝ (Fin 12)) (u : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    0 ≤ quadcopterProblem.runningCost y x u t := by
  dsimp only [quadcopterProblem]
  positivity

/-- Terminal cost of `quadcopterProblem` is nonnegative everywhere. -/
theorem quadcopterProblem_terminalCost_nonneg
    (y x : EuclideanSpace ℝ (Fin 12)) :
    0 ≤ quadcopterProblem.terminalCost y x := by
  dsimp only [quadcopterProblem]
  positivity

/-- **Quadcopter hover equilibrium**: at any spatial position `(x₀, y₀, z₀)` with zero linear
velocity, zero Euler angles `(ψ, θ, φ) = (0, 0, 0)`, and zero angular rates, applying hover thrust
`u₀ = m * g` and zero torques `(0, 0, 0)` yields `quadcopterDynamics m g x u = 0` whenever `m ≠ 0`.
-/
theorem quadcopterDynamics_hover_eq_zero {m g : ℝ} (hm : m ≠ 0) (x₀ y₀ z₀ : ℝ) :
    quadcopterDynamics m g
      (WithLp.toLp 2 ![x₀, y₀, z₀, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (WithLp.toLp 2 ![m * g, 0, 0, 0]) = 0 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;>
    simp [quadcopterDynamics, hm]

/-- Smoothness (`ContDiff ℝ k`) of `quadcopterDynamics m g` in `(x, u)` for every `k`. -/
theorem contDiff_quadcopterDynamics (m g : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 12) × EuclideanSpace ℝ (Fin 4) ↦
      quadcopterDynamics m g p.1 p.2) := by
  have hx : ∀ i : Fin 12,
      ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 12) × EuclideanSpace ℝ (Fin 4) ↦
        p.1.ofLp i) := fun i ↦ (coordCLM 12 i).contDiff.comp contDiff_fst
  have hu : ∀ i : Fin 4,
      ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 12) × EuclideanSpace ℝ (Fin 4) ↦
        p.2.ofLp i) := fun i ↦ (coordCLM 4 i).contDiff.comp contDiff_snd
  let e : (Fin 12 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 12) :=
    (WithLp.linearEquiv 2 ℝ (Fin 12 → ℝ)).symm.toContinuousLinearEquiv
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact hx 3
  · exact hx 4
  · exact hx 5
  · exact ((hu 0).div_const m).mul
      (((Real.contDiff_sin.comp (hx 6)).mul (Real.contDiff_sin.comp (hx 8))).add
        (((Real.contDiff_cos.comp (hx 6)).mul (Real.contDiff_sin.comp (hx 7))).mul
          (Real.contDiff_cos.comp (hx 8))))
  · exact ((hu 0).div_const m).mul
      ((((Real.contDiff_cos.comp (hx 6)).neg).mul (Real.contDiff_sin.comp (hx 8))).add
        (((Real.contDiff_sin.comp (hx 6)).mul (Real.contDiff_sin.comp (hx 7))).mul
          (Real.contDiff_cos.comp (hx 8))))
  · exact ((((hu 0).div_const m).mul (Real.contDiff_cos.comp (hx 7))).mul
      (Real.contDiff_cos.comp (hx 8))).sub contDiff_const
  · exact hx 9
  · exact hx 10
  · exact hx 11
  · exact hu 1
  · exact hu 2
  · exact hu 3

private lemma second_deriv_eq_of_first_deriv_on {a b : ℝ} {f v : ℝ → ℝ} {dv : ℝ} {t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hf : ∀ s ∈ Set.Ioo a b, HasDerivAt f (v s) s)
    (hv : HasDerivAt v dv t) :
    deriv (deriv f) t = dv := by
  have hev : deriv f =ᶠ[nhds t] v :=
    Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ (hf s hs).deriv
  rw [hev.deriv_eq, hv.deriv]

/-- **Second-order ODE equivalence (`\eqref{eq:quad_dynamics}`) on an open interval `(a, b)`**:
any trajectory `(x, u)` satisfying the first-order system
`HasDerivAt x (quadcopterDynamics m g (x s) (u s)) s` for all `s ∈ Set.Ioo a b` satisfies the
six second-order differential equations `\eqref{eq:quad_dynamics}` at every `t ∈ Set.Ioo a b`. -/
theorem quadcopterDynamics_secondOrder_eq_on {m g a b : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 12)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ s ∈ Set.Ioo a b, HasDerivAt x (quadcopterDynamics m g (x s) (u s)) s)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    deriv (deriv (fun s ↦ (x s).ofLp 0)) t =
      ((u t).ofLp 0 / m) *
        (Real.sin ((x t).ofLp 6) * Real.sin ((x t).ofLp 8) +
          Real.cos ((x t).ofLp 6) * Real.sin ((x t).ofLp 7) * Real.cos ((x t).ofLp 8)) ∧
    deriv (deriv (fun s ↦ (x s).ofLp 1)) t =
      ((u t).ofLp 0 / m) *
        (-Real.cos ((x t).ofLp 6) * Real.sin ((x t).ofLp 8) +
          Real.sin ((x t).ofLp 6) * Real.sin ((x t).ofLp 7) * Real.cos ((x t).ofLp 8)) ∧
    deriv (deriv (fun s ↦ (x s).ofLp 2)) t =
      ((u t).ofLp 0 / m) * Real.cos ((x t).ofLp 7) * Real.cos ((x t).ofLp 8) - g ∧
    deriv (deriv (fun s ↦ (x s).ofLp 6)) t = (u t).ofLp 1 ∧
    deriv (deriv (fun s ↦ (x s).ofLp 7)) t = (u t).ofLp 2 ∧
    deriv (deriv (fun s ↦ (x s).ofLp 8)) t = (u t).ofLp 3 := by
  have hcoord : ∀ (i : Fin 12) (s : ℝ), s ∈ Set.Ioo a b →
      HasDerivAt (fun r ↦ (x r).ofLp i) ((quadcopterDynamics m g (x s) (u s)).ofLp i) s :=
    fun i s hs ↦ (coordCLM 12 i).hasFDerivAt.comp_hasDerivAt s (hx s hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact second_deriv_eq_of_first_deriv_on ht
      (fun s hs ↦ by simpa [quadcopterDynamics] using hcoord 0 s hs)
      (by simpa [quadcopterDynamics] using hcoord 3 t ht)
  · exact second_deriv_eq_of_first_deriv_on ht
      (fun s hs ↦ by simpa [quadcopterDynamics] using hcoord 1 s hs)
      (by simpa [quadcopterDynamics] using hcoord 4 t ht)
  · exact second_deriv_eq_of_first_deriv_on ht
      (fun s hs ↦ by simpa [quadcopterDynamics] using hcoord 2 s hs)
      (by simpa [quadcopterDynamics] using hcoord 5 t ht)
  · exact second_deriv_eq_of_first_deriv_on ht
      (fun s hs ↦ by simpa [quadcopterDynamics] using hcoord 6 s hs)
      (by simpa [quadcopterDynamics] using hcoord 9 t ht)
  · exact second_deriv_eq_of_first_deriv_on ht
      (fun s hs ↦ by simpa [quadcopterDynamics] using hcoord 7 s hs)
      (by simpa [quadcopterDynamics] using hcoord 10 t ht)
  · exact second_deriv_eq_of_first_deriv_on ht
      (fun s hs ↦ by simpa [quadcopterDynamics] using hcoord 8 s hs)
      (by simpa [quadcopterDynamics] using hcoord 11 t ht)

/-- **Second-order ODE equivalence (`\eqref{eq:quad_dynamics}`)**: any curve `(x, u)` satisfying
`HasDerivAt x (quadcopterDynamics m g (x s) (u s)) s` for all `s : ℝ` satisfies the six
second-order equations `\eqref{eq:quad_dynamics}` at every `t : ℝ`. -/
theorem quadcopterDynamics_secondOrder_eq {m g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 12)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ s, HasDerivAt x (quadcopterDynamics m g (x s) (u s)) s) (t : ℝ) :
    deriv (deriv (fun s ↦ (x s).ofLp 0)) t =
      ((u t).ofLp 0 / m) *
        (Real.sin ((x t).ofLp 6) * Real.sin ((x t).ofLp 8) +
          Real.cos ((x t).ofLp 6) * Real.sin ((x t).ofLp 7) * Real.cos ((x t).ofLp 8)) ∧
    deriv (deriv (fun s ↦ (x s).ofLp 1)) t =
      ((u t).ofLp 0 / m) *
        (-Real.cos ((x t).ofLp 6) * Real.sin ((x t).ofLp 8) +
          Real.sin ((x t).ofLp 6) * Real.sin ((x t).ofLp 7) * Real.cos ((x t).ofLp 8)) ∧
    deriv (deriv (fun s ↦ (x s).ofLp 2)) t =
      ((u t).ofLp 0 / m) * Real.cos ((x t).ofLp 7) * Real.cos ((x t).ofLp 8) - g ∧
    deriv (deriv (fun s ↦ (x s).ofLp 6)) t = (u t).ofLp 1 ∧
    deriv (deriv (fun s ↦ (x s).ofLp 7)) t = (u t).ofLp 2 ∧
    deriv (deriv (fun s ↦ (x s).ofLp 8)) t = (u t).ofLp 3 :=
  quadcopterDynamics_secondOrder_eq_on (a := t - 1) (b := t + 1)
    (fun s _ ↦ hx s) ⟨by linarith, by linarith⟩

/-- Concrete accelerated vertical-climb witness for `quadcopterDynamics` and
`quadcopterDynamics_secondOrder_eq`: for `m ≠ 0` and any vertical acceleration `a`, applying
constant thrust `m * (g + a)` and zero torques yields vertical trajectory
`z(t) = (1 / 2) * a * t ^ 2` with `deriv (deriv z) t = a`. -/
theorem witness_quadcopter_verticalClimb_secondOrder {m g : ℝ} (hm : m ≠ 0) (a t : ℝ) :
    let e₂ : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 (Pi.single 2 (1 : ℝ))
    let e₅ : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 (Pi.single 5 (1 : ℝ))
    let x : ℝ → EuclideanSpace ℝ (Fin 12) := fun s ↦
      ((1 / 2 : ℝ) * a * s ^ 2) • e₂ + (a * s) • e₅
    let u : ℝ → EuclideanSpace ℝ (Fin 4) := fun _ ↦
      WithLp.toLp 2 ![m * (g + a), 0, 0, 0]
    (∀ s, HasDerivAt x (quadcopterDynamics m g (x s) (u s)) s) ∧
      deriv (deriv (fun s ↦ (x s).ofLp 2)) t = a := by
  intro e₂ e₅ x u
  have hx : ∀ s, HasDerivAt x (quadcopterDynamics m g (x s) (u s)) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * a * r ^ 2) (a * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * a)) using 1
      ring
    have h2 : HasDerivAt (fun r : ℝ ↦ a * r) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    convert (h1.smul_const e₂).add (h2.smul_const e₅) using 1
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;>
      simp [x, quadcopterDynamics, e₂, e₅, u, hm]
  refine ⟨hx, ?_⟩
  have h2 := (quadcopterDynamics_secondOrder_eq hx t).2.2.1
  have h7 : (x t).ofLp 7 = 0 := by simp [x, e₂, e₅]
  have h8 : (x t).ofLp 8 = 0 := by simp [x, e₂, e₅]
  have hu0 : (u t).ofLp 0 = m * (g + a) := rfl
  rw [h7, h8, hu0, Real.cos_zero, mul_one, mul_one] at h2
  rw [h2]
  field_simp [hm]
  ring

end Quadcopter12D

/-! ### Section 5.3: 4D Kinematic Bicycle Control with Single and Double Obstacles -/

section KinematicBicycle4D

/-- 4D kinematic bicycle dynamics `\eqref{eq:bike_dynamics}` on state `x = [x, y, θ, v]ᵀ ∈ ℝ^4`
and control `u = [δ, a]ᵀ ∈ ℝ^2` with wheelbase `l`:
`[v * cos θ, v * sin θ, (v / l) * tan δ, a]ᵀ`. -/
noncomputable def bicycleDynamics (l : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    x.ofLp 3 * Real.cos (x.ofLp 2),
    x.ofLp 3 * Real.sin (x.ofLp 2),
    (x.ofLp 3 / l) * Real.tan (u.ofLp 0),
    u.ofLp 1
  ]

/-- Smoothness (`ContDiffAt ℝ k`) of `bicycleDynamics l` in `(x, u)` at every point where
`Real.cos (u.ofLp 0) ≠ 0` (away from steering angle `δ = ±π / 2`). -/
theorem contDiffAt_bicycleDynamics (l : ℝ) (k : WithTop ℕ∞)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2))
    (hcos : Real.cos (u.ofLp 0) ≠ 0) :
    ContDiffAt ℝ k (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
      bicycleDynamics l p.1 p.2) (x, u) := by
  have hx : ∀ i : Fin 4,
      ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
        p.1.ofLp i) := fun i ↦ (coordCLM 4 i).contDiff.comp contDiff_fst
  have hu : ∀ i : Fin 2,
      ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
        p.2.ofLp i) := fun i ↦ (coordCLM 2 i).contDiff.comp contDiff_snd
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  refine e.contDiff.contDiffAt.comp (x, u) (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (hx 3).contDiffAt.mul (Real.contDiff_cos.comp (hx 2)).contDiffAt
  · exact (hx 3).contDiffAt.mul (Real.contDiff_sin.comp (hx 2)).contDiffAt
  · simp_rw [Real.tan_eq_sin_div_cos]
    exact ((hx 3).div_const l).contDiffAt.mul
      ((Real.contDiff_sin.comp (hu 0)).contDiffAt.div
        (Real.contDiff_cos.comp (hu 0)).contDiffAt hcos)
  · exact (hu 1).contDiffAt

/-- Extracts the 2D planar position `(x, y)` from a 4D bicycle state `[x, y, θ, v]ᵀ`. -/
def bicyclePlanarPos (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1]

/-- Fixed target state `y = [5, 5, π / 4, 0]ᵀ ∈ ℝ^4` used in Section 5.3. -/
noncomputable def bicycleTargetState : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![5, 5, Real.pi / 4, 0]

/-- Parametric 4D kinematic bicycle control problem with a single Gaussian obstacle
`obs : GaussianObstacle 2` (`T = 5`, wheelbase `l = 0.5`,
`L(x, u) = (1 / 2) * ‖u‖ ^ 2 + obs.eval (bicyclePlanarPos x)`,
`G(x) = 50 * ‖x - bicycleTargetState‖ ^ 2`). -/
noncomputable def bicycleSingleObstacleProblem :
    ParametricControlProblem 4 2 (GaussianObstacle 2) where
  horizon := 5
  dynamics := fun x u _ ↦ bicycleDynamics (0.5 : ℝ) x u
  controlConstraint := Set.univ
  runningCost := fun obs x u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + obs.eval (bicyclePlanarPos x)
  terminalCost := fun _ x ↦ 50 * ‖x - bicycleTargetState‖ ^ 2

/-- Parametric 4D kinematic bicycle control problem with two Gaussian obstacles
`obs : Fin 2 → GaussianObstacle 2` (`T = 5`, wheelbase `l = 0.5`,
`L(x, u) = (1 / 2) * ‖u‖ ^ 2 + GaussianObstacle.sumEval obs (bicyclePlanarPos x)`). -/
noncomputable def bicycleDoubleObstacleProblem :
    ParametricControlProblem 4 2 (Fin 2 → GaussianObstacle 2) where
  horizon := 5
  dynamics := fun x u _ ↦ bicycleDynamics (0.5 : ℝ) x u
  controlConstraint := Set.univ
  runningCost := fun obs x u _ ↦
    (1 / 2 : ℝ) * ‖u‖ ^ 2 + GaussianObstacle.sumEval obs (bicyclePlanarPos x)
  terminalCost := fun _ x ↦ 50 * ‖x - bicycleTargetState‖ ^ 2

/-- Running cost of `bicycleSingleObstacleProblem` is nonnegative whenever `0 ≤ obs.amplitude`. -/
theorem bicycleSingleObstacleProblem_runningCost_nonneg
    (obs : GaussianObstacle 2) (hA : 0 ≤ obs.amplitude)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ bicycleSingleObstacleProblem.runningCost obs x u t := by
  dsimp only [bicycleSingleObstacleProblem]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
  have h2 : 0 ≤ obs.eval (bicyclePlanarPos x) := obs.eval_nonneg hA (bicyclePlanarPos x)
  linarith

/-- Running cost of `bicycleDoubleObstacleProblem` is nonnegative whenever both obstacle
amplitudes are nonnegative. -/
theorem bicycleDoubleObstacleProblem_runningCost_nonneg
    (obs : Fin 2 → GaussianObstacle 2) (hA : ∀ i, 0 ≤ (obs i).amplitude)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ bicycleDoubleObstacleProblem.runningCost obs x u t := by
  dsimp only [bicycleDoubleObstacleProblem]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
  have h2 : 0 ≤ GaussianObstacle.sumEval obs (bicyclePlanarPos x) :=
    GaussianObstacle.sumEval_nonneg obs hA (bicyclePlanarPos x)
  linarith

/-- Terminal cost of `bicycleSingleObstacleProblem` is nonnegative everywhere. -/
theorem bicycleSingleObstacleProblem_terminalCost_nonneg
    (obs : GaussianObstacle 2) (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ bicycleSingleObstacleProblem.terminalCost obs x := by
  dsimp only [bicycleSingleObstacleProblem]
  positivity

/-- **Stationary bicycle equilibrium**: at zero velocity `v = 0` and zero acceleration `a = 0`,
`bicycleDynamics l (x, y, θ, 0) (δ, 0) = 0` for every position `(x, y)`, heading `θ`, steering
angle `δ`, and wheelbase `l`. -/
theorem bicycleDynamics_stationary_eq_zero (l x y θ δ : ℝ) :
    bicycleDynamics l (WithLp.toLp 2 ![x, y, θ, 0]) (WithLp.toLp 2 ![δ, 0]) = 0 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [bicycleDynamics]

/-- Running cost of the double-obstacle bicycle problem decomposes into the single-obstacle
running cost for `obs 0` plus the second obstacle penalty `(obs 1).eval`. -/
theorem bicycleDoubleObstacleProblem_runningCost_eq_add
    (obs : Fin 2 → GaussianObstacle 2)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bicycleDoubleObstacleProblem.runningCost obs x u t =
      bicycleSingleObstacleProblem.runningCost (obs 0) x u t +
        (obs 1).eval (bicyclePlanarPos x) := by
  dsimp only [bicycleDoubleObstacleProblem, bicycleSingleObstacleProblem]
  rw [GaussianObstacle.sumEval_apply, Fin.sum_univ_two, add_assoc]

end KinematicBicycle4D

end OptimalControl

end Papers.arxiv_2509_18404
