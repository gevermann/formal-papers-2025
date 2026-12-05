module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Zareh Andaryan, Michael G. H.
   Bell, Mohsen Ramezani, Glenn Geers, "V*: An Efficient Motion Planning Algorithm for
   Autonomous Vehicles", arXiv:2508.06404, https://arxiv.org/abs/2508.06404v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdullah Zareh Andaryan, Michael G. H. Bell,
Mohsen Ramezani, Glenn Geers, "V*: An Efficient Motion Planning Algorithm for Autonomous
Vehicles", arXiv:2508.06404 (v1), https://arxiv.org/abs/2508.06404v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2508_06404/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_06404.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kinematic Bicycle Model and Transient Ackermann Steering Dynamics

This module formalizes the continuous-time vehicle kinematics and transient Ackermann steering
geometry from the subsection *Kinematic Constraints* of `arXiv:2508.06404v1` under standard Lean
axioms:

1. **Kinematic bicycle ODEs**: $\dot{x} = v\cos\theta$, $\dot{y} = v\sin\theta$,
   $\dot{\theta} = \frac{v}{L}\tan\delta$, $\dot{v} = a$, and $\dot{x}^2 + \dot{y}^2 = v^2$.
2. **Steady-state Ackermann geometry**: $r^2 = L^2 + r_{\mathrm{rear}}^2$,
   $v_\infty = \omega\sqrt{r^2 - L^2}$, $\cos\delta_\infty = \sqrt{r^2 - L^2}/r$, and
   $\delta_\infty = \arccos(\sqrt{r^2 - L^2}/r) \in [0, \pi/2)$ for $0 \le L < r$.
3. **Transient steering and speed**: $\delta(t) = \delta_\infty(1 - e^{-\beta t})$,
   $v(t) = r\omega\cos\delta(t)$, initial values at $t = 0$, positivity of $\cos\delta(t)$,
   derivatives, and $t \to \infty$ limits.
4. **Orientation ODE and integral**: $\theta(t) = \frac{r\omega}{L}\int_0^t \sin\delta(s)\,ds$
   solves $\dot{\theta} = \frac{v}{L}\tan\delta$, forms a full `IsBicycleTrajectory`, and satisfies
   $\dot{\theta}(t) \to \omega$ as $t \to \infty$.
5. **Decay constant scaling**: $\beta = k\frac{\omega r}{L}$ (calibrated at $k = 2/5$), positivity,
   and strict monotonicity in $\omega$, $r$, and $L^{-1}$.
6. **Rear- and front-wheel reconstruction**: $R(t) = F(t) - (L\cos\theta(t), L\sin\theta(t))$ and
   $F(t) = R(t) + (L\cos\theta(t), L\sin\theta(t))$ via `planarVec` with
   $\mathrm{dist}(F(t), R(t)) = L$, round-trip cancellation, exact constant front-wheel speed
   $\dot{F}_x(t)^2 + \dot{F}_y(t)^2 = (r\omega)^2$ along the transient Ackermann trajectory, plus
   benchmark vehicle verification ($L = 2$, $r = 4$, $\omega = 1$, $k = 2/5$,
   $\delta_\infty = \pi / 6$).

## Main declarations

In `namespace Papers.arxiv_2508_06404`:
* `IsBicycleTrajectory`, `IsBicycleTrajectory.deriv_x_sq_add_deriv_y_sq`
* `rearTurningRadius`, `sq_add_rearTurningRadius_sq`, `steadyStateRearSpeed`,
  `steadyStateCosSteering`, `steadyStateSteeringAngle`, `steadyStateSteeringAngle_mem_Ico`
* `instantaneousRearSpeed`, `transientSteeringAngle`, `cos_transientSteeringAngle_pos`,
  `transientRearSpeed`, `tendsto_transientSteeringAngle_atTop`,
  `tendsto_transientRearSpeed_steadyState`
* `transientHeading`, `hasDerivAt_transientHeading_eq_tan`, `tendsto_deriv_transientHeading_atTop`,
  `transientRearAcceleration`, `transientRearX`, `transientRearY`, `isBicycleTrajectory_transient`,
  `isBicycleTrajectory_transient_steadyState`
* `steeringDecayConstant`, `calibratedSteeringDecayConstant`, `rearWheelCoordX`, `rearWheelCoordY`,
  `rearWheelPosition`, `dist_rearWheelPosition`, `frontWheelCoordX`, `frontWheelCoordY`,
  `frontWheelPosition`, `rearWheelPosition_frontWheelPosition`,
  `frontWheelPosition_rearWheelPosition`, `dist_frontWheelPosition`
* `transientFrontX`, `transientFrontY`, `hasDerivAt_transientFrontX`,
  `hasDerivAt_transientFrontY`, `transientFront_speed_sq`,
  `benchmark_vehicle_transient_turn_verification`

## Source correspondence

* Bicycle model ODEs (`\label{thetadot}`, `main.tex:729–736`, Fig. `\label{bicyclemodel}`):
  `IsBicycleTrajectory` and its derivative/speed identities.
* Steady-state Ackermann geometry (`\label{eq:vfinal}`, `main.tex:764–801`,
  Fig. `\label{steadystate}`): `rearTurningRadius`, `sq_add_rearTurningRadius_sq`,
  `steadyStateRearSpeed`, `steadyStateCosSteering`, `steadyStateSteeringAngle`.
* Transient steering, speed, and orientation (`\label{eq:delta}`, `main.tex:785–846`):
  `instantaneousRearSpeed`, `transientSteeringAngle`, `transientRearSpeed`, `transientHeading`,
  `hasDerivAt_transientHeading_eq_tan`, `tendsto_deriv_transientHeading_atTop`,
  `isBicycleTrajectory_transient`, `isBicycleTrajectory_transient_steadyState`,
  `transientFrontX`, `transientFrontY`, `hasDerivAt_transientFrontX`,
  `hasDerivAt_transientFrontY`, `transientFront_speed_sq`.
* Decay scaling (`main.tex:847–884`), rear- and front-wheel coordinates (`main.tex:886–893`), and
  benchmark parameters (`main.tex:262–264`, `882–884`): `steeringDecayConstant`,
  `calibratedSteeringDecayConstant`, `rearWheelPosition`, `dist_rearWheelPosition`,
  `frontWheelPosition`, `rearWheelPosition_frontWheelPosition`,
  `frontWheelPosition_rearWheelPosition`, `benchmark_vehicle_transient_turn_verification`.

## Formalization Notes

See `README.md#formalization-notes` (item 6) for the minor subscript notation typo
`v_r(0) = r ω` at `main.tex:793` (`v(0) = r ω` in `transientRearSpeed_zero`).
-/

public section

namespace Papers.arxiv_2508_06404

/-! ### 1. Kinematic Bicycle Model Differential Equations -/

/-- A trajectory `(x, y, θ, v)` driven by steering angle `δ` and rear-wheel scalar acceleration `a`
satisfies the kinematic bicycle model with wheelbase `L` at time `t`. -/
def IsBicycleTrajectory (L : ℝ) (x y θ v δ a : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt x (v t * Real.cos (θ t)) t ∧
    HasDerivAt y (v t * Real.sin (θ t)) t ∧
    HasDerivAt θ ((v t / L) * Real.tan (δ t)) t ∧
    HasDerivAt v (a t) t

theorem isBicycleTrajectory_def (L : ℝ) (x y θ v δ a : ℝ → ℝ) (t : ℝ) :
    IsBicycleTrajectory L x y θ v δ a t =
      (HasDerivAt x (v t * Real.cos (θ t)) t ∧
        HasDerivAt y (v t * Real.sin (θ t)) t ∧
        HasDerivAt θ ((v t / L) * Real.tan (δ t)) t ∧
        HasDerivAt v (a t) t) := by rfl

@[simp, grind =]
theorem isBicycleTrajectory_iff (L : ℝ) (x y θ v δ a : ℝ → ℝ) (t : ℝ) :
    IsBicycleTrajectory L x y θ v δ a t ↔
      HasDerivAt x (v t * Real.cos (θ t)) t ∧
        HasDerivAt y (v t * Real.sin (θ t)) t ∧
        HasDerivAt θ ((v t / L) * Real.tan (δ t)) t ∧
        HasDerivAt v (a t) t := by rfl

theorem IsBicycleTrajectory.hasDerivAt_x {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) : HasDerivAt x (v t * Real.cos (θ t)) t := h.1

theorem IsBicycleTrajectory.hasDerivAt_y {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) : HasDerivAt y (v t * Real.sin (θ t)) t := h.2.1

theorem IsBicycleTrajectory.hasDerivAt_theta {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) :
    HasDerivAt θ ((v t / L) * Real.tan (δ t)) t := h.2.2.1

theorem IsBicycleTrajectory.hasDerivAt_v {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) : HasDerivAt v (a t) t := h.2.2.2

theorem IsBicycleTrajectory.deriv_x {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) : deriv x t = v t * Real.cos (θ t) :=
  h.hasDerivAt_x.deriv

theorem IsBicycleTrajectory.deriv_y {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) : deriv y t = v t * Real.sin (θ t) :=
  h.hasDerivAt_y.deriv

theorem IsBicycleTrajectory.deriv_theta {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) : deriv θ t = (v t / L) * Real.tan (δ t) :=
  h.hasDerivAt_theta.deriv

theorem IsBicycleTrajectory.deriv_v {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) : deriv v t = a t :=
  h.hasDerivAt_v.deriv

/-- Along any kinematic bicycle trajectory at time `t`, `ẋ(t)² + ẏ(t)² = v(t)²`. -/
theorem IsBicycleTrajectory.deriv_x_sq_add_deriv_y_sq {L : ℝ} {x y θ v δ a : ℝ → ℝ} {t : ℝ}
    (h : IsBicycleTrajectory L x y θ v δ a t) :
    deriv x t ^ 2 + deriv y t ^ 2 = v t ^ 2 := by
  rw [h.deriv_x, h.deriv_y]
  have h1 : (v t * Real.cos (θ t)) ^ 2 + (v t * Real.sin (θ t)) ^ 2 =
      v t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one]

/-! ### 2. Steady-State Ackermann Turning Geometry -/

/-- Steady-state rear-axle circular turning radius `r_rear = √(r² - L²)` for wheelbase `L` and
front turning radius `r`. -/
noncomputable def rearTurningRadius (r L : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - L ^ 2)

theorem rearTurningRadius_def (r L : ℝ) :
    rearTurningRadius r L = Real.sqrt (r ^ 2 - L ^ 2) := by rfl

@[simp, grind =]
theorem rearTurningRadius_self (r : ℝ) : rearTurningRadius r r = 0 := by
  simp [rearTurningRadius_def]

@[simp, grind =]
theorem rearTurningRadius_zero_right {r : ℝ} (hr : 0 ≤ r) : rearTurningRadius r 0 = r := by
  simp [rearTurningRadius_def, Real.sqrt_sq hr]

/-- The steady-state rear turning radius is always nonnegative. -/
theorem rearTurningRadius_nonneg (r L : ℝ) : 0 ≤ rearTurningRadius r L :=
  Real.sqrt_nonneg _

/-- For `0 ≤ L < r`, the steady-state rear turning radius `√(r² - L²)` is strictly positive. -/
theorem rearTurningRadius_pos {r L : ℝ} (hL : 0 ≤ L) (hLr : L < r) :
    0 < rearTurningRadius r L := by
  rw [rearTurningRadius_def, Real.sqrt_pos]
  nlinarith

/-- For `0 ≤ L ≤ r`, the squared rear turning radius equals `r² - L²`. -/
theorem rearTurningRadius_sq {r L : ℝ} (hL : 0 ≤ L) (hLr : L ≤ r) :
    rearTurningRadius r L ^ 2 = r ^ 2 - L ^ 2 := by
  rw [rearTurningRadius_def, Real.sq_sqrt]
  nlinarith

/-- Pythagorean turning-radius identity: for `0 ≤ L ≤ r`, `L² + r_rear² = r²`. -/
theorem sq_add_rearTurningRadius_sq {r L : ℝ} (hL : 0 ≤ L) (hLr : L ≤ r) :
    L ^ 2 + rearTurningRadius r L ^ 2 = r ^ 2 := by
  rw [rearTurningRadius_sq hL hLr]
  ring

/-- Steady-state rear-wheel linear speed `v_∞ = ω √(r² - L²)` at angular speed `ω`. -/
noncomputable def steadyStateRearSpeed (ω r L : ℝ) : ℝ :=
  ω * rearTurningRadius r L

theorem steadyStateRearSpeed_def (ω r L : ℝ) :
    steadyStateRearSpeed ω r L = ω * rearTurningRadius r L := by rfl

theorem steadyStateRearSpeed_eq_mul_sqrt (ω r L : ℝ) :
    steadyStateRearSpeed ω r L = ω * Real.sqrt (r ^ 2 - L ^ 2) := by rfl

@[simp, grind =]
theorem steadyStateRearSpeed_zero_left (r L : ℝ) : steadyStateRearSpeed 0 r L = 0 := by
  simp [steadyStateRearSpeed_def]

@[simp, grind =]
theorem steadyStateRearSpeed_self (ω r : ℝ) : steadyStateRearSpeed ω r r = 0 := by
  simp [steadyStateRearSpeed_def]

/-- For `ω ≥ 0`, the steady-state rear-wheel speed is nonnegative. -/
theorem steadyStateRearSpeed_nonneg {ω : ℝ} (hω : 0 ≤ ω) (r L : ℝ) :
    0 ≤ steadyStateRearSpeed ω r L :=
  mul_nonneg hω (rearTurningRadius_nonneg r L)

/-- Steady-state steering cosine `cos δ_∞ = √(r² - L²) / r`. -/
noncomputable def steadyStateCosSteering (r L : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - L ^ 2) / r

theorem steadyStateCosSteering_def (r L : ℝ) :
    steadyStateCosSteering r L = Real.sqrt (r ^ 2 - L ^ 2) / r := by rfl

theorem steadyStateCosSteering_eq_rearTurningRadius_div (r L : ℝ) :
    steadyStateCosSteering r L = rearTurningRadius r L / r := by rfl

/-- For `r > 0`, the steady-state steering cosine is nonnegative. -/
theorem steadyStateCosSteering_nonneg {r : ℝ} (hr : 0 < r) (L : ℝ) :
    0 ≤ steadyStateCosSteering r L :=
  div_nonneg (Real.sqrt_nonneg _) hr.le

/-- For `0 ≤ L < r`, the steady-state steering cosine is strictly positive. -/
theorem steadyStateCosSteering_pos {r L : ℝ} (hL : 0 ≤ L) (hLr : L < r) :
    0 < steadyStateCosSteering r L := by
  rw [steadyStateCosSteering_eq_rearTurningRadius_div]
  exact div_pos (rearTurningRadius_pos hL hLr) (lt_of_le_of_lt hL hLr)

/-- For `r > 0`, the steady-state steering cosine is at most `1`. -/
theorem steadyStateCosSteering_le_one {r : ℝ} (hr : 0 < r) (L : ℝ) :
    steadyStateCosSteering r L ≤ 1 := by
  rw [steadyStateCosSteering_def, div_le_iff₀ hr, one_mul]
  exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg L])).trans_eq (Real.sqrt_sq hr.le)

/-- Consistency of `r ω cos δ_∞ = v_∞` whenever `r ≠ 0` and `cos δ_∞ = √(r² - L²) / r`. -/
theorem mul_cos_eq_steadyStateRearSpeed {r ω L δ_inf : ℝ} (hr : r ≠ 0)
    (hδ : Real.cos δ_inf = steadyStateCosSteering r L) :
    r * ω * Real.cos δ_inf = steadyStateRearSpeed ω r L := by
  rw [hδ, steadyStateCosSteering_def, steadyStateRearSpeed_eq_mul_sqrt]
  field_simp [hr]

/-- Steady-state steering angle `δ_∞ = arccos(√(r² - L²) / r)`. -/
noncomputable def steadyStateSteeringAngle (r L : ℝ) : ℝ :=
  Real.arccos (steadyStateCosSteering r L)

theorem steadyStateSteeringAngle_def (r L : ℝ) :
    steadyStateSteeringAngle r L = Real.arccos (steadyStateCosSteering r L) := by rfl

/-- For `r > 0`, `cos (steadyStateSteeringAngle r L) = steadyStateCosSteering r L`. -/
@[simp, grind =]
theorem cos_steadyStateSteeringAngle {r : ℝ} (hr : 0 < r) (L : ℝ) :
    Real.cos (steadyStateSteeringAngle r L) = steadyStateCosSteering r L := by
  rw [steadyStateSteeringAngle_def, Real.cos_arccos]
  · linarith [steadyStateCosSteering_nonneg hr L]
  · exact steadyStateCosSteering_le_one hr L

/-- For `0 ≤ L ≤ r` and `r > 0`, `sin (steadyStateSteeringAngle r L) = L / r`. -/
theorem sin_steadyStateSteeringAngle {r L : ℝ} (hL : 0 ≤ L) (hLr : L ≤ r) (hr : 0 < r) :
    Real.sin (steadyStateSteeringAngle r L) = L / r := by
  rw [steadyStateSteeringAngle_def, Real.sin_arccos, steadyStateCosSteering_def, div_pow,
    Real.sq_sqrt (by nlinarith)]
  have h_eq : 1 - (r ^ 2 - L ^ 2) / r ^ 2 = (L / r) ^ 2 := by
    field_simp [hr.ne']
    ring
  rw [h_eq, Real.sqrt_sq (div_nonneg hL hr.le)]

/-- For `0 ≤ L < r`, the steady-state steering angle lies in `[0, π / 2)`. -/
theorem steadyStateSteeringAngle_mem_Ico {r L : ℝ} (hL : 0 ≤ L) (hLr : L < r) :
    0 ≤ steadyStateSteeringAngle r L ∧ steadyStateSteeringAngle r L < Real.pi / 2 := by
  have hr : 0 < r := lt_of_le_of_lt hL hLr
  refine ⟨Real.arccos_nonneg _, ?_⟩
  rw [steadyStateSteeringAngle_def, ← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by norm_num) (steadyStateCosSteering_pos hL hLr)
    (steadyStateCosSteering_le_one hr L)

/-- For `r > 0`, `r ω cos (steadyStateSteeringAngle r L) = steadyStateRearSpeed ω r L`. -/
theorem mul_cos_steadyStateSteeringAngle (ω : ℝ) {r L : ℝ} (hr : 0 < r) :
    r * ω * Real.cos (steadyStateSteeringAngle r L) = steadyStateRearSpeed ω r L :=
  mul_cos_eq_steadyStateRearSpeed hr.ne' (cos_steadyStateSteeringAngle hr L)

/-! ### 3. Transient Exponential Steering and Rear-Wheel Speed Dynamics -/

/-- Instantaneous rear-wheel speed `v = r ω cos δ`. -/
noncomputable def instantaneousRearSpeed (r ω δ : ℝ) : ℝ :=
  r * ω * Real.cos δ

theorem instantaneousRearSpeed_def (r ω δ : ℝ) :
    instantaneousRearSpeed r ω δ = r * ω * Real.cos δ := by rfl

@[simp, grind =]
theorem instantaneousRearSpeed_zero (r ω : ℝ) : instantaneousRearSpeed r ω 0 = r * ω := by
  simp [instantaneousRearSpeed_def]

/-- Transient steering angle trajectory `δ(t) = δ_∞ (1 - exp (-β t))`. -/
noncomputable def transientSteeringAngle (δ_inf β t : ℝ) : ℝ :=
  δ_inf * (1 - Real.exp (-β * t))

theorem transientSteeringAngle_def (δ_inf β t : ℝ) :
    transientSteeringAngle δ_inf β t = δ_inf * (1 - Real.exp (-β * t)) := by rfl

@[simp, grind =]
theorem transientSteeringAngle_zero (δ_inf β : ℝ) : transientSteeringAngle δ_inf β 0 = 0 := by
  simp [transientSteeringAngle_def]

@[simp, grind =]
theorem transientSteeringAngle_zero_left (β t : ℝ) : transientSteeringAngle 0 β t = 0 := by
  simp [transientSteeringAngle_def]

@[simp, grind =]
theorem transientSteeringAngle_zero_rate (δ_inf t : ℝ) : transientSteeringAngle δ_inf 0 t = 0 := by
  simp [transientSteeringAngle_def]

/-- For `δ_∞ ≥ 0`, `β ≥ 0`, and `t ≥ 0`, the transient steering angle is nonnegative. -/
theorem transientSteeringAngle_nonneg {δ_inf β t : ℝ} (hδ : 0 ≤ δ_inf) (hβ : 0 ≤ β)
    (ht : 0 ≤ t) : 0 ≤ transientSteeringAngle δ_inf β t := by
  rw [transientSteeringAngle_def]
  apply mul_nonneg hδ
  rw [sub_nonneg, Real.exp_le_one_iff]
  nlinarith

/-- For `δ_∞ ≥ 0`, the transient steering angle is bounded above by `δ_∞`. -/
theorem transientSteeringAngle_le {δ_inf : ℝ} (hδ : 0 ≤ δ_inf) (β t : ℝ) :
    transientSteeringAngle δ_inf β t ≤ δ_inf := by
  rw [transientSteeringAngle_def]
  nlinarith [Real.exp_pos (-β * t)]

/-- For `δ_∞ > 0`, the transient steering angle is strictly less than `δ_∞` at finite time `t`. -/
theorem transientSteeringAngle_lt {δ_inf : ℝ} (hδ : 0 < δ_inf) (β t : ℝ) :
    transientSteeringAngle δ_inf β t < δ_inf := by
  rw [transientSteeringAngle_def]
  nlinarith [Real.exp_pos (-β * t)]

/-- For `0 ≤ L < r`, `β ≥ 0`, and `t ≥ 0`, the cosine of the transient steering angle toward
`steadyStateSteeringAngle r L` is strictly positive. -/
theorem cos_transientSteeringAngle_pos {r L β t : ℝ} (hL : 0 ≤ L) (hLr : L < r)
    (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    0 < Real.cos (transientSteeringAngle (steadyStateSteeringAngle r L) β t) := by
  obtain ⟨hδ_nonneg, hδ_lt⟩ := steadyStateSteeringAngle_mem_Ico hL hLr
  have h_nonneg := transientSteeringAngle_nonneg hδ_nonneg hβ ht
  have h_le := transientSteeringAngle_le hδ_nonneg β t
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt h_le hδ_lt⟩

/-- Time derivative `δ̇(t) = δ_∞ β exp (-β t)` of the transient steering angle. -/
theorem hasDerivAt_transientSteeringAngle (δ_inf β t : ℝ) :
    HasDerivAt (transientSteeringAngle δ_inf β) (δ_inf * β * Real.exp (-β * t)) t := by
  rw [show transientSteeringAngle δ_inf β = _ from funext (transientSteeringAngle_def δ_inf β)]
  have h1 : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) t := by
    simpa using (hasDerivAt_id t).const_mul (-β)
  convert ((h1.exp.const_sub (1 : ℝ)).const_mul δ_inf) using 1
  ring

/-- The transient steering angle is continuous on `ℝ`. -/
theorem continuous_transientSteeringAngle (δ_inf β : ℝ) :
    Continuous (transientSteeringAngle δ_inf β) := by
  rw [show transientSteeringAngle δ_inf β = _ from funext (transientSteeringAngle_def δ_inf β)]
  exact continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)))

/-- Transient rear-wheel speed trajectory `v(t) = r ω cos(δ_∞ (1 - exp (-β t)))`. -/
noncomputable def transientRearSpeed (r ω δ_inf β t : ℝ) : ℝ :=
  r * ω * Real.cos (transientSteeringAngle δ_inf β t)

theorem transientRearSpeed_def (r ω δ_inf β t : ℝ) :
    transientRearSpeed r ω δ_inf β t =
      r * ω * Real.cos (transientSteeringAngle δ_inf β t) := by rfl

theorem transientRearSpeed_eq_instantaneousRearSpeed (r ω δ_inf β t : ℝ) :
    transientRearSpeed r ω δ_inf β t =
      instantaneousRearSpeed r ω (transientSteeringAngle δ_inf β t) := by rfl

@[simp, grind =]
theorem transientRearSpeed_zero (r ω δ_inf β : ℝ) :
    transientRearSpeed r ω δ_inf β 0 = r * ω := by
  simp [transientRearSpeed_def]

/-- The transient rear-wheel speed is continuous on `ℝ`. -/
theorem continuous_transientRearSpeed (r ω δ_inf β : ℝ) :
    Continuous (transientRearSpeed r ω δ_inf β) := by
  rw [show transientRearSpeed r ω δ_inf β = _ from funext (transientRearSpeed_def r ω δ_inf β)]
  exact continuous_const.mul (Real.continuous_cos.comp (continuous_transientSteeringAngle δ_inf β))

/-- Time derivative `v̇(t) = -r ω sin(δ(t)) δ_∞ β exp (-β t)` of the transient rear-wheel speed. -/
theorem hasDerivAt_transientRearSpeed (r ω δ_inf β t : ℝ) :
    HasDerivAt (transientRearSpeed r ω δ_inf β)
      (r * ω * (-Real.sin (transientSteeringAngle δ_inf β t) *
        (δ_inf * β * Real.exp (-β * t)))) t := by
  rw [show transientRearSpeed r ω δ_inf β = _ from funext (transientRearSpeed_def r ω δ_inf β)]
  exact ((hasDerivAt_transientSteeringAngle δ_inf β t).cos).const_mul (r * ω)

/-- For `β > 0`, `transientSteeringAngle δ_inf β t → δ_inf` as `t → ∞`. -/
theorem tendsto_transientSteeringAngle_atTop (δ_inf : ℝ) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (transientSteeringAngle δ_inf β) Filter.atTop (nhds δ_inf) := by
  rw [show transientSteeringAngle δ_inf β = _ from funext (transientSteeringAngle_def δ_inf β)]
  have h_lin : Filter.Tendsto (fun t : ℝ ↦ -β * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) Filter.tendsto_id
  have h_exp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h_lin
  simpa using (tendsto_const_nhds (x := δ_inf)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp)

/-- For `β > 0`, `transientRearSpeed r ω δ_inf β t → r ω cos δ_inf` as `t → ∞`. -/
theorem tendsto_transientRearSpeed_atTop (r ω δ_inf : ℝ) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (transientRearSpeed r ω δ_inf β) Filter.atTop
      (nhds (r * ω * Real.cos δ_inf)) := by
  rw [show transientRearSpeed r ω δ_inf β = _ from funext (transientRearSpeed_def r ω δ_inf β)]
  exact tendsto_const_nhds.mul
    ((Real.continuous_cos.tendsto δ_inf).comp (tendsto_transientSteeringAngle_atTop δ_inf hβ))

/-- For `β > 0`, `r > 0`, and `cos δ_∞ = √(r² - L²) / r`, `v(t) → v_∞` as `t → ∞`. -/
theorem tendsto_transientRearSpeed_steadyState (ω : ℝ) {r L δ_inf β : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (hδ : Real.cos δ_inf = steadyStateCosSteering r L) :
    Filter.Tendsto (transientRearSpeed r ω δ_inf β) Filter.atTop
      (nhds (steadyStateRearSpeed ω r L)) := by
  rw [← mul_cos_eq_steadyStateRearSpeed hr.ne' hδ]
  exact tendsto_transientRearSpeed_atTop r ω δ_inf hβ

/-! ### 4. Orientation Differential and Integral Equations -/

/-- Cancellation of `cos δ(t)` in the bicycle orientation rate: when `cos δ(t) ≠ 0`,
`(v(t) / L) tan δ(t) = (r ω / L) sin δ(t)`. -/
theorem transientRearSpeed_div_mul_tan_eq (r ω L δ_inf β t : ℝ)
    (hcos : Real.cos (transientSteeringAngle δ_inf β t) ≠ 0) :
    (transientRearSpeed r ω δ_inf β t / L) * Real.tan (transientSteeringAngle δ_inf β t) =
      (r * ω / L) * Real.sin (transientSteeringAngle δ_inf β t) := by
  rw [transientRearSpeed_def, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

/-- Integrated orientation trajectory `θ(t) = (r ω / L) ∫₀ᵗ sin(δ_∞ (1 - exp (-β s))) ds`. -/
noncomputable def transientHeading (r ω L δ_inf β t : ℝ) : ℝ :=
  (r * ω / L) * ∫ s in (0 : ℝ)..t, Real.sin (transientSteeringAngle δ_inf β s)

theorem transientHeading_def (r ω L δ_inf β t : ℝ) :
    transientHeading r ω L δ_inf β t =
      (r * ω / L) * ∫ s in (0 : ℝ)..t, Real.sin (transientSteeringAngle δ_inf β s) := by rfl

@[simp, grind =]
theorem transientHeading_zero (r ω L δ_inf β : ℝ) : transientHeading r ω L δ_inf β 0 = 0 := by
  simp [transientHeading_def]

/-- By the fundamental theorem of calculus, `θ̇(t) = (r ω / L) sin δ(t)`. -/
theorem hasDerivAt_transientHeading (r ω L δ_inf β t : ℝ) :
    HasDerivAt (transientHeading r ω L δ_inf β)
      ((r * ω / L) * Real.sin (transientSteeringAngle δ_inf β t)) t := by
  rw [show transientHeading r ω L δ_inf β = _ from funext (transientHeading_def r ω L δ_inf β)]
  have h_cont : Continuous (fun s : ℝ ↦ Real.sin (transientSteeringAngle δ_inf β s)) :=
    Real.continuous_sin.comp (continuous_transientSteeringAngle δ_inf β)
  exact (intervalIntegral.integral_hasDerivAt_right (h_cont.intervalIntegrable 0 t)
    (h_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
    h_cont.continuousAt).const_mul (r * ω / L)

/-- The orientation trajectory `transientHeading` is continuous on `ℝ`. -/
theorem continuous_transientHeading (r ω L δ_inf β : ℝ) :
    Continuous (transientHeading r ω L δ_inf β) :=
  Differentiable.continuous fun t ↦
    (hasDerivAt_transientHeading r ω L δ_inf β t).differentiableAt

/-- Whenever `cos δ(t) ≠ 0`, `transientHeading` solves `θ̇(t) = (v(t) / L) tan δ(t)`. -/
theorem hasDerivAt_transientHeading_eq_tan (r ω L δ_inf β t : ℝ)
    (hcos : Real.cos (transientSteeringAngle δ_inf β t) ≠ 0) :
    HasDerivAt (transientHeading r ω L δ_inf β)
      ((transientRearSpeed r ω δ_inf β t / L) * Real.tan (transientSteeringAngle δ_inf β t)) t := by
  rw [transientRearSpeed_div_mul_tan_eq r ω L δ_inf β t hcos]
  exact hasDerivAt_transientHeading r ω L δ_inf β t

/-- Asymptotic heading-rate convergence: for `0 < L ≤ r`, `r > 0`, and `β > 0`, the derivative
`θ̇(t) = (r ω / L) sin(δ(t))` of `transientHeading` with `δ_∞ = steadyStateSteeringAngle r L`
converges to `(r ω / L) (L / r) = ω` as `t → ∞`. -/
theorem tendsto_deriv_transientHeading_atTop (ω : ℝ) {r L β : ℝ}
    (hL : 0 < L) (hLr : L ≤ r) (hr : 0 < r) (hβ : 0 < β) :
    Filter.Tendsto (deriv (transientHeading r ω L (steadyStateSteeringAngle r L) β))
      Filter.atTop (nhds ω) := by
  have hderiv : deriv (transientHeading r ω L (steadyStateSteeringAngle r L) β) =
      fun t ↦ (r * ω / L) * Real.sin (transientSteeringAngle (steadyStateSteeringAngle r L) β t) :=
    funext fun t ↦ (hasDerivAt_transientHeading r ω L (steadyStateSteeringAngle r L) β t).deriv
  rw [hderiv]
  have h_lim := (tendsto_const_nhds (x := r * ω / L)).mul ((Real.continuous_sin.tendsto _).comp
    (tendsto_transientSteeringAngle_atTop (steadyStateSteeringAngle r L) hβ))
  have h_val : (r * ω / L) * Real.sin (steadyStateSteeringAngle r L) = ω := by
    rw [sin_steadyStateSteeringAngle hL.le hLr hr]
    field_simp [hL.ne', hr.ne']
  rwa [h_val] at h_lim

/-- Scalar rear-wheel acceleration `a(t) = v̇(t)` along the transient turn trajectory. -/
noncomputable def transientRearAcceleration (r ω δ_inf β t : ℝ) : ℝ :=
  r * ω * (-Real.sin (transientSteeringAngle δ_inf β t) * (δ_inf * β * Real.exp (-β * t)))

theorem transientRearAcceleration_def (r ω δ_inf β t : ℝ) :
    transientRearAcceleration r ω δ_inf β t =
      r * ω * (-Real.sin (transientSteeringAngle δ_inf β t) *
        (δ_inf * β * Real.exp (-β * t))) := by rfl

@[simp, grind =]
theorem transientRearAcceleration_zero (r ω δ_inf β : ℝ) :
    transientRearAcceleration r ω δ_inf β 0 = 0 := by
  simp [transientRearAcceleration_def]

/-- Longitudinal rear-wheel trajectory `x(t) = ∫₀ᵗ v(s) cos θ(s) ds`. -/
noncomputable def transientRearX (r ω L δ_inf β t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    transientRearSpeed r ω δ_inf β s * Real.cos (transientHeading r ω L δ_inf β s)

theorem transientRearX_def (r ω L δ_inf β t : ℝ) :
    transientRearX r ω L δ_inf β t =
      ∫ s in (0 : ℝ)..t,
        transientRearSpeed r ω δ_inf β s * Real.cos (transientHeading r ω L δ_inf β s) := by rfl

@[simp, grind =]
theorem transientRearX_zero (r ω L δ_inf β : ℝ) : transientRearX r ω L δ_inf β 0 = 0 := by
  simp [transientRearX_def]

/-- Time derivative of `transientRearX`: `ẋ(t) = v(t) cos θ(t)`. -/
theorem hasDerivAt_transientRearX (r ω L δ_inf β t : ℝ) :
    HasDerivAt (transientRearX r ω L δ_inf β)
      (transientRearSpeed r ω δ_inf β t * Real.cos (transientHeading r ω L δ_inf β t)) t := by
  rw [show transientRearX r ω L δ_inf β = _ from funext (transientRearX_def r ω L δ_inf β)]
  have h_cont : Continuous (fun s : ℝ ↦
      transientRearSpeed r ω δ_inf β s * Real.cos (transientHeading r ω L δ_inf β s)) :=
    (continuous_transientRearSpeed r ω δ_inf β).mul
      (Real.continuous_cos.comp (continuous_transientHeading r ω L δ_inf β))
  exact intervalIntegral.integral_hasDerivAt_right (h_cont.intervalIntegrable 0 t)
    (h_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) h_cont.continuousAt

/-- Lateral rear-wheel trajectory `y(t) = ∫₀ᵗ v(s) sin θ(s) ds`. -/
noncomputable def transientRearY (r ω L δ_inf β t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    transientRearSpeed r ω δ_inf β s * Real.sin (transientHeading r ω L δ_inf β s)

theorem transientRearY_def (r ω L δ_inf β t : ℝ) :
    transientRearY r ω L δ_inf β t =
      ∫ s in (0 : ℝ)..t,
        transientRearSpeed r ω δ_inf β s * Real.sin (transientHeading r ω L δ_inf β s) := by rfl

@[simp, grind =]
theorem transientRearY_zero (r ω L δ_inf β : ℝ) : transientRearY r ω L δ_inf β 0 = 0 := by
  simp [transientRearY_def]

/-- Time derivative of `transientRearY`: `ẏ(t) = v(t) sin θ(t)`. -/
theorem hasDerivAt_transientRearY (r ω L δ_inf β t : ℝ) :
    HasDerivAt (transientRearY r ω L δ_inf β)
      (transientRearSpeed r ω δ_inf β t * Real.sin (transientHeading r ω L δ_inf β t)) t := by
  rw [show transientRearY r ω L δ_inf β = _ from funext (transientRearY_def r ω L δ_inf β)]
  have h_cont : Continuous (fun s : ℝ ↦
      transientRearSpeed r ω δ_inf β s * Real.sin (transientHeading r ω L δ_inf β s)) :=
    (continuous_transientRearSpeed r ω δ_inf β).mul
      (Real.continuous_sin.comp (continuous_transientHeading r ω L δ_inf β))
  exact intervalIntegral.integral_hasDerivAt_right (h_cont.intervalIntegrable 0 t)
    (h_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) h_cont.continuousAt

/-- Whenever `cos δ(t) ≠ 0`, the transient Ackermann turning state satisfies all four kinematic
bicycle model differential equations `IsBicycleTrajectory` at time `t`. -/
theorem isBicycleTrajectory_transient (r ω L δ_inf β t : ℝ)
    (hcos : Real.cos (transientSteeringAngle δ_inf β t) ≠ 0) :
    IsBicycleTrajectory L
      (transientRearX r ω L δ_inf β) (transientRearY r ω L δ_inf β)
      (transientHeading r ω L δ_inf β) (transientRearSpeed r ω δ_inf β)
      (transientSteeringAngle δ_inf β) (transientRearAcceleration r ω δ_inf β) t :=
  ⟨hasDerivAt_transientRearX r ω L δ_inf β t, hasDerivAt_transientRearY r ω L δ_inf β t,
    hasDerivAt_transientHeading_eq_tan r ω L δ_inf β t hcos,
    hasDerivAt_transientRearSpeed r ω δ_inf β t⟩

/-- For `0 < L < r`, `β ≥ 0`, and `t ≥ 0`, the transient Ackermann turning trajectory with
`δ_∞ = steadyStateSteeringAngle r L` automatically satisfies `IsBicycleTrajectory`. -/
theorem isBicycleTrajectory_transient_steadyState (ω : ℝ) {r L β t : ℝ}
    (hL : 0 < L) (hLr : L < r) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    IsBicycleTrajectory L
      (transientRearX r ω L (steadyStateSteeringAngle r L) β)
      (transientRearY r ω L (steadyStateSteeringAngle r L) β)
      (transientHeading r ω L (steadyStateSteeringAngle r L) β)
      (transientRearSpeed r ω (steadyStateSteeringAngle r L) β)
      (transientSteeringAngle (steadyStateSteeringAngle r L) β)
      (transientRearAcceleration r ω (steadyStateSteeringAngle r L) β) t :=
  isBicycleTrajectory_transient r ω L (steadyStateSteeringAngle r L) β t
    (cos_transientSteeringAngle_pos hL.le hLr hβ ht).ne'

/-! ### 5. Decay Constant Scaling Law -/

/-- Steering transition decay constant `β = k (ω r / L)`. -/
noncomputable def steeringDecayConstant (k ω r L : ℝ) : ℝ :=
  k * (ω * r / L)

theorem steeringDecayConstant_def (k ω r L : ℝ) :
    steeringDecayConstant k ω r L = k * (ω * r / L) := by rfl

/-- Empirically calibrated steering decay constant `β = (2 / 5) (ω r / L)` at `k = 0.4`. -/
noncomputable def calibratedSteeringDecayConstant (ω r L : ℝ) : ℝ :=
  steeringDecayConstant (2 / 5) ω r L

theorem calibratedSteeringDecayConstant_def (ω r L : ℝ) :
    calibratedSteeringDecayConstant ω r L = steeringDecayConstant (2 / 5) ω r L := by rfl

/-- For `k, ω, r, L > 0`, `steeringDecayConstant k ω r L > 0`. -/
theorem steeringDecayConstant_pos {k ω r L : ℝ} (hk : 0 < k) (hω : 0 < ω) (hr : 0 < r)
    (hL : 0 < L) : 0 < steeringDecayConstant k ω r L :=
  mul_pos hk (div_pos (mul_pos hω hr) hL)

/-- For `ω, r, L > 0`, `calibratedSteeringDecayConstant ω r L > 0`. -/
theorem calibratedSteeringDecayConstant_pos {ω r L : ℝ} (hω : 0 < ω) (hr : 0 < r) (hL : 0 < L) :
    0 < calibratedSteeringDecayConstant ω r L :=
  steeringDecayConstant_pos (by norm_num) hω hr hL

/-- For `k, r, L > 0`, `steeringDecayConstant` increases strictly with angular speed `ω`. -/
theorem steeringDecayConstant_strictMono_omega {k r L ω₁ ω₂ : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hL : 0 < L) (hω : ω₁ < ω₂) :
    steeringDecayConstant k ω₁ r L < steeringDecayConstant k ω₂ r L := by
  rw [steeringDecayConstant_def, steeringDecayConstant_def]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hω hr) hL) hk

/-- For `k, ω, L > 0`, `steeringDecayConstant` increases strictly with front turning radius `r`. -/
theorem steeringDecayConstant_strictMono_radius {k ω L r₁ r₂ : ℝ} (hk : 0 < k) (hω : 0 < ω)
    (hL : 0 < L) (hr : r₁ < r₂) :
    steeringDecayConstant k ω r₁ L < steeringDecayConstant k ω r₂ L := by
  rw [steeringDecayConstant_def, steeringDecayConstant_def]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr hω) hL) hk

/-- For `k, ω, r > 0`, `steeringDecayConstant` decreases strictly with wheelbase `L > 0`. -/
theorem steeringDecayConstant_strictAnti_wheelbase {k ω r L₁ L₂ : ℝ} (hk : 0 < k) (hω : 0 < ω)
    (hr : 0 < r) (hL₁ : 0 < L₁) (hL : L₁ < L₂) :
    steeringDecayConstant k ω r L₂ < steeringDecayConstant k ω r L₁ := by
  rw [steeringDecayConstant_def, steeringDecayConstant_def]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left (mul_pos hω hr) hL₁ hL) hk

/-! ### 6. Rear-Wheel Coordinates from Front-Wheel Coordinates -/

/-- Rear-wheel longitudinal coordinate `R_x(t) = F_x(t) - L cos θ(t)`. -/
noncomputable def rearWheelCoordX (Fx θ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  Fx t - L * Real.cos (θ t)

theorem rearWheelCoordX_def (Fx θ : ℝ → ℝ) (L t : ℝ) :
    rearWheelCoordX Fx θ L t = Fx t - L * Real.cos (θ t) := by rfl

/-- Rear-wheel lateral coordinate `R_y(t) = F_y(t) - L sin θ(t)`. -/
noncomputable def rearWheelCoordY (Fy θ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  Fy t - L * Real.sin (θ t)

theorem rearWheelCoordY_def (Fy θ : ℝ → ℝ) (L t : ℝ) :
    rearWheelCoordY Fy θ L t = Fy t - L * Real.sin (θ t) := by rfl

/-- Rigid-axle coordinate distance identity `(F_x - R_x)² + (F_y - R_y)² = L²`. -/
theorem sub_rearWheelCoordX_sq_add_sub_rearWheelCoordY_sq (Fx Fy θ : ℝ → ℝ) (L t : ℝ) :
    (Fx t - rearWheelCoordX Fx θ L t) ^ 2 + (Fy t - rearWheelCoordY Fy θ L t) ^ 2 = L ^ 2 := by
  rw [rearWheelCoordX_def, rearWheelCoordY_def]
  have h1 : (Fx t - (Fx t - L * Real.cos (θ t))) ^ 2 +
      (Fy t - (Fy t - L * Real.sin (θ t))) ^ 2 =
      L ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one]

/-- Rear-wheel position in `EuclideanSpace ℝ (Fin 2)` obtained by displacing the front-wheel
position `F(t)` by `-planarVec (L cos θ(t)) (L sin θ(t))`. -/
noncomputable def rearWheelPosition (F : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  F t - planarVec (L * Real.cos (θ t)) (L * Real.sin (θ t))

theorem rearWheelPosition_def (F : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L t : ℝ) :
    rearWheelPosition F θ L t =
      F t - planarVec (L * Real.cos (θ t)) (L * Real.sin (θ t)) := by rfl

@[simp, grind =]
theorem rearWheelPosition_apply_zero (F : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L t : ℝ) :
    (rearWheelPosition F θ L t).ofLp 0 = rearWheelCoordX (fun s ↦ (F s).ofLp 0) θ L t := by
  rw [rearWheelPosition_def, rearWheelCoordX_def]
  simp

@[simp, grind =]
theorem rearWheelPosition_apply_one (F : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L t : ℝ) :
    (rearWheelPosition F θ L t).ofLp 1 = rearWheelCoordY (fun s ↦ (F s).ofLp 1) θ L t := by
  rw [rearWheelPosition_def, rearWheelCoordY_def]
  simp

/-- For `L ≥ 0`, the Euclidean distance between front and rear wheels equals `L`. -/
theorem dist_rearWheelPosition (F : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (t : ℝ) :
    dist (F t) (rearWheelPosition F θ L t) = L := by
  rw [dist_eq_norm, rearWheelPosition_def, sub_sub_cancel, norm_planarVec]
  have h1 : (L * Real.cos (θ t)) ^ 2 + (L * Real.sin (θ t)) ^ 2 =
      L ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hL]

/-- Front-wheel longitudinal coordinate `F_x(t) = R_x(t) + L cos θ(t)`. -/
noncomputable def frontWheelCoordX (Rx θ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  Rx t + L * Real.cos (θ t)

/-- Definitional expansion of `frontWheelCoordX`. -/
theorem frontWheelCoordX_def (Rx θ : ℝ → ℝ) (L t : ℝ) :
    frontWheelCoordX Rx θ L t = Rx t + L * Real.cos (θ t) := by rfl

/-- Front-wheel lateral coordinate `F_y(t) = R_y(t) + L sin θ(t)`. -/
noncomputable def frontWheelCoordY (Ry θ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  Ry t + L * Real.sin (θ t)

/-- Definitional expansion of `frontWheelCoordY`. -/
theorem frontWheelCoordY_def (Ry θ : ℝ → ℝ) (L t : ℝ) :
    frontWheelCoordY Ry θ L t = Ry t + L * Real.sin (θ t) := by rfl

/-- Front-wheel position in `EuclideanSpace ℝ (Fin 2)` obtained by displacing the rear-wheel
position `R(t)` by `planarVec (L cos θ(t)) (L sin θ(t))`. -/
noncomputable def frontWheelPosition (R : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  R t + planarVec (L * Real.cos (θ t)) (L * Real.sin (θ t))

/-- Definitional expansion of `frontWheelPosition`. -/
theorem frontWheelPosition_def (R : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L t : ℝ) :
    frontWheelPosition R θ L t =
      R t + planarVec (L * Real.cos (θ t)) (L * Real.sin (θ t)) := by rfl

/-- Longitudinal coordinate of `frontWheelPosition`. -/
@[simp, grind =]
theorem frontWheelPosition_apply_zero (R : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L t : ℝ) :
    (frontWheelPosition R θ L t).ofLp 0 = frontWheelCoordX (fun s ↦ (R s).ofLp 0) θ L t := by
  rw [frontWheelPosition_def, frontWheelCoordX_def]
  simp

/-- Lateral coordinate of `frontWheelPosition`. -/
@[simp, grind =]
theorem frontWheelPosition_apply_one (R : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L t : ℝ) :
    (frontWheelPosition R θ L t).ofLp 1 = frontWheelCoordY (fun s ↦ (R s).ofLp 1) θ L t := by
  rw [frontWheelPosition_def, frontWheelCoordY_def]
  simp

/-- Applying `rearWheelPosition` after `frontWheelPosition` recovers the rear-wheel position. -/
@[simp, grind =]
theorem rearWheelPosition_frontWheelPosition (R : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ)
    (L t : ℝ) :
    rearWheelPosition (frontWheelPosition R θ L) θ L t = R t := by
  rw [rearWheelPosition_def, frontWheelPosition_def, add_sub_cancel_right]

/-- Applying `frontWheelPosition` after `rearWheelPosition` recovers the front-wheel position. -/
@[simp, grind =]
theorem frontWheelPosition_rearWheelPosition (F : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ)
    (L t : ℝ) :
    frontWheelPosition (rearWheelPosition F θ L) θ L t = F t := by
  rw [frontWheelPosition_def, rearWheelPosition_def, sub_add_cancel]

/-- For `L ≥ 0`, the Euclidean distance between `frontWheelPosition R θ L t` and `R t` equals
`L`. -/
theorem dist_frontWheelPosition (R : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (t : ℝ) :
    dist (frontWheelPosition R θ L t) (R t) = L := by
  rw [dist_eq_norm, frontWheelPosition_def, add_sub_cancel_left, norm_planarVec]
  have h1 : (L * Real.cos (θ t)) ^ 2 + (L * Real.sin (θ t)) ^ 2 =
      L ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hL]

/-! ### 7. Constant Front-Wheel Speed Along the Transient Ackermann Trajectory -/

/-- Front-wheel longitudinal trajectory `F_x(t) = x(t) + L cos θ(t)` along the transient
Ackermann turn. -/
noncomputable def transientFrontX (r ω L δ_inf β t : ℝ) : ℝ :=
  frontWheelCoordX (transientRearX r ω L δ_inf β) (transientHeading r ω L δ_inf β) L t

/-- Definitional expansion of `transientFrontX`. -/
theorem transientFrontX_def (r ω L δ_inf β t : ℝ) :
    transientFrontX r ω L δ_inf β t =
      frontWheelCoordX (transientRearX r ω L δ_inf β) (transientHeading r ω L δ_inf β) L t := by
  rfl

/-- At `t = 0`, `transientFrontX` equals `L`. -/
@[simp, grind =]
theorem transientFrontX_zero (r ω L δ_inf β : ℝ) : transientFrontX r ω L δ_inf β 0 = L := by
  simp [transientFrontX_def, frontWheelCoordX_def]

/-- Front-wheel lateral trajectory `F_y(t) = y(t) + L sin θ(t)` along the transient Ackermann
turn. -/
noncomputable def transientFrontY (r ω L δ_inf β t : ℝ) : ℝ :=
  frontWheelCoordY (transientRearY r ω L δ_inf β) (transientHeading r ω L δ_inf β) L t

/-- Definitional expansion of `transientFrontY`. -/
theorem transientFrontY_def (r ω L δ_inf β t : ℝ) :
    transientFrontY r ω L δ_inf β t =
      frontWheelCoordY (transientRearY r ω L δ_inf β) (transientHeading r ω L δ_inf β) L t := by
  rfl

/-- At `t = 0`, `transientFrontY` equals `0`. -/
@[simp, grind =]
theorem transientFrontY_zero (r ω L δ_inf β : ℝ) : transientFrontY r ω L δ_inf β 0 = 0 := by
  simp [transientFrontY_def, frontWheelCoordY_def]

/-- Time derivative of the transient front-wheel longitudinal coordinate: for `L ≠ 0`,
`Ḟ_x(t) = r ω cos(θ(t) + δ(t))`. -/
theorem hasDerivAt_transientFrontX (r ω L δ_inf β t : ℝ) (hL : L ≠ 0) :
    HasDerivAt (transientFrontX r ω L δ_inf β)
      (r * ω * Real.cos (transientHeading r ω L δ_inf β t +
        transientSteeringAngle δ_inf β t)) t := by
  have hfun : transientFrontX r ω L δ_inf β = fun s ↦
      transientRearX r ω L δ_inf β s + L * Real.cos (transientHeading r ω L δ_inf β s) :=
    funext fun s ↦ by rw [transientFrontX_def, frontWheelCoordX_def]
  rw [hfun]
  have h1 := hasDerivAt_transientRearX r ω L δ_inf β t
  have h2 := ((hasDerivAt_transientHeading r ω L δ_inf β t).cos).const_mul L
  convert h1.add h2 using 1
  rw [transientRearSpeed_def, Real.cos_add]
  field_simp [hL]
  ring

/-- Time derivative of the transient front-wheel lateral coordinate: for `L ≠ 0`,
`Ḟ_y(t) = r ω sin(θ(t) + δ(t))`. -/
theorem hasDerivAt_transientFrontY (r ω L δ_inf β t : ℝ) (hL : L ≠ 0) :
    HasDerivAt (transientFrontY r ω L δ_inf β)
      (r * ω * Real.sin (transientHeading r ω L δ_inf β t +
        transientSteeringAngle δ_inf β t)) t := by
  have hfun : transientFrontY r ω L δ_inf β = fun s ↦
      transientRearY r ω L δ_inf β s + L * Real.sin (transientHeading r ω L δ_inf β s) :=
    funext fun s ↦ by rw [transientFrontY_def, frontWheelCoordY_def]
  rw [hfun]
  have h1 := hasDerivAt_transientRearY r ω L δ_inf β t
  have h2 := ((hasDerivAt_transientHeading r ω L δ_inf β t).sin).const_mul L
  convert h1.add h2 using 1
  rw [transientRearSpeed_def, Real.sin_add]
  field_simp [hL]

/-- Exact constant front-wheel speed identity along the transient Ackermann trajectory: for
`L ≠ 0` and every `t ∈ ℝ`, `Ḟ_x(t)² + Ḟ_y(t)² = (r ω)²`. -/
theorem transientFront_speed_sq (r ω L δ_inf β t : ℝ) (hL : L ≠ 0) :
    deriv (transientFrontX r ω L δ_inf β) t ^ 2 +
      deriv (transientFrontY r ω L δ_inf β) t ^ 2 = (r * ω) ^ 2 := by
  rw [(hasDerivAt_transientFrontX r ω L δ_inf β t hL).deriv,
    (hasDerivAt_transientFrontY r ω L δ_inf β t hL).deriv]
  set φ := transientHeading r ω L δ_inf β t + transientSteeringAngle δ_inf β t
  have h1 : (r * ω * Real.cos φ) ^ 2 + (r * ω * Real.sin φ) ^ 2 =
      (r * ω) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one]

/-! ### 8. Intended-Domain Concrete Verification for Benchmark Autonomous Vehicle -/

/-- Intended-domain verification for the benchmark autonomous vehicle parameters (`L = 2`,
`v_max = 4`, `δ_max = π / 6`, `k = 2 / 5`, `r = 4`, `ω = 1`), checking steady-state geometry,
calibrated decay constant `β = 4 / 5`, `IsBicycleTrajectory` for all `t ≥ 0`, and asymptotic
convergence of steering angle `δ(t) → π / 6`, rear-wheel speed `v(t) → v_∞`, and heading rate
`θ̇(t) → 1`. -/
theorem benchmark_vehicle_transient_turn_verification :
    rearTurningRadius 4 2 = 2 * Real.sqrt 3 ∧
      (2 : ℝ) ^ 2 + rearTurningRadius 4 2 ^ 2 = (4 : ℝ) ^ 2 ∧
      steadyStateCosSteering 4 2 = Real.sqrt 3 / 2 ∧
      steadyStateSteeringAngle 4 2 = Real.pi / 6 ∧
      calibratedSteeringDecayConstant 1 4 2 = 4 / 5 ∧
      0 < calibratedSteeringDecayConstant 1 4 2 ∧
      (∀ t : ℝ, 0 ≤ t →
        0 ≤ transientSteeringAngle (Real.pi / 6) (4 / 5) t ∧
          transientSteeringAngle (Real.pi / 6) (4 / 5) t < Real.pi / 6 ∧
          HasDerivAt (transientHeading 4 1 2 (Real.pi / 6) (4 / 5))
            ((transientRearSpeed 4 1 (Real.pi / 6) (4 / 5) t / 2) *
              Real.tan (transientSteeringAngle (Real.pi / 6) (4 / 5) t)) t ∧
          IsBicycleTrajectory 2
            (transientRearX 4 1 2 (Real.pi / 6) (4 / 5))
            (transientRearY 4 1 2 (Real.pi / 6) (4 / 5))
            (transientHeading 4 1 2 (Real.pi / 6) (4 / 5))
            (transientRearSpeed 4 1 (Real.pi / 6) (4 / 5))
            (transientSteeringAngle (Real.pi / 6) (4 / 5))
            (transientRearAcceleration 4 1 (Real.pi / 6) (4 / 5)) t) ∧
      Filter.Tendsto (transientSteeringAngle (Real.pi / 6) (4 / 5))
        Filter.atTop (nhds (Real.pi / 6)) ∧
      Filter.Tendsto (transientRearSpeed 4 1 (Real.pi / 6) (4 / 5))
        Filter.atTop (nhds (steadyStateRearSpeed 1 4 2)) ∧
      Filter.Tendsto (deriv (transientHeading 4 1 2 (Real.pi / 6) (4 / 5)))
        Filter.atTop (nhds 1) := by
  have h_sqrt12 : Real.sqrt ((4 : ℝ) ^ 2 - (2 : ℝ) ^ 2) = 2 * Real.sqrt 3 := by
    have h12 : (4 : ℝ) ^ 2 - (2 : ℝ) ^ 2 = 2 ^ 2 * 3 := by norm_num
    rw [h12, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h_rear : rearTurningRadius 4 2 = 2 * Real.sqrt 3 := by
    rw [rearTurningRadius_def, h_sqrt12]
  have h_cos_ss : steadyStateCosSteering 4 2 = Real.sqrt 3 / 2 := by
    rw [steadyStateCosSteering_def, h_sqrt12]; ring
  have h_ang_ss : steadyStateSteeringAngle 4 2 = Real.pi / 6 := by
    rw [steadyStateSteeringAngle_def, h_cos_ss, ← Real.cos_pi_div_six,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have h_beta : calibratedSteeringDecayConstant 1 4 2 = 4 / 5 := by
    rw [calibratedSteeringDecayConstant_def, steeringDecayConstant_def]; norm_num
  refine ⟨h_rear, sq_add_rearTurningRadius_sq (by norm_num) (by norm_num),
    h_cos_ss, h_ang_ss, h_beta, by rw [h_beta]; norm_num, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hpi6_pos : 0 < Real.pi / 6 := by positivity
    have h_traj := isBicycleTrajectory_transient_steadyState 1 (r := 4) (L := 2) (β := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) ht
    rw [h_ang_ss] at h_traj
    exact ⟨transientSteeringAngle_nonneg hpi6_pos.le (by norm_num) ht,
      transientSteeringAngle_lt hpi6_pos (4 / 5) t, h_traj.hasDerivAt_theta, h_traj⟩
  · exact tendsto_transientSteeringAngle_atTop (Real.pi / 6) (by norm_num)
  · exact tendsto_transientRearSpeed_steadyState 1 (by norm_num) (by norm_num)
      (by rw [h_cos_ss, Real.cos_pi_div_six])
  · rw [← h_ang_ss]
    exact tendsto_deriv_transientHeading_atTop 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

end Papers.arxiv_2508_06404

end
