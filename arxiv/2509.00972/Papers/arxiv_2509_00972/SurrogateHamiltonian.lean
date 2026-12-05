module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Jafarimoghaddam, Manuel Soler, María
   Cerezo-Magaña, "A Surrogate Framework for General Cruise-Phase Optimization of Commercial
   Aircraft", arXiv:2509.00972, https://arxiv.org/abs/2509.00972. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surrogate Cruise-Phase Optimal Control, Pseudo-Hamiltonian, and Zermelo–Obstacle Riccati ODE

This module formalizes the quasi-steady surrogate optimal control formulation for cruise-phase
commercial aircraft trajectories in Mayer form, its Pontryagin pseudo-Hamiltonian via
`Dynamics.pontryaginHamiltonian` and `Dynamics.bolzaCost`, the first-order optimality conditions
for heading angle and airspeed, the Zermelo–obstacle Riccati differential equation for
`q = tan χ`, the compact aerodynamic speed-stationarity equation, boundary-arc switching exit
conditions, and post-processing throttle reconstruction, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_00972.hasDerivAt_zero_on_segment`,
  `Papers.arxiv_2509_00972.quasiSteadySpeedPiecewise`: zero speed derivative on open intervals
  of a piecewise-constant quasi-steady speed profile.
- `Papers.arxiv_2509_00972.statePos`, `Papers.arxiv_2509_00972.surrogateDynamics`,
  `Papers.arxiv_2509_00972.mayerTerminalCost`,
  `Papers.arxiv_2509_00972.bolza_eq_mayer_of_penaltyState`,
  `Papers.arxiv_2509_00972.controlConstraints`, `Papers.arxiv_2509_00972.mixedConstraints`:
  planar projection, four-state Mayer dynamics, Bolza-to-Mayer equivalence via the auxiliary
  penalty state, and box/mixed inequality constraint maps.
- `Papers.arxiv_2509_00972.surrogateHamiltonian`,
  `Papers.arxiv_2509_00972.surrogatePseudoHamiltonian`,
  `Papers.arxiv_2509_00972.surrogateHamiltonian_eq`,
  `Papers.arxiv_2509_00972.surrogatePseudoHamiltonian_eq_of_eta_zero`:
  Pontryagin Hamiltonian and direct-adjoined pseudo-Hamiltonian.
- `Papers.arxiv_2509_00972.hasDerivAt_surrogateHamiltonian_heading`,
  `Papers.arxiv_2509_00972.heading_stationarity_iff_tan_eq`,
  `Papers.arxiv_2509_00972.lambdaZ_const_one`,
  `Papers.arxiv_2509_00972.heading_deriv_from_q_deriv`,
  `Papers.arxiv_2509_00972.zermelo_obstacle_riccati_ode`:
  optimal heading stationarity, constant penalty costate, and Zermelo–obstacle Riccati ODE.
- `Papers.arxiv_2509_00972.hasDerivAt_surrogateHamiltonian_speed`,
  `Papers.arxiv_2509_00972.lambdaM_from_hamiltonian`,
  `Papers.arxiv_2509_00972.speed_stationarity_reduced`,
  `Papers.arxiv_2509_00972.cos_sin_of_tan_pos_cos`,
  `Papers.arxiv_2509_00972.fuelFlow_logDeriv_eq`,
  `Papers.arxiv_2509_00972.speed_stationarity_compact_q`:
  airspeed stationarity, elimination of the mass costate, logarithmic derivative of fuel flow,
  and compact `q`-parameterized optimal speed equation.
- `Papers.arxiv_2509_00972.switchingFunction_zero_at_exit`,
  `Papers.arxiv_2509_00972.throttle_reconstruction`:
  continuity of the switching function at boundary-arc exit times and throttle reconstruction.
-/

public section

namespace Papers.arxiv_2509_00972

open Filter MeasureTheory Set Topology

/-! ### Quasi-steady surrogate dynamics and Mayer form -/

/-- Under a locally constant speed profile on an open interval `(t₀, t₁)`, the speed derivative
vanishes identically on `(t₀, t₁)`. -/
theorem hasDerivAt_zero_on_segment {v : ℝ → ℝ} {t₀ t₁ c : ℝ}
    (hconst : ∀ t ∈ Ioo t₀ t₁, v t = c) :
    ∀ t ∈ Ioo t₀ t₁, HasDerivAt v 0 t := by
  intro t ht
  exact (hasDerivAt_const t c).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hconst)

/-- For a piecewise-constant speed profile `v` taking value `vSeg n` on each half-open partition
segment `[τ n, τ (n + 1))`, the time derivative of `v` vanishes on every open segment
`(τ n, τ (n + 1))`. -/
theorem quasiSteadySpeedPiecewise {N : ℕ} {τ : Fin (N + 1) → ℝ} {vSeg : Fin N → ℝ}
    {v : ℝ → ℝ}
    (hpiece : ∀ (n : Fin N), ∀ t ∈ Ico (τ n.castSucc) (τ n.succ), v t = vSeg n) :
    ∀ (n : Fin N), ∀ t ∈ Ioo (τ n.castSucc) (τ n.succ), HasDerivAt v 0 t :=
  fun n ↦ hasDerivAt_zero_on_segment fun t ht ↦ hpiece n t ⟨ht.1.le, ht.2⟩

/-- Planar position projection `(x, y, m, z) ↦ (x, y)` from the four-dimensional Mayer state. -/
def statePos (X : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![X 0, X 1]

/-- Definitional unfolding of `statePos`. -/
theorem statePos_def :
    statePos = fun X : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 ![X 0, X 1] := by rfl

/-- First (`x`) coordinate of `statePos X`. -/
@[simp]
theorem statePos_apply_zero (X : EuclideanSpace ℝ (Fin 4)) : statePos X 0 = X 0 := by rfl

/-- Second (`y`) coordinate of `statePos X`. -/
@[simp]
theorem statePos_apply_one (X : EuclideanSpace ℝ (Fin 4)) : statePos X 1 = X 1 := by rfl

section SurrogateModel

variable (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (D : ℝ → ℝ → ℝ) (Cs : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Four-state quasi-steady surrogate dynamics vector `F(X, (v, χ)) = (F_x, F_y, F_m, F_z)`. -/
noncomputable def surrogateDynamics (X : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    u.1 * Real.cos u.2 + W (statePos X) 0,
    u.1 * Real.sin u.2 + W (statePos X) 1,
    -D (X 2) u.1 * Cs u.1,
    g (statePos X)]

/-- Definitional unfolding of `surrogateDynamics`. -/
theorem surrogateDynamics_def :
    surrogateDynamics W D Cs g = fun X u ↦
      WithLp.toLp 2 ![
        u.1 * Real.cos u.2 + W (statePos X) 0,
        u.1 * Real.sin u.2 + W (statePos X) 1,
        -D (X 2) u.1 * Cs u.1,
        g (statePos X)] := by rfl

/-- First (`x`-velocity) coordinate of `surrogateDynamics`. -/
@[simp]
theorem surrogateDynamics_apply_zero (X : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    surrogateDynamics W D Cs g X u 0 = u.1 * Real.cos u.2 + W (statePos X) 0 := by rfl

/-- Second (`y`-velocity) coordinate of `surrogateDynamics`. -/
@[simp]
theorem surrogateDynamics_apply_one (X : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    surrogateDynamics W D Cs g X u 1 = u.1 * Real.sin u.2 + W (statePos X) 1 := by rfl

/-- Third (mass-rate / fuel-flow) coordinate of `surrogateDynamics`. -/
@[simp]
theorem surrogateDynamics_apply_two (X : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    surrogateDynamics W D Cs g X u 2 = -D (X 2) u.1 * Cs u.1 := by rfl

/-- Fourth (auxiliary spatial-penalty rate) coordinate of `surrogateDynamics`. -/
@[simp]
theorem surrogateDynamics_apply_three (X : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    surrogateDynamics W D Cs g X u 3 = g (statePos X) := by rfl

end SurrogateModel

/-- Terminal objective functional `Φ(X_f, t_f) = c_t * t_f + c_m * m_f + z_f` in Mayer form. -/
def mayerTerminalCost (ct cm tf : ℝ) (Xf : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ct * tf + cm * Xf 2 + Xf 3

/-- Definitional unfolding of `mayerTerminalCost`. -/
theorem mayerTerminalCost_def (ct cm tf : ℝ) :
    mayerTerminalCost ct cm tf = fun Xf : EuclideanSpace ℝ (Fin 4) ↦
      ct * tf + cm * Xf 2 + Xf 3 := by rfl

/-- Pointwise evaluation of `mayerTerminalCost`. -/
@[simp]
theorem mayerTerminalCost_apply (ct cm tf : ℝ) (Xf : EuclideanSpace ℝ (Fin 4)) :
    mayerTerminalCost ct cm tf Xf = ct * tf + cm * Xf 2 + Xf 3 := by rfl

/-- Equivalence between the Bolza objective with running penalty `g(x, y)` and terminal cost
`c_t * t_f + c_m * m_f` and `mayerTerminalCost`, via the auxiliary accumulated-penalty state
`z(t) = X(t) 3` satisfying `z(0) = 0` and `dz/dt = g(x(t), y(t))`. -/
theorem bolza_eq_mayer_of_penaltyState {U : Type*}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {ct cm tf : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 4)} {u : ℝ → U}
    (hz0 : X 0 3 = 0)
    (hderiv : ∀ t ∈ uIcc 0 tf, HasDerivAt (fun s ↦ X s 3) (g (statePos (X t))) t)
    (hint : IntervalIntegrable (fun t ↦ g (statePos (X t))) volume 0 tf) :
    Dynamics.bolzaCost (fun _ x _ ↦ g (statePos x)) (fun x ↦ ct * tf + cm * x 2) 0 tf X u =
      mayerTerminalCost ct cm tf (X tf) := by
  rw [Dynamics.bolzaCost_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hz0, sub_zero,
    mayerTerminalCost_apply]
  ring

/-- Control-bound inequality vector `(v - v_max, v_min - v, χ - χ_max, χ_min - χ)`. -/
def controlConstraints (vmin vmax χmin χmax : ℝ) (u : ℝ × ℝ) : Fin 4 → ℝ :=
  ![u.1 - vmax, vmin - u.1, u.2 - χmax, χmin - u.2]

/-- Definitional unfolding of `controlConstraints`. -/
theorem controlConstraints_def (vmin vmax χmin χmax : ℝ) :
    controlConstraints vmin vmax χmin χmax =
      fun u : ℝ × ℝ ↦ ![u.1 - vmax, vmin - u.1, u.2 - χmax, χmin - u.2] := by rfl

/-- First (upper speed bound) component of `controlConstraints`. -/
@[simp]
theorem controlConstraints_apply_zero (vmin vmax χmin χmax : ℝ) (u : ℝ × ℝ) :
    controlConstraints vmin vmax χmin χmax u 0 = u.1 - vmax := by rfl

/-- Second (lower speed bound) component of `controlConstraints`. -/
@[simp]
theorem controlConstraints_apply_one (vmin vmax χmin χmax : ℝ) (u : ℝ × ℝ) :
    controlConstraints vmin vmax χmin χmax u 1 = vmin - u.1 := by rfl

/-- Third (upper heading bound) component of `controlConstraints`. -/
@[simp]
theorem controlConstraints_apply_two (vmin vmax χmin χmax : ℝ) (u : ℝ × ℝ) :
    controlConstraints vmin vmax χmin χmax u 2 = u.2 - χmax := by rfl

/-- Fourth (lower heading bound) component of `controlConstraints`. -/
@[simp]
theorem controlConstraints_apply_three (vmin vmax χmin χmax : ℝ) (u : ℝ × ℝ) :
    controlConstraints vmin vmax χmin χmax u 3 = χmin - u.2 := by rfl

/-- Componentwise non-positivity of `controlConstraints` is equivalent to the control box
constraints `v_min ≤ v ≤ v_max` and `χ_min ≤ χ ≤ χ_max`. -/
theorem controlConstraints_nonpos_iff {vmin vmax χmin χmax : ℝ} {u : ℝ × ℝ} :
    (∀ i : Fin 4, controlConstraints vmin vmax χmin χmax u i ≤ 0) ↔
      vmin ≤ u.1 ∧ u.1 ≤ vmax ∧ χmin ≤ u.2 ∧ u.2 ≤ χmax := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := h 1; simp only [controlConstraints_apply_one] at this; linarith
    · have := h 0; simp only [controlConstraints_apply_zero] at this; linarith
    · have := h 3; simp only [controlConstraints_apply_three] at this; linarith
    · have := h 2; simp only [controlConstraints_apply_two] at this; linarith
  · rintro ⟨hv1, hv2, hχ1, hχ2⟩ i
    fin_cases i <;> simp <;> linarith

/-- Mixed state-control throttle inequality vector
`(D(m, v) / T_max(v) - piMax, piMin - D(m, v) / T_max(v))`. -/
noncomputable def mixedConstraints (piMin piMax : ℝ) (D : ℝ → ℝ → ℝ) (Tmax : ℝ → ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![D (X 2) u.1 / Tmax u.1 - piMax, piMin - D (X 2) u.1 / Tmax u.1]

/-- Definitional unfolding of `mixedConstraints`. -/
theorem mixedConstraints_def (piMin piMax : ℝ) (D : ℝ → ℝ → ℝ) (Tmax : ℝ → ℝ) :
    mixedConstraints piMin piMax D Tmax = fun X u ↦
      WithLp.toLp 2 ![D (X 2) u.1 / Tmax u.1 - piMax, piMin - D (X 2) u.1 / Tmax u.1] := by rfl

/-- First (upper throttle bound) component of `mixedConstraints`. -/
@[simp]
theorem mixedConstraints_apply_zero (piMin piMax : ℝ) (D : ℝ → ℝ → ℝ) (Tmax : ℝ → ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    mixedConstraints piMin piMax D Tmax X u 0 = D (X 2) u.1 / Tmax u.1 - piMax := by rfl

/-- Second (lower throttle bound) component of `mixedConstraints`. -/
@[simp]
theorem mixedConstraints_apply_one (piMin piMax : ℝ) (D : ℝ → ℝ → ℝ) (Tmax : ℝ → ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    mixedConstraints piMin piMax D Tmax X u 1 = piMin - D (X 2) u.1 / Tmax u.1 := by rfl

/-- Componentwise non-positivity of `mixedConstraints` is equivalent to the quasi-steady throttle
bounds `piMin ≤ D(m, v) / T_max(v) ≤ piMax`. -/
theorem mixedConstraints_nonpos_iff {piMin piMax : ℝ} {D : ℝ → ℝ → ℝ} {Tmax : ℝ → ℝ}
    {X : EuclideanSpace ℝ (Fin 4)} {u : ℝ × ℝ} :
    (∀ i : Fin 2, mixedConstraints piMin piMax D Tmax X u i ≤ 0) ↔
      piMin ≤ D (X 2) u.1 / Tmax u.1 ∧ D (X 2) u.1 / Tmax u.1 ≤ piMax := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 1; simp only [mixedConstraints_apply_one] at this; linarith
    · have := h 0; simp only [mixedConstraints_apply_zero] at this; linarith
  · rintro ⟨h1, h2⟩ i
    fin_cases i <;> simp <;> linarith

/-! ### Pontryagin Hamiltonian and direct-adjoined pseudo-Hamiltonian -/

section HamiltonianModel

variable (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (D : ℝ → ℝ → ℝ) (Cs : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Normal Pontryagin Hamiltonian for the four-state Mayer surrogate cruise dynamics, defined via
`Dynamics.pontryaginHamiltonian` with zero running Lagrangian. -/
noncomputable def surrogateHamiltonian (X lam : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun _ x u ↦ surrogateDynamics W D Cs g x u) (fun _ _ _ ↦ 0) 0 X lam u

/-- Definitional unfolding of `surrogateHamiltonian`. -/
theorem surrogateHamiltonian_def :
    surrogateHamiltonian W D Cs g = fun X lam u ↦
      Dynamics.pontryaginHamiltonian
        (fun _ x u ↦ surrogateDynamics W D Cs g x u) (fun _ _ _ ↦ 0) 0 X lam u := by rfl

/-- Coordinate expansion of `surrogateHamiltonian` as `λ · F(X, (v, χ))`. -/
@[simp]
theorem surrogateHamiltonian_eq (X lam : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    surrogateHamiltonian W D Cs g X lam u =
      lam 0 * (u.1 * Real.cos u.2 + W (statePos X) 0) +
      lam 1 * (u.1 * Real.sin u.2 + W (statePos X) 1) +
      lam 2 * (-D (X 2) u.1 * Cs u.1) +
      lam 3 * g (statePos X) := by
  rw [surrogateHamiltonian_def]
  dsimp only
  rw [Dynamics.pontryaginHamiltonian_apply, zero_add, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, surrogateDynamics_apply_zero,
    surrogateDynamics_apply_one, surrogateDynamics_apply_two, surrogateDynamics_apply_three]
  ring

/-- Direct-adjoined pseudo-Hamiltonian `⟨λ, F(X, U)⟩ + ⟨η, S(X, U)⟩` adjoining the mixed throttle
inequality constraints with multiplier vector `η`. -/
noncomputable def surrogatePseudoHamiltonian (piMin piMax : ℝ) (Tmax : ℝ → ℝ)
    (X lam : EuclideanSpace ℝ (Fin 4)) (η : EuclideanSpace ℝ (Fin 2)) (u : ℝ × ℝ) : ℝ :=
  surrogateHamiltonian W D Cs g X lam u +
    inner ℝ η (mixedConstraints piMin piMax D Tmax X u)

/-- Definitional unfolding of `surrogatePseudoHamiltonian`. -/
theorem surrogatePseudoHamiltonian_def (piMin piMax : ℝ) (Tmax : ℝ → ℝ) :
    surrogatePseudoHamiltonian W D Cs g piMin piMax Tmax = fun X lam η u ↦
      surrogateHamiltonian W D Cs g X lam u +
        inner ℝ η (mixedConstraints piMin piMax D Tmax X u) := by rfl

/-- Pointwise evaluation of `surrogatePseudoHamiltonian`. -/
@[simp]
theorem surrogatePseudoHamiltonian_apply (piMin piMax : ℝ) (Tmax : ℝ → ℝ)
    (X lam : EuclideanSpace ℝ (Fin 4)) (η : EuclideanSpace ℝ (Fin 2)) (u : ℝ × ℝ) :
    surrogatePseudoHamiltonian W D Cs g piMin piMax Tmax X lam η u =
      surrogateHamiltonian W D Cs g X lam u +
        inner ℝ η (mixedConstraints piMin piMax D Tmax X u) := by rfl

/-- When `η = 0`, the pseudo-Hamiltonian reduces to `surrogateHamiltonian`. -/
theorem surrogatePseudoHamiltonian_eq_of_eta_zero (piMin piMax : ℝ) (Tmax : ℝ → ℝ)
    (X lam : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) :
    surrogatePseudoHamiltonian W D Cs g piMin piMax Tmax X lam 0 u =
      surrogateHamiltonian W D Cs g X lam u := by
  rw [surrogatePseudoHamiltonian_apply, inner_zero_left, add_zero]

/-- Under complementary slackness `⟨η, S(X, U)⟩ = 0`, the pseudo-Hamiltonian coincides with
`surrogateHamiltonian`. -/
theorem surrogatePseudoHamiltonian_eq_of_complementarySlackness
    {W} {D} {Cs} {g} {piMin piMax : ℝ} {Tmax : ℝ → ℝ}
    {X lam : EuclideanSpace ℝ (Fin 4)} {η : EuclideanSpace ℝ (Fin 2)} {u : ℝ × ℝ}
    (hcs : inner ℝ η (mixedConstraints piMin piMax D Tmax X u) = 0) :
    surrogatePseudoHamiltonian W D Cs g piMin piMax Tmax X lam η u =
      surrogateHamiltonian W D Cs g X lam u := by
  rw [surrogatePseudoHamiltonian_apply, hcs, add_zero]

/-! ### Optimal heading angle and Zermelo–obstacle Riccati ODE -/

/-- Derivative of `surrogateHamiltonian` with respect to the heading angle `χ`. -/
theorem hasDerivAt_surrogateHamiltonian_heading
    (X lam : EuclideanSpace ℝ (Fin 4)) (v χ : ℝ) :
    HasDerivAt (fun χ' ↦ surrogateHamiltonian W D Cs g X lam (v, χ'))
      (v * (-lam 0 * Real.sin χ + lam 1 * Real.cos χ)) χ := by
  have h0 := (((Real.hasDerivAt_cos χ).const_mul v).add_const (W (statePos X) 0 : ℝ)).const_mul
    (lam 0 : ℝ)
  have h1 := (((Real.hasDerivAt_sin χ).const_mul v).add_const (W (statePos X) 1 : ℝ)).const_mul
    (lam 1 : ℝ)
  have h2 := hasDerivAt_const χ ((lam 2 : ℝ) * (-D (X 2) v * Cs v))
  have h3 := hasDerivAt_const χ ((lam 3 : ℝ) * g (statePos X))
  have hsum := ((h0.add h1).add h2).add h3
  have hfun : (fun χ' ↦ surrogateHamiltonian W D Cs g X lam (v, χ')) =
      fun χ' ↦ (lam 0 : ℝ) * (v * Real.cos χ' + W (statePos X) 0) +
        (lam 1 : ℝ) * (v * Real.sin χ' + W (statePos X) 1) +
        (lam 2 : ℝ) * (-D (X 2) v * Cs v) + (lam 3 : ℝ) * g (statePos X) := by
    funext χ'; exact surrogateHamiltonian_eq W D Cs g X lam (v, χ')
  rw [hfun]
  convert hsum using 1
  ring

/-- Because the mixed throttle constraints do not depend on `χ`, the heading-angle derivative of
`surrogatePseudoHamiltonian` equals that of `surrogateHamiltonian` for arbitrary `η`. -/
theorem hasDerivAt_surrogatePseudoHamiltonian_heading (piMin piMax : ℝ) (Tmax : ℝ → ℝ)
    (X lam : EuclideanSpace ℝ (Fin 4)) (η : EuclideanSpace ℝ (Fin 2)) (v χ : ℝ) :
    HasDerivAt
      (fun χ' ↦ surrogatePseudoHamiltonian W D Cs g piMin piMax Tmax X lam η (v, χ'))
      (v * (-lam 0 * Real.sin χ + lam 1 * Real.cos χ)) χ := by
  have hfun :
      (fun χ' ↦ surrogatePseudoHamiltonian W D Cs g piMin piMax Tmax X lam η (v, χ')) =
      fun χ' ↦ surrogateHamiltonian W D Cs g X lam (v, χ') +
        inner ℝ η (mixedConstraints piMin piMax D Tmax X (v, χ)) := by
    funext χ'; simp only [surrogatePseudoHamiltonian_apply, mixedConstraints_def]
  rw [hfun]
  exact (hasDerivAt_surrogateHamiltonian_heading W D Cs g X lam v χ).add_const _

/-- Since the auxiliary penalty state `z = X 3` does not enter the surrogate dynamics, the
Hamiltonian has zero derivative with respect to `z`. -/
theorem hasDerivAt_surrogateHamiltonian_penaltyState
    (X lam : EuclideanSpace ℝ (Fin 4)) (u : ℝ × ℝ) (z : ℝ) :
    HasDerivAt
      (fun z' ↦ surrogateHamiltonian W D Cs g (WithLp.toLp 2 ![X 0, X 1, X 2, z']) lam u)
      0 z := by
  have hfun :
      (fun z' ↦ surrogateHamiltonian W D Cs g (WithLp.toLp 2 ![X 0, X 1, X 2, z']) lam u) =
      fun _ ↦ surrogateHamiltonian W D Cs g X lam u := by
    funext z'
    have hpos : statePos (WithLp.toLp 2 ![X 0, X 1, X 2, z']) = statePos X := by
      ext i; fin_cases i <;> rfl
    simp only [surrogateHamiltonian_eq, hpos]; rfl
  rw [hfun]
  exact hasDerivAt_const z _

/-- Derivative of `surrogateHamiltonian` with respect to aircraft speed `v`, given the speed
derivative `Fmv` of the fuel-flow term `F_m(v) = -D(m, v) * C_s(v)`. -/
theorem hasDerivAt_surrogateHamiltonian_speed
    (X lam : EuclideanSpace ℝ (Fin 4)) (v χ Fmv : ℝ)
    (hFm : HasDerivAt (fun v' ↦ -D (X 2) v' * Cs v') Fmv v) :
    HasDerivAt (fun v' ↦ surrogateHamiltonian W D Cs g X lam (v', χ))
      (lam 0 * Real.cos χ + lam 1 * Real.sin χ + lam 2 * Fmv) v := by
  have h0 := (((hasDerivAt_id' v).mul_const (Real.cos χ)).add_const
    (W (statePos X) 0 : ℝ)).const_mul (lam 0 : ℝ)
  have h1 := (((hasDerivAt_id' v).mul_const (Real.sin χ)).add_const
    (W (statePos X) 1 : ℝ)).const_mul (lam 1 : ℝ)
  have h2 := hFm.const_mul (lam 2 : ℝ)
  have h3 := hasDerivAt_const v ((lam 3 : ℝ) * g (statePos X))
  have hsum := ((h0.add h1).add h2).add h3
  have hfun : (fun v' ↦ surrogateHamiltonian W D Cs g X lam (v', χ)) =
      fun v' : ℝ ↦ (lam 0 : ℝ) * (v' * Real.cos χ + W (statePos X) 0) +
        (lam 1 : ℝ) * (v' * Real.sin χ + W (statePos X) 1) +
        (lam 2 : ℝ) * (-D (X 2) v' * Cs v') + (lam 3 : ℝ) * g (statePos X) := by
    funext v'; exact surrogateHamiltonian_eq W D Cs g X lam (v', χ)
  rw [hfun]
  convert hsum using 1
  ring

end HamiltonianModel

/-- First-order heading stationarity `∂H/∂χ = 0` is equivalent to `tan χ = λ_y / λ_x` whenever
`v ≠ 0`, `λ_x ≠ 0`, and `cos χ ≠ 0`. -/
theorem heading_stationarity_iff_tan_eq
    {lam : EuclideanSpace ℝ (Fin 4)} {v χ : ℝ}
    (hv : v ≠ 0) (hlam0 : lam 0 ≠ 0) (hcos : Real.cos χ ≠ 0) :
    v * (-lam 0 * Real.sin χ + lam 1 * Real.cos χ) = 0 ↔ Real.tan χ = lam 1 / lam 0 := by
  rw [mul_eq_zero, or_iff_right hv, Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hlam0]
  constructor <;> intro h <;> linarith

/-- A costate `λ_z` with zero derivative on `[0, t_f]` and terminal transversality condition
`λ_z(t_f) = 1` is identically equal to `1` on `[0, t_f]`. -/
theorem lambdaZ_const_one {lamZ : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (hderiv : ∀ t ∈ Icc 0 tf, HasDerivAt lamZ 0 t)
    (hterm : lamZ tf = 1) :
    ∀ t ∈ Icc 0 tf, lamZ t = 1 := by
  intro t ht
  have hsub : uIcc t tf ⊆ Icc 0 tf := uIcc_subset_Icc ht ⟨htf, le_rfl⟩
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (hsub hs)) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  linarith

/-- Chain-rule identity relating `dχ/dt` to the derivative of `q(t) = tan(χ(t))`:
`(dχ/dt) * (1 + tan²(χ(t))) = dq/dt`. -/
theorem heading_deriv_from_q_deriv {χ : ℝ → ℝ} {t χ' q' : ℝ}
    (hχ : HasDerivAt χ χ' t) (hcos : Real.cos (χ t) ≠ 0)
    (hq : HasDerivAt (fun s ↦ Real.tan (χ s)) q' t) :
    χ' * (1 + Real.tan (χ t) ^ 2) = q' := by
  have hcomp : HasDerivAt (fun s ↦ Real.tan (χ s)) ((1 / Real.cos (χ t) ^ 2) * χ') t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tan hcos).comp t hχ
  have heq : (1 / Real.cos (χ t) ^ 2) * χ' = q' := hcomp.unique hq
  rw [← heq, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  rw [add_comm (Real.cos (χ t) ^ 2), Real.sin_sq_add_cos_sq, mul_one]

/-- Zermelo–obstacle Riccati differential equation for `q(t) = λ_y(t) / λ_x(t)`: given the adjoint
derivatives of `λ_x` and `λ_y` driven by wind Jacobian entries `(Wxx, Wxy, Wyx, Wyy)` and spatial
penalty gradient `(gx, gy)`, `q` satisfies the quadratic Riccati ODE with obstacle forcing. -/
theorem zermelo_obstacle_riccati_ode {lamX lamY : ℝ → ℝ}
    {t Wxx Wxy Wyx Wyy gx gy : ℝ}
    (hlamX : lamX t ≠ 0)
    (hdx : HasDerivAt lamX (-gx - (lamX t * Wxx + lamY t * Wyx)) t)
    (hdy : HasDerivAt lamY (-gy - (lamX t * Wxy + lamY t * Wyy)) t) :
    let q : ℝ → ℝ := fun s ↦ lamY s / lamX s
    HasDerivAt q
      ((-Wxy + (Wxx - Wyy) * q t + Wyx * (q t) ^ 2) + (1 / lamX t) * (q t * gx - gy)) t := by
  dsimp only
  have hdiv := hdy.div hdx hlamX
  convert hdiv using 1
  field_simp [hlamX]
  ring

/-- Rewriting the `λ_x` adjoint derivative in terms of `q = λ_y / λ_x`. -/
theorem lambdaX_deriv_q_form {lamX lamY : ℝ → ℝ} {t Wxx Wyx gx : ℝ}
    (hlamX : lamX t ≠ 0)
    (hdx : HasDerivAt lamX (-gx - (lamX t * Wxx + lamY t * Wyx)) t) :
    HasDerivAt lamX (-gx - lamX t * (Wxx + (lamY t / lamX t) * Wyx)) t := by
  convert hdx using 1
  field_simp [hlamX]

/-! ### Optimal aircraft speed, mass-costate elimination, and compact `q`-form -/

/-- Product-rule formula for the speed derivative of fuel flow `F_m(v) = -D(m, v) * C_s(v)`. -/
theorem hasDerivAt_fuelFlow_speed {D : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ} {m v Dv Csv : ℝ}
    (hD : HasDerivAt (D m) Dv v) (hCs : HasDerivAt Cs Csv v) :
    HasDerivAt (fun v' ↦ -D m v' * Cs v') (-(Csv * D m v + Dv * Cs v)) v := by
  have hmul : HasDerivAt (fun v' ↦ -D m v' * Cs v') (-Dv * Cs v + -D m v * Csv) v :=
    (hD.neg).mul hCs
  convert hmul using 1
  ring

/-- Speed derivative of `surrogateHamiltonian` expressed in terms of the drag derivative `Dv` and
specific fuel consumption derivative `Csv`. -/
theorem hasDerivAt_surrogateHamiltonian_speed_of_drag_sfc
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (D : ℝ → ℝ → ℝ) (Cs : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X lam : EuclideanSpace ℝ (Fin 4)) (v χ Dv Csv : ℝ)
    (hD : HasDerivAt (D (X 2)) Dv v) (hCs : HasDerivAt Cs Csv v) :
    HasDerivAt (fun v' ↦ surrogateHamiltonian W D Cs g X lam (v', χ))
      (lam 0 * Real.cos χ + lam 1 * Real.sin χ + lam 2 * -(Csv * D (X 2) v + Dv * Cs v)) v :=
  hasDerivAt_surrogateHamiltonian_speed W D Cs g X lam v χ _
    (hasDerivAt_fuelFlow_speed hD hCs)

section SpeedOptimality

variable {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {D : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Elimination of the mass costate `λ_m = lam 2` from the constant-Hamiltonian relation
`H = -c_t`, `λ_z = 1`, and optimal heading `λ_y = tan χ * λ_x`. -/
theorem lambdaM_from_hamiltonian
    {X lam : EuclideanSpace ℝ (Fin 4)} {v χ ct : ℝ}
    (hlam3 : lam 3 = 1) (hlam1 : lam 1 = Real.tan χ * lam 0)
    (hH : surrogateHamiltonian W D Cs g X lam (v, χ) = -ct)
    (hFm : -D (X 2) v * Cs v ≠ 0) :
    lam 2 =
      (-ct - g (statePos X) - lam 0 * (v * Real.cos χ + W (statePos X) 0) -
        lam 0 * (v * Real.sin χ + W (statePos X) 1) * Real.tan χ) /
      (-D (X 2) v * Cs v) := by
  rw [surrogateHamiltonian_eq, hlam3, hlam1] at hH
  exact eq_div_of_mul_eq hFm (by linarith)

/-- Reduced speed stationarity equation obtained by substituting the eliminated mass costate
`λ_m` into `∂H/∂v = 0`. -/
theorem speed_stationarity_reduced
    {X lam : EuclideanSpace ℝ (Fin 4)} {v χ ct Fmv : ℝ}
    (hlam3 : lam 3 = 1) (hlam1 : lam 1 = Real.tan χ * lam 0)
    (hH : surrogateHamiltonian W D Cs g X lam (v, χ) = -ct)
    (hFm : -D (X 2) v * Cs v ≠ 0)
    (hstat : lam 0 * Real.cos χ + lam 1 * Real.sin χ + lam 2 * Fmv = 0) :
    lam 0 * Real.cos χ + lam 0 * Real.tan χ * Real.sin χ -
      (ct + g (statePos X) + lam 0 * (v * Real.cos χ + W (statePos X) 0) +
        lam 0 * (v * Real.sin χ + W (statePos X) 1) * Real.tan χ) *
      (Fmv / (-D (X 2) v * Cs v)) = 0 := by
  have hlam2 := lambdaM_from_hamiltonian hlam3 hlam1 hH hFm
  rw [hlam1, hlam2] at hstat
  have halg :
      lam 0 * Real.cos χ + lam 0 * Real.tan χ * Real.sin χ -
        (ct + g (statePos X) + lam 0 * (v * Real.cos χ + W (statePos X) 0) +
          lam 0 * (v * Real.sin χ + W (statePos X) 1) * Real.tan χ) *
        (Fmv / (-D (X 2) v * Cs v)) =
      lam 0 * Real.cos χ + Real.tan χ * lam 0 * Real.sin χ +
        (-ct - g (statePos X) - lam 0 * (v * Real.cos χ + W (statePos X) 0) -
          lam 0 * (v * Real.sin χ + W (statePos X) 1) * Real.tan χ) /
          (-D (X 2) v * Cs v) * Fmv := by
    ring
  rw [halg, hstat]

end SpeedOptimality

/-- Trigonometric identity `cos χ + tan χ * sin χ = 1 / cos χ` for `cos χ ≠ 0`. -/
theorem cos_add_tan_mul_sin {χ : ℝ} (hcos : Real.cos χ ≠ 0) :
    Real.cos χ + Real.tan χ * Real.sin χ = 1 / Real.cos χ := by
  rw [Real.tan_eq_sin_div_cos]
  have hpyth := Real.sin_sq_add_cos_sq χ
  field_simp [hcos]
  linarith

/-- Expressing `cos χ`, `sin χ`, and `1 / cos χ` in terms of `q = tan χ` when `0 < cos χ`. -/
theorem cos_sin_of_tan_pos_cos {χ q : ℝ} (hcos : 0 < Real.cos χ) (hq : q = Real.tan χ) :
    Real.cos χ = 1 / Real.sqrt (1 + q ^ 2) ∧
    Real.sin χ = q / Real.sqrt (1 + q ^ 2) ∧
    1 / Real.cos χ = Real.sqrt (1 + q ^ 2) := by
  have hcos_ne : Real.cos χ ≠ 0 := hcos.ne'
  have hinv_pos : 0 ≤ 1 / Real.cos χ := by positivity
  have hsq : 1 + q ^ 2 = (1 / Real.cos χ) ^ 2 := by
    rw [hq, Real.tan_eq_sin_div_cos]
    have hpyth := Real.sin_sq_add_cos_sq χ
    field_simp [hcos_ne]
    linarith
  have hsqrt : Real.sqrt (1 + q ^ 2) = 1 / Real.cos χ := by
    rw [hsq, Real.sqrt_sq hinv_pos]
  refine ⟨?_, ?_, hsqrt.symm⟩
  · rw [hsqrt, one_div_one_div]
  · rw [hsqrt, hq, Real.tan_eq_sin_div_cos]
    field_simp [hcos_ne]

/-- Rewriting the horizontal velocity components `(F_x, F_y)` of `surrogateDynamics` in terms of
`q = tan χ` when `0 < cos χ`. -/
theorem surrogateDynamics_pos_eq_q_form
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (D : ℝ → ℝ → ℝ) (Cs : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) {v χ q : ℝ}
    (hcos : 0 < Real.cos χ) (hq : q = Real.tan χ) :
    surrogateDynamics W D Cs g X (v, χ) 0 =
      v * (1 / Real.sqrt (1 + q ^ 2)) + W (statePos X) 0 ∧
    surrogateDynamics W D Cs g X (v, χ) 1 =
      v * (q / Real.sqrt (1 + q ^ 2)) + W (statePos X) 1 := by
  obtain ⟨hc, hs, _⟩ := cos_sin_of_tan_pos_cos hcos hq
  simp only [surrogateDynamics_apply_zero, surrogateDynamics_apply_one, hc, hs, and_self]

/-- Logarithmic speed derivative of the aerodynamic fuel-flow rate
`F_m(v) = -(1/2) * ρ * s * v² * C_D(v) * C_s(v)`. -/
theorem fuelFlow_logDeriv_eq {D Fm CD Cs : ℝ → ℝ} {rho s v CD' Cs' : ℝ}
    (hD : ∀ v', D v' = (1 / 2) * rho * s * v' ^ 2 * CD v')
    (hFm : ∀ v', Fm v' = -D v' * Cs v')
    (hrho : rho ≠ 0) (hs : s ≠ 0) (hv : v ≠ 0)
    (hCD0 : CD v ≠ 0) (hCs0 : Cs v ≠ 0)
    (hCD : HasDerivAt CD CD' v) (hCs : HasDerivAt Cs Cs' v) :
    ∃ Fm', HasDerivAt Fm Fm' v ∧ Fm' / Fm v = Cs' / Cs v + 2 / v + CD' / CD v := by
  have hv2 : HasDerivAt (fun v' : ℝ ↦ (1 / 2) * rho * s * v' ^ 2)
      ((1 / 2) * rho * s * (2 * v)) v := by
    simpa using (hasDerivAt_pow 2 v).const_mul ((1 / 2) * rho * s)
  have hD' : HasDerivAt D
      ((1 / 2) * rho * s * (2 * v) * CD v + (1 / 2) * rho * s * v ^ 2 * CD') v := by
    have hEq : D = fun v' ↦ (1 / 2) * rho * s * v' ^ 2 * CD v' := funext hD
    rw [hEq]
    exact hv2.mul hCD
  have hFm' : HasDerivAt Fm
      (-((1 / 2) * rho * s * (2 * v) * CD v + (1 / 2) * rho * s * v ^ 2 * CD') * Cs v +
        -D v * Cs') v := by
    have hEq : Fm = fun v' ↦ -D v' * Cs v' := funext hFm
    rw [hEq]
    exact (hD'.neg).mul hCs
  refine ⟨_, hFm', ?_⟩
  rw [hFm v, hD v]
  field_simp [hrho, hs, hv, hCD0, hCs0]
  ring

/-- Compact `q`-parameterized optimal aircraft speed equation combining
`speed_stationarity_reduced`, `cos_sin_of_tan_pos_cos`, and `fuelFlow_logDeriv_eq` for
aerodynamic drag `D(m, v) = (1/2) * ρ * s * v² * C_D(v)`. -/
theorem speed_stationarity_compact_q
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D : ℝ → ℝ → ℝ} {Cs CD : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {X lam : EuclideanSpace ℝ (Fin 4)}
    {rho s v χ ct q CD' Cs' : ℝ}
    (hD : ∀ v', D (X 2) v' = (1 / 2) * rho * s * v' ^ 2 * CD v')
    (hrho : rho ≠ 0) (hs : s ≠ 0) (hv : v ≠ 0)
    (hCD0 : CD v ≠ 0) (hCs0 : Cs v ≠ 0)
    (hCD : HasDerivAt CD CD' v) (hCs : HasDerivAt Cs Cs' v)
    (hcos : 0 < Real.cos χ) (hq : q = Real.tan χ)
    (hlam3 : lam 3 = 1) (hlam1 : lam 1 = q * lam 0)
    (hH : surrogateHamiltonian W D Cs g X lam (v, χ) = -ct)
    (hstat : HasDerivAt (fun v' ↦ surrogateHamiltonian W D Cs g X lam (v', χ)) 0 v) :
    let Fx := surrogateDynamics W D Cs g X (v, χ) 0
    let Fy := surrogateDynamics W D Cs g X (v, χ) 1
    let Fz := surrogateDynamics W D Cs g X (v, χ) 3
    lam 0 * Real.sqrt (1 + q ^ 2) -
      (ct + Fz + lam 0 * Fx + lam 0 * q * Fy) *
        (Cs' / Cs v + 2 / v + CD' / CD v) = 0 := by
  dsimp only
  obtain ⟨Fm', hFm', hlog⟩ := fuelFlow_logDeriv_eq
    (D := D (X 2)) (Fm := fun v' ↦ -D (X 2) v' * Cs v')
    hD (fun _ ↦ rfl) hrho hs hv hCD0 hCs0 hCD hCs
  have hH' := hasDerivAt_surrogateHamiltonian_speed W D Cs g X lam v χ Fm' hFm'
  have hstat_eq : lam 0 * Real.cos χ + lam 1 * Real.sin χ + lam 2 * Fm' = 0 :=
    hH'.unique hstat
  have hFm_ne : -D (X 2) v * Cs v ≠ 0 := by
    rw [hD v]
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hhalf hrho) hs)
        (pow_ne_zero 2 hv)) hCD0)) hCs0
  have hred := speed_stationarity_reduced hlam3 (by rwa [← hq]) hH hFm_ne hstat_eq
  obtain ⟨_, _, hinv_cos⟩ := cos_sin_of_tan_pos_cos hcos hq
  have htrig : lam 0 * Real.cos χ + lam 0 * Real.tan χ * Real.sin χ =
      lam 0 * Real.sqrt (1 + q ^ 2) := by
    calc lam 0 * Real.cos χ + lam 0 * Real.tan χ * Real.sin χ
        = lam 0 * (Real.cos χ + Real.tan χ * Real.sin χ) := by ring
      _ = lam 0 * (1 / Real.cos χ) := by rw [cos_add_tan_mul_sin hcos.ne']
      _ = lam 0 * Real.sqrt (1 + q ^ 2) := by rw [hinv_cos]
  rw [htrig, hlog, ← hq] at hred
  simp only [surrogateDynamics_apply_zero, surrogateDynamics_apply_one,
    surrogateDynamics_apply_three]
  convert hred using 1
  ring

/-! ### Boundary arcs and throttle reconstruction -/

/-- If a switching function `sw` is continuous at the exit instant `t₂ < t_f` of a boundary arc
and vanishes on the subsequent interior arc `(t₂, t_f)`, then `sw t₂ = 0`. -/
theorem switchingFunction_zero_at_exit {sw : ℝ → ℝ} {t₂ tf : ℝ}
    (hcont : ContinuousAt sw t₂) (hlt : t₂ < tf)
    (hzero : ∀ t ∈ Ioo t₂ tf, sw t = 0) :
    sw t₂ = 0 := by
  have h1 : Tendsto sw (𝓝[>] t₂) (𝓝 (sw t₂)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto sw (𝓝[>] t₂) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt)
      fun t ht ↦ (hzero t ht).symm)
  exact tendsto_nhds_unique h1 h2

/-- Post-processing throttle reconstruction from longitudinal acceleration dynamics
`dv/dt = (pi * T_max - D) / m`: solving for the throttle setting yields
`pi = (m * (dv/dt) + D) / T_max`. -/
theorem throttle_reconstruction {v' pi Tmax D m : ℝ}
    (hode : v' = (pi * Tmax - D) / m) (hm : m ≠ 0) (hT : Tmax ≠ 0) :
    pi = (m * v' + D) / Tmax := by
  have hmul : m * v' = pi * Tmax - D := by
    rw [hode, mul_div_cancel₀ _ hm]
  exact eq_div_of_mul_eq hT (by linarith)

/-- Equivalence between longitudinal speed dynamics `dv/dt = (pi * T_max - D) / m` and the
reconstructed throttle relation `pi = (m * (dv/dt) + D) / T_max` when `m ≠ 0` and `T_max ≠ 0`. -/
theorem throttle_reconstruction_iff {v' pi Tmax D m : ℝ}
    (hm : m ≠ 0) (hT : Tmax ≠ 0) :
    v' = (pi * Tmax - D) / m ↔ pi = (m * v' + D) / Tmax := by
  constructor
  · exact fun h ↦ throttle_reconstruction h hm hT
  · intro h
    have hmul : pi * Tmax = m * v' + D := by
      rw [h, div_mul_cancel₀ _ hT]
    exact eq_div_of_mul_eq hm (by linarith)

end Papers.arxiv_2509_00972
