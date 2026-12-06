module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Harzer, Jochem De Schutter, Moritz
   Diehl, "Integration Error Regularization in Direct Optimal Control using Embedded Runge Kutta
   Methods", arXiv:2503.12621, https://arxiv.org/abs/2503.12621v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.EmbeddedRungeKutta
public import PaperLib.Optimization.NonlinearProgramming.NormRegularization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hang Glider Optimal Control Problem, Radau IIA Discretization, and Simulation Error

Under standard Lean axioms, this module formalizes the hang glider optimal control problem,
its time-scaling transformation to the unit horizon `[0, 1]`, the 3-stage order-5 Radau IIA
Runge–Kutta tableau and its `c₀ = 0` embedded extensions, the `N = 30` weighted `ℓ₂` integration
error regularization penalty, the posterior simulation error metric, and a non-degenerate
4-dimensional dynamical witness from Sections 4–5 of Harzer, De Schutter, and Diehl
(`arXiv:2503.12621`).

## Main declarations

- **State space, initial condition, weights, and objective**: `GliderState`, `gliderPx`,
  `gliderPy`, `gliderVx`, `gliderVy`, `mkGliderState`, `gliderInitialState`,
  `gliderTerminalWeights`, `gliderStateWeights`, `gliderTerminalCost`,
  `gliderTerminalCost_nonneg`, `gliderTerminalCost_eq_zero_iff`, `gliderObjective`,
  `gliderControlAdmissible`.
- **Continuous OCP and exact time-scaling equivalence**: `GliderContinuousFeasible`,
  `gliderScaledDynamics`, `gliderContinuousFeasible_iff_scaled_unit_horizon`,
  `GliderContinuousOptimal`, `gliderContinuousOptimal_iff_scaled_unit_horizon`,
  `butcherTableau_timeScaled_isStageSolution_iff`, `butcherTableau_timeScaled_stageOut_eq`,
  `embeddedButcherTableau_timeScaled_errorEstimate_eq`, `GliderMultipleShootingFeasible`,
  `gliderMultipleShootingFeasible_iff_scaled_unit_horizon`.
- **Three-stage order-5 Radau IIA tableau and embedded extension**: `radau2A3Tableau`,
  `radau2A3Tableau_isNodeConsistent`, `radau2A3Tableau_isStifflyAccurate`,
  `radau2A3Tableau_hasQuadratureOrder`, `radau2A3Tableau_hasStageOrder`,
  `radau2A3Tableau_isOrderThree`, `existsUnique_radau2A3_extended_weights`,
  `radau2A3Tableau_fsal_stage_reuse`, `not_radau2A3_extended_hasQuadratureOrderUpTo_four`.
- **Regularization penalty, posterior simulation error, and non-degenerate witness**:
  `gliderHorizonSteps`, `gliderRegPenalty`, `gliderRegPenalty_eq_sum_sq`,
  `gliderRegPenalty_nonneg`, `gliderRegPenalty_antitone_emax`,
  `glider_regularization_tradeoff`, `gliderSimError`, `gliderSimError_nonneg`,
  `gliderSimError_eq_zero_iff`, `gliderSimError_triangle`,
  `exists_glider_nondegenerate_witness`.

## Source correspondence

- `sections/4_example_hangglider.tex`:
  - State, initial state `x̄₀`, terminal weights `Ω̃`, and terminal cost `E(x(t_f))`:
    `GliderState`, `mkGliderState`, `gliderInitialState`, `gliderTerminalWeights`,
    `gliderTerminalCost`.
  - Continuous-time hang glider OCP, objective, and free-end-time scaling `f̃(x, u, t_f) = t_f
    f(x, u)`:
    `gliderObjective`, `gliderControlAdmissible`, `GliderContinuousFeasible`,
    `gliderScaledDynamics`, `gliderContinuousFeasible_iff_scaled_unit_horizon`,
    `butcherTableau_timeScaled_isStageSolution_iff`, `butcherTableau_timeScaled_stageOut_eq`,
    `embeddedButcherTableau_timeScaled_errorEstimate_eq`.
  - 3-stage order-5 Radau IIA scheme and `c₀ = 0` embedded extension with FSAL stage reuse:
    `radau2A3Tableau`, `radau2A3Tableau_isNodeConsistent`, `radau2A3Tableau_isStifflyAccurate`,
    `radau2A3Tableau_hasQuadratureOrder`, `radau2A3Tableau_isOrderThree`,
    `existsUnique_radau2A3_extended_weights`, `radau2A3Tableau_fsal_stage_reuse`.
  - `N = 30`, `p = 2`, `q = 2` regularization penalty, posterior simulation error `E_sim`, and
    optimality-vs-accuracy trade-offs: `gliderHorizonSteps`, `gliderStateWeights`,
    `gliderRegPenalty`, `gliderRegPenalty_eq_sum_sq`, `gliderRegPenalty_antitone_emax`,
    `glider_regularization_tradeoff`, `gliderSimError`, `gliderSimError_nonneg`,
    `gliderSimError_eq_zero_iff`, `gliderSimError_triangle`,
    `exists_glider_nondegenerate_witness`.
- `sections/5_conclusions.tex`:
  - Trade-off between optimality and integration accuracy across regularization parameters and
    comparison of embedded Heun–Euler with Radau IIA: `glider_regularization_tradeoff`,
    `exists_glider_nondegenerate_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2503_12621

/-! ### 1. Hang Glider State Space, Initial Condition, Weights, and Objective -/

section StateAndObjective

/-- Four-dimensional hang glider state space `(p_x, p_y, v_x, v_y)ᵀ ∈ ℝ⁴` equipped with the
standard Euclidean norm. -/
abbrev GliderState : Type := EuclideanSpace ℝ (Fin 4)

/-- Horizontal position coordinate `p_x` (in meters) of a hang glider state. -/
@[expose] def gliderPx (x : GliderState) : ℝ := x 0
/-- Definitional unfolding of `gliderPx`. -/
lemma gliderPx_def (x : GliderState) : gliderPx x = x 0 := rfl
/-- Evaluation of `gliderPx` as coordinate `0`. -/
@[simp, grind =] lemma gliderPx_apply (x : GliderState) : gliderPx x = x 0 := rfl

/-- Vertical position coordinate `p_y` (in meters) of a hang glider state. -/
@[expose] def gliderPy (x : GliderState) : ℝ := x 1
/-- Definitional unfolding of `gliderPy`. -/
lemma gliderPy_def (x : GliderState) : gliderPy x = x 1 := rfl
/-- Evaluation of `gliderPy` as coordinate `1`. -/
@[simp, grind =] lemma gliderPy_apply (x : GliderState) : gliderPy x = x 1 := rfl

/-- Horizontal velocity coordinate `v_x` (in meters per second) of a hang glider state. -/
@[expose] def gliderVx (x : GliderState) : ℝ := x 2
/-- Definitional unfolding of `gliderVx`. -/
lemma gliderVx_def (x : GliderState) : gliderVx x = x 2 := rfl
/-- Evaluation of `gliderVx` as coordinate `2`. -/
@[simp, grind =] lemma gliderVx_apply (x : GliderState) : gliderVx x = x 2 := rfl

/-- Vertical velocity coordinate `v_y` (in meters per second) of a hang glider state. -/
@[expose] def gliderVy (x : GliderState) : ℝ := x 3
/-- Definitional unfolding of `gliderVy`. -/
lemma gliderVy_def (x : GliderState) : gliderVy x = x 3 := rfl
/-- Evaluation of `gliderVy` as coordinate `3`. -/
@[simp, grind =] lemma gliderVy_apply (x : GliderState) : gliderVy x = x 3 := rfl

/-- Construct a `GliderState` from `(p_x, p_y, v_x, v_y)`. -/
@[expose] def mkGliderState (px py vx vy : ℝ) : GliderState := WithLp.toLp 2 ![px, py, vx, vy]
/-- Definitional unfolding of `mkGliderState`. -/
lemma mkGliderState_def (px py vx vy : ℝ) :
    mkGliderState px py vx vy = WithLp.toLp 2 ![px, py, vx, vy] := rfl
/-- Zeroth coordinate (`p_x`) of `mkGliderState px py vx vy`. -/
@[simp, grind =] lemma mkGliderState_zero (px py vx vy : ℝ) :
    mkGliderState px py vx vy 0 = px := rfl
/-- First coordinate (`p_y`) of `mkGliderState px py vx vy`. -/
@[simp, grind =] lemma mkGliderState_one (px py vx vy : ℝ) :
    mkGliderState px py vx vy 1 = py := rfl
/-- Second coordinate (`v_x`) of `mkGliderState px py vx vy`. -/
@[simp, grind =] lemma mkGliderState_two (px py vx vy : ℝ) :
    mkGliderState px py vx vy 2 = vx := rfl
/-- Third coordinate (`v_y`) of `mkGliderState px py vx vy`. -/
@[simp, grind =] lemma mkGliderState_three (px py vx vy : ℝ) :
    mkGliderState px py vx vy 3 = vy := rfl
/-- Horizontal position accessor on `mkGliderState`. -/
@[simp, grind =] lemma gliderPx_mkGliderState (px py vx vy : ℝ) :
    gliderPx (mkGliderState px py vx vy) = px := rfl
/-- Vertical position accessor on `mkGliderState`. -/
@[simp, grind =] lemma gliderPy_mkGliderState (px py vx vy : ℝ) :
    gliderPy (mkGliderState px py vx vy) = py := rfl
/-- Horizontal velocity accessor on `mkGliderState`. -/
@[simp, grind =] lemma gliderVx_mkGliderState (px py vx vy : ℝ) :
    gliderVx (mkGliderState px py vx vy) = vx := rfl
/-- Vertical velocity accessor on `mkGliderState`. -/
@[simp, grind =] lemma gliderVy_mkGliderState (px py vx vy : ℝ) :
    gliderVy (mkGliderState px py vx vy) = vy := rfl

/-- Eta reconstruction of a `GliderState` from its four physical coordinates. -/
theorem gliderState_eta (x : GliderState) :
    mkGliderState (gliderPx x) (gliderPy x) (gliderVx x) (gliderVy x) = x := by
  ext i; fin_cases i <;> rfl

/-- Componentwise equality criterion for `GliderState`. -/
theorem gliderState_ext {x y : GliderState}
    (hpx : gliderPx x = gliderPx y) (hpy : gliderPy x = gliderPy y)
    (hvx : gliderVx x = gliderVx y) (hvy : gliderVy x = gliderVy y) : x = y := by
  ext i; fin_cases i <;> assumption

/-- Coordinatewise addition on `mkGliderState`. -/
lemma mkGliderState_add (px₁ py₁ vx₁ vy₁ px₂ py₂ vx₂ vy₂ : ℝ) :
    mkGliderState px₁ py₁ vx₁ vy₁ + mkGliderState px₂ py₂ vx₂ vy₂ =
      mkGliderState (px₁ + px₂) (py₁ + py₂) (vx₁ + vx₂) (vy₁ + vy₂) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication on `mkGliderState`. -/
lemma mkGliderState_smul (c px py vx vy : ℝ) :
    c • mkGliderState px py vx vy = mkGliderState (c * px) (c * py) (c * vx) (c * vy) := by
  ext i; fin_cases i <;> rfl

/-- Fixed initial state `x̄₀ = [0 m, 1000 m, 13.277 m/s, -1.2875 m/s]ᵀ` of the hang glider. -/
@[expose] noncomputable def gliderInitialState : GliderState :=
  mkGliderState 0 1000 (13277 / 1000) (-103 / 80)
/-- Definitional unfolding of `gliderInitialState`. -/
lemma gliderInitialState_def :
    gliderInitialState = mkGliderState 0 1000 (13277 / 1000) (-103 / 80) := rfl
/-- Initial horizontal position `p_x(0) = 0`. -/
@[grind =] lemma gliderPx_gliderInitialState : gliderPx gliderInitialState = 0 := rfl
/-- Initial vertical position `p_y(0) = 1000`. -/
@[grind =] lemma gliderPy_gliderInitialState : gliderPy gliderInitialState = 1000 := rfl
/-- Initial horizontal velocity `v_x(0) = 13.277`. -/
@[grind =] lemma gliderVx_gliderInitialState :
    gliderVx gliderInitialState = 13277 / 1000 := rfl
/-- Initial vertical velocity `v_y(0) = -1.2875`. -/
@[grind =] lemma gliderVy_gliderInitialState : gliderVy gliderInitialState = -103 / 80 := rfl

/-- Diagonal entries `(100 m, 10 m/s, 5 m/s)` of the terminal normalization matrix `Ω̃`. -/
@[expose] def gliderTerminalWeights : Fin 3 → ℝ := ![100, 10, 5]
/-- Definitional unfolding of `gliderTerminalWeights`. -/
lemma gliderTerminalWeights_def : gliderTerminalWeights = ![100, 10, 5] := rfl
/-- Zeroth terminal weight `Ω̃_{0,0} = 100`. -/
@[simp, grind =] lemma gliderTerminalWeights_zero : gliderTerminalWeights 0 = 100 := rfl
/-- First terminal weight `Ω̃_{1,1} = 10`. -/
@[simp, grind =] lemma gliderTerminalWeights_one : gliderTerminalWeights 1 = 10 := rfl
/-- Second terminal weight `Ω̃_{2,2} = 5`. -/
@[simp, grind =] lemma gliderTerminalWeights_two : gliderTerminalWeights 2 = 5 := rfl
/-- Every diagonal entry of `gliderTerminalWeights` is strictly positive. -/
theorem gliderTerminalWeights_pos (i : Fin 3) : 0 < gliderTerminalWeights i := by
  fin_cases i <;> norm_num

/-- State normalization weight vector `ω = [1000 m, 100 m, 10 m/s, 5 m/s]ᵀ`. -/
@[expose] def gliderStateWeights : Fin 4 → ℝ := ![1000, 100, 10, 5]
/-- Definitional unfolding of `gliderStateWeights`. -/
lemma gliderStateWeights_def : gliderStateWeights = ![1000, 100, 10, 5] := rfl
/-- Zeroth state weight `ω₀ = 1000`. -/
@[simp, grind =] lemma gliderStateWeights_zero : gliderStateWeights 0 = 1000 := rfl
/-- First state weight `ω₁ = 100`. -/
@[simp, grind =] lemma gliderStateWeights_one : gliderStateWeights 1 = 100 := rfl
/-- Second state weight `ω₂ = 10`. -/
@[simp, grind =] lemma gliderStateWeights_two : gliderStateWeights 2 = 10 := rfl
/-- Third state weight `ω₃ = 5`. -/
@[simp, grind =] lemma gliderStateWeights_three : gliderStateWeights 3 = 5 := rfl
/-- Every coordinate of `gliderStateWeights` is strictly positive. -/
theorem gliderStateWeights_pos (i : Fin 4) : 0 < gliderStateWeights i := by
  fin_cases i <;> norm_num

/-- Quadratic terminal penalty `E(x)` penalizing deviations of `(p_y, v_x, v_y)` from the target
terminal values `(900 m, v̄_{x,0}, v̄_{y,0})` normalized by `10⁻² Ω̃`. -/
@[expose] noncomputable def gliderTerminalCost (x : GliderState) : ℝ :=
  ((gliderPy x - 900) / (100 * (1 / 100))) ^ 2 +
    ((gliderVx x - gliderVx gliderInitialState) / (10 * (1 / 100))) ^ 2 +
    ((gliderVy x - gliderVy gliderInitialState) / (5 * (1 / 100))) ^ 2

/-- Definitional unfolding of `gliderTerminalCost`. -/
lemma gliderTerminalCost_def (x : GliderState) :
    gliderTerminalCost x =
      ((gliderPy x - 900) / (100 * (1 / 100))) ^ 2 +
        ((gliderVx x - gliderVx gliderInitialState) / (10 * (1 / 100))) ^ 2 +
        ((gliderVy x - gliderVy gliderInitialState) / (5 * (1 / 100))) ^ 2 := rfl

/-- Evaluation formula for `gliderTerminalCost`. -/
@[simp, grind =] lemma gliderTerminalCost_apply (x : GliderState) :
    gliderTerminalCost x =
      ((gliderPy x - 900) / (100 * (1 / 100))) ^ 2 +
        ((gliderVx x - gliderVx gliderInitialState) / (10 * (1 / 100))) ^ 2 +
        ((gliderVy x - gliderVy gliderInitialState) / (5 * (1 / 100))) ^ 2 := rfl

/-- Representation of `gliderTerminalCost x` as the squared Euclidean norm of the normalized
3-component terminal residual vector. -/
theorem gliderTerminalCost_eq_norm_sq (x : GliderState) :
    gliderTerminalCost x =
      ‖WithLp.toLp 2
        ![(gliderPy x - 900) / (gliderTerminalWeights 0 * (1 / 100)),
          (gliderVx x - gliderVx gliderInitialState) / (gliderTerminalWeights 1 * (1 / 100)),
          (gliderVy x - gliderVy gliderInitialState) /
            (gliderTerminalWeights 2 * (1 / 100))]‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [gliderTerminalCost_apply, Real.norm_eq_abs, sq_abs, gliderTerminalWeights_zero,
    gliderTerminalWeights_one, gliderTerminalWeights_two]
  rfl

/-- The hang glider terminal cost is everywhere nonnegative. -/
theorem gliderTerminalCost_nonneg (x : GliderState) : 0 ≤ gliderTerminalCost x := by
  rw [gliderTerminalCost_apply]
  positivity

/-- The hang glider terminal cost vanishes if and only if the target altitude `p_y = 900` and
target velocities `v_x = v̄_{x,0}` and `v_y = v̄_{y,0}` hold. -/
theorem gliderTerminalCost_eq_zero_iff (x : GliderState) :
    gliderTerminalCost x = 0 ↔
      gliderPy x = 900 ∧
        gliderVx x = gliderVx gliderInitialState ∧
        gliderVy x = gliderVy gliderInitialState := by
  rw [gliderTerminalCost_apply]
  have h0 : 0 ≤ ((gliderPy x - 900) / (100 * (1 / 100))) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ((gliderVx x - gliderVx gliderInitialState) / (10 * (1 / 100))) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((gliderVy x - gliderVy gliderInitialState) / (5 * (1 / 100))) ^ 2 := sq_nonneg _
  constructor
  · intro hsum
    have hs0 : ((gliderPy x - 900) / (100 * (1 / 100))) ^ 2 = 0 := by linarith
    have hs1 : ((gliderVx x - gliderVx gliderInitialState) / (10 * (1 / 100))) ^ 2 = 0 := by
      linarith
    have hs2 : ((gliderVy x - gliderVy gliderInitialState) / (5 * (1 / 100))) ^ 2 = 0 := by
      linarith
    have hd0 : (gliderPy x - 900) / (100 * (1 / 100)) = 0 := sq_eq_zero_iff.mp hs0
    have hd1 : (gliderVx x - gliderVx gliderInitialState) / (10 * (1 / 100)) = 0 :=
      sq_eq_zero_iff.mp hs1
    have hd2 : (gliderVy x - gliderVy gliderInitialState) / (5 * (1 / 100)) = 0 :=
      sq_eq_zero_iff.mp hs2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (100 * (1 / 100)) * hd0
    · linear_combination (10 * (1 / 100)) * hd1
    · linear_combination (5 * (1 / 100)) * hd2
  · rintro ⟨hpy, hvx, hvy⟩
    rw [hpy, hvx, hvy]
    norm_num

/-- Endpoint objective `J(x) = -(1 / 1000) p_x + E(x)` of the hang glider optimal control
problem. -/
@[expose] noncomputable def gliderObjective (x : GliderState) : ℝ :=
  -(1 / 1000 : ℝ) * gliderPx x + gliderTerminalCost x

/-- Definitional unfolding of `gliderObjective`. -/
lemma gliderObjective_def (x : GliderState) :
    gliderObjective x = -(1 / 1000 : ℝ) * gliderPx x + gliderTerminalCost x := rfl

/-- Evaluation formula for `gliderObjective`. -/
@[simp, grind =] lemma gliderObjective_apply (x : GliderState) :
    gliderObjective x = -(1 / 1000 : ℝ) * gliderPx x + gliderTerminalCost x := rfl

/-- Pointwise control admissibility constraint `0 ≤ u ≤ 1.5` for the lift coefficient `C_L`. -/
@[expose] def gliderControlAdmissible (u : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 3 / 2

/-- Definitional unfolding of `gliderControlAdmissible`. -/
lemma gliderControlAdmissible_def (u : ℝ) :
    gliderControlAdmissible u = (0 ≤ u ∧ u ≤ 3 / 2) := rfl

/-- Characterization of `gliderControlAdmissible`. -/
@[simp, grind =] lemma gliderControlAdmissible_iff {u : ℝ} :
    gliderControlAdmissible u ↔ 0 ≤ u ∧ u ≤ 3 / 2 := Iff.rfl

end StateAndObjective

/-! ### 2. Continuous Free-End-Time Hang Glider OCP and Time-Scaling Equivalence -/

section TimeScaling

/-- Feasibility of a trajectory `(tf, x, u)` for the continuous-time free-end-time hang glider
optimal control problem driven by state dynamics `f`. -/
@[expose] def GliderContinuousFeasible (f : GliderState → ℝ → GliderState) (tf : ℝ)
    (x : ℝ → GliderState) (u : ℝ → ℝ) : Prop :=
  0 < tf ∧ x 0 = gliderInitialState ∧
    (∀ t ∈ Set.Icc 0 tf, HasDerivAt x (f (x t) (u t)) t) ∧
    (∀ t ∈ Set.Icc 0 tf, gliderControlAdmissible (u t))

/-- Definitional unfolding of `GliderContinuousFeasible`. -/
lemma gliderContinuousFeasible_def (f : GliderState → ℝ → GliderState) (tf : ℝ)
    (x : ℝ → GliderState) (u : ℝ → ℝ) :
    GliderContinuousFeasible f tf x u =
      (0 < tf ∧ x 0 = gliderInitialState ∧
        (∀ t ∈ Set.Icc 0 tf, HasDerivAt x (f (x t) (u t)) t) ∧
        (∀ t ∈ Set.Icc 0 tf, gliderControlAdmissible (u t))) := rfl

/-- Characterization of `GliderContinuousFeasible`. -/
@[simp, grind =] lemma gliderContinuousFeasible_iff {f : GliderState → ℝ → GliderState} {tf : ℝ}
    {x : ℝ → GliderState} {u : ℝ → ℝ} :
    GliderContinuousFeasible f tf x u ↔
      0 < tf ∧ x 0 = gliderInitialState ∧
        (∀ t ∈ Set.Icc 0 tf, HasDerivAt x (f (x t) (u t)) t) ∧
        (∀ t ∈ Set.Icc 0 tf, gliderControlAdmissible (u t)) := Iff.rfl

/-- Time-scaled state dynamics `f̃(x, u, t_f) = t_f • f(x, u)` on the normalized numerical
timescale `τ ∈ [0, 1]`. -/
@[expose] def gliderScaledDynamics (f : GliderState → ℝ → GliderState) (tf : ℝ)
    (x : GliderState) (u : ℝ) : GliderState :=
  tf • f x u

/-- Definitional unfolding of `gliderScaledDynamics`. -/
lemma gliderScaledDynamics_def (f : GliderState → ℝ → GliderState) (tf : ℝ)
    (x : GliderState) (u : ℝ) :
    gliderScaledDynamics f tf x u = tf • f x u := rfl

/-- Evaluation formula for `gliderScaledDynamics`. -/
@[simp, grind =] lemma gliderScaledDynamics_apply (f : GliderState → ℝ → GliderState) (tf : ℝ)
    (x : GliderState) (u : ℝ) :
    gliderScaledDynamics f tf x u = tf • f x u := rfl

/-- Exact continuous time-scaling equivalence: for `0 < tf`, `(tf, x, u)` is feasible for the
physical-time hang glider OCP on `[0, tf]` if and only if `τ ↦ x (tf * τ)` and `τ ↦ u (tf * τ)`
satisfy the initial condition, scaled ODE `dx̃/dτ = tf • f(x̃, ũ)`, and control bounds on
`τ ∈ [0, 1]`. -/
theorem gliderContinuousFeasible_iff_scaled_unit_horizon
    (f : GliderState → ℝ → GliderState) {tf : ℝ} (htf : 0 < tf)
    (x : ℝ → GliderState) (u : ℝ → ℝ) :
    GliderContinuousFeasible f tf x u ↔
      (fun τ ↦ x (tf * τ)) 0 = gliderInitialState ∧
        (∀ τ ∈ Set.Icc 0 1,
          HasDerivAt (fun s ↦ x (tf * s))
            (gliderScaledDynamics f tf (x (tf * τ)) (u (tf * τ))) τ) ∧
        (∀ τ ∈ Set.Icc 0 1, gliderControlAdmissible (u (tf * τ))) := by
  rw [gliderContinuousFeasible_iff]
  constructor
  · rintro ⟨_, hx0, hderiv, hadm⟩
    refine ⟨by simpa using hx0, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · have ht_mem : tf * τ ∈ Set.Icc 0 tf :=
        ⟨mul_nonneg htf.le hτ.1, mul_le_of_le_one_right htf.le hτ.2⟩
      have hlin : HasDerivAt (fun s : ℝ ↦ tf * s) tf τ := by
        simpa using (hasDerivAt_id τ).const_mul tf
      exact (hderiv (tf * τ) ht_mem).scomp τ hlin
    · exact hadm (tf * τ) ⟨mul_nonneg htf.le hτ.1, mul_le_of_le_one_right htf.le hτ.2⟩
  · rintro ⟨hx0, hderiv, hadm⟩
    refine ⟨htf, by simpa using hx0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hτ_mem : t / tf ∈ Set.Icc 0 1 :=
        ⟨div_nonneg ht.1 htf.le, (div_le_one htf).mpr ht.2⟩
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / tf) tf⁻¹ t := by
        simpa [div_eq_inv_mul] using (hasDerivAt_id t).const_mul tf⁻¹
      have hcomp := (hderiv (t / tf) hτ_mem).scomp t hdiv
      have hfn : ∀ s : ℝ, ((fun u ↦ x (tf * u)) ∘ fun u ↦ u / tf) s = x s := fun s ↦
        congrArg x (mul_div_cancel₀ s htf.ne')
      refine (hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (hfn s).symm)).congr_deriv ?_
      rw [mul_div_cancel₀ t htf.ne', gliderScaledDynamics_apply, smul_smul,
        inv_mul_cancel₀ htf.ne', one_smul]
    · have hτ_mem : t / tf ∈ Set.Icc 0 1 :=
        ⟨div_nonneg ht.1 htf.le, (div_le_one htf).mpr ht.2⟩
      simpa [mul_div_cancel₀ t htf.ne'] using hadm (t / tf) hτ_mem

/-- Terminal state agreement between physical time `tf` and normalized time `τ = 1`. -/
theorem gliderScaled_terminal_state_eq (tf : ℝ) (x : ℝ → GliderState) :
    x (tf * 1) = x tf := by
  rw [mul_one]

/-- Endpoint objective agreement between physical time `tf` and normalized time `τ = 1`. -/
theorem gliderScaled_objective_eq (tf : ℝ) (x : ℝ → GliderState) :
    gliderObjective (x (tf * 1)) = gliderObjective (x tf) := by
  rw [mul_one]

/-- Optimality of `(tfStar, xStar, uStar)` for the continuous-time hang glider OCP with state
dynamics `f`. -/
@[expose] def GliderContinuousOptimal (f : GliderState → ℝ → GliderState) (tfStar : ℝ)
    (xStar : ℝ → GliderState) (uStar : ℝ → ℝ) : Prop :=
  GliderContinuousFeasible f tfStar xStar uStar ∧
    ∀ tf x u, GliderContinuousFeasible f tf x u →
      gliderObjective (xStar tfStar) ≤ gliderObjective (x tf)

/-- Definitional unfolding of `GliderContinuousOptimal`. -/
lemma gliderContinuousOptimal_def (f : GliderState → ℝ → GliderState) (tfStar : ℝ)
    (xStar : ℝ → GliderState) (uStar : ℝ → ℝ) :
    GliderContinuousOptimal f tfStar xStar uStar =
      (GliderContinuousFeasible f tfStar xStar uStar ∧
        ∀ tf x u, GliderContinuousFeasible f tf x u →
          gliderObjective (xStar tfStar) ≤ gliderObjective (x tf)) := rfl

/-- Optimality invariance under free-end-time rescaling to the unit horizon `τ ∈ [0, 1]`. -/
theorem gliderContinuousOptimal_iff_scaled_unit_horizon
    (f : GliderState → ℝ → GliderState) {tfStar : ℝ} (htf : 0 < tfStar)
    (xStar : ℝ → GliderState) (uStar : ℝ → ℝ) :
    GliderContinuousOptimal f tfStar xStar uStar ↔
      ((fun τ ↦ xStar (tfStar * τ)) 0 = gliderInitialState ∧
        (∀ τ ∈ Set.Icc 0 1,
          HasDerivAt (fun s ↦ xStar (tfStar * s))
            (gliderScaledDynamics f tfStar (xStar (tfStar * τ)) (uStar (tfStar * τ))) τ) ∧
        (∀ τ ∈ Set.Icc 0 1, gliderControlAdmissible (uStar (tfStar * τ)))) ∧
      (∀ tf : ℝ, 0 < tf → ∀ (xTil : ℝ → GliderState) (uTil : ℝ → ℝ),
        xTil 0 = gliderInitialState →
        (∀ τ ∈ Set.Icc 0 1,
          HasDerivAt xTil (gliderScaledDynamics f tf (xTil τ) (uTil τ)) τ) →
        (∀ τ ∈ Set.Icc 0 1, gliderControlAdmissible (uTil τ)) →
        gliderObjective (xStar (tfStar * 1)) ≤ gliderObjective (xTil 1)) := by
  rw [gliderContinuousOptimal_def, gliderContinuousFeasible_iff_scaled_unit_horizon f htf, mul_one]
  refine and_congr_right fun _ ↦ ⟨fun hopt tf htf' xTil uTil hx0 hder hadm ↦ ?_,
    fun hopt tf x u hfeas ↦ ?_⟩
  · have hfeas : GliderContinuousFeasible f tf
        (fun t ↦ xTil (t / tf)) (fun t ↦ uTil (t / tf)) := by
      refine (gliderContinuousFeasible_iff_scaled_unit_horizon f htf' _ _).mpr
        ⟨by simpa using hx0, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
      · have hfn : (fun s : ℝ ↦ xTil (tf * s / tf)) = xTil := by
          ext s
          rw [mul_div_cancel_left₀ s htf'.ne']
        rw [hfn, mul_div_cancel_left₀ τ htf'.ne']
        exact hder τ hτ
      · simpa [mul_div_cancel_left₀ τ htf'.ne'] using hadm τ hτ
    simpa [div_self htf'.ne'] using hopt tf _ _ hfeas
  · obtain ⟨hx0, hder, hadm⟩ :=
      (gliderContinuousFeasible_iff_scaled_unit_horizon f hfeas.1 x u).mp hfeas
    simpa using hopt tf hfeas.1 (fun τ ↦ x (tf * τ)) (fun τ ↦ u (tf * τ)) hx0 hder hadm

private lemma stageMap_timeScaled_eq {d : ℕ} (T : ButcherTableau d)
    (f : GliderState → ℝ → GliderState) (N : ℕ) (tf : ℝ) (x_k : GliderState) (u_k : ℝ)
    (Y : Fin d → GliderState) :
    T.stageMap (fun x ↦ f x u_k) (tf / N) x_k Y =
      T.stageMap (fun x ↦ gliderScaledDynamics f tf x u_k) (1 / N) x_k Y := by
  ext i
  simp only [ButcherTableau.stageMap_apply, gliderScaledDynamics_apply]
  have hsum : ∑ j : Fin d, T.matrix i j • (tf • f (Y j) u_k) =
      tf • ∑ j : Fin d, T.matrix i j • f (Y j) u_k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm (T.matrix i j) tf (f (Y j) u_k)
  rw [hsum, smul_smul, one_div_mul_eq_div]

/-- Exact discrete Runge–Kutta stage equivalence under time scaling: for any `d`-stage tableau `T`,
interval count `N`, final time `tf`, and constant interval control `u_k`, a stage tuple `Y`
solves the physical step of size `tf / N` for `f(·, u_k)` if and only if it solves the normalized
step of size `1 / N` for `gliderScaledDynamics f tf · u_k`. -/
theorem butcherTableau_timeScaled_isStageSolution_iff {d : ℕ} (T : ButcherTableau d)
    (f : GliderState → ℝ → GliderState) (N : ℕ) (tf : ℝ) (x_k : GliderState) (u_k : ℝ)
    (Y : Fin d → GliderState) :
    T.IsStageSolution (fun x ↦ f x u_k) (tf / N) x_k Y ↔
      T.IsStageSolution (fun x ↦ gliderScaledDynamics f tf x u_k) (1 / N) x_k Y := by
  rw [ButcherTableau.isStageSolution_iff, ButcherTableau.isStageSolution_iff,
    stageMap_timeScaled_eq]

/-- Exact discrete Runge–Kutta primary readout equivalence under time scaling: for any `d`-stage
tableau `T`, a step of size `tf / N` for `f(·, u_k)` has identical primary stage readout to a
normalized step of size `1 / N` for `gliderScaledDynamics f tf · u_k`. -/
theorem butcherTableau_timeScaled_stageOut_eq {d : ℕ} (T : ButcherTableau d)
    (f : GliderState → ℝ → GliderState) (N : ℕ) (tf : ℝ) (x_k : GliderState) (u_k : ℝ)
    (Y : Fin d → GliderState) :
    T.stageOut (fun x ↦ f x u_k) (tf / N) x_k Y =
      T.stageOut (fun x ↦ gliderScaledDynamics f tf x u_k) (1 / N) x_k Y := by
  simp only [ButcherTableau.stageOut_apply, gliderScaledDynamics_apply]
  have hsum : ∑ i : Fin d, T.weights i • (tf • f (Y i) u_k) =
      tf • ∑ i : Fin d, T.weights i • f (Y i) u_k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm (T.weights i) tf (f (Y i) u_k)
  rw [hsum, smul_smul, one_div_mul_eq_div]

/-- Exact discrete embedded Runge–Kutta error estimate equivalence under time scaling: for any
`d`-stage embedded pair `E`, a step of size `tf / N` for `f(·, u_k)` produces the exact same
local error estimate vector as a normalized step of size `1 / N` for
`gliderScaledDynamics f tf · u_k`. -/
theorem embeddedButcherTableau_timeScaled_errorEstimate_eq {d : ℕ}
    (E : EmbeddedButcherTableau d) (f : GliderState → ℝ → GliderState)
    (N : ℕ) (tf : ℝ) (x_k : GliderState) (u_k : ℝ) (Y : Fin d → GliderState) :
    E.errorEstimate (fun x ↦ f x u_k) (tf / N) x_k Y =
      E.errorEstimate (fun x ↦ gliderScaledDynamics f tf x u_k) (1 / N) x_k Y := by
  rw [EmbeddedButcherTableau.errorEstimate_eq_smul_sum,
    EmbeddedButcherTableau.errorEstimate_eq_smul_sum]
  simp only [gliderScaledDynamics_apply]
  have hsum : ∑ i : Fin d, (E.embeddedWeights i - E.weights i) • (tf • f (Y i) u_k) =
      tf • ∑ i : Fin d, (E.embeddedWeights i - E.weights i) • f (Y i) u_k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      smul_comm (E.embeddedWeights i - E.weights i) tf (f (Y i) u_k)
  rw [hsum, smul_smul, one_div_mul_eq_div]

/-- Direct multiple-shooting feasibility across `N` equidistant intervals with piecewise-constant
controls `u : Fin N → ℝ` and a `d`-stage Runge–Kutta tableau `T`. -/
@[expose] def GliderMultipleShootingFeasible {d : ℕ} (T : ButcherTableau d) (N : ℕ)
    (f : GliderState → ℝ → GliderState) (tf : ℝ) (xNode : Fin (N + 1) → GliderState)
    (u : Fin N → ℝ) (Y : Fin N → Fin d → GliderState) : Prop :=
  0 < tf ∧ xNode 0 = gliderInitialState ∧
    (∀ k : Fin N,
      T.IsStageSolution (fun x ↦ f x (u k)) (tf / N) (xNode k.castSucc) (Y k) ∧
        xNode k.succ = T.stageOut (fun x ↦ f x (u k)) (tf / N) (xNode k.castSucc) (Y k)) ∧
    (∀ k : Fin N, gliderControlAdmissible (u k))

/-- Definitional unfolding of `GliderMultipleShootingFeasible`. -/
lemma gliderMultipleShootingFeasible_def {d : ℕ} (T : ButcherTableau d) (N : ℕ)
    (f : GliderState → ℝ → GliderState) (tf : ℝ) (xNode : Fin (N + 1) → GliderState)
    (u : Fin N → ℝ) (Y : Fin N → Fin d → GliderState) :
    GliderMultipleShootingFeasible T N f tf xNode u Y =
      (0 < tf ∧ xNode 0 = gliderInitialState ∧
        (∀ k : Fin N,
          T.IsStageSolution (fun x ↦ f x (u k)) (tf / N) (xNode k.castSucc) (Y k) ∧
            xNode k.succ = T.stageOut (fun x ↦ f x (u k)) (tf / N) (xNode k.castSucc) (Y k)) ∧
        (∀ k : Fin N, gliderControlAdmissible (u k))) := rfl

/-- Exact equivalence between physical-time multiple-shooting feasibility with step size `tf / N`
and unit-horizon time-scaled multiple-shooting feasibility with step size `1 / N`. -/
theorem gliderMultipleShootingFeasible_iff_scaled_unit_horizon {d : ℕ} (T : ButcherTableau d)
    (N : ℕ) (f : GliderState → ℝ → GliderState) (tf : ℝ)
    (xNode : Fin (N + 1) → GliderState) (u : Fin N → ℝ) (Y : Fin N → Fin d → GliderState) :
    GliderMultipleShootingFeasible T N f tf xNode u Y ↔
      0 < tf ∧ xNode 0 = gliderInitialState ∧
        (∀ k : Fin N,
          T.IsStageSolution (fun x ↦ gliderScaledDynamics f tf x (u k))
            (1 / N) (xNode k.castSucc) (Y k) ∧
          xNode k.succ = T.stageOut (fun x ↦ gliderScaledDynamics f tf x (u k))
            (1 / N) (xNode k.castSucc) (Y k)) ∧
        (∀ k : Fin N, gliderControlAdmissible (u k)) := by
  rw [gliderMultipleShootingFeasible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun k ↦ ?_
  rw [butcherTableau_timeScaled_isStageSolution_iff, butcherTableau_timeScaled_stageOut_eq]

end TimeScaling

/-! ### 3. Three-Stage Order-5 Radau IIA Butcher Tableau and Embedded Extension -/

section RadauIIA

/-- Classical 3-stage, order-5 stiffly accurate Radau IIA Runge–Kutta Butcher tableau with nodes
`[(4 - √6) / 10, (4 + √6) / 10, 1]` and weights `[(16 - √6) / 36, (16 + √6) / 36, 1 / 9]`. -/
@[expose] noncomputable def radau2A3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => (88 - 7 * Real.sqrt 6) / 360
    | 0, 1 => (296 - 169 * Real.sqrt 6) / 1800
    | 0, 2 => (-2 + 3 * Real.sqrt 6) / 225
    | 1, 0 => (296 + 169 * Real.sqrt 6) / 1800
    | 1, 1 => (88 + 7 * Real.sqrt 6) / 360
    | 1, 2 => (-2 - 3 * Real.sqrt 6) / 225
    | 2, 0 => (16 - Real.sqrt 6) / 36
    | 2, 1 => (16 + Real.sqrt 6) / 36
    | _, _ => 1 / 9
  weights := fun i ↦
    match i.1 with
    | 0 => (16 - Real.sqrt 6) / 36
    | 1 => (16 + Real.sqrt 6) / 36
    | _ => 1 / 9
  nodes := fun i ↦
    match i.1 with
    | 0 => (4 - Real.sqrt 6) / 10
    | 1 => (4 + Real.sqrt 6) / 10
    | _ => 1

/-- Definitional unfolding of `radau2A3Tableau`. -/
lemma radau2A3Tableau_def :
    radau2A3Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => (88 - 7 * Real.sqrt 6) / 360
          | 0, 1 => (296 - 169 * Real.sqrt 6) / 1800
          | 0, 2 => (-2 + 3 * Real.sqrt 6) / 225
          | 1, 0 => (296 + 169 * Real.sqrt 6) / 1800
          | 1, 1 => (88 + 7 * Real.sqrt 6) / 360
          | 1, 2 => (-2 - 3 * Real.sqrt 6) / 225
          | 2, 0 => (16 - Real.sqrt 6) / 36
          | 2, 1 => (16 + Real.sqrt 6) / 36
          | _, _ => 1 / 9,
        fun i ↦ match i.1 with
          | 0 => (16 - Real.sqrt 6) / 36
          | 1 => (16 + Real.sqrt 6) / 36
          | _ => 1 / 9,
        fun i ↦ match i.1 with
          | 0 => (4 - Real.sqrt 6) / 10
          | 1 => (4 + Real.sqrt 6) / 10
          | _ => 1⟩ := rfl

/-- Stage node `c₀ = (4 - √6) / 10` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_nodes_zero :
    radau2A3Tableau.nodes 0 = (4 - Real.sqrt 6) / 10 := rfl
/-- Stage node `c₁ = (4 + √6) / 10` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_nodes_one :
    radau2A3Tableau.nodes 1 = (4 + Real.sqrt 6) / 10 := rfl
/-- Stage node `c₂ = 1` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_nodes_two : radau2A3Tableau.nodes 2 = 1 := rfl
/-- Quadrature weight `b₀ = (16 - √6) / 36` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_weights_zero :
    radau2A3Tableau.weights 0 = (16 - Real.sqrt 6) / 36 := rfl
/-- Quadrature weight `b₁ = (16 + √6) / 36` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_weights_one :
    radau2A3Tableau.weights 1 = (16 + Real.sqrt 6) / 36 := rfl
/-- Quadrature weight `b₂ = 1 / 9` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_weights_two : radau2A3Tableau.weights 2 = 1 / 9 := rfl
/-- Matrix entry `a_{0,0} = (88 - 7√6) / 360` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_zero_zero :
    radau2A3Tableau.matrix 0 0 = (88 - 7 * Real.sqrt 6) / 360 := rfl
/-- Matrix entry `a_{0,1} = (296 - 169√6) / 1800` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_zero_one :
    radau2A3Tableau.matrix 0 1 = (296 - 169 * Real.sqrt 6) / 1800 := rfl
/-- Matrix entry `a_{0,2} = (-2 + 3√6) / 225` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_zero_two :
    radau2A3Tableau.matrix 0 2 = (-2 + 3 * Real.sqrt 6) / 225 := rfl
/-- Matrix entry `a_{1,0} = (296 + 169√6) / 1800` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_one_zero :
    radau2A3Tableau.matrix 1 0 = (296 + 169 * Real.sqrt 6) / 1800 := rfl
/-- Matrix entry `a_{1,1} = (88 + 7√6) / 360` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_one_one :
    radau2A3Tableau.matrix 1 1 = (88 + 7 * Real.sqrt 6) / 360 := rfl
/-- Matrix entry `a_{1,2} = (-2 - 3√6) / 225` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_one_two :
    radau2A3Tableau.matrix 1 2 = (-2 - 3 * Real.sqrt 6) / 225 := rfl
/-- Matrix entry `a_{2,0} = (16 - √6) / 36` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_two_zero :
    radau2A3Tableau.matrix 2 0 = (16 - Real.sqrt 6) / 36 := rfl
/-- Matrix entry `a_{2,1} = (16 + √6) / 36` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_two_one :
    radau2A3Tableau.matrix 2 1 = (16 + Real.sqrt 6) / 36 := rfl
/-- Matrix entry `a_{2,2} = 1 / 9` of `radau2A3Tableau`. -/
@[simp, grind =] lemma radau2A3Tableau_matrix_two_two :
    radau2A3Tableau.matrix 2 2 = 1 / 9 := rfl

/-- The 3-stage Radau IIA tableau satisfies stage order `C(3)`. -/
theorem radau2A3Tableau_hasStageOrder : radau2A3Tableau.HasStageOrder 3 := by
  rw [ButcherTableau.hasStageOrder_iff]
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 6 ^ 3 = Real.sqrt 6 * Real.sqrt 6 ^ 2 := by ring
  intro i k hk1 hk3
  interval_cases k
  · fin_cases i
    · simp [Fin.sum_univ_three]; ring_nf
    · simp [Fin.sum_univ_three]; ring_nf
    · simp [Fin.sum_univ_three]; ring_nf
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> ring_nf <;> rw [hsq] <;> ring_nf
  · fin_cases i
    · simp [Fin.sum_univ_three]; ring_nf; rw [hcube, hsq]; ring_nf
    · simp [Fin.sum_univ_three]; ring_nf; rw [hcube, hsq]; ring_nf
    · simp [Fin.sum_univ_three]; ring_nf; rw [hsq]; ring_nf

/-- The 3-stage Radau IIA tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem radau2A3Tableau_isNodeConsistent : radau2A3Tableau.IsNodeConsistent :=
  radau2A3Tableau_hasStageOrder.isNodeConsistent (by omega)

/-- The 3-stage Radau IIA tableau is stiffly accurate (`a_{2,j} = b_j` for all `j`). -/
theorem radau2A3Tableau_isStifflyAccurate : radau2A3Tableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- The 3-stage Radau IIA tableau satisfies quadrature order `B(5)`. -/
theorem radau2A3Tableau_hasQuadratureOrder : radau2A3Tableau.HasQuadratureOrder 5 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hfour : Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 := by ring
  intro k hk1 hk5
  interval_cases k
  · simp [Fin.sum_univ_three]; ring_nf
  · simp [Fin.sum_univ_three]; ring_nf; rw [hsq]; ring_nf
  · simp [Fin.sum_univ_three]; ring_nf; rw [hsq]; ring_nf
  · simp [Fin.sum_univ_three]; ring_nf; rw [hfour, hsq]; ring_nf
  · simp [Fin.sum_univ_three]; ring_nf; rw [hfour, hsq]; ring_nf

/-- The 3-stage Radau IIA tableau satisfies all classical order-3 Butcher conditions. -/
theorem radau2A3Tableau_isOrderThree : radau2A3Tableau.IsOrderThree :=
  ButcherTableau.isOrderThree_of_hasStageOrder_two
    (radau2A3Tableau_hasQuadratureOrder.mono (by omega))
    (radau2A3Tableau_hasStageOrder.mono (by omega))

/-- Pairwise distinctness of the 3-stage Radau IIA stage abscissae `c₀ < c₁ < c₂`. -/
theorem radau2A3Tableau_nodes_injective : Function.Injective radau2A3Tableau.nodes := by
  have hpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 6 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h01 : radau2A3Tableau.nodes 0 < radau2A3Tableau.nodes 1 := by
    simp only [radau2A3Tableau_nodes_zero, radau2A3Tableau_nodes_one]
    linarith
  have h12 : radau2A3Tableau.nodes 1 < radau2A3Tableau.nodes 2 := by
    simp only [radau2A3Tableau_nodes_one, radau2A3Tableau_nodes_two]
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Existence and uniqueness of order-3 embedded weights `b̂` for the 4-stage `c₀ = 0` extension
`radau2A3Tableau.extendWithZeroNode γ₀ bHat` for every free parameter `γ₀ : ℝ`. -/
theorem existsUnique_radau2A3_extended_weights (γ₀ : ℝ) :
    ∃! bHat : Fin 3 → ℝ,
      (radau2A3Tableau.extendWithZeroNode γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo 3 :=
  ButcherTableau.existsUnique_embeddedWeights_hasQuadratureOrderUpTo
    (by omega) radau2A3Tableau_nodes_injective γ₀

/-- First-Same-As-Last (FSAL) inter-step stage reuse for the `c₀ = 0` embedded extension of
`radau2A3Tableau`: when the control is continuous across an interval boundary (`u_curr = u_prev`),
the explicit initial stage `Y_curr 0` and its vector-field evaluation coincide with the final stage
`Y_prev 2` and vector-field evaluation from the preceding interval. -/
theorem radau2A3Tableau_fsal_stage_reuse {γ₀ : ℝ} {bHat : Fin 3 → ℝ}
    {f : GliderState → ℝ → GliderState} {h : ℝ} {x_prev x_curr : GliderState}
    {u_prev u_curr : ℝ} {Y_prev : Fin 3 → GliderState} {Y_curr : Fin 4 → GliderState}
    (hY_prev : radau2A3Tableau.IsStageSolution (fun x ↦ f x u_prev) h x_prev Y_prev)
    (hx_curr : x_curr = radau2A3Tableau.stageOut (fun x ↦ f x u_prev) h x_prev Y_prev)
    (hY_curr : (radau2A3Tableau.extendWithZeroNode γ₀ bHat).toButcherTableau.IsStageSolution
      (fun x ↦ f x u_curr) h x_curr Y_curr)
    (hu : u_curr = u_prev) :
    Y_curr 0 = Y_prev (Fin.last 2) ∧ f (Y_curr 0) u_curr = f (Y_prev (Fin.last 2)) u_prev :=
  ButcherTableau.extendWithZeroNode_fsal_stage_reuse
    radau2A3Tableau_isStifflyAccurate hY_prev hx_curr hY_curr hu

/-- Order-3 barrier for the `c₀ = 0` embedded Radau IIA pair: for any nonzero `γ₀ ≠ 0`, the
embedded quadrature weights cannot achieve quadrature order 4. -/
theorem not_radau2A3_extended_hasQuadratureOrderUpTo_four {γ₀ : ℝ} (hγ : γ₀ ≠ 0)
    (bHat : Fin 3 → ℝ) :
    ¬ (radau2A3Tableau.extendWithZeroNode γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo 4 := by
  have h0 : ∀ i : Fin 3, radau2A3Tableau.nodes i ≠ 0 := by
    have hlt4 : Real.sqrt 6 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    intro i
    fin_cases i
    · change (4 - Real.sqrt 6) / 10 ≠ 0
      linarith
    · change (4 + Real.sqrt 6) / 10 ≠ 0
      linarith
    · change (1 : ℝ) ≠ 0
      norm_num
  have hB4 : radau2A3Tableau.HasQuadratureOrderUpTo 4 :=
    ButcherTableau.hasQuadratureOrderUpTo_iff_hasQuadratureOrder.mpr
      (radau2A3Tableau_hasQuadratureOrder.mono (by omega))
  exact ButcherTableau.not_embedded_hasQuadratureOrderUpTo_succ_of_ne_zero h0 hB4 hγ bHat

end RadauIIA

/-! ### 4. Regularized Discretization, Posterior Simulation Error, and Witness -/

section RegularizationAndSimulationError

/-- Number of equidistant control and shooting intervals `N = 30` in the hang glider
discretization. -/
@[expose] def gliderHorizonSteps : ℕ := 30

/-- Definitional unfolding of `gliderHorizonSteps`. -/
lemma gliderHorizonSteps_def : gliderHorizonSteps = 30 := rfl

/-- Value of `gliderHorizonSteps`. -/
@[simp, grind =] lemma gliderHorizonSteps_eq : gliderHorizonSteps = 30 := rfl

/-- Generalized norm regularization penalty `ϕ(ê; E_max(e_max), 2, 2)` for the `N = 30` hang glider
error estimates `ê : Fin 30 → GliderState` weighted by `e_max * ω`. -/
@[expose] noncomputable def gliderRegPenalty (emax : ℝ) (eHat : Fin 30 → GliderState) : ℝ :=
  Optimization.weightedLpPenalty
    (fun p : Fin 30 × Fin 4 ↦ emax * gliderStateWeights p.2)
    (fun p : Fin 30 × Fin 4 ↦ eHat p.1 p.2) 2 2

/-- Definitional unfolding of `gliderRegPenalty`. -/
lemma gliderRegPenalty_def (emax : ℝ) (eHat : Fin 30 → GliderState) :
    gliderRegPenalty emax eHat =
      Optimization.weightedLpPenalty
        (fun p : Fin 30 × Fin 4 ↦ emax * gliderStateWeights p.2)
        (fun p : Fin 30 × Fin 4 ↦ eHat p.1 p.2) 2 2 := rfl

/-- Closed-form sum-of-squares formula for `gliderRegPenalty emax eHat`. -/
theorem gliderRegPenalty_eq_sum_sq (emax : ℝ) (eHat : Fin 30 → GliderState) :
    gliderRegPenalty emax eHat =
      ∑ k : Fin 30, ∑ i : Fin 4, (eHat k i / (emax * gliderStateWeights i)) ^ 2 := by
  rw [gliderRegPenalty_def, Optimization.weightedLpPenalty_diag_eq _ _ (by norm_num),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

/-- Nonnegativity of `gliderRegPenalty emax eHat`. -/
theorem gliderRegPenalty_nonneg (emax : ℝ) (eHat : Fin 30 → GliderState) :
    0 ≤ gliderRegPenalty emax eHat :=
  Optimization.weightedLpPenalty_nonneg _ _ 2 2

/-- Antitonicity of `gliderRegPenalty` in the tuning threshold `emax`: tightening
`0 < emax₁ ≤ emax₂` increases the regularization penalty. -/
theorem gliderRegPenalty_antitone_emax {emax₁ emax₂ : ℝ} (h₁ : 0 < emax₁) (hle : emax₁ ≤ emax₂)
    (eHat : Fin 30 → GliderState) :
    gliderRegPenalty emax₂ eHat ≤ gliderRegPenalty emax₁ eHat := by
  rw [gliderRegPenalty_def, gliderRegPenalty_def]
  refine Optimization.weightedLpPenalty_antitone_scale (by norm_num) (by norm_num)
    (fun p ↦ mul_pos h₁ (gliderStateWeights_pos p.2))
    (fun p ↦ mul_le_mul_of_nonneg_right hle (gliderStateWeights_pos p.2).le)

private lemma gliderRegPenalty_eq_inv_sq_mul_one {emax : ℝ} (he : emax ≠ 0)
    (eHat : Fin 30 → GliderState) :
    gliderRegPenalty emax eHat = emax⁻¹ ^ 2 * gliderRegPenalty 1 eHat := by
  rw [gliderRegPenalty_eq_sum_sq, gliderRegPenalty_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw : gliderStateWeights i ≠ 0 := (gliderStateWeights_pos i).ne'
  field_simp [he, hw]

/-- Optimality-versus-accuracy trade-off for the regularized hang glider NLP across regularization
thresholds `0 < emax₁ ≤ emax₂`: comparing an unregularized minimizer `w₀`, a tightly regularized
minimizer `w₁` at `emax₁`, and a loosely regularized minimizer `w₂` at `emax₂`, regularization
never improves the nominal objective `J` relative to `w₀` while reducing the penalty relative to
`w₀`, decreasing `emax` monotonically increases the optimal regularized cost, and strict tightening
`emax₁ < emax₂` reduces the normalized error residual while increasing `J`. -/
theorem glider_regularization_tradeoff {W : Type*} {S : Set W} {J : W → ℝ}
    {E : W → Fin 30 → GliderState} {emax₁ emax₂ : ℝ} (h₁ : 0 < emax₁) (hle : emax₁ ≤ emax₂)
    {w₀ w₁ w₂ : W} (hw₀ : w₀ ∈ S) (hmin₀ : IsMinOn J S w₀)
    (hw₁ : w₁ ∈ S) (hmin₁ : IsMinOn (fun w ↦ J w + gliderRegPenalty emax₁ (E w)) S w₁)
    (hw₂ : w₂ ∈ S) (hmin₂ : IsMinOn (fun w ↦ J w + gliderRegPenalty emax₂ (E w)) S w₂) :
    J w₀ ≤ J w₁ ∧ J w₀ ≤ J w₂ ∧
      gliderRegPenalty emax₁ (E w₁) ≤ gliderRegPenalty emax₁ (E w₀) ∧
      gliderRegPenalty emax₂ (E w₂) ≤ gliderRegPenalty emax₂ (E w₀) ∧
      J w₂ + gliderRegPenalty emax₂ (E w₂) ≤ J w₁ + gliderRegPenalty emax₁ (E w₁) ∧
      (emax₁ < emax₂ → gliderRegPenalty 1 (E w₁) ≤ gliderRegPenalty 1 (E w₂) ∧ J w₂ ≤ J w₁) := by
  have htr₁ := Optimization.optimality_tradeoff_add_weightedLpPenalty hw₀ hmin₀ hw₁ hmin₁
  have htr₂ := Optimization.optimality_tradeoff_add_weightedLpPenalty hw₀ hmin₀ hw₂ hmin₂
  have hpen₁ := Optimization.weightedLpPenalty_le_of_isMinOn hw₀ hmin₀ hw₁ hmin₁
  have hpen₂ := Optimization.weightedLpPenalty_le_of_isMinOn hw₀ hmin₀ hw₂ hmin₂
  have hopt₂₁ : J w₂ + gliderRegPenalty emax₂ (E w₂) ≤ J w₁ + gliderRegPenalty emax₂ (E w₁) :=
    hmin₂ hw₁
  have hmono : J w₂ + gliderRegPenalty emax₂ (E w₂) ≤ J w₁ + gliderRegPenalty emax₁ (E w₁) := by
    linarith [hopt₂₁, gliderRegPenalty_antitone_emax h₁ hle (E w₁)]
  refine ⟨htr₁.1, htr₂.1, hpen₁, hpen₂, hmono, fun hlt ↦ ?_⟩
  have h₂ : 0 < emax₂ := lt_of_lt_of_le h₁ hle
  have hopt₁₂ : J w₁ + gliderRegPenalty emax₁ (E w₁) ≤ J w₂ + gliderRegPenalty emax₁ (E w₂) :=
    hmin₁ hw₂
  rw [gliderRegPenalty_eq_inv_sq_mul_one h₁.ne' (E w₁),
    gliderRegPenalty_eq_inv_sq_mul_one h₁.ne' (E w₂)] at hopt₁₂
  rw [gliderRegPenalty_eq_inv_sq_mul_one h₂.ne' (E w₂),
    gliderRegPenalty_eq_inv_sq_mul_one h₂.ne' (E w₁)] at hopt₂₁
  have hinv_lt : emax₂⁻¹ < emax₁⁻¹ := (inv_lt_inv₀ h₂ h₁).mpr hlt
  have hsq_pos : 0 < emax₁⁻¹ ^ 2 - emax₂⁻¹ ^ 2 := by
    have hinv_nonneg : 0 ≤ emax₂⁻¹ := inv_nonneg.mpr h₂.le
    nlinarith
  have hprod : (emax₁⁻¹ ^ 2 - emax₂⁻¹ ^ 2) *
      (gliderRegPenalty 1 (E w₁) - gliderRegPenalty 1 (E w₂)) ≤ 0 := by
    linarith
  have hdiff_nonpos : gliderRegPenalty 1 (E w₁) - gliderRegPenalty 1 (E w₂) ≤ 0 :=
    nonpos_of_mul_nonpos_right hprod hsq_pos
  have hR : gliderRegPenalty 1 (E w₁) ≤ gliderRegPenalty 1 (E w₂) := sub_nonpos.mp hdiff_nonpos
  have hJ : J w₂ ≤ J w₁ := by
    have hscaled : emax₂⁻¹ ^ 2 * gliderRegPenalty 1 (E w₁) ≤
        emax₂⁻¹ ^ 2 * gliderRegPenalty 1 (E w₂) :=
      mul_le_mul_of_nonneg_left hR (sq_nonneg _)
    linarith
  exact ⟨hR, hJ⟩

/-- Posterior weighted simulation error `E_sim` comparing a high-accuracy reference simulation
`xSim : Fin 30 → GliderState` with the multiple-shooting node states `xNode : Fin 30 → GliderState`
across the `N = 30` grid points. -/
@[expose] noncomputable def gliderSimError (xSim xNode : Fin 30 → GliderState) : ℝ :=
  (1 / 30 : ℝ) *
    ∑ k : Fin 30, ‖WithLp.toLp 2 (fun i : Fin 4 ↦ (xSim k i - xNode k i) / gliderStateWeights i)‖

/-- Definitional unfolding of `gliderSimError`. -/
lemma gliderSimError_def (xSim xNode : Fin 30 → GliderState) :
    gliderSimError xSim xNode =
      (1 / 30 : ℝ) *
        ∑ k : Fin 30,
          ‖WithLp.toLp 2 (fun i : Fin 4 ↦ (xSim k i - xNode k i) / gliderStateWeights i)‖ := rfl

/-- Evaluation formula for `gliderSimError`. -/
@[simp, grind =] lemma gliderSimError_apply (xSim xNode : Fin 30 → GliderState) :
    gliderSimError xSim xNode =
      (1 / 30 : ℝ) *
        ∑ k : Fin 30,
          ‖WithLp.toLp 2 (fun i : Fin 4 ↦ (xSim k i - xNode k i) / gliderStateWeights i)‖ := rfl

/-- Nonnegativity of the posterior simulation error `gliderSimError`. -/
theorem gliderSimError_nonneg (xSim xNode : Fin 30 → GliderState) :
    0 ≤ gliderSimError xSim xNode := by
  rw [gliderSimError_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)

/-- Definiteness of `gliderSimError`: `gliderSimError xSim xNode = 0` if and only if `xSim` and
`xNode` agree at every grid point and state coordinate. -/
theorem gliderSimError_eq_zero_iff (xSim xNode : Fin 30 → GliderState) :
    gliderSimError xSim xNode = 0 ↔ xSim = xNode := by
  rw [gliderSimError_apply]
  constructor
  · intro h
    have hsum : ∑ k : Fin 30,
        ‖WithLp.toLp 2 (fun i : Fin 4 ↦ (xSim k i - xNode k i) / gliderStateWeights i)‖ = 0 := by
      linarith
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 30)),
        ‖WithLp.toLp 2 (fun i : Fin 4 ↦ (xSim k i - xNode k i) / gliderStateWeights i)‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg _).mp hsum
    ext k i
    have hk := norm_eq_zero.mp (hterm k (Finset.mem_univ k))
    have hi : (xSim k i - xNode k i) / gliderStateWeights i = 0 := by
      simpa using congrArg (fun v : GliderState ↦ v i) hk
    have hsub : xSim k i - xNode k i = 0 :=
      (div_eq_zero_iff.mp hi).resolve_right (gliderStateWeights_pos i).ne'
    exact sub_eq_zero.mp hsub
  · rintro rfl
    have hzero : WithLp.toLp 2 (fun _ : Fin 4 ↦ (0 : ℝ)) = (0 : GliderState) := by
      ext i
      rfl
    simp [hzero]

/-- Triangle inequality for `gliderSimError` across three grid trajectories. -/
theorem gliderSimError_triangle (xSim xMid xNode : Fin 30 → GliderState) :
    gliderSimError xSim xNode ≤ gliderSimError xSim xMid + gliderSimError xMid xNode := by
  rw [gliderSimError_apply, gliderSimError_apply, gliderSimError_apply, ← mul_add,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  have hvec :
      WithLp.toLp 2 (fun i : Fin 4 ↦ (xSim k i - xNode k i) / gliderStateWeights i) =
        WithLp.toLp 2 (fun i : Fin 4 ↦ (xSim k i - xMid k i) / gliderStateWeights i) +
          WithLp.toLp 2 (fun i : Fin 4 ↦ (xMid k i - xNode k i) / gliderStateWeights i) := by
    ext i
    simp only [PiLp.add_apply]
    ring
  rw [hvec]
  exact norm_add_le _ _

/-- Symmetry of `gliderSimError`. -/
theorem gliderSimError_symm (xSim xNode : Fin 30 → GliderState) :
    gliderSimError xSim xNode = gliderSimError xNode xSim := by
  rw [gliderSimError_apply, gliderSimError_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg :
      WithLp.toLp 2 (fun i : Fin 4 ↦ (xSim k i - xNode k i) / gliderStateWeights i) =
        -WithLp.toLp 2 (fun i : Fin 4 ↦ (xNode k i - xSim k i) / gliderStateWeights i) := by
    ext i
    simp only [PiLp.neg_apply]
    ring
  rw [hneg, norm_neg]

private lemma gliderState_sum_apply {ι : Type*} (s : Finset ι) (v : ι → GliderState) (i : Fin 4) :
    (∑ j ∈ s, v j) i = ∑ j ∈ s, v j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def witnessDynamics (x : GliderState) (u : ℝ) : GliderState :=
  mkGliderState (gliderVx x) (gliderVy x) (u * gliderVy x) (-u)

private noncomputable def witnessTrajectory (t : ℝ) : GliderState :=
  mkGliderState
    ((13277 / 1000) * t + (-103 / 80) * t ^ 2 / 2 - t ^ 3 / 6)
    (1000 + (-103 / 80) * t - t ^ 2 / 2)
    ((13277 / 1000) + (-103 / 80) * t - t ^ 2 / 2)
    ((-103 / 80) - t)

private lemma witnessTrajectory_hasDerivAt (t : ℝ) :
    HasDerivAt witnessTrajectory (witnessDynamics (witnessTrajectory t) 1) t := by
  let vx0 : ℝ := 13277 / 1000
  let vy0 : ℝ := -103 / 80
  let e0 : GliderState := mkGliderState 1 0 0 0
  let e1 : GliderState := mkGliderState 0 1 0 0
  let e2 : GliderState := mkGliderState 0 0 1 0
  let e3 : GliderState := mkGliderState 0 0 0 1
  have hfn : ∀ s : ℝ, witnessTrajectory s =
      (vx0 * s + vy0 * s ^ 2 / 2 - s ^ 3 / 6) • e0 +
        (1000 + vy0 * s - s ^ 2 / 2) • e1 +
        (vx0 + vy0 * s - s ^ 2 / 2) • e2 +
        (vy0 - s) • e3 := fun s ↦ by
    apply gliderState_ext <;> simp [witnessTrajectory, e0, e1, e2, e3, vx0, vy0]
  have hpx : HasDerivAt (fun s : ℝ ↦ vx0 * s + vy0 * s ^ 2 / 2 - s ^ 3 / 6)
      (vx0 + vy0 * t - t ^ 2 / 2) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ vx0 * s) vx0 t := by
      simpa using (hasDerivAt_id t).const_mul vx0
    have hd2 : HasDerivAt (fun s : ℝ ↦ vy0 * s ^ 2 / 2) (vy0 * t) t := by
      simpa [mul_div_assoc] using (((hasDerivAt_pow 2 t).const_mul vy0).div_const 2).congr_deriv
        (by ring)
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    exact (hd1.add hd2).sub hd3
  have hpy : HasDerivAt (fun s : ℝ ↦ 1000 + vy0 * s - s ^ 2 / 2) (vy0 - t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1000 + vy0 * s) vy0 t := by
      simpa using ((hasDerivAt_id t).const_mul vy0).const_add 1000
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact hd1.sub hd2
  have hvx : HasDerivAt (fun s : ℝ ↦ vx0 + vy0 * s - s ^ 2 / 2) (vy0 - t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ vx0 + vy0 * s) vy0 t := by
      simpa using ((hasDerivAt_id t).const_mul vy0).const_add vx0
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact hd1.sub hd2
  have hvy : HasDerivAt (fun s : ℝ ↦ vy0 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub vy0
  have hcomb := (((hpx.smul_const e0).add (hpy.smul_const e1)).add
    (hvx.smul_const e2)).add (hvy.smul_const e3)
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall hfn)).congr_deriv ?_
  apply gliderState_ext <;> simp [witnessDynamics, witnessTrajectory, e0, e1, e2, e3, vx0, vy0]

private noncomputable def witnessHeunRec : ℕ → GliderState :=
  let g : GliderState → GliderState := fun y ↦ gliderScaledDynamics witnessDynamics 30 y 1
  Nat.rec gliderInitialState fun _ prev ↦
    heunEulerTableau.toButcherTableau.stageOut g (1 / 30) prev
      (heunEulerTableau.toButcherTableau.explicitStages g (1 / 30) prev)

/-- Joint non-vacuity witness on a coupled 4-dimensional hang glider dynamical system starting at
`gliderInitialState`: instantiates `GliderContinuousFeasible`, 30-step `radau2A3Tableau` multiple
shooting, 30-step `heunEulerTableau` explicit shooting and embedded error estimation,
`gliderRegPenalty`, and `gliderSimError`, proving exact zero simulation error for Radau IIA,
strictly positive simulation error for Heun–Euler, and strictly positive regularization penalty. -/
theorem exists_glider_nondegenerate_witness :
    ∃ (f : GliderState → ℝ → GliderState) (tf : ℝ) (x : ℝ → GliderState) (u : ℝ → ℝ)
      (xGrid : Fin 31 → GliderState) (YRadau : Fin 30 → Fin 3 → GliderState)
      (xHeunGrid : Fin 31 → GliderState) (YHeun : Fin 30 → Fin 2 → GliderState)
      (eHat : Fin 30 → GliderState),
      GliderContinuousFeasible f tf x u ∧
        xGrid 0 = gliderInitialState ∧
        (∀ k : Fin 30,
          radau2A3Tableau.IsStageSolution
            (fun y ↦ gliderScaledDynamics f tf y (u ((k.1 : ℝ) * (tf / 30))))
            (1 / 30) (xGrid k.castSucc) (YRadau k) ∧
          xGrid k.succ =
            radau2A3Tableau.stageOut
              (fun y ↦ gliderScaledDynamics f tf y (u ((k.1 : ℝ) * (tf / 30))))
              (1 / 30) (xGrid k.castSucc) (YRadau k)) ∧
        xHeunGrid 0 = gliderInitialState ∧
        (∀ k : Fin 30,
          heunEulerTableau.toButcherTableau.IsStageSolution
            (fun y ↦ gliderScaledDynamics f tf y (u ((k.1 : ℝ) * (tf / 30))))
            (1 / 30) (xHeunGrid k.castSucc) (YHeun k) ∧
          xHeunGrid k.succ =
            heunEulerTableau.toButcherTableau.stageOut
              (fun y ↦ gliderScaledDynamics f tf y (u ((k.1 : ℝ) * (tf / 30))))
              (1 / 30) (xHeunGrid k.castSucc) (YHeun k)) ∧
        (∀ k : Fin 30,
          eHat k =
            heunEulerTableau.errorEstimate
              (fun y ↦ gliderScaledDynamics f tf y (u ((k.1 : ℝ) * (tf / 30))))
              (1 / 30) (xHeunGrid k.castSucc) (YHeun k)) ∧
        (let xSim : Fin 30 → GliderState := fun k ↦ x (((k.1 : ℝ) + 1) * (tf / 30))
         let xNodeRadau : Fin 30 → GliderState := fun k ↦ xGrid k.succ
         let xNodeHeun : Fin 30 → GliderState := fun k ↦ xHeunGrid k.succ
         gliderSimError xSim xNodeRadau = 0 ∧
           0 < gliderSimError xSim xNodeHeun ∧
           0 < gliderRegPenalty (1 / 100) eHat) := by
  let f := witnessDynamics
  let tf : ℝ := 30
  let x := witnessTrajectory
  let u : ℝ → ℝ := fun _ ↦ 1
  let g : GliderState → GliderState := fun y ↦ gliderScaledDynamics f tf y 1
  let xGrid : Fin 31 → GliderState := fun k ↦ x (k.1 : ℝ)
  let YRadau : Fin 30 → Fin 3 → GliderState := fun k j ↦
    x ((k.1 : ℝ) + radau2A3Tableau.nodes j)
  let xHeunGrid : Fin 31 → GliderState := fun k ↦ witnessHeunRec k.1
  let YHeun : Fin 30 → Fin 2 → GliderState := fun k ↦
    heunEulerTableau.toButcherTableau.explicitStages g (1 / 30) (xHeunGrid k.castSucc)
  let eHat : Fin 30 → GliderState := fun k ↦
    heunEulerTableau.errorEstimate g (1 / 30) (xHeunGrid k.castSucc) (YHeun k)
  refine ⟨f, tf, x, u, xGrid, YRadau, xHeunGrid, YHeun, eHat, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · refine (gliderContinuousFeasible_iff).mpr ⟨by norm_num, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · apply gliderState_ext <;> simp [x, witnessTrajectory, gliderInitialState]
    · exact witnessTrajectory_hasDerivAt t
    · rw [gliderControlAdmissible_iff]
      norm_num
  · apply gliderState_ext <;> simp [xGrid, x, witnessTrajectory, gliderInitialState]
  · intro k
    have hstage : radau2A3Tableau.IsStageSolution g (1 / 30) (xGrid k.castSucc) (YRadau k) := by
      rw [ButcherTableau.isStageSolution_iff_forall]
      intro i
      have hC1 : (∑ j : Fin 3, radau2A3Tableau.matrix i j) = radau2A3Tableau.nodes i :=
        (radau2A3Tableau_isNodeConsistent i).symm
      have hC2 : (∑ j : Fin 3, radau2A3Tableau.matrix i j * radau2A3Tableau.nodes j) =
          radau2A3Tableau.nodes i ^ 2 / 2 := by
        simpa using radau2A3Tableau_hasStageOrder i 2 (by omega) (by omega)
      have hC3 : (∑ j : Fin 3, radau2A3Tableau.matrix i j * radau2A3Tableau.nodes j ^ 2) =
          radau2A3Tableau.nodes i ^ 3 / 3 := by
        simpa using radau2A3Tableau_hasStageOrder i 3 (by omega) (by omega)
      apply gliderState_ext
      · have hsum : (∑ j : Fin 3, radau2A3Tableau.matrix i j * (g (YRadau k j) 0)) =
            30 * (x (k.1 : ℝ) 2 * radau2A3Tableau.nodes i +
              x (k.1 : ℝ) 3 * (radau2A3Tableau.nodes i ^ 2 / 2) -
              (radau2A3Tableau.nodes i ^ 3 / 3) / 2) := by
          have hterm : ∀ j : Fin 3,
              radau2A3Tableau.matrix i j * (g (YRadau k j) 0) =
                30 * (x (k.1 : ℝ) 2 * radau2A3Tableau.matrix i j +
                  x (k.1 : ℝ) 3 * (radau2A3Tableau.matrix i j * radau2A3Tableau.nodes j) -
                  (radau2A3Tableau.matrix i j * radau2A3Tableau.nodes j ^ 2) / 2) := fun j ↦ by
            simp only [g, gliderScaledDynamics_apply, f, witnessDynamics, YRadau, x,
              witnessTrajectory, PiLp.smul_apply, smul_eq_mul, gliderVx_mkGliderState,
              mkGliderState_zero, mkGliderState_two, mkGliderState_three]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.sum_div, hC1, hC2, hC3]
        simp only [gliderPx_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          gliderState_sum_apply]
        rw [hsum]
        simp only [xGrid, YRadau, x, witnessTrajectory, Fin.val_castSucc, mkGliderState_zero,
          mkGliderState_two, mkGliderState_three]
        ring
      · have hsum : (∑ j : Fin 3, radau2A3Tableau.matrix i j * (g (YRadau k j) 1)) =
            30 * (x (k.1 : ℝ) 3 * radau2A3Tableau.nodes i -
              radau2A3Tableau.nodes i ^ 2 / 2) := by
          have hterm : ∀ j : Fin 3,
              radau2A3Tableau.matrix i j * (g (YRadau k j) 1) =
                30 * (x (k.1 : ℝ) 3 * radau2A3Tableau.matrix i j -
                  radau2A3Tableau.matrix i j * radau2A3Tableau.nodes j) := fun j ↦ by
            simp only [g, gliderScaledDynamics_apply, f, witnessDynamics, YRadau, x,
              witnessTrajectory, PiLp.smul_apply, smul_eq_mul, gliderVy_mkGliderState,
              mkGliderState_one, mkGliderState_three]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hC1, hC2]
        simp only [gliderPy_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          gliderState_sum_apply]
        rw [hsum]
        simp only [xGrid, YRadau, x, witnessTrajectory, Fin.val_castSucc, mkGliderState_one,
          mkGliderState_three]
        ring
      · have hsum : (∑ j : Fin 3, radau2A3Tableau.matrix i j * (g (YRadau k j) 2)) =
            30 * (x (k.1 : ℝ) 3 * radau2A3Tableau.nodes i -
              radau2A3Tableau.nodes i ^ 2 / 2) := by
          have hterm : ∀ j : Fin 3,
              radau2A3Tableau.matrix i j * (g (YRadau k j) 2) =
                30 * (x (k.1 : ℝ) 3 * radau2A3Tableau.matrix i j -
                  radau2A3Tableau.matrix i j * radau2A3Tableau.nodes j) := fun j ↦ by
            simp only [g, gliderScaledDynamics_apply, f, witnessDynamics, YRadau, x,
              witnessTrajectory, PiLp.smul_apply, smul_eq_mul, gliderVy_mkGliderState,
              mkGliderState_two, mkGliderState_three]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hC1, hC2]
        simp only [gliderVx_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          gliderState_sum_apply]
        rw [hsum]
        simp only [xGrid, YRadau, x, witnessTrajectory, Fin.val_castSucc, mkGliderState_two,
          mkGliderState_three]
        ring
      · have hsum : (∑ j : Fin 3, radau2A3Tableau.matrix i j * (g (YRadau k j) 3)) =
            -30 * radau2A3Tableau.nodes i := by
          have hterm : ∀ j : Fin 3,
              radau2A3Tableau.matrix i j * (g (YRadau k j) 3) =
                -30 * radau2A3Tableau.matrix i j := fun j ↦ by
            simp only [g, gliderScaledDynamics_apply, f, witnessDynamics, YRadau,
              PiLp.smul_apply, smul_eq_mul, mkGliderState_three]
            ring
          simp_rw [hterm, ← Finset.mul_sum, hC1]
        simp only [gliderVy_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          gliderState_sum_apply]
        rw [hsum]
        simp only [xGrid, YRadau, x, witnessTrajectory, Fin.val_castSucc, mkGliderState_three]
        ring
    refine ⟨hstage, ?_⟩
    rw [ButcherTableau.stageOut_eq_last_of_isStageSolution radau2A3Tableau_isStifflyAccurate hstage]
    simp [xGrid, YRadau, Fin.last]
  · intro k
    refine ⟨?_, rfl⟩
    dsimp only [YHeun]
    rw [heunEulerTableau_toButcherTableau]
    exact heunTableau.isStageSolution_explicitStages heunTableau_isExplicit g (1 / 30)
      (xHeunGrid k.castSucc)
  · intro k
    rfl
  · dsimp only
    have hsim_eq : (fun k : Fin 30 ↦ x (((k.1 : ℝ) + 1) * (tf / 30))) =
        fun k : Fin 30 ↦ xGrid k.succ := by
      ext k i
      simp [xGrid, tf]
    have hzero : gliderSimError (fun k : Fin 30 ↦ x (((k.1 : ℝ) + 1) * (tf / 30)))
        (fun k : Fin 30 ↦ xGrid k.succ) = 0 :=
      (gliderSimError_eq_zero_iff _ _).mpr hsim_eq
    have hne : (fun k : Fin 30 ↦ x (((k.1 : ℝ) + 1) * (tf / 30))) ≠
        (fun k : Fin 30 ↦ xHeunGrid k.succ) := by
      intro heq
      have h0 : gliderPx (x ((((0 : Fin 30).1 : ℝ) + 1) * (tf / 30))) =
          gliderPx (xHeunGrid (0 : Fin 30).succ) :=
        congrArg (fun v : Fin 30 → GliderState ↦ gliderPx (v 0)) heq
      have hx1 : gliderPx (x ((((0 : Fin 30).1 : ℝ) + 1) * (tf / 30))) =
          13277 / 1000 + (-103 / 80) / 2 - 1 / 6 := by
        simp only [x, witnessTrajectory, tf, Fin.val_zero]
        norm_num
      have hheun1 : gliderPx (xHeunGrid (0 : Fin 30).succ) = 13277 / 1000 + (-103 / 80) / 2 := by
        simp only [xHeunGrid, witnessHeunRec, ButcherTableau.stageOut_apply,
          heunEulerTableau_toButcherTableau, Fin.sum_univ_two, heunTableau_weights_apply,
          heunTableau_explicitStages_zero, heunTableau_explicitStages_one]
        simp only [gliderScaledDynamics_apply, witnessDynamics, gliderInitialState]
        norm_num
      linarith
    have hsim_pos :
        0 < gliderSimError (fun k : Fin 30 ↦ x (((k.1 : ℝ) + 1) * (tf / 30)))
          (fun k : Fin 30 ↦ xHeunGrid k.succ) :=
      lt_of_le_of_ne (gliderSimError_nonneg _ _)
        (Ne.symm (mt (gliderSimError_eq_zero_iff _ _).mp hne))
    have he0 : eHat 0 2 = 1 / 2 := by
      have hx0 : xHeunGrid (0 : Fin 30).castSucc = gliderInitialState := rfl
      have herr := heunEulerTableau_errorEstimate_explicitStages g (1 / 30)
        (xHeunGrid (0 : Fin 30).castSucc)
      have herr2 := congrArg gliderVx herr
      change gliderVx (eHat 0) = gliderVx ((1 / 30 / 2) •
        (g (xHeunGrid (0 : Fin 30).castSucc) -
          g (xHeunGrid (0 : Fin 30).castSucc +
            (1 / 30) • g (xHeunGrid (0 : Fin 30).castSucc)))) at herr2
      rw [gliderVx_apply, hx0] at herr2
      rw [herr2]
      simp only [g, gliderScaledDynamics_apply, f, witnessDynamics, gliderInitialState]
      norm_num
    have hpen_pos : 0 < gliderRegPenalty (1 / 100) eHat := by
      rw [gliderRegPenalty_eq_sum_sq]
      let term : Fin 30 → ℝ := fun k ↦
        ∑ i : Fin 4, (eHat k i / ((1 / 100) * gliderStateWeights i)) ^ 2
      have hterm0 : (25 : ℝ) ≤ term 0 := by
        dsimp only [term]
        rw [Fin.sum_univ_four]
        have h2 : (eHat 0 2 / ((1 / 100) * gliderStateWeights 2)) ^ 2 = 25 := by
          rw [he0, gliderStateWeights_two]
          norm_num
        have h0s : 0 ≤ (eHat 0 0 / ((1 / 100) * gliderStateWeights 0)) ^ 2 := sq_nonneg _
        have h1s : 0 ≤ (eHat 0 1 / ((1 / 100) * gliderStateWeights 1)) ^ 2 := sq_nonneg _
        have h3s : 0 ≤ (eHat 0 3 / ((1 / 100) * gliderStateWeights 3)) ^ 2 := sq_nonneg _
        linarith
      have hsum_le : term 0 ≤ ∑ k : Fin 30, term k :=
        Finset.single_le_sum (f := term)
          (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 30))
      exact lt_of_lt_of_le (by linarith) hsum_le
    exact ⟨hzero, hsim_pos, hpen_pos⟩

end RegularizationAndSimulationError

end Papers.arxiv_2503_12621
