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

public import Papers.arxiv_2509_18404.Defs
public import PaperLib.Optimization.Control.DirectTranscription
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

/-!
# Parametric Optimal Control, Closed-Loop Feedback, and Direct Transcription

This module formalizes the continuous-time parametric optimal control problem, its closed-loop
feedback formulation, Pontryagin optimality and objective-sensitivity guarantees, and its
direct-transcription Forward Euler bridge on `OptimalControl.ParametricControlProblem`:

1. **Admissible processes, Bolza objective, optimality, and sensitivity**:
   `OptimalControl.ParametricControlProblem.IsAdmissibleProcess`,
   `OptimalControl.ParametricControlProblem.objectiveFunctional`,
   `OptimalControl.ParametricControlProblem.IsOptimalProcess`,
   `OptimalControl.ParametricControlProblem.isOptimalProcess_of_pontryagin`, and
   `OptimalControl.ParametricControlProblem.abs_objectiveFunctional_sub_le`.
2. **Closed-loop feedback policies and trajectories**:
   `OptimalControl.closedLoopControl`, `OptimalControl.policyOfPacked`,
   `OptimalControl.packPolicy`, `OptimalControl.ParametricControlProblem.IsClosedLoopTrajectory`,
   `OptimalControl.ParametricControlProblem.isAdmissibleProcess_of_closedLoop`,
   `OptimalControl.ParametricControlProblem.isAdmissibleProcess_of_closedLoop_of_isPiecewiseC1On`,
   `OptimalControl.ParametricControlProblem.IsOptimalFeedbackPolicy`, and
   `OptimalControl.ParametricControlProblem.isOptimalFeedbackPolicy_of_pointwise`.
3. **Uniform-grid direct transcription and piecewise-linear ZOH bridge**:
   `OptimalControl.discreteGridStep`, `OptimalControl.discreteGridNode`,
   `OptimalControl.discreteEulerRollout`,
   `OptimalControl.ParametricControlProblem.zohFrozenProblem`,
   `OptimalControl.ParametricControlProblem.discreteZOHObjective`,
   `OptimalControl.ParametricControlProblem.isAdmissibleProcess_piecewiseLinear_zoh`, and
   `OptimalControl.ParametricControlProblem.objectiveFunctional_piecewiseLinear_zoh`.

## Main declarations

- `OptimalControl.ParametricControlProblem.IsAdmissibleProcess`,
  `OptimalControl.ParametricControlProblem.objectiveFunctional`,
  `OptimalControl.ParametricControlProblem.objectiveFunctional_eq_integral_add`,
  `OptimalControl.ParametricControlProblem.objectiveFunctional_zero_horizon`,
  `OptimalControl.ParametricControlProblem.IsOptimalProcess`,
  `OptimalControl.ParametricControlProblem.isOptimalProcess_of_pontryagin`,
  `OptimalControl.ParametricControlProblem.abs_objectiveFunctional_sub_le`
- `OptimalControl.closedLoopControl`, `OptimalControl.policyOfPacked`,
  `OptimalControl.packPolicy`, `OptimalControl.packPolicy_policyOfPacked`,
  `OptimalControl.policyOfPacked_packPolicy`,
  `OptimalControl.ParametricControlProblem.IsClosedLoopTrajectory`,
  `OptimalControl.ParametricControlProblem.isAdmissibleProcess_of_closedLoop`,
  `OptimalControl.ParametricControlProblem.isAdmissibleProcess_of_closedLoop_of_isPiecewiseC1On`,
  `OptimalControl.ParametricControlProblem.IsOptimalFeedbackPolicy`,
  `OptimalControl.ParametricControlProblem.isOptimalFeedbackPolicy_of_pointwise`
- `OptimalControl.discreteGridStep`, `OptimalControl.discreteGridNode`,
  `OptimalControl.discreteEulerRollout`,
  `OptimalControl.ParametricControlProblem.zohFrozenProblem`,
  `OptimalControl.ParametricControlProblem.discreteZOHObjective`,
  `OptimalControl.ParametricControlProblem.isAdmissibleProcess_piecewiseLinear_zoh`,
  `OptimalControl.ParametricControlProblem.objectiveFunctional_piecewiseLinear_zoh`,
  `OptimalControl.witness_quadraticSteering_optimalFeedback_and_zoh`

## Source correspondence

Formalizes Section 2 (`arXiv:2509.18404` (`2026-03-11`)):
- `\eqref{eq:control_dynamics}`, `\eqref{eq:control_obj_parameterized}`:
  `OptimalControl.ParametricControlProblem.IsAdmissibleProcess`,
  `OptimalControl.ParametricControlProblem.objectiveFunctional`,
  `OptimalControl.ParametricControlProblem.objectiveFunctional_eq_integral_add`,
  `OptimalControl.ParametricControlProblem.IsOptimalProcess`.
- `\eqref{eq:feedback_form}`:
  `OptimalControl.closedLoopControl`, `OptimalControl.policyOfPacked`,
  `OptimalControl.packPolicy`,
  `OptimalControl.ParametricControlProblem.IsClosedLoopTrajectory`,
  `OptimalControl.ParametricControlProblem.IsOptimalFeedbackPolicy`.
- Direct-transcription forward integration (`sec:example_2d`, `sec:example_quad`):
  `OptimalControl.discreteGridStep`, `OptimalControl.discreteGridNode`,
  `OptimalControl.discreteEulerRollout`,
  `OptimalControl.ParametricControlProblem.discreteZOHObjective`,
  `OptimalControl.ParametricControlProblem.isAdmissibleProcess_piecewiseLinear_zoh`,
  `OptimalControl.ParametricControlProblem.objectiveFunctional_piecewiseLinear_zoh`.
-/

@[expose] public section

namespace Papers.arxiv_2509_18404

namespace OptimalControl

/-! ### Parametric Optimal Control Processes, Bolza Objective, and Sufficiency -/

namespace ParametricControlProblem

section ProcessAndObjective

variable {n m : ℕ} {Θ : Type*}

/-- A pair `(x, u)` is an **admissible process** for parametric optimal control problem `P`, task
parameter `η`, and initial state `x₀` on `[0, P.horizon]` if `x 0 = x₀`, `x` is continuous on
`[0, P.horizon]`, `u t ∈ P.controlConstraint` on `[0, P.horizon]`, the dynamics and running cost
along `(x, u)` are interval-integrable on `0..P.horizon`, and `x` satisfies
`HasDerivAt x (P.dynamics (x t) (u t) t) t` outside a finite breakpoint set in
`(0, P.horizon)`. -/
def IsAdmissibleProcess (P : ParametricControlProblem n m Θ) (η : Θ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  Dynamics.IsPiecewiseAdmissibleProcess P.dynTimeFirst (P.runningCostTimeFirst η)
    P.controlConstraint 0 P.horizon x₀ x u

/-- Definitional unfolding of `ParametricControlProblem.IsAdmissibleProcess`. -/
lemma isAdmissibleProcess_def (P : ParametricControlProblem n m Θ) (η : Θ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsAdmissibleProcess η x₀ x u =
      Dynamics.IsPiecewiseAdmissibleProcess P.dynTimeFirst (P.runningCostTimeFirst η)
        P.controlConstraint 0 P.horizon x₀ x u :=
  rfl

/-- Characterization of `ParametricControlProblem.IsAdmissibleProcess` in terms of `P`'s fields.
-/
@[simp, grind =]
lemma isAdmissibleProcess_iff {P : ParametricControlProblem n m Θ} {η : Θ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    P.IsAdmissibleProcess η x₀ x u ↔
      x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 P.horizon) ∧
        (∀ t ∈ Set.Icc 0 P.horizon, u t ∈ P.controlConstraint) ∧
        IntervalIntegrable (fun t ↦ P.dynamics (x t) (u t) t) MeasureTheory.volume 0 P.horizon ∧
        IntervalIntegrable (fun t ↦ P.runningCost η (x t) (u t) t)
          MeasureTheory.volume 0 P.horizon ∧
        ∃ F : Finset ℝ, ∀ t ∈ Set.Ioo 0 P.horizon \ (F : Set ℝ),
          HasDerivAt x (P.dynamics (x t) (u t) t) t := by
  simp only [isAdmissibleProcess_def, Dynamics.isPiecewiseAdmissibleProcess_iff,
    dynTimeFirst_apply, runningCostTimeFirst_apply]

/-- The **parametric Bolza objective functional**
`∫ t in 0..P.horizon, P.runningCost η (x t) (u t) t + P.terminalCost η (x P.horizon)`. -/
noncomputable def objectiveFunctional (P : ParametricControlProblem n m Θ) (η : Θ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Dynamics.bolzaCost (P.runningCostTimeFirst η) (P.terminalCost η) 0 P.horizon x u

/-- Definitional unfolding of `ParametricControlProblem.objectiveFunctional`. -/
lemma objectiveFunctional_def (P : ParametricControlProblem n m Θ) (η : Θ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.objectiveFunctional η x u =
      Dynamics.bolzaCost (P.runningCostTimeFirst η) (P.terminalCost η) 0 P.horizon x u :=
  rfl

@[simp, grind =]
lemma objectiveFunctional_apply (P : ParametricControlProblem n m Θ) (η : Θ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.objectiveFunctional η x u =
      (∫ t in (0 : ℝ)..P.horizon, P.runningCost η (x t) (u t) t) +
        P.terminalCost η (x P.horizon) := by
  simp [objectiveFunctional_def]

/-- Explicit integral-plus-terminal decomposition of `ParametricControlProblem.objectiveFunctional`.
-/
theorem objectiveFunctional_eq_integral_add (P : ParametricControlProblem n m Θ) (η : Θ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.objectiveFunctional η x u =
      (∫ t in (0 : ℝ)..P.horizon, P.runningCost η (x t) (u t) t) +
        P.terminalCost η (x P.horizon) :=
  objectiveFunctional_apply P η x u

/-- On a zero horizon `P.horizon = 0`, `P.objectiveFunctional` reduces to the terminal cost
`P.terminalCost η (x 0)`. -/
theorem objectiveFunctional_zero_horizon (P : ParametricControlProblem n m Θ) (η : Θ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (hT : P.horizon = 0) :
    P.objectiveFunctional η x u = P.terminalCost η (x 0) := by
  rw [objectiveFunctional_def, hT, Dynamics.bolzaCost_same]

/-- A process `(x_star, u_star)` is **optimal** for problem `P`, task `η`, and initial state `x₀`
if it is admissible and minimizes `P.objectiveFunctional η` over all admissible processes starting
at `x₀`. -/
def IsOptimalProcess (P : ParametricControlProblem n m Θ) (η : Θ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x_star : ℝ → EuclideanSpace ℝ (Fin n))
    (u_star : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsAdmissibleProcess η x₀ x_star u_star ∧
    ∀ x u, P.IsAdmissibleProcess η x₀ x u →
      P.objectiveFunctional η x_star u_star ≤ P.objectiveFunctional η x u

/-- Definitional unfolding of `ParametricControlProblem.IsOptimalProcess`. -/
lemma isOptimalProcess_def (P : ParametricControlProblem n m Θ) (η : Θ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x_star : ℝ → EuclideanSpace ℝ (Fin n))
    (u_star : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsOptimalProcess η x₀ x_star u_star =
      (P.IsAdmissibleProcess η x₀ x_star u_star ∧
        ∀ x u, P.IsAdmissibleProcess η x₀ x u →
          P.objectiveFunctional η x_star u_star ≤ P.objectiveFunctional η x u) :=
  rfl

/-- Equivalence characterization of `ParametricControlProblem.IsOptimalProcess`. -/
lemma isOptimalProcess_iff {P : ParametricControlProblem n m Θ} {η : Θ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} :
    P.IsOptimalProcess η x₀ x_star u_star ↔
      P.IsAdmissibleProcess η x₀ x_star u_star ∧
        ∀ x u, P.IsAdmissibleProcess η x₀ x u →
          P.objectiveFunctional η x_star u_star ≤ P.objectiveFunctional η x u :=
  Iff.rfl

/-- **Pontryagin free-endpoint sufficiency for `ParametricControlProblem`.** On `[0, P.horizon]`
(`0 ≤ P.horizon`), if `(x_star, u_star)` is an admissible process and a continuous costate `p`
with interval-integrable derivative `p'` off a finite breakpoint set minimizes the Hamiltonian on
`(0, P.horizon)`, satisfies the adjoint subgradient inequality, and has `p P.horizon` as a global
subgradient of `P.terminalCost η` at `x_star P.horizon`, then `(x_star, u_star)` is globally
optimal. -/
theorem isOptimalProcess_of_pontryagin (P : ParametricControlProblem n m Θ) (η : Θ)
    (hT : 0 ≤ P.horizon) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hadm_star : P.IsAdmissibleProcess η x₀ x_star u_star)
    {p p' : ℝ → EuclideanSpace ℝ (Fin n)} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 P.horizon))
    (hp'_int : IntervalIntegrable p' MeasureTheory.volume 0 P.horizon)
    (hp_deriv : ∀ t ∈ Set.Ioo 0 P.horizon \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Set.Ioo 0 P.horizon, ∀ u ∈ P.controlConstraint,
      P.runningCost η (x_star t) (u_star t) t +
          inner ℝ (p t) (P.dynamics (x_star t) (u_star t) t) ≤
        P.runningCost η (x_star t) u t + inner ℝ (p t) (P.dynamics (x_star t) u t))
    (hadj : ∀ t ∈ Set.Ioo 0 P.horizon, ∀ y : EuclideanSpace ℝ (Fin n), ∀ u ∈ P.controlConstraint,
      -inner ℝ (p' t) (y - x_star t) ≤
        (P.runningCost η y u t + inner ℝ (p t) (P.dynamics y u t)) -
          (P.runningCost η (x_star t) u t + inner ℝ (p t) (P.dynamics (x_star t) u t)))
    (hG_sub : ∀ y : EuclideanSpace ℝ (Fin n),
      inner ℝ (p P.horizon) (y - x_star P.horizon) ≤
        P.terminalCost η y - P.terminalCost η (x_star P.horizon)) :
    P.IsOptimalProcess η x₀ x_star u_star := by
  refine ⟨hadm_star, fun x u hadm ↦ ?_⟩
  rw [objectiveFunctional_def, objectiveFunctional_def]
  rw [isAdmissibleProcess_def] at hadm_star hadm
  refine Dynamics.bolzaCost_le_of_pontryagin_free_endpoint hT hadm_star hp_cont hp'_int hp_deriv
    (fun t ht u hu ↦ ?_) (fun t ht y u hu ↦ ?_) hG_sub hadm
  · simp only [Dynamics.pontryaginHamiltonian_apply, dynTimeFirst_apply, runningCostTimeFirst_apply]
    exact hmin t ht u hu
  · simp only [Dynamics.pontryaginHamiltonian_apply, dynTimeFirst_apply, runningCostTimeFirst_apply]
    exact hadj t ht y u hu

/-- **Objective sensitivity bound.** On a nonnegative horizon `0 ≤ P.horizon`, if both running
costs are interval-integrable, differ pointwise by at most `δL` on `Set.Icc 0 P.horizon`, and the
terminal costs differ by at most `δG`, then the Bolza objectives differ by at most
`P.horizon * δL + δG`. -/
theorem abs_objectiveFunctional_sub_le (P : ParametricControlProblem n m Θ) (η : Θ)
    (hT : 0 ≤ P.horizon) {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} {δL δG : ℝ}
    (hInt₁ : IntervalIntegrable (fun t ↦ P.runningCost η (x₁ t) (u₁ t) t)
      MeasureTheory.volume 0 P.horizon)
    (hInt₂ : IntervalIntegrable (fun t ↦ P.runningCost η (x₂ t) (u₂ t) t)
      MeasureTheory.volume 0 P.horizon)
    (hL : ∀ t ∈ Set.Icc 0 P.horizon,
      |P.runningCost η (x₁ t) (u₁ t) t - P.runningCost η (x₂ t) (u₂ t) t| ≤ δL)
    (hG : |P.terminalCost η (x₁ P.horizon) - P.terminalCost η (x₂ P.horizon)| ≤ δG) :
    |P.objectiveFunctional η x₁ u₁ - P.objectiveFunctional η x₂ u₂| ≤ P.horizon * δL + δG := by
  have hint_sub :
      |(∫ t in (0 : ℝ)..P.horizon, P.runningCost η (x₁ t) (u₁ t) t) -
          ∫ t in (0 : ℝ)..P.horizon, P.runningCost η (x₂ t) (u₂ t) t| ≤ P.horizon * δL := by
    rw [← intervalIntegral.integral_sub hInt₁ hInt₂]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := δL)
      (a := (0 : ℝ)) (b := P.horizon)
      (f := fun t ↦ P.runningCost η (x₁ t) (u₁ t) t - P.runningCost η (x₂ t) (u₂ t) t)
      fun t ht ↦ by
        rw [Set.uIoc_of_le hT] at ht
        simpa only [Real.norm_eq_abs] using hL t (Set.Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT, mul_comm] at hnorm
    exact hnorm
  rw [objectiveFunctional_apply, objectiveFunctional_apply]
  have hsplit :
      ((∫ t in (0 : ℝ)..P.horizon, P.runningCost η (x₁ t) (u₁ t) t) +
          P.terminalCost η (x₁ P.horizon)) -
        ((∫ t in (0 : ℝ)..P.horizon, P.runningCost η (x₂ t) (u₂ t) t) +
          P.terminalCost η (x₂ P.horizon)) =
        ((∫ t in (0 : ℝ)..P.horizon, P.runningCost η (x₁ t) (u₁ t) t) -
          ∫ t in (0 : ℝ)..P.horizon, P.runningCost η (x₂ t) (u₂ t) t) +
        (P.terminalCost η (x₁ P.horizon) - P.terminalCost η (x₂ P.horizon)) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hint_sub hG)

end ProcessAndObjective

end ParametricControlProblem

/-! ### Closed-Loop Feedback Policies and Trajectories -/

section ClosedLoopPolicies

section PolicyMaps

variable {n m : ℕ}

/-- Evaluates a feedback policy `policy : ℝ^n → ℝ → ℝ^m` along a state trajectory `x` via
`t ↦ policy (x t) t`. -/
def closedLoopControl (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  policy (x t) t

/-- Definitional unfolding of `OptimalControl.closedLoopControl`. -/
lemma closedLoopControl_def
    (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    closedLoopControl policy x = fun t ↦ policy (x t) t :=
  rfl

@[simp, grind =]
lemma closedLoopControl_apply
    (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    closedLoopControl policy x t = policy (x t) t :=
  rfl

/-- Converts a policy defined on packed state-time vectors `EuclideanSpace ℝ (Fin (n + 1))` into
a curried feedback policy `EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)`. -/
def policyOfPacked (Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  Φ (OptimalControl.packStateTime x t)

/-- Definitional unfolding of `OptimalControl.policyOfPacked`. -/
lemma policyOfPacked_def (Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)) :
    policyOfPacked Φ = fun x t ↦ Φ (OptimalControl.packStateTime x t) :=
  rfl

@[simp, grind =]
lemma policyOfPacked_apply (Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    policyOfPacked Φ x t = Φ (OptimalControl.packStateTime x t) :=
  rfl

/-- Packs a curried feedback policy `EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)` into
a map on packed state-time vectors `EuclideanSpace ℝ (Fin (n + 1))`. -/
def packPolicy (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin m) :=
  policy (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2

/-- Definitional unfolding of `OptimalControl.packPolicy`. -/
lemma packPolicy_def (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)) :
    packPolicy policy =
      fun z ↦ policy (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2 :=
  rfl

@[simp, grind =]
lemma packPolicy_apply (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    packPolicy policy z =
      policy (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2 :=
  rfl

@[simp, grind =]
lemma packPolicy_policyOfPacked
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)) :
    packPolicy (policyOfPacked Φ) = Φ := by
  ext z
  simp only [packPolicy_apply, policyOfPacked_apply, packStateTime_unpackStateTime]

@[simp, grind =]
lemma policyOfPacked_packPolicy
    (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)) :
    policyOfPacked (packPolicy policy) = policy := by
  ext x t
  simp only [policyOfPacked_apply, packPolicy_apply, unpackStateTime_packStateTime]

/-- Continuity of an unpacked feedback policy induced by a continuous packed policy `Φ`. -/
@[fun_prop]
theorem continuous_uncurry_policyOfPacked
    {Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)} (hΦ : Continuous Φ) :
    Continuous (Function.uncurry (policyOfPacked Φ)) :=
  hΦ.comp continuous_packStateTime

/-- Continuity of `packPolicy policy` when `Function.uncurry policy` is continuous. -/
@[fun_prop]
theorem continuous_packPolicy
    {policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hpolicy : Continuous (Function.uncurry policy)) :
    Continuous (packPolicy policy) :=
  hpolicy.comp continuous_unpackStateTime

end PolicyMaps

namespace ParametricControlProblem

variable {n m : ℕ} {Θ : Type*}

/-- A curve `x : ℝ → EuclideanSpace ℝ (Fin n)` is a **closed-loop trajectory** of `P` under
feedback `policy` from initial state `x₀` if `x 0 = x₀`, `x` is continuous on `[0, P.horizon]`,
and `HasDerivAt x (P.dynamics (x t) (policy (x t) t) t) t` outside a finite breakpoint set in
`(0, P.horizon)`. -/
def IsClosedLoopTrajectory (P : ParametricControlProblem n m Θ)
    (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 P.horizon) ∧
    ∃ F : Finset ℝ, ∀ t ∈ Set.Ioo 0 P.horizon \ (F : Set ℝ),
      HasDerivAt x (P.dynamics (x t) (policy (x t) t) t) t

/-- Definitional unfolding of `ParametricControlProblem.IsClosedLoopTrajectory`. -/
lemma isClosedLoopTrajectory_def (P : ParametricControlProblem n m Θ)
    (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    P.IsClosedLoopTrajectory policy x₀ x =
      (x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 P.horizon) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Set.Ioo 0 P.horizon \ (F : Set ℝ),
          HasDerivAt x (P.dynamics (x t) (policy (x t) t) t) t) :=
  rfl

/-- Characterization of `ParametricControlProblem.IsClosedLoopTrajectory`. -/
@[simp, grind =]
lemma isClosedLoopTrajectory_iff {P : ParametricControlProblem n m Θ}
    {policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    P.IsClosedLoopTrajectory policy x₀ x ↔
      x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 P.horizon) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Set.Ioo 0 P.horizon \ (F : Set ℝ),
          HasDerivAt x (P.dynamics (x t) (policy (x t) t) t) t :=
  Iff.rfl

/-- Construct `P.IsClosedLoopTrajectory` from a `TauCeti.IsPiecewiseC1On` curve on
`[0, P.horizon]` (`0 ≤ P.horizon`). -/
theorem isClosedLoopTrajectory_of_isPiecewiseC1On (P : ParametricControlProblem n m Θ)
    (hT : 0 ≤ P.horizon) {policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₀ : x 0 = x₀) (hx_pw : TauCeti.IsPiecewiseC1On x 0 P.horizon)
    {F : Finset ℝ}
    (hderiv : ∀ t ∈ Set.Ioo 0 P.horizon \ (F : Set ℝ),
      HasDerivAt x (P.dynamics (x t) (policy (x t) t) t) t) :
    P.IsClosedLoopTrajectory policy x₀ x :=
  isClosedLoopTrajectory_iff.mpr
    ⟨hx₀, (Set.uIcc_of_le hT) ▸ hx_pw.continuousOn, F, hderiv⟩

/-- Any closed-loop trajectory whose feedback control satisfies `P.controlConstraint` and whose
closed-loop dynamics and running cost are interval-integrable forms an admissible process
`(x, closedLoopControl policy x)`. -/
theorem isAdmissibleProcess_of_closedLoop (P : ParametricControlProblem n m Θ) {η : Θ}
    {policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : P.IsClosedLoopTrajectory policy x₀ x)
    (hu : ∀ t ∈ Set.Icc 0 P.horizon, policy (x t) t ∈ P.controlConstraint)
    (hf_int : IntervalIntegrable (fun t ↦ P.dynamics (x t) (policy (x t) t) t)
      MeasureTheory.volume 0 P.horizon)
    (hL_int : IntervalIntegrable (fun t ↦ P.runningCost η (x t) (policy (x t) t) t)
      MeasureTheory.volume 0 P.horizon) :
    P.IsAdmissibleProcess η x₀ x (closedLoopControl policy x) := by
  rcases isClosedLoopTrajectory_iff.mp hx with ⟨hx₀, hcont, F, hderiv⟩
  exact isAdmissibleProcess_iff.mpr ⟨hx₀, hcont, hu, hf_int, hL_int, F, hderiv⟩

/-- Automatic-integrability bridge for closed-loop trajectories that are `TauCeti.IsPiecewiseC1On`
on `[0, P.horizon]` (`0 ≤ P.horizon`) with `ContinuousOn` closed-loop running cost on
`[0, P.horizon]`. -/
theorem isAdmissibleProcess_of_closedLoop_of_isPiecewiseC1On
    (P : ParametricControlProblem n m Θ) {η : Θ} (hT : 0 ≤ P.horizon)
    {policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : P.IsClosedLoopTrajectory policy x₀ x)
    (hx_pw : TauCeti.IsPiecewiseC1On x 0 P.horizon)
    (hu : ∀ t ∈ Set.Icc 0 P.horizon, policy (x t) t ∈ P.controlConstraint)
    (hL_cont : ContinuousOn (fun t ↦ P.runningCost η (x t) (policy (x t) t) t)
      (Set.Icc 0 P.horizon)) :
    P.IsAdmissibleProcess η x₀ x (closedLoopControl policy x) := by
  rcases isClosedLoopTrajectory_iff.mp hx with ⟨hx₀, -, F, hderiv⟩
  have hL_int : IntervalIntegrable
      (fun t ↦ P.runningCostTimeFirst η t (x t) (closedLoopControl policy x t))
      MeasureTheory.volume 0 P.horizon := by
    simp only [runningCostTimeFirst_apply, closedLoopControl_apply]
    exact hL_cont.intervalIntegrable_of_Icc hT
  have hode : ∀ t ∈ Set.Ioo 0 P.horizon \ (F : Set ℝ),
      deriv x t = P.dynTimeFirst t (x t) (closedLoopControl policy x t) := fun t ht ↦ by
    simp only [dynTimeFirst_apply, closedLoopControl_apply]
    exact (hderiv t ht).deriv
  exact (isAdmissibleProcess_def P η x₀ x (closedLoopControl policy x)).mpr
    (Dynamics.IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On hT hx₀ hx_pw hu hL_int hode)

/-- A feedback `policy` together with flow map `traj` is an **optimal feedback policy** on initial
state set `S` for problem `P` and task `η` if, for every `x₀ ∈ S`, `traj x₀` is a closed-loop
trajectory from `x₀` and `(traj x₀, closedLoopControl policy (traj x₀))` is an optimal process. -/
def IsOptimalFeedbackPolicy (P : ParametricControlProblem n m Θ) (η : Θ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (traj : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x₀ ∈ S,
    P.IsClosedLoopTrajectory policy x₀ (traj x₀) ∧
      P.IsOptimalProcess η x₀ (traj x₀) (closedLoopControl policy (traj x₀))

/-- Definitional unfolding of `ParametricControlProblem.IsOptimalFeedbackPolicy`. -/
lemma isOptimalFeedbackPolicy_def (P : ParametricControlProblem n m Θ) (η : Θ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (traj : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    P.IsOptimalFeedbackPolicy η S policy traj =
      (∀ x₀ ∈ S,
        P.IsClosedLoopTrajectory policy x₀ (traj x₀) ∧
          P.IsOptimalProcess η x₀ (traj x₀) (closedLoopControl policy (traj x₀))) :=
  rfl

/-- Equivalence characterization of `ParametricControlProblem.IsOptimalFeedbackPolicy`. -/
lemma isOptimalFeedbackPolicy_iff {P : ParametricControlProblem n m Θ} {η : Θ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {traj : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} :
    P.IsOptimalFeedbackPolicy η S policy traj ↔
      ∀ x₀ ∈ S,
        P.IsClosedLoopTrajectory policy x₀ (traj x₀) ∧
          P.IsOptimalProcess η x₀ (traj x₀) (closedLoopControl policy (traj x₀)) :=
  Iff.rfl

/-- Lifts pointwise open-loop optimality of `(traj x₀, closedLoopControl policy (traj x₀))` for
every initial state `x₀ ∈ S` to `P.IsOptimalFeedbackPolicy η S policy traj`. -/
theorem isOptimalFeedbackPolicy_of_pointwise (P : ParametricControlProblem n m Θ) (η : Θ)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {policy : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {traj : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : ∀ x₀ ∈ S,
      P.IsOptimalProcess η x₀ (traj x₀) (closedLoopControl policy (traj x₀))) :
    P.IsOptimalFeedbackPolicy η S policy traj := by
  intro x₀ hx₀
  have hop := hopt x₀ hx₀
  rcases isAdmissibleProcess_iff.mp hop.1 with ⟨hx_init, hx_cont, -, -, -, F, hderiv⟩
  refine ⟨isClosedLoopTrajectory_iff.mpr ⟨hx_init, hx_cont, F, ?_⟩, hop⟩
  intro t ht
  simpa only [closedLoopControl_apply] using hderiv t ht

end ParametricControlProblem

end ClosedLoopPolicies

/-! ### Direct Transcription Uniform-Grid Euler Rollout and ZOH Bridge -/

section DirectTranscriptionBridge

section UniformGrid

/-- Uniform time-grid step size `T / N` partitioning `[0, T]` into `N` steps. -/
noncomputable def discreteGridStep (T : ℝ) (N : ℕ) : ℝ :=
  Dynamics.timeGridStep 0 T N

/-- Definitional unfolding of `OptimalControl.discreteGridStep`. -/
lemma discreteGridStep_def (T : ℝ) (N : ℕ) :
    discreteGridStep T N = Dynamics.timeGridStep 0 T N :=
  rfl

@[simp, grind =]
lemma discreteGridStep_apply (T : ℝ) (N : ℕ) :
    discreteGridStep T N = T / (N : ℝ) := by
  simp [discreteGridStep_def]

/-- Positivity of `OptimalControl.discreteGridStep T N` when `0 < T` and `0 < N`. -/
theorem discreteGridStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    0 < discreteGridStep T N :=
  Dynamics.timeGridStep_pos hT hN

/-- Nonnegativity of `OptimalControl.discreteGridStep T N` when `0 ≤ T`. -/
theorem discreteGridStep_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    0 ≤ discreteGridStep T N :=
  Dynamics.timeGridStep_nonneg hT N

/-- Uniform grid node `k * (T / N)` on `[0, T]`. -/
noncomputable def discreteGridNode (T : ℝ) (N k : ℕ) : ℝ :=
  Dynamics.timeGridNode 0 T N k

/-- Definitional unfolding of `OptimalControl.discreteGridNode`. -/
lemma discreteGridNode_def (T : ℝ) (N k : ℕ) :
    discreteGridNode T N k = Dynamics.timeGridNode 0 T N k :=
  rfl

@[simp, grind =]
lemma discreteGridNode_apply (T : ℝ) (N k : ℕ) :
    discreteGridNode T N k = (k : ℝ) * (T / (N : ℝ)) := by
  simp [discreteGridNode_def]

/-- At `k = 0`, `OptimalControl.discreteGridNode T N 0 = 0`. -/
theorem discreteGridNode_zero (T : ℝ) (N : ℕ) : discreteGridNode T N 0 = 0 :=
  Dynamics.timeGridNode_zero 0 T N

/-- For `N ≠ 0`, the terminal node `OptimalControl.discreteGridNode T N N` equals `T`. -/
theorem discreteGridNode_eq_horizon (T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    discreteGridNode T N N = T :=
  Dynamics.timeGridNode_eq_right 0 T hN

/-- For `0 ≤ T` and `k ≤ N`, `OptimalControl.discreteGridNode T N k` lies in `Set.Icc 0 T`. -/
theorem discreteGridNode_mem_Icc {T : ℝ} (hT : 0 ≤ T) {N k : ℕ} (hk : k ≤ N) :
    discreteGridNode T N k ∈ Set.Icc 0 T :=
  Dynamics.timeGridNode_mem_Icc hT hk

end UniformGrid

section EulerRollout

variable {n m : ℕ}

/-- Forward Euler rollout on `[0, T]` with `N` uniform steps for autonomous dynamics `f`, starting
from `x₀` under discrete control sequence `u`. -/
noncomputable def discreteEulerRollout
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  Dynamics.discreteControlledRollout (fun h v y ↦ y + h • f y v) (discreteGridStep T N) x₀ u

/-- Definitional unfolding of `OptimalControl.discreteEulerRollout`. -/
lemma discreteEulerRollout_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    discreteEulerRollout f T N x₀ u =
      Dynamics.discreteControlledRollout (fun h v y ↦ y + h • f y v)
        (discreteGridStep T N) x₀ u :=
  rfl

@[simp, grind =]
lemma discreteEulerRollout_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    discreteEulerRollout f T N x₀ u 0 = x₀ :=
  rfl

@[simp, grind =]
lemma discreteEulerRollout_succ
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    discreteEulerRollout f T N x₀ u (k + 1) =
      discreteEulerRollout f T N x₀ u k +
        (T / (N : ℝ)) • f (discreteEulerRollout f T N x₀ u k) (u k) := by
  rw [discreteEulerRollout_def, Dynamics.discreteControlledRollout_succ, discreteGridStep_apply]

/-- One-step Euler update written with `OptimalControl.discreteGridStep`. -/
lemma discreteEulerRollout_succ_step
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    discreteEulerRollout f T N x₀ u (k + 1) =
      discreteEulerRollout f T N x₀ u k +
        discreteGridStep T N • f (discreteEulerRollout f T N x₀ u k) (u k) :=
  rfl

end EulerRollout

namespace ParametricControlProblem

variable {n m : ℕ} {Θ : Type*}

/-- Zero-order-hold (step-frozen) parametric control problem associated with `P` and discrete
state sequence `z` on `N` uniform steps over `[0, P.horizon]`: freezes the state arguments of
`P.dynamics` and `P.runningCost` to `Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t`. -/
noncomputable def zohFrozenProblem (P : ParametricControlProblem n m Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) : ParametricControlProblem n m Θ where
  horizon := P.horizon
  dynamics := fun _ v t ↦ P.dynamics (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v t
  controlConstraint := P.controlConstraint
  runningCost := fun η _ v t ↦
    P.runningCost η (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v t
  terminalCost := P.terminalCost

/-- Definitional unfolding of `ParametricControlProblem.zohFrozenProblem`. -/
lemma zohFrozenProblem_def (P : ParametricControlProblem n m Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    P.zohFrozenProblem N z =
      { horizon := P.horizon
        dynamics := fun _ v t ↦
          P.dynamics (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v t
        controlConstraint := P.controlConstraint
        runningCost := fun η _ v t ↦
          P.runningCost η (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v t
        terminalCost := P.terminalCost } :=
  rfl

@[simp, grind =]
lemma zohFrozenProblem_horizon (P : ParametricControlProblem n m Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    (P.zohFrozenProblem N z).horizon = P.horizon :=
  rfl

@[simp, grind =]
lemma zohFrozenProblem_dynamics (P : ParametricControlProblem n m Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (P.zohFrozenProblem N z).dynamics x v t =
      P.dynamics (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v t :=
  rfl

@[simp, grind =]
lemma zohFrozenProblem_controlConstraint (P : ParametricControlProblem n m Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    (P.zohFrozenProblem N z).controlConstraint = P.controlConstraint :=
  rfl

@[simp, grind =]
lemma zohFrozenProblem_runningCost (P : ParametricControlProblem n m Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (η : Θ) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (P.zohFrozenProblem N z).runningCost η x v t =
      P.runningCost η (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v t :=
  rfl

@[simp, grind =]
lemma zohFrozenProblem_terminalCost (P : ParametricControlProblem n m Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    (P.zohFrozenProblem N z).terminalCost = P.terminalCost :=
  rfl

/-- The **discrete zero-order-hold Bolza objective** for problem `P`, task `η`, step count `N`,
discrete states `z`, and discrete controls `u`:
`Dynamics.discreteRKSum (P.runningCostTimeFirst η) 0 P.horizon N z u + P.terminalCost η (z N)`. -/
noncomputable def discreteZOHObjective (P : ParametricControlProblem n m Θ) (η : Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Dynamics.discreteRKSum (P.runningCostTimeFirst η) 0 P.horizon N z u + P.terminalCost η (z N)

/-- Definitional unfolding of `ParametricControlProblem.discreteZOHObjective`. -/
lemma discreteZOHObjective_def (P : ParametricControlProblem n m Θ) (η : Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    P.discreteZOHObjective η N z u =
      Dynamics.discreteRKSum (P.runningCostTimeFirst η) 0 P.horizon N z u +
        P.terminalCost η (z N) :=
  rfl

@[simp, grind =]
lemma discreteZOHObjective_apply (P : ParametricControlProblem n m Θ) (η : Θ) (N : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    P.discreteZOHObjective η N z u =
      (P.horizon / (N : ℝ)) *
          ∑ k ∈ Finset.range N,
            P.runningCost η (z k) (u k) ((k : ℝ) * (P.horizon / (N : ℝ))) +
        P.terminalCost η (z N) := by
  simp [discreteZOHObjective_def]

/-- **Continuous piecewise-linear admissibility bridge for arbitrary Forward Euler sequences.**
For autonomous dynamics `f` (`∀ x v t, P.dynamics x v t = f x v`) and autonomous running cost
(`∀ x v t, P.runningCost η x v t = P.runningCost η x v 0`) on `[0, P.horizon]` (`0 < P.horizon`,
`0 < N`), any Forward Euler sequence `z` starting at `x₀` with `u k ∈ P.controlConstraint` induces
an admissible process `(Dynamics.piecewiseLinearCurve 0 P.horizon N z,
Dynamics.clampedPiecewiseConstFun 0 P.horizon N u)` for `P.zohFrozenProblem N z` with no extra
integrability assumptions. -/
theorem isAdmissibleProcess_piecewiseLinear_zoh_of_euler (P : ParametricControlProblem n m Θ)
    (η : Θ) (hT : 0 < P.horizon) {N : ℕ} (hN : 0 < N)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hf : ∀ x v t, P.dynamics x v t = f x v)
    (hL : ∀ x v t, P.runningCost η x v t = P.runningCost η x v 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin m)} (hz₀ : z 0 = x₀)
    (hu_mem : ∀ k < N, u k ∈ P.controlConstraint)
    (heuler : ∀ k < N, z (k + 1) = z k + discreteGridStep P.horizon N • f (z k) (u k)) :
    (P.zohFrozenProblem N z).IsAdmissibleProcess η x₀
      (Dynamics.piecewiseLinearCurve 0 P.horizon N z)
      (Dynamics.clampedPiecewiseConstFun 0 P.horizon N u) := by
  let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun x v ↦ P.runningCost η x v 0
  have hraw := Dynamics.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_zoh
    (f := f) (L := L) (Ω := P.controlConstraint) hT hN hz₀ hu_mem
    (fun k hk ↦ by simpa [discreteGridStep_def] using heuler k hk)
  rw [isAdmissibleProcess_def]
  have hdyn_eq : (P.zohFrozenProblem N z).dynTimeFirst =
      fun t _ v ↦ f (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v := by
    funext t _ v
    rw [dynTimeFirst_apply, zohFrozenProblem_dynamics, hf]
  have hcost_eq : (P.zohFrozenProblem N z).runningCostTimeFirst η =
      fun t _ v ↦ L (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v := by
    funext t _ v
    rw [runningCostTimeFirst_apply, zohFrozenProblem_runningCost, hL]
  rwa [hdyn_eq, hcost_eq, zohFrozenProblem_controlConstraint, zohFrozenProblem_horizon]

/-- **Continuous piecewise-linear admissibility bridge for `discreteEulerRollout`.** Given
autonomous dynamics `f` (`∀ x v t, P.dynamics x v t = f x v`), autonomous running cost
(`∀ x v t, P.runningCost η x v t = P.runningCost η x v 0`), `0 < P.horizon`, `0 < N`, and
admissible discrete controls `∀ k < N, u k ∈ P.controlConstraint`, the piecewise-linear Euler
rollout and clamped piecewise-constant control form an admissible process for
`P.zohFrozenProblem N (discreteEulerRollout f P.horizon N x₀ u)`. -/
theorem isAdmissibleProcess_piecewiseLinear_zoh (P : ParametricControlProblem n m Θ) (η : Θ)
    (hT : 0 < P.horizon) {N : ℕ} (hN : 0 < N)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hf : ∀ x v t, P.dynamics x v t = f x v)
    (hL : ∀ x v t, P.runningCost η x v t = P.runningCost η x v 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hu_mem : ∀ k < N, u k ∈ P.controlConstraint) :
    let z := discreteEulerRollout f P.horizon N x₀ u
    (P.zohFrozenProblem N z).IsAdmissibleProcess η x₀
      (Dynamics.piecewiseLinearCurve 0 P.horizon N z)
      (Dynamics.clampedPiecewiseConstFun 0 P.horizon N u) :=
  P.isAdmissibleProcess_piecewiseLinear_zoh_of_euler η hT hN f hf hL
    (discreteEulerRollout_zero f P.horizon N x₀ u) hu_mem
    (fun k _ ↦ discreteEulerRollout_succ_step f P.horizon N x₀ u k)

/-- **Exact Bolza objective bridge for the piecewise-linear ZOH transcription.** For autonomous
running cost (`∀ x v t, P.runningCost η x v t = P.runningCost η x v 0`), `0 < P.horizon`, and
`0 < N`, the continuous `objectiveFunctional` of `P.zohFrozenProblem N z` along
`(Dynamics.piecewiseLinearCurve 0 P.horizon N z,
Dynamics.clampedPiecewiseConstFun 0 P.horizon N u)` equals `P.discreteZOHObjective η N z u`. -/
theorem objectiveFunctional_piecewiseLinear_zoh (P : ParametricControlProblem n m Θ) (η : Θ)
    (hT : 0 < P.horizon) {N : ℕ} (hN : 0 < N)
    (hL : ∀ x v t, P.runningCost η x v t = P.runningCost η x v 0)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    (P.zohFrozenProblem N z).objectiveFunctional η
        (Dynamics.piecewiseLinearCurve 0 P.horizon N z)
        (Dynamics.clampedPiecewiseConstFun 0 P.horizon N u) =
      P.discreteZOHObjective η N z u := by
  let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun x v ↦ P.runningCost η x v 0
  have hbolza := Dynamics.bolzaCost_piecewiseLinearCurve_zoh L (P.terminalCost η) hT hN z u
  have hcost_eq : (P.zohFrozenProblem N z).runningCostTimeFirst η =
      fun t _ v ↦ L (Dynamics.clampedPiecewiseConstFun 0 P.horizon N z t) v := by
    funext t _ v
    rw [runningCostTimeFirst_apply, zohFrozenProblem_runningCost, hL]
  have hsum_eq : Dynamics.discreteRKSum (fun _ ↦ L) 0 P.horizon N z u =
      Dynamics.discreteRKSum (P.runningCostTimeFirst η) 0 P.horizon N z u := by
    simp only [Dynamics.discreteRKSum_apply, runningCostTimeFirst_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (hL (z k) (u k) _).symm
  rw [objectiveFunctional_def, zohFrozenProblem_horizon, zohFrozenProblem_terminalCost, hcost_eq,
    hbolza, hsum_eq, ← discreteZOHObjective_def]

end ParametricControlProblem

end DirectTranscriptionBridge

section Witnesses

/-- Non-degenerate 2D linear-quadratic steering witness exercising closed-loop Pontryagin
optimality across all initial states (`Set.univ`), piecewise-`C¹` closed-loop admissibility, and the
2-step Euler ZOH direct-transcription bridge (`P.zohFrozenProblem`). -/
theorem witness_quadraticSteering_optimalFeedback_and_zoh
    (η : EuclideanSpace ℝ (Fin 2)) :
    let P : ParametricControlProblem 2 2 (EuclideanSpace ℝ (Fin 2)) :=
      { horizon := 1
        dynamics := fun _ u _ ↦ u
        controlConstraint := Set.univ
        runningCost := fun _ _ u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
        terminalCost := fun y x ↦ (1 / 2 : ℝ) * ‖x - y‖ ^ 2 }
    let policy : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x t ↦ (1 / (2 - t)) • (η - x)
    let traj : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x₀ t ↦ x₀ + (t / 2) • (η - x₀)
    let uSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (1 / 2 : ℝ) • η
    let z := discreteEulerRollout (fun _ u ↦ u) 1 2 0 uSeq
    P.IsOptimalFeedbackPolicy η Set.univ policy traj ∧
      (P.zohFrozenProblem 2 z).IsAdmissibleProcess η 0
        (Dynamics.piecewiseLinearCurve 0 1 2 z)
        (Dynamics.clampedPiecewiseConstFun 0 1 2 uSeq) ∧
      (P.zohFrozenProblem 2 z).objectiveFunctional η
        (Dynamics.piecewiseLinearCurve 0 1 2 z)
        (Dynamics.clampedPiecewiseConstFun 0 1 2 uSeq) =
        P.discreteZOHObjective η 2 z uSeq := by
  intro P policy traj uSeq z
  have hpolicy_eq : ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      policy (traj x₀ t) t = (1 / 2 : ℝ) • (η - x₀) := fun x₀ t ht ↦ by
    have h2t : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hsub : η - traj x₀ t = ((2 - t) / 2) • (η - x₀) := by
      dsimp only [traj]
      rw [← sub_sub]
      module
    dsimp only [policy]
    rw [hsub, smul_smul]
    congr 1
    field_simp [h2t]
  refine ⟨P.isOptimalFeedbackPolicy_of_pointwise η fun x₀ _ ↦ ?_,
    P.isAdmissibleProcess_piecewiseLinear_zoh η zero_lt_one (by norm_num) (fun _ u ↦ u)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) 0 uSeq (fun _ _ ↦ Set.mem_univ _),
    P.objectiveFunctional_piecewiseLinear_zoh η zero_lt_one (by norm_num)
      (fun _ _ _ ↦ rfl) z uSeq⟩
  have hpw : TauCeti.IsPiecewiseC1On (traj x₀) 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      (contDiff_const.add ((contDiff_id.div_const 2).smul contDiff_const)).contDiffOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ ((∅ : Finset ℝ) : Set ℝ),
      HasDerivAt (traj x₀) (P.dynamics (traj x₀ t) (policy (traj x₀ t) t) t) t := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht.1
    rw [show P.dynamics (traj x₀ t) (policy (traj x₀ t) t) t = (1 / 2 : ℝ) • (η - x₀) from
      hpolicy_eq x₀ t ht_Icc]
    have hraw := (((hasDerivAt_id t).div_const 2).smul_const (η - x₀)).const_add x₀
    simpa only [traj, one_div, id_eq] using hraw
  have hcl := P.isClosedLoopTrajectory_of_isPiecewiseC1On (policy := policy) zero_le_one
    (show traj x₀ 0 = x₀ by simp [traj]) hpw hderiv
  have hL_cont : ContinuousOn
      (fun t ↦ P.runningCost η (traj x₀ t) (policy (traj x₀ t) t) t) (Set.Icc 0 1) := by
    refine (continuousOn_const (c := (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • (η - x₀)‖ ^ 2)).congr
      fun t ht ↦ ?_
    change (1 / 2 : ℝ) * ‖policy (traj x₀ t) t‖ ^ 2 = (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • (η - x₀)‖ ^ 2
    rw [hpolicy_eq x₀ t ht]
  have hadm := P.isAdmissibleProcess_of_closedLoop_of_isPiecewiseC1On zero_le_one hcl hpw
    (fun _ _ ↦ Set.mem_univ _) hL_cont
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (η - x₀)
  refine P.isOptimalProcess_of_pontryagin η zero_le_one hadm (p := fun _ ↦ -c) (p' := fun _ ↦ 0)
    (F_p := ∅) continuousOn_const intervalIntegrable_const
    (fun t _ ↦ hasDerivAt_const t (-c)) (fun t ht u _ ↦ ?_) (fun t _ y u _ ↦ ?_) (fun y ↦ ?_)
  · have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    change (1 / 2 : ℝ) * ‖closedLoopControl policy (traj x₀) t‖ ^ 2 +
        inner ℝ (-c) (closedLoopControl policy (traj x₀) t) ≤
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + inner ℝ (-c) u
    rw [closedLoopControl_apply, hpolicy_eq x₀ t ht_Icc]
    change (1 / 2 : ℝ) * ‖c‖ ^ 2 + inner ℝ (-c) c ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + inner ℝ (-c) u
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u - c‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    rw [norm_sub_sq_real] at hsq
    rw [inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq]
    linarith [real_inner_comm c u]
  · change -inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) (y - traj x₀ t) ≤
      ((1 / 2 : ℝ) * ‖u‖ ^ 2 + inner ℝ (-c) u) - ((1 / 2 : ℝ) * ‖u‖ ^ 2 + inner ℝ (-c) u)
    simp
  · change inner ℝ (-c) (y - traj x₀ 1) ≤
      (1 / 2 : ℝ) * ‖y - η‖ ^ 2 - (1 / 2 : ℝ) * ‖traj x₀ 1 - η‖ ^ 2
    have hterm : traj x₀ 1 - η = -c := by
      dsimp only [traj, c]
      rw [← sub_eq_zero]
      module
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖y - traj x₀ 1‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hsplit : y - η = (y - traj x₀ 1) + (traj x₀ 1 - η) := by abel
    rw [hsplit, norm_add_sq_real, hterm]
    linarith [real_inner_comm (y - traj x₀ 1) (-c)]

end Witnesses

end OptimalControl

end Papers.arxiv_2509_18404
