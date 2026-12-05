module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.VolterraStieltjes

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import TauCeti.Order.Interval.Finite

/-!
# Volterra Integral Optimal Control: Problem Setup, Pontryagin Functions, and Hamiltonians

This module formalizes the problem setup, admissibility and strip-regularity predicates, Stieltjes
and continuous-adjoint Pontryagin functions (`H^ℐ`, `H₀^ℐ`), maximized Hamiltonians (`ℋ^ℐ`,
`ℋ₀^ℐ`), and Section 5.3 reduction to the standard ODE Pontryagin function for Section 5
(`5-2-PMP.tex`, `5-3-Diskussion.tex`, `5-6-Arrow.tex`) of Nico Tauchnitz's monograph *Optimal
control problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `VolterraControlProblem`, `VolterraControlProblem.objective`,
  `VolterraControlProblem.IsAdmissible`, `VolterraControlProblem.IsStrongLocalMin`,
  `VolterraControlProblem.IsGlobalMin`, `VolterraControlProblem.IsLipRegularWith`,
  `VolterraControlProblem.IsLipRegular`: Volterra integral control problem data, admissibility in
  `C([t₀, t₁], E) × PC([t₀, t₁], U)`, optimality notions, and strip regularity.
* `volterraStieltjesMeasure`, `volterraPontryagin`, `volterraContinuousPontryagin`,
  `volterraHamiltonian`, `volterraContinuousHamiltonian`: Stieltjes and continuous-adjoint
  Pontryagin functions and supremum Hamiltonians.
* `volterraPontryagin_eq_integral_pwDeriv`, `volterraPontryagin_eq_volterraContinuousPontryagin`:
  `pwDeriv` representation of `H^ℐ` and agreement with `H₀^ℐ` for terminal-vanishing `p`.
* `volterraContinuousPontryagin_eq_standard_of_indep`: Section 5.3 reduction to the standard ODE
  Pontryagin function when `φ` is independent of the outer time variable `τ`.

## Source correspondence

* `5-2-PMP.tex` (lines 1–68): `VolterraControlProblem`, `volterraPontryagin`,
  `volterraContinuousPontryagin`, `volterraPontryagin_eq_volterraContinuousPontryagin`.
* `5-3-Diskussion.tex` (lines 1–32): `volterraContinuousPontryagin_eq_standard_of_indep`.
* `5-6-Arrow.tex` (lines 6–35): `volterraHamiltonian`, `volterraContinuousHamiltonian`.

## Formalization notes

* `5-2-PMP.tex` (lines 8, 14) specifies `x ∈ PC₁([t₀, t₁], ℝⁿ)` for admissible trajectories of
  the Volterra integral equation while `𝒜^ℐ_Lip` assumes only joint continuity of `φ(t, s, x, u)`
  in `t` without `∂_t φ`; `VolterraControlProblem.IsAdmissible` uses the natural continuous state
  space `ContinuousOn x (Icc t₀ t₁)` (generalizing `TauCeti.IsPiecewiseC1On`, bridged by
  `VolterraControlProblem.IsAdmissible.of_isPiecewiseC1On`).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

/-! ### Volterra Control Problem Setup, Admissibility, and Regularity -/

section ProblemSetup

/-- Data of a finite-horizon Volterra integral optimal control problem with free right endpoint
and terminal salvage functional `S`. -/
structure VolterraControlProblem (E X : Type*) where
  /-- Initial time `t₀`. -/
  t₀ : ℝ
  /-- Terminal time `t₁`. -/
  t₁ : ℝ
  /-- Prescribed initial state `x(t₀) = x₀`. -/
  x₀ : E
  /-- Control constraint set `U ⊆ X`. -/
  U : Set X
  /-- Running cost integrand `f(t, x, u)`. -/
  f : ℝ → E → X → ℝ
  /-- Volterra state kernel `φ(t, s, x, u)`. -/
  φ : ℝ → ℝ → E → X → E
  /-- Terminal salvage functional `S(x(t₁))`. -/
  S : E → ℝ

/-- Objective functional `J(x, u) = ∫_{t₀}^{t₁} f(t, x(t), u(t)) dt + S(x(t₁))`. -/
noncomputable def VolterraControlProblem.objective {E X : Type*}
    (P : VolterraControlProblem E X) (x : ℝ → E) (u : ℝ → X) : ℝ :=
  (∫ t in P.t₀..P.t₁, P.f t (x t) (u t)) + P.S (x P.t₁)

/-- Unapplied definitional unfolding of `VolterraControlProblem.objective`. -/
lemma VolterraControlProblem.objective_def {E X : Type*} (P : VolterraControlProblem E X) :
    P.objective = fun x u ↦ (∫ t in P.t₀..P.t₁, P.f t (x t) (u t)) + P.S (x P.t₁) := by
  rfl

/-- Evaluation formula for `VolterraControlProblem.objective`. -/
@[simp, grind =]
lemma VolterraControlProblem.objective_apply {E X : Type*} (P : VolterraControlProblem E X)
    (x : ℝ → E) (u : ℝ → X) :
    P.objective x u = (∫ t in P.t₀..P.t₁, P.f t (x t) (u t)) + P.S (x P.t₁) := by
  rfl

/-- Admissibility of `(x, u) ∈ C([t₀, t₁], E) × PC([t₀, t₁], U)` for `P`: `t₀ < t₁`, `x` is
continuous on `[t₀, t₁]`, `u` is piecewise continuous on `[t₀, t₁]` taking values in `P.U`, and
`x(t) = x₀ + ∫_{t₀}^t φ(t, s, x(s), u(s)) ds` for all `t ∈ [t₀, t₁]`. -/
def VolterraControlProblem.IsAdmissible {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (P : VolterraControlProblem E X) (x : ℝ → E) (u : ℝ → X) : Prop :=
  P.t₀ < P.t₁ ∧ ContinuousOn x (Icc P.t₀ P.t₁) ∧ IsPiecewiseContinuousOn u P.t₀ P.t₁ ∧
  MapsTo u (Icc P.t₀ P.t₁) P.U ∧
  ∀ t ∈ Icc P.t₀ P.t₁, x t = P.x₀ + ∫ s in P.t₀..t, P.φ t s (x s) (u s)

/-- Definitional unfolding of `VolterraControlProblem.IsAdmissible`. -/
lemma VolterraControlProblem.isAdmissible_def {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x : ℝ → E) (u : ℝ → X) :
    P.IsAdmissible x u =
      (P.t₀ < P.t₁ ∧ ContinuousOn x (Icc P.t₀ P.t₁) ∧ IsPiecewiseContinuousOn u P.t₀ P.t₁ ∧
       MapsTo u (Icc P.t₀ P.t₁) P.U ∧
       ∀ t ∈ Icc P.t₀ P.t₁, x t = P.x₀ + ∫ s in P.t₀..t, P.φ t s (x s) (u s)) := by
  rfl

/-- Equivalence characterization of `VolterraControlProblem.IsAdmissible`. -/
@[simp, grind =]
lemma VolterraControlProblem.isAdmissible_iff {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x : ℝ → E) (u : ℝ → X) :
    P.IsAdmissible x u ↔
      P.t₀ < P.t₁ ∧ ContinuousOn x (Icc P.t₀ P.t₁) ∧ IsPiecewiseContinuousOn u P.t₀ P.t₁ ∧
      MapsTo u (Icc P.t₀ P.t₁) P.U ∧
      ∀ t ∈ Icc P.t₀ P.t₁, x t = P.x₀ + ∫ s in P.t₀..t, P.φ t s (x s) (u s) := by
  exact Iff.rfl

/-- Any piecewise-`C¹` state solving the Volterra integral equation is admissible. -/
theorem VolterraControlProblem.IsAdmissible.of_isPiecewiseC1On {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x : ℝ → E} {u : ℝ → X}
    (ht : P.t₀ < P.t₁) (hx : TauCeti.IsPiecewiseC1On x P.t₀ P.t₁)
    (hu : IsPiecewiseContinuousOn u P.t₀ P.t₁) (hu_mem : MapsTo u (Icc P.t₀ P.t₁) P.U)
    (heq : ∀ t ∈ Icc P.t₀ P.t₁, x t = P.x₀ + ∫ s in P.t₀..t, P.φ t s (x s) (u s)) :
    P.IsAdmissible x u :=
  ⟨ht, uIcc_of_le ht.le ▸ hx.continuousOn, hu, hu_mem, heq⟩

/-- Every admissible pair witnesses nonemptiness of the control set `P.U`. -/
theorem VolterraControlProblem.IsAdmissible.controlSet_nonempty {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x : ℝ → E} {u : ℝ → X} (h : P.IsAdmissible x u) :
    P.U.Nonempty :=
  ⟨u P.t₀, h.2.2.2.1 (left_mem_Icc.mpr h.1.le)⟩

/-- Every admissible trajectory satisfies `x(t₀) = P.x₀`. -/
theorem VolterraControlProblem.IsAdmissible.initial_eq {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x : ℝ → E} {u : ℝ → X} (h : P.IsAdmissible x u) :
    x P.t₀ = P.x₀ := by
  simpa using h.2.2.2.2 P.t₀ (left_mem_Icc.mpr h.1.le)

/-- Strong local minimum: `(x_*, u_*)` is admissible and minimizes `P.objective` among all
admissible pairs `(x, u)` with `sup_{t ∈ [t₀, t₁]} ‖x(t) - x_*(t)‖ < ε`. -/
def VolterraControlProblem.IsStrongLocalMin {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (u_star : ℝ → X) : Prop :=
  P.IsAdmissible x_star u_star ∧ ∃ ε > 0, ∀ x u, P.IsAdmissible x u →
    (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < ε) → P.objective x_star u_star ≤ P.objective x u

/-- Definitional unfolding of `VolterraControlProblem.IsStrongLocalMin`. -/
lemma VolterraControlProblem.isStrongLocalMin_def {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (u_star : ℝ → X) :
    P.IsStrongLocalMin x_star u_star =
      (P.IsAdmissible x_star u_star ∧ ∃ ε > 0, ∀ x u, P.IsAdmissible x u →
        (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < ε) →
        P.objective x_star u_star ≤ P.objective x u) := by
  rfl

/-- Equivalence characterization of `VolterraControlProblem.IsStrongLocalMin`. -/
@[simp, grind =]
lemma VolterraControlProblem.isStrongLocalMin_iff {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (u_star : ℝ → X) :
    P.IsStrongLocalMin x_star u_star ↔
      P.IsAdmissible x_star u_star ∧ ∃ ε > 0, ∀ x u, P.IsAdmissible x u →
        (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < ε) →
        P.objective x_star u_star ≤ P.objective x u := by
  exact Iff.rfl

/-- Global minimum over all admissible pairs `(x, u)`. -/
def VolterraControlProblem.IsGlobalMin {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (u_star : ℝ → X) : Prop :=
  P.IsAdmissible x_star u_star ∧ ∀ x u, P.IsAdmissible x u →
    P.objective x_star u_star ≤ P.objective x u

/-- Definitional unfolding of `VolterraControlProblem.IsGlobalMin`. -/
lemma VolterraControlProblem.isGlobalMin_def {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (u_star : ℝ → X) :
    P.IsGlobalMin x_star u_star =
      (P.IsAdmissible x_star u_star ∧ ∀ x u, P.IsAdmissible x u →
        P.objective x_star u_star ≤ P.objective x u) := by
  rfl

/-- Equivalence characterization of `VolterraControlProblem.IsGlobalMin`. -/
@[simp, grind =]
lemma VolterraControlProblem.isGlobalMin_iff {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (u_star : ℝ → X) :
    P.IsGlobalMin x_star u_star ↔
      P.IsAdmissible x_star u_star ∧ ∀ x u, P.IsAdmissible x u →
        P.objective x_star u_star ≤ P.objective x u := by
  exact Iff.rfl

/-- Every global minimum is a strong local minimum. -/
theorem VolterraControlProblem.IsGlobalMin.isStrongLocalMin {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {P : VolterraControlProblem E X}
    {x_star : ℝ → E} {u_star : ℝ → X} (h : P.IsGlobalMin x_star u_star) :
    P.IsStrongLocalMin x_star u_star :=
  ⟨h.1, 1, zero_lt_one, fun x u hadm _ ↦ h.2 x u hadm⟩

/-- Strip regularity `𝒜^ℐ_Lip` with explicit radius `γ > 0`: `f(s, x, u)` and `φ(t, s, x, u)`
are jointly continuous and continuously Fréchet differentiable in `x` on
`{(t, s, x, u) | t, s ∈ [t₀, t₁], ‖x - x_*(s)‖ < γ}`, and `S` is `C¹` at `x_*(t₁)`. -/
def VolterraControlProblem.IsLipRegularWith {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (γ : ℝ) : Prop :=
  0 < γ ∧
  ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2)
    {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
  ContinuousOn (fun q : ℝ × ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2.1 q.2.2.2)
    {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ} ∧
  (∀ s ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star s‖ < γ → ∀ u : X,
    DifferentiableAt ℝ (fun y ↦ P.f s y u) x ∧
    ∀ t ∈ Icc P.t₀ P.t₁, DifferentiableAt ℝ (fun y ↦ P.φ t s y u) x) ∧
  ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
    {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
  ContinuousOn (fun q : ℝ × ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 q.2.1 y q.2.2.2) q.2.2.1)
    {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ} ∧
  ContDiffAt ℝ 1 P.S (x_star P.t₁)

/-- Definitional unfolding of `VolterraControlProblem.IsLipRegularWith`. -/
lemma VolterraControlProblem.isLipRegularWith_def {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (γ : ℝ) :
    P.IsLipRegularWith x_star γ =
      (0 < γ ∧
      ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2.1 q.2.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ} ∧
      (∀ s ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star s‖ < γ → ∀ u : X,
        DifferentiableAt ℝ (fun y ↦ P.f s y u) x ∧
        ∀ t ∈ Icc P.t₀ P.t₁, DifferentiableAt ℝ (fun y ↦ P.φ t s y u) x) ∧
      ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn
        (fun q : ℝ × ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 q.2.1 y q.2.2.2) q.2.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ} ∧
      ContDiffAt ℝ 1 P.S (x_star P.t₁)) := by
  rfl

/-- Equivalence characterization of `VolterraControlProblem.IsLipRegularWith`. -/
@[simp, grind =]
lemma VolterraControlProblem.isLipRegularWith_iff {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X)
    (x_star : ℝ → E) (γ : ℝ) :
    P.IsLipRegularWith x_star γ ↔
      0 < γ ∧
      ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2.1 q.2.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ} ∧
      (∀ s ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star s‖ < γ → ∀ u : X,
        DifferentiableAt ℝ (fun y ↦ P.f s y u) x ∧
        ∀ t ∈ Icc P.t₀ P.t₁, DifferentiableAt ℝ (fun y ↦ P.φ t s y u) x) ∧
      ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn
        (fun q : ℝ × ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 q.2.1 y q.2.2.2) q.2.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ} ∧
      ContDiffAt ℝ 1 P.S (x_star P.t₁) := by
  exact Iff.rfl

/-- Strip regularity `𝒜^ℐ_Lip` around `x_*`: existence of `γ > 0` satisfying
`IsLipRegularWith`. -/
def VolterraControlProblem.IsLipRegular {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (P : VolterraControlProblem E X) (x_star : ℝ → E) : Prop :=
  ∃ γ : ℝ, P.IsLipRegularWith x_star γ

/-- Definitional unfolding of `VolterraControlProblem.IsLipRegular`. -/
lemma VolterraControlProblem.isLipRegular_def {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X) (x_star : ℝ → E) :
    P.IsLipRegular x_star = ∃ γ : ℝ, P.IsLipRegularWith x_star γ := by
  rfl

/-- Equivalence characterization of `VolterraControlProblem.IsLipRegular`. -/
@[simp, grind =]
lemma VolterraControlProblem.isLipRegular_iff {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : VolterraControlProblem E X) (x_star : ℝ → E) :
    P.IsLipRegular x_star ↔ ∃ γ : ℝ, P.IsLipRegularWith x_star γ := by
  exact Iff.rfl

end ProblemSetup

/-! ### Stieltjes and Continuous-Adjoint Pontryagin Functions and Hamiltonians -/

section PontryaginAndHamiltonian

/-- Finite-horizon vector measure induced by `p : ℝ → E` on `[a, b]` when `a ≤ b` and `p` has
bounded variation on `[a, b]` (defaulting to `0` outside that domain). -/
noncomputable def volterraStieltjesMeasure {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] (p : ℝ → E) (a b : ℝ) : VectorMeasure ℝ E :=
  @dite _ (a ≤ b ∧ BoundedVariationOn p (Icc a b)) (Classical.propDecidable _)
    (fun h ↦ h.2.vectorMeasureIcc h.1) (fun _ ↦ 0)

/-- Definitional unfolding of `volterraStieltjesMeasure`. -/
lemma volterraStieltjesMeasure_def {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] (p : ℝ → E) (a b : ℝ) :
    volterraStieltjesMeasure p a b =
      @dite _ (a ≤ b ∧ BoundedVariationOn p (Icc a b)) (Classical.propDecidable _)
        (fun h ↦ h.2.vectorMeasureIcc h.1) (fun _ ↦ 0) := by
  rfl

/-- On `[a, b]` (`a ≤ b`), `volterraStieltjesMeasure p a b` equals the canonical `TauCeti`
bounded-variation Stieltjes measure of `hp : IsPiecewiseC1HalfOpen p a b`. -/
lemma volterraStieltjesMeasure_eq_of_isPiecewiseC1HalfOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ → E} {a b : ℝ}
    (hp : IsPiecewiseC1HalfOpen p a b) (hab : a ≤ b) :
    volterraStieltjesMeasure p a b = (hp.boundedVariationOn hab).vectorMeasureIcc hab := by
  have h : a ≤ b ∧ BoundedVariationOn p (Icc a b) := ⟨hab, hp.boundedVariationOn hab⟩
  rw [volterraStieltjesMeasure_def, dite_eq_left h]

/-- Unadulterated Stieltjes Pontryagin function
`H^ℐ(t, x, u, p) = -∫_{t}^{t₁} ⟨φ(τ, t, x, u), dp(τ)⟩ - f(t, x, u)`. -/
noncomputable def volterraPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : VolterraControlProblem E X)
    (t : ℝ) (x : E) (u : X) (p : ℝ → E) : ℝ :=
  -(∫ᵛ τ in Ioc t P.t₁, P.φ τ t x u ∂[innerSL ℝ; volterraStieltjesMeasure p P.t₀ P.t₁]) -
    P.f t x u

/-- Unapplied definitional unfolding of `volterraPontryagin`. -/
lemma volterraPontryagin_def {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : VolterraControlProblem E X) :
    volterraPontryagin P = fun t x u p ↦
      -(∫ᵛ τ in Ioc t P.t₁,
          P.φ τ t x u ∂[innerSL ℝ; volterraStieltjesMeasure p P.t₀ P.t₁]) -
        P.f t x u := by
  rfl

/-- Evaluation formula for `volterraPontryagin`. -/
@[simp, grind =]
lemma volterraPontryagin_apply {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : VolterraControlProblem E X)
    (t : ℝ) (x : E) (u : X) (p : ℝ → E) :
    volterraPontryagin P t x u p =
      -(∫ᵛ τ in Ioc t P.t₁,
          P.φ τ t x u ∂[innerSL ℝ; volterraStieltjesMeasure p P.t₀ P.t₁]) -
        P.f t x u := by
  rfl

/-- Continuous-adjoint Volterra Pontryagin function
`H₀^ℐ(t, x, u, p) = -∫_{t}^{t₁} ⟨φ(τ, t, x, u), ṗ(τ)⟩ dτ + ⟨φ(t₁, t, x, u), p(t₁)⟩ - f(t, x, u)`.
-/
noncomputable def volterraContinuousPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : VolterraControlProblem E X)
    (t : ℝ) (x : E) (u : X) (p : ℝ → E) : ℝ :=
  -(∫ τ in t..P.t₁, ⟪P.φ τ t x u, pwDeriv p P.t₁ τ⟫_ℝ) +
    ⟪P.φ P.t₁ t x u, p P.t₁⟫_ℝ - P.f t x u

/-- Unapplied definitional unfolding of `volterraContinuousPontryagin`. -/
lemma volterraContinuousPontryagin_def {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : VolterraControlProblem E X) :
    volterraContinuousPontryagin P = fun t x u p ↦
      -(∫ τ in t..P.t₁, ⟪P.φ τ t x u, pwDeriv p P.t₁ τ⟫_ℝ) +
        ⟪P.φ P.t₁ t x u, p P.t₁⟫_ℝ - P.f t x u := by
  rfl

/-- Evaluation formula for `volterraContinuousPontryagin`. -/
@[simp, grind =]
lemma volterraContinuousPontryagin_apply {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : VolterraControlProblem E X)
    (t : ℝ) (x : E) (u : X) (p : ℝ → E) :
    volterraContinuousPontryagin P t x u p =
      -(∫ τ in t..P.t₁, ⟪P.φ τ t x u, pwDeriv p P.t₁ τ⟫_ℝ) +
        ⟪P.φ P.t₁ t x u, p P.t₁⟫_ℝ - P.f t x u := by
  rfl

/-- Maximized Stieltjes Hamiltonian `ℋ^ℐ(t, x, p) = sup_{u ∈ U} H^ℐ(t, x, u, p)`. -/
noncomputable def volterraHamiltonian {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : VolterraControlProblem E X)
    (t : ℝ) (x : E) (p : ℝ → E) : ℝ :=
  sSup ((fun u ↦ volterraPontryagin P t x u p) '' P.U)

/-- Unapplied definitional unfolding of `volterraHamiltonian`. -/
lemma volterraHamiltonian_def {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : VolterraControlProblem E X) :
    volterraHamiltonian P = fun t x p ↦
      sSup ((fun u ↦ volterraPontryagin P t x u p) '' P.U) := by
  rfl

/-- Evaluation formula for `volterraHamiltonian`. -/
@[simp, grind =]
lemma volterraHamiltonian_apply {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : VolterraControlProblem E X) (t : ℝ) (x : E) (p : ℝ → E) :
    volterraHamiltonian P t x p = sSup ((fun u ↦ volterraPontryagin P t x u p) '' P.U) := by
  rfl

/-- Maximized continuous-adjoint Hamiltonian `ℋ₀^ℐ(t, x, p) = sup_{u ∈ U} H₀^ℐ(t, x, u, p)`. -/
noncomputable def volterraContinuousHamiltonian {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : VolterraControlProblem E X)
    (t : ℝ) (x : E) (p : ℝ → E) : ℝ :=
  sSup ((fun u ↦ volterraContinuousPontryagin P t x u p) '' P.U)

/-- Unapplied definitional unfolding of `volterraContinuousHamiltonian`. -/
lemma volterraContinuousHamiltonian_def {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : VolterraControlProblem E X) :
    volterraContinuousHamiltonian P = fun t x p ↦
      sSup ((fun u ↦ volterraContinuousPontryagin P t x u p) '' P.U) := by
  rfl

/-- Evaluation formula for `volterraContinuousHamiltonian`. -/
@[simp, grind =]
lemma volterraContinuousHamiltonian_apply {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : VolterraControlProblem E X) (t : ℝ) (x : E) (p : ℝ → E) :
    volterraContinuousHamiltonian P t x p =
      sSup ((fun u ↦ volterraContinuousPontryagin P t x u p) '' P.U) := by
  rfl

/-- Stieltjes-to-`pwDeriv` representation of `volterraPontryagin P t x u p` for
`p ∈ PC₁([t₀, t₁), E)` (`t₀ < t₁`) and `t ∈ [t₀, t₁]`. -/
theorem volterraPontryagin_eq_integral_pwDeriv {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {P : VolterraControlProblem E X}
    {p : ℝ → E} {t : ℝ} {x : E} {u : X} (ht01 : P.t₀ < P.t₁)
    (hp : IsPiecewiseC1HalfOpen p P.t₀ P.t₁) (ht : t ∈ Icc P.t₀ P.t₁)
    (hφ : ContinuousOn (fun τ ↦ P.φ τ t x u) (Icc P.t₀ P.t₁)) :
    volterraPontryagin P t x u p =
      -(∫ τ in t..P.t₁, ⟪P.φ τ t x u, pwDeriv p P.t₁ τ⟫_ℝ) -
        (if t < P.t₁ then ⟪P.φ P.t₁ t x u, p P.t₁ - Function.leftLim p P.t₁⟫_ℝ else 0) -
        P.f t x u := by
  rw [volterraPontryagin_apply, volterraStieltjesMeasure_eq_of_isPiecewiseC1HalfOpen hp ht01.le,
    stieltjes_inner_Ioc_eq_ite (isPiecewiseContinuousOn_of_continuousOn hφ) hp ht01 ht]
  ring

/-- On `[t₀, t₁)`, if `p` agrees with a continuous `PC₁([t₀, t₁], E)` extension `p₀` and vanishes
at `t₁`, then `volterraPontryagin P t x u p = volterraContinuousPontryagin P t x u p₀`. -/
theorem volterraPontryagin_eq_volterraContinuousPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {P : VolterraControlProblem E X}
    {p p₀ : ℝ → E} {t : ℝ} {x : E} {u : X} (ht01 : P.t₀ < P.t₁)
    (hp₀ : TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁) (heq : EqOn p p₀ (Ico P.t₀ P.t₁))
    (hp_end : p P.t₁ = 0) (ht : t ∈ Ico P.t₀ P.t₁)
    (hφ : ContinuousOn (fun τ ↦ P.φ τ t x u) (Icc P.t₀ P.t₁)) :
    volterraPontryagin P t x u p = volterraContinuousPontryagin P t x u p₀ := by
  have hp : IsPiecewiseC1HalfOpen p P.t₀ P.t₁ := ⟨p₀, hp₀, heq⟩
  rw [volterraPontryagin_eq_integral_pwDeriv ht01 hp (Ico_subset_Icc_self ht) hφ,
    ite_eq_left ht.2, hp_end, zero_sub, IsPiecewiseC1HalfOpen.leftLim_eq_of_witness ht01 hp₀ heq,
    inner_neg_right, sub_neg_eq_add]
  have hint_eq : ∫ τ in t..P.t₁, ⟪P.φ τ t x u, pwDeriv p P.t₁ τ⟫_ℝ =
      ∫ τ in t..P.t₁, ⟪P.φ τ t x u, pwDeriv p₀ P.t₁ τ⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := IsPiecewiseC1HalfOpen.pwDeriv_ae_eq heq
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
    filter_upwards [hae] with τ hτ hmem
    rw [uIoc_of_le ht.2.le] at hmem
    rw [hτ ⟨ht.1.trans_lt hmem.1, hmem.2⟩]
  rw [hint_eq, volterraContinuousPontryagin_apply]

private lemma intervalIntegral_pwDeriv_eq_sub_pc1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ → E} {a b u v : ℝ}
    (hp : TauCeti.IsPiecewiseC1On p a b) (hab : a ≤ b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ τ in u..v, pwDeriv p b τ = p v - p u := by
  wlog huv : u ≤ v generalizing u v
  · rw [intervalIntegral.integral_symm, this hv hu (le_of_not_ge huv), neg_sub]
  obtain ⟨F, _, hF⟩ := exists_finset_pwDeriv_eq_deriv hp hab
  have hint_pw : IntervalIntegrable (pwDeriv p b) volume u v :=
    (isPiecewiseContinuousOn_pwDeriv hp hab).intervalIntegrable hab |>.mono_set
      (uIcc_subset_uIcc (uIcc_of_le hab ▸ hu) (uIcc_of_le hab ▸ hv))
  have hcongr : ∫ τ in u..v, pwDeriv p b τ = ∫ τ in u..v, deriv p τ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ τ ∂volume, τ ∉ ((F : Set ℝ) ∪ {a, b}) :=
      compl_mem_ae_iff.mpr (by simpa using
        (F.finite_toSet.union (Set.toFinite {a, b})).measure_zero volume)
    filter_upwards [hae] with τ hnot hmem
    have hτ_Icc : τ ∈ Icc a b :=
      (uIcc_of_le hab ▸ uIcc_subset_uIcc (uIcc_of_le hab ▸ hu) (uIcc_of_le hab ▸ hv))
        (uIoc_subset_uIcc hmem)
    have hτ_Ioo : τ ∈ Ioo a b := ⟨hτ_Icc.1.lt_of_ne' fun h ↦ hnot (Or.inr (Or.inl h)),
      hτ_Icc.2.lt_of_ne fun h ↦ hnot (Or.inr (Or.inr h))⟩
    exact (hF τ ⟨hτ_Ioo, fun h ↦ hnot (Or.inl h)⟩).2
  rw [hcongr]
  obtain ⟨pp, _, hpC1⟩ := hp.exists_breakpoints
  rw [uIcc_of_le hab] at hpC1
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := pp) (s := Icc a b)
    (Q := fun c d ↦ ∫ τ in c..d, deriv p τ = p d - p c)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h1 h2 ↦ ?_) huv
    (Icc_subset_Icc hu.1 hv.2)
  · have hC1_cd := hpC1 c d hsub hdisj
    have hdiff : ∀ τ ∈ uIoo c d, DifferentiableAt ℝ p τ := fun τ hτ ↦ by
      rw [uIoo_of_le hcd] at hτ
      exact (hC1_cd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hτ.1 hτ.2)
    have hint_cd : IntervalIntegrable (deriv p) volume c d :=
      hp.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr hcd))
        (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr hcd)))
    exact intervalIntegral.integral_deriv_eq_sub_uIoo (uIcc_of_le hcd ▸ hC1_cd.continuousOn)
      hdiff hint_cd
  · have h1_int := hp.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr (hcm.trans hmd)))
      (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩))
    have h2_int := hp.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)
      (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr (hcm.trans hmd))))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int, h1, h2]
    abel

/-- **Section 5.3 reduction of `H₀^ℐ` to `H^𝒮`**: when `φ(τ, t, x, u) = φ₀(t, x, u)` does not
depend on `τ` for `τ ∈ [t₀, t₁]` and `p ∈ PC₁([t₀, t₁], E)`, the continuous-adjoint Volterra
Pontryagin function reduces to `⟪p t, φ₀ t x u⟫_ℝ - P.f t x u`. -/
theorem volterraContinuousPontryagin_eq_standard_of_indep {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {P : VolterraControlProblem E X}
    {φ₀ : ℝ → E → X → E} {p : ℝ → E} {t : ℝ} {x : E} {u : X}
    (ht01 : P.t₀ ≤ P.t₁) (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁) (ht : t ∈ Icc P.t₀ P.t₁)
    (hφ : ∀ τ ∈ Icc P.t₀ P.t₁, P.φ τ t x u = φ₀ t x u) :
    volterraContinuousPontryagin P t x u p = ⟪p t, φ₀ t x u⟫_ℝ - P.f t x u := by
  have hint : IntervalIntegrable (pwDeriv p P.t₁) volume t P.t₁ :=
    (isPiecewiseContinuousOn_pwDeriv hp ht01).intervalIntegrable ht01 |>.mono_set
      (uIcc_subset_uIcc (uIcc_of_le ht01 ▸ ht) (uIcc_of_le ht01 ▸ right_mem_Icc.mpr ht01))
  have hcongr : ∫ τ in t..P.t₁, ⟪P.φ τ t x u, pwDeriv p P.t₁ τ⟫_ℝ =
      ∫ τ in t..P.t₁, ⟪φ₀ t x u, pwDeriv p P.t₁ τ⟫_ℝ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_Icc : τ ∈ Icc P.t₀ P.t₁ :=
      (uIcc_of_le ht01 ▸ uIcc_subset_uIcc (uIcc_of_le ht01 ▸ ht)
        (uIcc_of_le ht01 ▸ right_mem_Icc.mpr ht01)) hτ
    rw [hφ τ hτ_Icc]
  have hlin : ∫ τ in t..P.t₁, ⟪φ₀ t x u, pwDeriv p P.t₁ τ⟫_ℝ =
      ⟪φ₀ t x u, ∫ τ in t..P.t₁, pwDeriv p P.t₁ τ⟫_ℝ :=
    (InnerProductSpace.toDual ℝ E (φ₀ t x u)).intervalIntegral_comp_comm hint
  rw [volterraContinuousPontryagin_apply, hcongr, hlin,
    intervalIntegral_pwDeriv_eq_sub_pc1 hp ht01 ht (right_mem_Icc.mpr ht01),
    hφ P.t₁ (right_mem_Icc.mpr ht01), inner_sub_right, real_inner_comm (p t) (φ₀ t x u)]
  ring

end PontryaginAndHamiltonian

end Papers.arxiv_2503_07134
