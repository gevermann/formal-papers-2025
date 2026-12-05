module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Shimane, Purnanand Elango, Avishai
   Weiss, "Multi-Vehicle Guidance for Formation Flight on Libration Point Orbits",
   arXiv:2509.14730, https://arxiv.org/abs/2509.14730v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RodriguesRotation
public import PaperLib.Optimization.Control.Controllability.TimeVarying
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2509_14730.Dynamics
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Normed

/-!
# Sequential Convex Programming with Augmented Lagrangian and Gates' Error Model

This module formalizes the `SCvx*` augmented-Lagrangian sequential convex programming (SCP)
subproblem structure (Section 4.3 of `arXiv:2509.14730v1`) and the recursive Monte Carlo
simulation setup with Gates' maneuver execution error model (Section 5 of `arXiv:2509.14730v1`).

## Main declarations

- `AugmentedLagrangianSCP.IsStateTransitionMatrix`,
  `AugmentedLagrangianSCP.isStateTransitionMatrix_stateTransitionMatrix`,
  `AugmentedLagrangianSCP.expStateTransitionMatrix`,
  `AugmentedLagrangianSCP.expStateTransitionMatrix_eq_stateTransitionMatrix`,
  `AugmentedLagrangianSCP.expStateTransitionMatrix_self`,
  `AugmentedLagrangianSCP.hasDerivAt_expStateTransitionMatrix`,
  `AugmentedLagrangianSCP.isStateTransitionMatrix_expStateTransitionMatrix`,
  `AugmentedLagrangianSCP.expStateTransitionMatrix_mul_comp`:
  time-varying linear variational initial value problem $\dot{\boldsymbol{\Phi}}(t, t_0) =
  \boldsymbol{A}(t)\boldsymbol{\Phi}(t, t_0)$, $\boldsymbol{\Phi}(t_0, t_0) = \boldsymbol{I}$,
  its full time-varying solution via `Matrix.stateTransitionMatrix`, and its exact
  matrix-exponential specialization $\exp((t - t_k)\boldsymbol{A}_k)$ for autonomous
  (frozen-Jacobian) segments.
- `AugmentedLagrangianSCP.linearizationDefect`,
  `AugmentedLagrangianSCP.SatisfiesLinearizedDynamics`,
  `AugmentedLagrangianSCP.InTrustRegion`,
  `AugmentedLagrangianSCP.satisfiesLinearizedDynamics_reference`,
  `AugmentedLagrangianSCP.satisfiesLinearizedDynamics_reference_zero`,
  `AugmentedLagrangianSCP.satisfiesLinearizedDynamics_reference_ne_zero_of_omitted_impulse`,
  `AugmentedLagrangianSCP.exists_virtualControl_completion`,
  `AugmentedLagrangianSCP.existsUnique_virtualControl_completion`,
  `AugmentedLagrangianSCP.existsUnique_virtualControl_completion_inTrustRegion`:
  affine shooting linearization, reference defect consistency, impulse-omission counterexample,
  and unique virtual-control completion eliminating artificial infeasibility for arbitrary
  trajectories (and under trust-region constraints).
- `AugmentedLagrangianSCP.augmentedPenalty`,
  `AugmentedLagrangianSCP.augmentedPenalty_ge_neg_quad`,
  `AugmentedLagrangianSCP.augmentedPenalty_eq_neg_quad_at_minimizer`,
  `AugmentedLagrangianSCP.exists_augmentedPenalty_neg`,
  `AugmentedLagrangianSCP.augmentedPenalty_benchmark_neg_witness`,
  `AugmentedLagrangianSCP.convexOn_augmentedPenalty`:
  quadratic-linear Augmented Lagrangian penalty function, sharp global quadratic lower bound,
  disproof of nonnegativity $P(\cdot) \ge 0$, benchmark negative witness, and convexity for
  $w \ge 0$.
- `AugmentedLagrangianSCP.initialOffsetZero`,
  `AugmentedLagrangianSCP.initialOffsetOne`,
  `AugmentedLagrangianSCP.norm_initialOffset_sub`: two-spacecraft
  nominal initial separation offset of $1.5\,\Delta r_{\min}$.
- `AugmentedLagrangianSCP.rodriguesMatrix`,
  `AugmentedLagrangianSCP.rodriguesMatrix_eq_rodrigues_of_norm_one`,
  `AugmentedLagrangianSCP.rodriguesMatrix_mem_specialOrthogonalGroup`,
  `AugmentedLagrangianSCP.gatesExecutedManeuver`,
  `AugmentedLagrangianSCP.norm_gatesExecutedManeuver`:
  Rodrigues rotation matrix constructed with `TauCeti.crossProductMatrix`, equivalence with
  canonical `Matrix.rodrigues` on unit axes, membership in $\mathrm{SO}(3)$ for every unit
  rotation axis and angle, axis invariance, and Euclidean norm preservation under Gates'
  maneuver execution error model.

## Source correspondence

- `main.tex`, Section 4.3
  (`\label{eq:linearized_dynamics_contraints}`,
  lines 745–809): `IsStateTransitionMatrix`, `isStateTransitionMatrix_stateTransitionMatrix`,
  `expStateTransitionMatrix`, `expStateTransitionMatrix_eq_stateTransitionMatrix`,
  `expStateTransitionMatrix_self`, `hasDerivAt_expStateTransitionMatrix`,
  `isStateTransitionMatrix_expStateTransitionMatrix`, `expStateTransitionMatrix_mul_comp`,
  `linearizationDefect`, `SatisfiesLinearizedDynamics`, `InTrustRegion`,
  `satisfiesLinearizedDynamics_reference`, `satisfiesLinearizedDynamics_reference_zero`,
  `satisfiesLinearizedDynamics_reference_ne_zero_of_omitted_impulse`,
  `exists_virtualControl_completion`, `existsUnique_virtualControl_completion`,
  `existsUnique_virtualControl_completion_inTrustRegion`,
  `augmentedPenalty`, `augmentedPenalty_ge_neg_quad`,
  `augmentedPenalty_eq_neg_quad_at_minimizer`, `exists_augmentedPenalty_neg`,
  `augmentedPenalty_benchmark_neg_witness`, `convexOn_augmentedPenalty`.
- `main.tex`, Section 5 (lines 831–870): `initialOffsetZero`,
  `initialOffsetOne`, `norm_initialOffset_sub`, `rodriguesMatrix`,
  `rodriguesMatrix_eq_rodrigues_of_norm_one`, `rodriguesMatrix_mem_specialOrthogonalGroup`,
  `gatesExecutedManeuver`, `norm_gatesExecutedManeuver`.

## Formalization Notes

- In `main.tex` (line 805), the Augmented Lagrangian penalty sum is
  written from $k = 1$ to $N - 1$, whereas the shooting intervals and virtual controls
  $\boldsymbol{\xi}_k$ are indexed over $k \in \mathcal{K} \setminus \{N - 1\} = \{0, \ldots,
  N - 2\}$ (line 759); this module indexes the sum consistently over `Fin (N - 1)`.
- In `main.tex` (lines 802–808), the Augmented Lagrangian penalty
  is stated to satisfy $P(\cdot) \ge 0$ for $\boldsymbol{\lambda}_k \in \mathbb{R}^{6M + q}$ and
  $w \ge 0$; this is false whenever $K \ge 1$ and $n \ge 1$ (`exists_augmentedPenalty_neg`,
  with a concrete benchmark witness in `augmentedPenalty_benchmark_neg_witness`), and the sharp
  global lower bound for $w > 0$ is $-\frac{1}{2w} \sum_k \|\boldsymbol{\lambda}_k\|_2^2$
  (`augmentedPenalty_ge_neg_quad`, `augmentedPenalty_eq_neg_quad_at_minimizer`).
- In `main.tex` (lines 789–791), the propagated reference state
  $\bar{\boldsymbol{X}}^{\mathrm{aug},(i)}_{k+1,k}$ omits the impulsive maneuver increment
  $\boldsymbol{B}\bar{\boldsymbol{u}}_k$ present in the linearized shooting defect; whenever
  $\boldsymbol{B}\bar{\boldsymbol{u}}_k \ne 0$, omitting this increment breaks zero-virtual-control
  consistency at a nonlinearly feasible reference trajectory
  (`satisfiesLinearizedDynamics_reference_ne_zero_of_omitted_impulse`).
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace

namespace Papers.arxiv_2509_14730

namespace AugmentedLagrangianSCP

/-! ### State-Transition Matrix and Variational Initial Value Problem -/

section StateTransition

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Predicate characterizing a matrix-valued state-transition kernel $\boldsymbol{\Phi}(t, t_0)$
solving the time-varying linear variational initial value problem
$\dot{\boldsymbol{\Phi}}(t, t_0) = \boldsymbol{A}(t)\boldsymbol{\Phi}(t, t_0)$,
$\boldsymbol{\Phi}(t_0, t_0) = \boldsymbol{I}$. -/
def IsStateTransitionMatrix (A : ℝ → Matrix d d ℝ) (Φ : ℝ → ℝ → Matrix d d ℝ) (t₀ : ℝ) : Prop :=
  Φ t₀ t₀ = 1 ∧ ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s t₀) (A t * Φ t t₀) t

/-- Explicit definition of `IsStateTransitionMatrix`. -/
theorem isStateTransitionMatrix_def (A : ℝ → Matrix d d ℝ) (Φ : ℝ → ℝ → Matrix d d ℝ) (t₀ : ℝ) :
    IsStateTransitionMatrix A Φ t₀ =
      (Φ t₀ t₀ = 1 ∧ ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s t₀) (A t * Φ t t₀) t) := rfl

/-- The canonical `Matrix.stateTransitionMatrix A` solves the full time-varying linear
variational initial value problem `IsStateTransitionMatrix A` for every continuous generator
$\boldsymbol{A} : \mathbb{R} \to \mathbb{R}^{d \times d}$ and every initial epoch
$t_0 \in \mathbb{R}$. -/
theorem isStateTransitionMatrix_stateTransitionMatrix {A : ℝ → Matrix d d ℝ}
    (hA : Continuous A) (t₀ : ℝ) :
    IsStateTransitionMatrix A (Matrix.stateTransitionMatrix A) t₀ :=
  ⟨Matrix.stateTransitionMatrix_self hA t₀,
    fun t ↦ Matrix.hasDerivAt_stateTransitionMatrix_left hA t t₀⟩

/-- Autonomous / frozen-Jacobian state-transition matrix
$\boldsymbol{\Phi}(t, t_k) = \exp((t - t_k)\boldsymbol{A}_k)$. -/
def expStateTransitionMatrix (A : Matrix d d ℝ) (t t₀ : ℝ) : Matrix d d ℝ :=
  exp ((t - t₀) • A)

/-- Explicit formula for `expStateTransitionMatrix`. -/
theorem expStateTransitionMatrix_def (A : Matrix d d ℝ) (t t₀ : ℝ) :
    expStateTransitionMatrix A t t₀ = exp ((t - t₀) • A) := rfl

/-- For a constant (frozen-Jacobian) generator $\boldsymbol{A}$, `expStateTransitionMatrix`
agrees with the canonical `Matrix.stateTransitionMatrix (fun _ ↦ A)`. -/
theorem expStateTransitionMatrix_eq_stateTransitionMatrix (A : Matrix d d ℝ) (t t₀ : ℝ) :
    expStateTransitionMatrix A t t₀ = Matrix.stateTransitionMatrix (fun _ ↦ A) t t₀ := by
  rw [expStateTransitionMatrix_def, Matrix.stateTransitionMatrix_const]

/-- Initial condition $\boldsymbol{\Phi}(t_k, t_k) = \boldsymbol{I}$ of
`expStateTransitionMatrix`. -/
@[simp, grind =]
theorem expStateTransitionMatrix_self (A : Matrix d d ℝ) (t₀ : ℝ) :
    expStateTransitionMatrix A t₀ t₀ = 1 := by
  simp [expStateTransitionMatrix]

/-- Variational differential equation $\frac{\mathrm{d}}{\mathrm{d}t}\boldsymbol{\Phi}(t, t_k)
= \boldsymbol{A}_k \boldsymbol{\Phi}(t, t_k)$ solved by `expStateTransitionMatrix`. -/
theorem hasDerivAt_expStateTransitionMatrix (A : Matrix d d ℝ) (t t₀ : ℝ) :
    HasDerivAt (fun s ↦ expStateTransitionMatrix A s t₀)
      (A * expStateTransitionMatrix A t t₀) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  open scoped Matrix.Norms.Operator in
  have hexp : HasDerivAt (fun u : ℝ ↦ exp (u • A)) (A * exp ((t - t₀) • A)) (t - t₀) :=
    hasDerivAt_exp_smul_const' A (t - t₀)
  have h := hexp.scomp t hsub
  rw [one_smul] at h
  exact h

/-- `expStateTransitionMatrix A` satisfies `IsStateTransitionMatrix (fun _ ↦ A)` at every
initial epoch $t_0 \in \mathbb{R}$. -/
theorem isStateTransitionMatrix_expStateTransitionMatrix (A : Matrix d d ℝ) (t₀ : ℝ) :
    IsStateTransitionMatrix (fun _ ↦ A) (expStateTransitionMatrix A) t₀ :=
  ⟨expStateTransitionMatrix_self A t₀, fun t ↦ hasDerivAt_expStateTransitionMatrix A t t₀⟩

/-- Semigroup transition composition $\boldsymbol{\Phi}(t_2, t_1)\boldsymbol{\Phi}(t_1, t_0) =
\boldsymbol{\Phi}(t_2, t_0)$ for a fixed Jacobian generator $\boldsymbol{A}$. -/
theorem expStateTransitionMatrix_mul_comp (A : Matrix d d ℝ) (t₂ t₁ t₀ : ℝ) :
    expStateTransitionMatrix A t₂ t₁ * expStateTransitionMatrix A t₁ t₀ =
      expStateTransitionMatrix A t₂ t₀ := by
  open scoped Matrix.Norms.Operator in
  have hcomm : Commute ((t₂ - t₁) • A) ((t₁ - t₀) • A) :=
    (Commute.refl A).smul_left (t₂ - t₁) |>.smul_right (t₁ - t₀)
  open scoped Matrix.Norms.Operator in
  refine (exp_add_of_commute hcomm).symm.trans ?_
  rw [expStateTransitionMatrix, ← add_smul]
  congr 2
  ring

/-- Left-inverse identity $\boldsymbol{\Phi}(t_k, t)\boldsymbol{\Phi}(t, t_k) = \boldsymbol{I}$. -/
theorem expStateTransitionMatrix_symm_mul (A : Matrix d d ℝ) (t t₀ : ℝ) :
    expStateTransitionMatrix A t₀ t * expStateTransitionMatrix A t t₀ = 1 := by
  rw [expStateTransitionMatrix_mul_comp, expStateTransitionMatrix_self]

/-- Right-inverse identity $\boldsymbol{\Phi}(t, t_k)\boldsymbol{\Phi}(t_k, t) = \boldsymbol{I}$. -/
theorem expStateTransitionMatrix_mul_symm (A : Matrix d d ℝ) (t t₀ : ℝ) :
    expStateTransitionMatrix A t t₀ * expStateTransitionMatrix A t₀ t = 1 := by
  rw [expStateTransitionMatrix_mul_comp, expStateTransitionMatrix_self]

end StateTransition

/-! ### Linearized Shooting Dynamics, Trust Region, and Augmented Lagrangian Penalty -/

section LinearizedScp

variable {n m : ℕ}

/-- Affine linearization defect vector
$\boldsymbol{c}_k = \bar{\boldsymbol{x}}_{k+1,k} - \boldsymbol{\Phi}_k(\bar{\boldsymbol{x}}_k
+ \boldsymbol{B}\bar{\boldsymbol{u}}_k)$ of the discrete-time shooting map. -/
def linearizationDefect (Φ : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xBar xBarProp : Fin n → ℝ) (uBar : Fin m → ℝ) : Fin n → ℝ :=
  xBarProp - Φ *ᵥ (xBar + B *ᵥ uBar)

/-- Explicit formula for `linearizationDefect`. -/
theorem linearizationDefect_def (Φ : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xBar xBarProp : Fin n → ℝ) (uBar : Fin m → ℝ) :
    linearizationDefect Φ B xBar xBarProp uBar = xBarProp - Φ *ᵥ (xBar + B *ᵥ uBar) := rfl

/-- Linearized shooting dynamics constraint with virtual control / buffer variable
$\boldsymbol{\xi}_k \in \mathbb{R}^n$:
$\boldsymbol{x}_{k+1} - (\boldsymbol{\Phi}_k(\boldsymbol{x}_k + \boldsymbol{B}\boldsymbol{u}_k)
+ \boldsymbol{c}_k) = \boldsymbol{\xi}_k$. -/
def SatisfiesLinearizedDynamics (Φ : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xBar xBarProp : Fin n → ℝ) (uBar : Fin m → ℝ)
    (xCurr xNext : Fin n → ℝ) (uCurr : Fin m → ℝ) (ξ : Fin n → ℝ) : Prop :=
  xNext - (Φ *ᵥ (xCurr + B *ᵥ uCurr) + linearizationDefect Φ B xBar xBarProp uBar) = ξ

/-- Explicit characterization of `SatisfiesLinearizedDynamics`. -/
@[simp, grind =]
theorem satisfiesLinearizedDynamics_iff (Φ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (xBar xBarProp : Fin n → ℝ) (uBar : Fin m → ℝ)
    (xCurr xNext : Fin n → ℝ) (uCurr : Fin m → ℝ) (ξ : Fin n → ℝ) :
    SatisfiesLinearizedDynamics Φ B xBar xBarProp uBar xCurr xNext uCurr ξ ↔
      xNext - (Φ *ᵥ (xCurr + B *ᵥ uCurr) + linearizationDefect Φ B xBar xBarProp uBar) = ξ :=
  Iff.rfl

/-- At the reference trajectory $(\bar{\boldsymbol{x}}, \bar{\boldsymbol{u}})$, the linearized
shooting defect equals the exact nonlinear shooting residual
$\bar{\boldsymbol{x}}_{k+1} - \bar{\boldsymbol{x}}_{k+1,k}$. -/
theorem satisfiesLinearizedDynamics_reference (Φ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (xBar xBarNext xBarProp : Fin n → ℝ) (uBar : Fin m → ℝ) :
    SatisfiesLinearizedDynamics Φ B xBar xBarProp uBar xBar xBarNext uBar
      (xBarNext - xBarProp) := by
  rw [satisfiesLinearizedDynamics_iff, linearizationDefect_def]
  ext i
  simp [sub_eq_add_neg, add_left_comm]

/-- When the reference trajectory satisfies exact nonlinear shooting continuity
$\bar{\boldsymbol{x}}_{k+1} = \bar{\boldsymbol{x}}_{k+1,k}$, it satisfies the linearized
dynamics with zero virtual control $\boldsymbol{\xi}_k = 0$. -/
theorem satisfiesLinearizedDynamics_reference_zero (Φ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (xBar xBarNext xBarProp : Fin n → ℝ) (uBar : Fin m → ℝ)
    (hshoot : xBarNext = xBarProp) :
    SatisfiesLinearizedDynamics Φ B xBar xBarProp uBar xBar xBarNext uBar 0 := by
  subst hshoot
  simpa using satisfiesLinearizedDynamics_reference Φ B xBar xBarNext xBarNext uBar

/-- Omitting the impulsive maneuver increment $\boldsymbol{B}\bar{\boldsymbol{u}}_k$ from the
propagated reference state $\bar{\boldsymbol{x}}_{k+1,k}$ breaks zero-virtual-control
consistency at any nonlinearly feasible reference trajectory with nonzero impulse
$\boldsymbol{B}\bar{\boldsymbol{u}}_k \ne 0$. -/
theorem satisfiesLinearizedDynamics_reference_ne_zero_of_omitted_impulse
    (Φ : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xBar xBarNext xBarPropNoImpulse : Fin n → ℝ) (uBar : Fin m → ℝ)
    (hfeas : xBarNext = xBarPropNoImpulse + B *ᵥ uBar) (himp : B *ᵥ uBar ≠ 0) :
    ¬ SatisfiesLinearizedDynamics Φ B xBar xBarPropNoImpulse uBar xBar xBarNext uBar 0 := by
  intro hsat
  have href := satisfiesLinearizedDynamics_reference Φ B xBar xBarNext xBarPropNoImpulse uBar
  rw [satisfiesLinearizedDynamics_iff] at hsat href
  have hzero : xBarNext - xBarPropNoImpulse = 0 := href.symm.trans hsat
  rw [hfeas, add_sub_cancel_left] at hzero
  exact himp hzero

/-- State $\ell_\infty$ trust-region constraint $\|\boldsymbol{x} - \bar{\boldsymbol{x}}\|_\infty
\le \Delta_{\mathrm{tr}}$. -/
def InTrustRegion (xBar x : Fin n → ℝ) (Δtr : ℝ) : Prop :=
  ∀ i : Fin n, |x i - xBar i| ≤ Δtr

/-- Explicit coordinate characterization of `InTrustRegion`. -/
@[simp, grind =]
theorem inTrustRegion_iff (xBar x : Fin n → ℝ) (Δtr : ℝ) :
    InTrustRegion xBar x Δtr ↔ ∀ i : Fin n, |x i - xBar i| ≤ Δtr := Iff.rfl

/-- The reference state itself lies in the $\ell_\infty$ trust region for every
$\Delta_{\mathrm{tr}} \ge 0$. -/
theorem inTrustRegion_self (xBar : Fin n → ℝ) {Δtr : ℝ} (hΔ : 0 ≤ Δtr) :
    InTrustRegion xBar xBar Δtr := by
  intro i
  simpa using hΔ

/-- Reference-trajectory specialization of virtual-control completion in the convexified SCP
subproblem: for any non-negative trust-region radius $\Delta_{\mathrm{tr}} \ge 0$, the
reference trajectory $(\bar{\boldsymbol{x}}, \bar{\boldsymbol{u}})$ lies in the trust region
and admits a virtual control sequence $\boldsymbol{\xi}$ satisfying the linearized shooting
dynamics. -/
theorem exists_virtualControl_completion {N : ℕ}
    (Φ : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ) (B : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ)
    (xBar xBarProp : Fin N → Fin n → ℝ) (uBar : Fin N → Fin m → ℝ)
    {Δtr : ℝ} (hΔ : 0 ≤ Δtr) :
    ∃ ξ : Fin (N - 1) → Fin n → ℝ,
      (∀ k : Fin (N - 1), InTrustRegion (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
        (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩) Δtr) ∧
      ∀ k : Fin (N - 1),
        SatisfiesLinearizedDynamics (Φ k) (B k)
          (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (xBarProp ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)
          (uBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (xBar ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)
          (uBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (ξ k) := by
  refine ⟨fun k ↦ xBar ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ -
    xBarProp ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩, fun _ ↦ inTrustRegion_self _ hΔ, fun k ↦ ?_⟩
  exact satisfiesLinearizedDynamics_reference _ _ _ _ _ _

/-- Elimination of artificial infeasibility in the convexified SCP subproblem: for any
trajectory and control sequence $(\boldsymbol{x}, \boldsymbol{u})$, there exists a unique
virtual control sequence $\boldsymbol{\xi}$ satisfying the linearized shooting dynamics at
every shooting interval. -/
theorem existsUnique_virtualControl_completion {N : ℕ}
    (Φ : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ) (B : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ)
    (xBar xBarProp : Fin N → Fin n → ℝ) (uBar : Fin N → Fin m → ℝ)
    (x : Fin N → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    ∃! ξ : Fin (N - 1) → Fin n → ℝ,
      ∀ k : Fin (N - 1),
        SatisfiesLinearizedDynamics (Φ k) (B k)
          (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (xBarProp ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)
          (uBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (x ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)
          (u ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (ξ k) := by
  refine ⟨fun k ↦ x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ -
      (Φ k *ᵥ (x ⟨k.1, Nat.lt_of_lt_pred k.2⟩ + B k *ᵥ u ⟨k.1, Nat.lt_of_lt_pred k.2⟩) +
        linearizationDefect (Φ k) (B k)
          (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (xBarProp ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)
          (uBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)),
    fun _ ↦ rfl, fun ξ hξ ↦ ?_⟩
  funext k
  exact (hξ k).symm

/-- Trust-region corollary of `existsUnique_virtualControl_completion`: any trajectory
$(\boldsymbol{x}, \boldsymbol{u})$ satisfying the $\ell_\infty$ trust-region constraint at
every shooting node admits a unique virtual control sequence $\boldsymbol{\xi}$ satisfying
both the trust-region constraint and the linearized shooting dynamics. -/
theorem existsUnique_virtualControl_completion_inTrustRegion {N : ℕ}
    (Φ : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ) (B : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ)
    (xBar xBarProp : Fin N → Fin n → ℝ) (uBar : Fin N → Fin m → ℝ)
    (x : Fin N → Fin n → ℝ) (u : Fin N → Fin m → ℝ) {Δtr : ℝ}
    (htr : ∀ k : Fin (N - 1),
      InTrustRegion (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩) (x ⟨k.1, Nat.lt_of_lt_pred k.2⟩) Δtr) :
    ∃! ξ : Fin (N - 1) → Fin n → ℝ,
      (∀ k : Fin (N - 1),
        InTrustRegion (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (x ⟨k.1, Nat.lt_of_lt_pred k.2⟩) Δtr) ∧
      ∀ k : Fin (N - 1),
        SatisfiesLinearizedDynamics (Φ k) (B k)
          (xBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (xBarProp ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)
          (uBar ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (x ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)
          (u ⟨k.1, Nat.lt_of_lt_pred k.2⟩)
          (ξ k) := by
  rcases existsUnique_virtualControl_completion Φ B xBar xBarProp uBar x u with ⟨ξ, hξ, huniq⟩
  exact ⟨ξ, ⟨htr, hξ⟩, fun ξ' hξ' ↦ huniq ξ' hξ'.2⟩

/-- Augmented Lagrangian penalty function
$P(\boldsymbol{\xi}, \boldsymbol{\lambda}, w) = \sum_k \langle \boldsymbol{\lambda}_k,
\boldsymbol{\xi}_k \rangle + \frac{w}{2} \sum_k \|\boldsymbol{\xi}_k\|_2^2$. -/
def augmentedPenalty {K : ℕ} (ξ lam : Fin K → Fin n → ℝ) (w : ℝ) : ℝ :=
  (∑ k : Fin K, ∑ i : Fin n, lam k i * ξ k i) +
    (w / 2) * ∑ k : Fin K, ∑ i : Fin n, ξ k i ^ 2

/-- Explicit formula for `augmentedPenalty`. -/
theorem augmentedPenalty_def {K : ℕ} (ξ lam : Fin K → Fin n → ℝ) (w : ℝ) :
    augmentedPenalty ξ lam w =
      (∑ k : Fin K, ∑ i : Fin n, lam k i * ξ k i) +
        (w / 2) * ∑ k : Fin K, ∑ i : Fin n, ξ k i ^ 2 := rfl

/-- At zero virtual control $\boldsymbol{\xi} = 0$, the Augmented Lagrangian penalty vanishes
identically, recovering the original fuel-optimal objective. -/
@[simp, grind =]
theorem augmentedPenalty_zero {K : ℕ} (lam : Fin K → Fin n → ℝ) (w : ℝ) :
    augmentedPenalty (0 : Fin K → Fin n → ℝ) lam w = 0 := by
  simp [augmentedPenalty]

/-- Global quadratic lower bound on the Augmented Lagrangian penalty for $w > 0$:
$P(\boldsymbol{\xi}, \boldsymbol{\lambda}, w) \ge -\frac{1}{2w} \sum_k
\|\boldsymbol{\lambda}_k\|_2^2$. -/
theorem augmentedPenalty_ge_neg_quad {K : ℕ} (ξ lam : Fin K → Fin n → ℝ) {w : ℝ} (hw : 0 < w) :
    -((1 / (2 * w)) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2) ≤ augmentedPenalty ξ lam w := by
  have hpt : ∀ k : Fin K, ∀ i : Fin n,
      -(lam k i ^ 2 / (2 * w)) ≤ lam k i * ξ k i + (w / 2) * ξ k i ^ 2 := by
    intro k i
    have hsq : 0 ≤ (w / 2) * (ξ k i + lam k i / w) ^ 2 := by positivity
    have hid : lam k i * ξ k i + (w / 2) * ξ k i ^ 2 + lam k i ^ 2 / (2 * w) =
        (w / 2) * (ξ k i + lam k i / w) ^ 2 := by
      field_simp [hw.ne']
      ring
    linarith
  have hsum : ∑ k : Fin K, ∑ i : Fin n, -(lam k i ^ 2 / (2 * w)) ≤
      ∑ k : Fin K, ∑ i : Fin n, (lam k i * ξ k i + (w / 2) * ξ k i ^ 2) :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hpt k i
  rw [augmentedPenalty_def]
  have hrew1 : (∑ k : Fin K, ∑ i : Fin n, (lam k i * ξ k i + (w / 2) * ξ k i ^ 2)) =
      (∑ k : Fin K, ∑ i : Fin n, lam k i * ξ k i) +
        (w / 2) * ∑ k : Fin K, ∑ i : Fin n, ξ k i ^ 2 := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hrew2 : (∑ k : Fin K, ∑ i : Fin n, -(lam k i ^ 2 / (2 * w))) =
      -((1 / (2 * w)) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2) := by
    simp [Finset.sum_neg_distrib, div_eq_mul_inv, Finset.mul_sum, mul_comm]
  linarith

/-- Sharp attainment of `augmentedPenalty_ge_neg_quad`: for every $w > 0$, evaluating the
Augmented Lagrangian penalty at the unconstrained minimizer
$\boldsymbol{\xi}_k = -\frac{1}{w}\boldsymbol{\lambda}_k$ achieves the exact lower bound
$-\frac{1}{2w} \sum_k \|\boldsymbol{\lambda}_k\|_2^2$. -/
theorem augmentedPenalty_eq_neg_quad_at_minimizer {K : ℕ} (lam : Fin K → Fin n → ℝ)
    {w : ℝ} (hw : 0 < w) :
    augmentedPenalty (fun k i ↦ -(lam k i / w)) lam w =
      -((1 / (2 * w)) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2) := by
  rw [augmentedPenalty_def]
  have hterm1 : (∑ k : Fin K, ∑ i : Fin n, lam k i * -(lam k i / w)) =
      -(1 / w) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hw.ne']
  have hterm2 : (w / 2) * (∑ k : Fin K, ∑ i : Fin n, (-(lam k i / w)) ^ 2) =
      (1 / (2 * w)) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hw.ne']
  rw [hterm1, hterm2]
  have hcoeff : -(1 / w) + 1 / (2 * w) = -(1 / (2 * w)) := by
    field_simp [hw.ne']
    ring
  calc
    -(1 / w) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2 +
        (1 / (2 * w)) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2
      = (-(1 / w) + 1 / (2 * w)) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2 := by ring
    _ = -((1 / (2 * w)) * ∑ k : Fin K, ∑ i : Fin n, lam k i ^ 2) := by
      rw [hcoeff]
      ring

/-- Disproof of nonnegativity of the Augmented Lagrangian penalty: for every $K \ge 1$,
$n \ge 1$, and $w \ge 0$, there exist virtual controls $\boldsymbol{\xi}$ and Lagrange
multipliers $\boldsymbol{\lambda}$ with $P(\boldsymbol{\xi}, \boldsymbol{\lambda}, w) < 0$. -/
theorem exists_augmentedPenalty_neg {K n : ℕ} (hK : 0 < K) (hn : 0 < n) {w : ℝ} (hw : 0 ≤ w) :
    ∃ ξ lam : Fin K → Fin n → ℝ, augmentedPenalty ξ lam w < 0 := by
  refine ⟨fun _ _ ↦ -(1 / (w + 1)), fun _ _ ↦ 1, ?_⟩
  rw [augmentedPenalty_def]
  have hw1 : (0 : ℝ) < w + 1 := by linarith
  have hval : (∑ _k : Fin K, ∑ _i : Fin n, (1 : ℝ) * -(1 / (w + 1))) +
      (w / 2) * (∑ _k : Fin K, ∑ _i : Fin n, (-(1 / (w + 1))) ^ 2) =
      -((K : ℝ) * (n : ℝ) * (w + 2) / (2 * (w + 1) ^ 2)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hw1.ne']
    ring
  rw [hval]
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : (0 : ℝ) < (K : ℝ) * (n : ℝ) * (w + 2) / (2 * (w + 1) ^ 2) := by positivity
  linarith

/-- Concrete negative-penalty witness at the benchmark dimensions $N - 1 = 5$,
$6M + 2q = 14$, and initial penalty weight $w^{(0)} = 10^2$. -/
theorem augmentedPenalty_benchmark_neg_witness :
    ∃ ξ lam : Fin 5 → Fin 14 → ℝ, augmentedPenalty ξ lam (10 ^ 2) < 0 :=
  exists_augmentedPenalty_neg (K := 5) (n := 14) (by norm_num) (by norm_num) (by norm_num)

/-- Convexity of the Augmented Lagrangian penalty $\boldsymbol{\xi} \mapsto
P(\boldsymbol{\xi}, \boldsymbol{\lambda}, w)$ on `ℝ` for every $w \ge 0$. -/
theorem convexOn_augmentedPenalty {K : ℕ} (lam : Fin K → Fin n → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ConvexOn ℝ Set.univ (fun ξ : Fin K → Fin n → ℝ ↦ augmentedPenalty ξ lam w) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ k : Fin K, ∀ i : Fin n,
      lam k i * (a * ξ₁ k i + b * ξ₂ k i) + (w / 2) * (a * ξ₁ k i + b * ξ₂ k i) ^ 2 ≤
        a * (lam k i * ξ₁ k i + (w / 2) * ξ₁ k i ^ 2) +
          b * (lam k i * ξ₂ k i + (w / 2) * ξ₂ k i ^ 2) := by
    intro k i
    have hnonneg : 0 ≤ (w / 2) * a * b * (ξ₁ k i - ξ₂ k i) ^ 2 := by positivity
    have hquad : a * ((w / 2) * ξ₁ k i ^ 2) + b * ((w / 2) * ξ₂ k i ^ 2) -
        (w / 2) * (a * ξ₁ k i + b * ξ₂ k i) ^ 2 =
        (w / 2) * (a + b) * (a * ξ₁ k i ^ 2 + b * ξ₂ k i ^ 2) -
          (w / 2) * (a * ξ₁ k i + b * ξ₂ k i) ^ 2 := by
      rw [hab]
      ring
    have hquad2 : (w / 2) * (a + b) * (a * ξ₁ k i ^ 2 + b * ξ₂ k i ^ 2) -
        (w / 2) * (a * ξ₁ k i + b * ξ₂ k i) ^ 2 =
        (w / 2) * a * b * (ξ₁ k i - ξ₂ k i) ^ 2 := by ring
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt k i
  simp only [augmentedPenalty_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlhs : (∑ k : Fin K, ∑ i : Fin n,
      (lam k i * (a * ξ₁ k i + b * ξ₂ k i) + (w / 2) * (a * ξ₁ k i + b * ξ₂ k i) ^ 2)) =
      (∑ k : Fin K, ∑ i : Fin n, lam k i * (a * ξ₁ k i + b * ξ₂ k i)) +
        (w / 2) * ∑ k : Fin K, ∑ i : Fin n, (a * ξ₁ k i + b * ξ₂ k i) ^ 2 := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hrhs : (∑ k : Fin K, ∑ i : Fin n,
      (a * (lam k i * ξ₁ k i + (w / 2) * ξ₁ k i ^ 2) +
        b * (lam k i * ξ₂ k i + (w / 2) * ξ₂ k i ^ 2))) =
      a * ((∑ k : Fin K, ∑ i : Fin n, lam k i * ξ₁ k i) +
        (w / 2) * ∑ k : Fin K, ∑ i : Fin n, ξ₁ k i ^ 2) +
      b * ((∑ k : Fin K, ∑ i : Fin n, lam k i * ξ₂ k i) +
        (w / 2) * ∑ k : Fin K, ∑ i : Fin n, ξ₂ k i ^ 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end LinearizedScp

/-! ### Two-Spacecraft Initial Insertion Offset and Gates' Maneuver Execution Error Model -/

/-- Nominal initial offset
$\Delta\boldsymbol{x}_0 = [0, 0, \frac{3}{4}\Delta r_{\min}, 0, 0, 0]^\top$
for the first spacecraft in the two-vehicle simulation setup. -/
def initialOffsetZero (ΔrMin : ℝ) : Dynamics.SpacecraftState :=
  (!₂[0, 0, (3 / 4) * ΔrMin], 0)

/-- Nominal initial offset
$\Delta\boldsymbol{x}_1 = [0, 0, -\frac{3}{4}\Delta r_{\min}, 0, 0, 0]^\top$
for the second spacecraft in the two-vehicle simulation setup. -/
def initialOffsetOne (ΔrMin : ℝ) : Dynamics.SpacecraftState :=
  (!₂[0, 0, -((3 / 4) * ΔrMin)], 0)

/-- Exact nominal initial inter-spacecraft range $\|\boldsymbol{r}_0^{\mathrm{nom}} -
\boldsymbol{r}_1^{\mathrm{nom}}\|_2 = 1.5\,\Delta r_{\min}$ for $\Delta r_{\min} \ge 0$. -/
theorem norm_initialOffset_sub (xBsln : Dynamics.SpacecraftState) {ΔrMin : ℝ}
    (hΔ : 0 ≤ ΔrMin) :
    ‖(xBsln + initialOffsetZero ΔrMin).1 - (xBsln + initialOffsetOne ΔrMin).1‖ =
      (3 / 2) * ΔrMin := by
  have hdiff : (xBsln + initialOffsetZero ΔrMin).1 - (xBsln + initialOffsetOne ΔrMin).1 =
      !₂[0, 0, (3 / 2) * ΔrMin] := by
    ext i
    fin_cases i <;>
      simp [initialOffsetZero, initialOffsetOne, Matrix.cons_val_zero, Matrix.cons_val_one];
      ring
  rw [hdiff, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail]

/-- Rodrigues rotation matrix
$\boldsymbol{T}(\delta\phi) = \cos(\delta\phi)\boldsymbol{I}_3 +
\sin(\delta\phi)\boldsymbol{i}^\times + (1 - \cos(\delta\phi))\boldsymbol{i}\boldsymbol{i}^\top$
constructed from `TauCeti.crossProductMatrix` about unit axis $\boldsymbol{i}$. -/
def rodriguesMatrix (i : EuclideanSpace ℝ (Fin 3)) (δφ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.cos δφ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    Real.sin δφ • TauCeti.crossProductMatrix ℝ (fun a ↦ i a) +
    (1 - Real.cos δφ) • Matrix.vecMulVec (fun a ↦ i a) (fun a ↦ i a)

/-- Explicit formula for `rodriguesMatrix`. -/
theorem rodriguesMatrix_def (i : EuclideanSpace ℝ (Fin 3)) (δφ : ℝ) :
    rodriguesMatrix i δφ =
      Real.cos δφ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Real.sin δφ • TauCeti.crossProductMatrix ℝ (fun a ↦ i a) +
        (1 - Real.cos δφ) • Matrix.vecMulVec (fun a ↦ i a) (fun a ↦ i a) := rfl

/-- Zero pointing error yields the identity rotation $\boldsymbol{T}(0) = \boldsymbol{I}_3$. -/
@[simp, grind =]
theorem rodriguesMatrix_zero (i : EuclideanSpace ℝ (Fin 3)) :
    rodriguesMatrix i 0 = 1 := by
  simp [rodriguesMatrix]

/-- Transpose of Rodrigues' rotation matrix equals the inverse-angle rotation
$\boldsymbol{T}(\delta\phi)^\top = \boldsymbol{T}(-\delta\phi)$. -/
theorem rodriguesMatrix_transpose (i : EuclideanSpace ℝ (Fin 3)) (δφ : ℝ) :
    (rodriguesMatrix i δφ)ᵀ = rodriguesMatrix i (-δφ) := by
  rw [rodriguesMatrix, rodriguesMatrix, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, TauCeti.transpose_crossProductMatrix, Matrix.transpose_vecMulVec,
    Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]

private theorem norm_sq_three (i : EuclideanSpace ℝ (Fin 3)) :
    i 0 ^ 2 + i 1 ^ 2 + i 2 ^ 2 = ‖i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem dotProduct_self_of_norm_one {i : EuclideanSpace ℝ (Fin 3)} (hi : ‖i‖ = 1) :
    (fun a ↦ i a) ⬝ᵥ (fun a ↦ i a) = 1 := by
  have hunit : i 0 ^ 2 + i 1 ^ 2 + i 2 ^ 2 = 1 := by
    rw [norm_sq_three, hi, one_pow]
  simpa [dotProduct, Fin.sum_univ_three, sq] using hunit

private theorem crossProductMatrix_mul_self_of_norm_one {i : EuclideanSpace ℝ (Fin 3)}
    (hi : ‖i‖ = 1) :
    TauCeti.crossProductMatrix ℝ (fun a ↦ i a) *
      TauCeti.crossProductMatrix ℝ (fun a ↦ i a) =
      Matrix.vecMulVec (fun a ↦ i a) (fun a ↦ i a) - 1 := by
  have hunit : i 0 ^ 2 + i 1 ^ 2 + i 2 ^ 2 = 1 := by
    rw [norm_sq_three, hi, one_pow]
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.one_apply,
    Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;>
    norm_num <;>
    first
    | linear_combination -hunit
    | ring

/-- For every unit rotation axis $\|\boldsymbol{i}\|_2 = 1$, `rodriguesMatrix i δφ` agrees with
the canonical `Matrix.rodrigues (fun a ↦ i a) δφ`. -/
theorem rodriguesMatrix_eq_rodrigues_of_norm_one {i : EuclideanSpace ℝ (Fin 3)} (hi : ‖i‖ = 1)
    (δφ : ℝ) :
    rodriguesMatrix i δφ = Matrix.rodrigues (fun a ↦ i a) δφ := by
  rw [rodriguesMatrix_def, Matrix.rodrigues_def, crossProductMatrix_mul_self_of_norm_one hi,
    smul_sub]
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 - Real.cos δφ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Real.cos δφ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [sub_smul, one_smul]
    abel
  rw [← h1]
  abel

/-- Every Rodrigues rotation matrix about a unit axis $\|\boldsymbol{i}\|_2 = 1$ belongs to the
special orthogonal group $\mathrm{SO}(3)$. -/
theorem rodriguesMatrix_mem_specialOrthogonalGroup {i : EuclideanSpace ℝ (Fin 3)}
    (hi : ‖i‖ = 1) (δφ : ℝ) :
    rodriguesMatrix i δφ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rodriguesMatrix_eq_rodrigues_of_norm_one hi]
  exact Matrix.rodrigues_mem_specialOrthogonalGroup (dotProduct_self_of_norm_one hi) δφ

/-- Right orthogonality
$\boldsymbol{T}(\delta\phi)\boldsymbol{T}(\delta\phi)^\top = \boldsymbol{I}_3$
for every unit axis $\|\boldsymbol{i}\|_2 = 1$ and every angle $\delta\phi \in \mathbb{R}$. -/
theorem rodriguesMatrix_mul_transpose_of_norm_one {i : EuclideanSpace ℝ (Fin 3)}
    (hi : ‖i‖ = 1) (δφ : ℝ) :
    rodriguesMatrix i δφ * (rodriguesMatrix i δφ)ᵀ = 1 := by
  rw [rodriguesMatrix_eq_rodrigues_of_norm_one hi, Matrix.rodrigues_transpose,
    ← Matrix.rodrigues_add (dotProduct_self_of_norm_one hi), add_neg_cancel, Matrix.rodrigues_zero]

/-- Left orthogonality
$\boldsymbol{T}(\delta\phi)^\top\boldsymbol{T}(\delta\phi) = \boldsymbol{I}_3$
for every unit axis $\|\boldsymbol{i}\|_2 = 1$ and every angle $\delta\phi \in \mathbb{R}$. -/
theorem rodriguesMatrix_transpose_mul_of_norm_one {i : EuclideanSpace ℝ (Fin 3)}
    (hi : ‖i‖ = 1) (δφ : ℝ) :
    (rodriguesMatrix i δφ)ᵀ * rodriguesMatrix i δφ = 1 := by
  rw [rodriguesMatrix_eq_rodrigues_of_norm_one hi, Matrix.rodrigues_transpose,
    ← Matrix.rodrigues_add (dotProduct_self_of_norm_one hi), neg_add_cancel, Matrix.rodrigues_zero]

/-- Determinant $\det \boldsymbol{T}(\delta\phi) = 1$ for every unit axis
$\|\boldsymbol{i}\|_2 = 1$ and every angle $\delta\phi \in \mathbb{R}$. -/
theorem det_rodriguesMatrix_of_norm_one {i : EuclideanSpace ℝ (Fin 3)}
    (hi : ‖i‖ = 1) (δφ : ℝ) :
    (rodriguesMatrix i δφ).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp
    (rodriguesMatrix_mem_specialOrthogonalGroup hi δφ)).2

/-- Rotation axis invariance $\boldsymbol{T}(\delta\phi)\boldsymbol{i} = \boldsymbol{i}$ when
$\|\boldsymbol{i}\|_2 = 1$. -/
theorem rodriguesMatrix_mulVec_self {i : EuclideanSpace ℝ (Fin 3)} (hi : ‖i‖ = 1) (δφ : ℝ) :
    rodriguesMatrix i δφ *ᵥ (fun a ↦ i a) = (fun a ↦ i a) := by
  rw [rodriguesMatrix_eq_rodrigues_of_norm_one hi]
  exact Matrix.rodrigues_mulVec_self (dotProduct_self_of_norm_one hi) δφ

/-- Orthogonal action of `rodriguesMatrix i δφ` on `EuclideanSpace ℝ (Fin 3)`. -/
def rodriguesAction (i : EuclideanSpace ℝ (Fin 3)) (δφ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (rodriguesMatrix i δφ *ᵥ (fun a ↦ w a))

/-- Euclidean norm preservation $\|\boldsymbol{T}(\delta\phi)\boldsymbol{w}\|_2 =
\|\boldsymbol{w}\|_2$ for any unit rotation axis $\|\boldsymbol{i}\|_2 = 1$. -/
theorem norm_rodriguesAction_of_norm_one {i : EuclideanSpace ℝ (Fin 3)} (hi : ‖i‖ = 1) (δφ : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    ‖rodriguesAction i δφ w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have horth := rodriguesMatrix_transpose_mul_of_norm_one hi δφ
  set v : Fin 3 → ℝ := fun a ↦ w a
  set T : Matrix (Fin 3) (Fin 3) ℝ := rodriguesMatrix i δφ
  have hsum : (∑ a : Fin 3, (rodriguesAction i δφ w a) ^ 2) =
      dotProduct (T *ᵥ v) (T *ᵥ v) := by
    simp only [rodriguesAction, dotProduct, sq]
    rfl
  rw [hsum, Matrix.dotProduct_mulVec]
  have hvm : (T *ᵥ v) ᵥ* T = v ᵥ* (Tᵀ * T) := by
    ext b
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, mul_assoc, mul_comm]
    rw [Finset.sum_comm]
  rw [hvm, horth, Matrix.vecMul_one]
  simp [dotProduct, sq, v]

/-- Gates' maneuver execution error model
$\tilde{\boldsymbol{u}} = \boldsymbol{T}(\delta\phi)((1 + \delta u_{\mathrm{rel}})\boldsymbol{u}
+ \delta\boldsymbol{u}_{\mathrm{abs}})$. -/
def gatesExecutedManeuver (i : EuclideanSpace ℝ (Fin 3)) (δφ δuRel : ℝ)
    (δuAbs u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rodriguesAction i δφ ((1 + δuRel) • u + δuAbs)

/-- Explicit formula for `gatesExecutedManeuver`. -/
theorem gatesExecutedManeuver_def (i : EuclideanSpace ℝ (Fin 3)) (δφ δuRel : ℝ)
    (δuAbs u : EuclideanSpace ℝ (Fin 3)) :
    gatesExecutedManeuver i δφ δuRel δuAbs u =
      rodriguesAction i δφ ((1 + δuRel) • u + δuAbs) := rfl

/-- Exact executed maneuver norm identity under Gates' error model: rotational pointing error
leaves the $\Delta v$ magnitude unchanged, so
$\|\tilde{\boldsymbol{u}}\|_2 = \|(1 + \delta u_{\mathrm{rel}})\boldsymbol{u} +
\delta\boldsymbol{u}_{\mathrm{abs}}\|_2$. -/
theorem norm_gatesExecutedManeuver {i : EuclideanSpace ℝ (Fin 3)} (hi : ‖i‖ = 1)
    (δφ δuRel : ℝ) (δuAbs u : EuclideanSpace ℝ (Fin 3)) :
    ‖gatesExecutedManeuver i δφ δuRel δuAbs u‖ = ‖(1 + δuRel) • u + δuAbs‖ :=
  norm_rodriguesAction_of_norm_one hi δφ _

/-- Under pure pointing error ($\delta u_{\mathrm{rel}} = 0$ and
$\delta\boldsymbol{u}_{\mathrm{abs}} = 0$), Gates' executed maneuver preserves the exact
commanded $\Delta v$ norm $\|\tilde{\boldsymbol{u}}\|_2 = \|\boldsymbol{u}\|_2$. -/
theorem norm_gatesExecutedManeuver_pointingOnly {i : EuclideanSpace ℝ (Fin 3)} (hi : ‖i‖ = 1)
    (δφ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ‖gatesExecutedManeuver i δφ 0 0 u‖ = ‖u‖ := by
  simp [norm_gatesExecutedManeuver hi]

end AugmentedLagrangianSCP

end Papers.arxiv_2509_14730

end
