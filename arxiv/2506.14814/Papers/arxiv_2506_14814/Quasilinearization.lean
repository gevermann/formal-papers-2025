module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankita Yadav, Amit K. Verma,
   "Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of Nonlinear Singular BVPs
   Arising in a Chemical Reaction", arXiv:2506.14814, https://arxiv.org/abs/2506.14814. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2506_14814.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quasilinearization of Nonlinear Singular Boundary Value Problems

This module formalizes in Lean with standard axioms the Bellman–Kalaba quasilinearization scheme for
second-order nonlinear singular boundary value problems of the form
`s''(t) + (α / t) s'(t) + g(t, s(t)) = 0` on `(0, 1]` subject to Dirichlet or mixed Neumann–Robin
boundary conditions.

Starting from an iterate `s_r`, the `(r + 1)`-th quasilinearized equation replaces `-g(t, s(t))` by
its first-order Taylor expansion `-g(t, s_r(t)) + (s_{r+1}(t) - s_r(t)) (-g_s(t, s_r(t)))` while
preserving the exact boundary conditions at `t = 0` and `t = 1`. We formalize the inhomogeneous
quasilinearized right-hand side `quasilinearRHS`, the linearized singular differential operator
`quasilinearBVPOp` together with its standard linear-collocation rearrangement, and the single-step
and `ℕ`-indexed iterative predicates `IsDirichletQuasilinearStep`, `IsRobinQuasilinearStep`,
`IsDirichletQuasilinearSeq`, and `IsRobinQuasilinearSeq`.

We establish fixed-point exactness (`s_{r+1} = s_r = s` satisfies the quasilinearized step if and
only if `s` solves the nonlinear singular BVP), one-step exactness whenever `g(t, u)` is affine in
`u`, symmetric second-order Taylor expansions with exact integral and Lagrange remainders on
unordered intervals `Set.uIcc a b` for `C^2` functions on `ℝ`, the full Dirichlet and Neumann–Robin
quasilinearization theorems (covering stationary exact sequences, forcing continuity on `[0, 1]`,
homogeneous error boundary conditions, exact quadratic nonlinear residual identities, and exact
quadratic-remainder linearized error equations), uniform quantitative `L^∞`-type pointwise quadratic
residual bounds, and explicit intended-domain instantiations on Chambre's nonlinear cylindrical
thermal-explosion profile `chambreCylindricalSol` and the parabolic Dirichlet benchmark.

## Main declarations

* `Papers.arxiv_2506_14814.quasilinearRHS`, `Papers.arxiv_2506_14814.quasilinearBVPOp`,
  `Papers.arxiv_2506_14814.quasilinearBVPOp_eq_linear_form`: first-order Taylor forcing term,
  linearized singular BVP operator, and canonical variable-coefficient linear form.
* `Papers.arxiv_2506_14814.IsDirichletQuasilinearStep`,
  `Papers.arxiv_2506_14814.IsRobinQuasilinearStep`,
  `Papers.arxiv_2506_14814.IsDirichletQuasilinearSeq`,
  `Papers.arxiv_2506_14814.IsRobinQuasilinearSeq`: single-step and `ℕ`-indexed iterative
  quasilinearization predicates for Dirichlet and mixed Neumann–Robin boundary conditions.
* `Papers.arxiv_2506_14814.isDirichletQuasilinearStep_self_iff`,
  `Papers.arxiv_2506_14814.isRobinQuasilinearStep_self_iff`: fixed-point equivalences between
  stationary quasilinearization steps and classical nonlinear singular BVP solutions.
* `Papers.arxiv_2506_14814.taylor_second_order_integral_remainder`,
  `Papers.arxiv_2506_14814.taylor_second_order_lagrange_uIcc`: symmetric second-order Taylor
  expansions with integral and Lagrange remainders on `Set.uIcc a b`.
* `Papers.arxiv_2506_14814.quasilinearization_dirichlet`,
  `Papers.arxiv_2506_14814.quasilinearization_robin`,
  `Papers.arxiv_2506_14814.abs_singularBVPOp_le_of_quasilinearStep`: main Taylor-series
  quasilinearization theorems and quantitative quadratic residual bound.
* `Papers.arxiv_2506_14814.quasilinearization_chambreCylindricalSol`,
  `Papers.arxiv_2506_14814.quasilinearization_dirichlet_one_sub_sq`: concrete non-vacuity
  instantiations on Chambre's cylindrical Poisson–Boltzmann solution and the Dirichlet benchmark.

## Source correspondence

* Ankita Yadav and Amit K. Verma, *Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of
  Nonlinear Singular BVPs Arising in a Chemical Reaction*, `arXiv:2506.14814v1`
  (`NonOWCM_AY_2025.tex`):
  - Section 4, Subsection 4.1: governing singular
    differential equation `\label{P3_diffeqn1}`, Dirichlet boundary conditions `\label{P3_eqn3}`,
    mixed Neumann–Robin boundary conditions `\label{P3_eqn4}`, Theorem 4.1,
    quasilinearized iterative differential equation `\label{P3_eqn5}`, iterative Dirichlet boundary
    conditions `\label{P3_eqn7}`, iterative Neumann–Robin boundary conditions `\label{P3_eqn8}`,
    and Taylor-series proof.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2506_14814

private theorem iteratedDeriv_two_eq_deriv_deriv (s : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 s t = deriv (deriv s) t := by
  change iteratedDeriv (1 + 1) s t = deriv (deriv s) t; rw [iteratedDeriv_succ, iteratedDeriv_one]

/-! ### Quasilinearized Singular Differential Operator and Iterative Step Predicates -/

/-- First-order Taylor-linearized right-hand side
`-g(t, sPrev(t)) + (sNext(t) - sPrev(t)) * (-g_s(t, sPrev(t)))` of the quasilinearized singular
differential equation around a previous iterate `sPrev`, where `deriv (g t) (sPrev t)` is the
partial derivative of `g` with respect to its state argument. -/
@[expose] noncomputable def quasilinearRHS (g : ℝ → ℝ → ℝ) (sPrev sNext : ℝ → ℝ) (t : ℝ) : ℝ :=
  -g t (sPrev t) + (sNext t - sPrev t) * (-deriv (g t) (sPrev t))

/-- Function-level unfolding equation for `quasilinearRHS`. -/
theorem quasilinearRHS_def (g : ℝ → ℝ → ℝ) (sPrev sNext : ℝ → ℝ) :
    quasilinearRHS g sPrev sNext =
      fun t ↦ -g t (sPrev t) + (sNext t - sPrev t) * (-deriv (g t) (sPrev t)) :=
  rfl

/-- Pointwise evaluation of `quasilinearRHS`. -/
@[simp, grind =]
theorem quasilinearRHS_apply (g : ℝ → ℝ → ℝ) (sPrev sNext : ℝ → ℝ) (t : ℝ) :
    quasilinearRHS g sPrev sNext t =
      -g t (sPrev t) + (sNext t - sPrev t) * (-deriv (g t) (sPrev t)) :=
  rfl

/-- Along the diagonal `sNext = sPrev = s`, the quasilinearized right-hand side reduces to the
exact nonlinear forcing `-g(t, s(t))`. -/
theorem quasilinearRHS_self (g : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    quasilinearRHS g s s t = -g t (s t) := by
  rw [quasilinearRHS_apply]
  ring

/-- Inhomogeneous linearized singular differential residual operator
`sNext''(t) + (α / t) * sNext'(t) - quasilinearRHS g sPrev sNext t` associated with one
quasilinearization step from `sPrev` to `sNext`. -/
@[expose] noncomputable def quasilinearBVPOp (α : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev sNext : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 sNext t + (α / t) * deriv sNext t - quasilinearRHS g sPrev sNext t

/-- Function-level unfolding equation for `quasilinearBVPOp`. -/
theorem quasilinearBVPOp_def (α : ℝ) (g : ℝ → ℝ → ℝ) (sPrev sNext : ℝ → ℝ) :
    quasilinearBVPOp α g sPrev sNext =
      fun t ↦ iteratedDeriv 2 sNext t + (α / t) * deriv sNext t - quasilinearRHS g sPrev sNext t :=
  rfl

/-- Pointwise evaluation of `quasilinearBVPOp`. -/
@[simp, grind =]
theorem quasilinearBVPOp_apply (α : ℝ) (g : ℝ → ℝ → ℝ) (sPrev sNext : ℝ → ℝ) (t : ℝ) :
    quasilinearBVPOp α g sPrev sNext t =
      iteratedDeriv 2 sNext t + (α / t) * deriv sNext t - quasilinearRHS g sPrev sNext t :=
  rfl

/-- Vanishing of `quasilinearBVPOp` at `t` is equivalent to the quasilinearized differential
equation `sNext''(t) + (α / t) * sNext'(t) = quasilinearRHS g sPrev sNext t`. -/
theorem quasilinearBVPOp_eq_zero_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (sPrev sNext : ℝ → ℝ) (t : ℝ) :
    quasilinearBVPOp α g sPrev sNext t = 0 ↔
      iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t := by
  rw [quasilinearBVPOp_apply, sub_eq_zero]

/-- Rearrangement of `quasilinearBVPOp` into standard linear differential form grouping all
unknown `sNext` terms on the left and the `sPrev`-dependent source term
`g(t, sPrev(t)) - g_s(t, sPrev(t)) * sPrev(t)` on the right. -/
theorem quasilinearBVPOp_eq_linear_form (α : ℝ) (g : ℝ → ℝ → ℝ) (sPrev sNext : ℝ → ℝ) (t : ℝ) :
    quasilinearBVPOp α g sPrev sNext t =
      iteratedDeriv 2 sNext t + (α / t) * deriv sNext t +
        deriv (g t) (sPrev t) * sNext t +
        (g t (sPrev t) - deriv (g t) (sPrev t) * sPrev t) := by
  rw [quasilinearBVPOp_apply, quasilinearRHS_apply]
  ring

/-- Along the diagonal `sNext = sPrev = s`, `quasilinearBVPOp` coincides with the nonlinear
singular differential operator `singularBVPOp`. -/
theorem quasilinearBVPOp_self (α : ℝ) (g : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    quasilinearBVPOp α g s s t = singularBVPOp α g s t := by
  rw [quasilinearBVPOp_apply, quasilinearRHS_self, singularBVPOp_apply]
  ring

/-- Exact algebraic difference between the nonlinear operator `singularBVPOp α g sNext t` and the
quasilinearized operator `quasilinearBVPOp α g sPrev sNext t`: all differential terms cancel,
leaving the first-order Taylor remainder of `g t` between `sPrev t` and `sNext t`. -/
theorem singularBVPOp_sub_quasilinearBVPOp (α : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev sNext : ℝ → ℝ) (t : ℝ) :
    singularBVPOp α g sNext t - quasilinearBVPOp α g sPrev sNext t =
      g t (sNext t) - (g t (sPrev t) + (sNext t - sPrev t) * deriv (g t) (sPrev t)) := by
  rw [singularBVPOp_apply, quasilinearBVPOp_apply, quasilinearRHS_apply]
  ring

/-- Classical solution predicate for a single Dirichlet quasilinearization step updating `sPrev` to
`sNext` on `[0, 1]` with boundary conditions `sNext(0) = ζ₁` and `sNext(1) = ζ₂`. -/
@[expose] def IsDirichletQuasilinearStep (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ)
    (sPrev sNext : ℝ → ℝ) : Prop :=
  ContinuousOn sNext (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      DifferentiableAt ℝ sNext t ∧ DifferentiableAt ℝ (deriv sNext) t) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t) ∧
    sNext 0 = ζ₁ ∧ sNext 1 = ζ₂

/-- Unfolding equation for `IsDirichletQuasilinearStep`. -/
theorem IsDirichletQuasilinearStep_def (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ)
    (sPrev sNext : ℝ → ℝ) :
    IsDirichletQuasilinearStep α g ζ₁ ζ₂ sPrev sNext =
      (ContinuousOn sNext (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ sNext t ∧ DifferentiableAt ℝ (deriv sNext) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t) ∧
        sNext 0 = ζ₁ ∧ sNext 1 = ζ₂) :=
  rfl

/-- Logical characterization of `IsDirichletQuasilinearStep`. -/
@[simp, grind =]
theorem IsDirichletQuasilinearStep_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ)
    (sPrev sNext : ℝ → ℝ) :
    IsDirichletQuasilinearStep α g ζ₁ ζ₂ sPrev sNext ↔
      ContinuousOn sNext (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ sNext t ∧ DifferentiableAt ℝ (deriv sNext) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t) ∧
        sNext 0 = ζ₁ ∧ sNext 1 = ζ₂ :=
  Iff.rfl

/-- Classical solution predicate for a single mixed Neumann–Robin quasilinearization step updating
`sPrev` to `sNext` on `[0, 1]` with boundary conditions `sNext'(0) = ζ₃` and
`m * sNext(1) + n * sNext'(1) = ζ₄`. -/
@[expose] def IsRobinQuasilinearStep (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ)
    (sPrev sNext : ℝ → ℝ) : Prop :=
  ContinuousOn sNext (Set.Icc 0 1) ∧
    DifferentiableAt ℝ sNext 0 ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      DifferentiableAt ℝ sNext t ∧ DifferentiableAt ℝ (deriv sNext) t) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t) ∧
    deriv sNext 0 = ζ₃ ∧ m * sNext 1 + n * deriv sNext 1 = ζ₄

/-- Unfolding equation for `IsRobinQuasilinearStep`. -/
theorem IsRobinQuasilinearStep_def (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ)
    (sPrev sNext : ℝ → ℝ) :
    IsRobinQuasilinearStep α g ζ₃ ζ₄ m n sPrev sNext =
      (ContinuousOn sNext (Set.Icc 0 1) ∧
        DifferentiableAt ℝ sNext 0 ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ sNext t ∧ DifferentiableAt ℝ (deriv sNext) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t) ∧
        deriv sNext 0 = ζ₃ ∧ m * sNext 1 + n * deriv sNext 1 = ζ₄) :=
  rfl

/-- Logical characterization of `IsRobinQuasilinearStep`. -/
@[simp, grind =]
theorem IsRobinQuasilinearStep_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ)
    (sPrev sNext : ℝ → ℝ) :
    IsRobinQuasilinearStep α g ζ₃ ζ₄ m n sPrev sNext ↔
      ContinuousOn sNext (Set.Icc 0 1) ∧
        DifferentiableAt ℝ sNext 0 ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ sNext t ∧ DifferentiableAt ℝ (deriv sNext) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t) ∧
        deriv sNext 0 = ζ₃ ∧ m * sNext 1 + n * deriv sNext 1 = ζ₄ :=
  Iff.rfl

/-- Iterative `ℕ`-indexed Dirichlet quasilinearization sequence predicate requiring each successive
pair `(sSeq r, sSeq (r + 1))` for `r = 0, 1, 2, ...` to satisfy `IsDirichletQuasilinearStep`. -/
@[expose] def IsDirichletQuasilinearSeq (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ)
    (sSeq : ℕ → ℝ → ℝ) : Prop :=
  ∀ r : ℕ, IsDirichletQuasilinearStep α g ζ₁ ζ₂ (sSeq r) (sSeq (r + 1))

/-- Unfolding equation for `IsDirichletQuasilinearSeq`. -/
theorem IsDirichletQuasilinearSeq_def (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ)
    (sSeq : ℕ → ℝ → ℝ) :
    IsDirichletQuasilinearSeq α g ζ₁ ζ₂ sSeq =
      (∀ r : ℕ, IsDirichletQuasilinearStep α g ζ₁ ζ₂ (sSeq r) (sSeq (r + 1))) :=
  rfl

/-- Logical characterization of `IsDirichletQuasilinearSeq`. -/
@[simp, grind =]
theorem IsDirichletQuasilinearSeq_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ)
    (sSeq : ℕ → ℝ → ℝ) :
    IsDirichletQuasilinearSeq α g ζ₁ ζ₂ sSeq ↔
      ∀ r : ℕ, IsDirichletQuasilinearStep α g ζ₁ ζ₂ (sSeq r) (sSeq (r + 1)) :=
  Iff.rfl

/-- Iterative `ℕ`-indexed Neumann–Robin quasilinearization sequence predicate requiring each
successive pair `(sSeq r, sSeq (r + 1))` for `r = 0, 1, 2, ...` to satisfy
`IsRobinQuasilinearStep`. -/
@[expose] def IsRobinQuasilinearSeq (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ)
    (sSeq : ℕ → ℝ → ℝ) : Prop :=
  ∀ r : ℕ, IsRobinQuasilinearStep α g ζ₃ ζ₄ m n (sSeq r) (sSeq (r + 1))

/-- Unfolding equation for `IsRobinQuasilinearSeq`. -/
theorem IsRobinQuasilinearSeq_def (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ)
    (sSeq : ℕ → ℝ → ℝ) :
    IsRobinQuasilinearSeq α g ζ₃ ζ₄ m n sSeq =
      (∀ r : ℕ, IsRobinQuasilinearStep α g ζ₃ ζ₄ m n (sSeq r) (sSeq (r + 1))) :=
  rfl

/-- Logical characterization of `IsRobinQuasilinearSeq`. -/
@[simp, grind =]
theorem IsRobinQuasilinearSeq_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ)
    (sSeq : ℕ → ℝ → ℝ) :
    IsRobinQuasilinearSeq α g ζ₃ ζ₄ m n sSeq ↔
      ∀ r : ℕ, IsRobinQuasilinearStep α g ζ₃ ζ₄ m n (sSeq r) (sSeq (r + 1)) :=
  Iff.rfl

/-! ### Fixed-Point Exactness and Affine One-Step Exactness -/

/-- A function `s` is a fixed point of the Dirichlet quasilinearization step if and only if `s` is
a classical solution of the original nonlinear Dirichlet singular BVP. -/
theorem isDirichletQuasilinearStep_self_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ) (s : ℝ → ℝ) :
    IsDirichletQuasilinearStep α g ζ₁ ζ₂ s s ↔ IsDirichletSingularBVPSol α g ζ₁ ζ₂ s := by
  rw [IsDirichletQuasilinearStep_iff, IsDirichletSingularBVPSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  refine forall₂_congr fun t _ ↦ ?_
  rw [quasilinearRHS_self, singularBVPOp_apply]
  constructor <;> intro h <;> linarith

/-- A function `s` is a fixed point of the mixed Neumann–Robin quasilinearization step if and only
if `s` is a classical solution of the original nonlinear Neumann–Robin singular BVP. -/
theorem isRobinQuasilinearStep_self_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ) (s : ℝ → ℝ) :
    IsRobinQuasilinearStep α g ζ₃ ζ₄ m n s s ↔ IsRobinSingularBVPSol α g ζ₃ ζ₄ m n s := by
  rw [IsRobinQuasilinearStep_iff, IsRobinSingularBVPSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ?_ Iff.rfl
  refine forall₂_congr fun t _ ↦ ?_
  rw [quasilinearRHS_self, singularBVPOp_apply]
  constructor <;> intro h <;> linarith

/-- The constant sequence `fun _ ↦ s` is a Dirichlet quasilinearization sequence if and only if `s`
solves the nonlinear Dirichlet singular BVP. -/
theorem isDirichletQuasilinearSeq_const_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ) (s : ℝ → ℝ) :
    IsDirichletQuasilinearSeq α g ζ₁ ζ₂ (fun _ ↦ s) ↔ IsDirichletSingularBVPSol α g ζ₁ ζ₂ s := by
  rw [IsDirichletQuasilinearSeq_iff]
  constructor
  · intro h
    exact (isDirichletQuasilinearStep_self_iff α g ζ₁ ζ₂ s).mp (h 0)
  · intro hs _
    exact (isDirichletQuasilinearStep_self_iff α g ζ₁ ζ₂ s).mpr hs

/-- The constant sequence `fun _ ↦ s` is a Neumann–Robin quasilinearization sequence if and only if
`s` solves the nonlinear Neumann–Robin singular BVP. -/
theorem isRobinQuasilinearSeq_const_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ) (s : ℝ → ℝ) :
    IsRobinQuasilinearSeq α g ζ₃ ζ₄ m n (fun _ ↦ s) ↔ IsRobinSingularBVPSol α g ζ₃ ζ₄ m n s := by
  rw [IsRobinQuasilinearSeq_iff]
  constructor
  · intro h
    exact (isRobinQuasilinearStep_self_iff α g ζ₃ ζ₄ m n s).mp (h 0)
  · intro hs _
    exact (isRobinQuasilinearStep_self_iff α g ζ₃ ζ₄ m n s).mpr hs

/-- When `g(t, u) = p(t) * u + q(t)` is affine in the state variable `u`, `quasilinearRHS` is
independent of the previous iterate `sPrev` and equals `-(p(t) * sNext(t) + q(t))`. -/
theorem quasilinearRHS_affine (p q sPrev sNext : ℝ → ℝ) (t : ℝ) :
    quasilinearRHS (fun τ u ↦ p τ * u + q τ) sPrev sNext t = -(p t * sNext t + q t) := by
  have hd : HasDerivAt (fun u : ℝ ↦ p t * u + q t) (p t) (sPrev t) := by
    simpa using ((hasDerivAt_id (sPrev t)).const_mul (p t)).add_const (q t)
  rw [quasilinearRHS_apply, hd.deriv]
  ring

/-- One-step exactness for affine-in-state Dirichlet singular BVPs: for any initial guess `sPrev`,
a single quasilinearization step solves the BVP exactly. -/
theorem isDirichletQuasilinearStep_affine_iff (α : ℝ) (p q : ℝ → ℝ) (ζ₁ ζ₂ : ℝ)
    (sPrev sNext : ℝ → ℝ) :
    IsDirichletQuasilinearStep α (fun τ u ↦ p τ * u + q τ) ζ₁ ζ₂ sPrev sNext ↔
      IsDirichletSingularBVPSol α (fun τ u ↦ p τ * u + q τ) ζ₁ ζ₂ sNext := by
  rw [IsDirichletQuasilinearStep_iff, IsDirichletSingularBVPSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  refine forall₂_congr fun t _ ↦ ?_
  rw [quasilinearRHS_affine, singularBVPOp_apply]
  constructor <;> intro h <;> linarith

/-- One-step exactness for affine-in-state Neumann–Robin singular BVPs: for any initial guess
`sPrev`, a single quasilinearization step solves the BVP exactly. -/
theorem isRobinQuasilinearStep_affine_iff (α : ℝ) (p q : ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ)
    (sPrev sNext : ℝ → ℝ) :
    IsRobinQuasilinearStep α (fun τ u ↦ p τ * u + q τ) ζ₃ ζ₄ m n sPrev sNext ↔
      IsRobinSingularBVPSol α (fun τ u ↦ p τ * u + q τ) ζ₃ ζ₄ m n sNext := by
  rw [IsRobinQuasilinearStep_iff, IsRobinSingularBVPSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ?_ Iff.rfl
  refine forall₂_congr fun t _ ↦ ?_
  rw [quasilinearRHS_affine, singularBVPOp_apply]
  constructor <;> intro h <;> linarith

/-! ### Second-Order Taylor Expansion with Integral and Lagrange Remainders -/

/-- Auxiliary evaluation of the linear weight integral `∫ τ in 0..1, (1 - τ) = 1 / 2`. -/
private theorem intervalIntegral_one_sub : ∫ τ in (0 : ℝ)..1, (1 - τ) = 1 / 2 := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - τ) τ := fun τ _ ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) τ τ :=
      ((hasDerivAt_pow 2 τ).div_const (2 : ℝ)).congr_deriv (by ring)
    exact (hasDerivAt_id τ).sub hpow
  have hint : IntervalIntegrable (fun τ : ℝ ↦ 1 - τ) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Convex-combination membership: for `τ ∈ [0, 1]` and arbitrary `a, b : ℝ`, the point
`a + τ * (b - a)` belongs to the unordered closed interval `Set.uIcc a b`. -/
private theorem affine_mem_uIcc {a b τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    a + τ * (b - a) ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]
  rcases le_total a b with hab | hba
  · left
    exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  · right
    exact ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩

/-- Symmetric second-order Taylor expansion with exact integral remainder: for every `C^2` function
`f : ℝ → ℝ` and arbitrary `a, b : ℝ` (with no ordering restriction on `a` and `b`),
`f b = f a + (b - a) * f'(a) + (b - a)^2 * ∫ τ in 0..1, (1 - τ) * f''(a + τ * (b - a))`. -/
theorem taylor_second_order_integral_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a b : ℝ) :
    f b = f a + (b - a) * deriv f a +
      (b - a) ^ 2 * ∫ τ in (0 : ℝ)..1, (1 - τ) * iteratedDeriv 2 f (a + τ * (b - a)) := by
  have hf0 : Differentiable ℝ f := by
    simpa only [iteratedDeriv_zero] using
      (hf.of_le (by norm_num)).differentiable_iteratedDeriv' 0
  have hf1 : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv' 1
  have hf2_cont : Continuous (iteratedDeriv 2 f) :=
    hf.continuous_iteratedDeriv' 2
  let Φ : ℝ → ℝ := fun τ ↦
    f (a + τ * (b - a)) + (1 - τ) * (b - a) * deriv f (a + τ * (b - a))
  let Φ' : ℝ → ℝ := fun τ ↦
    (b - a) ^ 2 * ((1 - τ) * iteratedDeriv 2 f (a + τ * (b - a)))
  have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (Φ' τ) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ a + x * (b - a)) (b - a) τ := by
      simpa using ((hasDerivAt_id τ).mul_const (b - a)).const_add a
    have hterm1 : HasDerivAt (fun x : ℝ ↦ f (a + x * (b - a)))
        (deriv f (a + τ * (b - a)) * (b - a)) τ :=
      (hf0 (a + τ * (b - a))).hasDerivAt.comp τ hlin
    have hcoef : HasDerivAt (fun x : ℝ ↦ (1 - x) * (b - a)) (-(b - a)) τ :=
      (((hasDerivAt_id τ).const_sub (1 : ℝ)).mul_const (b - a)).congr_deriv (by ring)
    have hdf : HasDerivAt (fun x : ℝ ↦ deriv f (a + x * (b - a)))
        (iteratedDeriv 2 f (a + τ * (b - a)) * (b - a)) τ := by
      have hd2 := (hf1 (a + τ * (b - a))).hasDerivAt.comp τ hlin
      rwa [← iteratedDeriv_two_eq_deriv_deriv] at hd2
    have hterm2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * (b - a) * deriv f (a + x * (b - a)))
        (-(b - a) * deriv f (a + τ * (b - a)) +
          (1 - τ) * (b - a) * (iteratedDeriv 2 f (a + τ * (b - a)) * (b - a))) τ :=
      hcoef.mul hdf
    exact (hterm1.add hterm2).congr_deriv (by dsimp [Φ']; ring)
  have hΦ'_cont : Continuous Φ' :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hf2_cont.comp (continuous_const.add (continuous_id.mul continuous_const))))
  have hftc : ∫ τ in (0 : ℝ)..1, Φ' τ = Φ 1 - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hΦ_deriv τ)
      hΦ'_cont.continuousOn.intervalIntegrable
  have hpull : ∫ τ in (0 : ℝ)..1, Φ' τ =
      (b - a) ^ 2 * ∫ τ in (0 : ℝ)..1, (1 - τ) * iteratedDeriv 2 f (a + τ * (b - a)) :=
    intervalIntegral.integral_const_mul ((b - a) ^ 2) _
  have hΦ0 : Φ 0 = f a + (b - a) * deriv f a := by
    dsimp [Φ]
    have ha0 : a + 0 * (b - a) = a := by ring
    rw [ha0]
    ring
  have hΦ1 : Φ 1 = f b := by
    dsimp [Φ]
    have hb1 : a + 1 * (b - a) = b := by ring
    rw [hb1]
    ring
  linarith

/-- Symmetric second-order Taylor expansion with Lagrange remainder: for every `C^2` function
`f : ℝ → ℝ` and arbitrary `a, b : ℝ`, there exists `ξ ∈ Set.uIcc a b` such that
`f b = f a + (b - a) * f'(a) + (1 / 2) * (b - a)^2 * f''(ξ)`. -/
theorem taylor_second_order_lagrange_uIcc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a b : ℝ) :
    ∃ ξ ∈ Set.uIcc a b,
      f b = f a + (b - a) * deriv f a + (1 / 2) * (b - a) ^ 2 * iteratedDeriv 2 f ξ := by
  let φ : ℝ → ℝ := fun τ ↦ iteratedDeriv 2 f (a + τ * (b - a))
  have hφ_cont : Continuous φ :=
    (hf.continuous_iteratedDeriv 2 le_rfl).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  obtain ⟨τMin, hτMin_mem, hτMin⟩ :=
    isCompact_Icc.exists_isMinOn hne hφ_cont.continuousOn
  obtain ⟨τMax, hτMax_mem, hτMax⟩ :=
    isCompact_Icc.exists_isMaxOn hne hφ_cont.continuousOn
  have hMin_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, φ τMin ≤ φ τ := isMinOn_iff.mp hτMin
  have hle_Max : ∀ τ ∈ Set.Icc (0 : ℝ) 1, φ τ ≤ φ τMax := isMaxOn_iff.mp hτMax
  have hint_w : IntervalIntegrable (fun τ : ℝ ↦ 1 - τ) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id).continuousOn.intervalIntegrable
  have hint_wφ : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * φ τ) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hφ_cont).continuousOn.intervalIntegrable
  have hlower : (1 / 2) * φ τMin ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) * φ τ := by
    have hmono : (∫ τ in (0 : ℝ)..1, (1 - τ) * φ τMin) ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) * φ τ :=
      intervalIntegral.integral_mono_on zero_le_one (hint_w.mul_const (φ τMin)) hint_wφ
        fun τ hτ ↦ mul_le_mul_of_nonneg_left (hMin_le τ hτ) (sub_nonneg.mpr hτ.2)
    rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub] at hmono
    exact hmono
  have hupper : (∫ τ in (0 : ℝ)..1, (1 - τ) * φ τ) ≤ (1 / 2) * φ τMax := by
    have hmono : (∫ τ in (0 : ℝ)..1, (1 - τ) * φ τ) ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) * φ τMax :=
      intervalIntegral.integral_mono_on zero_le_one hint_wφ (hint_w.mul_const (φ τMax))
        fun τ hτ ↦ mul_le_mul_of_nonneg_left (hle_Max τ hτ) (sub_nonneg.mpr hτ.2)
    rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub] at hmono
    exact hmono
  have hmem_Icc : 2 * (∫ τ in (0 : ℝ)..1, (1 - τ) * φ τ) ∈ Set.Icc (φ τMin) (φ τMax) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨τ₀, hτ₀_mem, hφ_eq⟩ :=
    hφ_cont.continuousOn.surjOn_Icc hτMin_mem hτMax_mem hmem_Icc
  refine ⟨a + τ₀ * (b - a), affine_mem_uIcc hτ₀_mem, ?_⟩
  have htaylor := taylor_second_order_integral_remainder hf a b
  change f b = f a + (b - a) * deriv f a + (b - a) ^ 2 * ∫ τ in (0 : ℝ)..1, (1 - τ) * φ τ at htaylor
  have hφ_def : iteratedDeriv 2 f (a + τ₀ * (b - a)) = φ τ₀ := rfl
  rw [htaylor, hφ_def, hφ_eq]
  ring

/-! ### Quasilinearization Residual, Error Equations, and Main Theorems -/

/-- Continuity of the quasilinearized right-hand side on `[0, 1]` for any constant iterate `c : ℝ`
whenever `t ↦ g t u` is continuous on `[0, 1]` for every state `u : ℝ`. -/
theorem continuousOn_quasilinearRHS_const {g : ℝ → ℝ → ℝ}
    (hg_t : ∀ u : ℝ, ContinuousOn (fun t ↦ g t u) (Set.Icc 0 1)) (c : ℝ) :
    ContinuousOn (fun t ↦ quasilinearRHS g (fun _ ↦ c) (fun _ ↦ c) t) (Set.Icc 0 1) := by
  have hrew : (fun t ↦ quasilinearRHS g (fun _ ↦ c) (fun _ ↦ c) t) = fun t ↦ -g t c := by
    ext t
    exact quasilinearRHS_self g (fun _ ↦ c) t
  rw [hrew]
  exact (hg_t c).neg

/-- Pointwise quadratic nonlinear residual identity: at any point `t` where `g t` is `C^2` and
`sNext` satisfies the quasilinearized equation relative to `sPrev`, the nonlinear residual
`singularBVPOp α g sNext t` equals `(1 / 2) * (sNext t - sPrev t)^2 * g_{ss}(t, ξ)` for some
intermediate state `ξ ∈ Set.uIcc (sPrev t) (sNext t)`. -/
theorem exists_singularBVPOp_eq_quadratic_of_quasilinearStep (α : ℝ) {g : ℝ → ℝ → ℝ}
    {sPrev sNext : ℝ → ℝ} {t : ℝ} (hg_s : ContDiff ℝ 2 (g t))
    (hstep : iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t) :
    ∃ ξ ∈ Set.uIcc (sPrev t) (sNext t),
      singularBVPOp α g sNext t =
        (1 / 2) * (sNext t - sPrev t) ^ 2 * iteratedDeriv 2 (g t) ξ := by
  obtain ⟨ξ, hξ_mem, htaylor⟩ := taylor_second_order_lagrange_uIcc hg_s (sPrev t) (sNext t)
  refine ⟨ξ, hξ_mem, ?_⟩
  have hq : quasilinearBVPOp α g sPrev sNext t = 0 :=
    (quasilinearBVPOp_eq_zero_iff α g sPrev sNext t).mpr hstep
  have hdiff := singularBVPOp_sub_quasilinearBVPOp α g sPrev sNext t
  linarith

/-- Uniform quantitative quadratic bound on the nonlinear residual of a quasilinearization iterate:
if `|g_{ss}(t, u)| ≤ M₂` on `Set.uIcc (sPrev t) (sNext t)`, then
`|singularBVPOp α g sNext t| ≤ (1 / 2) * M₂ * (sNext t - sPrev t)^2`. -/
theorem abs_singularBVPOp_le_of_quasilinearStep (α : ℝ) {g : ℝ → ℝ → ℝ}
    {sPrev sNext : ℝ → ℝ} {t M₂ : ℝ} (hg_s : ContDiff ℝ 2 (g t))
    (hstep : iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t)
    (hM₂ : ∀ u ∈ Set.uIcc (sPrev t) (sNext t), |iteratedDeriv 2 (g t) u| ≤ M₂) :
    |singularBVPOp α g sNext t| ≤ (1 / 2) * M₂ * (sNext t - sPrev t) ^ 2 := by
  obtain ⟨ξ, hξ_mem, hres⟩ :=
    exists_singularBVPOp_eq_quadratic_of_quasilinearStep α hg_s hstep
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (sNext t - sPrev t) ^ 2 := by positivity
  rw [hres, abs_mul, abs_of_nonneg hnonneg]
  calc
    (1 / 2) * (sNext t - sPrev t) ^ 2 * |iteratedDeriv 2 (g t) ξ|
      ≤ (1 / 2) * (sNext t - sPrev t) ^ 2 * M₂ :=
        mul_le_mul_of_nonneg_left (hM₂ ξ hξ_mem) hnonneg
    _ = (1 / 2) * M₂ * (sNext t - sPrev t) ^ 2 := by ring

/-- Pointwise quadratic error differential identity: if `s` satisfies `singularBVPOp α g s t = 0`
and `sNext` satisfies the quasilinearized equation relative to `sPrev` at a point `t` where both `s`
and `sNext` are differentiable and `g t` is `C^2`, then the error `s - sNext` satisfies the
homogeneous linearized operator forced by `-(1 / 2) * (s t - sPrev t)^2 * g_{ss}(t, η)` for some
`η ∈ Set.uIcc (sPrev t) (s t)`. -/
private theorem exists_error_ode_of_quasilinearStep (α : ℝ) {g : ℝ → ℝ → ℝ}
    {s sPrev sNext : ℝ → ℝ} {t : ℝ} (hg_s : ContDiff ℝ 2 (g t))
    (hs_diff : DifferentiableAt ℝ s t) (hsNext_diff : DifferentiableAt ℝ sNext t)
    (hs_ode : singularBVPOp α g s t = 0)
    (hstep : iteratedDeriv 2 sNext t + (α / t) * deriv sNext t = quasilinearRHS g sPrev sNext t) :
    ∃ η ∈ Set.uIcc (sPrev t) (s t),
      (iteratedDeriv 2 s t - iteratedDeriv 2 sNext t) +
        (α / t) * deriv (fun τ ↦ s τ - sNext τ) t +
        deriv (g t) (sPrev t) * (s t - sNext t) =
          -(1 / 2) * (s t - sPrev t) ^ 2 * iteratedDeriv 2 (g t) η := by
  obtain ⟨η, hη_mem, htaylor⟩ := taylor_second_order_lagrange_uIcc hg_s (sPrev t) (s t)
  refine ⟨η, hη_mem, ?_⟩
  have hd_sub : deriv (fun τ ↦ s τ - sNext τ) t = deriv s t - deriv sNext t :=
    (hs_diff.hasDerivAt.sub hsNext_diff.hasDerivAt).deriv
  rw [singularBVPOp_apply] at hs_ode
  rw [quasilinearRHS_apply] at hstep
  rw [hd_sub]
  linarith

/-- On the open interval `Set.Ioo (0 : ℝ) 1`, the second iterated derivative of `f₁ - f₂` equals
`iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t` whenever `f₁, f₂` and their first derivatives are
differentiable on `Set.Ioc (0 : ℝ) 1`. -/
private theorem iteratedDeriv_two_sub_of_mem_Ioo {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hf₁ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ f₁ x ∧ DifferentiableAt ℝ (deriv f₁) x)
    (hf₂ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ f₂ x ∧ DifferentiableAt ℝ (deriv f₂) x) :
    iteratedDeriv 2 (fun τ ↦ f₁ τ - f₂ τ) t = iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t := by
  have h_ev : deriv (fun τ ↦ f₁ τ - f₂ τ) =ᶠ[𝓝 t] fun τ ↦ deriv f₁ τ - deriv f₂ τ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    have hτ' : τ ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hτ
    exact ((hf₁ τ hτ').1.hasDerivAt.sub (hf₂ τ hτ').1.hasDerivAt).deriv
  have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self ht
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv,
    iteratedDeriv_two_eq_deriv_deriv]
  exact (((hf₁ t ht').2.hasDerivAt.sub (hf₂ t ht').2.hasDerivAt).congr_of_eventuallyEq h_ev).deriv

/-- Quasilinearization theorem for nonlinear singular Dirichlet boundary value problems: if `g` is
continuous in `t` on `[0, 1]` and `C^2` in `s` for each `t ∈ [0, 1]`, and `s` solves the nonlinear
Dirichlet singular BVP, then:
1. the stationary sequence `fun _ ↦ s` solves the iterative Dirichlet quasilinearization scheme;
2. for every constant initial guess `c`, the quasilinearized forcing is continuous on `[0, 1]`;
3. for every Dirichlet quasilinearization sequence `sSeq` and step `r : ℕ`, the error
   `s - sSeq (r + 1)` vanishes at `t = 0` and `t = 1`, the nonlinear residual of `sSeq (r + 1)` on
   `(0, 1]` is given by the exact quadratic Taylor remainder in `sSeq (r + 1) - sSeq r`, and the
   error `s - sSeq (r + 1)` satisfies the linearized singular differential equation forced by the
   exact quadratic Taylor remainder in `s - sSeq r` on `(0, 1]` (with combined second derivative
   `iteratedDeriv 2 (fun τ ↦ s τ - sSeq (r + 1) τ)` on `(0, 1)`). -/
theorem quasilinearization_dirichlet {α ζ₁ ζ₂ : ℝ} {g : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hg_t : ∀ u : ℝ, ContinuousOn (fun t ↦ g t u) (Set.Icc 0 1))
    (hg_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (g t))
    (hs : IsDirichletSingularBVPSol α g ζ₁ ζ₂ s) :
    IsDirichletQuasilinearSeq α g ζ₁ ζ₂ (fun _ ↦ s) ∧
      (∀ c : ℝ, ContinuousOn (fun t ↦ quasilinearRHS g (fun _ ↦ c) (fun _ ↦ c) t) (Set.Icc 0 1)) ∧
      (∀ sSeq : ℕ → ℝ → ℝ, IsDirichletQuasilinearSeq α g ζ₁ ζ₂ sSeq → ∀ r : ℕ,
        ((s - sSeq (r + 1)) 0 = 0 ∧ (s - sSeq (r + 1)) 1 = 0) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ ξ ∈ Set.uIcc (sSeq r t) (sSeq (r + 1) t),
          singularBVPOp α g (sSeq (r + 1)) t =
            (1 / 2) * (sSeq (r + 1) t - sSeq r t) ^ 2 * iteratedDeriv 2 (g t) ξ) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (s t),
          (iteratedDeriv 2 s t - iteratedDeriv 2 (sSeq (r + 1)) t) +
            (α / t) * deriv (fun τ ↦ s τ - sSeq (r + 1) τ) t +
            deriv (g t) (sSeq r t) * (s t - sSeq (r + 1) t) =
              -(1 / 2) * (s t - sSeq r t) ^ 2 * iteratedDeriv 2 (g t) η) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (s t),
          iteratedDeriv 2 (fun τ ↦ s τ - sSeq (r + 1) τ) t +
            (α / t) * deriv (fun τ ↦ s τ - sSeq (r + 1) τ) t +
            deriv (g t) (sSeq r t) * (s t - sSeq (r + 1) t) =
              -(1 / 2) * (s t - sSeq r t) ^ 2 * iteratedDeriv 2 (g t) η)) := by
  refine ⟨(isDirichletQuasilinearSeq_const_iff α g ζ₁ ζ₂ s).mpr hs,
    continuousOn_quasilinearRHS_const hg_t, ?_⟩
  rw [IsDirichletSingularBVPSol_iff] at hs
  rcases hs with ⟨_, hs_diff, hs_ode, hs0, hs1⟩
  intro sSeq hSeq r
  have hstep : IsDirichletQuasilinearStep α g ζ₁ ζ₂ (sSeq r) (sSeq (r + 1)) :=
    (IsDirichletQuasilinearSeq_iff α g ζ₁ ζ₂ sSeq).mp hSeq r
  rw [IsDirichletQuasilinearStep_iff] at hstep
  rcases hstep with ⟨_, hnext_diff, hnext_ode, hnext0, hnext1⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · change s 0 - sSeq (r + 1) 0 = 0
    linarith
  · change s 1 - sSeq (r + 1) 1 = 0
    linarith
  · intro t ht
    exact exists_singularBVPOp_eq_quadratic_of_quasilinearStep α
      (hg_s t (Set.Ioc_subset_Icc_self ht)) (hnext_ode t ht)
  · intro t ht
    exact exists_error_ode_of_quasilinearStep α (hg_s t (Set.Ioc_subset_Icc_self ht))
      (hs_diff t ht).1 (hnext_diff t ht).1 (hs_ode t ht) (hnext_ode t ht)
  · intro t ht
    have ht_ioc : t ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self ht
    obtain ⟨η, hη_mem, herr⟩ :=
      exists_error_ode_of_quasilinearStep α (hg_s t (Set.Ioc_subset_Icc_self ht_ioc))
        (hs_diff t ht_ioc).1 (hnext_diff t ht_ioc).1 (hs_ode t ht_ioc) (hnext_ode t ht_ioc)
    refine ⟨η, hη_mem, ?_⟩
    rw [iteratedDeriv_two_sub_of_mem_Ioo ht hs_diff hnext_diff]
    exact herr

/-- Quasilinearization theorem for nonlinear singular Neumann–Robin boundary value problems: if `g`
is continuous in `t` on `[0, 1]` and `C^2` in `s` for each `t ∈ [0, 1]`, and `s` solves the
nonlinear Neumann–Robin singular BVP, then:
1. the stationary sequence `fun _ ↦ s` solves the iterative Neumann–Robin quasilinearization scheme;
2. for every constant initial guess `c`, the quasilinearized forcing is continuous on `[0, 1]`;
3. for every Neumann–Robin quasilinearization sequence `sSeq` and step `r : ℕ`, the error
   `s - sSeq (r + 1)` satisfies homogeneous Neumann–Robin boundary conditions at `t = 0` and
   `t = 1`, the nonlinear residual of `sSeq (r + 1)` on `(0, 1]` is given by the exact quadratic
   Taylor remainder in `sSeq (r + 1) - sSeq r`, and the error `s - sSeq (r + 1)` satisfies the
   linearized singular differential equation forced by the exact quadratic Taylor remainder in
   `s - sSeq r` on `(0, 1]` (with combined second derivative
   `iteratedDeriv 2 (fun τ ↦ s τ - sSeq (r + 1) τ)` on `(0, 1)`). -/
theorem quasilinearization_robin {α ζ₃ ζ₄ m n : ℝ} {g : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hg_t : ∀ u : ℝ, ContinuousOn (fun t ↦ g t u) (Set.Icc 0 1))
    (hg_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (g t))
    (hs : IsRobinSingularBVPSol α g ζ₃ ζ₄ m n s) :
    IsRobinQuasilinearSeq α g ζ₃ ζ₄ m n (fun _ ↦ s) ∧
      (∀ c : ℝ, ContinuousOn (fun t ↦ quasilinearRHS g (fun _ ↦ c) (fun _ ↦ c) t) (Set.Icc 0 1)) ∧
      (∀ sSeq : ℕ → ℝ → ℝ, IsRobinQuasilinearSeq α g ζ₃ ζ₄ m n sSeq → ∀ r : ℕ,
        (deriv (fun τ ↦ s τ - sSeq (r + 1) τ) 0 = 0 ∧
          m * (s 1 - sSeq (r + 1) 1) + n * deriv (fun τ ↦ s τ - sSeq (r + 1) τ) 1 = 0) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ ξ ∈ Set.uIcc (sSeq r t) (sSeq (r + 1) t),
          singularBVPOp α g (sSeq (r + 1)) t =
            (1 / 2) * (sSeq (r + 1) t - sSeq r t) ^ 2 * iteratedDeriv 2 (g t) ξ) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (s t),
          (iteratedDeriv 2 s t - iteratedDeriv 2 (sSeq (r + 1)) t) +
            (α / t) * deriv (fun τ ↦ s τ - sSeq (r + 1) τ) t +
            deriv (g t) (sSeq r t) * (s t - sSeq (r + 1) t) =
              -(1 / 2) * (s t - sSeq r t) ^ 2 * iteratedDeriv 2 (g t) η) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (s t),
          iteratedDeriv 2 (fun τ ↦ s τ - sSeq (r + 1) τ) t +
            (α / t) * deriv (fun τ ↦ s τ - sSeq (r + 1) τ) t +
            deriv (g t) (sSeq r t) * (s t - sSeq (r + 1) t) =
              -(1 / 2) * (s t - sSeq r t) ^ 2 * iteratedDeriv 2 (g t) η)) := by
  refine ⟨(isRobinQuasilinearSeq_const_iff α g ζ₃ ζ₄ m n s).mpr hs,
    continuousOn_quasilinearRHS_const hg_t, ?_⟩
  rw [IsRobinSingularBVPSol_iff] at hs
  rcases hs with ⟨_, hs_diff0, hs_diff, hs_ode, hs_bc0, hs_bc1⟩
  intro sSeq hSeq r
  have hstep : IsRobinQuasilinearStep α g ζ₃ ζ₄ m n (sSeq r) (sSeq (r + 1)) :=
    (IsRobinQuasilinearSeq_iff α g ζ₃ ζ₄ m n sSeq).mp hSeq r
  rw [IsRobinQuasilinearStep_iff] at hstep
  rcases hstep with ⟨_, hnext_diff0, hnext_diff, hnext_ode, hnext_bc0, hnext_bc1⟩
  have hone : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hd0 : deriv (fun τ ↦ s τ - sSeq (r + 1) τ) 0 = deriv s 0 - deriv (sSeq (r + 1)) 0 :=
      (hs_diff0.hasDerivAt.sub hnext_diff0.hasDerivAt).deriv
    rw [hd0]
    linarith
  · have hd1 : deriv (fun τ ↦ s τ - sSeq (r + 1) τ) 1 = deriv s 1 - deriv (sSeq (r + 1)) 1 :=
      ((hs_diff 1 hone).1.hasDerivAt.sub (hnext_diff 1 hone).1.hasDerivAt).deriv
    rw [hd1]
    linarith
  · intro t ht
    exact exists_singularBVPOp_eq_quadratic_of_quasilinearStep α
      (hg_s t (Set.Ioc_subset_Icc_self ht)) (hnext_ode t ht)
  · intro t ht
    exact exists_error_ode_of_quasilinearStep α (hg_s t (Set.Ioc_subset_Icc_self ht))
      (hs_diff t ht).1 (hnext_diff t ht).1 (hs_ode t ht) (hnext_ode t ht)
  · intro t ht
    have ht_ioc : t ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self ht
    obtain ⟨η, hη_mem, herr⟩ :=
      exists_error_ode_of_quasilinearStep α (hg_s t (Set.Ioc_subset_Icc_self ht_ioc))
        (hs_diff t ht_ioc).1 (hnext_diff t ht_ioc).1 (hs_ode t ht_ioc) (hnext_ode t ht_ioc)
    refine ⟨η, hη_mem, ?_⟩
    rw [iteratedDeriv_two_sub_of_mem_Ioo ht hs_diff hnext_diff]
    exact herr

/-! ### Specialization to Chambre's Thermal-Explosion Problem and Non-Vacuity Witnesses -/

/-- Explicit evaluation of `quasilinearRHS` for Chambre's Arrhenius/Frank-Kamenetskii exponential
nonlinearity `fun _ u ↦ δ * Real.exp u`. -/
theorem quasilinearRHS_poissonBoltzmann (δ : ℝ) (θPrev θNext : ℝ → ℝ) (z : ℝ) :
    quasilinearRHS (fun _ u ↦ δ * Real.exp u) θPrev θNext z =
      -δ * Real.exp (θPrev z) * (1 + θNext z - θPrev z) := by
  have hd : HasDerivAt (fun u : ℝ ↦ δ * Real.exp u) (δ * Real.exp (θPrev z)) (θPrev z) := by
    simpa using (Real.hasDerivAt_exp (θPrev z)).const_mul δ
  rw [quasilinearRHS_apply, hd.deriv]
  ring

/-- Explicit linear-operator form of `quasilinearBVPOp` for Chambre's symmetric Poisson–Boltzmann
thermal-explosion equation with geometry factor `κ` and Frank-Kamenetskii parameter `δ`. -/
theorem quasilinearBVPOp_poissonBoltzmann (κ δ : ℝ) (θPrev θNext : ℝ → ℝ) (z : ℝ) :
    quasilinearBVPOp κ (fun _ u ↦ δ * Real.exp u) θPrev θNext z =
      iteratedDeriv 2 θNext z + (κ / z) * deriv θNext z +
        δ * Real.exp (θPrev z) * θNext z + δ * Real.exp (θPrev z) * (1 - θPrev z) := by
  rw [quasilinearBVPOp_apply, quasilinearRHS_poissonBoltzmann]
  ring

/-- Concrete intended-domain instantiation of `quasilinearization_robin` on Chambre's exact
nonlinear cylindrical thermal-explosion profile `chambreCylindricalSol` (`κ = 1`, `δ = 2`,
`g(z, u) = 2 * exp u`, `θ'(0) = 0`, `θ(1) = 0`), witnessing joint satisfiability of all hypotheses
on a genuine non-polynomial singular thermal-explosion solution. -/
theorem quasilinearization_chambreCylindricalSol :
    IsRobinQuasilinearSeq 1 (fun _ u ↦ 2 * Real.exp u) 0 0 1 0 (fun _ ↦ chambreCylindricalSol) ∧
      (∀ c : ℝ, ContinuousOn
        (fun z ↦ quasilinearRHS (fun _ u ↦ 2 * Real.exp u) (fun _ ↦ c) (fun _ ↦ c) z)
        (Set.Icc 0 1)) ∧
      (∀ θSeq : ℕ → ℝ → ℝ,
        IsRobinQuasilinearSeq 1 (fun _ u ↦ 2 * Real.exp u) 0 0 1 0 θSeq → ∀ r : ℕ,
          (deriv (fun τ ↦ chambreCylindricalSol τ - θSeq (r + 1) τ) 0 = 0 ∧
            1 * (chambreCylindricalSol 1 - θSeq (r + 1) 1) +
              0 * deriv (fun τ ↦ chambreCylindricalSol τ - θSeq (r + 1) τ) 1 = 0) ∧
          (∀ z ∈ Set.Ioc (0 : ℝ) 1, ∃ ξ ∈ Set.uIcc (θSeq r z) (θSeq (r + 1) z),
            singularBVPOp 1 (fun _ u ↦ 2 * Real.exp u) (θSeq (r + 1)) z =
              (1 / 2) * (θSeq (r + 1) z - θSeq r z) ^ 2 *
                iteratedDeriv 2 (fun u : ℝ ↦ 2 * Real.exp u) ξ) ∧
          (∀ z ∈ Set.Ioc (0 : ℝ) 1, ∃ η ∈ Set.uIcc (θSeq r z) (chambreCylindricalSol z),
            (iteratedDeriv 2 chambreCylindricalSol z - iteratedDeriv 2 (θSeq (r + 1)) z) +
              ((1 : ℝ) / z) * deriv (fun τ ↦ chambreCylindricalSol τ - θSeq (r + 1) τ) z +
              deriv (fun u : ℝ ↦ 2 * Real.exp u) (θSeq r z) *
                (chambreCylindricalSol z - θSeq (r + 1) z) =
                -(1 / 2) * (chambreCylindricalSol z - θSeq r z) ^ 2 *
                  iteratedDeriv 2 (fun u : ℝ ↦ 2 * Real.exp u) η) ∧
          (∀ z ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.uIcc (θSeq r z) (chambreCylindricalSol z),
            iteratedDeriv 2 (fun τ ↦ chambreCylindricalSol τ - θSeq (r + 1) τ) z +
              ((1 : ℝ) / z) * deriv (fun τ ↦ chambreCylindricalSol τ - θSeq (r + 1) τ) z +
              deriv (fun u : ℝ ↦ 2 * Real.exp u) (θSeq r z) *
                (chambreCylindricalSol z - θSeq (r + 1) z) =
                -(1 / 2) * (chambreCylindricalSol z - θSeq r z) ^ 2 *
                  iteratedDeriv 2 (fun u : ℝ ↦ 2 * Real.exp u) η)) :=
  quasilinearization_robin
    (fun _ ↦ continuousOn_const)
    (fun _ _ ↦ contDiff_const.mul Real.contDiff_exp)
    isRobinSingularBVPSol_chambreCylindricalSol

/-- Concrete instantiation of `quasilinearization_dirichlet` on the parabolic Dirichlet singular BVP
solution `s(t) = 1 - t^2` (`isDirichletSingularBVPSol_one_sub_sq`) for arbitrary shape factor
`α`. -/
theorem quasilinearization_dirichlet_one_sub_sq (α : ℝ) :
    IsDirichletQuasilinearSeq α (fun _ _ ↦ 2 * (1 + α)) 1 0 (fun _ t ↦ 1 - t ^ 2) ∧
      (∀ c : ℝ, ContinuousOn
        (fun t ↦ quasilinearRHS (fun _ _ ↦ 2 * (1 + α)) (fun _ ↦ c) (fun _ ↦ c) t)
        (Set.Icc 0 1)) ∧
      (∀ sSeq : ℕ → ℝ → ℝ,
        IsDirichletQuasilinearSeq α (fun _ _ ↦ 2 * (1 + α)) 1 0 sSeq → ∀ r : ℕ,
          ((((fun t ↦ 1 - t ^ 2) - sSeq (r + 1) : ℝ → ℝ) 0 = 0) ∧
            (((fun t ↦ 1 - t ^ 2) - sSeq (r + 1) : ℝ → ℝ) 1 = 0)) ∧
          (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ ξ ∈ Set.uIcc (sSeq r t) (sSeq (r + 1) t),
            singularBVPOp α (fun _ _ ↦ 2 * (1 + α)) (sSeq (r + 1)) t =
              (1 / 2) * (sSeq (r + 1) t - sSeq r t) ^ 2 *
                iteratedDeriv 2 (fun _ : ℝ ↦ 2 * (1 + α)) ξ) ∧
          (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (1 - t ^ 2),
            (iteratedDeriv 2 (fun τ : ℝ ↦ 1 - τ ^ 2) t - iteratedDeriv 2 (sSeq (r + 1)) t) +
              (α / t) * deriv (fun τ ↦ (1 - τ ^ 2) - sSeq (r + 1) τ) t +
              deriv (fun _ : ℝ ↦ 2 * (1 + α)) (sSeq r t) * ((1 - t ^ 2) - sSeq (r + 1) t) =
                -(1 / 2) * ((1 - t ^ 2) - sSeq r t) ^ 2 *
                  iteratedDeriv 2 (fun _ : ℝ ↦ 2 * (1 + α)) η) ∧
          (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (1 - t ^ 2),
            iteratedDeriv 2 (fun τ ↦ (1 - τ ^ 2) - sSeq (r + 1) τ) t +
              (α / t) * deriv (fun τ ↦ (1 - τ ^ 2) - sSeq (r + 1) τ) t +
              deriv (fun _ : ℝ ↦ 2 * (1 + α)) (sSeq r t) * ((1 - t ^ 2) - sSeq (r + 1) t) =
                -(1 / 2) * ((1 - t ^ 2) - sSeq r t) ^ 2 *
                  iteratedDeriv 2 (fun _ : ℝ ↦ 2 * (1 + α)) η)) :=
  quasilinearization_dirichlet
    (fun _ ↦ continuousOn_const)
    (fun _ _ ↦ contDiff_const)
    (isDirichletSingularBVPSol_one_sub_sq α)

end Papers.arxiv_2506_14814
