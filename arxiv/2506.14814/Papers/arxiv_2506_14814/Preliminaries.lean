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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Governing Singular BVPs, Tribonacci Numbers, and Tribonacci Polynomials

This module formalizes in Lean with standard axioms the governing chemical-reaction thermal balance
and nonlinear singular boundary value problem (NSBVP) formulations together with the foundational
theory of the Tribonacci sequence, the irrational Tribonacci constant, and the Tribonacci
polynomials over `ℝ`.

In thermal explosion theory, conductive heat loss balances monomolecular Arrhenius heat generation,
reducing under planar, cylindrical, or spherical vessel symmetry to Chambre's Poisson–Boltzmann
boundary value problem and more generally to second-order singular differential equations of the
form `s''(t) + (α / t) s'(t) + g(t, s(t)) = 0` on `(0, 1]` subject to Dirichlet or mixed
Neumann–Robin boundary conditions. We establish the algebraic thermal-balance identity, the general
singular operator and classical solution predicates, the specialization to Chambre's
Poisson–Boltzmann boundary value problem, and explicit smooth solutions witnessing joint hypothesis
satisfiability on genuine functions `ℝ → ℝ` (including Chambre's closed-form nonlinear cylindrical
thermal-explosion profile).

We then formalize the 1-indexed Tribonacci sequence `tribonacciSeq`, prove existence, uniqueness,
tight twelve-digit rational bounds, and irrationality of the Tribonacci constant `tribonacciConst`
solving `τ ^ 3 = τ ^ 2 + τ + 1` on `(0, ∞)`, and establish convergence of consecutive Tribonacci
ratios `tribonacciSeq (n + 1) / tribonacciSeq n → tribonacciConst` via an exact real Lyapunov
quadratic form. Finally, we construct the Tribonacci polynomials `tribonacciPoly : ℕ → Polynomial ℝ`
and prove coefficient nonnegativity, strict positivity on `(0, ∞)`, monicity, exact degree formulas,
strict degree monotonicity, `ℝ`-linear independence, and vanishing of finite linear combinations
whose evaluations vanish on `Set.Ioo (0 : ℝ) 1`.

## Main declarations

* `Papers.arxiv_2506_14814.arrheniusRate`, `Papers.arxiv_2506_14814.thermal_balance_arrhenius`:
  monomolecular Arrhenius reaction rate and steady-state thermal balance identity.
* `Papers.arxiv_2506_14814.poissonBoltzmannOp`, `Papers.arxiv_2506_14814.singularBVPOp`:
  Chambre's symmetric Poisson–Boltzmann differential operator and the general nonlinear singular
  differential operator `s''(t) + (α / t) s'(t) + g(t, s(t))`.
* `Papers.arxiv_2506_14814.IsDirichletSingularBVPSol`,
  `Papers.arxiv_2506_14814.IsRobinSingularBVPSol`: classical solution predicates for nonlinear
  singular BVPs on `[0, 1]` with Dirichlet and mixed Neumann–Robin boundary conditions.
* `Papers.arxiv_2506_14814.isRobinSingularBVPSol_poissonBoltzmann_iff`,
  `Papers.arxiv_2506_14814.chambreCylindricalSol`,
  `Papers.arxiv_2506_14814.isRobinSingularBVPSol_chambreCylindricalSol`: specialization of the
  Robin singular BVP to Chambre's Poisson–Boltzmann problem and verification on Chambre's exact
  cylindrical nonlinear solution.
* `Papers.arxiv_2506_14814.tribonacciSeq`,
  `Papers.arxiv_2506_14814.existsUnique_tribonacciConst`,
  `Papers.arxiv_2506_14814.tribonacciConst`,
  `Papers.arxiv_2506_14814.irrational_tribonacciConst`,
  `Papers.arxiv_2506_14814.tendsto_tribonacciSeq_ratio`: the Tribonacci numbers, unique positive
  root `tribonacciConst` of `τ ^ 3 = τ ^ 2 + τ + 1`, its irrationality, and convergence of the
  consecutive ratio `Γ_{n+1} / Γ_n → tribonacciConst`.
* `Papers.arxiv_2506_14814.tribonacciPoly`, `Papers.arxiv_2506_14814.tribonacciPoly_monic`,
  `Papers.arxiv_2506_14814.tribonacciPoly_degree_of_ge_two`,
  `Papers.arxiv_2506_14814.linearIndependent_tribonacciPoly`,
  `Papers.arxiv_2506_14814.eq_zero_of_sum_tribonacciPoly_eval_eq_zero_on_Ioo`: the Tribonacci
  polynomials, their monicity, degree growth, positivity, and linear independence on `(0, 1)`.

## Source correspondence

* Ankita Yadav and Amit K. Verma, *Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of
  Nonlinear Singular BVPs Arising in a Chemical Reaction*, `arXiv:2506.14814v1`
  (`NonOWCM_AY_2025.tex`):
  - Section 1: thermal balance `\label{P3_E1}`, Arrhenius law `\label{P3_E2}`, combined governing
    equation `\label{APS_eq1}`, Chambre's Poisson–Boltzmann equation, nonlinear singular BVP
    `\label{P3_L1}`, Dirichlet boundary conditions `\label{P3_eqn311}`, and mixed Neumann–Robin
    boundary conditions `\label{P3_eqn411}`.
  - Section 2, Subsection 2.1: Tribonacci
    recurrence, irrational ratio limit `1.839286755214...`, and Tribonacci polynomial recurrence
    `\label{eq1_P3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14814

/-! ### Governing Chemical-Reaction Thermal Balance and Nonlinear Singular BVPs -/

/-- Monomolecular Arrhenius reaction velocity `c * a * exp (-E / (R * temp))` in terms of reactant
concentration `c`, frequency factor `a`, activation energy `E`, gas constant `R`, and absolute
temperature `temp`. -/
@[expose] noncomputable def arrheniusRate (c a E R temp : ℝ) : ℝ :=
  c * a * Real.exp (-E / (R * temp))

/-- Function-level unfolding equation for `arrheniusRate`. -/
theorem arrheniusRate_def :
    arrheniusRate = fun c a E R temp ↦ c * a * Real.exp (-E / (R * temp)) :=
  rfl

/-- Pointwise evaluation of `arrheniusRate`. -/
@[simp, grind =]
theorem arrheniusRate_apply (c a E R temp : ℝ) :
    arrheniusRate c a E R temp = c * a * Real.exp (-E / (R * temp)) :=
  rfl

/-- `arrheniusRate` is nonnegative for nonnegative concentration and frequency factor. -/
theorem arrheniusRate_nonneg {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (E R temp : ℝ) :
    0 ≤ arrheniusRate c a E R temp := by
  rw [arrheniusRate_apply]
  positivity

/-- `arrheniusRate` is strictly positive for strictly positive concentration and frequency
factor. -/
theorem arrheniusRate_pos {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (E R temp : ℝ) :
    0 < arrheniusRate c a E R temp := by
  rw [arrheniusRate_apply]
  positivity

/-- Combining the conductive thermal balance `Λ * lapT = -Q * V` (for nonzero thermal conductivity
`Λ`) with the monomolecular Arrhenius rate `V = arrheniusRate c a E R temp` yields the steady-state
reaction-diffusion relation `lapT = -(Q / Λ) * c * a * exp (-E / (R * temp))`. -/
theorem thermal_balance_arrhenius {Λ lapT Q V c a E R temp : ℝ} (hΛ : Λ ≠ 0)
    (hbal : Λ * lapT = -Q * V) (hV : V = arrheniusRate c a E R temp) :
    lapT = -(Q / Λ) * c * a * Real.exp (-E / (R * temp)) := by
  have hlap : lapT = (-Q * V) / Λ := (eq_div_iff hΛ).mpr (by linarith)
  rw [hlap, hV, arrheniusRate_apply]
  ring

/-- Chambre's dimensionless symmetric Poisson–Boltzmann residual operator
`θ''(z) + (κ / z) * θ'(z) + δ * exp (θ(z))`, where `κ ∈ {0, 1, 2}` encodes planar, cylindrical, or
spherical vessel geometry and `δ` is the Frank-Kamenetskii parameter. -/
@[expose] noncomputable def poissonBoltzmannOp (κ δ : ℝ) (θ : ℝ → ℝ) (z : ℝ) : ℝ :=
  iteratedDeriv 2 θ z + (κ / z) * deriv θ z + δ * Real.exp (θ z)

/-- Function-level unfolding equation for `poissonBoltzmannOp`. -/
theorem poissonBoltzmannOp_def (κ δ : ℝ) (θ : ℝ → ℝ) :
    poissonBoltzmannOp κ δ θ =
      fun z ↦ iteratedDeriv 2 θ z + (κ / z) * deriv θ z + δ * Real.exp (θ z) :=
  rfl

/-- Pointwise evaluation of `poissonBoltzmannOp`. -/
@[simp, grind =]
theorem poissonBoltzmannOp_apply (κ δ : ℝ) (θ : ℝ → ℝ) (z : ℝ) :
    poissonBoltzmannOp κ δ θ z =
      iteratedDeriv 2 θ z + (κ / z) * deriv θ z + δ * Real.exp (θ z) :=
  rfl

/-- General second-order nonlinear singular differential operator
`s''(t) + (α / t) * s'(t) + g t (s t)` with shape factor `α` and nonlinearity `g`. -/
@[expose] noncomputable def singularBVPOp (α : ℝ) (g : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 s t + (α / t) * deriv s t + g t (s t)

/-- Function-level unfolding equation for `singularBVPOp`. -/
theorem singularBVPOp_def (α : ℝ) (g : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    singularBVPOp α g s = fun t ↦ iteratedDeriv 2 s t + (α / t) * deriv s t + g t (s t) :=
  rfl

/-- Pointwise evaluation of `singularBVPOp`. -/
@[simp, grind =]
theorem singularBVPOp_apply (α : ℝ) (g : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    singularBVPOp α g s t = iteratedDeriv 2 s t + (α / t) * deriv s t + g t (s t) :=
  rfl

private theorem iteratedDeriv_two_eq_deriv_deriv (s : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 s t = deriv (deriv s) t := by
  change iteratedDeriv (1 + 1) s t = deriv (deriv s) t
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Chambre's Poisson–Boltzmann operator is the specialization of `singularBVPOp` to shape factor
`κ` and autonomous exponential nonlinearity `fun _ u ↦ δ * Real.exp u`. -/
theorem poissonBoltzmannOp_eq_singularBVPOp (κ δ : ℝ) (θ : ℝ → ℝ) (z : ℝ) :
    poissonBoltzmannOp κ δ θ z = singularBVPOp κ (fun _ u ↦ δ * Real.exp u) θ z :=
  rfl

/-- Classical solution predicate for the nonlinear singular boundary value problem
`s''(t) + (α / t) * s'(t) + g(t, s(t)) = 0` on `(0, 1]` with Dirichlet boundary conditions
`s(0) = ζ₁` and `s(1) = ζ₂`. -/
@[expose] def IsDirichletSingularBVPSol (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ)
    (s : ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, singularBVPOp α g s t = 0) ∧
    s 0 = ζ₁ ∧ s 1 = ζ₂

/-- Unfolding equation for `IsDirichletSingularBVPSol`. -/
theorem IsDirichletSingularBVPSol_def (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ) (s : ℝ → ℝ) :
    IsDirichletSingularBVPSol α g ζ₁ ζ₂ s =
      (ContinuousOn s (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, singularBVPOp α g s t = 0) ∧
        s 0 = ζ₁ ∧ s 1 = ζ₂) :=
  rfl

/-- Logical characterization of `IsDirichletSingularBVPSol`. -/
@[simp, grind =]
theorem IsDirichletSingularBVPSol_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ) (s : ℝ → ℝ) :
    IsDirichletSingularBVPSol α g ζ₁ ζ₂ s ↔
      ContinuousOn s (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, singularBVPOp α g s t = 0) ∧
        s 0 = ζ₁ ∧ s 1 = ζ₂ :=
  Iff.rfl

/-- Classical solution predicate for the nonlinear singular boundary value problem
`s''(t) + (α / t) * s'(t) + g(t, s(t)) = 0` on `(0, 1]` with symmetry/Neumann condition
`s'(0) = ζ₃` at the singular endpoint and Robin condition `m * s(1) + n * s'(1) = ζ₄` at `t = 1`. -/
@[expose] def IsRobinSingularBVPSol (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ)
    (s : ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Icc 0 1) ∧
    DifferentiableAt ℝ s 0 ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, singularBVPOp α g s t = 0) ∧
    deriv s 0 = ζ₃ ∧ m * s 1 + n * deriv s 1 = ζ₄

/-- Unfolding equation for `IsRobinSingularBVPSol`. -/
theorem IsRobinSingularBVPSol_def (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ) (s : ℝ → ℝ) :
    IsRobinSingularBVPSol α g ζ₃ ζ₄ m n s =
      (ContinuousOn s (Set.Icc 0 1) ∧
        DifferentiableAt ℝ s 0 ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, singularBVPOp α g s t = 0) ∧
        deriv s 0 = ζ₃ ∧ m * s 1 + n * deriv s 1 = ζ₄) :=
  rfl

/-- Logical characterization of `IsRobinSingularBVPSol`. -/
@[simp, grind =]
theorem IsRobinSingularBVPSol_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m n : ℝ) (s : ℝ → ℝ) :
    IsRobinSingularBVPSol α g ζ₃ ζ₄ m n s ↔
      ContinuousOn s (Set.Icc 0 1) ∧
        DifferentiableAt ℝ s 0 ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, singularBVPOp α g s t = 0) ∧
        deriv s 0 = ζ₃ ∧ m * s 1 + n * deriv s 1 = ζ₄ :=
  Iff.rfl

/-- Chambre's symmetric Poisson–Boltzmann boundary value problem
`θ''(z) + (κ / z) * θ'(z) = -δ * exp (θ(z))` on `(0, 1]` with boundary conditions `θ'(0) = 0` and
`θ(1) = 0` is the specialization `IsRobinSingularBVPSol κ (fun _ u ↦ δ * Real.exp u) 0 0 1 0 θ`. -/
theorem isRobinSingularBVPSol_poissonBoltzmann_iff (κ δ : ℝ) (θ : ℝ → ℝ) :
    IsRobinSingularBVPSol κ (fun _ u ↦ δ * Real.exp u) 0 0 1 0 θ ↔
      ContinuousOn θ (Set.Icc 0 1) ∧
        DifferentiableAt ℝ θ 0 ∧
        (∀ z ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ θ z ∧ DifferentiableAt ℝ (deriv θ) z) ∧
        (∀ z ∈ Set.Ioc (0 : ℝ) 1,
          iteratedDeriv 2 θ z + (κ / z) * deriv θ z = -δ * Real.exp (θ z)) ∧
        deriv θ 0 = 0 ∧ θ 1 = 0 := by
  rw [IsRobinSingularBVPSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ?_ (and_congr_right fun _ ↦ by simp)
  refine forall₂_congr fun z _ ↦ ?_
  rw [singularBVPOp_apply]
  constructor <;> intro h <;> linarith

/-- Explicit parabolic profile `s(t) = 1 - t ^ 2` solving the Dirichlet singular BVP with shape
factor `α` and constant source `2 * (1 + α)`, witnessing joint satisfiability of
`IsDirichletSingularBVPSol` for every `α : ℝ`. -/
theorem isDirichletSingularBVPSol_one_sub_sq (α : ℝ) :
    IsDirichletSingularBVPSol α (fun _ _ ↦ 2 * (1 + α)) 1 0 (fun t ↦ 1 - t ^ 2) := by
  have hderiv1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := fun t ↦
    ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hderiv_eq : deriv (fun x : ℝ ↦ 1 - x ^ 2) = fun t ↦ -2 * t :=
    funext fun t ↦ (hderiv1 t).deriv
  have hderiv2 : ∀ t : ℝ, HasDerivAt (deriv (fun x : ℝ ↦ 1 - x ^ 2)) (-2) t := fun t ↦ by
    rw [hderiv_eq]
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  rw [IsDirichletSingularBVPSol_iff]
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · exact (continuous_const.sub (continuous_pow 2)).continuousOn
  · intro t _
    exact ⟨(hderiv1 t).differentiableAt, (hderiv2 t).differentiableAt⟩
  · intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    rw [singularBVPOp_apply, iteratedDeriv_two_eq_deriv_deriv, (hderiv2 t).deriv,
      (hderiv1 t).deriv]
    field_simp [ht0]
    ring

/-- Chambre's closed-form nonlinear cylindrical thermal-explosion profile
`θ(z) = 2 * log (2 / (z ^ 2 + 1))` for `κ = 1` and critical Frank-Kamenetskii parameter `δ = 2`. -/
@[expose] noncomputable def chambreCylindricalSol (z : ℝ) : ℝ :=
  2 * Real.log (2 / (z ^ 2 + 1))

/-- Function-level unfolding equation for `chambreCylindricalSol`. -/
theorem chambreCylindricalSol_def :
    chambreCylindricalSol = fun z ↦ 2 * Real.log (2 / (z ^ 2 + 1)) :=
  rfl

/-- Pointwise evaluation of `chambreCylindricalSol`. -/
@[simp, grind =]
theorem chambreCylindricalSol_apply (z : ℝ) :
    chambreCylindricalSol z = 2 * Real.log (2 / (z ^ 2 + 1)) :=
  rfl

/-- Chambre's exact cylindrical profile `chambreCylindricalSol` satisfies the nonlinear
Poisson–Boltzmann Robin singular BVP
`IsRobinSingularBVPSol 1 (fun _ u ↦ 2 * Real.exp u) 0 0 1 0`. -/
theorem isRobinSingularBVPSol_chambreCylindricalSol :
    IsRobinSingularBVPSol 1 (fun _ u ↦ 2 * Real.exp u) 0 0 1 0 chambreCylindricalSol := by
  have hden_pos : ∀ z : ℝ, 0 < z ^ 2 + 1 := fun z ↦ by positivity
  have hquot_pos : ∀ z : ℝ, 0 < 2 / (z ^ 2 + 1) := fun z ↦ div_pos zero_lt_two (hden_pos z)
  have hrew : chambreCylindricalSol = fun z : ℝ ↦ 2 * Real.log 2 - 2 * Real.log (z ^ 2 + 1) := by
    ext z
    unfold chambreCylindricalSol
    rw [Real.log_div two_ne_zero (ne_of_gt (hden_pos z))]
    ring
  have hpoly : ∀ z : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * z) z := fun z ↦
    ((hasDerivAt_pow 2 z).add_const (1 : ℝ)).congr_deriv (by ring)
  have hderiv1 : ∀ z : ℝ, HasDerivAt chambreCylindricalSol (-4 * z / (z ^ 2 + 1)) z := fun z ↦ by
    rw [hrew]
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x ^ 2 + 1)) (2 * z / (z ^ 2 + 1)) z :=
      (hpoly z).log (ne_of_gt (hden_pos z))
    have hsub : HasDerivAt (fun x : ℝ ↦ 2 * Real.log 2 - 2 * Real.log (x ^ 2 + 1))
        (0 - 2 * (2 * z / (z ^ 2 + 1))) z :=
      (hasDerivAt_const z (2 * Real.log 2)).sub (hlog.const_mul 2)
    exact hsub.congr_deriv (by ring)
  have hderiv_eq : deriv chambreCylindricalSol = fun z : ℝ ↦ -4 * z / (z ^ 2 + 1) :=
    funext fun z ↦ (hderiv1 z).deriv
  have hderiv2 : ∀ z : ℝ, HasDerivAt (deriv chambreCylindricalSol)
      ((-4 * (z ^ 2 + 1) - (-4 * z) * (2 * z)) / (z ^ 2 + 1) ^ 2) z := fun z ↦ by
    rw [hderiv_eq]
    have hnum : HasDerivAt (fun x : ℝ ↦ -4 * x) (-4) z := by
      simpa using (hasDerivAt_id z).const_mul (-4 : ℝ)
    exact hnum.div (hpoly z) (ne_of_gt (hden_pos z))
  rw [isRobinSingularBVPSol_poissonBoltzmann_iff]
  refine ⟨?_, (hderiv1 0).differentiableAt, ?_, ?_, ?_, ?_⟩
  · exact (Differentiable.continuous fun z ↦ (hderiv1 z).differentiableAt).continuousOn
  · intro z _
    exact ⟨(hderiv1 z).differentiableAt, (hderiv2 z).differentiableAt⟩
  · intro z hz
    have hz0 : z ≠ 0 := ne_of_gt hz.1
    have hden_ne : z ^ 2 + 1 ≠ 0 := ne_of_gt (hden_pos z)
    have hexp : Real.exp (chambreCylindricalSol z) = (2 / (z ^ 2 + 1)) ^ 2 := by
      unfold chambreCylindricalSol
      have h2 : (2 : ℝ) * Real.log (2 / (z ^ 2 + 1)) =
          ((2 : ℕ) : ℝ) * Real.log (2 / (z ^ 2 + 1)) := by norm_num
      rw [h2, Real.exp_nat_mul, Real.exp_log (hquot_pos z)]
    rw [iteratedDeriv_two_eq_deriv_deriv, (hderiv2 z).deriv, (hderiv1 z).deriv, hexp]
    field_simp [hz0, hden_ne]
    ring
  · rw [(hderiv1 0).deriv]
    norm_num
  · unfold chambreCylindricalSol
    norm_num

/-! ### Tribonacci Sequence, Irrational Tribonacci Constant, and Ratio Convergence -/

/-- The Tribonacci sequence `Γ_n` following the 1-indexed convention `Γ₁ = 1`, `Γ₂ = 1`, `Γ₃ = 2`,
and `Γ_n = Γ_{n-1} + Γ_{n-2} + Γ_{n-3}` for `n ≥ 4`, extended cleanly to `n = 0` via `Γ₀ = 0` so
that the three-term recurrence holds uniformly for all `n : ℕ`. -/
@[expose] def tribonacciSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => tribonacciSeq (n + 2) + tribonacciSeq (n + 1) + tribonacciSeq n

/-- `tribonacciSeq 0 = 0`. -/
@[simp]
theorem tribonacciSeq_zero : tribonacciSeq 0 = 0 :=
  rfl

/-- Initial value `Γ₁ = 1` of the Tribonacci sequence. -/
@[simp]
theorem tribonacciSeq_one : tribonacciSeq 1 = 1 :=
  rfl

/-- Initial value `Γ₂ = 1` of the Tribonacci sequence. -/
@[simp]
theorem tribonacciSeq_two : tribonacciSeq 2 = 1 :=
  rfl

/-- Initial value `Γ₃ = 2` of the Tribonacci sequence. -/
theorem tribonacciSeq_three : tribonacciSeq 3 = 2 :=
  rfl

/-- Value `Γ₄ = 4` of the Tribonacci sequence. -/
theorem tribonacciSeq_four : tribonacciSeq 4 = 4 :=
  rfl

/-- Uniform three-term shift recurrence for `tribonacciSeq`. -/
@[simp]
theorem tribonacciSeq_add_three (n : ℕ) :
    tribonacciSeq (n + 3) = tribonacciSeq (n + 2) + tribonacciSeq (n + 1) + tribonacciSeq n :=
  rfl

/-- Subtraction-indexed recurrence `Γ_n = Γ_{n-1} + Γ_{n-2} + Γ_{n-3}` for `n ≥ 4`. -/
theorem tribonacciSeq_rec_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    tribonacciSeq n = tribonacciSeq (n - 1) + tribonacciSeq (n - 2) + tribonacciSeq (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  change tribonacciSeq ((k + 1) + 3) =
    tribonacciSeq (k + 3) + tribonacciSeq (k + 2) + tribonacciSeq (k + 1)
  rw [tribonacciSeq_add_three]

/-- Every Tribonacci number `Γ_n` with `1 ≤ n` is strictly positive. -/
theorem tribonacciSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tribonacciSeq n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [tribonacciSeq_add_three]
      have hk : 0 < tribonacciSeq (k + 2) := ih (k + 2) (by omega) (by omega)
      omega

private theorem tribonacciSeq_lt_succ {n : ℕ} (hn : 2 ≤ n) :
    tribonacciSeq n < tribonacciSeq (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change tribonacciSeq (k + 2) < tribonacciSeq (k + 3)
  rw [tribonacciSeq_add_three]
  have hk : 0 < tribonacciSeq (k + 1) := tribonacciSeq_pos (by omega)
  omega

/-- Strict monotonicity `Γ_m < Γ_n` for `2 ≤ m < n`. -/
theorem tribonacciSeq_lt_of_lt {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    tribonacciSeq m < tribonacciSeq n := by
  induction hmn with
  | refl => exact tribonacciSeq_lt_succ hm
  | @step k hmk ih =>
    exact lt_trans ih (tribonacciSeq_lt_succ (le_trans hm (Nat.le_of_succ_le hmk)))

/-- Strict monotonicity of `tribonacciSeq` on `{n : ℕ | 2 ≤ n}`. -/
theorem tribonacciSeq_strictMonoOn : StrictMonoOn tribonacciSeq (Set.Ici 2) :=
  fun _ hm _ _ hmn ↦ tribonacciSeq_lt_of_lt hm hmn

/-- Monotonicity `Γ_m ≤ Γ_n` for `2 ≤ m ≤ n`. -/
theorem tribonacciSeq_mono_of_ge_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    tribonacciSeq m ≤ tribonacciSeq n :=
  tribonacciSeq_strictMonoOn.monotoneOn hm (le_trans hm hmn) hmn

/-- Global monotonicity of `tribonacciSeq` on `ℕ`. -/
theorem tribonacciSeq_mono : Monotone tribonacciSeq := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 => exact le_of_lt (tribonacciSeq_lt_succ (by omega))

private def tribonacciCubic (x : ℝ) : ℝ :=
  x ^ 3 - x ^ 2 - x - 1

private theorem strictMonoOn_tribonacciCubic : StrictMonoOn tribonacciCubic (Set.Ici 1) := by
  intro x hx y _ hxy
  change x ^ 3 - x ^ 2 - x - 1 < y ^ 3 - y ^ 2 - y - 1
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 < y := lt_of_le_of_lt hx1 hxy
  have hfac : (y ^ 3 - y ^ 2 - y - 1) - (x ^ 3 - x ^ 2 - x - 1) =
      (y - x) * (y * (y - 1) + x * (x - 1) + (y * x - 1)) := by ring
  have hpos1 : 0 < y * (y - 1) := mul_pos (by linarith) (by linarith)
  have hpos2 : 0 ≤ x * (x - 1) := mul_nonneg (by linarith) (by linarith)
  have hpos3 : 0 < y * x - 1 := by nlinarith
  have hdiff : 0 < (y ^ 3 - y ^ 2 - y - 1) - (x ^ 3 - x ^ 2 - x - 1) := by
    rw [hfac]
    exact mul_pos (by linarith) (by linarith)
  linarith

/-- There exists a unique positive real number `τ` satisfying the Tribonacci characteristic equation
`τ ^ 3 = τ ^ 2 + τ + 1`. -/
theorem existsUnique_tribonacciConst : ∃! τ : ℝ, 0 < τ ∧ τ ^ 3 = τ ^ 2 + τ + 1 := by
  have hcont : ContinuousOn tribonacciCubic (Set.Icc 1 2) := by
    unfold tribonacciCubic
    fun_prop
  have hivt : (0 : ℝ) ∈ Set.Icc (tribonacciCubic 1) (tribonacciCubic 2) := by
    unfold tribonacciCubic
    constructor <;> norm_num
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hivt
  refine ⟨τ, ⟨by linarith [hτ_mem.1], ?_⟩, ?_⟩
  · unfold tribonacciCubic at hτ_eq
    linarith
  · rintro y ⟨hy_pos, hy_eq⟩
    have hy_ge_one : 1 ≤ y := by
      by_contra hy_lt
      push Not at hy_lt
      have hy3 : y ^ 3 < 1 := by nlinarith [sq_nonneg y]
      have hrhs : 1 < y ^ 2 + y + 1 := by nlinarith [sq_nonneg y]
      linarith
    have hy_cubic : tribonacciCubic y = 0 := by
      unfold tribonacciCubic
      linarith
    exact strictMonoOn_tribonacciCubic.injOn hy_ge_one hτ_mem.1 (hy_cubic.trans hτ_eq.symm)

/-- The Tribonacci constant `τ ≈ 1.839286755214...`, defined as the unique positive real root of
`τ ^ 3 = τ ^ 2 + τ + 1`. -/
noncomputable def tribonacciConst : ℝ :=
  Classical.choose existsUnique_tribonacciConst.exists

/-- The Tribonacci constant is strictly positive. -/
theorem tribonacciConst_pos : 0 < tribonacciConst :=
  (Classical.choose_spec existsUnique_tribonacciConst.exists).1

/-- Defining cubic relation `tribonacciConst ^ 3 = tribonacciConst ^ 2 + tribonacciConst + 1`. -/
theorem tribonacciConst_pow_three :
    tribonacciConst ^ 3 = tribonacciConst ^ 2 + tribonacciConst + 1 :=
  (Classical.choose_spec existsUnique_tribonacciConst.exists).2

/-- Uniqueness characterization of `tribonacciConst` as the sole positive solution of
`τ ^ 3 = τ ^ 2 + τ + 1`. -/
theorem tribonacciConst_unique {τ : ℝ} (hpos : 0 < τ) (hpow : τ ^ 3 = τ ^ 2 + τ + 1) :
    τ = tribonacciConst :=
  existsUnique_tribonacciConst.unique ⟨hpos, hpow⟩
    ⟨tribonacciConst_pos, tribonacciConst_pow_three⟩

/-- Tight twelve-decimal-place rational enclosure
`1.839286755214 < tribonacciConst < 1.839286755215`. -/
theorem tribonacciConst_bounds :
    (1839286755214 : ℝ) / 10 ^ 12 < tribonacciConst ∧
      tribonacciConst < (1839286755215 : ℝ) / 10 ^ 12 := by
  have hτ_zero : tribonacciCubic tribonacciConst = 0 := by
    unfold tribonacciCubic
    linarith [tribonacciConst_pow_three]
  have hτ_ge_one : 1 ≤ tribonacciConst := by
    by_contra hlt
    push Not at hlt
    have hpos := tribonacciConst_pos
    have h3 : tribonacciConst ^ 3 < 1 := by nlinarith [sq_nonneg tribonacciConst]
    linarith [tribonacciConst_pow_three, sq_nonneg tribonacciConst]
  constructor
  · by_contra hle
    push Not at hle
    have hmono : tribonacciCubic tribonacciConst ≤
        tribonacciCubic ((1839286755214 : ℝ) / 10 ^ 12) :=
      strictMonoOn_tribonacciCubic.monotoneOn hτ_ge_one (by norm_num) hle
    rw [hτ_zero] at hmono
    unfold tribonacciCubic at hmono
    norm_num at hmono
  · by_contra hge
    push Not at hge
    have hmono : tribonacciCubic ((1839286755215 : ℝ) / 10 ^ 12) ≤
        tribonacciCubic tribonacciConst :=
      strictMonoOn_tribonacciCubic.monotoneOn (by norm_num) hτ_ge_one hge
    rw [hτ_zero] at hmono
    unfold tribonacciCubic at hmono
    norm_num at hmono

/-- The Tribonacci constant satisfies `1 < tribonacciConst`. -/
theorem one_lt_tribonacciConst : 1 < tribonacciConst := by
  linarith [tribonacciConst_bounds.1]

/-- The Tribonacci constant satisfies `tribonacciConst < 2`. -/
theorem tribonacciConst_lt_two : tribonacciConst < 2 := by
  linarith [tribonacciConst_bounds.2]

/-- The Tribonacci constant `tribonacciConst` is irrational. -/
theorem irrational_tribonacciConst : Irrational tribonacciConst := by
  rintro ⟨q, hq⟩
  have hpow_real : (q : ℝ) ^ 3 = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by
    rw [hq]
    exact tribonacciConst_pow_three
  have hpow_rat : q ^ 3 = q ^ 2 + q + 1 := by exact_mod_cast hpow_real
  have hmul_den : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hclear_rat : (q.num : ℚ) ^ 3 =
      (q.den : ℚ) * ((q.num : ℚ) ^ 2 + (q.num : ℚ) * (q.den : ℚ) + (q.den : ℚ) ^ 2) := by
    calc
      (q.num : ℚ) ^ 3 = (q * (q.den : ℚ)) ^ 3 := by rw [hmul_den]
      _ = q ^ 3 * (q.den : ℚ) ^ 3 := by ring
      _ = (q ^ 2 + q + 1) * (q.den : ℚ) ^ 3 := by rw [hpow_rat]
      _ = (q.den : ℚ) *
            ((q * (q.den : ℚ)) ^ 2 + (q * (q.den : ℚ)) * (q.den : ℚ) + (q.den : ℚ) ^ 2) := by
            ring
      _ = (q.den : ℚ) * ((q.num : ℚ) ^ 2 + (q.num : ℚ) * (q.den : ℚ) + (q.den : ℚ) ^ 2) := by
            rw [hmul_den]
  have hclear_int : q.num ^ 3 =
      (q.den : ℤ) * (q.num ^ 2 + q.num * (q.den : ℤ) + (q.den : ℤ) ^ 2) := by
    exact_mod_cast hclear_rat
  have hdvd_int : (q.den : ℤ) ∣ q.num ^ 3 := ⟨_, hclear_int⟩
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 3 := by
    rw [← Int.natAbs_pow]
    exact Int.natCast_dvd.mp hdvd_int
  have hcop : q.den.Coprime (q.num.natAbs ^ 3) :=
    (q.reduced.symm).pow_right 3
  have hden_one : q.den = 1 :=
    Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  have hq_int : (q : ℝ) = (q.num : ℝ) := by
    have hq_rat : q = (q.num : ℚ) := by
      rw [← Rat.num_div_den q, hden_one]
      simp
    exact_mod_cast hq_rat
  have hgt1 : (1 : ℝ) < (q.num : ℝ) := by linarith [one_lt_tribonacciConst, hq, hq_int]
  have hlt2 : (q.num : ℝ) < (2 : ℝ) := by linarith [tribonacciConst_lt_two, hq, hq_int]
  have hgt1_int : (1 : ℤ) < q.num := by exact_mod_cast hgt1
  have hlt2_int : q.num < (2 : ℤ) := by exact_mod_cast hlt2
  omega

/-- Consecutive Tribonacci ratios `Γ_{n+1} / Γ_n` converge to `tribonacciConst` as `n → ∞`. -/
theorem tendsto_tribonacciSeq_ratio :
    Filter.Tendsto (fun n : ℕ ↦ (tribonacciSeq (n + 1) : ℝ) / (tribonacciSeq n : ℝ))
      Filter.atTop (nhds tribonacciConst) := by
  let τ : ℝ := tribonacciConst
  let a : ℝ := τ - 1
  let b : ℝ := 1 / τ
  let δ : ℕ → ℝ := fun n ↦ (tribonacciSeq (n + 1) : ℝ) - τ * (tribonacciSeq n : ℝ)
  let E : ℕ → ℝ := fun n ↦ (δ (n + 1) + (a / 2) * δ n) ^ 2 + (b - a ^ 2 / 4) * (δ n) ^ 2
  have hτ_pos : 0 < τ := tribonacciConst_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  have hτ_gt1 : 1 < τ := one_lt_tribonacciConst
  have hτ_lt2 : τ < 2 := tribonacciConst_lt_two
  have hτ_pow : τ ^ 3 = τ ^ 2 + τ + 1 := tribonacciConst_pow_three
  have hδ_rec : ∀ n : ℕ, δ (n + 2) = -a * δ (n + 1) - b * δ n := fun n ↦ by
    dsimp only [δ, a, b]
    have hseq : (tribonacciSeq (n + 3) : ℝ) =
        (tribonacciSeq (n + 2) : ℝ) + (tribonacciSeq (n + 1) : ℝ) + (tribonacciSeq n : ℝ) := by
      exact_mod_cast tribonacciSeq_add_three n
    rw [hseq]
    field_simp [hτ_ne]
    linear_combination -(tribonacciSeq (n + 1) : ℝ) * hτ_pow
  have hE_step : ∀ n : ℕ, E (n + 1) = b * E n := fun n ↦ by
    dsimp only [E]
    rw [hδ_rec n]
    ring
  have hE_pow : ∀ n : ℕ, E n = b ^ n * E 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [hE_step k, ih, pow_succ']
      ring
  have hb_gt_half : 1 / 2 < b := by
    dsimp only [b]
    exact one_div_lt_one_div_of_lt hτ_pos hτ_lt2
  have hb_pos : 0 < b := by linarith
  have hb_lt_one : b < 1 := by
    dsimp only [b]
    rw [div_lt_iff₀ hτ_pos]
    linarith
  have ha_sq : a ^ 2 < 1 := by
    dsimp only [a]
    nlinarith
  have hcoef : 1 / 4 < b - a ^ 2 / 4 := by linarith
  have hE0_nonneg : 0 ≤ E 0 := by
    dsimp only [E]
    have h1 : 0 ≤ (δ 1 + a / 2 * δ 0) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (b - a ^ 2 / 4) * δ 0 ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hδ_sq_bound : ∀ n : ℕ, (δ n) ^ 2 ≤ 4 * E 0 * b ^ n := fun n ↦ by
    have hle1 : (1 / 4 : ℝ) * (δ n) ^ 2 ≤ (b - a ^ 2 / 4) * (δ n) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hcoef) (sq_nonneg _)
    have hle2 : (b - a ^ 2 / 4) * (δ n) ^ 2 ≤ E n := by
      dsimp only [E]
      linarith [sq_nonneg (δ (n + 1) + (a / 2) * δ n)]
    have hle3 : (1 / 4 : ℝ) * (δ n) ^ 2 ≤ b ^ n * E 0 :=
      (hle1.trans hle2).trans_eq (hE_pow n)
    linarith
  have hpow_zero : Filter.Tendsto (fun n : ℕ ↦ 4 * E 0 * b ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hb_pos) hb_lt_one).const_mul
      (4 * E 0)
  have hδ_sq_zero : Filter.Tendsto (fun n : ℕ ↦ (δ n) ^ 2) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n ↦ sq_nonneg (δ n)) hδ_sq_bound hpow_zero
  have habs_δ_zero : Filter.Tendsto (fun n : ℕ ↦ |δ n|) Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hδ_sq_zero
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using hsqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ habs_δ_zero
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hseq_pos : 1 ≤ tribonacciSeq n := tribonacciSeq_pos hn
  have hseq_real : (1 : ℝ) ≤ (tribonacciSeq n : ℝ) := by exact_mod_cast hseq_pos
  have hseq_ne : (tribonacciSeq n : ℝ) ≠ 0 := by linarith
  have hdiff : (tribonacciSeq (n + 1) : ℝ) / (tribonacciSeq n : ℝ) - τ =
      δ n / (tribonacciSeq n : ℝ) := by
    dsimp only [δ]
    field_simp [hseq_ne]
  rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos (by linarith : 0 < (tribonacciSeq n : ℝ))]
  exact div_le_self (abs_nonneg (δ n)) hseq_real

/-! ### Tribonacci Polynomials, Degree Growth, Positivity, and Linear Independence -/

/-- The sequence of Tribonacci polynomials `T_l ∈ ℝ[X]`, defined by `T_0(X) = 1`, `T_1(X) = X`,
`T_2(X) = X ^ 2`, and `T_l(X) = X ^ 2 * T_{l-1}(X) + X * T_{l-2}(X) + T_{l-3}(X)` for `l ≥ 3`. -/
@[expose] noncomputable def tribonacciPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | 2 => Polynomial.X ^ 2
  | l + 3 =>
    Polynomial.X ^ 2 * tribonacciPoly (l + 2) +
      Polynomial.X * tribonacciPoly (l + 1) + tribonacciPoly l

/-- `tribonacciPoly 0 = 1`. -/
@[simp]
theorem tribonacciPoly_zero : tribonacciPoly 0 = 1 :=
  rfl

/-- `tribonacciPoly 1 = X`. -/
@[simp]
theorem tribonacciPoly_one : tribonacciPoly 1 = Polynomial.X :=
  rfl

/-- `tribonacciPoly 2 = X ^ 2`. -/
@[simp]
theorem tribonacciPoly_two : tribonacciPoly 2 = Polynomial.X ^ 2 :=
  rfl

/-- Shift recurrence for `tribonacciPoly`. -/
@[simp]
theorem tribonacciPoly_add_three (l : ℕ) :
    tribonacciPoly (l + 3) =
      Polynomial.X ^ 2 * tribonacciPoly (l + 2) +
        Polynomial.X * tribonacciPoly (l + 1) + tribonacciPoly l :=
  rfl

/-- Explicit expansion `tribonacciPoly 3 = X ^ 4 + X ^ 2 + 1`. -/
theorem tribonacciPoly_three :
    tribonacciPoly 3 = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 := by
  change tribonacciPoly (0 + 3) = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1
  rw [tribonacciPoly_add_three, tribonacciPoly_two, tribonacciPoly_one, tribonacciPoly_zero]
  ring

/-- Subtraction-indexed recurrence `T_l = X ^ 2 * T_{l-1} + X * T_{l-2} + T_{l-3}` for `l ≥ 3`. -/
theorem tribonacciPoly_of_ge_three {l : ℕ} (hl : 3 ≤ l) :
    tribonacciPoly l =
      Polynomial.X ^ 2 * tribonacciPoly (l - 1) +
        Polynomial.X * tribonacciPoly (l - 2) + tribonacciPoly (l - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  simp

/-- Pointwise evaluation `T_0(t) = 1`. -/
@[grind =]
theorem tribonacciPoly_eval_zero_idx (t : ℝ) : (tribonacciPoly 0).eval t = 1 := by
  simp

/-- Pointwise evaluation `T_1(t) = t`. -/
@[grind =]
theorem tribonacciPoly_eval_one_idx (t : ℝ) : (tribonacciPoly 1).eval t = t := by
  simp

/-- Pointwise evaluation `T_2(t) = t ^ 2`. -/
@[grind =]
theorem tribonacciPoly_eval_two_idx (t : ℝ) : (tribonacciPoly 2).eval t = t ^ 2 := by
  simp

/-- Pointwise shift recurrence for `(tribonacciPoly (l + 3)).eval t`. -/
@[grind =]
theorem tribonacciPoly_eval_add_three (l : ℕ) (t : ℝ) :
    (tribonacciPoly (l + 3)).eval t =
      t ^ 2 * (tribonacciPoly (l + 2)).eval t +
        t * (tribonacciPoly (l + 1)).eval t + (tribonacciPoly l).eval t := by
  simp

/-- Pointwise recurrence `T_l(t) = t ^ 2 * T_{l-1}(t) + t * T_{l-2}(t) + T_{l-3}(t)` for `3 ≤ l`. -/
theorem tribonacciPoly_eval_of_ge_three {l : ℕ} (hl : 3 ≤ l) (t : ℝ) :
    (tribonacciPoly l).eval t =
      t ^ 2 * (tribonacciPoly (l - 1)).eval t +
        t * (tribonacciPoly (l - 2)).eval t + (tribonacciPoly (l - 3)).eval t := by
  rw [tribonacciPoly_of_ge_three hl]
  simp

/-- Evaluating `tribonacciPoly l` at `t = 1` for `2 ≤ l` yields `Γ_l + Γ_{l-2}`. -/
theorem tribonacciPoly_eval_one_of_ge_two {l : ℕ} (hl : 2 ≤ l) :
    (tribonacciPoly l).eval 1 = (tribonacciSeq l + tribonacciSeq (l - 2) : ℝ) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    match l with
    | 0 => omega
    | 1 => omega
    | 2 => simp
    | 3 =>
      rw [tribonacciPoly_three]
      norm_num
    | k + 4 =>
      change (tribonacciPoly ((k + 1) + 3)).eval 1 =
        (tribonacciSeq ((k + 1) + 3) + tribonacciSeq (k + 2) : ℝ)
      rw [tribonacciPoly_eval_add_three]
      have h1 := ih (k + 3) (by omega) (by omega)
      have h2 := ih (k + 2) (by omega) (by omega)
      have h3 : (tribonacciPoly (k + 1)).eval 1 =
          if k = 0 then 1 else (tribonacciSeq (k + 1) + tribonacciSeq (k - 1) : ℝ) := by
        split_ifs with hk0
        · subst hk0
          simp
        · exact ih (k + 1) (by omega) (by omega)
      cases k with
      | zero =>
        simp only [Nat.zero_add, ↓reduceIte] at h1 h2 h3 ⊢
        rw [h1, h2, h3]
        norm_num
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at h3
        have hrec1 : (tribonacciSeq (m + 5) : ℝ) =
            (tribonacciSeq (m + 4) : ℝ) + (tribonacciSeq (m + 3) : ℝ) +
              (tribonacciSeq (m + 2) : ℝ) := by
          exact_mod_cast tribonacciSeq_add_three (m + 2)
        have hrec2 : (tribonacciSeq (m + 3) : ℝ) =
            (tribonacciSeq (m + 2) : ℝ) + (tribonacciSeq (m + 1) : ℝ) +
              (tribonacciSeq m : ℝ) := by
          exact_mod_cast tribonacciSeq_add_three m
        change 1 ^ 2 * (tribonacciPoly (m + 4)).eval 1 +
            1 * (tribonacciPoly (m + 3)).eval 1 + (tribonacciPoly (m + 2)).eval 1 =
          (tribonacciSeq (m + 5) + tribonacciSeq (m + 3) : ℝ)
        have hm4 : m + 4 - 2 = m + 2 := by omega
        have hm3 : m + 3 - 2 = m + 1 := by omega
        rw [hm4] at h1
        rw [hm3] at h2
        linarith

/-- Every coefficient of `tribonacciPoly l` is nonnegative. -/
theorem tribonacciPoly_coeff_nonneg (l d : ℕ) : 0 ≤ (tribonacciPoly l).coeff d := by
  induction l using Nat.strongRecOn generalizing d with
  | ind l ih =>
    match l with
    | 0 =>
      rw [tribonacciPoly_zero, Polynomial.coeff_one]
      split_ifs <;> norm_num
    | 1 =>
      rw [tribonacciPoly_one, Polynomial.coeff_X]
      split_ifs <;> norm_num
    | 2 =>
      rw [tribonacciPoly_two, Polynomial.coeff_X_pow]
      split_ifs <;> norm_num
    | k + 3 =>
      rw [tribonacciPoly_add_three, Polynomial.coeff_add, Polynomial.coeff_add]
      have h1 : 0 ≤ (Polynomial.X ^ 2 * tribonacciPoly (k + 2)).coeff d := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs
        · exact ih (k + 2) (by omega) (d - 2)
        · exact le_rfl
      have h2 : 0 ≤ (Polynomial.X * tribonacciPoly (k + 1)).coeff d := by
        have h2' : (0 : ℝ) ≤ (Polynomial.X ^ 1 * tribonacciPoly (k + 1)).coeff d := by
          rw [Polynomial.coeff_X_pow_mul']
          split_ifs
          · exact ih (k + 1) (by omega) (d - 1)
          · exact le_rfl
        simpa using h2'
      have h3 : 0 ≤ (tribonacciPoly k).coeff d := ih k (by omega) d
      linarith

/-- For every `l : ℕ` and `0 ≤ t`, `(tribonacciPoly l).eval t` is nonnegative. -/
theorem tribonacciPoly_eval_nonneg (l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (tribonacciPoly l).eval t := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    match l with
    | 0 => simp
    | 1 => simpa using ht
    | 2 =>
      rw [tribonacciPoly_eval_two_idx]
      positivity
    | k + 3 =>
      rw [tribonacciPoly_eval_add_three]
      have h1 := ih (k + 2) (by omega)
      have h2 := ih (k + 1) (by omega)
      have h3 := ih k (by omega)
      positivity

/-- For every `l : ℕ` and `0 < t`, `(tribonacciPoly l).eval t` is strictly positive. -/
theorem tribonacciPoly_eval_pos (l : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < (tribonacciPoly l).eval t := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    match l with
    | 0 => simp
    | 1 => simpa using ht
    | 2 =>
      rw [tribonacciPoly_eval_two_idx]
      positivity
    | k + 3 =>
      rw [tribonacciPoly_eval_add_three]
      have h1 := ih (k + 2) (by omega)
      have h2 := ih (k + 1) (by omega)
      have h3 := ih k (by omega)
      positivity

private def tribonacciDegSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | l + 2 => 2 * l + 2

private theorem tribonacciPoly_monic_and_degree_aux (l : ℕ) :
    (tribonacciPoly l).Monic ∧
      (tribonacciPoly l).degree = (tribonacciDegSeq l : WithBot ℕ) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    match l with
    | 0 =>
      exact ⟨Polynomial.monic_one, Polynomial.degree_one⟩
    | 1 =>
      exact ⟨Polynomial.monic_X, Polynomial.degree_X⟩
    | 2 =>
      exact ⟨Polynomial.monic_X_pow 2, Polynomial.degree_X_pow 2⟩
    | k + 3 =>
      obtain ⟨hmon2, hdeg2⟩ := ih (k + 2) (by omega)
      obtain ⟨_hmon1, hdeg1⟩ := ih (k + 1) (by omega)
      obtain ⟨_hmon0, hdeg0⟩ := ih k (by omega)
      let p : Polynomial ℝ := Polynomial.X ^ 2 * tribonacciPoly (k + 2)
      let q₁ : Polynomial ℝ := Polynomial.X * tribonacciPoly (k + 1)
      let q₂ : Polynomial ℝ := tribonacciPoly k
      have hp_monic : p.Monic := (Polynomial.monic_X_pow 2).mul hmon2
      have hp_deg : p.degree = ((2 * k + 4 : ℕ) : WithBot ℕ) := by
        dsimp only [p]
        rw [Polynomial.degree_mul, Polynomial.degree_X_pow 2, hdeg2]
        change ((2 : ℕ) : WithBot ℕ) + ((2 * k + 2 : ℕ) : WithBot ℕ) =
          ((2 * k + 4 : ℕ) : WithBot ℕ)
        exact_mod_cast (by omega : 2 + (2 * k + 2) = 2 * k + 4)
      have hq1_lt : q₁.degree < p.degree := by
        dsimp only [q₁]
        rw [Polynomial.degree_mul, Polynomial.degree_X, hdeg1, hp_deg]
        cases k with
        | zero => decide
        | succ m =>
          change ((1 : ℕ) : WithBot ℕ) + ((2 * m + 2 : ℕ) : WithBot ℕ) <
            ((2 * (m + 1) + 4 : ℕ) : WithBot ℕ)
          exact_mod_cast (by omega : 1 + (2 * m + 2) < 2 * (m + 1) + 4)
      have hq2_lt : q₂.degree < p.degree := by
        dsimp only [q₂]
        rw [hdeg0, hp_deg]
        match k with
        | 0 => decide
        | 1 => decide
        | m + 2 =>
          change ((2 * m + 2 : ℕ) : WithBot ℕ) < ((2 * (m + 2) + 4 : ℕ) : WithBot ℕ)
          exact_mod_cast (by omega : 2 * m + 2 < 2 * (m + 2) + 4)
      have hq_lt : (q₁ + q₂).degree < p.degree :=
        lt_of_le_of_lt (Polynomial.degree_add_le q₁ q₂) (max_lt hq1_lt hq2_lt)
      have hsum : tribonacciPoly (k + 3) = p + (q₁ + q₂) := by
        rw [tribonacciPoly_add_three, add_assoc]
      rw [hsum]
      refine ⟨hp_monic.add_of_left hq_lt, ?_⟩
      rw [Polynomial.degree_add_eq_left_of_degree_lt hq_lt, hp_deg]
      exact_mod_cast (by omega : 2 * k + 4 = 2 * (k + 1) + 2)

/-- Every Tribonacci polynomial `tribonacciPoly l` is monic. -/
theorem tribonacciPoly_monic (l : ℕ) : (tribonacciPoly l).Monic :=
  (tribonacciPoly_monic_and_degree_aux l).1

/-- Every Tribonacci polynomial `tribonacciPoly l` is nonzero in `ℝ[X]`. -/
theorem tribonacciPoly_ne_zero (l : ℕ) : tribonacciPoly l ≠ 0 :=
  (tribonacciPoly_monic l).ne_zero

/-- `degree (tribonacciPoly 0) = 0`. -/
theorem tribonacciPoly_degree_zero : (tribonacciPoly 0).degree = 0 :=
  (tribonacciPoly_monic_and_degree_aux 0).2

/-- `degree (tribonacciPoly 1) = 1`. -/
theorem tribonacciPoly_degree_one : (tribonacciPoly 1).degree = 1 :=
  (tribonacciPoly_monic_and_degree_aux 1).2

/-- For every `l ≥ 2`, `tribonacciPoly l` has exact degree `2 * l - 2`. -/
theorem tribonacciPoly_degree_of_ge_two {l : ℕ} (hl : 2 ≤ l) :
    (tribonacciPoly l).degree = ((2 * l - 2 : ℕ) : WithBot ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  rw [(tribonacciPoly_monic_and_degree_aux (k + 2)).2]
  exact_mod_cast (by omega : 2 * k + 2 = 2 * (k + 2) - 2)

/-- For every `l ≥ 2`, `tribonacciPoly l` is nonzero and has `natDegree` equal to `2 * l - 2`. -/
theorem tribonacciPoly_natDegree_of_ge_two {l : ℕ} (hl : 2 ≤ l) :
    Polynomial.natDegree (tribonacciPoly l) = 2 * l - 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some (tribonacciPoly_degree_of_ge_two hl)

/-- The degrees `(tribonacciPoly l).degree` form a strictly increasing sequence in `WithBot ℕ`. -/
theorem tribonacciPoly_degree_strictMono : StrictMono fun l ↦ (tribonacciPoly l).degree := by
  refine strictMono_nat_of_lt_succ fun l ↦ ?_
  rw [(tribonacciPoly_monic_and_degree_aux l).2, (tribonacciPoly_monic_and_degree_aux (l + 1)).2]
  match l with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    change ((2 * k + 2 : ℕ) : WithBot ℕ) < ((2 * (k + 1) + 2 : ℕ) : WithBot ℕ)
    exact_mod_cast (by omega : 2 * k + 2 < 2 * (k + 1) + 2)

/-- The family of Tribonacci polynomials `tribonacciPoly : ℕ → Polynomial ℝ` is linearly
independent over `ℝ`. -/
theorem linearIndependent_tribonacciPoly : LinearIndependent ℝ tribonacciPoly := by
  rw [linearIndependent_iff']
  intro s g hsum l₀ hl₀
  by_contra hne
  let s' : Finset ℕ := s.filter fun l ↦ g l ≠ 0
  have hs'_nonempty : s'.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨hl₀, hne⟩⟩
  let m : ℕ := s'.max' hs'_nonempty
  have hm_mem : m ∈ s' := Finset.max'_mem s' hs'_nonempty
  have hm_s : m ∈ s := (Finset.mem_filter.mp hm_mem).1
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  let d : ℕ := (tribonacciPoly m).natDegree
  have hcoeff0 : (∑ l ∈ s, g l • tribonacciPoly l).coeff d = 0 := by
    rw [hsum, Polynomial.coeff_zero]
  rw [Polynomial.finsetSum_coeff] at hcoeff0
  have hsingle : (∑ l ∈ s, (g l • tribonacciPoly l).coeff d) = g m := by
    rw [Finset.sum_eq_single m]
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_natDegree,
        (tribonacciPoly_monic m).leadingCoeff, mul_one]
    · intro l hl hlm
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      by_cases hgl : g l = 0
      · rw [hgl, zero_mul]
      · have hl_s' : l ∈ s' := Finset.mem_filter.mpr ⟨hl, hgl⟩
        have hl_lt : l < m := lt_of_le_of_ne (Finset.le_max' s' l hl_s') hlm
        have hdeg_lt : (tribonacciPoly l).degree < (tribonacciPoly m).degree :=
          tribonacciPoly_degree_strictMono hl_lt
        have hnat_lt : (tribonacciPoly l).natDegree < d :=
          Polynomial.natDegree_lt_natDegree (tribonacciPoly_ne_zero l) hdeg_lt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hnat_lt, mul_zero]
    · intro hm_not
      exact absurd hm_s hm_not
  exact hgm (hsingle.symm.trans hcoeff0)

/-- If a finite linear combination `∑ m : Fin M, c m * T_m(t)` of the first `M` Tribonacci
polynomials vanishes everywhere on the open unit interval `Set.Ioo (0 : ℝ) 1`, then all
coefficients `c m` vanish. -/
theorem eq_zero_of_sum_tribonacciPoly_eval_eq_zero_on_Ioo {M : ℕ} {c : Fin M → ℝ}
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (∑ m : Fin M, c m * (tribonacciPoly m).eval t) = 0) :
    c = 0 := by
  let P : Polynomial ℝ := ∑ m : Fin M, c m • tribonacciPoly m
  have hP_zero : P = 0 := by
    by_contra hP_ne
    let pts : Fin (P.natDegree + 1) → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      dsimp only [pts] at hij
      have hi : ((i : ℝ) + 2) ≠ 0 := by positivity
      have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
      have heq_real : (i : ℝ) = (j : ℝ) := by
        field_simp [hi, hj] at hij
        linarith
      exact Fin.ext (Nat.cast_injective heq_real)
    have hpts_mem : ∀ k : Fin (P.natDegree + 1), pts k ∈ P.roots.toFinset := fun k ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      have hk_ioo : pts k ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp only [pts]
        constructor
        · positivity
        · rw [div_lt_iff₀ (by positivity)]
          linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℝ))]
      change Polynomial.eval₂ (RingHom.id ℝ) (pts k) P = 0
      dsimp only [P]
      rw [← Polynomial.coe_eval₂RingHom, map_sum]
      simpa [Polynomial.eval₂_id, Polynomial.eval_smul, smul_eq_mul] using h (pts k) hk_ioo
    have hcard1 : P.natDegree + 1 ≤ P.roots.toFinset.card := by
      have hinj := @Finset.card_le_card_of_injOn _ _
        (Finset.univ : Finset (Fin (P.natDegree + 1))) P.roots.toFinset pts
        (fun k _ ↦ hpts_mem k) (fun _ _ _ _ hij ↦ hpts_inj hij)
      simpa using hinj
    have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    omega
  have hlin : LinearIndependent ℝ (fun m : Fin M ↦ tribonacciPoly m) :=
    linearIndependent_tribonacciPoly.comp Fin.val Fin.val_injective
  funext m
  exact Fintype.linearIndependent_iff.mp hlin c hP_zero m

/-- Corollary of `eq_zero_of_sum_tribonacciPoly_eval_eq_zero_on_Ioo`: a finite linear combination
of Tribonacci polynomials vanishing on the closed interval `Set.Icc (0 : ℝ) 1` has zero
coefficients. -/
theorem eq_zero_of_sum_tribonacciPoly_eval_eq_zero_on_Icc {M : ℕ} {c : Fin M → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∑ m : Fin M, c m * (tribonacciPoly m).eval t) = 0) :
    c = 0 :=
  eq_zero_of_sum_tribonacciPoly_eval_eq_zero_on_Ioo fun t ht ↦ h t (Set.Ioo_subset_Icc_self ht)

end Papers.arxiv_2506_14814
