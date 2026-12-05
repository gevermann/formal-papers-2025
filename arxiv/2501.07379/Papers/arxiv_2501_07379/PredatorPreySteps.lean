module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2501_07379.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_07379.KPPLemma
import Papers.arxiv_2501_07379.MomentEquations
import Papers.arxiv_2501_07379.MortalityInterpolations
import Papers.arxiv_2501_07379.ReproductionMoments

/-!
# Predator-Prey Structural Assumptions, A Priori Population Bound, and Implicit Equilibrium Calculus

This module formalizes the predator-prey structural hypotheses `(A0)–(A4)`, the global a priori
population size bound `popSize_predatorPrey_le`, and the cubic equilibrium factorization and
implicit regularity of `I_fn` and `x_m` for `arXiv:2501.07379` (*Eco-evolutionary dynamics of
trait-structured, sexually reproducing interacting populations with time-dependent birth and
mortality rates*, by Manh Hong Duong, Fabian Spill, and Blaine van Rensburg). All proofs hold
under standard Lean axioms.

## Main definitions and results

* `HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium`, `HasPredatorPreyConvexity`,
  `HasPredatorPreyPolyGrowth`, `HasPredatorPreyInitialData`: predator-prey regularity, unique
  quasi-steady equilibrium manifold, local convexity and total-derivative stability, polynomial
  growth, and initial proximity hypotheses `(A0)–(A4)`.
* `hasDerivWithinAt_popSize_predatorPrey`, `popSize_predatorPrey_le`: prey population ODE and
  global a priori upper bound `popSize n t ≤ max (popSize n 0) (r₁ / κ_star)`.
* `preyGrowthFactor`, `preyGrowthRate_mul_sq_eq_factor`, `preyGrowthFactor_ge`,
  `preyGrowthFactor_div_ge`, `preyGrowthFactor_le`, `preyEquil_unique_of_pos`,
  `lipschitzOnWith_preyEquil`, `hasDerivAt_preyEquil`, `abs_deriv_preyEquil_le`,
  `lipschitzOnWith_optTrait`, `hasDerivWithinAt_optTrait`: cubic factorization of
  `preyGrowthRate`, coercivity of the quadratic factor, and Lipschitz/differential calculus for
  `I_fn` and `x_m`.

## Source correspondence

* Structural assumptions `(A0)–(A4)`: `AsymptoticMomentClosurePredatorPrey.tex` lines 336–400.
* Population ODE and cubic factorization: `AsymptoticMomentClosurePredatorPrey.tex` lines 321–330
  and 920–932.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory Set
open scoped NNReal

/-! ### 1. Predator-Prey Structural Assumptions `(A0)–(A4)` and Polynomial Growth Helpers -/

/-- Rate regularity hypothesis: `C³` regularity of `f` and `δ`, positivity of parameters,
nonnegativity of `f`, and uniform lower bound `κ_star ≤ κ₁ - δ x`. -/
def HasPredatorPreyRateRegularity (r₁ κ₁ h κ_star : ℝ) (f δ : ℝ → ℝ) : Prop :=
  0 < r₁ ∧ 0 < κ₁ ∧ 0 ≤ h ∧ 0 < κ_star ∧
  ContDiff ℝ 3 f ∧ ContDiff ℝ 3 δ ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, κ_star ≤ κ₁ - δ x)

/-- Unapplied definitional equality for `HasPredatorPreyRateRegularity`. -/
theorem hasPredatorPreyRateRegularity_def :
    HasPredatorPreyRateRegularity = fun r₁ κ₁ h κ_star f δ ↦
      0 < r₁ ∧ 0 < κ₁ ∧ 0 ≤ h ∧ 0 < κ_star ∧
      ContDiff ℝ 3 f ∧ ContDiff ℝ 3 δ ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, κ_star ≤ κ₁ - δ x) := by
  rfl

/-- Logical characterization of `HasPredatorPreyRateRegularity`. -/
@[simp]
theorem hasPredatorPreyRateRegularity_iff {r₁ κ₁ h κ_star : ℝ} {f δ : ℝ → ℝ} :
    HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ ↔
      0 < r₁ ∧ 0 < κ₁ ∧ 0 ≤ h ∧ 0 < κ_star ∧
      ContDiff ℝ 3 f ∧ ContDiff ℝ 3 δ ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, κ_star ≤ κ₁ - δ x) :=
  Iff.rfl

/-- Quasi-steady equilibrium hypothesis: locally unique stable positive branch `I_fn` on
`(x_star - L₁, x_star + L₁)` with evolutionary equilibrium `x_star`. -/
def HasPredatorPreyEquilibrium (r₁ κ₁ h x_star L₁ G_star I_L I_U : ℝ)
    (f δ : ℝ → ℝ) (I_fn : ℝ → ℝ) : Prop :=
  0 < L₁ ∧ 0 < G_star ∧ 0 < I_L ∧ I_L < I_U ∧
  ContinuousOn I_fn (Ioo (x_star - L₁) (x_star + L₁)) ∧
  (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), I_L < I_fn x ∧ I_fn x < I_U ∧
    preyGrowthRate f δ r₁ κ₁ h x (I_fn x) = 0 ∧
    ∀ I > 0, deriv (fun y ↦ preyGrowthRate f δ r₁ κ₁ h x y) I ≤ -G_star) ∧
  deriv (fun x ↦ predationFactor f h x (I_fn x_star) (f x_star) - δ x) x_star = 0

/-- Unapplied definitional equality for `HasPredatorPreyEquilibrium`. -/
theorem hasPredatorPreyEquilibrium_def :
    HasPredatorPreyEquilibrium = fun r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn ↦
      0 < L₁ ∧ 0 < G_star ∧ 0 < I_L ∧ I_L < I_U ∧
      ContinuousOn I_fn (Ioo (x_star - L₁) (x_star + L₁)) ∧
      (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), I_L < I_fn x ∧ I_fn x < I_U ∧
        preyGrowthRate f δ r₁ κ₁ h x (I_fn x) = 0 ∧
        ∀ I > 0, deriv (fun y ↦ preyGrowthRate f δ r₁ κ₁ h x y) I ≤ -G_star) ∧
      deriv (fun x ↦ predationFactor f h x (I_fn x_star) (f x_star) - δ x) x_star = 0 := by
  rfl

/-- Logical characterization of `HasPredatorPreyEquilibrium`. -/
@[simp]
theorem hasPredatorPreyEquilibrium_iff {r₁ κ₁ h x_star L₁ G_star I_L I_U : ℝ}
    {f δ : ℝ → ℝ} {I_fn : ℝ → ℝ} :
    HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn ↔
      0 < L₁ ∧ 0 < G_star ∧ 0 < I_L ∧ I_L < I_U ∧
      ContinuousOn I_fn (Ioo (x_star - L₁) (x_star + L₁)) ∧
      (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), I_L < I_fn x ∧ I_fn x < I_U ∧
        preyGrowthRate f δ r₁ κ₁ h x (I_fn x) = 0 ∧
        ∀ I > 0, deriv (fun y ↦ preyGrowthRate f δ r₁ κ₁ h x y) I ≤ -G_star) ∧
      deriv (fun x ↦ predationFactor f h x (I_fn x_star) (f x_star) - δ x) x_star = 0 :=
  Iff.rfl

/-- Uniform local spatial convexity on `(x_star - L₁, x_star + L₁)` over the product box
`|I - I_fn x_star| < L₂`, `|C - f x_star| < L₃`, implicit minimizer `x_m I C`, and
total-derivative monotonicity of the effective fitness gradient `Φ`. -/
def HasPredatorPreyConvexity (h x_star L₁ L₂ L₃ A₀ A_Φ : ℝ)
    (f δ : ℝ → ℝ) (I_fn : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ) : Prop :=
  0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < A₀ ∧ 0 < A_Φ ∧
  (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), ∀ I, |I - I_fn x_star| < L₂ →
    ∀ C, |C - f x_star| < L₃ → A₀ ≤ iteratedDeriv 2 (fun y ↦ predationFactor f h y I C - δ y) x) ∧
  (∀ I, |I - I_fn x_star| < L₂ → ∀ C, |C - f x_star| < L₃ →
    x_m I C ∈ Ioo (x_star - L₁) (x_star + L₁) ∧
    deriv (fun y ↦ predationFactor f h y I C - δ y) (x_m I C) = 0) ∧
  (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), ∀ y ∈ Ioo (x_star - L₁) (x_star + L₁), x ≤ y →
    A_Φ * (y - x) ≤ (deriv (fun z ↦ predationFactor f h z (I_fn y) (f y) - δ z) y * I_fn y) -
      (deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x))

/-- Unapplied definitional equality for `HasPredatorPreyConvexity`. -/
theorem hasPredatorPreyConvexity_def :
    HasPredatorPreyConvexity = fun h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m ↦
      0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < A₀ ∧ 0 < A_Φ ∧
      (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), ∀ I, |I - I_fn x_star| < L₂ → ∀ C,
        |C - f x_star| < L₃ → A₀ ≤ iteratedDeriv 2 (fun y ↦ predationFactor f h y I C - δ y) x) ∧
      (∀ I, |I - I_fn x_star| < L₂ → ∀ C, |C - f x_star| < L₃ →
        x_m I C ∈ Ioo (x_star - L₁) (x_star + L₁) ∧
        deriv (fun y ↦ predationFactor f h y I C - δ y) (x_m I C) = 0) ∧
      (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), ∀ y ∈ Ioo (x_star - L₁) (x_star + L₁), x ≤ y →
        A_Φ * (y - x) ≤ (deriv (fun z ↦ predationFactor f h z (I_fn y) (f y) - δ z) y * I_fn y) -
          (deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x)) := by
  rfl

/-- Logical characterization of `HasPredatorPreyConvexity`. -/
@[simp]
theorem hasPredatorPreyConvexity_iff {h x_star L₁ L₂ L₃ A₀ A_Φ : ℝ}
    {f δ : ℝ → ℝ} {I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ} :
    HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m ↔
      0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < A₀ ∧ 0 < A_Φ ∧
      (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), ∀ I, |I - I_fn x_star| < L₂ → ∀ C,
        |C - f x_star| < L₃ → A₀ ≤ iteratedDeriv 2 (fun y ↦ predationFactor f h y I C - δ y) x) ∧
      (∀ I, |I - I_fn x_star| < L₂ → ∀ C, |C - f x_star| < L₃ →
        x_m I C ∈ Ioo (x_star - L₁) (x_star + L₁) ∧
        deriv (fun y ↦ predationFactor f h y I C - δ y) (x_m I C) = 0) ∧
      (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), ∀ y ∈ Ioo (x_star - L₁) (x_star + L₁), x ≤ y →
        A_Φ * (y - x) ≤ (deriv (fun z ↦ predationFactor f h z (I_fn y) (f y) - δ z) y * I_fn y) -
          (deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x)) :=
  Iff.rfl

/-- Polynomial growth bounds on the second and third spatial derivatives of `f` and `δ`. -/
def HasPredatorPreyPolyGrowth (p : ℕ) (A_m : ℝ) (f δ : ℝ → ℝ) : Prop :=
  1 < p ∧ 0 < A_m ∧
  (∀ x, |iteratedDeriv 2 f x| + |iteratedDeriv 2 δ x| ≤ A_m * (1 + |x| ^ p)) ∧
  (∀ x, |iteratedDeriv 3 f x| + |iteratedDeriv 3 δ x| ≤ A_m * (1 + |x| ^ (p - 1)))

/-- Unapplied definitional equality for `HasPredatorPreyPolyGrowth`. -/
theorem hasPredatorPreyPolyGrowth_def :
    HasPredatorPreyPolyGrowth = fun p A_m f δ ↦
      1 < p ∧ 0 < A_m ∧
      (∀ x, |iteratedDeriv 2 f x| + |iteratedDeriv 2 δ x| ≤ A_m * (1 + |x| ^ p)) ∧
      (∀ x, |iteratedDeriv 3 f x| + |iteratedDeriv 3 δ x| ≤ A_m * (1 + |x| ^ (p - 1))) := by
  rfl

/-- Logical characterization of `HasPredatorPreyPolyGrowth`. -/
@[simp]
theorem hasPredatorPreyPolyGrowth_iff {p : ℕ} {A_m : ℝ} {f δ : ℝ → ℝ} :
    HasPredatorPreyPolyGrowth p A_m f δ ↔
      1 < p ∧ 0 < A_m ∧
      (∀ x, |iteratedDeriv 2 f x| + |iteratedDeriv 2 δ x| ≤ A_m * (1 + |x| ^ p)) ∧
      (∀ x, |iteratedDeriv 3 f x| + |iteratedDeriv 3 δ x| ≤ A_m * (1 + |x| ^ (p - 1))) :=
  Iff.rfl

/-- Quantitative `O(ε)` initial proximity of mean trait to `x₀ ∈ (x_star - L₁, x_star + L₁)` and
of total population size to `I_fn x₀`. -/
def HasPredatorPreyInitialData (x_star L₁ x₀ K_init K₃ ε : ℝ)
    (I_fn : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ K_init ∧ 0 ≤ K₃ ∧ x₀ ∈ Ioo (x_star - L₁) (x_star + L₁) ∧
  |meanTrait (traitDist n) 0 - x₀| ≤ K_init * ε ∧ |popSize n 0 - I_fn x₀| ≤ K₃ * ε

/-- Unapplied definitional equality for `HasPredatorPreyInitialData`. -/
theorem hasPredatorPreyInitialData_def :
    HasPredatorPreyInitialData = fun x_star L₁ x₀ K_init K₃ ε I_fn n ↦
      0 ≤ K_init ∧ 0 ≤ K₃ ∧ x₀ ∈ Ioo (x_star - L₁) (x_star + L₁) ∧
      |meanTrait (traitDist n) 0 - x₀| ≤ K_init * ε ∧ |popSize n 0 - I_fn x₀| ≤ K₃ * ε := by
  rfl

/-- Logical characterization of `HasPredatorPreyInitialData`. -/
@[simp]
theorem hasPredatorPreyInitialData_iff {x_star L₁ x₀ K_init K₃ ε : ℝ}
    {I_fn : ℝ → ℝ} {n : ℝ → ℝ → ℝ} :
    HasPredatorPreyInitialData x_star L₁ x₀ K_init K₃ ε I_fn n ↔
      0 ≤ K_init ∧ 0 ≤ K₃ ∧ x₀ ∈ Ioo (x_star - L₁) (x_star + L₁) ∧
      |meanTrait (traitDist n) 0 - x₀| ≤ K_init * ε ∧ |popSize n 0 - I_fn x₀| ≤ K₃ * ε :=
  Iff.rfl

private lemma abs_pow_le_one_add_abs_pow {x : ℝ} {j N : ℕ} (hj : j ≤ N) :
    |x| ^ j ≤ 1 + |x| ^ N := by
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [pow_le_one₀ (n := j) (abs_nonneg x) hx, pow_nonneg (abs_nonneg x) N]
  · linarith [pow_le_pow_right₀ hx.le hj]

private lemma abs_sub_le_mul_of_abs_deriv_le {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {C : ℝ} {x : ℝ} (hbd : ∀ y ∈ uIcc (0 : ℝ) x, |deriv φ y| ≤ C) :
    |φ x - φ 0| ≤ C * |x| := by
  have hmv := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hφ y) (fun y hy ↦ by simpa [Real.norm_eq_abs] using hbd y hy)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs, sub_zero] using hmv

private lemma abs_le_of_uIcc_zero {x y : ℝ} (hy : y ∈ uIcc (0 : ℝ) x) : |y| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [uIcc_of_le hx] at hy; rw [abs_of_nonneg hy.1, abs_of_nonneg hx]; exact hy.2
  · rw [uIcc_of_ge hx] at hy; rw [abs_of_nonpos hy.2, abs_of_nonpos hx]; linarith [hy.1]

private lemma abs_deriv_le_poly_of_d2 {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ} {A_φ : ℝ}
    (hp : 1 ≤ p) (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p))
    (x : ℝ) : |deriv φ x| ≤ (|deriv φ 0| + 2 * A_φ) * (1 + |x| ^ (p + 1)) := by
  have hd1 : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_one] using hφ.differentiable_iteratedDeriv 1 (by norm_num)
  have hmv := abs_sub_le_mul_of_abs_deriv_le hd1 (C := A_φ * (1 + |x| ^ p)) (x := x) fun y hy ↦ by
    rw [show deriv (deriv φ) y = iteratedDeriv 2 φ y by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hbd2 y).trans (by have := abs_le_of_uIcc_zero hy; gcongr)
  have htri : |deriv φ x| ≤ |deriv φ 0| + |deriv φ x - deriv φ 0| := by
    simpa [sub_add_cancel] using abs_add_le (deriv φ 0) (deriv φ x - deriv φ 0)
  have h1 : |x| ≤ 1 + |x| ^ (p + 1) := by
    simpa using abs_pow_le_one_add_abs_pow (x := x) (j := 1) (N := p + 1) (by omega)
  have hmul : A_φ * (1 + |x| ^ p) * |x| ≤ 2 * A_φ * (1 + |x| ^ (p + 1)) := by
    calc A_φ * (1 + |x| ^ p) * |x| = A_φ * (|x| + |x| ^ (p + 1)) := by rw [pow_succ]; ring
      _ ≤ A_φ * ((1 + |x| ^ (p + 1)) + (1 + |x| ^ (p + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 (by linarith)) hAφ
      _ = 2 * A_φ * (1 + |x| ^ (p + 1)) := by ring
  have h0 : |deriv φ 0| ≤ |deriv φ 0| * (1 + |x| ^ (p + 1)) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [pow_nonneg (abs_nonneg x) (p + 1)])
  linarith

private lemma abs_eval_le_poly_of_d2 {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ} {A_φ : ℝ}
    (hp : 1 ≤ p) (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p))
    (x : ℝ) : |φ x| ≤ (|φ 0| + 2 * (|deriv φ 0| + 2 * A_φ)) * (1 + |x| ^ (p + 2)) := by
  have hd0 : Differentiable ℝ φ := hφ.differentiable (by simp)
  let C₁ : ℝ := |deriv φ 0| + 2 * A_φ
  have hC1 : 0 ≤ C₁ := by positivity
  have hmv := abs_sub_le_mul_of_abs_deriv_le hd0 (C := C₁ * (1 + |x| ^ (p + 1))) (x := x)
    fun y hy ↦ (abs_deriv_le_poly_of_d2 hφ hp hAφ hbd2 y).trans
      (by dsimp [C₁]; have := abs_le_of_uIcc_zero hy; gcongr)
  have htri : |φ x| ≤ |φ 0| + |φ x - φ 0| := by
    simpa [sub_add_cancel] using abs_add_le (φ 0) (φ x - φ 0)
  have h1 : |x| ≤ 1 + |x| ^ (p + 2) := by
    simpa using abs_pow_le_one_add_abs_pow (x := x) (j := 1) (N := p + 2) (by omega)
  have hmul : C₁ * (1 + |x| ^ (p + 1)) * |x| ≤ 2 * C₁ * (1 + |x| ^ (p + 2)) := by
    calc C₁ * (1 + |x| ^ (p + 1)) * |x| = C₁ * (|x| + |x| ^ (p + 2)) := by rw [pow_succ]; ring
      _ ≤ C₁ * ((1 + |x| ^ (p + 2)) + (1 + |x| ^ (p + 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 (by linarith)) hC1
      _ = 2 * C₁ * (1 + |x| ^ (p + 2)) := by ring
  have h0 : |φ 0| ≤ |φ 0| * (1 + |x| ^ (p + 2)) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [pow_nonneg (abs_nonneg x) (p + 2)])
  dsimp [C₁] at hmul; linarith

private lemma abs_f_eval_le_poly {p : ℕ} {A_m : ℝ} {f δ : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) :
    ∃ C_f ≥ 0, ∀ x, |f x| ≤ C_f * (1 + |x| ^ (p + 2)) := by
  rcases hasPredatorPreyPolyGrowth_iff.mp hpoly with ⟨hp, hAm, hbd2, _⟩
  exact ⟨_, by positivity, fun x ↦ abs_eval_le_poly_of_d2 (hf.of_le (by norm_num)) (by omega)
    hAm.le (fun y ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd2 y)) x⟩

private lemma abs_δ_eval_le_poly {p : ℕ} {A_m : ℝ} {f δ : ℝ → ℝ}
    (hδ : ContDiff ℝ 3 δ) (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) :
    ∃ C_δ ≥ 0, ∀ x, |δ x| ≤ C_δ * (1 + |x| ^ (p + 2)) := by
  rcases hasPredatorPreyPolyGrowth_iff.mp hpoly with ⟨hp, hAm, hbd2, _⟩
  exact ⟨_, by positivity, fun x ↦ abs_eval_le_poly_of_d2 (hδ.of_le (by norm_num)) (by omega)
    hAm.le (fun y ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd2 y)) x⟩

private lemma integrable_mul_traitDist_of_poly
    {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {C_φ : ℝ} {d : ℕ} (hφ_poly : ∀ x, |φ x| ≤ C_φ * (1 + |x| ^ d)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y ↦ φ y * traitDist n y t) := by
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, hn_nn, hpop_pos, hn_cont, _, _, _, _⟩
  have hq : Integrable (fun y ↦ traitDist n y t) := by
    simp_rw [traitDist_apply]; exact (hsol_ss.integrable ht).div_const _
  have hqd : Integrable (fun y ↦ |y| ^ d * traitDist n y t) := by
    simp_rw [traitDist_apply, ← mul_div_assoc]
    exact (hsol_ss.integrable_pow_abs_mul d ht).div_const _
  refine ((hq.norm.add hqd.norm).const_mul C_φ).mono' (hφ_cont.mul (by
    simp_rw [traitDist_apply]; exact (hn_cont t ht).div_const _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hq_nn : 0 ≤ traitDist n y t := by
    rw [traitDist_apply]; exact div_nonneg (hn_nn y t ht) (hpop_pos t ht).le
  change |φ y * traitDist n y t| ≤ C_φ * (|traitDist n y t| + |(|y| ^ d * traitDist n y t)|)
  rw [abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg y) d) hq_nn)]
  calc |φ y| * traitDist n y t ≤ (C_φ * (1 + |y| ^ d)) * traitDist n y t :=
        mul_le_mul_of_nonneg_right (hφ_poly y) hq_nn
    _ = C_φ * (traitDist n y t + |y| ^ d * traitDist n y t) := by ring

private lemma continuousOn_traitAverage_f_predatorPrey
    {ε r₁ κ₁ h κ_star A_m : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) :
    ContinuousOn (traitAverage f (traitDist n)) (Ici 0) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, hf3, _, _, _⟩
  rcases abs_f_eval_le_poly hf3 hpoly with ⟨C_f, hCf, hbd_f⟩
  exact continuousOn_traitAverage (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol)
    hf3.continuous hCf hbd_f

private lemma continuousOn_traitAverage_δ_predatorPrey
    {ε r₁ κ₁ h κ_star A_m : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) :
    ContinuousOn (traitAverage δ (traitDist n)) (Ici 0) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, _, hδ3, _, _⟩
  rcases abs_δ_eval_le_poly hδ3 hpoly with ⟨C_δ, hCδ, hbd_δ⟩
  exact continuousOn_traitAverage (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol)
    hδ3.continuous hCδ hbd_δ

private lemma traitAverage_f_nonneg
    {ε r₁ κ₁ h κ_star : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ traitAverage f (traitDist n) t := by
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, hn_nn, hpop_pos, _, _, _, _, _⟩
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, _, _, hf_nn, _⟩
  rw [traitAverage_apply]
  refine integral_nonneg fun x ↦ mul_nonneg ?_ (hf_nn x)
  rw [traitDist_apply]; exact div_nonneg (hn_nn x t ht) (hpop_pos t ht).le

private lemma continuousOn_predatorPreyMortality
    {ε r₁ κ₁ h κ_star A_m : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) :
    ContinuousOn (Function.uncurry (predatorPreyMortality f δ h n)) (univ ×ˢ Ici 0) := by
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh_nn, _, hf3, hδ3, _, _⟩
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, _, hpop_pos, _, _, _, _, _⟩
  have hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ popSize n p.2) (univ ×ˢ Ici 0) :=
    (continuousOn_popSize hsol_ss).comp continuousOn_snd fun p hp ↦ hp.2
  have hC_cont : ContinuousOn (fun p : ℝ × ℝ ↦ traitAverage f (traitDist n) p.2)
      (univ ×ˢ Ici 0) :=
    (continuousOn_traitAverage_f_predatorPrey hsol hreg hpoly).comp continuousOn_snd fun p hp ↦ hp.2
  have hden_ne : ∀ p : ℝ × ℝ, p ∈ univ ×ˢ Ici (0 : ℝ) →
      (1 + h * traitAverage f (traitDist n) p.2 * popSize n p.2) ^ 2 ≠ 0 := fun p hp ↦ by
    have hC := traitAverage_f_nonneg hsol hreg hp.2
    have hρ := hpop_pos p.2 hp.2
    positivity
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      predationFactor f h p.1 (popSize n p.2) (traitAverage f (traitDist n) p.2))
      (univ ×ˢ Ici 0) := by
    rw [show (fun p : ℝ × ℝ ↦
        predationFactor f h p.1 (popSize n p.2) (traitAverage f (traitDist n) p.2)) =
        fun p ↦ (f p.1 * traitAverage f (traitDist n) p.2) /
          (1 + h * traitAverage f (traitDist n) p.2 * popSize n p.2) ^ 2 from
      funext fun p ↦ predationFactor_apply ..]
    exact ((hf3.continuous.comp continuous_fst).continuousOn.mul hC_cont).div
      ((continuousOn_const.add ((continuousOn_const.mul hC_cont).mul hρ_cont)).pow 2) hden_ne
  refine ((hF_cont.sub (hδ3.continuous.comp continuous_fst).continuousOn).mul hρ_cont).congr
    fun p _ ↦ by dsimp [Function.uncurry]; rw [predatorPreyMortality_apply]

private lemma exists_poly_bound_predatorPreyMortality
    {ε r₁ κ₁ h κ_star A_m T : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ x,
      |predatorPreyMortality f δ h n x s| ≤ M * (1 + |x| ^ (p + 2)) := by
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh_nn, _, hf3, hδ3, _, _⟩
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, _, hpop_pos, _, _, _, _, _⟩
  rcases abs_f_eval_le_poly hf3 hpoly with ⟨C_f, hCf, hbd_f⟩
  rcases abs_δ_eval_le_poly hδ3 hpoly with ⟨C_δ, hCδ, hbd_δ⟩
  rcases exists_pos_popSize_bounds_Icc hsol_ss hT with ⟨_, _, ρ_max, _, hρ_bd⟩
  rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩
    ((continuousOn_traitAverage_f_predatorPrey hsol hreg hpoly).mono Icc_subset_Ici_self) with
    ⟨s₀, hs₀, hC_max⟩
  let C_max : ℝ := traitAverage f (traitDist n) s₀
  have hC_max_nn : 0 ≤ C_max := traitAverage_f_nonneg hsol hreg hs₀.1
  refine ⟨(C_max * C_f + C_δ) * ρ_max, by positivity, fun s hs x ↦ ?_⟩
  have hCs_nn : 0 ≤ traitAverage f (traitDist n) s := traitAverage_f_nonneg hsol hreg hs.1
  have hρs_pos : 0 < popSize n s := hpop_pos s hs.1
  have hden_ge : 1 ≤ (1 + h * traitAverage f (traitDist n) s * popSize n s) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hh_nn hCs_nn) hρs_pos.le]
  have hF_le : |predationFactor f h x (popSize n s) (traitAverage f (traitDist n) s)| ≤
      C_max * C_f * (1 + |x| ^ (p + 2)) := by
    rw [predationFactor_apply, abs_div, abs_mul, abs_of_nonneg hCs_nn,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hden_ge)]
    calc |f x| * traitAverage f (traitDist n) s / _ ≤ |f x| * traitAverage f (traitDist n) s :=
          div_le_self (by positivity) hden_ge
      _ ≤ (C_f * (1 + |x| ^ (p + 2))) * C_max :=
          mul_le_mul (hbd_f x) (hC_max hs) hCs_nn (by positivity)
      _ = C_max * C_f * (1 + |x| ^ (p + 2)) := by ring
  rw [predatorPreyMortality_apply, abs_mul, abs_of_pos hρs_pos]
  calc |predationFactor f h x (popSize n s) (traitAverage f (traitDist n) s) - δ x| * popSize n s ≤
        (|predationFactor f h x (popSize n s) (traitAverage f (traitDist n) s)| + |δ x|) *
          popSize n s := mul_le_mul_of_nonneg_right (abs_sub _ _) hρs_pos.le
    _ ≤ ((C_max * C_f + C_δ) * (1 + |x| ^ (p + 2))) * ρ_max :=
        mul_le_mul (by linarith [hbd_δ x]) (hρ_bd s hs).2 hρs_pos.le (by positivity)
    _ = (C_max * C_f + C_δ) * ρ_max * (1 + |x| ^ (p + 2)) := by ring

/-! ### 2. Global A Priori Population Size Bound -/

/-- Exact population-size ODE for `IsPredatorPreySolution` on `[0, T)`. -/
theorem hasDerivWithinAt_popSize_predatorPrey
    {ε r₁ κ₁ h κ_star A_m T : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (popSize n)
      (((r₁ - (traitAverage f (traitDist n) t ^ 2 /
            (1 + h * traitAverage f (traitDist n) t * popSize n t) ^ 2 +
          κ₁ - traitAverage δ (traitDist n) t) * popSize n t) * popSize n t) / ε ^ 2)
      (Ici 0) t := by
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  obtain ⟨M, hM, hm_bd⟩ := exists_poly_bound_predatorPreyMortality hsol hreg hpoly hT
  have hd := hasDerivWithinAt_popSize hsol_ss hT continuousOn_const
    ((continuousOn_predatorPreyMortality hsol hreg hpoly).mono
      (Set.prod_mono Subset.rfl Icc_subset_Ici_self)) ⟨M, hM, p + 2, hm_bd⟩ ht
  refine hd.congr_deriv ?_
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, hf3, hδ3, _, _⟩
  rcases abs_f_eval_le_poly hf3 hpoly with ⟨_, _, hbd_f⟩
  rcases abs_δ_eval_le_poly hδ3 hpoly with ⟨_, _, hbd_δ⟩
  have hfq := integrable_mul_traitDist_of_poly hsol hf3.continuous hbd_f ht.1
  have hδq := integrable_mul_traitDist_of_poly hsol hδ3.continuous hbd_δ ht.1
  let c_t : ℝ := traitAverage f (traitDist n) t /
    (1 + h * traitAverage f (traitDist n) t * popSize n t) ^ 2
  have hrew : (fun y ↦ predatorPreyMortality f δ h n y t * traitDist n y t) =
      fun y ↦ (c_t * popSize n t) * (f y * traitDist n y t) -
        (popSize n t) * (δ y * traitDist n y t) := by
    ext y; rw [predatorPreyMortality_apply, predationFactor_apply]; dsimp only [c_t]; ring
  have hf_c : (∫ y, f y * traitDist n y t) = traitAverage f (traitDist n) t := by
    rw [traitAverage_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
  have hδ_c : (∫ y, δ y * traitDist n y t) = traitAverage δ (traitDist n) t := by
    rw [traitAverage_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
  rw [hrew, integral_sub (hfq.const_mul _) (hδq.const_mul _), integral_const_mul,
    integral_const_mul, hf_c, hδ_c]
  dsimp only [c_t]; ring

/-- Global a priori population upper bound `popSize n t ≤ max (popSize n 0) (r₁ / κ_star)` for
every `t ≥ 0` under `HasPredatorPreyRateRegularity` and `HasPredatorPreyPolyGrowth`. -/
theorem popSize_predatorPrey_le
    {ε r₁ κ₁ h κ_star A_m : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) {t : ℝ} (ht : 0 ≤ t) :
    popSize n t ≤ max (popSize n 0) (r₁ / κ_star) := by
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨hr1, _, hh_nn, hκstar, _, hδ3, _, hκ_lb⟩
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, hn_nn, hpop_pos, _, _, _, _, _⟩
  let A : ℝ → ℝ := fun s ↦ traitAverage f (traitDist n) s ^ 2 /
    (1 + h * traitAverage f (traitDist n) s * popSize n s) ^ 2 + κ₁ - traitAverage δ (traitDist n) s
  let H : ℝ → ℝ := fun s ↦ r₁ / A s
  have hρ_c : ContinuousOn (popSize n) (Icc 0 t) :=
    (continuousOn_popSize hsol_ss).mono Icc_subset_Ici_self
  have hf_c : ContinuousOn (traitAverage f (traitDist n)) (Icc 0 t) :=
    (continuousOn_traitAverage_f_predatorPrey hsol hreg hpoly).mono Icc_subset_Ici_self
  have hδ_c : ContinuousOn (traitAverage δ (traitDist n)) (Icc 0 t) :=
    (continuousOn_traitAverage_δ_predatorPrey hsol hreg hpoly).mono Icc_subset_Ici_self
  have hA_cont : ContinuousOn A (Icc 0 t) := (((hf_c.pow 2).div
    (((continuousOn_const.add ((continuousOn_const.mul hf_c).mul hρ_c))).pow 2) fun s hs ↦
      pow_ne_zero 2 (by
        have hC := traitAverage_f_nonneg hsol hreg hs.1; have hρ := hpop_pos s hs.1
        dsimp only [Pi.add_apply, Pi.mul_apply]
        nlinarith [mul_nonneg (mul_nonneg hh_nn hC) hρ.le])).add continuousOn_const).sub hδ_c
  have hA_lb : ∀ s ∈ Icc 0 t, κ_star ≤ A s := fun s hs ↦ by
    have hρ_pos := hpop_pos s hs.1
    have hCf_nn := traitAverage_f_nonneg hsol hreg hs.1
    have hsq_nn : 0 ≤ traitAverage f (traitDist n) s ^ 2 /
        (1 + h * traitAverage f (traitDist n) s * popSize n s) ^ 2 := by positivity
    have hq_int : Integrable (fun y ↦ traitDist n y s) := by
      simp_rw [traitDist_apply]; exact (hsol_ss.integrable hs.1).div_const _
    have hq1 := hsol_ss.integral_traitDist_eq_one hs.1
    rcases abs_δ_eval_le_poly hδ3 hpoly with ⟨_, _, hbd_δ⟩
    have hδq := integrable_mul_traitDist_of_poly hsol hδ3.continuous hbd_δ hs.1
    have hsub_int : (∫ y, traitDist n y s * (κ₁ - δ y)) = κ₁ - traitAverage δ (traitDist n) s := by
      have hrew : (fun y ↦ traitDist n y s * (κ₁ - δ y)) =
          fun y ↦ κ₁ * traitDist n y s - δ y * traitDist n y s := funext fun y ↦ by ring
      rw [hrew, integral_sub (hq_int.const_mul κ₁) hδq, integral_const_mul, hq1, mul_one,
        traitAverage_apply]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    have hκ_int : κ_star ≤ κ₁ - traitAverage δ (traitDist n) s := by
      rw [← hsub_int, ← show (∫ y, κ_star * traitDist n y s) = κ_star by
        rw [integral_const_mul, hq1, mul_one]]
      refine integral_mono (hq_int.const_mul κ_star) (((hq_int.const_mul κ₁).sub hδq).congr
        (Filter.Eventually.of_forall fun y ↦ by dsimp [Pi.sub_apply]; ring)) fun y ↦ ?_
      have hq_nn : 0 ≤ traitDist n y s := by
        rw [traitDist_apply]; exact div_nonneg (hn_nn y s hs.1) hρ_pos.le
      calc κ_star * traitDist n y s ≤ (κ₁ - δ y) * traitDist n y s :=
            mul_le_mul_of_nonneg_right (hκ_lb y) hq_nn
        _ = traitDist n y s * (κ₁ - δ y) := mul_comm _ _
    dsimp [A]; linarith
  rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht⟩ hA_cont with ⟨s_max, hs_max, hA_max⟩
  have hH_cont : ContinuousOn H (Icc 0 t) :=
    continuousOn_const.div hA_cont fun s hs ↦ (lt_of_lt_of_le hκstar (hA_lb s hs)).ne'
  have hH_bd : ∀ s ∈ Icc 0 t, r₁ / A s_max ≤ H s ∧ H s ≤ r₁ / κ_star := fun s hs ↦
    ⟨div_le_div_of_nonneg_left hr1.le (lt_of_lt_of_le hκstar (hA_lb s hs)) (hA_max hs),
      div_le_div_of_nonneg_left hr1.le hκstar (hA_lb s hs)⟩
  have hderiv : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (popSize n) (A s * (H s - popSize n s) * popSize n s / ε ^ 2)
        (Ici 0) s := fun s hs ↦ by
    have hAs_ne := (lt_of_lt_of_le hκstar (hA_lb s ⟨hs.1, hs.2.le⟩)).ne'
    refine (hasDerivWithinAt_popSize_predatorPrey hsol hreg hpoly ht hs).congr_deriv ?_
    dsimp [H]; rw [mul_sub, mul_div_cancel₀ _ hAs_ne]
  exact (kpp_mem_Icc_min_max (H_L := r₁ / A s_max) (H_U := r₁ / κ_star) ht
    (div_pos hr1 (lt_of_lt_of_le hκstar (hA_lb s_max hs_max))) (hpop_pos 0 le_rfl) hρ_c
    hA_cont hH_cont (fun s hs ↦ (lt_of_lt_of_le hκstar (hA_lb s hs)).le) hH_bd hderiv
    ⟨ht, le_rfl⟩).2

/-! ### 3. Cubic Factorization and Implicit Regularity of `I_fn` and `x_m` -/

/-- Quadratic factor `P(x, I)` in the cubic factorization of
`(1 + h * f x * I) ^ 2 * preyGrowthRate f δ r₁ κ₁ h x I`. -/
noncomputable def preyGrowthFactor (f δ : ℝ → ℝ) (r₁ κ₁ h : ℝ) (I_fn : ℝ → ℝ)
    (x I : ℝ) : ℝ :=
  (f x ^ 2 + (κ₁ - δ x) - 2 * r₁ * h * f x) +
    (2 * (κ₁ - δ x) * h * f x - r₁ * h ^ 2 * f x ^ 2) * (I + I_fn x) +
    (κ₁ - δ x) * h ^ 2 * f x ^ 2 * (I ^ 2 + I * I_fn x + I_fn x ^ 2)

/-- Unapplied definitional equality for `preyGrowthFactor`. -/
theorem preyGrowthFactor_def :
    preyGrowthFactor = fun f δ r₁ κ₁ h I_fn x I ↦
      (f x ^ 2 + (κ₁ - δ x) - 2 * r₁ * h * f x) +
        (2 * (κ₁ - δ x) * h * f x - r₁ * h ^ 2 * f x ^ 2) * (I + I_fn x) +
        (κ₁ - δ x) * h ^ 2 * f x ^ 2 * (I ^ 2 + I * I_fn x + I_fn x ^ 2) := by
  rfl

/-- Pointwise evaluation of `preyGrowthFactor`. -/
@[simp]
theorem preyGrowthFactor_apply (f δ : ℝ → ℝ) (r₁ κ₁ h : ℝ) (I_fn : ℝ → ℝ) (x I : ℝ) :
    preyGrowthFactor f δ r₁ κ₁ h I_fn x I =
      (f x ^ 2 + (κ₁ - δ x) - 2 * r₁ * h * f x) +
        (2 * (κ₁ - δ x) * h * f x - r₁ * h ^ 2 * f x ^ 2) * (I + I_fn x) +
        (κ₁ - δ x) * h ^ 2 * f x ^ 2 * (I ^ 2 + I * I_fn x + I_fn x ^ 2) := by
  rfl

/-- Exact cubic factorization `(1 + h * f x * I) ^ 2 * G(x, I) = P(x, I) * (I_fn x - I)`
whenever `G(x, I_fn x) = 0`. -/
theorem preyGrowthRate_mul_sq_eq_factor {f δ : ℝ → ℝ} {r₁ κ₁ h : ℝ} {I_fn : ℝ → ℝ}
    {x I : ℝ} (hdenI : 1 + h * f x * I ≠ 0) (hdenE : 1 + h * f x * I_fn x ≠ 0)
    (hroot : preyGrowthRate f δ r₁ κ₁ h x (I_fn x) = 0) :
    (1 + h * f x * I) ^ 2 * preyGrowthRate f δ r₁ κ₁ h x I =
      preyGrowthFactor f δ r₁ κ₁ h I_fn x I * (I_fn x - I) := by
  have hQ : ∀ J : ℝ, 1 + h * f x * J ≠ 0 →
      (1 + h * f x * J) ^ 2 * preyGrowthRate f δ r₁ κ₁ h x J =
        r₁ * (1 + h * f x * J) ^ 2 - (f x ^ 2 + (κ₁ - δ x) * (1 + h * f x * J) ^ 2) * J := by
    intro J hden; rw [preyGrowthRate_apply, predationFactor_apply]; field_simp [hden]; ring
  have h0 : r₁ * (1 + h * f x * I_fn x) ^ 2 -
      (f x ^ 2 + (κ₁ - δ x) * (1 + h * f x * I_fn x) ^ 2) * I_fn x = 0 := by
    rw [← hQ (I_fn x) hdenE, hroot, mul_zero]
  rw [hQ I hdenI, ← sub_zero (r₁ * (1 + h * f x * I) ^ 2 - _), ← h0, preyGrowthFactor_apply]; ring

private lemma differentiableAt_preyGrowthRate_Ici {f δ : ℝ → ℝ} {r₁ κ₁ h x y : ℝ}
    (hh : 0 ≤ h) (hf : 0 ≤ f x) (hy : 0 ≤ y) :
    DifferentiableAt ℝ (fun z ↦ preyGrowthRate f δ r₁ κ₁ h x z) y := by
  have hden : 1 + h * f x * y ≠ 0 := by positivity
  rw [show (fun z ↦ preyGrowthRate f δ r₁ κ₁ h x z) =
      fun z ↦ r₁ - (f x ^ 2 / (1 + h * f x * z) ^ 2 + κ₁ - δ x) * z from
    funext fun z ↦ by rw [preyGrowthRate_apply, predationFactor_apply, ← sq]]
  exact (differentiableAt_const r₁).sub (((((differentiableAt_const (f x ^ 2)).div
    (((differentiableAt_const (1 : ℝ)).add ((differentiableAt_const (h * f x)).mul
      differentiableAt_id)).pow 2) (pow_ne_zero 2 hden)).add
    (differentiableAt_const κ₁)).sub (differentiableAt_const (δ x))).mul differentiableAt_id)

private lemma mul_sub_le_sub_of_deriv_le_neg {φ : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Icc a b)) (hdiff : ∀ c ∈ Ioo a b, HasDerivAt φ (deriv φ c) c)
    (hle : ∀ c ∈ Ioo a b, deriv φ c ≤ -m) : m * (b - a) ≤ φ a - φ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt hcont hdiff
    have hd : 0 < b - a := sub_pos.mpr hlt
    have heq : φ a - φ b = -deriv φ c * (b - a) := by
      have : φ b - φ a = deriv φ c * (b - a) := by rw [hsl]; field_simp [hd.ne']
      linarith
    rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith [hle c hc]) hd.le

private lemma mul_abs_sub_le_abs_sub_of_le_abs_deriv {φ : ℝ → ℝ} {a b m : ℝ}
    (hcont : ContinuousOn φ (uIcc a b))
    (hdiff : ∀ c ∈ Ioo (min a b) (max a b), HasDerivAt φ (deriv φ c) c)
    (hge : ∀ c ∈ Ioo (min a b) (max a b), m ≤ |deriv φ c|) :
    m * |a - b| ≤ |φ a - φ b| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [uIcc_of_le hlt.le] at hcont; rw [min_eq_left hlt.le, max_eq_right hlt.le] at hdiff hge
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt hcont hdiff
    have hd : 0 < b - a := sub_pos.mpr hlt
    have heq : φ b - φ a = deriv φ c * (b - a) := by rw [hsl]; field_simp [hd.ne']
    rw [abs_sub_comm a b, abs_sub_comm (φ a), heq, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right (hge c hc) hd.le
  · simp
  · rw [uIcc_of_ge hgt.le] at hcont; rw [min_eq_right hgt.le, max_eq_left hgt.le] at hdiff hge
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hgt hcont hdiff
    have hd : 0 < a - b := sub_pos.mpr hgt
    have heq : φ a - φ b = deriv φ c * (a - b) := by rw [hsl]; field_simp [hd.ne']
    rw [heq, abs_mul, abs_of_pos hd]; exact mul_le_mul_of_nonneg_right (hge c hc) hd.le

/-- Uniqueness of the positive root `I_fn x` of `preyGrowthRate f δ r₁ κ₁ h x I = 0` on
`(x_star - L₁, x_star + L₁)`. -/
theorem preyEquil_unique_of_pos {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U : ℝ}
    {f δ I_fn : ℝ → ℝ} (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    {x : ℝ} (hx : x ∈ Ioo (x_star - L₁) (x_star + L₁))
    {I : ℝ} (hI : 0 < I) (hroot : preyGrowthRate f δ r₁ κ₁ h x I = 0) : I = I_fn x := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, _, _, hf_nn, _⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨_, hG, hIL, _, _, hbranch, _⟩
  rcases hbranch x hx with ⟨hIL_x, _, hroot_x, hderiv_ub⟩
  have hmin_pos : 0 < min I (I_fn x) := lt_min hI (lt_trans hIL hIL_x)
  have hcont : ContinuousOn (fun z ↦ preyGrowthRate f δ r₁ κ₁ h x z) (uIcc I (I_fn x)) :=
    fun c hc ↦ (differentiableAt_preyGrowthRate_Ici hh (hf_nn x) (lt_of_lt_of_le hmin_pos
      ((mem_uIcc.mp hc).elim (fun h ↦ (min_le_left _ _).trans h.1)
        (fun h ↦ (min_le_right _ _).trans h.1))).le).continuousAt.continuousWithinAt
  have hge := mul_abs_sub_le_abs_sub_of_le_abs_deriv (m := G_star) hcont
    (fun c hc ↦ (differentiableAt_preyGrowthRate_Ici hh (hf_nn x)
      (hmin_pos.trans hc.1).le).hasDerivAt)
    (fun c hc ↦ by
      linarith [hderiv_ub c (hmin_pos.trans hc.1),
        neg_le_abs (deriv (fun z ↦ preyGrowthRate f δ r₁ κ₁ h x z) c)])
  rw [hroot, hroot_x, sub_self, abs_zero] at hge
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hge hG)
    (abs_nonneg _)))

/-- Strict coercivity lower bound `G_star * (1 + h * f x * I) ^ 2 ≤ preyGrowthFactor ... x I`
for every `x ∈ (x_star - L₁, x_star + L₁)` and every `I ≥ 0`. -/
theorem preyGrowthFactor_ge {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U : ℝ}
    {f δ I_fn : ℝ → ℝ} (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    {x : ℝ} (hx : x ∈ Ioo (x_star - L₁) (x_star + L₁)) {I : ℝ} (hI : 0 ≤ I) :
    G_star * (1 + h * f x * I) ^ 2 ≤ preyGrowthFactor f δ r₁ κ₁ h I_fn x I := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, _, _, hf_nn, _⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨_, _, hIL, _, _, hbranch, _⟩
  rcases hbranch x hx with ⟨hIL_x, _, hroot_x, hderiv_ub⟩
  have hEx_pos : 0 < I_fn x := lt_trans hIL hIL_x
  have hfx_nn := hf_nn x
  have hstrict : ∀ J : ℝ, 0 < J → J ≠ I_fn x →
      G_star * (1 + h * f x * J) ^ 2 ≤ preyGrowthFactor f δ r₁ κ₁ h I_fn x J := by
    intro J hJ hne
    have hfac := preyGrowthRate_mul_sq_eq_factor (f := f) (δ := δ) (r₁ := r₁) (κ₁ := κ₁)
      (h := h) (I_fn := I_fn) (I := J) (by positivity) (by positivity) hroot_x
    have hcont : ∀ {a b : ℝ}, 0 < a →
        ContinuousOn (fun z ↦ preyGrowthRate f δ r₁ κ₁ h x z) (Icc a b) := fun ha z hz ↦
      (differentiableAt_preyGrowthRate_Ici hh hfx_nn
        (ha.le.trans hz.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ {a b : ℝ}, 0 < a → ∀ c ∈ Ioo a b,
        HasDerivAt (fun z ↦ preyGrowthRate f δ r₁ κ₁ h x z)
          (deriv (fun z ↦ preyGrowthRate f δ r₁ κ₁ h x z) c) c := fun ha c hc ↦
      (differentiableAt_preyGrowthRate_Ici hh hfx_nn (ha.trans hc.1).le).hasDerivAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hG := mul_sub_le_sub_of_deriv_le_neg hlt.le (hcont hJ) (hdiff hJ)
        (fun c hc ↦ hderiv_ub c (hJ.trans hc.1))
      rw [hroot_x, sub_zero] at hG
      have hmul := mul_le_mul_of_nonneg_left hG (sq_nonneg (1 + h * f x * J))
      rw [hfac] at hmul; exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr hlt)
    · have hG := mul_sub_le_sub_of_deriv_le_neg hgt.le (hcont hEx_pos) (hdiff hEx_pos)
        (fun c hc ↦ hderiv_ub c (hEx_pos.trans hc.1))
      rw [hroot_x, zero_sub] at hG
      have hmul := mul_le_mul_of_nonneg_left hG (sq_nonneg (1 + h * f x * J))
      have hneg_fac : (1 + h * f x * J) ^ 2 * (-preyGrowthRate f δ r₁ κ₁ h x J) =
          preyGrowthFactor f δ r₁ κ₁ h I_fn x J * (J - I_fn x) := by linarith [hfac]
      rw [hneg_fac] at hmul; exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr hgt)
  let φ : ℝ → ℝ := fun z ↦
    preyGrowthFactor f δ r₁ κ₁ h I_fn x z - G_star * (1 + h * f x * z) ^ 2
  have hφ_cont : Continuous φ := by dsimp [φ, preyGrowthFactor]; fun_prop
  have hu_tend : Filter.Tendsto (fun k : ℕ ↦ I + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds I) := by
    simpa only [add_zero, one_div] using
      (tendsto_const_nhds (x := I)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine sub_nonneg.mp (ge_of_tendsto (hφ_cont.continuousAt.tendsto.comp hu_tend) ?_)
  by_cases hIeq : I = I_fn x
  · exact Filter.Eventually.of_forall fun k ↦ sub_nonneg.mpr (hstrict _ (by positivity)
      fun hk ↦ by rw [hIeq] at hk; linarith [hk, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  · exact Filter.Eventually.mono (hu_tend (isOpen_ne.mem_nhds hIeq)) fun k hk ↦
      sub_nonneg.mpr (hstrict _ (by positivity) hk)

/-- Divided coercivity lower bound `G_star ≤ preyGrowthFactor ... x I / (1 + h * f x * I) ^ 2`
for `x ∈ (x_star - L₁, x_star + L₁)` and `I ≥ 0`. -/
theorem preyGrowthFactor_div_ge {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U : ℝ}
    {f δ I_fn : ℝ → ℝ} (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    {x : ℝ} (hx : x ∈ Ioo (x_star - L₁) (x_star + L₁)) {I : ℝ} (hI : 0 ≤ I) :
    G_star ≤ preyGrowthFactor f δ r₁ κ₁ h I_fn x I / (1 + h * f x * I) ^ 2 := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, _, _, hf_nn, _⟩
  have hfx := hf_nn x
  exact (le_div_iff₀ (by positivity)).mpr (preyGrowthFactor_ge hreg heq hx hI)

private lemma exists_bounds_Icc_of_rateReg {r₁ κ₁ h κ_star x_star L₁ : ℝ} {f δ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) (hL₁ : 0 < L₁) :
    ∃ F_max ≥ 0, ∃ F'_max ≥ 0, ∃ K_max ≥ 0, ∃ Δ'_max ≥ 0,
      ∀ x ∈ Icc (x_star - L₁) (x_star + L₁),
        |f x| ≤ F_max ∧ |deriv f x| ≤ F'_max ∧ |κ₁ - δ x| ≤ K_max ∧ |deriv δ x| ≤ Δ'_max := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, hf3, hδ3, _, _⟩
  have hne : (Icc (x_star - L₁) (x_star + L₁)).Nonempty := ⟨x_star, by linarith, by linarith⟩
  have hf1 : Continuous (deriv f) := hf3.continuous_deriv (by norm_num)
  have hδ1 : Continuous (deriv δ) := hδ3.continuous_deriv (by norm_num)
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn hne hf3.continuous.abs.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := isCompact_Icc.exists_isMaxOn hne hf1.abs.continuousOn
  obtain ⟨x₃, _, hx₃⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_const.sub hδ3.continuous).abs.continuousOn
  obtain ⟨x₄, _, hx₄⟩ := isCompact_Icc.exists_isMaxOn hne hδ1.abs.continuousOn
  refine ⟨|f x₁|, abs_nonneg _, |deriv f x₂|, abs_nonneg _, |κ₁ - δ x₃|, abs_nonneg _,
    |deriv δ x₄|, abs_nonneg _, fun x hx ↦ ⟨hx₁ hx, hx₂ hx, hx₃ hx, hx₄ hx⟩⟩

/-- Uniform upper bound on `|preyGrowthFactor f δ r₁ κ₁ h I_fn x I|` over
`x ∈ (x_star - L₁, x_star + L₁)` and `I ∈ [0, ρ_max]`. -/
theorem preyGrowthFactor_le {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U ρ_max : ℝ}
    {f δ I_fn : ℝ → ℝ} (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hρ : 0 ≤ ρ_max) :
    ∃ P_max ≥ 0, ∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), ∀ I ∈ Icc 0 ρ_max,
      |preyGrowthFactor f δ r₁ κ₁ h I_fn x I| ≤ P_max := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨hr1, _, hh, _, _, _, _, _⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨hL₁, _, hIL, hIU, _, hbranch, _⟩
  obtain ⟨F_max, hF, _, _, K_max, hK, _, _, hbd⟩ := exists_bounds_Icc_of_rateReg hreg hL₁
  let P_max : ℝ := (F_max ^ 2 + K_max + 2 * r₁ * h * F_max) +
    (2 * K_max * h * F_max + r₁ * h ^ 2 * F_max ^ 2) * (ρ_max + I_U) +
    K_max * h ^ 2 * F_max ^ 2 * (ρ_max ^ 2 + ρ_max * I_U + I_U ^ 2)
  have hIU_pos : 0 < I_U := lt_trans hIL hIU
  refine ⟨P_max, by positivity, fun x hx I hI ↦ ?_⟩
  have hfx := (hbd x ⟨hx.1.le, hx.2.le⟩).1
  have hκx := (hbd x ⟨hx.1.le, hx.2.le⟩).2.2.1
  have hEx := hbranch x hx
  have hEx_le : |I_fn x| ≤ I_U := by rw [abs_of_nonneg (lt_trans hIL hEx.1).le]; exact hEx.2.1.le
  have hI_le : |I| ≤ ρ_max := by rw [abs_of_nonneg hI.1]; exact hI.2
  rw [preyGrowthFactor_apply]
  have h1 : |f x ^ 2 + (κ₁ - δ x) - 2 * r₁ * h * f x| ≤ F_max ^ 2 + K_max + 2 * r₁ * h * F_max := by
    calc _ ≤ |f x ^ 2 + (κ₁ - δ x)| + |2 * r₁ * h * f x| := abs_sub _ _
      _ ≤ (|f x| ^ 2 + |κ₁ - δ x|) + 2 * r₁ * h * |f x| := by
          gcongr
          · exact (abs_add_le _ _).trans (by rw [abs_pow])
          · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r₁ * h)]
      _ ≤ _ := by gcongr
  have h2 : |(2 * (κ₁ - δ x) * h * f x - r₁ * h ^ 2 * f x ^ 2) * (I + I_fn x)| ≤
      (2 * K_max * h * F_max + r₁ * h ^ 2 * F_max ^ 2) * (ρ_max + I_U) := by
    rw [abs_mul]
    have ha : |2 * (κ₁ - δ x) * h * f x - r₁ * h ^ 2 * f x ^ 2| ≤
        2 * K_max * h * F_max + r₁ * h ^ 2 * F_max ^ 2 := by
      calc _ ≤ |2 * (κ₁ - δ x) * h * f x| + |r₁ * h ^ 2 * f x ^ 2| := abs_sub _ _
        _ = 2 * |κ₁ - δ x| * h * |f x| + r₁ * h ^ 2 * |f x| ^ 2 := by
            simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
              abs_of_nonneg hh, abs_of_nonneg hr1.le]
        _ ≤ _ := by gcongr
    exact mul_le_mul ha ((abs_add_le _ _).trans (add_le_add hI_le hEx_le))
      (abs_nonneg _) (by positivity)
  have h3 : |(κ₁ - δ x) * h ^ 2 * f x ^ 2 * (I ^ 2 + I * I_fn x + I_fn x ^ 2)| ≤
      K_max * h ^ 2 * F_max ^ 2 * (ρ_max ^ 2 + ρ_max * I_U + I_U ^ 2) := by
    rw [abs_mul]
    have ha : |(κ₁ - δ x) * h ^ 2 * f x ^ 2| ≤ K_max * h ^ 2 * F_max ^ 2 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg h)]; gcongr
    have hb : |I ^ 2 + I * I_fn x + I_fn x ^ 2| ≤ ρ_max ^ 2 + ρ_max * I_U + I_U ^ 2 := by
      calc _ ≤ |I ^ 2 + I * I_fn x| + |I_fn x ^ 2| := abs_add_le _ _
        _ ≤ (|I| ^ 2 + |I| * |I_fn x|) + |I_fn x| ^ 2 := by
            rw [abs_pow]; gcongr; exact (abs_add_le _ _).trans (by rw [abs_pow, abs_mul])
        _ ≤ _ := by gcongr
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  linarith [abs_add_le (f x ^ 2 + (κ₁ - δ x) - 2 * r₁ * h * f x +
    (2 * (κ₁ - δ x) * h * f x - r₁ * h ^ 2 * f x ^ 2) * (I + I_fn x))
    ((κ₁ - δ x) * h ^ 2 * f x ^ 2 * (I ^ 2 + I * I_fn x + I_fn x ^ 2)),
    abs_add_le (f x ^ 2 + (κ₁ - δ x) - 2 * r₁ * h * f x)
      ((2 * (κ₁ - δ x) * h * f x - r₁ * h ^ 2 * f x ^ 2) * (I + I_fn x))]

private lemma hasFDerivAt_implicit_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} {φ : E → ℝ} {L : ℝ × E →L[ℝ] ℝ} {p₀ : E}
    (hg : HasFDerivAt g L (φ p₀, p₀)) (hLy : L (1, 0) ≠ 0)
    (hroot : ∀ᶠ p in nhds p₀, g (φ p, p) = g (φ p₀, p₀))
    (hlip : ∃ K : ℝ, ∀ᶠ p in nhds p₀, ‖φ p - φ p₀‖ ≤ K * ‖p - p₀‖) :
    HasFDerivAt φ (-(L (1, 0))⁻¹ • L.comp (ContinuousLinearMap.inr ℝ ℝ E)) p₀ := by
  rcases hlip with ⟨K, hK⟩
  have hφ_cont : ContinuousAt φ p₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C : ℝ := max K 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hK
    refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), fun p hp ↦ ?_⟩
    rw [dist_eq_norm]
    have hpK : ‖φ p - φ p₀‖ ≤ K * ‖p - p₀‖ := hball (lt_of_lt_of_le hp (min_le_left _ _))
    have hpball : ‖p - p₀‖ < ε / C := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hp (min_le_right _ _)
    calc ‖φ p - φ p₀‖ ≤ K * ‖p - p₀‖ := hpK
      _ ≤ C * ‖p - p₀‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hpball hC
      _ = ε := mul_div_cancel₀ _ hC.ne'
  have hbigO : (fun p : E ↦ (φ p - φ p₀, p - p₀)) =O[nhds p₀] fun p : E ↦ p - p₀ := by
    refine Asymptotics.isBigO_iff.mpr ⟨max K 1, ?_⟩
    filter_upwards [hK] with p hp
    rw [Prod.norm_def]
    exact max_le (hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  have ho := ((hasFDerivAt_iff_isLittleO.mp hg).comp_tendsto
    (hφ_cont.prodMk continuousAt_id)).trans_isBigO hbigO
  have hL_split : ∀ (dy : ℝ) (dp : E), L (dy, dp) = L (1, 0) * dy + L (0, dp) := fun dy dp ↦ by
    have hvec : (dy, dp) = dy • (1, (0 : E)) + (0, dp) := by ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul, mul_comm]
  have hlin : (fun p : E ↦ -(L (1, 0) * (φ p - φ p₀) + L (0, p - p₀))) =o[nhds p₀]
      fun p ↦ p - p₀ := by
    refine ho.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hroot] with p hp
    change g (φ p, p) - g (φ p₀, p₀) - L ((φ p, p) - (φ p₀, p₀)) = _
    rw [hp, sub_self, zero_sub]; exact congrArg Neg.neg (hL_split _ _)
  refine hasFDerivAt_iff_isLittleO.mpr ((hlin.const_smul_left (-(L (1, 0))⁻¹)).congr' ?_ .rfl)
  filter_upwards with p
  change -(L (1, 0))⁻¹ * -(L (1, 0) * (φ p - φ p₀) + L (0, p - p₀)) =
    φ p - φ p₀ - (-(L (1, 0))⁻¹ • L.comp (ContinuousLinearMap.inr ℝ ℝ E)) (p - p₀)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, smul_eq_mul]
  field_simp [hLy]; ring

private lemma hasFDerivAt_preyGrowthRate {r₁ κ₁ h : ℝ} {f δ : ℝ → ℝ}
    (hf3 : ContDiff ℝ 3 f) (hδ3 : ContDiff ℝ 3 δ)
    (hh : 0 ≤ h) {x I : ℝ} (hf_nn : 0 ≤ f x) (hI_nn : 0 ≤ I) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p : ℝ × ℝ ↦ preyGrowthRate f δ r₁ κ₁ h p.2 p.1) L (I, x) := by
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (I, x) :=
    hasFDerivAt_snd
  have hf := (hf3.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt (I, x) hsnd
  have hδd := (hδ3.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt (I, x) hsnd
  have hI : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (I, x) :=
    hasFDerivAt_fst
  have hden_ne : 1 + h * f x * I ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv (pow_ne_zero 2 hden_ne)).comp_hasFDerivAt (I, x)
    ((((hf.const_mul h).mul hI).const_add (1 : ℝ)).pow 2)
  have hmain : HasFDerivAt _ _ (I, x) :=
    (hasFDerivAt_const r₁ (I, x)).sub
      ((((hf.pow 2).mul hinv).add_const κ₁).sub hδd |>.mul hI)
  refine ⟨_, hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
    preyGrowthRate_apply, predationFactor_apply, div_eq_mul_inv]
  ring

/-- Local Lipschitz continuity of `I_fn` on `(x_star - L₁, x_star + L₁)`. -/
theorem lipschitzOnWith_preyEquil {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U : ℝ}
    {f δ I_fn : ℝ → ℝ} (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn) :
    ∃ K_I : ℝ≥0, LipschitzOnWith K_I I_fn (Ioo (x_star - L₁) (x_star + L₁)) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, hf3, hδ3, hf_nn, _⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨hL₁, hG, hIL, hIU, _, hbranch, _⟩
  obtain ⟨F_max, _, F'_max, _, _, _, Δ'_max, _, hbd⟩ :=
    exists_bounds_Icc_of_rateReg (x_star := x_star) hreg hL₁
  have hIU_pos : 0 < I_U := lt_trans hIL hIU
  let M_x : ℝ := (2 * F_max * F'_max + Δ'_max) * I_U
  let K_I : ℝ≥0 := ⟨M_x / G_star, div_nonneg (by positivity) hG.le⟩
  refine ⟨K_I, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  change |I_fn x - I_fn y| ≤ (M_x / G_star) * |x - y|
  have hEx := hbranch x hx; have hEy := hbranch y hy
  have hEx_pos : 0 < I_fn x := lt_trans hIL hEx.1
  have hEy_pos : 0 < I_fn y := lt_trans hIL hEy.1
  have hmin_pos : 0 < min (I_fn x) (I_fn y) := lt_min hEx_pos hEy_pos
  have h_lhs : G_star * |I_fn x - I_fn y| ≤
      |preyGrowthRate f δ r₁ κ₁ h x (I_fn x) - preyGrowthRate f δ r₁ κ₁ h x (I_fn y)| :=
    mul_abs_sub_le_abs_sub_of_le_abs_deriv (m := G_star)
      (fun c hc ↦ (differentiableAt_preyGrowthRate_Ici hh (hf_nn x) (le_trans hmin_pos.le
        ((mem_uIcc.mp hc).elim (fun h ↦ (min_le_left _ _).trans h.1)
          (fun h ↦ (min_le_right _ _).trans h.1)))).continuousAt.continuousWithinAt)
      (fun c hc ↦ (differentiableAt_preyGrowthRate_Ici hh (hf_nn x)
        (hmin_pos.trans hc.1).le).hasDerivAt)
      (fun c hc ↦ by
        linarith [hEx.2.2.2 c (hmin_pos.trans hc.1),
          neg_le_abs (deriv (fun z ↦ preyGrowthRate f δ r₁ κ₁ h x z) c)])
  let I₀ : ℝ := I_fn y
  have hf1 : Differentiable ℝ f := hf3.differentiable (by simp)
  have hδ1 : Differentiable ℝ δ := hδ3.differentiable (by simp)
  have hG_deriv_x : ∀ w : ℝ, HasDerivAt (fun z ↦ preyGrowthRate f δ r₁ κ₁ h z I₀)
      (-(2 * f w * deriv f w / (1 + h * f w * I₀) ^ 3 - deriv δ w) * I₀) w := fun w ↦ by
    have hden_ne : 1 + h * f w * I₀ ≠ 0 := by
      have := mul_nonneg (mul_nonneg hh (hf_nn w)) hEy_pos.le; linarith
    have hfw := (hf1 w).hasDerivAt
    have hden : HasDerivAt (fun z ↦ (1 + h * f z * I₀) ^ 2)
        (2 * (1 + h * f w * I₀) * (h * deriv f w * I₀)) w :=
      ((((hfw.const_mul h).mul_const I₀).const_add 1).pow 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by dsimp [Pi.pow_apply]) |>.congr_deriv
        (by ring)
    have hF : HasDerivAt (fun z ↦ f z ^ 2 / (1 + h * f z * I₀) ^ 2)
        (2 * f w * deriv f w / (1 + h * f w * I₀) ^ 3) w := by
      have hfsq : HasDerivAt (fun z ↦ f z ^ 2) (2 * f w * deriv f w) w :=
        (hfw.pow 2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ rfl) |>.congr_deriv (by ring)
      refine (hfsq.div hden (pow_ne_zero 2 hden_ne)).congr_deriv ?_
      field_simp [hden_ne]; ring
    have hsub_d : HasDerivAt _ _ w := (hasDerivAt_const w r₁).sub
      (((hF.add_const κ₁).sub (hδ1 w).hasDerivAt).mul_const I₀)
    refine (hsub_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv
      (by ring)
    simp only [Pi.sub_apply, preyGrowthRate_apply, predationFactor_apply, sq]
  have h_rhs :
      |preyGrowthRate f δ r₁ κ₁ h x I₀ - preyGrowthRate f δ r₁ κ₁ h y I₀| ≤ M_x * |x - y| := by
    have hmv := (convex_Ioo (x_star - L₁) (x_star + L₁)).norm_image_sub_le_of_norm_deriv_le
      (C := M_x) (fun w _ ↦ (hG_deriv_x w).differentiableAt) (fun w hw ↦ ?_) hy hx
    · simpa [Real.norm_eq_abs] using hmv
    · rw [Real.norm_eq_abs, (hG_deriv_x w).deriv, abs_mul, abs_neg, abs_of_nonneg hEy_pos.le]
      have hbw := hbd w ⟨hw.1.le, hw.2.le⟩
      have hden_ge : 1 ≤ (1 + h * f w * I₀) ^ 3 := one_le_pow₀ (by
        have := mul_nonneg (mul_nonneg hh (hf_nn w)) hEy_pos.le; dsimp [I₀]; linarith)
      have hF_bd : |2 * f w * deriv f w / (1 + h * f w * I₀) ^ 3| ≤ 2 * F_max * F'_max := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden_ge)]
        refine (div_le_self (by positivity) hden_ge).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        gcongr
        · exact hbw.1
        · exact hbw.2.1
      calc |2 * f w * deriv f w / (1 + h * f w * I₀) ^ 3 - deriv δ w| * I₀ ≤
            (|2 * f w * deriv f w / (1 + h * f w * I₀) ^ 3| + |deriv δ w|) * I₀ :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) hEy_pos.le
        _ ≤ (2 * F_max * F'_max + Δ'_max) * I_U :=
          mul_le_mul (add_le_add hF_bd hbw.2.2.2) hEy.2.1.le hEy_pos.le (by positivity)
  rw [hEx.2.2.1, zero_sub, abs_neg] at h_lhs
  rw [hEy.2.2.1, sub_zero] at h_rhs
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hG).mpr (by linarith [h_lhs.trans h_rhs])

/-- Differentiability of the quasi-steady equilibrium branch `I_fn` on
`(x_star - L₁, x_star + L₁)`. -/
theorem hasDerivAt_preyEquil {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U : ℝ}
    {f δ I_fn : ℝ → ℝ} (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    {x : ℝ} (hx : x ∈ Ioo (x_star - L₁) (x_star + L₁)) : HasDerivAt I_fn (deriv I_fn x) x := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, hf3, hδ3, hf_nn, _⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨_, hG, hIL, _, _, hbranch, _⟩
  rcases hbranch x hx with ⟨hIL_x, _, _, hderiv_ub⟩
  have hEx_pos : 0 < I_fn x := lt_trans hIL hIL_x
  obtain ⟨L, hL⟩ :=
    hasFDerivAt_preyGrowthRate (r₁ := r₁) (κ₁ := κ₁) hf3 hδ3 hh (hf_nn x) hEx_pos.le
  have hLy_eq : L (1, 0) = deriv (fun y ↦ preyGrowthRate f δ r₁ κ₁ h x y) (I_fn x) := by
    have hdg := (hL.comp (I_fn x) ((hasDerivAt_id (I_fn x)).hasFDerivAt.prodMk
      (hasDerivAt_const (I_fn x) x).hasFDerivAt)).hasDerivAt
    have hdg' : HasDerivAt (fun y ↦ preyGrowthRate f δ r₁ κ₁ h x y) (L (1, 0)) (I_fn x) := by
      refine (hdg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    exact hdg'.deriv.symm
  have hLy_ne : L (1, 0) ≠ 0 := by rw [hLy_eq]; linarith [hderiv_ub (I_fn x) hEx_pos]
  obtain ⟨K_I, hK_I⟩ := lipschitzOnWith_preyEquil hreg heq
  have hmem : Ioo (x_star - L₁) (x_star + L₁) ∈ nhds x := isOpen_Ioo.mem_nhds hx
  have hfderiv := hasFDerivAt_implicit_of_lipschitz hL hLy_ne
    (Filter.Eventually.mono hmem fun y hy ↦ by rw [(hbranch y hy).2.2.1, (hbranch x hx).2.2.1])
    ⟨K_I, Filter.Eventually.mono hmem fun y hy ↦ by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hK_I.dist_le_mul y hy x hx⟩
  exact hfderiv.hasDerivAt.congr_deriv hfderiv.hasDerivAt.deriv.symm

/-- Uniform derivative bound `|deriv I_fn x| ≤ C_I` on `(x_star - L₁, x_star + L₁)`. -/
theorem abs_deriv_preyEquil_le {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U : ℝ}
    {f δ I_fn : ℝ → ℝ} (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn) :
    ∃ C_I ≥ 0, ∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), |deriv I_fn x| ≤ C_I := by
  obtain ⟨K_I, hK_I⟩ := lipschitzOnWith_preyEquil hreg heq
  refine ⟨K_I, K_I.coe_nonneg, fun x hx ↦ ?_⟩
  have ht : Filter.Tendsto (fun t : ℝ ↦ x + t) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
    have hc : ContinuousAt (fun t : ℝ ↦ x + t) 0 := continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
    (hasDerivAt_preyEquil hreg heq hx).tendsto_slope_zero_right) ?_
  filter_upwards [ht (isOpen_Ioo.mem_nhds hx), self_mem_nhdsWithin] with t ht ht0
  have ht_pos : 0 < t := ht0
  simp only [Function.comp_apply, smul_eq_mul]
  rw [abs_mul, abs_inv, abs_of_pos ht_pos, inv_mul_eq_div, div_le_iff₀ ht_pos]
  simpa [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos] using
    hK_I.dist_le_mul (x + t) ht x hx

private lemma abs_predationCoeff_sub_le {h d I₁ C₁ I₂ C₂ M_I M_C : ℝ}
    (hh : 0 ≤ h) (hd : 0 < d) (hd1 : d ≤ 1 + h * C₁ * I₁) (hd2 : d ≤ 1 + h * C₂ * I₂)
    (hI₁ : |I₁| ≤ M_I) (hI₂ : |I₂| ≤ M_I) (hC₁ : |C₁| ≤ M_C) (hC₂ : |C₂| ≤ M_C) :
    |C₁ / (1 + h * C₁ * I₁) ^ 2 - C₂ / (1 + h * C₂ * I₂) ^ 2| ≤
      ((M_C ^ 2 * h * (2 + 2 * h * M_C * M_I)) / d ^ 4) * |I₁ - I₂| +
      ((1 + h ^ 2 * M_C ^ 2 * M_I ^ 2) / d ^ 4) * |C₁ - C₂| := by
  have h1_pos : 0 < 1 + h * C₁ * I₁ := lt_of_lt_of_le hd hd1
  have h2_pos : 0 < 1 + h * C₂ * I₂ := lt_of_lt_of_le hd hd2
  have hden_ge : d ^ 4 ≤ (1 + h * C₁ * I₁) ^ 2 * (1 + h * C₂ * I₂) ^ 2 := by
    have : d ^ 2 ≤ (1 + h * C₁ * I₁) ^ 2 := by nlinarith
    have : d ^ 2 ≤ (1 + h * C₂ * I₂) ^ 2 := by nlinarith
    nlinarith [sq_nonneg d]
  have heq : C₁ / (1 + h * C₁ * I₁) ^ 2 - C₂ / (1 + h * C₂ * I₂) ^ 2 =
      ((C₁ - C₂) * (1 - h ^ 2 * C₁ * C₂ * I₂ ^ 2) +
        h * C₁ * C₂ * (2 + h * C₁ * (I₁ + I₂)) * (I₂ - I₁)) /
        ((1 + h * C₁ * I₁) ^ 2 * (1 + h * C₂ * I₂) ^ 2) := by
    rw [div_sub_div _ _ (pow_ne_zero 2 h1_pos.ne') (pow_ne_zero 2 h2_pos.ne')]; congr 1; ring
  rw [heq, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos h1_pos) (sq_pos_of_pos h2_pos))]
  have hM_I : 0 ≤ M_I := (abs_nonneg I₁).trans hI₁
  have hM_C : 0 ≤ M_C := (abs_nonneg C₁).trans hC₁
  have ht1 : |(C₁ - C₂) * (1 - h ^ 2 * C₁ * C₂ * I₂ ^ 2)| ≤
      (1 + h ^ 2 * M_C ^ 2 * M_I ^ 2) * |C₁ - C₂| := by
    rw [abs_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |1 - h ^ 2 * C₁ * C₂ * I₂ ^ 2| ≤ 1 + |h ^ 2 * C₁ * C₂ * I₂ ^ 2| := by
          simpa only [abs_one] using abs_sub (1 : ℝ) _
      _ = 1 + h ^ 2 * |C₁| * |C₂| * |I₂| ^ 2 := by
          simp only [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg h)]
      _ ≤ 1 + h ^ 2 * M_C * M_C * M_I ^ 2 := by gcongr
      _ = 1 + h ^ 2 * M_C ^ 2 * M_I ^ 2 := by ring
  have ht2 : |h * C₁ * C₂ * (2 + h * C₁ * (I₁ + I₂)) * (I₂ - I₁)| ≤
      (M_C ^ 2 * h * (2 + 2 * h * M_C * M_I)) * |I₁ - I₂| := by
    rw [abs_mul, abs_sub_comm I₂ I₁]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have ha : |h * C₁ * C₂| ≤ M_C ^ 2 * h := by
      simp only [abs_mul, abs_of_nonneg hh]
      calc h * |C₁| * |C₂| ≤ h * M_C * M_C := by gcongr
        _ = M_C ^ 2 * h := by ring
    have hb : |2 + h * C₁ * (I₁ + I₂)| ≤ 2 + 2 * h * M_C * M_I := by
      calc |2 + h * C₁ * (I₁ + I₂)| ≤ 2 + |h * C₁ * (I₁ + I₂)| :=
            (abs_add_le (2 : ℝ) (h * C₁ * (I₁ + I₂))).trans_eq (by rw [abs_of_pos two_pos])
        _ = 2 + h * |C₁| * |I₁ + I₂| := by simp only [abs_mul, abs_of_nonneg hh]
        _ ≤ 2 + h * M_C * (|I₁| + |I₂|) := by gcongr; exact abs_add_le _ _
        _ ≤ 2 + h * M_C * (M_I + M_I) := by gcongr
        _ = 2 + 2 * h * M_C * M_I := by ring
    exact (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) (by positivity))
  calc _ ≤ ((1 + h ^ 2 * M_C ^ 2 * M_I ^ 2) * |C₁ - C₂| +
          (M_C ^ 2 * h * (2 + 2 * h * M_C * M_I)) * |I₁ - I₂|) / d ^ 4 :=
        div_le_div₀ (by positivity) ((abs_add_le _ _).trans (add_le_add ht1 ht2))
          (pow_pos hd 4) hden_ge
    _ = _ := by ring

private lemma deriv_predationSubDelta {f δ : ℝ → ℝ} {h I C y : ℝ}
    (hf1 : DifferentiableAt ℝ f y) (hδ1 : DifferentiableAt ℝ δ y) :
    deriv (fun z ↦ predationFactor f h z I C - δ z) y =
      (C / (1 + h * C * I) ^ 2) * deriv f y - deriv δ y := by
  have hd := ((hf1.hasDerivAt.mul_const C).div_const ((1 + h * C * I) ^ 2)).sub hδ1.hasDerivAt
  exact ((hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    dsimp only [Pi.sub_apply]; rw [predationFactor_apply])).congr_deriv (by ring)).deriv

private lemma abs_optTrait_sub_le_of_den {r₁ κ₁ h κ_star x_star L₁ L₂ L₃ A₀ A_Φ : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    {F'_max d M_I M_C I₁ C₁ I₂ C₂ : ℝ} (hF' : 0 ≤ F'_max)
    (hF'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv f x| ≤ F'_max)
    (hd : 0 < d) (hd1 : d ≤ 1 + h * C₁ * I₁) (hd2 : d ≤ 1 + h * C₂ * I₂)
    (hI₁ : |I₁| ≤ M_I) (hI₂ : |I₂| ≤ M_I) (hC₁ : |C₁| ≤ M_C) (hC₂ : |C₂| ≤ M_C)
    (hbI₁ : |I₁ - I_fn x_star| < L₂) (hbC₁ : |C₁ - f x_star| < L₃)
    (hbI₂ : |I₂ - I_fn x_star| < L₂) (hbC₂ : |C₂ - f x_star| < L₃) :
    |x_m I₁ C₁ - x_m I₂ C₂| ≤
      (F'_max / A₀) * (((M_C ^ 2 * h * (2 + 2 * h * M_C * M_I)) / d ^ 4) * |I₁ - I₂| +
        ((1 + h ^ 2 * M_C ^ 2 * M_I ^ 2) / d ^ 4) * |C₁ - C₂|) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, hf3, hδ3, _, _⟩
  rcases hasPredatorPreyConvexity_iff.mp hconv with ⟨_, _, _, hA₀, _, hconv2, hcrit, _⟩
  have hx1 := hcrit I₁ hbI₁ C₁ hbC₁; have hx2 := hcrit I₂ hbI₂ C₂ hbC₂
  let x₁ := x_m I₁ C₁; let x₂ := x_m I₂ C₂
  have hf1 : Differentiable ℝ f := hf3.differentiable (by simp)
  have hδ1 : Differentiable ℝ δ := hδ3.differentiable (by simp)
  let g₁ : ℝ → ℝ := fun y ↦ deriv (fun z ↦ predationFactor f h z I₁ C₁ - δ z) y
  have hg₁_eq : g₁ = fun y ↦ (C₁ / (1 + h * C₁ * I₁) ^ 2) * deriv f y - deriv δ y :=
    funext fun y ↦ deriv_predationSubDelta (hf1 y) (hδ1 y)
  have hg₁_diff : Differentiable ℝ g₁ := by
    rw [hg₁_eq]
    have hf2 : Differentiable ℝ (deriv f) := by
      simpa [iteratedDeriv_one] using hf3.differentiable_iteratedDeriv 1 (by norm_num)
    have hδ2 : Differentiable ℝ (deriv δ) := by
      simpa [iteratedDeriv_one] using hδ3.differentiable_iteratedDeriv 1 (by norm_num)
    exact (hf2.const_mul _).sub hδ2
  have h_lhs : A₀ * |x₁ - x₂| ≤ |g₁ x₂ - g₁ x₁| := by
    rw [abs_sub_comm x₁ x₂]
    refine mul_abs_sub_le_abs_sub_of_le_abs_deriv (a := x₂) (b := x₁) (m := A₀)
      hg₁_diff.continuous.continuousOn (fun c _ ↦ (hg₁_diff c).hasDerivAt) fun c hc ↦ ?_
    rw [min_comm x₂ x₁, max_comm x₂ x₁] at hc
    have hc_mem : c ∈ Ioo (x_star - L₁) (x_star + L₁) :=
      ⟨lt_of_le_of_lt (le_min hx1.1.1.le hx2.1.1.le) hc.1,
        lt_of_lt_of_le hc.2 (max_le hx1.1.2.le hx2.1.2.le)⟩
    rw [show deriv g₁ c = iteratedDeriv 2 (fun z ↦ predationFactor f h z I₁ C₁ - δ z) c by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hconv2 c hc_mem I₁ hbI₁ C₁ hbC₁).trans (le_abs_self _)
  have hg₁_diff_val : g₁ x₂ - g₁ x₁ =
      (C₁ / (1 + h * C₁ * I₁) ^ 2 - C₂ / (1 + h * C₂ * I₂) ^ 2) * deriv f x₂ := by
    have hx1_zero : g₁ x₁ = 0 := hx1.2
    have hx2_zero : (C₂ / (1 + h * C₂ * I₂) ^ 2) * deriv f x₂ - deriv δ x₂ = 0 := by
      rw [← deriv_predationSubDelta (hf1 x₂) (hδ1 x₂)]; exact hx2.2
    dsimp only [g₁] at hx1_zero ⊢
    rw [hx1_zero, sub_zero, deriv_predationSubDelta (hf1 x₂) (hδ1 x₂)]; linarith
  have h_rhs : |g₁ x₂ - g₁ x₁| ≤
      F'_max * (((M_C ^ 2 * h * (2 + 2 * h * M_C * M_I)) / d ^ 4) * |I₁ - I₂| +
        ((1 + h ^ 2 * M_C ^ 2 * M_I ^ 2) / d ^ 4) * |C₁ - C₂|) := by
    rw [hg₁_diff_val, abs_mul, mul_comm]
    exact mul_le_mul (hF'_bd x₂ ⟨hx2.1.1.le, hx2.1.2.le⟩)
      (abs_predationCoeff_sub_le hh hd hd1 hd2 hI₁ hI₂ hC₁ hC₂) (abs_nonneg _) hF'
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hA₀).mpr (by linarith [h_lhs.trans h_rhs])

/-- Local Lipschitz continuity of `(I, C) ↦ x_m I C` on the nonnegative product box
`|I - I_fn x_star| < L₂`, `|C - f x_star| < L₃`, `0 ≤ I`, `0 ≤ C`. -/
theorem lipschitzOnWith_optTrait {r₁ κ₁ h κ_star x_star L₁ L₂ L₃ A₀ A_Φ : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m) :
    ∃ K_m : ℝ≥0, LipschitzOnWith K_m (fun p : ℝ × ℝ ↦ x_m p.1 p.2)
      {p : ℝ × ℝ | |p.1 - I_fn x_star| < L₂ ∧ |p.2 - f x_star| < L₃ ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, _, _, _, _⟩
  rcases hasPredatorPreyConvexity_iff.mp hconv with ⟨hL₁, _, _, hA₀, _, _, _, _⟩
  obtain ⟨_, _, F'_max, hF', _, _, _, _, hbd⟩ := exists_bounds_Icc_of_rateReg hreg hL₁
  let M_I : ℝ := |I_fn x_star| + L₂; let M_C : ℝ := |f x_star| + L₃
  let K_I : ℝ := (F'_max / A₀) * (M_C ^ 2 * h * (2 + 2 * h * M_C * M_I))
  let K_C : ℝ := (F'_max / A₀) * (1 + h ^ 2 * M_C ^ 2 * M_I ^ 2)
  let K_m : ℝ≥0 := ⟨K_I + K_C, by positivity⟩
  refine ⟨K_m, LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  change |x_m p₁.1 p₁.2 - x_m p₂.1 p₂.2| ≤ (K_I + K_C) * dist p₁ p₂
  have hI₁ : |p₁.1| ≤ M_I := by have := abs_sub_abs_le_abs_sub p₁.1 (I_fn x_star); linarith [hp₁.1]
  have hI₂ : |p₂.1| ≤ M_I := by have := abs_sub_abs_le_abs_sub p₂.1 (I_fn x_star); linarith [hp₂.1]
  have hC₁ : |p₁.2| ≤ M_C := by have := abs_sub_abs_le_abs_sub p₁.2 (f x_star); linarith [hp₁.2.1]
  have hC₂ : |p₂.2| ≤ M_C := by have := abs_sub_abs_le_abs_sub p₂.2 (f x_star); linarith [hp₂.2.1]
  have hd1 : (1 : ℝ) ≤ 1 + h * p₁.2 * p₁.1 := by
    have := mul_nonneg (mul_nonneg hh hp₁.2.2.2) hp₁.2.2.1; linarith
  have hd2 : (1 : ℝ) ≤ 1 + h * p₂.2 * p₂.1 := by
    have := mul_nonneg (mul_nonneg hh hp₂.2.2.2) hp₂.2.2.1; linarith
  have hsub := abs_optTrait_sub_le_of_den hreg hconv hF' (fun x hx ↦ (hbd x hx).2.1)
    zero_lt_one hd1 hd2 hI₁ hI₂ hC₁ hC₂ hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1
  have h1 : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have h2 : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  calc |x_m p₁.1 p₁.2 - x_m p₂.1 p₂.2| ≤ K_I * |p₁.1 - p₂.1| + K_C * |p₁.2 - p₂.2| :=
        hsub.trans_eq (by dsimp [K_I, K_C]; norm_num; ring)
    _ ≤ K_I * dist p₁ p₂ + K_C * dist p₁ p₂ := by gcongr
    _ = (K_I + K_C) * dist p₁ p₂ := by ring

/-- Implicit right-differentiation and uniform partial-derivative bounds for `s ↦ x_m (I s) (C s)`
on `[0, ∞)` whenever `|I t - I_fn x_star| < L₂`, `|C t - f x_star| < L₃`, `0 ≤ I t`, and
`0 ≤ C t`. -/
theorem hasDerivWithinAt_optTrait {r₁ κ₁ h κ_star x_star L₁ L₂ L₃ A₀ A_Φ : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m) :
    ∃ K_I ≥ 0, ∃ K_C ≥ 0, ∀ {I C : ℝ → ℝ} {I' C' t : ℝ},
      |I t - I_fn x_star| < L₂ → |C t - f x_star| < L₃ → 0 ≤ I t → 0 ≤ C t →
      HasDerivWithinAt I I' (Ici 0) t → HasDerivWithinAt C C' (Ici 0) t →
      ∃ dI dC : ℝ, |dI| ≤ K_I ∧ |dC| ≤ K_C ∧
        HasDerivWithinAt (fun s ↦ x_m (I s) (C s)) (dI * I' + dC * C') (Ici 0) t := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, hf3, hδ3, _, _⟩
  rcases hasPredatorPreyConvexity_iff.mp hconv with ⟨hL₁, _, _, hA₀, _, hconv2, hcrit, _⟩
  obtain ⟨_, _, F'_max, hF', _, _, _, _, hbd⟩ :=
    exists_bounds_Icc_of_rateReg (x_star := x_star) hreg hL₁
  let M_C : ℝ := |f x_star| + L₃
  let K_I : ℝ := (2 * h * M_C ^ 2 * F'_max) / A₀
  let K_C : ℝ := F'_max / A₀
  refine ⟨K_I, by positivity, K_C, by positivity,
    fun {I C I' C' t} hbI hbC hI_nn hC_nn hdI hdC ↦ ?_⟩
  let p₀ : ℝ × ℝ := (I t, C t); let x₀ : ℝ := x_m p₀.1 p₀.2
  have hx₀ := hcrit p₀.1 hbI p₀.2 hbC
  let M_I : ℝ := |I_fn x_star| + L₂
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ |
    |p.1 - I_fn x_star| < L₂ ∧ |p.2 - f x_star| < L₃ ∧ 1 / 2 < 1 + h * p.2 * p.1}
  have hU_open : IsOpen U :=
    ((continuous_fst.sub continuous_const).abs.isOpen_preimage _ isOpen_Iio).inter
      (((continuous_snd.sub continuous_const).abs.isOpen_preimage _ isOpen_Iio).inter
        ((continuous_const.add ((continuous_const.mul continuous_snd).mul
          continuous_fst)).isOpen_preimage _ isOpen_Ioi))
  have hU_nhds : U ∈ nhds p₀ :=
    hU_open.mem_nhds ⟨hbI, hbC, by have := mul_nonneg (mul_nonneg hh hC_nn) hI_nn; linarith⟩
  let g : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    (q.2.2 / (1 + h * q.2.2 * q.2.1) ^ 2) * deriv f q.1 - deriv δ q.1
  have hf1 : Differentiable ℝ f := hf3.differentiable (by simp)
  have hδ1 : Differentiable ℝ δ := hδ3.differentiable (by simp)
  have hf2 : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using hf3.differentiable_iteratedDeriv 1 (by norm_num)
  have hδ2 : Differentiable ℝ (deriv δ) := by
    simpa [iteratedDeriv_one] using hδ3.differentiable_iteratedDeriv 1 (by norm_num)
  have hden_ne : 1 + h * p₀.2 * p₀.1 ≠ 0 := by
    have := mul_nonneg (mul_nonneg hh hC_nn) hI_nn; linarith
  have hL_ex : ∃ L : ℝ × (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt g L (x₀, p₀) := by
    have hI : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) _ (x₀, p₀) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (x₀, p₀)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    have hC : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) _ (x₀, p₀) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (x₀, p₀)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    have hinv := (hasDerivAt_inv (pow_ne_zero 2 hden_ne)).comp_hasFDerivAt (x₀, p₀)
      ((((hC.const_mul h).mul hI).const_add (1 : ℝ)).pow 2)
    have hfx := (hf2 x₀).hasDerivAt.comp_hasFDerivAt (x₀, p₀)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    have hδx := (hδ2 x₀).hasDerivAt.comp_hasFDerivAt (x₀, p₀)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    have hmain : HasFDerivAt _ _ (x₀, p₀) := ((hC.mul hinv).mul hfx).sub hδx
    refine ⟨_, hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)⟩
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, g, div_eq_mul_inv]
  rcases hL_ex with ⟨L, hL⟩
  have hLx_eq : L (1, 0) = iteratedDeriv 2 (fun z ↦ predationFactor f h z p₀.1 p₀.2 - δ z) x₀ := by
    have hdg := (hL.comp x₀ ((hasDerivAt_id x₀).hasFDerivAt.prodMk
      (hasDerivAt_const x₀ p₀).hasFDerivAt)).hasDerivAt
    have hcon : (fun z ↦ g (id z, p₀)) =
        fun z ↦ deriv (fun w ↦ predationFactor f h w p₀.1 p₀.2 - δ w) z :=
      funext fun z ↦ (deriv_predationSubDelta (hf1 z) (hδ1 z)).symm
    have hdg' : HasDerivAt (fun z ↦ deriv (fun w ↦ predationFactor f h w p₀.1 p₀.2 - δ w) z)
        (L (1, (0 : ℝ × ℝ))) x₀ := by
      refine (hdg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
        (congrFun hcon z).symm)).congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [← hdg'.deriv, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hLx_ge : A₀ ≤ L (1, 0) := by rw [hLx_eq]; exact hconv2 x₀ hx₀.1 p₀.1 hbI p₀.2 hbC
  have hLx_ne : L (1, 0) ≠ 0 := (lt_of_lt_of_le hA₀ hLx_ge).ne'
  have hroot : ∀ᶠ p in nhds p₀, g (x_m p.1 p.2, p) = g (x₀, p₀) := by
    filter_upwards [hU_nhds] with p hp
    dsimp only [g]
    rw [← deriv_predationSubDelta (hf1 (x_m p.1 p.2)) (hδ1 (x_m p.1 p.2)),
      (hcrit p.1 hp.1 p.2 hp.2.1).2, ← deriv_predationSubDelta (hf1 x₀) (hδ1 x₀), hx₀.2]
  let K_lip : ℝ := (F'_max / A₀) *
    (((M_C ^ 2 * h * (2 + 2 * h * M_C * M_I)) / (1 / 2 : ℝ) ^ 4) +
      ((1 + h ^ 2 * M_C ^ 2 * M_I ^ 2) / (1 / 2 : ℝ) ^ 4))
  have hlip : ∃ K : ℝ, ∀ᶠ p in nhds p₀, ‖x_m p.1 p.2 - x₀‖ ≤ K * ‖p - p₀‖ := by
    refine ⟨K_lip, ?_⟩
    filter_upwards [hU_nhds] with p hp
    have hpI : |p.1| ≤ M_I := by have := abs_sub_abs_le_abs_sub p.1 (I_fn x_star); linarith [hp.1]
    have hp0I : |p₀.1| ≤ M_I := by have := abs_sub_abs_le_abs_sub p₀.1 (I_fn x_star); linarith [hbI]
    have hpC : |p.2| ≤ M_C := by have := abs_sub_abs_le_abs_sub p.2 (f x_star); linarith [hp.2.1]
    have hp0C : |p₀.2| ≤ M_C := by have := abs_sub_abs_le_abs_sub p₀.2 (f x_star); linarith [hbC]
    have hp0_den : (1 / 2 : ℝ) ≤ 1 + h * p₀.2 * p₀.1 := by
      have := mul_nonneg (mul_nonneg hh hC_nn) hI_nn; linarith
    have hsub := abs_optTrait_sub_le_of_den hreg hconv hF' (fun x hx ↦ (hbd x hx).2.1)
      (by norm_num : (0 : ℝ) < 1 / 2) hp.2.2.le hp0_den hpI hp0I hpC hp0C hp.1 hp.2.1 hbI hbC
    have h1 : |p.1 - p₀.1| ≤ ‖p - p₀‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    have h2 : |p.2 - p₀.2| ≤ ‖p - p₀‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
    rw [Real.norm_eq_abs]
    calc |x_m p.1 p.2 - x₀|
        ≤ (F'_max / A₀) * (((M_C ^ 2 * h * (2 + 2 * h * M_C * M_I)) / (1 / 2 : ℝ) ^ 4) *
            |p.1 - p₀.1| +
            ((1 + h ^ 2 * M_C ^ 2 * M_I ^ 2) / (1 / 2 : ℝ) ^ 4) * |p.2 - p₀.2|) := hsub
      _ ≤ (F'_max / A₀) * (((M_C ^ 2 * h * (2 + 2 * h * M_C * M_I)) / (1 / 2 : ℝ) ^ 4) *
            ‖p - p₀‖ +
            ((1 + h ^ 2 * M_C ^ 2 * M_I ^ 2) / (1 / 2 : ℝ) ^ 4) * ‖p - p₀‖) := by
          gcongr
      _ = K_lip * ‖p - p₀‖ := by dsimp [K_lip]; ring
  have hcomp := ((hasFDerivAt_implicit_of_lipschitz hL hLx_ne hroot hlip).comp_hasFDerivWithinAt t
    (hdI.hasFDerivWithinAt.prodMk hdC.hasFDerivWithinAt)).hasDerivWithinAt
  let L_xm := -(L (1, 0))⁻¹ • L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  let dI : ℝ := L_xm (1, 0); let dC : ℝ := L_xm (0, 1)
  have hsplit : L_xm (I', C') = dI * I' + dC * C' := by
    have hvec : (I', C') = I' • (1, (0 : ℝ)) + C' • ((0 : ℝ), 1) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm I', mul_comm C']
  have hLI : L (0, (1, 0)) = (-2 * h * p₀.2 ^ 2 / (1 + h * p₀.2 * p₀.1) ^ 3) * deriv f x₀ := by
    have hdg := (hL.comp p₀.1 ((hasDerivAt_const p₀.1 x₀).hasFDerivAt.prodMk
      ((hasDerivAt_id p₀.1).hasFDerivAt.prodMk
        (hasDerivAt_const p₀.1 p₀.2).hasFDerivAt))).hasDerivAt
    have hden_f : HasDerivAt (fun J : ℝ ↦ (1 + h * p₀.2 * J) ^ 2)
        (2 * (1 + h * p₀.2 * p₀.1) * (h * p₀.2)) p₀.1 :=
      ((((((hasDerivAt_id p₀.1).const_mul (h * p₀.2)).const_add 1).pow 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun J ↦ by dsimp [Pi.pow_apply])).congr_deriv
        (by simp only [id_eq]; ring))
    have h1d : HasDerivAt (fun J : ℝ ↦ g (x₀, (J, p₀.2)))
        ((-2 * h * p₀.2 ^ 2 / (1 + h * p₀.2 * p₀.1) ^ 3) * deriv f x₀) p₀.1 := by
      have hd_pre : HasDerivAt _ _ p₀.1 :=
        (((hasDerivAt_const p₀.1 p₀.2).div hden_f (pow_ne_zero 2 hden_ne)).mul_const
          (deriv f x₀)).sub (hasDerivAt_const p₀.1 (deriv δ x₀))
      exact (hd_pre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun J ↦ by
        simp only [Pi.sub_apply, Pi.div_apply, g])).congr_deriv (by field_simp [hden_ne]; ring)
    have h010 : ((L.comp ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))))) 1) = L (0, (1, 0)) := by
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    exact h010 ▸ hdg.unique (h1d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hLC : L (0, (0, 1)) = ((1 - h * p₀.2 * p₀.1) / (1 + h * p₀.2 * p₀.1) ^ 3) * deriv f x₀ := by
    have hdg := (hL.comp p₀.2 ((hasDerivAt_const p₀.2 x₀).hasFDerivAt.prodMk
      ((hasDerivAt_const p₀.2 p₀.1).hasFDerivAt.prodMk
        (hasDerivAt_id p₀.2).hasFDerivAt))).hasDerivAt
    have hden_f : HasDerivAt (fun D : ℝ ↦ (1 + h * D * p₀.1) ^ 2)
        (2 * (1 + h * p₀.2 * p₀.1) * (h * p₀.1)) p₀.2 :=
      ((((((hasDerivAt_id p₀.2).const_mul h).mul_const p₀.1).const_add 1).pow 2)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun D ↦ by
          dsimp [Pi.pow_apply]) |>.congr_deriv (by simp only [id_eq]; ring))
    have h1d : HasDerivAt (fun D : ℝ ↦ g (x₀, (p₀.1, D)))
        (((1 - h * p₀.2 * p₀.1) / (1 + h * p₀.2 * p₀.1) ^ 3) * deriv f x₀) p₀.2 := by
      have hd_pre : HasDerivAt _ _ p₀.2 :=
        (((hasDerivAt_id p₀.2).div hden_f (pow_ne_zero 2 hden_ne)).mul_const
          (deriv f x₀)).sub (hasDerivAt_const p₀.2 (deriv δ x₀))
      exact (hd_pre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun D ↦ by
        simp only [Pi.sub_apply, Pi.div_apply, id_eq, g])).congr_deriv
        (by simp only [id_eq]; field_simp [hden_ne]; ring)
    have h001 : ((L.comp ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))))) 1) = L (0, (0, 1)) := by
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    exact h001 ▸ hdg.unique (h1d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hp₀C : |p₀.2| ≤ M_C := by have := abs_sub_abs_le_abs_sub p₀.2 (f x_star); linarith [hbC]
  have hfx₀ : |deriv f x₀| ≤ F'_max := (hbd x₀ ⟨hx₀.1.1.le, hx₀.1.2.le⟩).2.1
  have hden1 : 1 ≤ 1 + h * p₀.2 * p₀.1 := by
    have := mul_nonneg (mul_nonneg hh hC_nn) hI_nn; linarith
  have hden3 : (1 : ℝ) ≤ (1 + h * p₀.2 * p₀.1) ^ 3 :=
    one_le_pow₀ hden1
  have hdI_le : |dI| ≤ K_I := by
    dsimp [dI, L_xm, K_I]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_eq_mul, hLI, abs_mul, abs_neg, abs_inv, abs_of_pos (lt_of_lt_of_le hA₀ hLx_ge)]
    rw [inv_mul_eq_div, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden3)]
    simp only [abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg hh, abs_pow]
    have h1 : 2 * h * |p₀.2| ^ 2 / (1 + h * p₀.2 * p₀.1) ^ 3 ≤ 2 * h * M_C ^ 2 :=
      (div_le_self (by positivity) hden3).trans (by gcongr)
    exact div_le_div₀ (by positivity) (mul_le_mul h1 hfx₀ (abs_nonneg _) (by positivity)) hA₀ hLx_ge
  have hdC_le : |dC| ≤ K_C := by
    dsimp [dC, L_xm, K_C]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_eq_mul, hLC, abs_mul, abs_neg, abs_inv, abs_of_pos (lt_of_lt_of_le hA₀ hLx_ge)]
    rw [inv_mul_eq_div, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden3)]
    have h1u : |1 - h * p₀.2 * p₀.1| ≤ 1 + h * p₀.2 * p₀.1 := by
      have := mul_nonneg (mul_nonneg hh hC_nn) hI_nn
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hfrac : |1 - h * p₀.2 * p₀.1| / (1 + h * p₀.2 * p₀.1) ^ 3 ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one hden3)).mpr
        (h1u.trans (le_self_pow₀ hden1 (by norm_num)))
    exact div_le_div₀ (by positivity)
      ((mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)).trans (by linarith)) hA₀ hLx_ge
  refine ⟨dI, dC, hdI_le, hdC_le, hcomp.congr_deriv ?_⟩
  simpa [L_xm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using hsplit

end Papers.arxiv_2501_07379
