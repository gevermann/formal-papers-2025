module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJump
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic Optimization, Distributed Gradient Descent Flow, and Error Dynamics

This module formalizes the unconstrained quadratic optimization problem, the nominal continuous-time
gradient descent flow, the Poisson jump-driven distributed gradient descent stochastic differential
equation, the shifted error dynamics relative to the global minimizer, and the linear coordinate
equivalence to Lyapunov coordinates from Section III.B and Step 1 of `thm:pes-ms` in Weber,
Strachan, and Ebenbauer (`arXiv:2511.06379v1`).

## Main declarations

- `Papers.arxiv_2511_06379.quadraticObjective`, `quadraticMinimizer`,
  `mulVec_quadraticMinimizer_add_eq_zero`, `quadraticObjective_sub_minimizer`,
  `isMinOn_quadraticObjective_quadraticMinimizer`, and `eq_quadraticMinimizer_of_isMinOn`:
  unconstrained quadratic program (`def:quadratic-optimization-problem`) and uniqueness of
  $y^* = -Q^{-1} q$.
- `Papers.arxiv_2511_06379.nominalGDDrift`, `nominalGDFlow`, `hasDerivAt_nominalGDFlow`, and
  `norm_sq_nominalGDFlow_sub_minimizer_le`: nominal gradient descent ODE flow
  (`def:nominal-gradient-descent-flow`) and exponential squared-error convergence at rate
  $2 \lambda_{\min}(Q)$.
- `Papers.arxiv_2511_06379.AgentCoord`, `CommEdge`, `CopyCoord`, `DistGDState`, `primalPart`,
  `copyPart`, `mkDistGDState`, `QBlock`, `qBlock`, `distGDDrift`, `distGDJump`, and
  `distGDEquilibrium`: state decomposition and Poisson-jump distributed gradient descent dynamics
  (`def:distributed-gd-flow`).
- `Papers.arxiv_2511_06379.distGDErrorDrift`, `distGDErrorJump`,
  `distGDDrift_add_equilibrium`, and `distGDJump_add_equilibrium`: shifted error dynamics around
  $(x^*, z^*)$ (`lemma:distributed-error-dynamics`).
- `Papers.arxiv_2511_06379.errorToLyapunovEquiv`, `lyapunovDrift`, `lyapunovJump`,
  `lyapunovDrift_apply_errorToLyapunovEquiv`, `lyapunovJump_apply_errorToLyapunovEquiv`,
  `continuous_lyapunovDrift`, `lipschitz_lyapunovDrift`, `norm_lyapunovDrift_zero_le`,
  `norm_sq_errorToLyapunovEquiv_le`, and `norm_sq_symm_errorToLyapunovEquiv_le`: linear change of
  variables $(\tilde{x}, \tilde{z}) \mapsto (\tilde{x}, e)$ with $e_{(j,i)} = \tilde{x}_j -
  \tilde{z}_{(j,i)}$, transformed vector fields, global Lipschitz/boundedness estimates, and
  two-sided norm equivalence (`thm:pes-ms`, Step 1).

## Source correspondence

`src/03-main-results.tex` (Section III.B),
`src/statements/def.quadratic-optimization.tex`,
`src/statements/def.gradient-descent-flow.tex`,
`src/statements/def.distributed-gd-flow.tex`,
`src/statements/lemma.error-dynamics.tex`, and
`src/statements/thm.pes-ms.proof.tex` (`arXiv:2511.06379v1`):
- `def:quadratic-optimization-problem` (`eqn:quadratic-problem`): `quadraticObjective`,
  `quadraticMinimizer`, `mulVec_quadraticMinimizer_add_eq_zero`,
  `quadraticObjective_sub_minimizer`, `isMinOn_quadraticObjective_quadraticMinimizer`,
  `eq_quadraticMinimizer_of_isMinOn`.
- `def:nominal-gradient-descent-flow` (`eqn:nominal-gd`): `nominalGDDrift`, `nominalGDFlow`,
  `hasDerivAt_nominalGDFlow`, `norm_sq_nominalGDFlow_sub_minimizer_le`.
- `def:distributed-gd-flow` (`eqn:def-distributed-gd-distributed-dynamics`): `AgentCoord`,
  `CommEdge`, `CopyCoord`, `DistGDState`, `primalPart`, `copyPart`, `mkDistGDState`, `QBlock`,
  `qBlock`, `distGDDrift`, `distGDJump`, `distGDEquilibrium`.
- `lemma:distributed-error-dynamics` (`eqn:lem:distributed-error-dynamics:errors`):
  `distGDErrorDrift`, `distGDErrorJump`, `distGDDrift_add_equilibrium`,
  `distGDJump_add_equilibrium`.
- `thm:pes-ms` Step 1 (`eqn:proof-V-candidate`): `errorToLyapunovEquiv`, `lyapunovDrift`,
  `lyapunovJump`, `lyapunovDrift_apply_errorToLyapunovEquiv`,
  `lyapunovJump_apply_errorToLyapunovEquiv`, `continuous_lyapunovDrift`, `lipschitz_lyapunovDrift`,
  `norm_lyapunovDrift_zero_le`, `norm_sq_errorToLyapunovEquiv_le`,
  `norm_sq_symm_errorToLyapunovEquiv_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2511_06379

/-! ### Unconstrained Quadratic Optimization Problem -/

section QuadraticOptimization

/-- Unconstrained quadratic objective function $J(y) := \tfrac{1}{2} y^\top Q y + q^\top y$
(`def:quadratic-optimization-problem`, `eqn:quadratic-problem`). -/
def quadraticObjective {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ) (y : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (q ⬝ᵥ y)

theorem quadraticObjective_def {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ)
    (y : m → ℝ) :
    quadraticObjective Q q y = (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (q ⬝ᵥ y) := by
  unfold quadraticObjective; rfl

@[simp] theorem quadraticObjective_apply {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ)
    (y : m → ℝ) :
    quadraticObjective Q q y = (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (q ⬝ᵥ y) :=
  quadraticObjective_def Q q y

/-- Unique global minimizer $y^* := -Q^{-1} q$ of `quadraticObjective Q q` for positive-definite
$Q$ (`def:quadratic-optimization-problem`). -/
def quadraticMinimizer {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) (q : m → ℝ) :
    m → ℝ :=
  -(Q⁻¹ *ᵥ q)

theorem quadraticMinimizer_def {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ)
    (q : m → ℝ) :
    quadraticMinimizer Q q = -(Q⁻¹ *ᵥ q) := by
  unfold quadraticMinimizer; rfl

/-- First-order optimality stationarity condition $Q y^* + q = 0$ for
`y* = quadraticMinimizer Q q` when $Q$ is positive definite. -/
theorem mulVec_quadraticMinimizer_add_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q.PosDef) (q : m → ℝ) :
    Q *ᵥ quadraticMinimizer Q q + q = 0 := by
  let _ := hQ.isUnit.invertible
  calc Q *ᵥ quadraticMinimizer Q q + q
      = Q *ᵥ (-(Q⁻¹ *ᵥ q)) + q := by rw [quadraticMinimizer_def]
    _ = -(Q *ᵥ (Q⁻¹ *ᵥ q)) + q := by rw [Matrix.mulVec_neg]
    _ = -((Q * Q⁻¹) *ᵥ q) + q := by rw [Matrix.mulVec_mulVec]
    _ = -((1 : Matrix m m ℝ) *ᵥ q) + q := by rw [Matrix.mul_inv_of_invertible]
    _ = -q + q := by rw [Matrix.one_mulVec]
    _ = 0 := neg_add_cancel q

/-- Exact quadratic excess identity
$J(y) - J(y^*) = \tfrac{1}{2} (y - y^*)^\top Q (y - y^*)$ around `y* = quadraticMinimizer Q q`. -/
theorem quadraticObjective_sub_minimizer {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q.PosDef) (q y : m → ℝ) :
    quadraticObjective Q q y - quadraticObjective Q q (quadraticMinimizer Q q) =
      (1 / 2 : ℝ) * ((y - quadraticMinimizer Q q) ⬝ᵥ (Q *ᵥ (y - quadraticMinimizer Q q))) := by
  set yStar : m → ℝ := quadraticMinimizer Q q
  have hq : q = -(Q *ᵥ yStar) :=
    eq_neg_of_add_eq_zero_right (mulVec_quadraticMinimizer_add_eq_zero hQ q)
  have hQT : Qᵀ = Q := hQ.isHermitian.eq
  have hsym (u v : m → ℝ) : u ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ v) ⬝ᵥ u := dotProduct_comm u (Q *ᵥ v)
  have hsym' (u v : m → ℝ) : u ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ u) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT]
  simp only [quadraticObjective_apply]
  calc (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (q ⬝ᵥ y) -
        ((1 / 2 : ℝ) * (yStar ⬝ᵥ (Q *ᵥ yStar)) + (q ⬝ᵥ yStar))
      = (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) - (Q *ᵥ yStar) ⬝ᵥ y -
          (1 / 2 : ℝ) * (yStar ⬝ᵥ (Q *ᵥ yStar)) + (Q *ᵥ yStar) ⬝ᵥ yStar := by
          rw [hq, neg_dotProduct, neg_dotProduct]; ring
    _ = (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y) - y ⬝ᵥ (Q *ᵥ yStar) -
          yStar ⬝ᵥ (Q *ᵥ y) + yStar ⬝ᵥ (Q *ᵥ yStar)) := by
          rw [hsym y yStar, hsym' yStar y, hsym yStar yStar]; ring
    _ = (1 / 2 : ℝ) * ((y - yStar) ⬝ᵥ (Q *ᵥ y - Q *ᵥ yStar)) := by
          simp only [sub_dotProduct, dotProduct_sub]; ring
    _ = (1 / 2 : ℝ) * ((y - yStar) ⬝ᵥ (Q *ᵥ (y - yStar))) := by
          rw [Matrix.mulVec_sub]

/-- Global optimality of `quadraticMinimizer Q q` for `quadraticObjective Q q`
(`def:quadratic-optimization-problem`). -/
theorem isMinOn_quadraticObjective_quadraticMinimizer {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q.PosDef) (q : m → ℝ) :
    IsMinOn (quadraticObjective Q q) Set.univ (quadraticMinimizer Q q) := by
  rw [isMinOn_univ_iff]
  intro y
  have hdiff := quadraticObjective_sub_minimizer hQ q y
  have hnonneg : 0 ≤ (y - quadraticMinimizer Q q) ⬝ᵥ (Q *ᵥ (y - quadraticMinimizer Q q)) :=
    hQ.posSemidef.dotProduct_mulVec_nonneg (y - quadraticMinimizer Q q)
  linarith

/-- Uniqueness of the unconstrained global minimizer `quadraticMinimizer Q q`
(`def:quadratic-optimization-problem`). -/
theorem eq_quadraticMinimizer_of_isMinOn {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q.PosDef) (q y : m → ℝ)
    (hy : IsMinOn (quadraticObjective Q q) Set.univ y) :
    y = quadraticMinimizer Q q := by
  by_contra hne
  have hle : quadraticObjective Q q y ≤ quadraticObjective Q q (quadraticMinimizer Q q) :=
    hy (Set.mem_univ (quadraticMinimizer Q q))
  have hdiff := quadraticObjective_sub_minimizer hQ q y
  have hpos : 0 < (y - quadraticMinimizer Q q) ⬝ᵥ (Q *ᵥ (y - quadraticMinimizer Q q)) :=
    hQ.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

end QuadraticOptimization

/-! ### Nominal Gradient Descent Flow -/

section NominalGradientDescent

/-- Drift vector field $f_{\mathrm{nom}}(t, y) := -(Q y + q)$ of the nominal gradient descent
flow (`def:nominal-gradient-descent-flow`, `eqn:nominal-gd`). -/
def nominalGDDrift {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ) (_t : ℝ)
    (y : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (-(Q *ᵥ y.ofLp + q))

theorem nominalGDDrift_def {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ m) :
    nominalGDDrift Q q t y = WithLp.toLp 2 (-(Q *ᵥ y.ofLp + q)) := by
  unfold nominalGDDrift; rfl

@[simp] theorem nominalGDDrift_apply {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ m) (k : m) :
    (nominalGDDrift Q q t y).ofLp k = -(Q *ᵥ y.ofLp + q) k := by
  unfold nominalGDDrift; rfl

/-- Joint continuity of `nominalGDDrift Q q` in `(t, y)`. -/
theorem continuous_nominalGDDrift {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ) :
    Continuous (Function.uncurry (nominalGDDrift Q q)) := by
  classical
  let T : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m := Q.toEuclideanLin.toContinuousLinearMap
  have hT (y : EuclideanSpace ℝ m) (k : m) : (T y).ofLp k = (Q *ᵥ y.ofLp) k := rfl
  have heq : Function.uncurry (nominalGDDrift Q q) =
      fun p : ℝ × EuclideanSpace ℝ m ↦ -T p.2 - WithLp.toLp 2 q := by
    ext ⟨t, y⟩ k
    simp only [Function.uncurry_apply_pair, nominalGDDrift_apply, Pi.add_apply,
      PiLp.sub_apply, PiLp.neg_apply, hT]
    ring
  rw [heq]
  exact ((T.continuous.comp continuous_snd).neg).sub continuous_const

/-- Uniform spatial Lipschitz bound for `nominalGDDrift Q q`. -/
theorem lipschitz_nominalGDDrift {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ) :
    ∃ L : ℝ≥0, ∀ t y z, ‖nominalGDDrift Q q t y - nominalGDDrift Q q t z‖ ≤ L * ‖y - z‖ := by
  classical
  let T : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m := Q.toEuclideanLin.toContinuousLinearMap
  have hT (y : EuclideanSpace ℝ m) (k : m) : (T y).ofLp k = (Q *ᵥ y.ofLp) k := rfl
  refine ⟨‖T‖₊, fun t y z ↦ ?_⟩
  have hsub : nominalGDDrift Q q t y - nominalGDDrift Q q t z = -(T (y - z)) := by
    ext k
    have hmul : (Q *ᵥ (y - z).ofLp) k = (Q *ᵥ y.ofLp) k - (Q *ᵥ z.ofLp) k := by
      have : (y - z).ofLp = y.ofLp - z.ofLp := rfl
      rw [this, Matrix.mulVec_sub, Pi.sub_apply]
    simp only [PiLp.sub_apply, PiLp.neg_apply, nominalGDDrift_apply, Pi.add_apply, hT, hmul]
    ring
  rw [hsub, norm_neg]
  exact T.le_opNorm (y - z)

/-- Uniform baseline bound on `‖nominalGDDrift Q q t 0‖`. -/
theorem norm_nominalGDDrift_zero {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ) :
    ∃ B : ℝ≥0, ∀ t, ‖nominalGDDrift Q q t 0‖ ≤ B := by
  refine ⟨‖(WithLp.toLp 2 (-q) : EuclideanSpace ℝ m)‖₊, fun t ↦ ?_⟩
  have h0 : nominalGDDrift Q q t 0 = WithLp.toLp 2 (-q) := by
    ext k
    simp [nominalGDDrift_def]
  rw [h0, coe_nnNorm]

/-- Global nominal gradient descent trajectory $y(t)$ with $y(0) = y_0$ solving
$\dot{y}(t) = -(Q y(t) + q)$ (`def:nominal-gradient-descent-flow`, `eqn:nominal-gd`). -/
def nominalGDFlow {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ)
    (y₀ : EuclideanSpace ℝ m) (t : ℝ) : EuclideanSpace ℝ m :=
  ProbabilityTheory.timeDepODEFlow (nominalGDDrift Q q) 0 y₀ t

theorem nominalGDFlow_def {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ)
    (y₀ : EuclideanSpace ℝ m) (t : ℝ) :
    nominalGDFlow Q q y₀ t = ProbabilityTheory.timeDepODEFlow (nominalGDDrift Q q) 0 y₀ t := by
  unfold nominalGDFlow; rfl

@[simp] theorem nominalGDFlow_zero {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ)
    (y₀ : EuclideanSpace ℝ m) :
    nominalGDFlow Q q y₀ 0 = y₀ := by
  rw [nominalGDFlow_def, ProbabilityTheory.timeDepODEFlow_self]

/-- Exact differentiability of `nominalGDFlow Q q y₀` everywhere on $\mathbb{R}$, solving
$\dot{y}(t) = -(Q y(t) + q)$ (`def:nominal-gradient-descent-flow`, `eqn:nominal-gd`). -/
theorem hasDerivAt_nominalGDFlow {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (q : m → ℝ)
    (y₀ : EuclideanSpace ℝ m) (t : ℝ) :
    HasDerivAt (nominalGDFlow Q q y₀) (nominalGDDrift Q q t (nominalGDFlow Q q y₀ t)) t := by
  obtain ⟨L, hL⟩ := lipschitz_nominalGDDrift Q q
  obtain ⟨B, hB⟩ := norm_nominalGDDrift_zero Q q
  exact ProbabilityTheory.hasDerivAt_timeDepODEFlow
    (continuous_nominalGDDrift Q q) hL hB 0 y₀ t

/-- Exponential convergence of `nominalGDFlow Q q y₀` to `y* = quadraticMinimizer Q q` in
squared Euclidean norm at rate $2 \lambda_{\min}(Q)$ for all $t \ge 0$. -/
theorem norm_sq_nominalGDFlow_sub_minimizer_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {Q : Matrix m m ℝ} (hQ : Q.PosDef) (q : m → ℝ)
    (y₀ : EuclideanSpace ℝ m) {t : ℝ} (ht : 0 ≤ t) :
    ‖nominalGDFlow Q q y₀ t - WithLp.toLp 2 (quadraticMinimizer Q q)‖ ^ 2 ≤
      ‖y₀ - WithLp.toLp 2 (quadraticMinimizer Q q)‖ ^ 2 *
        Real.exp (-2 * hQ.isHermitian.minEigenvalue * t) := by
  set yStar : EuclideanSpace ℝ m := WithLp.toLp 2 (quadraticMinimizer Q q)
  set μ : ℝ := hQ.isHermitian.minEigenvalue
  let e : ℝ → EuclideanSpace ℝ m := fun s ↦ nominalGDFlow Q q y₀ s - yStar
  have hstat : Q *ᵥ quadraticMinimizer Q q + q = 0 := mulVec_quadraticMinimizer_add_eq_zero hQ q
  have hlin (x : EuclideanSpace ℝ m) (k : m) : (Q.toEuclideanLin x).ofLp k = (Q *ᵥ x.ofLp) k := rfl
  have he_deriv : ∀ s : ℝ, HasDerivAt e (-Q.toEuclideanLin (e s)) s := by
    intro s
    have hd := (hasDerivAt_nominalGDFlow Q q y₀ s).sub_const yStar
    have hdrift : nominalGDDrift Q q s (nominalGDFlow Q q y₀ s) = -Q.toEuclideanLin (e s) := by
      ext k
      have hk := congrFun hstat k
      simp only [Pi.add_apply, Pi.zero_apply] at hk
      have hsub : (e s).ofLp = (nominalGDFlow Q q y₀ s).ofLp - quadraticMinimizer Q q := rfl
      simp only [nominalGDDrift_apply, Pi.add_apply, PiLp.neg_apply, hlin, hsub,
        Matrix.mulVec_sub, Pi.sub_apply]
      linarith
    rwa [hdrift] at hd
  let φ : ℝ → ℝ := fun s ↦ ‖e s‖ ^ 2 * Real.exp (2 * μ * s)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
      ((2 * ⟪e s, -Q.toEuclideanLin (e s)⟫_ℝ + 2 * μ * ‖e s‖ ^ 2) * Real.exp (2 * μ * s)) s := by
    intro s
    have h1 := (he_deriv s).norm_sq
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * μ * u)) (Real.exp (2 * μ * s) * (2 * μ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * μ)).exp
    convert h1.mul h2 using 1
    ring
  have hφ_nonpos : ∀ s : ℝ,
      (2 * ⟪e s, -Q.toEuclideanLin (e s)⟫_ℝ + 2 * μ * ‖e s‖ ^ 2) * Real.exp (2 * μ * s) ≤ 0 := by
    intro s
    have hmin : μ * ‖e s‖ ^ 2 ≤ ⟪e s, Q.toEuclideanLin (e s)⟫_ℝ := by
      simpa [μ] using hQ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (e s)
    have hlin : 2 * ⟪e s, -Q.toEuclideanLin (e s)⟫_ℝ + 2 * μ * ‖e s‖ ^ 2 ≤ 0 := by
      rw [inner_neg_right]
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hlin (Real.exp_pos _).le
  have hanti : Antitone φ :=
    antitone_of_deriv_nonpos (fun s ↦ (hφ_deriv s).differentiableAt)
      (fun s ↦ by rw [(hφ_deriv s).deriv]; exact hφ_nonpos s)
  have hle : φ t ≤ φ 0 := hanti ht
  dsimp [φ, e] at hle
  rw [nominalGDFlow_zero, mul_zero, Real.exp_zero, mul_one] at hle
  calc ‖nominalGDFlow Q q y₀ t - yStar‖ ^ 2
      = (‖nominalGDFlow Q q y₀ t - yStar‖ ^ 2 * Real.exp (2 * μ * t)) * Real.exp (-2 * μ * t) := by
          rw [mul_assoc, ← Real.exp_add]
          have harg : 2 * μ * t + -2 * μ * t = 0 := by ring
          rw [harg, Real.exp_zero, mul_one]
    _ ≤ ‖y₀ - yStar‖ ^ 2 * Real.exp (-2 * μ * t) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

end NominalGradientDescent

/-! ### Distributed Gradient Descent State Space and Poisson-Jump Dynamics -/

section DistributedGD

/-- Local primal coordinate index $(i, k)$ with agent $i \in \iota$ and local component
$k \in \{0, \dots, d_i - 1\}$. -/
abbrev AgentCoord (ι : Type*) (d : ι → ℕ) := (i : ι) × Fin (d i)

/-- Directed communication link $e = (j, i)$ from sender $j = e.1.1$ to receiver $i = e.1.2$
with $j \ne i$. -/
abbrev CommEdge (ι : Type*) := {e : ι × ι // e.1 ≠ e.2}

/-- Local channel-copy coordinate index $(e, k)$ for link $e = (j, i)$ carrying a copy of
sender $j$'s state in $\mathbb{R}^{d_j}$. -/
abbrev CopyCoord (ι : Type*) (d : ι → ℕ) := (e : CommEdge ι) × Fin (d e.1.1)

/-- Joint Euclidean state space $\mathbb{R}^{\sum_i d_i} \oplus \mathbb{R}^{\sum_{j \ne i} d_j}$
of primal agent states $x$ and channel copy states $z$ (`def:distributed-gd-flow`). -/
abbrev DistGDState (ι : Type*) (d : ι → ℕ) :=
  EuclideanSpace ℝ (AgentCoord ι d ⊕ CopyCoord ι d)

/-- Primal sub-vector $x_i \in \mathbb{R}^{d_i}$ of agent $i$ from a joint state $s = (x, z)$. -/
def primalPart {ι : Type*} {d : ι → ℕ} (s : DistGDState ι d) (i : ι) : Fin (d i) → ℝ :=
  fun k ↦ s.ofLp (Sum.inl ⟨i, k⟩)

/-- Channel copy sub-vector $z_{(j, i)} \in \mathbb{R}^{d_j}$ on directed link $e = (j, i)$ from a
joint state $s = (x, z)$. -/
def copyPart {ι : Type*} {d : ι → ℕ} (s : DistGDState ι d) (e : CommEdge ι) :
    Fin (d e.1.1) → ℝ :=
  fun k ↦ s.ofLp (Sum.inr ⟨e, k⟩)

/-- Constructor assembling a joint `DistGDState ι d` from primal sub-vectors $(x_i)_{i \in \iota}$
and channel copy sub-vectors $(z_e)_{e \in \mathrm{CommEdge}\,\iota}$. -/
def mkDistGDState {ι : Type*} {d : ι → ℕ} (x : (i : ι) → Fin (d i) → ℝ)
    (z : (e : CommEdge ι) → Fin (d e.1.1) → ℝ) : DistGDState ι d :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ x p.1 p.2) (fun c ↦ z c.1 c.2))

@[simp] theorem primalPart_apply {ι : Type*} {d : ι → ℕ} (s : DistGDState ι d) (i : ι)
    (k : Fin (d i)) :
    primalPart s i k = s.ofLp (Sum.inl ⟨i, k⟩) := by unfold primalPart; rfl

@[simp] theorem copyPart_apply {ι : Type*} {d : ι → ℕ} (s : DistGDState ι d) (e : CommEdge ι)
    (k : Fin (d e.1.1)) :
    copyPart s e k = s.ofLp (Sum.inr ⟨e, k⟩) := by unfold copyPart; rfl

@[simp] theorem primalPart_mkDistGDState {ι : Type*} {d : ι → ℕ}
    (x : (i : ι) → Fin (d i) → ℝ) (z : (e : CommEdge ι) → Fin (d e.1.1) → ℝ) (i : ι) :
    primalPart (mkDistGDState x z) i = x i := by unfold primalPart mkDistGDState; rfl

@[simp] theorem copyPart_mkDistGDState {ι : Type*} {d : ι → ℕ}
    (x : (i : ι) → Fin (d i) → ℝ) (z : (e : CommEdge ι) → Fin (d e.1.1) → ℝ) (e : CommEdge ι) :
    copyPart (mkDistGDState x z) e = z e := by unfold copyPart mkDistGDState; rfl

@[simp] theorem mkDistGDState_primalPart_copyPart {ι : Type*} {d : ι → ℕ}
    (s : DistGDState ι d) :
    mkDistGDState (primalPart s) (copyPart s) = s := by
  ext (⟨i, k⟩ | ⟨e, k⟩) <;> rfl

/-- Extensionality for `DistGDState ι d` in terms of `primalPart` and `copyPart`. -/
theorem distGDState_ext {ι : Type*} {d : ι → ℕ} {s₁ s₂ : DistGDState ι d}
    (hx : ∀ i, primalPart s₁ i = primalPart s₂ i)
    (hz : ∀ e, copyPart s₁ e = copyPart s₂ e) :
    s₁ = s₂ := by
  ext (⟨i, k⟩ | ⟨e, k⟩)
  · exact congrFun (hx i) k
  · exact congrFun (hz e) k

@[simp] theorem primalPart_zero {ι : Type*} {d : ι → ℕ} (i : ι) :
    primalPart (0 : DistGDState ι d) i = 0 := by unfold primalPart; rfl

@[simp] theorem copyPart_zero {ι : Type*} {d : ι → ℕ} (e : CommEdge ι) :
    copyPart (0 : DistGDState ι d) e = 0 := by unfold copyPart; rfl

@[simp] theorem primalPart_add {ι : Type*} {d : ι → ℕ} (s₁ s₂ : DistGDState ι d) (i : ι) :
    primalPart (s₁ + s₂) i = primalPart s₁ i + primalPart s₂ i := by unfold primalPart; rfl

@[simp] theorem copyPart_add {ι : Type*} {d : ι → ℕ} (s₁ s₂ : DistGDState ι d)
    (e : CommEdge ι) :
    copyPart (s₁ + s₂) e = copyPart s₁ e + copyPart s₂ e := by unfold copyPart; rfl

@[simp] theorem primalPart_sub {ι : Type*} {d : ι → ℕ} (s₁ s₂ : DistGDState ι d) (i : ι) :
    primalPart (s₁ - s₂) i = primalPart s₁ i - primalPart s₂ i := by unfold primalPart; rfl

@[simp] theorem copyPart_sub {ι : Type*} {d : ι → ℕ} (s₁ s₂ : DistGDState ι d)
    (e : CommEdge ι) :
    copyPart (s₁ - s₂) e = copyPart s₁ e - copyPart s₂ e := by unfold copyPart; rfl

@[simp] theorem primalPart_neg {ι : Type*} {d : ι → ℕ} (s : DistGDState ι d) (i : ι) :
    primalPart (-s) i = -primalPart s i := by unfold primalPart; rfl

@[simp] theorem copyPart_neg {ι : Type*} {d : ι → ℕ} (s : DistGDState ι d) (e : CommEdge ι) :
    copyPart (-s) e = -copyPart s e := by unfold copyPart; rfl

@[simp] theorem primalPart_smul {ι : Type*} {d : ι → ℕ} (r : ℝ) (s : DistGDState ι d) (i : ι) :
    primalPart (r • s) i = r • primalPart s i := by unfold primalPart; rfl

@[simp] theorem copyPart_smul {ι : Type*} {d : ι → ℕ} (r : ℝ) (s : DistGDState ι d)
    (e : CommEdge ι) :
    copyPart (r • s) e = r • copyPart s e := by unfold copyPart; rfl

/-- Decomposition of the squared Euclidean norm `‖s‖ ^ 2` into primal and copy blocks. -/
theorem norm_sq_distGDState {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (s : DistGDState ι d) :
    ‖s‖ ^ 2 = (∑ i : ι, ∑ k : Fin (d i), (primalPart s i k) ^ 2) +
      (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (copyPart s e k) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Finset.sum_sigma', Finset.sum_sigma']
  simp [Real.norm_eq_abs, sq]

/-- $(i, j)$ matrix block $Q_{ij} \in \mathbb{R}^{d_i \times d_j}$ of $Q$
(`def:distributed-gd-flow`). -/
def QBlock {ι : Type*} {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (i j : ι) : Matrix (Fin (d i)) (Fin (d j)) ℝ :=
  Matrix.of fun k l ↦ Q ⟨i, k⟩ ⟨j, l⟩

@[simp] theorem QBlock_apply {ι : Type*} {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (i j : ι) (k : Fin (d i)) (l : Fin (d j)) :
    QBlock Q i j k l = Q ⟨i, k⟩ ⟨j, l⟩ := by unfold QBlock; rfl

/-- $i$-th sub-vector $q_i \in \mathbb{R}^{d_i}$ of $q$ (`def:distributed-gd-flow`). -/
def qBlock {ι : Type*} {d : ι → ℕ} (q : AgentCoord ι d → ℝ) (i : ι) : Fin (d i) → ℝ :=
  fun k ↦ q ⟨i, k⟩

@[simp] theorem qBlock_apply {ι : Type*} {d : ι → ℕ} (q : AgentCoord ι d → ℝ) (i : ι)
    (k : Fin (d i)) :
    qBlock q i k = q ⟨i, k⟩ := by unfold qBlock; rfl

/-- Block-matrix-vector product identity $(Q v)_i = \sum_{j \in \iota} Q_{ij} v_j$. -/
theorem qBlock_mulVec_eq_sum {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (v : AgentCoord ι d → ℝ) (i : ι) :
    qBlock (Q *ᵥ v) i = ∑ j : ι, QBlock Q i j *ᵥ qBlock v j := by
  ext k
  simp [qBlock, Matrix.mulVec, dotProduct, Finset.sum_sigma', Finset.sum_apply]

/-- Splitting $\sum_{j \in \iota} Q_{ij} v_j$ into the diagonal block $Q_{ii} v_i$ plus the
off-diagonal sum over $j \ne i$. -/
theorem sum_QBlock_mulVec_eq_diag_add_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (v : (i : ι) → Fin (d i) → ℝ)
    (i : ι) :
    (∑ j : ι, QBlock Q i j *ᵥ v j) =
      QBlock Q i i *ᵥ v i + ∑ j : ι, if j = i then 0 else QBlock Q i j *ᵥ v j := by
  calc (∑ j : ι, QBlock Q i j *ᵥ v j)
      = QBlock Q i i *ᵥ v i + ∑ j ∈ Finset.univ.erase i, QBlock Q i j *ᵥ v j :=
          (Finset.add_sum_erase Finset.univ (fun j ↦ QBlock Q i j *ᵥ v j) (Finset.mem_univ i)).symm
    _ = QBlock Q i i *ᵥ v i + ∑ j : ι, if j = i then 0 else QBlock Q i j *ᵥ v j := by
          simp [Finset.sum_ite, Finset.filter_ne']

/-- Drift vector field of the distributed gradient descent Poisson-jump SDE
(`def:distributed-gd-flow`, `eqn:def-distributed-gd-distributed-dynamics`). -/
def distGDDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) : DistGDState ι d :=
  mkDistGDState
    (fun i ↦ -(QBlock Q i i *ᵥ primalPart s i +
      (∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩) +
      qBlock q i))
    (fun e ↦ a e t • copyPart s e)

@[simp] theorem primalPart_distGDDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) (i : ι) :
    primalPart (distGDDrift Q q a t s) i =
      -(QBlock Q i i *ᵥ primalPart s i +
        (∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩) +
        qBlock q i) := by unfold distGDDrift primalPart mkDistGDState; rfl

@[simp] theorem copyPart_distGDDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) (e : CommEdge ι) :
    copyPart (distGDDrift Q q a t s) e = a e t • copyPart s e := by
  unfold distGDDrift copyPart mkDistGDState; rfl

/-- Jump vector field $g_e(t, s)$ on directed communication link $e = (j, i)$ resetting
$z_{(j, i)} \mapsto x_j$ (`def:distributed-gd-flow`, `eqn:def-distributed-gd-copy-dynamics`). -/
def distGDJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (_t : ℝ) (s : DistGDState ι d) : DistGDState ι d :=
  mkDistGDState
    (fun _ ↦ 0)
    (fun e' ↦ if h : e' = e then h ▸ (primalPart s e.1.1 - copyPart s e) else 0)

@[simp] theorem primalPart_distGDJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (s : DistGDState ι d) (i : ι) :
    primalPart (distGDJump e t s) i = 0 := by unfold distGDJump primalPart mkDistGDState; rfl

@[simp] theorem copyPart_distGDJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (s : DistGDState ι d) (e' : CommEdge ι) :
    copyPart (distGDJump e t s) e' =
      if h : e' = e then h ▸ (primalPart s e.1.1 - copyPart s e) else 0 := by
  unfold distGDJump copyPart mkDistGDState; rfl

/-- Reference equilibrium state $(x^*, z^*)$ with $x^*_i = y^*_i$ and $z^*_{(j, i)} = y^*_j$
where $y^* = -Q^{-1} q$ (`lemma:distributed-error-dynamics`). -/
def distGDEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ) :
    DistGDState ι d :=
  mkDistGDState
    (fun i ↦ qBlock (quadraticMinimizer Q q) i)
    (fun e ↦ qBlock (quadraticMinimizer Q q) e.1.1)

@[simp] theorem primalPart_distGDEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (i : ι) :
    primalPart (distGDEquilibrium Q q) i = qBlock (quadraticMinimizer Q q) i := by
  unfold distGDEquilibrium primalPart mkDistGDState; rfl

@[simp] theorem copyPart_distGDEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (e : CommEdge ι) :
    copyPart (distGDEquilibrium Q q) e = qBlock (quadraticMinimizer Q q) e.1.1 := by
  unfold distGDEquilibrium copyPart mkDistGDState; rfl

end DistributedGD

/-! ### Shifted Error Dynamics and Lyapunov Coordinate Equivalence -/

section ErrorAndLyapunovDynamics

/-- Shifted error drift vector field around $(x^*, z^*)$
(`lemma:distributed-error-dynamics`, `eqn:lem:distributed-error-dynamics:errors`). -/
def distGDErrorDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (sErr : DistGDState ι d) : DistGDState ι d :=
  mkDistGDState
    (fun i ↦ -(QBlock Q i i *ᵥ primalPart sErr i +
      ∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart sErr ⟨(j, i), hj⟩))
    (fun e ↦ a e t • copyPart sErr e + a e t • qBlock (quadraticMinimizer Q q) e.1.1)

@[simp] theorem primalPart_distGDErrorDrift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (sErr : DistGDState ι d) (i : ι) :
    primalPart (distGDErrorDrift Q q a t sErr) i =
      -(QBlock Q i i *ᵥ primalPart sErr i +
        ∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart sErr ⟨(j, i), hj⟩) := by
  unfold distGDErrorDrift primalPart mkDistGDState; rfl

@[simp] theorem copyPart_distGDErrorDrift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (sErr : DistGDState ι d) (e : CommEdge ι) :
    copyPart (distGDErrorDrift Q q a t sErr) e =
      a e t • copyPart sErr e + a e t • qBlock (quadraticMinimizer Q q) e.1.1 := by
  unfold distGDErrorDrift copyPart mkDistGDState; rfl

/-- Shifted error jump vector field on link $e = (j, i)$
(`lemma:distributed-error-dynamics`, `eqn:lem:distributed-error-dynamics:copy-error`). -/
def distGDErrorJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (_t : ℝ) (sErr : DistGDState ι d) : DistGDState ι d :=
  mkDistGDState
    (fun _ ↦ 0)
    (fun e' ↦ if h : e' = e then h ▸ (primalPart sErr e.1.1 - copyPart sErr e) else 0)

@[simp] theorem primalPart_distGDErrorJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (sErr : DistGDState ι d) (i : ι) :
    primalPart (distGDErrorJump e t sErr) i = 0 := by
  unfold distGDErrorJump primalPart mkDistGDState; rfl

@[simp] theorem copyPart_distGDErrorJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (sErr : DistGDState ι d) (e' : CommEdge ι) :
    copyPart (distGDErrorJump e t sErr) e' =
      if h : e' = e then h ▸ (primalPart sErr e.1.1 - copyPart sErr e) else 0 := by
  unfold distGDErrorJump copyPart mkDistGDState; rfl

/-- Drift shift identity (`lemma:distributed-error-dynamics`): evaluating `distGDDrift` at
$s = \tilde{s} + (x^*, z^*)$ yields `distGDErrorDrift`. -/
theorem distGDDrift_add_equilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef)
    (q : AgentCoord ι d → ℝ) (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (sErr : DistGDState ι d) :
    distGDDrift Q q a t (sErr + distGDEquilibrium Q q) = distGDErrorDrift Q q a t sErr := by
  set yStar := quadraticMinimizer Q q
  have hstat : Q *ᵥ yStar + q = 0 := mulVec_quadraticMinimizer_add_eq_zero hQ q
  refine distGDState_ext (fun i ↦ ?_) (fun e ↦ ?_)
  · simp only [primalPart_distGDDrift, primalPart_add, primalPart_distGDEquilibrium,
      copyPart_add, copyPart_distGDEquilibrium, primalPart_distGDErrorDrift]
    have hsplit : (∑ j : ι, if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ (copyPart sErr ⟨(j, i), hj⟩ + qBlock yStar j)) =
        (∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart sErr ⟨(j, i), hj⟩) +
        (∑ j : ι, if j = i then 0 else QBlock Q i j *ᵥ qBlock yStar j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · simp
      · exact Matrix.mulVec_add _ _ _
    have hsum_eq : QBlock Q i i *ᵥ qBlock yStar i +
        (∑ j : ι, if j = i then 0 else QBlock Q i j *ᵥ qBlock yStar j) + qBlock q i = 0 := by
      rw [← sum_QBlock_mulVec_eq_diag_add_offDiag, ← qBlock_mulVec_eq_sum]
      ext k
      have hk := congrFun hstat ⟨i, k⟩
      simpa [qBlock] using hk
    rw [Matrix.mulVec_add, hsplit]
    ext k
    have hk := congrFun hsum_eq k
    simp only [Pi.add_apply, Pi.zero_apply] at hk
    simp only [Pi.neg_apply, Pi.add_apply]
    linarith
  · simp only [copyPart_distGDDrift, copyPart_add, copyPart_distGDEquilibrium,
      copyPart_distGDErrorDrift, smul_add]

/-- Jump shift identity (`lemma:distributed-error-dynamics`): evaluating `distGDJump` at
$s = \tilde{s} + (x^*, z^*)$ yields `distGDErrorJump`. -/
theorem distGDJump_add_equilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (e : CommEdge ι) (t : ℝ) (sErr : DistGDState ι d) :
    distGDJump e t (sErr + distGDEquilibrium Q q) = distGDErrorJump e t sErr := by
  refine distGDState_ext (fun _ ↦ rfl) (fun e' ↦ ?_)
  simp only [copyPart_distGDJump, primalPart_add, primalPart_distGDEquilibrium,
    copyPart_add, copyPart_distGDEquilibrium, copyPart_distGDErrorJump]
  split_ifs with h
  · subst h
    ext k
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  · rfl

/-- Linear coordinate equivalence $(\tilde{x}, \tilde{z}) \mapsto (\tilde{x}, e)$ where
$e_{(j, i)} = \tilde{x}_j - \tilde{z}_{(j, i)}$ (`thm:pes-ms`, Step 1). -/
def errorToLyapunovEquiv {ι : Type*} {d : ι → ℕ} :
    DistGDState ι d ≃ₗ[ℝ] DistGDState ι d where
  toFun sErr := mkDistGDState (primalPart sErr) (fun e ↦ primalPart sErr e.1.1 - copyPart sErr e)
  invFun s := mkDistGDState (primalPart s) (fun e ↦ primalPart s e.1.1 - copyPart s e)
  left_inv sErr := distGDState_ext (fun _ ↦ rfl) (fun e ↦ sub_sub_cancel _ _)
  right_inv s := distGDState_ext (fun _ ↦ rfl) (fun e ↦ sub_sub_cancel _ _)
  map_add' s₁ s₂ := distGDState_ext (fun _ ↦ rfl) fun e ↦ by
    simp only [copyPart_mkDistGDState, primalPart_add, copyPart_add]
    ext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
  map_smul' r s := distGDState_ext (fun _ ↦ rfl) fun e ↦ by
    simp only [copyPart_mkDistGDState, RingHom.id_apply, primalPart_smul, copyPart_smul]
    ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem primalPart_errorToLyapunovEquiv {ι : Type*} {d : ι → ℕ}
    (sErr : DistGDState ι d) (i : ι) :
    primalPart (errorToLyapunovEquiv sErr) i = primalPart sErr i := by
  unfold errorToLyapunovEquiv primalPart mkDistGDState; rfl

@[simp] theorem copyPart_errorToLyapunovEquiv {ι : Type*} {d : ι → ℕ}
    (sErr : DistGDState ι d) (e : CommEdge ι) :
    copyPart (errorToLyapunovEquiv sErr) e = primalPart sErr e.1.1 - copyPart sErr e := by
  unfold errorToLyapunovEquiv copyPart mkDistGDState; rfl

@[simp] theorem primalPart_symm_errorToLyapunovEquiv {ι : Type*} {d : ι → ℕ}
    (s : DistGDState ι d) (i : ι) :
    primalPart (errorToLyapunovEquiv.symm s) i = primalPart s i := by
  unfold errorToLyapunovEquiv primalPart mkDistGDState; rfl

@[simp] theorem copyPart_symm_errorToLyapunovEquiv {ι : Type*} {d : ι → ℕ}
    (s : DistGDState ι d) (e : CommEdge ι) :
    copyPart (errorToLyapunovEquiv.symm s) e = primalPart s e.1.1 - copyPart s e := by
  unfold errorToLyapunovEquiv copyPart mkDistGDState; rfl

/-- Drift vector field of the distributed gradient descent error system in Lyapunov coordinates
$s = (\tilde{x}, e)$ (`thm:pes-ms`, Steps 1–2). -/
def lyapunovDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) : DistGDState ι d :=
  mkDistGDState
    (fun i ↦ -(∑ j : ι, QBlock Q i j *ᵥ primalPart s j) +
      ∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩)
    (fun e ↦ -(∑ k : ι, QBlock Q e.1.1 k *ᵥ primalPart s k) +
      (∑ k : ι, if hk : k = e.1.1 then 0 else QBlock Q e.1.1 k *ᵥ copyPart s ⟨(k, e.1.1), hk⟩) -
      a e t • primalPart s e.1.1 + a e t • copyPart s e -
      a e t • qBlock (quadraticMinimizer Q q) e.1.1)

@[simp] theorem primalPart_lyapunovDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) (i : ι) :
    primalPart (lyapunovDrift Q q a t s) i =
      -(∑ j : ι, QBlock Q i j *ᵥ primalPart s j) +
        ∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩ := by
  unfold lyapunovDrift primalPart mkDistGDState; rfl

@[simp] theorem copyPart_lyapunovDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) (e : CommEdge ι) :
    copyPart (lyapunovDrift Q q a t s) e =
      -(∑ k : ι, QBlock Q e.1.1 k *ᵥ primalPart s k) +
        (∑ k : ι, if hk : k = e.1.1 then 0 else QBlock Q e.1.1 k *ᵥ copyPart s ⟨(k, e.1.1), hk⟩) -
        a e t • primalPart s e.1.1 + a e t • copyPart s e -
        a e t • qBlock (quadraticMinimizer Q q) e.1.1 := by
  unfold lyapunovDrift copyPart mkDistGDState; rfl

/-- Jump vector field on link $e = (j, i)$ in Lyapunov coordinates $s = (\tilde{x}, e)$,
resetting $e_{(j, i)} \mapsto 0$ (`thm:pes-ms`, Step 2). -/
def lyapunovJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (_t : ℝ) (s : DistGDState ι d) : DistGDState ι d :=
  mkDistGDState
    (fun _ ↦ 0)
    (fun e' ↦ if h : e' = e then h ▸ (-copyPart s e) else 0)

@[simp] theorem primalPart_lyapunovJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (s : DistGDState ι d) (i : ι) :
    primalPart (lyapunovJump e t s) i = 0 := by unfold lyapunovJump primalPart mkDistGDState; rfl

@[simp] theorem copyPart_lyapunovJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (s : DistGDState ι d) (e' : CommEdge ι) :
    copyPart (lyapunovJump e t s) e' = if h : e' = e then h ▸ (-copyPart s e) else 0 := by
  unfold lyapunovJump copyPart mkDistGDState; rfl

/-- Commutation of `errorToLyapunovEquiv` with the drift vector field:
`errorToLyapunovEquiv (distGDErrorDrift Q q a t sErr) =
lyapunovDrift Q q a t (errorToLyapunovEquiv sErr)`. -/
theorem lyapunovDrift_apply_errorToLyapunovEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (sErr : DistGDState ι d) :
    errorToLyapunovEquiv (distGDErrorDrift Q q a t sErr) =
      lyapunovDrift Q q a t (errorToLyapunovEquiv sErr) := by
  have hprimal (i : ι) :
      primalPart (distGDErrorDrift Q q a t sErr) i =
        -(∑ j : ι, QBlock Q i j *ᵥ primalPart sErr j) +
          ∑ j : ι, if hj : j = i then 0 else
            QBlock Q i j *ᵥ (primalPart sErr j - copyPart sErr ⟨(j, i), hj⟩) := by
    simp only [primalPart_distGDErrorDrift]
    rw [sum_QBlock_mulVec_eq_diag_add_offDiag]
    have hsub : (∑ j : ι, if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ (primalPart sErr j - copyPart sErr ⟨(j, i), hj⟩)) =
        (∑ j : ι, if j = i then 0 else QBlock Q i j *ᵥ primalPart sErr j) -
        (∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart sErr ⟨(j, i), hj⟩) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · simp
      · exact Matrix.mulVec_sub _ _ _
    rw [hsub]
    ext k; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
  refine distGDState_ext (fun i ↦ ?_) (fun e ↦ ?_)
  · simp only [primalPart_errorToLyapunovEquiv, primalPart_lyapunovDrift,
      copyPart_errorToLyapunovEquiv]
    exact hprimal i
  · simp only [copyPart_errorToLyapunovEquiv, copyPart_lyapunovDrift,
      primalPart_errorToLyapunovEquiv]
    rw [hprimal e.1.1, copyPart_distGDErrorDrift]
    ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Commutation of `errorToLyapunovEquiv` with the jump vector field:
`errorToLyapunovEquiv (distGDErrorJump e t sErr) = lyapunovJump e t (errorToLyapunovEquiv sErr)`. -/
theorem lyapunovJump_apply_errorToLyapunovEquiv {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (sErr : DistGDState ι d) :
    errorToLyapunovEquiv (distGDErrorJump e t sErr) =
      lyapunovJump e t (errorToLyapunovEquiv sErr) := by
  refine distGDState_ext (fun _ ↦ rfl) (fun e' ↦ ?_)
  simp only [copyPart_errorToLyapunovEquiv, primalPart_distGDErrorJump, copyPart_distGDErrorJump,
    copyPart_lyapunovJump]
  split_ifs with h
  · subst h; ext k; simp only [Pi.zero_apply, Pi.neg_apply, Pi.sub_apply]; ring
  · simp

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint continuity of `lyapunovDrift Q q a` in `(t, s)` when each channel drift coefficient
$t \mapsto a_e(t)$ is continuous. -/
theorem continuous_lyapunovDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} (ha_cont : ∀ e, Continuous (a e)) :
    Continuous (Function.uncurry (lyapunovDrift Q q a)) := by
  have heq : Function.uncurry (lyapunovDrift Q q a) =
      WithLp.toLp 2 ∘ fun p : ℝ × DistGDState ι d ↦
        Sum.elim (fun c : AgentCoord ι d ↦ primalPart (lyapunovDrift Q q a p.1 p.2) c.1 c.2)
          (fun c : CopyCoord ι d ↦ copyPart (lyapunovDrift Q q a p.1 p.2) c.1 c.2) := by
    ext ⟨t, s⟩ (⟨i, k⟩ | ⟨e, k⟩) <;> simp
  rw [heq]
  refine (PiLp.continuous_toLp 2
    (fun _ : AgentCoord ι d ⊕ CopyCoord ι d ↦ ℝ)).comp (continuous_pi_iff.mpr ?_)
  have hcoord_cont (x : AgentCoord ι d ⊕ CopyCoord ι d) :
      Continuous (fun p : ℝ × DistGDState ι d ↦ p.2.ofLp x) :=
    (PiLp.continuous_apply 2 (fun _ : AgentCoord ι d ⊕ CopyCoord ι d ↦ ℝ) x).comp continuous_snd
  have hprimal_cont (i : ι) (k : Fin (d i)) :
      Continuous (fun p : ℝ × DistGDState ι d ↦ primalPart (lyapunovDrift Q q a p.1 p.2) i k) := by
    simp only [primalPart_lyapunovDrift, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
      Matrix.mulVec, dotProduct]
    refine (continuous_sum_finset Finset.univ fun j _ ↦
      continuous_sum_finset Finset.univ fun l _ ↦ continuous_const.mul ?_).neg.add
      (continuous_sum_finset Finset.univ fun j _ ↦ ?_)
    · exact hcoord_cont (Sum.inl ⟨j, l⟩)
    · split_ifs with hj
      · exact continuous_const
      · simp only [Matrix.mulVec, dotProduct]
        refine continuous_sum_finset Finset.univ fun l _ ↦ continuous_const.mul ?_
        exact hcoord_cont (Sum.inr ⟨⟨(j, i), hj⟩, l⟩)
  rintro (⟨i, k⟩ | ⟨e, k⟩)
  · dsimp only [Sum.elim_inl]
    exact hprimal_cont i k
  · dsimp only [Sum.elim_inr]
    simp only [copyPart_lyapunovDrift, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine (((((continuous_sum_finset Finset.univ fun j _ ↦
      continuous_sum_finset Finset.univ fun l _ ↦ continuous_const.mul
        (hcoord_cont (Sum.inl ⟨j, l⟩))).neg).add
      (continuous_sum_finset Finset.univ fun j _ ↦ ?_)).sub
      (((ha_cont e).comp continuous_fst).mul
        (hcoord_cont (Sum.inl ⟨e.1.1, k⟩)))).add
      (((ha_cont e).comp continuous_fst).mul
        (hcoord_cont (Sum.inr ⟨e, k⟩)))).sub
      (((ha_cont e).comp continuous_fst).mul continuous_const)
    split_ifs with hj
    · exact continuous_const
    · simp only [Matrix.mulVec, dotProduct]
      refine continuous_sum_finset Finset.univ fun l _ ↦ continuous_const.mul ?_
      exact hcoord_cont (Sum.inr ⟨⟨(j, e.1.1), hj⟩, l⟩)

private def lyapunovDriftLin {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (a : CommEdge ι → ℝ → ℝ) (t : ℝ)
    (s : DistGDState ι d) : DistGDState ι d :=
  mkDistGDState
    (fun i ↦ -(∑ j : ι, QBlock Q i j *ᵥ primalPart s j) +
      ∑ j : ι, if hj : j = i then 0 else QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩)
    (fun e ↦ -(∑ k : ι, QBlock Q e.1.1 k *ᵥ primalPart s k) +
      (∑ k : ι, if hk : k = e.1.1 then 0 else QBlock Q e.1.1 k *ᵥ copyPart s ⟨(k, e.1.1), hk⟩) -
      a e t • primalPart s e.1.1 + a e t • copyPart s e)

private lemma lyapunovDrift_sub_eq_lin {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s₁ s₂ : DistGDState ι d) :
    lyapunovDrift Q q a t s₁ - lyapunovDrift Q q a t s₂ = lyapunovDriftLin Q a t (s₁ - s₂) := by
  refine distGDState_ext (fun i ↦ ?_) (fun e ↦ ?_)
  · ext k
    simp only [primalPart_sub, primalPart_lyapunovDrift, lyapunovDriftLin,
      primalPart_mkDistGDState, copyPart_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Finset.sum_apply]
    have h1 : (∑ j : ι, (QBlock Q i j *ᵥ primalPart s₁ j) k) -
        (∑ j : ι, (QBlock Q i j *ᵥ primalPart s₂ j) k) =
        ∑ j : ι, (QBlock Q i j *ᵥ (primalPart s₁ j - primalPart s₂ j)) k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.mulVec_sub]
    have h2 : (∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ copyPart s₁ ⟨(j, i), hj⟩) k) -
        (∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ copyPart s₂ ⟨(j, i), hj⟩) k) =
        ∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ (copyPart s₁ ⟨(j, i), hj⟩ - copyPart s₂ ⟨(j, i), hj⟩)) k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · simp
      · simp [Matrix.mulVec_sub]
    linarith
  · ext k
    simp only [copyPart_sub, copyPart_lyapunovDrift, lyapunovDriftLin, copyPart_mkDistGDState,
      primalPart_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    have h1 : (∑ j : ι, (QBlock Q e.1.1 j *ᵥ primalPart s₁ j) k) -
        (∑ j : ι, (QBlock Q e.1.1 j *ᵥ primalPart s₂ j) k) =
        ∑ j : ι, (QBlock Q e.1.1 j *ᵥ (primalPart s₁ j - primalPart s₂ j)) k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.mulVec_sub]
    have h2 : (∑ j : ι, (if hj : j = e.1.1 then (0 : Fin (d e.1.1) → ℝ) else
        QBlock Q e.1.1 j *ᵥ copyPart s₁ ⟨(j, e.1.1), hj⟩) k) -
        (∑ j : ι, (if hj : j = e.1.1 then (0 : Fin (d e.1.1) → ℝ) else
        QBlock Q e.1.1 j *ᵥ copyPart s₂ ⟨(j, e.1.1), hj⟩) k) =
        ∑ j : ι, (if hj : j = e.1.1 then (0 : Fin (d e.1.1) → ℝ) else
        QBlock Q e.1.1 j *ᵥ (copyPart s₁ ⟨(j, e.1.1), hj⟩ - copyPart s₂ ⟨(j, e.1.1), hj⟩)) k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · simp
      · simp [Matrix.mulVec_sub]
    linarith

/-- Uniform spatial Lipschitz bound for `lyapunovDrift Q q a` when $|a_e(t)| \le \bar{a}_e$. -/
theorem lipschitz_lyapunovDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) :
    ∃ L : ℝ≥0, ∀ t s₁ s₂,
      ‖lyapunovDrift Q q a t s₁ - lyapunovDrift Q q a t s₂‖ ≤ L * ‖s₁ - s₂‖ := by
  let qMax : ℝ := ∑ i : ι, ∑ k : Fin (d i), ∑ j : ι, ∑ l : Fin (d j), |QBlock Q i j k l|
  let aMax : ℝ := ∑ e : CommEdge ι, max (aBound e) 0
  let C : ℝ := 2 * qMax + 2 * aMax
  have hC_nonneg : 0 ≤ C := by
    have hq : 0 ≤ qMax := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have ha : 0 ≤ aMax := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    dsimp [C]; linarith
  let N : ℝ := Fintype.card (AgentCoord ι d ⊕ CopyCoord ι d)
  let L : ℝ≥0 := ⟨Real.sqrt N * C, by positivity⟩
  refine ⟨L, fun t s₁ s₂ ↦ ?_⟩
  rw [lyapunovDrift_sub_eq_lin]
  set u := s₁ - s₂
  have hq_le (i : ι) (k : Fin (d i)) :
      (∑ j : ι, ∑ l : Fin (d j), |QBlock Q i j k l|) ≤ qMax :=
    (Finset.single_le_sum (f := fun k' : Fin (d i) ↦ ∑ j : ι, ∑ l : Fin (d j), |QBlock Q i j k' l|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i' : ι ↦ ∑ k' : Fin (d i'), ∑ j : ι, ∑ l : Fin (d j),
        |QBlock Q i' j k' l|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i))
  have hcoord (x : AgentCoord ι d ⊕ CopyCoord ι d) :
      |(lyapunovDriftLin Q a t u).ofLp x| ≤ C * ‖u‖ := by
    have hrow (i : ι) (k : Fin (d i)) :
        |(∑ j : ι, (QBlock Q i j *ᵥ primalPart u j) k)| ≤ qMax * ‖u‖ := by
      simp only [Matrix.mulVec, dotProduct]
      calc |(∑ j : ι, ∑ l : Fin (d j), QBlock Q i j k l * primalPart u j l)|
          ≤ ∑ j : ι, ∑ l : Fin (d j), |QBlock Q i j k l| * |primalPart u j l| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
                  rw [abs_mul]))
        _ ≤ ∑ j : ι, ∑ l : Fin (d j), |QBlock Q i j k l| * ‖u‖ :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (Sum.inl ⟨j, l⟩)) (abs_nonneg _)
        _ = (∑ j : ι, ∑ l : Fin (d j), |QBlock Q i j k l|) * ‖u‖ := by
              simp only [← Finset.sum_mul]
        _ ≤ qMax * ‖u‖ := mul_le_mul_of_nonneg_right (hq_le i k) (norm_nonneg u)
    have hoff (i : ι) (k : Fin (d i)) :
        |(∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
          QBlock Q i j *ᵥ copyPart u ⟨(j, i), hj⟩) k)| ≤ qMax * ‖u‖ := by
      calc |(∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
            QBlock Q i j *ᵥ copyPart u ⟨(j, i), hj⟩) k)|
          ≤ ∑ j : ι, |(if hj : j = i then (0 : Fin (d i) → ℝ) else
              QBlock Q i j *ᵥ copyPart u ⟨(j, i), hj⟩) k| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, ∑ l : Fin (d j), |QBlock Q i j k l| * ‖u‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              split_ifs with hj
              · simp only [Pi.zero_apply, abs_zero]
                exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
              · simp only [Matrix.mulVec, dotProduct]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (PiLp.norm_apply_le u (Sum.inr ⟨⟨(j, i), hj⟩, l⟩)) (abs_nonneg _)
        _ = (∑ j : ι, ∑ l : Fin (d j), |QBlock Q i j k l|) * ‖u‖ := by
              simp only [← Finset.sum_mul]
        _ ≤ qMax * ‖u‖ := mul_le_mul_of_nonneg_right (hq_le i k) (norm_nonneg u)
    rcases x with ⟨i, k⟩ | ⟨e, k⟩
    · simp only [lyapunovDriftLin, mkDistGDState, WithLp.ofLp_toLp, Sum.elim_inl, Pi.add_apply,
        Pi.neg_apply, Finset.sum_apply]
      have htri : |-(∑ j : ι, (QBlock Q i j *ᵥ primalPart u j) k) +
          ∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
            QBlock Q i j *ᵥ copyPart u ⟨(j, i), hj⟩) k| ≤
          qMax * ‖u‖ + qMax * ‖u‖ :=
        (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hrow i k) (hoff i k))
      have ha_nonneg : 0 ≤ aMax * ‖u‖ := mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (norm_nonneg u)
      dsimp [C]; linarith
    · simp only [lyapunovDriftLin, mkDistGDState, WithLp.ofLp_toLp, Sum.elim_inr, Pi.sub_apply,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have ha_le : |a e t| ≤ aMax :=
        (ha_bound e t).trans ((le_max_left _ _).trans
          (Finset.single_le_sum (f := fun e' : CommEdge ι ↦ max (aBound e') 0)
            (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ e)))
      have ha1 : |a e t * primalPart u e.1.1 k| ≤ aMax * ‖u‖ := by
        rw [abs_mul]
        exact mul_le_mul ha_le (PiLp.norm_apply_le u (Sum.inl ⟨e.1.1, k⟩))
          (abs_nonneg _) (le_trans (abs_nonneg _) ha_le)
      have ha2 : |a e t * copyPart u e k| ≤ aMax * ‖u‖ := by
        rw [abs_mul]
        exact mul_le_mul ha_le (PiLp.norm_apply_le u (Sum.inr ⟨e, k⟩))
          (abs_nonneg _) (le_trans (abs_nonneg _) ha_le)
      have h12 : |-(∑ j : ι, (QBlock Q e.1.1 j *ᵥ primalPart u j) k) +
          (∑ j : ι, (if hj : j = e.1.1 then (0 : Fin (d e.1.1) → ℝ) else
            QBlock Q e.1.1 j *ᵥ copyPart u ⟨(j, e.1.1), hj⟩) k)| ≤
          qMax * ‖u‖ + qMax * ‖u‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        exact add_le_add (hrow e.1.1 k) (hoff e.1.1 k)
      have htri1 : |-(∑ j : ι, (QBlock Q e.1.1 j *ᵥ primalPart u j) k) +
          (∑ j : ι, (if hj : j = e.1.1 then (0 : Fin (d e.1.1) → ℝ) else
            QBlock Q e.1.1 j *ᵥ copyPart u ⟨(j, e.1.1), hj⟩) k) -
          a e t * primalPart u e.1.1 k + a e t * copyPart u e k| ≤
          qMax * ‖u‖ + qMax * ‖u‖ + aMax * ‖u‖ + aMax * ‖u‖ := by
        calc _ ≤ |-(∑ j : ι, (QBlock Q e.1.1 j *ᵥ primalPart u j) k) +
              (∑ j : ι, (if hj : j = e.1.1 then (0 : Fin (d e.1.1) → ℝ) else
                QBlock Q e.1.1 j *ᵥ copyPart u ⟨(j, e.1.1), hj⟩) k) -
              a e t * primalPart u e.1.1 k| + |a e t * copyPart u e k| := abs_add_le _ _
          _ ≤ |-(∑ j : ι, (QBlock Q e.1.1 j *ᵥ primalPart u j) k) +
              (∑ j : ι, (if hj : j = e.1.1 then (0 : Fin (d e.1.1) → ℝ) else
                QBlock Q e.1.1 j *ᵥ copyPart u ⟨(j, e.1.1), hj⟩) k)| +
              |a e t * primalPart u e.1.1 k| + |a e t * copyPart u e k| := by
              gcongr; exact abs_sub _ _
          _ ≤ qMax * ‖u‖ + qMax * ‖u‖ + aMax * ‖u‖ + aMax * ‖u‖ := by linarith
      dsimp [C]; linarith
  have hsq : ‖lyapunovDriftLin Q a t u‖ ^ 2 ≤ ((L : ℝ) * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (∑ x : AgentCoord ι d ⊕ CopyCoord ι d, ‖(lyapunovDriftLin Q a t u).ofLp x‖ ^ 2)
        ≤ ∑ _x : AgentCoord ι d ⊕ CopyCoord ι d, (C * ‖u‖) ^ 2 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg u)) |>.mpr (hcoord x)
      _ = N * (C * ‖u‖) ^ 2 := by simp [N, nsmul_eq_mul]
      _ = ((L : ℝ) * ‖u‖) ^ 2 := by
            change N * (C * ‖u‖) ^ 2 = (Real.sqrt N * C * ‖u‖) ^ 2
            dsimp [N]
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt
              (Nat.cast_nonneg (Fintype.card (AgentCoord ι d ⊕ CopyCoord ι d)))]
            ring
  nlinarith [norm_nonneg (lyapunovDriftLin Q a t u),
    mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg u)]

/-- Uniform baseline bound on `‖lyapunovDrift Q q a t 0‖` when $|a_e(t)| \le \bar{a}_e$. -/
theorem norm_lyapunovDrift_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) :
    ∃ B : ℝ≥0, ∀ t, ‖lyapunovDrift Q q a t 0‖ ≤ B := by
  let zRef : DistGDState ι d :=
    mkDistGDState (fun _ ↦ 0) (fun e ↦ aBound e • qBlock (quadraticMinimizer Q q) e.1.1)
  refine ⟨‖zRef‖₊, fun t ↦ ?_⟩
  rw [coe_nnNorm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases x with ⟨i, k⟩ | ⟨e, k⟩
  · have hsum0 : (∑ j : ι, if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ copyPart (0 : DistGDState ι d) ⟨(j, i), hj⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
    have hl : (lyapunovDrift Q q a t 0).ofLp (Sum.inl ⟨i, k⟩) = 0 := by
      change primalPart (lyapunovDrift Q q a t 0) i k = 0
      rw [primalPart_lyapunovDrift, hsum0]
      simp
    have hz : zRef.ofLp (Sum.inl ⟨i, k⟩) = 0 := rfl
    rw [hl, hz]
  · have hsum0 : (∑ j : ι, if hj : j = e.1.1 then (0 : Fin (d e.1.1) → ℝ) else
        QBlock Q e.1.1 j *ᵥ copyPart (0 : DistGDState ι d) ⟨(j, e.1.1), hj⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
    have hl : (lyapunovDrift Q q a t 0).ofLp (Sum.inr ⟨e, k⟩) =
        -(a e t * qBlock (quadraticMinimizer Q q) e.1.1 k) := by
      change copyPart (lyapunovDrift Q q a t 0) e k = _
      rw [copyPart_lyapunovDrift, hsum0]
      simp
    have hz : zRef.ofLp (Sum.inr ⟨e, k⟩) =
        aBound e * qBlock (quadraticMinimizer Q q) e.1.1 k := rfl
    rw [hl, hz, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
    exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr
      (mul_le_mul_of_nonneg_right
        ((ha_bound e t).trans (le_abs_self (aBound e))) (abs_nonneg _))

/-- Forward squared-norm equivalence bound for `errorToLyapunovEquiv`:
$\|T(\tilde{s})\|^2 \le (2 |\iota| + 2) \|\tilde{s}\|^2$. -/
theorem norm_sq_errorToLyapunovEquiv_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (sErr : DistGDState ι d) :
    ‖errorToLyapunovEquiv sErr‖ ^ 2 ≤ (2 * (Fintype.card ι : ℝ) + 2) * ‖sErr‖ ^ 2 := by
  rw [norm_sq_distGDState (errorToLyapunovEquiv sErr), norm_sq_distGDState sErr]
  have hcopy : (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1),
      (copyPart (errorToLyapunovEquiv sErr) e k) ^ 2) ≤
      2 * (Fintype.card ι : ℝ) * (∑ i : ι, ∑ k : Fin (d i), (primalPart sErr i k) ^ 2) +
      2 * (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (copyPart sErr e k) ^ 2) := by
    have hpair : (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1),
        (copyPart (errorToLyapunovEquiv sErr) e k) ^ 2) ≤
        2 * (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (primalPart sErr e.1.1 k) ^ 2) +
        2 * (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (copyPart sErr e k) ^ 2) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [copyPart_errorToLyapunovEquiv, Pi.sub_apply]
      nlinarith [sq_nonneg (primalPart sErr e.1.1 k + copyPart sErr e k)]
    have hfiber : (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (primalPart sErr e.1.1 k) ^ 2) ≤
        (Fintype.card ι : ℝ) * (∑ i : ι, ∑ k : Fin (d i), (primalPart sErr i k) ^ 2) := by
      let f : ι → ℝ := fun j ↦ ∑ k : Fin (d j), (primalPart sErr j k) ^ 2
      have hfib_eq : (∑ e : CommEdge ι, f e.1.1) =
          ∑ j : ι, ((Finset.univ.filter (fun e : CommEdge ι ↦ e.1.1 = j)).card : ℝ) * f j := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : CommEdge ι ↦ e.1.1)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc (∑ x ∈ Finset.univ.filter (fun e : CommEdge ι ↦ e.1.1 = j), f x.1.1)
            = ∑ _x ∈ Finset.univ.filter (fun e : CommEdge ι ↦ e.1.1 = j), f j :=
                Finset.sum_congr rfl fun x hx ↦ congrArg f (Finset.mem_filter.mp hx).2
          _ = ((Finset.univ.filter (fun e : CommEdge ι ↦ e.1.1 = j)).card : ℝ) * f j := by
                simp
      rw [show (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (primalPart sErr e.1.1 k) ^ 2) =
        ∑ e : CommEdge ι, f e.1.1 from rfl, hfib_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hinj : Set.InjOn (fun e : CommEdge ι ↦ e.1.2)
          (Finset.univ.filter (fun e : CommEdge ι ↦ e.1.1 = j)) :=
        fun _ he₁ _ he₂ heq ↦ Subtype.ext
          (Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq)
      exact Nat.cast_le.mpr (calc
        (Finset.univ.filter (fun e : CommEdge ι ↦ e.1.1 = j)).card
          = ((Finset.univ.filter (fun e : CommEdge ι ↦ e.1.1 = j)).image
              (fun e : CommEdge ι ↦ e.1.2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset ι).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card ι := Finset.card_univ)
    linarith
  have hprimal_nonneg : 0 ≤ ∑ i : ι, ∑ k : Fin (d i), (primalPart sErr i k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcopy_nonneg : 0 ≤ ∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (copyPart sErr e k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [primalPart_errorToLyapunovEquiv]
  nlinarith

/-- Inverse squared-norm equivalence bound for `errorToLyapunovEquiv.symm`:
$\|T^{-1}(s)\|^2 \le (2 |\iota| + 2) \|s\|^2$. -/
theorem norm_sq_symm_errorToLyapunovEquiv_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (s : DistGDState ι d) :
    ‖errorToLyapunovEquiv.symm s‖ ^ 2 ≤ (2 * (Fintype.card ι : ℝ) + 2) * ‖s‖ ^ 2 := by
  have heq : errorToLyapunovEquiv.symm s = errorToLyapunovEquiv s := rfl
  rw [heq]
  exact norm_sq_errorToLyapunovEquiv_le s

end ErrorAndLyapunovDynamics

end Papers.arxiv_2511_06379
