module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Opper, Sebastian Reich, "Digital
   Twins: McKean--Pontryagin Control for Partially Observed Physical Twins", arXiv:2510.00937
   (v3), https://arxiv.org/abs/2510.00937v3. Original paper copyright (c) 2026 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Control.ExitTimeVerification
public import Papers.arxiv_2510_00937.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fully Observed HJB Control and Ensemble Kalman Data Assimilation

Formalization of Section 2 (`\label{sec:EnKF}` and `\label{sec:SOC}`) of Opper and Reich, *Digital
Twins: McKean--Pontryagin Control for Partially Observed Physical Twins* (`arXiv:2510.00937v3`):

1. **Fully observed HJB, Bellman optimality, and McKean--Pontryagin system**: optimal closed-loop
   control law `optimalFeedbackControl` ($u_\ast(x) = -G(x)^{\rm T} \nabla_x v(x)$), quadratic
   completion of the control Hamiltonian `hjbControlHamiltonian`, forward Hamilton--Jacobi--Bellman
   right-hand side `hjbForwardRHS` bridged directly to `ProbabilityTheory.ellipticHamiltonian`,
   infinitesimal Bellman optimality consistency (`hasDerivAt_bellmanFiniteHorizonCost_zero`), and
   the fully observed McKean--Pontryagin reduced Hamiltonian density
   `foReducedHamiltonianDensity` and evolution fields `foStateVel` and `foCostateVel`.
2. **Ensemble Kalman--Bucy and discrete-time mollified EnKF data assimilation**: piecewise-linear
   continuous-time interpolation `piecewiseLinearObs` of discrete observation increments with
   its knot values, continuity on $[0, \infty)$, and open-interval
   derivative `hasDerivAt_piecewiseLinearObs`, plus the literal formula `piecewiseLinearObsPaper`
   and its discontinuity counterexample `piecewiseLinearObsPaper_not_continuousOn_counterexample`;
   continuous-time EnKBF drift `enkbfDrift` and pathwise integral solution predicate
   `SolvesEnKBFOn`, together with discrete-time mollified EnKF impulse velocity
   `mollifiedEnKFJumpVel`, jump ODE predicate `SolvesMollifiedEnKFJumpOn`, non-vacuity witnesses,
   and ensemble-mean innovation identity.

## Main declarations

* `optimalFeedbackControl`, `optimalFeedbackControl_eq_dtOpenLoopControl_dirac`,
  `hjbControlHamiltonian`, `hjbControlHamiltonian_eq_sq`, `hjbControlHamiltonian_min_le`,
  `hjbControlHamiltonian_eq_min_iff`, `hjbControlHamiltonian_optimalFeedbackControl`,
  `hjbForwardRHS`, `hjbForwardRHS_eq_ellipticHamiltonian`, `bellmanFiniteHorizonCost`,
  `bellmanFiniteHorizonCost_zero`, `hasDerivAt_bellmanFiniteHorizonCost_zero`,
  `foReducedHamiltonianDensity`, `foReducedHamiltonianDensity_eq_dtHamiltonianDensity`,
  `foStateVel`, `foCostateVel`, `gradient_foReducedHamiltonianDensity_costate`.
* `piecewiseLinearObs`, `piecewiseLinearObs_zero`, `piecewiseLinearObs_nat_mul`,
  `hasDerivAt_piecewiseLinearObs`, `continuousOn_piecewiseLinearObs_Ici`,
  `piecewiseLinearObsPaper`, `piecewiseLinearObsPaper_nat_mul`,
  `piecewiseLinearObsPaper_sub_piecewiseLinearObs_nat_mul`,
  `piecewiseLinearObsPaper_not_continuousOn_counterexample`, `enkbfDrift`, `SolvesEnKBFOn`,
  `solvesEnKBFOn_linear_witness`, `mollifiedEnKFJumpVel`, `SolvesMollifiedEnKFJumpOn`,
  `solvesMollifiedEnKFJumpOn_linear_witness`, `integral_mollifiedEnKFJumpVel_eq`.

## Source correspondence

From `main_JCP_DT.tex` (`arXiv:2510.00937v3`):
* Section `\label{sec:EnKF}`:
  `piecewiseLinearObs`, `hasDerivAt_piecewiseLinearObs`, `continuousOn_piecewiseLinearObs_Ici`,
  `piecewiseLinearObsPaper`, `piecewiseLinearObsPaper_not_continuousOn_counterexample`,
  `enkbfDrift`, `SolvesEnKBFOn`, `mollifiedEnKFJumpVel`, `SolvesMollifiedEnKFJumpOn`,
  `integral_mollifiedEnKFJumpVel_eq`.
* Section `\label{sec:SOC}`:
  `optimalFeedbackControl`, `hjbControlHamiltonian`, `hjbForwardRHS`,
  `hjbForwardRHS_eq_ellipticHamiltonian`, `bellmanFiniteHorizonCost`,
  `hasDerivAt_bellmanFiniteHorizonCost_zero`, `foReducedHamiltonianDensity`, `foStateVel`,
  `foCostateVel`, `gradient_foReducedHamiltonianDensity_costate`.

## Formalization notes

* In Section `\label{sec:EnKF}` (`main_JCP_DT.tex:146-153`, `arXiv:2510.00937v3`), the displayed
  interpolation sums from $k = 1$ to
  $k_\ast = \lfloor t / \tau \rfloor$ (`piecewiseLinearObsPaper`), which drops $\Delta Y_0^\dagger$
  and includes $\Delta Y_{k_\ast \tau}^\dagger$ prematurely, causing jump discontinuities at
  positive knots (`piecewiseLinearObsPaper_not_continuousOn_counterexample`). The repaired
  $0$-indexed formula `piecewiseLinearObs` (`Finset.range k_*`) satisfies
  `continuousOn_piecewiseLinearObs_Ici`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00937

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

private lemma toEuclideanLin_apply_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A v) i = ∑ j : Fin n, A i j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪p, Matrix.toEuclideanLin A u⟫_ℝ = ⟪Matrix.toEuclideanLin Aᵀ p, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma euclidean_coord_eq_inner_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    v i = ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by simp [EuclideanSpace.inner_single_right]

/-! ### 1. Fully Observed HJB, Optimal Control, Bellman Principle, and McKean--Pontryagin -/

section FullyObservedControl

variable {dx du : ℕ}

/-- Optimal closed-loop feedback control law `u_*(x) = -G(x)ᵀ ∇_x v(x)` from
`\label{eq:optimal control law}`. -/
def optimalFeedbackControl (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin du) :=
  -Matrix.toEuclideanLin (G x)ᵀ (gradient v x)

@[grind =]
theorem optimalFeedbackControl_apply (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    optimalFeedbackControl G v x = -Matrix.toEuclideanLin (G x)ᵀ (gradient v x) := by
  rw [optimalFeedbackControl]

/-- Point-mass evaluation
`optimalFeedbackControl G v x = dtOpenLoopControl G id (gradient v) δ_x`. -/
theorem optimalFeedbackControl_eq_dtOpenLoopControl_dirac
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    optimalFeedbackControl G v x = dtOpenLoopControl G id (gradient v) (Measure.dirac x) := by
  rw [optimalFeedbackControl_apply, dtOpenLoopControl_apply, integral_dirac]
  rfl

/-- Control-dependent Hamiltonian `⟪b(x) + G(x) u, p⟫_ℝ + (1 / 2) ‖u‖²` minimized in
`\label{eq:HJB}`. -/
def hjbControlHamiltonian (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (x p : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  ⟪b x + Matrix.toEuclideanLin (G x) u, p⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2

@[grind =]
theorem hjbControlHamiltonian_apply (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (x p : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    hjbControlHamiltonian b G x p u =
      ⟪b x + Matrix.toEuclideanLin (G x) u, p⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  rw [hjbControlHamiltonian]

/-- Exact quadratic completion of `hjbControlHamiltonian` around `u = -G(x)ᵀ p`. -/
theorem hjbControlHamiltonian_eq_sq (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (x p : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    hjbControlHamiltonian b G x p u =
      ⟪b x, p⟫_ℝ - (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (G x)ᵀ p‖ ^ 2 +
        (1 / 2 : ℝ) * ‖u + Matrix.toEuclideanLin (G x)ᵀ p‖ ^ 2 := by
  rw [hjbControlHamiltonian_apply, inner_add_left,
    real_inner_comm p (Matrix.toEuclideanLin (G x) u),
    inner_toEuclideanLin_eq_transpose,
    real_inner_comm u (Matrix.toEuclideanLin (G x)ᵀ p), norm_add_sq_real]
  ring

/-- Global lower bound `⟪b(x), p⟫_ℝ - (1 / 2) ‖G(x)ᵀ p‖² ≤ hjbControlHamiltonian b G x p u`. -/
theorem hjbControlHamiltonian_min_le (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (x p : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    ⟪b x, p⟫_ℝ - (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (G x)ᵀ p‖ ^ 2 ≤
      hjbControlHamiltonian b G x p u := by
  rw [hjbControlHamiltonian_eq_sq]
  linarith [sq_nonneg ‖u + Matrix.toEuclideanLin (G x)ᵀ p‖]

/-- `hjbControlHamiltonian b G x p u` attains its global minimum iff `u = -G(x)ᵀ p`. -/
theorem hjbControlHamiltonian_eq_min_iff (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (x p : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    hjbControlHamiltonian b G x p u =
        ⟪b x, p⟫_ℝ - (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (G x)ᵀ p‖ ^ 2 ↔
      u = -Matrix.toEuclideanLin (G x)ᵀ p := by
  rw [hjbControlHamiltonian_eq_sq]
  constructor
  · intro h
    have hsq : ‖u + Matrix.toEuclideanLin (G x)ᵀ p‖ ^ 2 = 0 := by linarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl; simp

/-- Evaluation of `hjbControlHamiltonian` at `p = ∇v(x)` and `u = optimalFeedbackControl G v x`. -/
theorem hjbControlHamiltonian_optimalFeedbackControl
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    hjbControlHamiltonian b G x (gradient v x) (optimalFeedbackControl G v x) =
      ⟪b x, gradient v x⟫_ℝ - (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (G x)ᵀ (gradient v x)‖ ^ 2 :=
  (hjbControlHamiltonian_eq_min_iff b G x (gradient v x) (optimalFeedbackControl G v x)).mpr rfl

/-- Right-hand side of the forward Hamilton--Jacobi--Bellman equation `\label{eq:HJB}`:
`∂_t v = -γ v + (bᵀ ∇v - (1 / 2) ‖Gᵀ ∇v‖²) + (1 / 2) (S : D² v) + c`. -/
def hjbForwardRHS (γ : ℝ) (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  -γ * v x +
    (⟪b x, gradient v x⟫_ℝ - (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (G x)ᵀ (gradient v x)‖ ^ 2) +
    (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix v x) + c x

@[grind =]
theorem hjbForwardRHS_apply (γ : ℝ) (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    hjbForwardRHS γ b G c S v x =
      -γ * v x +
        (⟪b x, gradient v x⟫_ℝ - (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (G x)ᵀ (gradient v x)‖ ^ 2) +
        (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix v x) + c x := by
  rw [hjbForwardRHS]

/-- **Canonical HJB carrier bridge**: for diffusion covariance `S = Φ * Φᵀ`, `hjbForwardRHS`
coincides pointwise with `ProbabilityTheory.ellipticHamiltonian` evaluated at the optimal feedback
control `optimalFeedbackControl G v x`. -/
theorem hjbForwardRHS_eq_ellipticHamiltonian (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (Φ : Matrix (Fin dx) (Fin dx) ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    hjbForwardRHS γ b G c (Φ * Φᵀ) v x =
      ellipticHamiltonian (fun z u ↦ twinControlledDrift b G u z) (fun _ _ ↦ Φ)
        (fun z u ↦ twinRunningTotalCost c z u) γ x (optimalFeedbackControl G v x) v := by
  have hsymm : (Φ * Φᵀ).IsSymm := Matrix.isSymm_mul_transpose_self Φ
  rw [hjbForwardRHS_apply, ellipticHamiltonian_apply, homEllipticOp_apply,
    twinRunningTotalCost_apply, twinControlledDrift_apply,
    ← frobeniusInner_eq_trace_mul_of_isSymm hsymm (hessianMatrix v x),
    ← hjbControlHamiltonian_optimalFeedbackControl b G v x, hjbControlHamiltonian_apply,
    real_inner_comm (gradient v x)
      (b x + Matrix.toEuclideanLin (G x) (optimalFeedbackControl G v x))]
  ring

/-- Finite-horizon Bellman dynamic-programming objective
`∫₀^τ exp(-γ t) (c(X_t) + (1 / 2) ‖U_t‖²) dt + exp(-γ τ) v(X_τ)` from
`\label{eq:Bellman optimality}`. -/
def bellmanFiniteHorizonCost (γ : ℝ) (c : EuclideanSpace ℝ (Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin dx))
    (U : ℝ → EuclideanSpace ℝ (Fin du)) (τ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..τ, Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t)) +
    Real.exp (-γ * τ) * v (X τ)

@[grind =]
theorem bellmanFiniteHorizonCost_apply (γ : ℝ) (c : EuclideanSpace ℝ (Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin dx))
    (U : ℝ → EuclideanSpace ℝ (Fin du)) (τ : ℝ) :
    bellmanFiniteHorizonCost γ c v X U τ =
      (∫ t in (0 : ℝ)..τ, Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t)) +
        Real.exp (-γ * τ) * v (X τ) := by
  rw [bellmanFiniteHorizonCost]

theorem bellmanFiniteHorizonCost_zero (γ : ℝ) (c : EuclideanSpace ℝ (Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dx) → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin dx))
    (U : ℝ → EuclideanSpace ℝ (Fin du)) :
    bellmanFiniteHorizonCost γ c v X U 0 = v (X 0) := by
  simp [bellmanFiniteHorizonCost_apply]

/-- **Infinitesimal Bellman optimality principle**: differentiating `bellmanFiniteHorizonCost` at
`τ = 0` along a controlled trajectory `X` with `X 0 = x` and `X'(0) = b(x) + G(x) U(0)` yields
`c(x) - γ v(x) + hjbControlHamiltonian b G x (∇v(x)) (U 0)`, minimized uniquely at
`U 0 = optimalFeedbackControl G v x`. -/
theorem hasDerivAt_bellmanFiniteHorizonCost_zero (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (hc : Continuous c)
    {v : EuclideanSpace ℝ (Fin dx) → ℝ} {x : EuclideanSpace ℝ (Fin dx)}
    (hv : DifferentiableAt ℝ v x)
    {X : ℝ → EuclideanSpace ℝ (Fin dx)} (hX_cont : Continuous X) (hX0 : X 0 = x)
    {U : ℝ → EuclideanSpace ℝ (Fin du)} (hU_cont : Continuous U)
    (hX_deriv : HasDerivAt X (twinControlledDrift b G (U 0) x) 0) :
    HasDerivAt (bellmanFiniteHorizonCost γ c v X U)
      (c x - γ * v x + hjbControlHamiltonian b G x (gradient v x) (U 0)) 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t)
  have hg_cont : Continuous g := by
    have hrun : Continuous (fun t ↦ twinRunningTotalCost c (X t) (U t)) := by
      simp_rw [twinRunningTotalCost_apply]
      exact (hc.comp hX_cont).add (continuous_const.mul ((continuous_norm.comp hU_cont).pow 2))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hrun
  have h1 : HasDerivAt (fun τ ↦ ∫ t in (0 : ℝ)..τ, g t) (g 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-γ * τ)) (-γ) 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -γ * τ) (-γ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-γ)
    have hcomp : HasDerivAt (Real.exp ∘ fun τ : ℝ ↦ -γ * τ) (Real.exp (-γ * 0) * (-γ)) 0 :=
      (Real.hasDerivAt_exp (-γ * 0)).comp (0 : ℝ) hlin
    exact hcomp.congr_deriv (by simp)
  have hvx : HasFDerivAt v (innerSL ℝ (gradient v x)) (X 0) := by
    rw [hX0]; exact hv.hasGradientAt
  have hvX : HasDerivAt (fun τ ↦ v (X τ))
      ⟪gradient v x, twinControlledDrift b G (U 0) x⟫_ℝ 0 := by
    exact (hvx.comp_hasDerivAt 0 hX_deriv).congr_deriv (by simp [innerSL_apply_apply])
  have h2 : HasDerivAt (fun τ ↦ Real.exp (-γ * τ) * v (X τ))
      ((-γ) * v (X 0) + Real.exp (-γ * 0) * ⟪gradient v x, twinControlledDrift b G (U 0) x⟫_ℝ) 0 :=
    hexp.mul hvX
  refine (h1.add h2).congr_deriv ?_
  dsimp only [g]
  rw [hX0, mul_zero, Real.exp_zero, one_mul, one_mul, twinRunningTotalCost_apply,
    hjbControlHamiltonian_apply, twinControlledDrift_apply,
    real_inner_comm (gradient v x) (b x + Matrix.toEuclideanLin (G x) (U 0))]
  ring

/-- Control-eliminated fully observed McKean--Pontryagin Hamiltonian density obtained by
substituting `u = -G(x)ᵀ p` (from `\label{eq:PMP}`c / `\label{eq:PMPs}`c) into
`\label{eq:Hamiltonian density}`:
`H(x, p; β)(a) = -(1 / 2) ‖G(x(a))ᵀ p(a)‖² + ⟪p(a), b(x(a))⟫ + c(x(a)) + ⟪β(a), ψ(x(a)) - p(a)⟫ +
  (1 / 2) ∇_x · (S ψ)(x(a))`. -/
def foReducedHamiltonianDensity (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  -(1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (G xa)ᵀ pa‖ ^ 2 +
    ⟪pa, b xa⟫_ℝ + c xa + ⟪βa, ψ xa - pa⟫_ℝ +
    (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa

@[grind =]
theorem foReducedHamiltonianDensity_apply
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) :
    foReducedHamiltonianDensity b G c S ψ βa xa pa =
      -(1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (G xa)ᵀ pa‖ ^ 2 +
        ⟪pa, b xa⟫_ℝ + c xa + ⟪βa, ψ xa - pa⟫_ℝ +
        (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa := by
  rw [foReducedHamiltonianDensity]

/-- Substituting the pointwise minimizer `u = -G(xa)ᵀ pa` into `dtHamiltonianDensity` recovers
`foReducedHamiltonianDensity`. -/
theorem foReducedHamiltonianDensity_eq_dtHamiltonianDensity
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) :
    foReducedHamiltonianDensity b G c S ψ βa xa pa =
      dtHamiltonianDensity b G c S ψ βa xa pa (-Matrix.toEuclideanLin (G xa)ᵀ pa) := by
  rw [foReducedHamiltonianDensity_apply, dtHamiltonianDensity_apply, map_neg, inner_add_right,
    inner_neg_right, inner_toEuclideanLin_eq_transpose, real_inner_self_eq_norm_sq, norm_neg]
  ring

/-- Fully observed McKean--Pontryagin state evolution velocity
`Ẋ(a) = b(X(a)) - G(X(a)) G(X(a))ᵀ P(a) - β(a)` from `\label{eq:PMP}`a. -/
def foStateVel (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  b xa - Matrix.toEuclideanLin (G xa) (Matrix.toEuclideanLin (G xa)ᵀ pa) - βa

@[grind =]
theorem foStateVel_apply (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) :
    foStateVel b G βa xa pa =
      b xa - Matrix.toEuclideanLin (G xa) (Matrix.toEuclideanLin (G xa)ᵀ pa) - βa := by
  rw [foStateVel]

/-- Fully observed McKean--Pontryagin co-state evolution velocity
`Ṗ(a) = -γ P(a) + ∇_x H(X(a), P(a); β(a)) + 2 D_x ψ(X(a)) Ẋ(a)` from `\label{eq:PMP}`b. -/
def foCostateVel (γ : ℝ) (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (βa xa pa xDot : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  -γ • pa +
    gradient (fun z ↦ foReducedHamiltonianDensity b G c S ψ βa z pa) xa +
    (2 : ℝ) • Matrix.toEuclideanLin (euclideanJacobianMat ψ xa) xDot

@[grind =]
theorem foCostateVel_apply (γ : ℝ) (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (βa xa pa xDot : EuclideanSpace ℝ (Fin dx)) :
    foCostateVel γ b G c S ψ βa xa pa xDot =
      -γ • pa +
        gradient (fun z ↦ foReducedHamiltonianDensity b G c S ψ βa z pa) xa +
        (2 : ℝ) • Matrix.toEuclideanLin (euclideanJacobianMat ψ xa) xDot := by
  rw [foCostateVel]

/-- Co-state gradient `∇_p H(x, p; β) = b(x) - G(x) G(x)ᵀ p - β = foStateVel b G β x p`. -/
theorem gradient_foReducedHamiltonianDensity_costate
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (βa xa pa : EuclideanSpace ℝ (Fin dx)) :
    gradient (fun q ↦ foReducedHamiltonianDensity b G c S ψ βa xa q) pa =
      foStateVel b G βa xa pa := by
  let L : EuclideanSpace ℝ (Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin du) :=
    (Matrix.toEuclideanLin (G xa)ᵀ).toContinuousLinearMap
  have h1 : HasFDerivAt (fun q ↦ -(1 / 2 : ℝ) * ‖L q‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin dx))
        (-Matrix.toEuclideanLin (G xa) (Matrix.toEuclideanLin (G xa)ᵀ pa))) pa := by
    have hnorm : HasFDerivAt ((fun y ↦ 1 / 2 * ‖y‖ ^ 2 + 0) ∘ L)
        ((toDual ℝ (EuclideanSpace ℝ (Fin du)) ((1 : ℝ) • L pa)).comp L) pa :=
      HasFDerivAt.comp pa (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) (L pa))
        L.hasFDerivAt
    have hneg : HasFDerivAt (fun q ↦ -(1 / 2 : ℝ) * ‖L q‖ ^ 2)
        (-((toDual ℝ (EuclideanSpace ℝ (Fin du)) ((1 : ℝ) • L pa)).comp L)) pa := by
      have heq_fn : (fun q ↦ -(1 / 2 : ℝ) * ‖L q‖ ^ 2) =
          fun q ↦ -(((fun y ↦ 1 / 2 * ‖y‖ ^ 2 + 0) ∘ L) q) := by
        ext q; simp only [Function.comp_apply]; ring
      rw [heq_fn]
      exact hnorm.neg
    refine hneg.congr_fderiv ?_
    ext w
    simp only [L, neg_apply, ContinuousLinearMap.comp_apply,
      toDual_apply_apply, one_smul, LinearMap.coe_toContinuousLinearMap']
    rw [inner_neg_left, inner_toEuclideanLin_eq_transpose, Matrix.transpose_transpose]
  have h2 : HasFDerivAt
      (fun q ↦ ⟪q, b xa⟫_ℝ + c xa + ⟪βa, ψ xa - q⟫_ℝ +
        (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa)
      (toDual ℝ (EuclideanSpace ℝ (Fin dx)) (b xa - βa)) pa := by
    have heq : (fun q ↦ ⟪q, b xa⟫_ℝ + c xa + ⟪βa, ψ xa - q⟫_ℝ +
        (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa) =
        fun q ↦ ⟪b xa - βa, q⟫_ℝ + (c xa + ⟪βa, ψ xa⟫_ℝ +
          (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa) := by
      ext q; rw [inner_sub_left, inner_sub_right, real_inner_comm q (b xa)]; ring
    rw [heq]
    exact ((innerSL ℝ (b xa - βa)).hasFDerivAt.add_const _).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have heq_all : (fun q ↦ foReducedHamiltonianDensity b G c S ψ βa xa q) =
      (fun q ↦ -(1 / 2 : ℝ) * ‖L q‖ ^ 2) +
        (fun q ↦ ⟪q, b xa⟫_ℝ + c xa + ⟪βa, ψ xa - q⟫_ℝ +
          (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa) := by
    ext q; simp [L, foReducedHamiltonianDensity_apply]; ring
  have hsum : HasGradientAt (fun q ↦ foReducedHamiltonianDensity b G c S ψ βa xa q)
      (-Matrix.toEuclideanLin (G xa) (Matrix.toEuclideanLin (G xa)ᵀ pa) + (b xa - βa)) pa := by
    rw [hasGradientAt_iff_hasFDerivAt, heq_all, map_add]; exact h1.add h2
  rw [hsum.gradient, foStateVel_apply]; abel

end FullyObservedControl

/-! ### 2. Ensemble Kalman--Bucy and Discrete-Time Mollified EnKF Data Assimilation -/

section DataAssimilation

variable {dx du dy : ℕ}

/-- Piecewise-linear continuous-time interpolation `\label{eq:obsc2}` of discrete observation
increments `ΔY k = Y_{(k+1)τ}† - Y_{kτ}†`:
`(∑ j ∈ Finset.range k, ΔY j) + ((t - k * τ) / τ) • ΔY k` with `k = Nat.floor (t / τ)`. -/
def piecewiseLinearObs (τ : ℝ) (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) (t : ℝ) :
    EuclideanSpace ℝ (Fin dy) :=
  (∑ j ∈ Finset.range (Nat.floor (t / τ)), ΔY j) +
    ((t - (Nat.floor (t / τ) : ℝ) * τ) / τ) • ΔY (Nat.floor (t / τ))

@[grind =]
theorem piecewiseLinearObs_apply (τ : ℝ) (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) (t : ℝ) :
    piecewiseLinearObs τ ΔY t =
      (∑ j ∈ Finset.range (Nat.floor (t / τ)), ΔY j) +
        ((t - (Nat.floor (t / τ) : ℝ) * τ) / τ) • ΔY (Nat.floor (t / τ)) := by
  rw [piecewiseLinearObs]

/-- Initial condition `Y_0† = 0` for `piecewiseLinearObs`. -/
theorem piecewiseLinearObs_zero (τ : ℝ) (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) :
    piecewiseLinearObs τ ΔY 0 = 0 := by
  simp [piecewiseLinearObs_apply]

/-- Evaluation of `piecewiseLinearObs` at grid knots `k * τ` for `0 < τ`. -/
theorem piecewiseLinearObs_nat_mul {τ : ℝ} (hτ : 0 < τ)
    (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) (k : ℕ) :
    piecewiseLinearObs τ ΔY ((k : ℝ) * τ) = ∑ j ∈ Finset.range k, ΔY j := by
  have hdiv : ((k : ℝ) * τ) / τ = (k : ℝ) := mul_div_cancel_right₀ _ hτ.ne'
  rw [piecewiseLinearObs_apply, hdiv, Nat.floor_natCast, sub_self, zero_div, zero_smul, add_zero]

private lemma floor_div_eq_on_Ico {τ : ℝ} (hτ : 0 < τ) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :
    Nat.floor (s / τ) = k := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg k) hτ.le
  rw [Nat.floor_eq_iff (div_nonneg (hk0.trans hs.1) hτ.le)]
  refine ⟨(le_div_iff₀ hτ).mpr hs.1, (div_lt_iff₀ hτ).mpr ?_⟩
  simpa [Nat.cast_add, Nat.cast_one] using hs.2

/-- **Piecewise differentiability of `\label{eq:obsc2}`**: for `0 < τ` and any `k : ℕ`, on the
open interval `Ioo (k * τ) ((k + 1) * τ)`, the time derivative of `piecewiseLinearObs τ ΔY` equals
`τ⁻¹ • ΔY k`. -/
theorem hasDerivAt_piecewiseLinearObs {τ : ℝ} (hτ : 0 < τ)
    (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :
    HasDerivAt (piecewiseLinearObs τ ΔY) (τ⁻¹ • ΔY k) t := by
  have hmem : Ioo ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ht
  have hev : (fun s ↦ (∑ j ∈ Finset.range k, ΔY j) + ((s - (k : ℝ) * τ) / τ) • ΔY k) =ᶠ[𝓝 t]
      piecewiseLinearObs τ ΔY := by
    filter_upwards [hmem] with s hs
    have hfl : Nat.floor (s / τ) = k := floor_div_eq_on_Ico hτ k ⟨hs.1.le, hs.2⟩
    rw [piecewiseLinearObs_apply, hfl]
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - (k : ℝ) * τ) / τ) τ⁻¹ t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const ((k : ℝ) * τ)).div_const τ
  have haff : HasDerivAt
      (fun s ↦ (∑ j ∈ Finset.range k, ΔY j) + ((s - (k : ℝ) * τ) / τ) • ΔY k)
      (τ⁻¹ • ΔY k) t := by
    simpa using (hlin.smul_const (ΔY k)).const_add (∑ j ∈ Finset.range k, ΔY j)
  exact haff.congr_of_eventuallyEq hev.symm

/-- **Continuity of `\label{eq:obsc2}`**: for `0 < τ`, `piecewiseLinearObs τ ΔY` is continuous on
`[0, ∞)`. -/
theorem continuousOn_piecewiseLinearObs_Ici {τ : ℝ} (hτ : 0 < τ)
    (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) :
    ContinuousOn (piecewiseLinearObs τ ΔY) (Ici (0 : ℝ)) := by
  intro t ht
  set k : ℕ := Nat.floor (t / τ)
  have hk_le : (k : ℝ) ≤ t / τ := Nat.floor_le (div_nonneg ht hτ.le)
  have hk_lt : t / τ < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / τ)
  have ht_lo : (k : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp hk_le
  have ht_hi : t < (((k + 1 : ℕ) : ℝ) * τ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hτ).mp hk_lt
  by_cases hlt : (k : ℝ) * τ < t
  · exact (hasDerivAt_piecewiseLinearObs hτ ΔY k ⟨hlt, ht_hi⟩).continuousAt.continuousWithinAt
  · have htk : t = (k : ℝ) * τ := le_antisymm (not_lt.mp hlt) ht_lo
    have hright : ContinuousWithinAt (piecewiseLinearObs τ ΔY) (Ici t) t := by
      have hnh : Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) ∈ 𝓝[≥] t := by
        rw [htk]
        exact Ico_mem_nhdsGE (by
          rw [Nat.cast_add, Nat.cast_one]
          nlinarith)
      have hev : (fun s ↦ (∑ j ∈ Finset.range k, ΔY j) + ((s - (k : ℝ) * τ) / τ) • ΔY k)
          =ᶠ[𝓝[≥] t] piecewiseLinearObs τ ΔY := by
        filter_upwards [hnh] with s hs
        rw [piecewiseLinearObs_apply, floor_div_eq_on_Ico hτ k hs]
      have hcont : ContinuousWithinAt
          (fun s ↦ (∑ j ∈ Finset.range k, ΔY j) + ((s - (k : ℝ) * τ) / τ) • ΔY k)
          (Ici t) t :=
        ((continuous_const.add (((continuous_id.sub continuous_const).div_const τ).smul
          continuous_const)).continuousAt).continuousWithinAt
      exact hcont.congr_of_eventuallyEq hev.symm
        (by rw [htk, piecewiseLinearObs_nat_mul hτ, sub_self, zero_div, zero_smul, add_zero])
    rcases eq_or_ne k 0 with hk0 | hk_pos
    · rw [hk0, Nat.cast_zero, zero_mul] at htk
      rwa [← htk]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_pos
      have hleft : ContinuousWithinAt (piecewiseLinearObs τ ΔY) (Iic t) t := by
        have hk_sub : (((k - 1 : ℕ) + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ := by
          rw [Nat.sub_add_cancel hk1]
        have heq_val : (∑ j ∈ Finset.range (k - 1), ΔY j) +
            ((t - ((k - 1 : ℕ) : ℝ) * τ) / τ) • ΔY (k - 1) = piecewiseLinearObs τ ΔY t := by
          have hsub : t - ((k - 1 : ℕ) : ℝ) * τ = τ := by
            rw [htk, Nat.cast_sub hk1, Nat.cast_one]
            ring
          rw [hsub, div_self hτ.ne', one_smul, htk, piecewiseLinearObs_nat_mul hτ]
          conv_rhs => rw [← Nat.sub_add_cancel hk1, Finset.sum_range_succ]
        have hnh : Ioc (((k - 1 : ℕ) : ℝ) * τ) t ∈ 𝓝[≤] t := by
          have hlt_prev : (((k - 1 : ℕ) : ℝ) * τ) < t := by
            rw [htk]
            have : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
              exact_mod_cast Nat.sub_lt hk1 Nat.one_pos
            exact mul_lt_mul_of_pos_right this hτ
          exact Ioc_mem_nhdsLE hlt_prev
        have hev : (fun s ↦ (∑ j ∈ Finset.range (k - 1), ΔY j) +
            ((s - ((k - 1 : ℕ) : ℝ) * τ) / τ) • ΔY (k - 1)) =ᶠ[𝓝[≤] t]
            piecewiseLinearObs τ ΔY := by
          filter_upwards [hnh] with s hs
          rcases eq_or_lt_of_le hs.2 with rfl | hst
          · exact heq_val
          · have hs' : s ∈ Ico (((k - 1 : ℕ) : ℝ) * τ) ((((k - 1 : ℕ) + 1 : ℕ) : ℝ) * τ) := by
              refine ⟨hs.1.le, ?_⟩
              rw [hk_sub, ← htk]
              exact hst
            rw [piecewiseLinearObs_apply, floor_div_eq_on_Ico hτ (k - 1) hs']
        have hcont : ContinuousWithinAt
            (fun s ↦ (∑ j ∈ Finset.range (k - 1), ΔY j) +
              ((s - ((k - 1 : ℕ) : ℝ) * τ) / τ) • ΔY (k - 1))
            (Iic t) t :=
          ((continuous_const.add (((continuous_id.sub continuous_const).div_const τ).smul
            continuous_const)).continuousAt).continuousWithinAt
        exact hcont.congr_of_eventuallyEq hev.symm heq_val.symm
      exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt

/-- Literal piecewise-linear observation formula from `\label{eq:obsc2}`
(`main_JCP_DT.tex:146-153`, `arXiv:2510.00937v3`):
`Y_t† = ∑ k ∈ Finset.Icc 1 k_*, ΔY k + ((t - k_* * τ) / τ) • ΔY k_*` with `k_* = ⌊t / τ⌋`, which
indexes completed-interval increments from `1` to `k_*` (`Finset.Icc 1 k_*`) rather than `0` to
`k_* - 1` (`Finset.range k_*`) as in `piecewiseLinearObs`. -/
def piecewiseLinearObsPaper (τ : ℝ) (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) (t : ℝ) :
    EuclideanSpace ℝ (Fin dy) :=
  (∑ j ∈ Finset.Icc 1 (Nat.floor (t / τ)), ΔY j) +
    ((t - (Nat.floor (t / τ) : ℝ) * τ) / τ) • ΔY (Nat.floor (t / τ))

@[grind =]
theorem piecewiseLinearObsPaper_apply (τ : ℝ) (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) (t : ℝ) :
    piecewiseLinearObsPaper τ ΔY t =
      (∑ j ∈ Finset.Icc 1 (Nat.floor (t / τ)), ΔY j) +
        ((t - (Nat.floor (t / τ) : ℝ) * τ) / τ) • ΔY (Nat.floor (t / τ)) := by
  rw [piecewiseLinearObsPaper]

/-- Evaluation of the literal display `piecewiseLinearObsPaper` at grid knots `k * τ` for
`0 < τ`. -/
theorem piecewiseLinearObsPaper_nat_mul {τ : ℝ} (hτ : 0 < τ)
    (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) (k : ℕ) :
    piecewiseLinearObsPaper τ ΔY ((k : ℝ) * τ) = ∑ j ∈ Finset.Icc 1 k, ΔY j := by
  have hdiv : ((k : ℝ) * τ) / τ = (k : ℝ) := mul_div_cancel_right₀ _ hτ.ne'
  rw [piecewiseLinearObsPaper_apply, hdiv, Nat.floor_natCast, sub_self, zero_div, zero_smul,
    add_zero]

/-- Exact knot discrepancy at `k * τ` (`0 < τ`) between the literal display `\label{eq:obsc2}`
(`main_JCP_DT.tex:146-153`, `arXiv:2510.00937v3`) and the continuous
repaired interpolation `piecewiseLinearObs`: `piecewiseLinearObsPaper` omits `ΔY 0` and includes
`ΔY k` prematurely, giving difference `ΔY k - ΔY 0`. -/
theorem piecewiseLinearObsPaper_sub_piecewiseLinearObs_nat_mul {τ : ℝ} (hτ : 0 < τ)
    (ΔY : ℕ → EuclideanSpace ℝ (Fin dy)) (k : ℕ) :
    piecewiseLinearObsPaper τ ΔY ((k : ℝ) * τ) - piecewiseLinearObs τ ΔY ((k : ℝ) * τ) =
      ΔY k - ΔY 0 := by
  rw [piecewiseLinearObsPaper_nat_mul hτ, piecewiseLinearObs_nat_mul hτ]
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 k) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Icc 1 k = Finset.range (k + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range]
    omega
  have hsum : ΔY 0 + ∑ j ∈ Finset.Icc 1 k, ΔY j = (∑ j ∈ Finset.range k, ΔY j) + ΔY k := by
    rw [← Finset.sum_singleton ΔY 0, ← Finset.sum_union hdisj, hunion, Finset.sum_range_succ]
  exact sub_eq_sub_iff_add_eq_add.mpr
    (by rw [add_comm (∑ j ∈ Finset.Icc 1 k, ΔY j), hsum, add_comm])

/-- **Non-degenerate counterexample to continuity of the literal `\label{eq:obsc2}` formula**
(`main_JCP_DT.tex:146-153`, `arXiv:2510.00937v3`): with `τ = 1`
and nonzero increments `ΔY 0 = single 0 1 ≠ 0`, `ΔY 1 = single 0 2 ≠ 0`, the literal formula
`piecewiseLinearObsPaper 1 ΔY t = t • ΔY 0 → ΔY 0` as `t → 1⁻`, whereas at `t = 1` it jumps to
`ΔY 1 ≠ ΔY 0`; hence `piecewiseLinearObsPaper 1 ΔY` fails to be continuous on `[0, ∞)`, while the
repaired `0`-indexed `piecewiseLinearObs 1 ΔY` is continuous on `[0, ∞)` by
`continuousOn_piecewiseLinearObs_Ici`. -/
theorem piecewiseLinearObsPaper_not_continuousOn_counterexample :
    ∃ ΔY : ℕ → EuclideanSpace ℝ (Fin 1),
      ΔY 0 ≠ 0 ∧ ΔY 1 ≠ 0 ∧
        ¬ ContinuousOn (piecewiseLinearObsPaper (dy := 1) 1 ΔY) (Ici (0 : ℝ)) ∧
        ContinuousOn (piecewiseLinearObs (dy := 1) 1 ΔY) (Ici (0 : ℝ)) := by
  let ΔY : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ EuclideanSpace.single (0 : Fin 1) ((k : ℝ) + 1)
  refine ⟨ΔY, ?_, ?_, ?_, continuousOn_piecewiseLinearObs_Ici zero_lt_one ΔY⟩
  · intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [ΔY] at hc
  · intro h1
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h1
    simp [ΔY] at hc
  · intro hcont
    have hcont1 : ContinuousAt (piecewiseLinearObsPaper (dy := 1) 1 ΔY) 1 :=
      (hcont 1 (by norm_num)).continuousAt (Ici_mem_nhds zero_lt_one)
    have htend1 : Tendsto (piecewiseLinearObsPaper (dy := 1) 1 ΔY) (𝓝[<] (1 : ℝ))
        (𝓝 (piecewiseLinearObsPaper (dy := 1) 1 ΔY 1)) :=
      hcont1.tendsto.mono_left nhdsWithin_le_nhds
    have hnh : Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT zero_lt_one
    have hev : (fun s : ℝ ↦ s • ΔY 0) =ᶠ[𝓝[<] (1 : ℝ)]
        piecewiseLinearObsPaper (dy := 1) 1 ΔY := by
      filter_upwards [hnh] with s hs
      have hfl : Nat.floor (s / (1 : ℝ)) = 0 := by
        rw [div_one]
        exact Nat.floor_eq_zero.mpr hs.2
      rw [piecewiseLinearObsPaper_apply, hfl]
      simp
    have htend0 : Tendsto (piecewiseLinearObsPaper (dy := 1) 1 ΔY) (𝓝[<] (1 : ℝ))
        (𝓝 (ΔY 0)) := by
      have hlin : Tendsto (fun s : ℝ ↦ s • ΔY 0) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) • ΔY 0)) :=
        ((continuous_id.smul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rw [one_smul] at hlin
      exact hlin.congr' hev
    have heq : piecewiseLinearObsPaper (dy := 1) 1 ΔY 1 = ΔY 0 :=
      tendsto_nhds_unique htend1 htend0
    have hval1 : piecewiseLinearObsPaper (dy := 1) 1 ΔY 1 = ΔY 1 := by
      simpa using piecewiseLinearObsPaper_nat_mul zero_lt_one ΔY 1
    rw [hval1] at heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [ΔY] at hc

/-- Mean-field ensemble Kalman--Bucy filter drift
`b(x) + G(x) u + C^{xh} R⁻¹ (ẏ† - (1 / 2) (h(x) + m^h))` from `\label{eq:EnKF}`. -/
def enkbfDrift (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (u : EuclideanSpace ℝ (Fin du))
    (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  twinControlledDrift b G u x +
    Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h x + mh))

@[grind =]
theorem enkbfDrift_apply (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : EuclideanSpace ℝ (Fin dy)) (u : EuclideanSpace ℝ (Fin du))
    (x : EuclideanSpace ℝ (Fin dx)) :
    enkbfDrift b G Cxh R h mh yDot u x =
      twinControlledDrift b G u x +
        Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h x + mh)) := by
  rw [enkbfDrift]

/-- Pathwise integral formulation of the mean-field EnKBF equation `\label{eq:EnKF}` on `[0, T]`. -/
def SolvesEnKBFOn (T : ℝ) (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (Shalf : Matrix (Fin dx) (Fin dx) ℝ)
    (Cxh : ℝ → Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yDot : ℝ → EuclideanSpace ℝ (Fin dy))
    (U : ℝ → EuclideanSpace ℝ (Fin du)) (B : ℝ → EuclideanSpace ℝ (Fin dx))
    (x₀ : EuclideanSpace ℝ (Fin dx)) (X : ℝ → EuclideanSpace ℝ (Fin dx)) : Prop :=
  ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    X t = x₀ + (∫ s in (0 : ℝ)..t, enkbfDrift b G (Cxh s) R h (mh s) (yDot s) (U s) (X s)) +
      Matrix.toEuclideanLin Shalf (B t - B 0)

@[grind =]
theorem solvesEnKBFOn_iff {T : ℝ} {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {Shalf : Matrix (Fin dx) (Fin dx) ℝ}
    {Cxh : ℝ → Matrix (Fin dx) (Fin dy) ℝ} {R : Matrix (Fin dy) (Fin dy) ℝ}
    {h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)}
    {mh yDot : ℝ → EuclideanSpace ℝ (Fin dy)}
    {U : ℝ → EuclideanSpace ℝ (Fin du)} {B : ℝ → EuclideanSpace ℝ (Fin dx)}
    {x₀ : EuclideanSpace ℝ (Fin dx)} {X : ℝ → EuclideanSpace ℝ (Fin dx)} :
    SolvesEnKBFOn T b G Shalf Cxh R h mh yDot U B x₀ X ↔
      ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
        X t = x₀ + (∫ s in (0 : ℝ)..t, enkbfDrift b G (Cxh s) R h (mh s) (yDot s) (U s) (X s)) +
          Matrix.toEuclideanLin Shalf (B t - B 0) := by
  rw [SolvesEnKBFOn]

/-- Non-vacuity witness for `SolvesEnKBFOn` with constant drift `v`, zero observation map,
constant gain `C₀`, constant innovation `y₀`, zero control, and linear Brownian path `t • w`. -/
theorem solvesEnKBFOn_linear_witness (T : ℝ) (v w x₀ : EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (Shalf : Matrix (Fin dx) (Fin dx) ℝ) (C₀ : Matrix (Fin dx) (Fin dy) ℝ)
    (R : Matrix (Fin dy) (Fin dy) ℝ) (y₀ : EuclideanSpace ℝ (Fin dy)) :
    SolvesEnKBFOn T (fun _ ↦ v) G Shalf (fun _ ↦ C₀) R (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ y₀) (fun _ ↦ 0) (fun t ↦ t • w) x₀
      (fun t ↦ x₀ + t • (v + Matrix.toEuclideanLin (C₀ * R⁻¹) y₀ +
        Matrix.toEuclideanLin Shalf w)) := by
  rw [solvesEnKBFOn_iff]
  refine ⟨(continuous_const.add (continuous_id.smul continuous_const)).continuousOn, fun t _ ↦ ?_⟩
  simp [enkbfDrift_apply, twinControlledDrift_apply, intervalIntegral.integral_const, smul_add,
    add_assoc]

/-- Pseudo-time vector field `C^{xh} R⁻¹ (Y_{t_n}† - (1 / 2) (h(x) + m^h))` governing the
discrete-time EnKF analysis jump from prior `X_{t_n}^-` to posterior `X_{t_n}^+` in
`\label{eq:mollied EnKF}`. -/
def mollifiedEnKFJumpVel (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yObs : EuclideanSpace ℝ (Fin dy)) (x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dx) :=
  Matrix.toEuclideanLin (Cxh * R⁻¹) (yObs - (1 / 2 : ℝ) • (h x + mh))

@[grind =]
theorem mollifiedEnKFJumpVel_apply (Cxh : Matrix (Fin dx) (Fin dy) ℝ)
    (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh yObs : EuclideanSpace ℝ (Fin dy)) (x : EuclideanSpace ℝ (Fin dx)) :
    mollifiedEnKFJumpVel Cxh R h mh yObs x =
      Matrix.toEuclideanLin (Cxh * R⁻¹) (yObs - (1 / 2 : ℝ) • (h x + mh)) := by
  rw [mollifiedEnKFJumpVel]

/-- Pseudo-time integral transition `X̃_τ = xMinus + ∫₀^τ mollifiedEnKFJumpVel ... (X̃_s) ds` on
`[0, 1]` from Section 2.1.2. -/
def SolvesMollifiedEnKFJumpOn (Cxh : ℝ → Matrix (Fin dx) (Fin dy) ℝ)
    (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (mh : ℝ → EuclideanSpace ℝ (Fin dy)) (yObs : EuclideanSpace ℝ (Fin dy))
    (xMinus : EuclideanSpace ℝ (Fin dx)) (Xtilde : ℝ → EuclideanSpace ℝ (Fin dx)) : Prop :=
  ContinuousOn Xtilde (Icc 0 1) ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
    Xtilde τ = xMinus + ∫ s in (0 : ℝ)..τ, mollifiedEnKFJumpVel (Cxh s) R h (mh s) yObs (Xtilde s)

@[grind =]
theorem solvesMollifiedEnKFJumpOn_iff {Cxh : ℝ → Matrix (Fin dx) (Fin dy) ℝ}
    {R : Matrix (Fin dy) (Fin dy) ℝ}
    {h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)}
    {mh : ℝ → EuclideanSpace ℝ (Fin dy)} {yObs : EuclideanSpace ℝ (Fin dy)}
    {xMinus : EuclideanSpace ℝ (Fin dx)} {Xtilde : ℝ → EuclideanSpace ℝ (Fin dx)} :
    SolvesMollifiedEnKFJumpOn Cxh R h mh yObs xMinus Xtilde ↔
      ContinuousOn Xtilde (Icc 0 1) ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
        Xtilde τ = xMinus +
          ∫ s in (0 : ℝ)..τ, mollifiedEnKFJumpVel (Cxh s) R h (mh s) yObs (Xtilde s) := by
  rw [SolvesMollifiedEnKFJumpOn]

/-- Non-vacuity witness for `SolvesMollifiedEnKFJumpOn` with constant gain `C₀`, zero observation
map, zero mean `mh`, and nonzero innovation `yObs`. -/
theorem solvesMollifiedEnKFJumpOn_linear_witness (C₀ : Matrix (Fin dx) (Fin dy) ℝ)
    (R : Matrix (Fin dy) (Fin dy) ℝ) (yObs : EuclideanSpace ℝ (Fin dy))
    (xMinus : EuclideanSpace ℝ (Fin dx)) :
    SolvesMollifiedEnKFJumpOn (fun _ ↦ C₀) R (fun _ ↦ 0) (fun _ ↦ 0) yObs xMinus
      (fun τ ↦ xMinus + τ • Matrix.toEuclideanLin (C₀ * R⁻¹) yObs) := by
  rw [solvesMollifiedEnKFJumpOn_iff]
  refine ⟨(continuous_const.add (continuous_id.smul continuous_const)).continuousOn, fun τ _ ↦ ?_⟩
  simp [mollifiedEnKFJumpVel_apply, intervalIntegral.integral_const]

/-- Integrating `mollifiedEnKFJumpVel` against any probability measure `π` with `∫ h dπ = mh`
collapses the centered innovation `(1 / 2) (h(x) + mh)` to `mh`. -/
theorem integral_mollifiedEnKFJumpVel_eq (Cxh : Matrix (Fin dx) (Fin dy) ℝ)
    (R : Matrix (Fin dy) (Fin dy) ℝ)
    {h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)}
    {π : Measure (EuclideanSpace ℝ (Fin dx))} [IsProbabilityMeasure π]
    (hh : Integrable h π) (yObs : EuclideanSpace ℝ (Fin dy)) :
    ∫ x, mollifiedEnKFJumpVel Cxh R h (lawObsMean h π) yObs x ∂π =
      Matrix.toEuclideanLin (Cxh * R⁻¹) (yObs - lawObsMean h π) := by
  let L : EuclideanSpace ℝ (Fin dy) →L[ℝ] EuclideanSpace ℝ (Fin dx) :=
    (Matrix.toEuclideanLin (Cxh * R⁻¹)).toContinuousLinearMap
  have hinner_int : Integrable (fun x ↦ yObs - (1 / 2 : ℝ) • (h x + lawObsMean h π)) π :=
    (integrable_const yObs).sub ((hh.add (integrable_const _)).smul (1 / 2 : ℝ))
  have hcomm : ∫ x, L (yObs - (1 / 2 : ℝ) • (h x + lawObsMean h π)) ∂π =
      L (∫ x, (yObs - (1 / 2 : ℝ) • (h x + lawObsMean h π)) ∂π) :=
    L.integral_comp_comm hinner_int
  change ∫ x, L (yObs - (1 / 2 : ℝ) • (h x + lawObsMean h π)) ∂π =
    L (yObs - lawObsMean h π)
  rw [hcomm]
  congr 1
  have h1 : ∫ x, (yObs - (1 / 2 : ℝ) • (h x + lawObsMean h π)) ∂π =
      (∫ _, yObs ∂π) - ∫ x, (1 / 2 : ℝ) • (h x + lawObsMean h π) ∂π :=
    integral_sub (integrable_const yObs) ((hh.add (integrable_const _)).smul (1 / 2 : ℝ))
  have h2 : ∫ x, (1 / 2 : ℝ) • (h x + lawObsMean h π) ∂π =
      (1 / 2 : ℝ) • ((∫ x, h x ∂π) + ∫ _, lawObsMean h π ∂π) := by
    rw [integral_smul, integral_add hh (integrable_const _)]
  have hmean : ∫ x, h x ∂π = lawObsMean h π := by rw [lawObsMean_apply]
  rw [h1, h2, hmean, integral_const, integral_const, probReal_univ, one_smul, one_smul]
  module

end DataAssimilation

end Papers.arxiv_2510_00937
