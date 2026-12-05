module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Izzo, Sebastien Origer, Giacomo
   Acciarini, Francesco Biscani, "High-order expansion of Neural Ordinary Differential Equations
   flows", arXiv:2504.08769 (v1), https://arxiv.org/abs/2504.08769v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Dynamics.Flow.TimeDependent
public import TauCeti.Dynamics.Flow.Variational
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.ProjIcc

/-!
# Adjoint Sensitivity and Data-Driven NeuralODE Training

This module formalizes the continuous-time adjoint sensitivity method for training parameterized
ordinary differential equations on observational trajectory data, under standard Lean axioms.

Given a vector field `f(x, \theta, t)` on Euclidean coordinate space, the observational
squared-norm prediction loss for a single transition is `\|x_f - x_{\mathrm{obs}}\|^2`, and
the dataset loss averages this over `N` observation segments. The augmented backward adjoint ODE
evolves the state adjoint `a(t)` and parameter sensitivity `lambda(t)` backward from terminal
conditions `a(t_1) = 2 (x(t_1) - x_{\mathrm{obs}})` and `lambda(t_1) = 0`. Inner-product
conservation laws pair `a(t)` and `lambda(t)` with the forward state and parameter variational
sensitivities `S_x(t)` and `S_\theta(t)`, yielding exact state and parameter loss gradients at
the initial time `t_0`. Existence and uniqueness of the backward adjoint trajectory hold for any
jointly `C^1` vector field along a continuous forward trajectory, and the variational equations
connect directly to `TauCeti.timeDependentFlow`.

## Main declarations

* `stepPredLoss`, `datasetPredLoss`, `terminalAdjoint`: observational squared-norm losses and
  terminal adjoint state, with `hasFDerivAt_stepPredLoss_left`.
* `stateJacobian`, `paramJacobian`, `adjointStateRhs`, `adjointParamRhs`,
  `IsAdjointTrajectoryOn`: the augmented backward adjoint ODE system.
* `hasDerivAt_inner_adjoint_stateSensitivity`, `inner_adjoint_init_eq_terminal_stateSensitivity`,
  `hasDerivAt_inner_adjoint_paramSensitivity_add_lam`,
  `inner_adjoint_lam_init_eq_terminal_paramSensitivity`, `adjoint_lam_init_eq_integral`:
  adjoint conservation laws and integral representation.
* `extendedParamField`, `paramFlow`, `contDiff_paramFlow`, `hasDerivAt_fderiv_paramFlow_state`,
  `hasDerivAt_fderiv_paramFlow_param`: parameterized flow and variational equations via
  `TauCeti.timeDependentFlow` and `TauCeti.hasDerivAt_fderiv_timeDependentFlow`.
* `exists_adjoint_of_trajectory`, `exists_isAdjointTrajectoryOn_paramFlow`,
  `IsAdjointTrajectoryOn.eqOn_of_lipschitz`: existence and uniqueness of the backward adjoint
  system.
* `adjoint_initial_eq_stepPredLoss_state_gradient`,
  `adjoint_lambda_eq_stepPredLoss_param_gradient`,
  `datasetPredLoss_param_gradient_eq_mean_adjoint`: exact loss gradient theorems.

## Source correspondence

Formalizes `Methods: Data-driven training` (`main.tex`,
lines 403-432, including Eq. (6) (`eq:aug_adjoint`)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2504_08769

/-! ### Observational prediction loss and terminal adjoint -/

/-- The squared Euclidean prediction loss `‖x_f - x_obs‖ ^ 2` for a single step. -/
def stepPredLoss {n : ℕ} (x_f x_obs : TauCeti.CoordinateSpace n) : ℝ :=
  ‖x_f - x_obs‖ ^ 2

theorem stepPredLoss_def {n : ℕ} (x_f x_obs : TauCeti.CoordinateSpace n) :
    stepPredLoss x_f x_obs = ‖x_f - x_obs‖ ^ 2 := rfl

/-- Nonnegativity of `stepPredLoss`. -/
theorem stepPredLoss_nonneg {n : ℕ} (x_f x_obs : TauCeti.CoordinateSpace n) :
    0 ≤ stepPredLoss x_f x_obs := sq_nonneg _

/-- `stepPredLoss x_f x_obs` vanishes iff the predicted state equals `x_obs`. -/
@[simp, grind =]
theorem stepPredLoss_eq_zero_iff {n : ℕ} (x_f x_obs : TauCeti.CoordinateSpace n) :
    stepPredLoss x_f x_obs = 0 ↔ x_f = x_obs := by
  simp [stepPredLoss_def, sub_eq_zero]

/-- `stepPredLoss` vanishes when the predicted and observed states coincide. -/
@[simp, grind =]
theorem stepPredLoss_self {n : ℕ} (x : TauCeti.CoordinateSpace n) :
    stepPredLoss x x = 0 := by simp

/-- The mean squared prediction loss `(N : ℝ)⁻¹ * ∑ i, stepPredLoss (propMap i θ) (x_obs i)`
across `N` transition segments. -/
def datasetPredLoss {n p N : ℕ}
    (propMap : Fin N → TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x_obs : Fin N → TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, stepPredLoss (propMap i θ) (x_obs i)

theorem datasetPredLoss_def {n p N : ℕ}
    (propMap : Fin N → TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x_obs : Fin N → TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    datasetPredLoss propMap x_obs θ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, stepPredLoss (propMap i θ) (x_obs i) := rfl

/-- Nonnegativity of `datasetPredLoss`. -/
theorem datasetPredLoss_nonneg {n p N : ℕ}
    (propMap : Fin N → TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x_obs : Fin N → TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    0 ≤ datasetPredLoss propMap x_obs θ :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ stepPredLoss_nonneg _ _)

/-- `datasetPredLoss` vanishes trivially when there are `0` sample segments. -/
@[simp, grind =]
theorem datasetPredLoss_zero_samples {n p : ℕ}
    (propMap : Fin 0 → TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x_obs : Fin 0 → TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    datasetPredLoss propMap x_obs θ = 0 := by simp [datasetPredLoss_def]

/-- For `N > 0`, `datasetPredLoss` vanishes iff every segment matches its observation. -/
@[simp, grind =]
theorem datasetPredLoss_eq_zero_iff {n p N : ℕ} (hN : 0 < N)
    (propMap : Fin N → TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x_obs : Fin N → TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    datasetPredLoss propMap x_obs θ = 0 ↔ ∀ i : Fin N, propMap i θ = x_obs i := by
  have hNne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hN.ne')
  rw [datasetPredLoss_def, mul_eq_zero, or_iff_right hNne,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ stepPredLoss_nonneg _ _]
  simp

/-- The terminal adjoint vector `2 • (x_f - x_obs)` associated with `stepPredLoss`. -/
def terminalAdjoint {n : ℕ} (x_f x_obs : TauCeti.CoordinateSpace n) :
    TauCeti.CoordinateSpace n :=
  (2 : ℝ) • (x_f - x_obs)

theorem terminalAdjoint_def {n : ℕ} (x_f x_obs : TauCeti.CoordinateSpace n) :
    terminalAdjoint x_f x_obs = (2 : ℝ) • (x_f - x_obs) := rfl

/-- `terminalAdjoint x x = 0` when the terminal state matches the observation. -/
@[simp, grind =]
theorem terminalAdjoint_self {n : ℕ} (x : TauCeti.CoordinateSpace n) :
    terminalAdjoint x x = 0 := by simp [terminalAdjoint_def]

/-- `terminalAdjoint x_f x_obs = 0` iff `x_f = x_obs`. -/
@[simp, grind =]
theorem terminalAdjoint_eq_zero_iff {n : ℕ} (x_f x_obs : TauCeti.CoordinateSpace n) :
    terminalAdjoint x_f x_obs = 0 ↔ x_f = x_obs := by
  simp [terminalAdjoint_def, sub_eq_zero]

/-- The Fréchet derivative of `y ↦ stepPredLoss y x_obs` at `x_f` is
`innerSL ℝ (terminalAdjoint x_f x_obs)`. -/
theorem hasFDerivAt_stepPredLoss_left {n : ℕ} (x_f x_obs : TauCeti.CoordinateSpace n) :
    HasFDerivAt (fun y ↦ stepPredLoss y x_obs) (innerSL ℝ (terminalAdjoint x_f x_obs)) x_f := by
  have hdiff : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ ‖y - x_obs‖ ^ 2)
      (2 • (innerSL ℝ (x_f - x_obs)).comp (ContinuousLinearMap.id ℝ _)) x_f :=
    ((hasFDerivAt_id x_f).sub_const x_obs).norm_sq
  refine hdiff.congr_fderiv ?_
  ext1 v
  simp [terminalAdjoint_def, two_smul]

/-- The Fréchet derivative of `datasetPredLoss` when each segment map `propMap i` is
differentiable at `θ`. -/
theorem hasFDerivAt_datasetPredLoss {n p N : ℕ}
    (propMap : Fin N → TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x_obs : Fin N → TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (J : Fin N → TauCeti.CoordinateSpace p →L[ℝ] TauCeti.CoordinateSpace n)
    (hJ : ∀ i : Fin N, HasFDerivAt (propMap i) (J i) θ) :
    HasFDerivAt (datasetPredLoss propMap x_obs)
      (innerSL ℝ ((N : ℝ)⁻¹ • ∑ i : Fin N,
        (J i).adjoint (terminalAdjoint (propMap i θ) (x_obs i)))) θ := by
  have hterm (i : Fin N) : HasFDerivAt (fun q ↦ stepPredLoss (propMap i q) (x_obs i))
      (innerSL ℝ ((J i).adjoint (terminalAdjoint (propMap i θ) (x_obs i)))) θ :=
    ((hasFDerivAt_stepPredLoss_left (propMap i θ) (x_obs i)).comp θ (hJ i)).congr_fderiv
      (ContinuousLinearMap.innerSL_apply_comp _ _)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_smul (N : ℝ)⁻¹
  refine hsum.congr_fderiv ?_
  ext1 w
  simp

/-! ### Augmented backward adjoint ODE system -/

section AdjointODE

variable {n p : ℕ}
  (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n)

/-- The spatial Jacobian `D_x f(x, θ, t)` as a continuous linear map. -/
def stateJacobian (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n :=
  fderiv ℝ (fun y ↦ f y θ t) x

theorem stateJacobian_def (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) : stateJacobian f x θ t = fderiv ℝ (fun y ↦ f y θ t) x := rfl

/-- The parameter Jacobian `D_θ f(x, θ, t)` as a continuous linear map. -/
def paramJacobian (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    TauCeti.CoordinateSpace p →L[ℝ] TauCeti.CoordinateSpace n :=
  fderiv ℝ (fun q ↦ f x q t) θ

theorem paramJacobian_def (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) : paramJacobian f x θ t = fderiv ℝ (fun q ↦ f x q t) θ := rfl

/-- The right-hand side `-(D_x f(x, θ, t))† a` of the state adjoint ODE. -/
def adjointStateRhs (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ)
    (a : TauCeti.CoordinateSpace n) : TauCeti.CoordinateSpace n :=
  -((stateJacobian f x θ t).adjoint a)

theorem adjointStateRhs_def (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) (a : TauCeti.CoordinateSpace n) :
    adjointStateRhs f x θ t a = -((stateJacobian f x θ t).adjoint a) := rfl

/-- `adjointStateRhs` vanishes at `a = 0`. -/
@[simp, grind =]
theorem adjointStateRhs_zero (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) : adjointStateRhs f x θ t 0 = 0 := by simp [adjointStateRhs_def]

/-- `adjointStateRhs` commutes with negation in the adjoint argument. -/
@[simp, grind =]
theorem adjointStateRhs_neg (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) (a : TauCeti.CoordinateSpace n) :
    adjointStateRhs f x θ t (-a) = -adjointStateRhs f x θ t a := by simp [adjointStateRhs_def]

/-- Inner-product duality relating `adjointStateRhs` to `stateJacobian`. -/
@[simp, grind =]
theorem inner_adjointStateRhs_left (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) (a v : TauCeti.CoordinateSpace n) :
    ⟪adjointStateRhs f x θ t a, v⟫_ℝ = -⟪a, stateJacobian f x θ t v⟫_ℝ := by
  rw [adjointStateRhs_def, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

/-- The right-hand side `-(D_θ f(x, θ, t))† a` of the parameter adjoint ODE. -/
def adjointParamRhs (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ)
    (a : TauCeti.CoordinateSpace n) : TauCeti.CoordinateSpace p :=
  -((paramJacobian f x θ t).adjoint a)

theorem adjointParamRhs_def (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) (a : TauCeti.CoordinateSpace n) :
    adjointParamRhs f x θ t a = -((paramJacobian f x θ t).adjoint a) := rfl

/-- `adjointParamRhs` vanishes at `a = 0`. -/
@[simp, grind =]
theorem adjointParamRhs_zero (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) : adjointParamRhs f x θ t 0 = 0 := by simp [adjointParamRhs_def]

/-- `adjointParamRhs` commutes with negation in the adjoint argument. -/
@[simp, grind =]
theorem adjointParamRhs_neg (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) (a : TauCeti.CoordinateSpace n) :
    adjointParamRhs f x θ t (-a) = -adjointParamRhs f x θ t a := by simp [adjointParamRhs_def]

/-- Inner-product duality relating `adjointParamRhs` to `paramJacobian`. -/
@[simp, grind =]
theorem inner_adjointParamRhs_left (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (t : ℝ) (a : TauCeti.CoordinateSpace n) (w : TauCeti.CoordinateSpace p) :
    ⟪adjointParamRhs f x θ t a, w⟫_ℝ = -⟪a, paramJacobian f x θ t w⟫_ℝ := by
  rw [adjointParamRhs_def, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

/-- Predicate expressing that `(x, a, lam)` solves the augmented forward-backward adjoint ODE
system on `Set.uIcc t₀ t₁` with initial state `x(t₀) = x_init` and terminal adjoint conditions
`a(t₁) = terminalAdjoint (x t₁) x_obs`, `lam(t₁) = 0`. -/
structure IsAdjointTrajectoryOn (θ : TauCeti.CoordinateSpace p) (t₀ t₁ : ℝ)
    (x_init x_obs : TauCeti.CoordinateSpace n)
    (x a : ℝ → TauCeti.CoordinateSpace n) (lam : ℝ → TauCeti.CoordinateSpace p) : Prop where
  /-- Initial state condition `x t₀ = x_init`. -/
  x_init_eq : x t₀ = x_init
  /-- Forward state ODE `x' t = f (x t) θ t` everywhere on `Set.uIcc t₀ t₁`. -/
  x_hasDerivAt : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt x (f (x t) θ t) t
  /-- Terminal state-adjoint boundary condition `a t₁ = terminalAdjoint (x t₁) x_obs`. -/
  a_terminal_eq : a t₁ = terminalAdjoint (x t₁) x_obs
  /-- Backward state-adjoint ODE `a' t = -(D_x f)† a(t)` everywhere on `Set.uIcc t₀ t₁`. -/
  a_hasDerivAt : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt a (adjointStateRhs f (x t) θ t (a t)) t
  /-- Terminal parameter-adjoint boundary condition `lam t₁ = 0`. -/
  lam_terminal_eq : lam t₁ = 0
  /-- Backward parameter-adjoint ODE `lam' t = -(D_θ f)† a(t)` everywhere on `Set.uIcc t₀ t₁`. -/
  lam_hasDerivAt : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt lam (adjointParamRhs f (x t) θ t (a t)) t

/-- Characterization of `IsAdjointTrajectoryOn` as the conjunction of its six ODE and boundary
conditions. -/
theorem isAdjointTrajectoryOn_iff (θ : TauCeti.CoordinateSpace p) (t₀ t₁ : ℝ)
    (x_init x_obs : TauCeti.CoordinateSpace n)
    (x a : ℝ → TauCeti.CoordinateSpace n) (lam : ℝ → TauCeti.CoordinateSpace p) :
    IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam ↔
      x t₀ = x_init ∧
      (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt x (f (x t) θ t) t) ∧
      a t₁ = terminalAdjoint (x t₁) x_obs ∧
      (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt a (adjointStateRhs f (x t) θ t (a t)) t) ∧
      lam t₁ = 0 ∧
      (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt lam (adjointParamRhs f (x t) θ t (a t)) t) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

end AdjointODE

section Conservation

variable {n p : ℕ}
  {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
  {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
  {x a : ℝ → TauCeti.CoordinateSpace n} {lam : ℝ → TauCeti.CoordinateSpace p}

/-- Continuity of the forward trajectory `x` on `Set.uIcc t₀ t₁`. -/
theorem IsAdjointTrajectoryOn.continuousOn_x
    (h : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam) :
    ContinuousOn x (Set.uIcc t₀ t₁) := HasDerivAt.continuousOn h.x_hasDerivAt

/-- Continuity of the state adjoint `a` on `Set.uIcc t₀ t₁`. -/
theorem IsAdjointTrajectoryOn.continuousOn_a
    (h : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam) :
    ContinuousOn a (Set.uIcc t₀ t₁) := HasDerivAt.continuousOn h.a_hasDerivAt

/-- Continuity of the parameter adjoint `lam` on `Set.uIcc t₀ t₁`. -/
theorem IsAdjointTrajectoryOn.continuousOn_lam
    (h : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam) :
    ContinuousOn lam (Set.uIcc t₀ t₁) := HasDerivAt.continuousOn h.lam_hasDerivAt

/-! ### Adjoint conservation laws and integral representation -/

/-- Along an adjoint trajectory and a solution `S_x` of the state variational equation, the
inner-product pairing `t ↦ ⟪a t, S_x t v⟫_ℝ` has zero derivative everywhere on `Set.uIcc t₀ t₁`. -/
theorem hasDerivAt_inner_adjoint_stateSensitivity
    (hadj : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam)
    {S_x : ℝ → (TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)}
    (hS_x : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt S_x ((stateJacobian f (x t) θ t).comp (S_x t)) t)
    (v : TauCeti.CoordinateSpace n) {t : ℝ} (ht : t ∈ Set.uIcc t₀ t₁) :
    HasDerivAt (fun s ↦ ⟪a s, S_x s v⟫_ℝ) 0 t := by
  have ha := hadj.a_hasDerivAt t ht
  have hSv : HasDerivAt (fun s ↦ S_x s v) ((stateJacobian f (x t) θ t).comp (S_x t) v) t := by
    simpa using (hS_x t ht).clm_apply (hasDerivAt_const t v)
  refine (ha.inner ℝ hSv).congr_deriv ?_
  simp

/-- State sensitivity conservation law: `⟪a t₀, v⟫_ℝ = ⟪terminalAdjoint (x t₁) x_obs, S_x t₁ v⟫_ℝ`
whenever `S_x t₀ = id` and `S_x' = stateJacobian ∘L S_x` on `Set.uIcc t₀ t₁`. -/
theorem inner_adjoint_init_eq_terminal_stateSensitivity
    (hadj : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam)
    {S_x : ℝ → (TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)}
    (hS_init : S_x t₀ = ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace n))
    (hS_x : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt S_x ((stateJacobian f (x t) θ t).comp (S_x t)) t)
    (v : TauCeti.CoordinateSpace n) :
    ⟪a t₀, v⟫_ℝ = ⟪terminalAdjoint (x t₁) x_obs, S_x t₁ v⟫_ℝ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_inner_adjoint_stateSensitivity hadj hS_x v ht) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, hadj.a_terminal_eq, hS_init,
    ContinuousLinearMap.id_apply] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- Along an adjoint trajectory and a solution `S_θ` of the parameter variational equation,
`t ↦ ⟪a t, S_θ t w⟫_ℝ + ⟪lam t, w⟫_ℝ` has zero derivative everywhere on `Set.uIcc t₀ t₁`. -/
theorem hasDerivAt_inner_adjoint_paramSensitivity_add_lam
    (hadj : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam)
    {S_θ : ℝ → (TauCeti.CoordinateSpace p →L[ℝ] TauCeti.CoordinateSpace n)}
    (hS_θ : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt S_θ ((stateJacobian f (x t) θ t).comp (S_θ t) + paramJacobian f (x t) θ t) t)
    (w : TauCeti.CoordinateSpace p) {t : ℝ} (ht : t ∈ Set.uIcc t₀ t₁) :
    HasDerivAt (fun s ↦ ⟪a s, S_θ s w⟫_ℝ + ⟪lam s, w⟫_ℝ) 0 t := by
  have ha := hadj.a_hasDerivAt t ht
  have hSw : HasDerivAt (fun s ↦ S_θ s w)
      ((stateJacobian f (x t) θ t).comp (S_θ t) w + paramJacobian f (x t) θ t w) t := by
    simpa using (hS_θ t ht).clm_apply (hasDerivAt_const t w)
  have hlam : HasDerivAt (fun s ↦ ⟪lam s, w⟫_ℝ) ⟪adjointParamRhs f (x t) θ t (a t), w⟫_ℝ t := by
    simpa using (hadj.lam_hasDerivAt t ht).inner ℝ (hasDerivAt_const t w)
  refine ((ha.inner ℝ hSw).add hlam).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, inner_add_right, inner_adjointStateRhs_left,
    inner_adjointParamRhs_left]
  ring

/-- Parameter sensitivity conservation law:
`⟪lam t₀, w⟫_ℝ = ⟪terminalAdjoint (x t₁) x_obs, S_θ t₁ w⟫_ℝ` whenever `S_θ t₀ = 0` and
`S_θ' = stateJacobian ∘L S_θ + paramJacobian` on `Set.uIcc t₀ t₁`. -/
theorem inner_adjoint_lam_init_eq_terminal_paramSensitivity
    (hadj : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam)
    {S_θ : ℝ → (TauCeti.CoordinateSpace p →L[ℝ] TauCeti.CoordinateSpace n)}
    (hS_init : S_θ t₀ = 0)
    (hS_θ : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt S_θ ((stateJacobian f (x t) θ t).comp (S_θ t) + paramJacobian f (x t) θ t) t)
    (w : TauCeti.CoordinateSpace p) :
    ⟪lam t₀, w⟫_ℝ = ⟪terminalAdjoint (x t₁) x_obs, S_θ t₁ w⟫_ℝ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_inner_adjoint_paramSensitivity_add_lam hadj hS_θ w ht)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, hadj.a_terminal_eq, hadj.lam_terminal_eq, hS_init,
    zero_apply, inner_zero_right, inner_zero_left, add_zero, zero_add] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- Integral representation of the initial parameter adjoint `lam t₀`. -/
theorem adjoint_lam_init_eq_integral
    (hadj : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam)
    (hint : IntervalIntegrable (fun t ↦ (paramJacobian f (x t) θ t).adjoint (a t))
      volume t₀ t₁) :
    lam t₀ = ∫ t in t₀..t₁, (paramJacobian f (x t) θ t).adjoint (a t) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hadj.lam_hasDerivAt hint.neg
  simp only [adjointParamRhs_def, intervalIntegral.integral_neg, hadj.lam_terminal_eq, zero_sub]
    at h
  exact neg_inj.mp h.symm

end Conservation

/-! ### Jointly `C¹` Jacobian continuity and parameterized flow -/

private def stateDir {n p : ℕ} :
    TauCeti.CoordinateSpace n →L[ℝ] (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ :=
  (ContinuousLinearMap.inl ℝ (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).comp
    (ContinuousLinearMap.inl ℝ (TauCeti.CoordinateSpace n) (TauCeti.CoordinateSpace p))

private def paramDir {n p : ℕ} :
    TauCeti.CoordinateSpace p →L[ℝ] (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ :=
  (ContinuousLinearMap.inl ℝ (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).comp
    (ContinuousLinearMap.inr ℝ (TauCeti.CoordinateSpace n) (TauCeti.CoordinateSpace p))

/-- Joint continuity of `stateJacobian` for a jointly `C¹` vector field. -/
theorem continuous_stateJacobian {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2) :
    Continuous fun q : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
      stateJacobian f q.1.1 q.1.2 q.2 := by
  have hderiv (q : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) :
      stateJacobian f q.1.1 q.1.2 q.2 =
        (fderiv ℝ (fun r : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
          f r.1.1 r.1.2 r.2) q).comp stateDir := by
    have h1 := (hf.differentiable one_ne_zero q).hasFDerivAt
    have h2 : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ ((y, q.1.2), q.2))
        stateDir q.1.1 :=
      (((hasFDerivAt_id q.1.1).prodMk (hasFDerivAt_const q.1.2 q.1.1)).prodMk
        (hasFDerivAt_const q.2 q.1.1)).congr_fderiv (by ext <;> simp [stateDir])
    exact (h1.comp q.1.1 h2).fderiv
  exact ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const).congr
    fun q ↦ (hderiv q).symm

/-- Joint continuity of `paramJacobian` for a jointly `C¹` vector field. -/
theorem continuous_paramJacobian {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2) :
    Continuous fun q : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
      paramJacobian f q.1.1 q.1.2 q.2 := by
  have hderiv (q : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) :
      paramJacobian f q.1.1 q.1.2 q.2 =
        (fderiv ℝ (fun r : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
          f r.1.1 r.1.2 r.2) q).comp paramDir := by
    have h1 := (hf.differentiable one_ne_zero q).hasFDerivAt
    have h2 : HasFDerivAt (fun r : TauCeti.CoordinateSpace p ↦ ((q.1.1, r), q.2))
        paramDir q.1.2 :=
      (((hasFDerivAt_const q.1.1 q.1.2).prodMk (hasFDerivAt_id q.1.2)).prodMk
        (hasFDerivAt_const q.2 q.1.2)).congr_fderiv (by ext <;> simp [paramDir])
    exact (h1.comp q.1.2 h2).fderiv
  exact ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const).congr
    fun q ↦ (hderiv q).symm

/-- Integral representation of `lam t₀` under joint `C¹` regularity of `f`. -/
theorem adjoint_lam_init_eq_integral_of_contDiff {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
    {x a : ℝ → TauCeti.CoordinateSpace n} {lam : ℝ → TauCeti.CoordinateSpace p}
    (hadj : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam) :
    lam t₀ = ∫ t in t₀..t₁, (paramJacobian f (x t) θ t).adjoint (a t) := by
  have hpj : ContinuousOn (fun t ↦ (paramJacobian f (x t) θ t).adjoint) (Set.uIcc t₀ t₁) :=
    (ContinuousLinearMap.adjoint.continuous.comp (continuous_paramJacobian hf)).comp_continuousOn
      ((hadj.continuousOn_x.prodMk continuousOn_const).prodMk continuousOn_id)
  exact adjoint_lam_init_eq_integral hadj (hpj.clm_apply hadj.continuousOn_a).intervalIntegrable

/-- The extended state-parameter time-dependent vector field `(x, θ) ↦ (f x θ t, 0)`. -/
def extendedParamField {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n) :
    ℝ → (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) →
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) :=
  fun t z ↦ (f z.1 z.2 t, 0)

theorem extendedParamField_def {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n) :
    extendedParamField f = fun t z ↦ (f z.1 z.2 t, 0) := rfl

/-- Component evaluation of `extendedParamField`. -/
@[simp, grind =]
theorem extendedParamField_apply {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n)
    (t : ℝ) (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    extendedParamField f t (x, θ) = (f x θ t, 0) := rfl

/-- The parameterized flow `paramFlow f hv s t x₀ θ` induced by `TauCeti.timeDependentFlow`
on the extended state-parameter vector field `extendedParamField f`. -/
def paramFlow {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n)
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    TauCeti.CoordinateSpace n :=
  (TauCeti.timeDependentFlow (extendedParamField f) hv s t (x₀, θ)).1

theorem paramFlow_def {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n)
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    paramFlow f hv s t x₀ θ =
      (TauCeti.timeDependentFlow (extendedParamField f) hv s t (x₀, θ)).1 := rfl

section ParamFlow

variable {n p : ℕ}
  {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
  {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))

/-- At the initial time `s`, `paramFlow f hv s s x₀ θ` returns `x₀`. -/
@[simp, grind =]
theorem paramFlow_self (s : ℝ) (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    paramFlow f hv s s x₀ θ = x₀ := by simp [paramFlow_def]

/-- The augmented parameter component remains constant at `θ` along `extendedParamField`. -/
@[simp, grind =]
theorem snd_timeDependentFlow_extendedParamField (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    (TauCeti.timeDependentFlow (extendedParamField f) hv s t (x₀, θ)).2 = θ := by
  let γ : ℝ → TauCeti.CoordinateSpace p := fun u ↦
    (TauCeti.timeDependentFlow (extendedParamField f) hv s u (x₀, θ)).2
  have hderiv (u : ℝ) : HasDerivAt γ 0 u := by
    have hf :=
      (TauCeti.hasDerivAt_timeDependentFlow (extendedParamField f) hv s u (x₀, θ)).hasFDerivAt
    simpa [γ, extendedParamField] using hf.snd.hasDerivAt
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) t s
  simpa [γ] using hconst

/-- Product decomposition of the extended `timeDependentFlow` as `(paramFlow f hv s t x₀ θ, θ)`.
-/
theorem timeDependentFlow_extendedParamField_eq (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    TauCeti.timeDependentFlow (extendedParamField f) hv s t (x₀, θ) =
      (paramFlow f hv s t x₀ θ, θ) :=
  Prod.ext rfl (snd_timeDependentFlow_extendedParamField hv s t x₀ θ)

/-- Semigroup / cocycle composition law for `paramFlow` in time. -/
@[simp]
theorem paramFlow_trans (r s t : ℝ) (x₀ : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    paramFlow f hv s t (paramFlow f hv r s x₀ θ) θ = paramFlow f hv r t x₀ θ := by
  conv_lhs =>
    rw [paramFlow_def, ← timeDependentFlow_extendedParamField_eq hv r s x₀ θ,
      TauCeti.timeDependentFlow_trans]
  rfl

/-- Each trajectory of `paramFlow` satisfies the forward ODE `x'(t) = f(x(t), θ, t)`. -/
theorem hasDerivAt_paramFlow (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    HasDerivAt (fun u ↦ paramFlow f hv s u x₀ θ) (f (paramFlow f hv s t x₀ θ) θ t) t := by
  have hflow := TauCeti.hasDerivAt_timeDependentFlow (extendedParamField f) hv s t (x₀, θ)
  have hfst := hflow.hasFDerivAt.fst.hasDerivAt
  simpa [timeDependentFlow_extendedParamField_eq, extendedParamField_apply] using hfst

/-- At `t = t₀`, the state Jacobian of `paramFlow` is the identity map. -/
theorem fderiv_paramFlow_state_self (t₀ : ℝ) (x_init : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    fderiv ℝ (fun x₀ ↦ paramFlow f hv t₀ t₀ x₀ θ) x_init =
      ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace n) := by
  have h : (fun x₀ ↦ paramFlow f hv t₀ t₀ x₀ θ) = id := funext fun x₀ ↦ paramFlow_self hv t₀ x₀ θ
  rw [h, fderiv_id]

/-- At `t = t₀`, the parameter Jacobian of `paramFlow` is zero. -/
theorem fderiv_paramFlow_param_self (t₀ : ℝ) (x_init : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    fderiv ℝ (fun q ↦ paramFlow f hv t₀ t₀ x_init q) θ = 0 := by
  have h : (fun q ↦ paramFlow f hv t₀ t₀ x_init q) = fun _ ↦ x_init :=
    funext fun q ↦ paramFlow_self hv t₀ x_init q
  rw [h]
  simp

private theorem contDiff_extendedParamField {k : ℕ}
    (hf : ContDiff ℝ (k + 1) fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2) :
    ContDiff ℝ (k + 1) fun q : ℝ × (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ↦
      extendedParamField f q.1 q.2 :=
  (hf.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_const

/-- If `f` is jointly `C^(k+1)`, then `paramFlow` is jointly `C^(k+1)` in `(s, t, x₀, θ)`. -/
theorem contDiff_paramFlow (k : ℕ)
    (hf : ContDiff ℝ (k + 1) fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2) :
    ContDiff ℝ (k + 1) fun q :
      (ℝ × ℝ) × (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ↦
      paramFlow f hv q.1.1 q.1.2 q.2.1 q.2.2 :=
  contDiff_fst.comp (TauCeti.contDiff_timeDependentFlow hv k (contDiff_extendedParamField hf))

section ParamFlowC1

variable (hf : ContDiff ℝ 1 fun q :
    (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
include hf

/-- Differentiability of `paramFlow` with respect to the initial state when `f` is jointly `C¹`. -/
theorem differentiable_paramFlow_state (s t : ℝ) (θ : TauCeti.CoordinateSpace p) :
    Differentiable ℝ fun x₀ ↦ paramFlow f hv s t x₀ θ := fun x₀ ↦
  ((TauCeti.differentiable_timeDependentFlow hv (contDiff_extendedParamField (k := 0) hf)
    s t (x₀, θ)).comp x₀ (differentiableAt_id.prodMk (differentiableAt_const θ))).fst

/-- Differentiability of `paramFlow` with respect to the parameters when `f` is jointly `C¹`. -/
theorem differentiable_paramFlow_param (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n) :
    Differentiable ℝ fun q ↦ paramFlow f hv s t x₀ q := fun θ ↦
  ((TauCeti.differentiable_timeDependentFlow hv (contDiff_extendedParamField (k := 0) hf)
    s t (x₀, θ)).comp θ ((differentiableAt_const x₀).prodMk differentiableAt_id)).fst

private theorem fderiv_extendedParamField_apply (t : ℝ) (x : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) (u : TauCeti.CoordinateSpace n)
    (w : TauCeti.CoordinateSpace p) :
    (fderiv ℝ (extendedParamField f t) (x, θ) (u, w)).1 =
      stateJacobian f x θ t u + paramJacobian f x θ t w := by
  let g : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n :=
    fun z ↦ f z.1 z.2 t
  have hslice : ContDiff ℝ 1 g := hf.comp (contDiff_id.prodMk contDiff_const)
  have hdz : HasFDerivAt g (fderiv ℝ g (x, θ)) (x, θ) :=
    (hslice.differentiable one_ne_zero (x, θ)).hasFDerivAt
  have hE : HasFDerivAt (extendedParamField f t)
      ((fderiv ℝ g (x, θ)).prod (0 : _ →L[ℝ] TauCeti.CoordinateSpace p)) (x, θ) :=
    hdz.prodMk (hasFDerivAt_const 0 (x, θ))
  have hιx : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ (y, θ))
      (ContinuousLinearMap.inl ℝ _ _) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)).congr_fderiv (by ext v <;> simp)
  have hιθ : HasFDerivAt (fun q : TauCeti.CoordinateSpace p ↦ (x, q))
      (ContinuousLinearMap.inr ℝ _ _) θ :=
    ((hasFDerivAt_const x θ).prodMk (hasFDerivAt_id θ)).congr_fderiv (by ext v <;> simp)
  have hdx : fderiv ℝ (fun y ↦ f y θ t) x =
      (fderiv ℝ g (x, θ)).comp (ContinuousLinearMap.inl ℝ _ _) := by
    convert (hdz.comp x hιx).fderiv; rfl
  have hdθ : fderiv ℝ (fun q ↦ f x q t) θ =
      (fderiv ℝ g (x, θ)).comp (ContinuousLinearMap.inr ℝ _ _) := by
    convert (hdz.comp θ hιθ).fderiv; rfl
  rw [hE.fderiv, ContinuousLinearMap.prod_apply, stateJacobian_def, paramJacobian_def,
    hdx, hdθ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

private theorem snd_fderiv_flow_inl (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) (v : TauCeti.CoordinateSpace n) :
    (fderiv ℝ (TauCeti.timeDependentFlow (extendedParamField f) hv s t) (x₀, θ) (v, 0)).2 =
      0 := by
  have hdiff := TauCeti.differentiable_timeDependentFlow hv
    (contDiff_extendedParamField (k := 0) hf) s t (x₀, θ)
  have hι : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ (y, θ))
      (ContinuousLinearMap.inl ℝ _ _) x₀ :=
    ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const θ x₀)).congr_fderiv (by ext u <;> simp)
  have h1 := (hdiff.hasFDerivAt.comp x₀ hι).snd
  have h2 : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦
      (TauCeti.timeDependentFlow (extendedParamField f) hv s t (y, θ)).2)
      (0 : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace p) x₀ :=
    (hasFDerivAt_const θ x₀).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  simpa using congrArg (fun L : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace p ↦ L v)
    (h1.unique h2)

private theorem snd_fderiv_flow_inr (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) (w : TauCeti.CoordinateSpace p) :
    (fderiv ℝ (TauCeti.timeDependentFlow (extendedParamField f) hv s t) (x₀, θ) (0, w)).2 =
      w := by
  have hdiff := TauCeti.differentiable_timeDependentFlow hv
    (contDiff_extendedParamField (k := 0) hf) s t (x₀, θ)
  have hι : HasFDerivAt (fun q : TauCeti.CoordinateSpace p ↦ (x₀, q))
      (ContinuousLinearMap.inr ℝ _ _) θ :=
    ((hasFDerivAt_const x₀ θ).prodMk (hasFDerivAt_id θ)).congr_fderiv (by ext u <;> simp)
  have h1 := (hdiff.hasFDerivAt.comp θ hι).snd
  have h2 : HasFDerivAt (fun q : TauCeti.CoordinateSpace p ↦
      (TauCeti.timeDependentFlow (extendedParamField f) hv s t (x₀, q)).2)
      (ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace p)) θ :=
    (hasFDerivAt_id θ).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp)
  simpa using congrArg (fun L : TauCeti.CoordinateSpace p →L[ℝ] TauCeti.CoordinateSpace p ↦ L w)
    (h1.unique h2)

private theorem fderiv_paramFlow_state_eq (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    fderiv ℝ (fun y ↦ paramFlow f hv s t y θ) x₀ =
      (ContinuousLinearMap.fst ℝ (TauCeti.CoordinateSpace n) (TauCeti.CoordinateSpace p)).comp
        ((fderiv ℝ (TauCeti.timeDependentFlow (extendedParamField f) hv s t) (x₀, θ)).comp
          (ContinuousLinearMap.inl ℝ _ _)) := by
  have hdiff := TauCeti.differentiable_timeDependentFlow hv
    (contDiff_extendedParamField (k := 0) hf) s t (x₀, θ)
  have hι : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ (y, θ))
      (ContinuousLinearMap.inl ℝ _ _) x₀ :=
    ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const θ x₀)).congr_fderiv (by ext u <;> simp)
  exact (hdiff.hasFDerivAt.comp x₀ hι).fst.fderiv

private theorem fderiv_paramFlow_param_eq (s t : ℝ) (x₀ : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    fderiv ℝ (fun q ↦ paramFlow f hv s t x₀ q) θ =
      (ContinuousLinearMap.fst ℝ (TauCeti.CoordinateSpace n) (TauCeti.CoordinateSpace p)).comp
        ((fderiv ℝ (TauCeti.timeDependentFlow (extendedParamField f) hv s t) (x₀, θ)).comp
          (ContinuousLinearMap.inr ℝ _ _)) := by
  have hdiff := TauCeti.differentiable_timeDependentFlow hv
    (contDiff_extendedParamField (k := 0) hf) s t (x₀, θ)
  have hι : HasFDerivAt (fun q : TauCeti.CoordinateSpace p ↦ (x₀, q))
      (ContinuousLinearMap.inr ℝ _ _) θ :=
    ((hasFDerivAt_const x₀ θ).prodMk (hasFDerivAt_id θ)).congr_fderiv (by ext u <;> simp)
  exact (hdiff.hasFDerivAt.comp θ hι).fst.fderiv

/-- State variational equation for `paramFlow`, proved via
`TauCeti.hasDerivAt_fderiv_timeDependentFlow`. -/
theorem hasDerivAt_fderiv_paramFlow_state (t₀ t : ℝ) (x_init : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    HasDerivAt (fun u ↦ fderiv ℝ (fun x₀ ↦ paramFlow f hv t₀ u x₀ θ) x_init)
      ((stateJacobian f (paramFlow f hv t₀ t x_init θ) θ t).comp
        (fderiv ℝ (fun x₀ ↦ paramFlow f hv t₀ t x₀ θ) x_init)) t := by
  have hD := TauCeti.hasDerivAt_fderiv_timeDependentFlow hv
    (contDiff_extendedParamField (k := 0) hf) t₀ t (x_init, θ)
  have hC := (hasDerivAt_const t (ContinuousLinearMap.fst ℝ (TauCeti.CoordinateSpace n)
    (TauCeti.CoordinateSpace p))).clm_comp
      (hD.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inl ℝ _ _)))
  refine (hC.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    fderiv_paramFlow_state_eq hv hf t₀ u x_init θ)).congr_deriv ?_
  ext1 v
  simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add, add_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
    timeDependentFlow_extendedParamField_eq]
  have hp : fderiv ℝ (TauCeti.timeDependentFlow (extendedParamField f) hv t₀ t)
      (x_init, θ) (v, 0) =
      (fderiv ℝ (fun x₀ ↦ paramFlow f hv t₀ t x₀ θ) x_init v, 0) :=
    Prod.ext (by simp [fderiv_paramFlow_state_eq hv hf t₀ t x_init θ])
      (snd_fderiv_flow_inl hv hf t₀ t x_init θ v)
  rw [hp, fderiv_extendedParamField_apply hf, ContinuousLinearMap.map_zero, add_zero]

/-- Parameter variational equation for `paramFlow`, proved via
`TauCeti.hasDerivAt_fderiv_timeDependentFlow`. -/
theorem hasDerivAt_fderiv_paramFlow_param (t₀ t : ℝ) (x_init : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    HasDerivAt (fun u ↦ fderiv ℝ (fun q ↦ paramFlow f hv t₀ u x_init q) θ)
      ((stateJacobian f (paramFlow f hv t₀ t x_init θ) θ t).comp
        (fderiv ℝ (fun q ↦ paramFlow f hv t₀ t x_init q) θ) +
        paramJacobian f (paramFlow f hv t₀ t x_init θ) θ t) t := by
  have hD := TauCeti.hasDerivAt_fderiv_timeDependentFlow hv
    (contDiff_extendedParamField (k := 0) hf) t₀ t (x_init, θ)
  have hC := (hasDerivAt_const t (ContinuousLinearMap.fst ℝ (TauCeti.CoordinateSpace n)
    (TauCeti.CoordinateSpace p))).clm_comp
      (hD.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ _ _)))
  refine (hC.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    fderiv_paramFlow_param_eq hv hf t₀ u x_init θ)).congr_deriv ?_
  ext1 w
  simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add, add_zero,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.inr_apply, timeDependentFlow_extendedParamField_eq]
  have hp : fderiv ℝ (TauCeti.timeDependentFlow (extendedParamField f) hv t₀ t)
      (x_init, θ) (0, w) =
      (fderiv ℝ (fun q ↦ paramFlow f hv t₀ t x_init q) θ w, w) :=
    Prod.ext (by simp [fderiv_paramFlow_param_eq hv hf t₀ t x_init θ])
      (snd_fderiv_flow_inr hv hf t₀ t x_init θ w)
  rw [hp, fderiv_extendedParamField_apply hf]

end ParamFlowC1

end ParamFlow

/-! ### Existence and uniqueness of the backward adjoint trajectory -/

/-- Existence of a backward adjoint trajectory `(a, lam)` along any continuous forward solution `x`
of `x' = f(x, θ, t)` on `Set.uIcc t₀ t₁` when `f` is jointly `C¹`. -/
theorem exists_adjoint_of_trajectory {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
    {x : ℝ → TauCeti.CoordinateSpace n}
    (hx_init : x t₀ = x_init) (hx_deriv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt x (f (x t) θ t) t) :
    ∃ (a : ℝ → TauCeti.CoordinateSpace n) (lam : ℝ → TauCeti.CoordinateSpace p),
      IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam := by
  let τ : ℝ → Set.uIcc t₀ t₁ := Set.projIcc (min t₀ t₁) (max t₀ t₁) min_le_max
  have hx_cont : ContinuousOn x (Set.uIcc t₀ t₁) := HasDerivAt.continuousOn hx_deriv
  have hτ_cont : Continuous fun t ↦ (τ t : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have hτ_eq {t : ℝ} (ht : t ∈ Set.uIcc t₀ t₁) : (τ t : ℝ) = t :=
    congrArg Subtype.val (Set.projIcc_of_mem min_le_max ht)
  have hxτ_cont : Continuous fun t ↦ x (τ t : ℝ) :=
    (continuousOn_iff_continuous_domRestrict.1 hx_cont).comp continuous_projIcc
  let M : ℝ → TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n := fun t ↦
    -((stateJacobian f (x (τ t : ℝ)) θ (τ t : ℝ)).adjoint)
  have hM_cont : Continuous M :=
    (ContinuousLinearMap.adjoint.continuous.comp
      ((continuous_stateJacobian hf).comp ((hxτ_cont.prodMk continuous_const).prodMk hτ_cont))).neg
  let Mshift : ℝ → TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n := fun r ↦ M (t₁ + r)
  have hMs_cont : Continuous Mshift := hM_cont.comp (continuous_const.add continuous_id)
  let a : ℝ → TauCeti.CoordinateSpace n :=
    fun t ↦ TauCeti.dysonSeriesLeft Mshift (t - t₁) (terminalAdjoint (x t₁) x_obs)
  have ha_cont : Continuous a :=
    (TauCeti.continuous_dysonSeriesLeft hMs_cont).comp (continuous_id.sub continuous_const)
      |>.clm_apply continuous_const
  let G : ℝ → TauCeti.CoordinateSpace p :=
    fun s ↦ -((paramJacobian f (x (τ s : ℝ)) θ (τ s : ℝ)).adjoint (a s))
  have hG_cont : Continuous G := by
    have hJp : Continuous fun s ↦ paramJacobian f (x (τ s : ℝ)) θ (τ s : ℝ) :=
      (continuous_paramJacobian hf).comp ((hxτ_cont.prodMk continuous_const).prodMk hτ_cont)
    exact ((ContinuousLinearMap.adjoint.continuous.comp hJp).clm_apply ha_cont).neg
  let lam : ℝ → TauCeti.CoordinateSpace p := fun t ↦ ∫ s in t₁..t, G s
  refine ⟨a, lam, ⟨hx_init, hx_deriv, ?_, ?_, ?_, ?_⟩⟩
  · simp [a]
  · intro t ht
    have h1 := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hMs_cont
      (terminalAdjoint (x t₁) x_obs) (t - t₁)).comp_sub_const t t₁
    simpa [a, Mshift, M, hτ_eq ht, adjointStateRhs_def] using h1
  · simp [lam]
  · intro t ht
    have h1 := (hG_cont.integral_hasStrictDerivAt t₁ t).hasDerivAt
    simpa [lam, G, hτ_eq ht, adjointParamRhs_def] using h1

/-- Existence of an adjoint trajectory along `paramFlow`. -/
theorem exists_isAdjointTrajectoryOn_paramFlow {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    (θ : TauCeti.CoordinateSpace p) (t₀ t₁ : ℝ) (x_init x_obs : TauCeti.CoordinateSpace n) :
    ∃ (a : ℝ → TauCeti.CoordinateSpace n) (lam : ℝ → TauCeti.CoordinateSpace p),
      IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs
        (fun t ↦ paramFlow f hv t₀ t x_init θ) a lam :=
  exists_adjoint_of_trajectory hf (paramFlow_self hv t₀ x_init θ)
    fun t _ ↦ hasDerivAt_paramFlow hv t₀ t x_init θ

/-- Uniqueness of the backward state adjoint `a` along a fixed trajectory `x` on
`Set.uIcc t₀ t₁`. -/
theorem IsAdjointTrajectoryOn.eqOn_a_of_contDiff {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
    {x a₁ a₂ : ℝ → TauCeti.CoordinateSpace n} {lam₁ lam₂ : ℝ → TauCeti.CoordinateSpace p}
    (h₁ : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a₁ lam₁)
    (h₂ : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a₂ lam₂) :
    EqOn a₁ a₂ (Set.uIcc t₀ t₁) := by
  have hJs : ContinuousOn (fun t ↦ -((stateJacobian f (x t) θ t).adjoint)) (Set.uIcc t₀ t₁) :=
    (ContinuousLinearMap.adjoint.continuous.comp
      (continuous_stateJacobian hf)).neg.comp_continuousOn
      ((h₁.continuousOn_x.prodMk continuousOn_const).prodMk continuousOn_id)
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hJs.norm
  have hLip (t : ℝ) (ht : t ∈ Set.uIcc t₀ t₁) :
      LipschitzOnWith C.toNNReal (adjointStateRhs f (x t) θ t) Set.univ := by
    refine LipschitzWith.lipschitzOnWith <| LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal _ ((norm_nonneg _).trans (hC t₁ Set.right_mem_uIcc))]
    rw [dist_eq_norm, adjointStateRhs_def, adjointStateRhs_def, neg_sub_neg, ← neg_sub, norm_neg,
      ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa using hC t ht) (norm_nonneg _))
  have haeq : a₁ t₁ = a₂ t₁ := h₁.a_terminal_eq.trans h₂.a_terminal_eq.symm
  have hc₁ := h₁.continuousOn_a
  have hc₂ := h₂.continuousOn_a
  rcases le_total t₀ t₁ with hle | hle
  · have hcc := Set.uIcc_of_le hle
    rw [hcc] at hc₁ hc₂ ⊢
    exact ODE_solution_unique_of_mem_Icc_left
      (fun t ht ↦ hLip t (hcc ▸ ⟨ht.1.le, ht.2⟩)) hc₁
      (fun t ht ↦ (h₁.a_hasDerivAt t (hcc ▸ ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt)
      (fun _ _ ↦ trivial) hc₂
      (fun t ht ↦ (h₂.a_hasDerivAt t (hcc ▸ ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt)
      (fun _ _ ↦ trivial) haeq
  · have hcc := Set.uIcc_of_ge hle
    rw [hcc] at hc₁ hc₂ ⊢
    exact ODE_solution_unique_of_mem_Icc_right
      (fun t ht ↦ hLip t (hcc ▸ ⟨ht.1, ht.2.le⟩)) hc₁
      (fun t ht ↦ (h₁.a_hasDerivAt t (hcc ▸ ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt)
      (fun _ _ ↦ trivial) hc₂
      (fun t ht ↦ (h₂.a_hasDerivAt t (hcc ▸ ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt)
      (fun _ _ ↦ trivial) haeq

/-- Uniqueness of the backward parameter adjoint `lam` along a fixed trajectory `x` on
`Set.uIcc t₀ t₁`. -/
theorem IsAdjointTrajectoryOn.eqOn_lam_of_contDiff {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
    {x a₁ a₂ : ℝ → TauCeti.CoordinateSpace n} {lam₁ lam₂ : ℝ → TauCeti.CoordinateSpace p}
    (h₁ : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a₁ lam₁)
    (h₂ : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a₂ lam₂) :
    EqOn lam₁ lam₂ (Set.uIcc t₀ t₁) := by
  have ha := h₁.eqOn_a_of_contDiff hf h₂
  intro t ht
  have hsub : ∀ s ∈ Set.uIcc t₁ t, HasDerivAt (fun r ↦ lam₁ r - lam₂ r) 0 s := by
    intro s hs
    have hs' : s ∈ Set.uIcc t₀ t₁ := Set.uIcc_subset_uIcc Set.right_mem_uIcc ht hs
    have hsubd := (h₁.lam_hasDerivAt s hs').sub (h₂.lam_hasDerivAt s hs')
    convert hsubd using 1
    simp [ha hs']
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hsub intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, h₁.lam_terminal_eq, h₂.lam_terminal_eq, sub_self,
    sub_zero] at hint
  exact sub_eq_zero.1 hint.symm

/-- Every forward component `x` of `IsAdjointTrajectoryOn` agrees with `paramFlow` on
`Set.uIcc t₀ t₁` when `extendedParamField f` has Lipschitz suspension. -/
theorem IsAdjointTrajectoryOn.eqOn_paramFlow {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
    {x a : ℝ → TauCeti.CoordinateSpace n} {lam : ℝ → TauCeti.CoordinateSpace p}
    (h : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam) :
    EqOn x (fun t ↦ paramFlow f hv t₀ t x_init θ) (Set.uIcc t₀ t₁) := by
  have hLip (t : ℝ) : LipschitzOnWith K (fun y ↦ f y θ t) Set.univ := by
    refine LipschitzWith.lipschitzOnWith <| LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    have hd := hv.dist_le_mul (t, (y₁, θ)) (t, (y₂, θ))
    simpa [TauCeti.timeDependentSuspension_apply, extendedParamField_apply, Prod.dist_eq,
      dist_self] using hd
  have hcont_p : ContinuousOn (fun t ↦ paramFlow f hv t₀ t x_init θ) (Set.uIcc t₀ t₁) :=
    HasDerivAt.continuousOn fun t _ ↦ hasDerivAt_paramFlow hv t₀ t x_init θ
  have hcx := h.continuousOn_x
  have hinit : x t₀ = paramFlow f hv t₀ t₀ x_init θ := by simp [h.x_init_eq]
  rcases le_total t₀ t₁ with hle | hle
  · have hcc := Set.uIcc_of_le hle
    rw [hcc] at hcx hcont_p ⊢
    exact ODE_solution_unique_of_mem_Icc_right (fun t _ ↦ hLip t) hcx
      (fun t ht ↦ (h.x_hasDerivAt t (hcc ▸ ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt)
      (fun _ _ ↦ trivial) hcont_p
      (fun t _ ↦ (hasDerivAt_paramFlow hv t₀ t x_init θ).hasDerivWithinAt)
      (fun _ _ ↦ trivial) hinit
  · have hcc := Set.uIcc_of_ge hle
    rw [hcc] at hcx hcont_p ⊢
    exact ODE_solution_unique_of_mem_Icc_left (fun t _ ↦ hLip t) hcx
      (fun t ht ↦ (h.x_hasDerivAt t (hcc ▸ ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt)
      (fun _ _ ↦ trivial) hcont_p
      (fun t _ ↦ (hasDerivAt_paramFlow hv t₀ t x_init θ).hasDerivWithinAt)
      (fun _ _ ↦ trivial) hinit

/-- Full uniqueness of `(x, a, lam)` on `Set.uIcc t₀ t₁` for a globally Lipschitz, jointly `C¹`
field. -/
theorem IsAdjointTrajectoryOn.eqOn_of_lipschitz {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
    {x₁ x₂ a₁ a₂ : ℝ → TauCeti.CoordinateSpace n} {lam₁ lam₂ : ℝ → TauCeti.CoordinateSpace p}
    (h₁ : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x₁ a₁ lam₁)
    (h₂ : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x₂ a₂ lam₂) :
    EqOn x₁ x₂ (Set.uIcc t₀ t₁) ∧ EqOn a₁ a₂ (Set.uIcc t₀ t₁) ∧
      EqOn lam₁ lam₂ (Set.uIcc t₀ t₁) := by
  have hx : EqOn x₁ x₂ (Set.uIcc t₀ t₁) :=
    fun t ht ↦ (h₁.eqOn_paramFlow hv ht).trans (h₂.eqOn_paramFlow hv ht).symm
  have h₂' : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x₁ a₂ lam₂ :=
    ⟨h₁.x_init_eq, h₁.x_hasDerivAt, (hx Set.right_mem_uIcc).symm ▸ h₂.a_terminal_eq,
      fun t ht ↦ (hx ht).symm ▸ h₂.a_hasDerivAt t ht, h₂.lam_terminal_eq,
      fun t ht ↦ (hx ht).symm ▸ h₂.lam_hasDerivAt t ht⟩
  exact ⟨hx, h₁.eqOn_a_of_contDiff hf h₂', h₁.eqOn_lam_of_contDiff hf h₂'⟩

/-! ### Exact loss gradient theorems via adjoints -/

/-- Exact gradient of the single-step prediction loss with respect to the initial state `x₀`,
represented by the initial state adjoint `a(t₀)`. -/
theorem adjoint_initial_eq_stepPredLoss_state_gradient {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
    {x a : ℝ → TauCeti.CoordinateSpace n} {lam : ℝ → TauCeti.CoordinateSpace p}
    (hadj : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam) :
    HasFDerivAt (fun x₀ ↦ stepPredLoss (paramFlow f hv t₀ t₁ x₀ θ) x_obs)
      (innerSL ℝ (a t₀)) x_init := by
  have hx := hadj.eqOn_paramFlow hv
  have hS_deriv (t : ℝ) (ht : t ∈ Set.uIcc t₀ t₁) :
      HasDerivAt (fun u ↦ fderiv ℝ (fun x₀ ↦ paramFlow f hv t₀ u x₀ θ) x_init)
        ((stateJacobian f (x t) θ t).comp
          (fderiv ℝ (fun x₀ ↦ paramFlow f hv t₀ t x₀ θ) x_init)) t := by
    have heq : stateJacobian f (x t) θ t =
        stateJacobian f (paramFlow f hv t₀ t x_init θ) θ t :=
      congrArg (fun y ↦ stateJacobian f y θ t) (hx ht)
    rw [heq]
    exact hasDerivAt_fderiv_paramFlow_state hv hf t₀ t x_init θ
  have hcons (v : TauCeti.CoordinateSpace n) :
      ⟪a t₀, v⟫_ℝ = ⟪terminalAdjoint (x t₁) x_obs,
        fderiv ℝ (fun x₀ ↦ paramFlow f hv t₀ t₁ x₀ θ) x_init v⟫_ℝ :=
    inner_adjoint_init_eq_terminal_stateSensitivity hadj
      (fderiv_paramFlow_state_self hv t₀ x_init θ) hS_deriv v
  have hflow := (differentiable_paramFlow_state hv hf t₀ t₁ θ x_init).hasFDerivAt
  have hcomp := (hasFDerivAt_stepPredLoss_left (paramFlow f hv t₀ t₁ x_init θ) x_obs).comp
    x_init hflow
  refine hcomp.congr_fderiv ?_
  ext1 v
  have hxt₁ : x t₁ = paramFlow f hv t₀ t₁ x_init θ := hx Set.right_mem_uIcc
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← hxt₁]
  exact (hcons v).symm

/-- Exact gradient of the single-step prediction loss with respect to the parameter vector `θ`,
represented by the initial parameter adjoint `lam(t₀)`. -/
theorem adjoint_lambda_eq_stepPredLoss_param_gradient {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    {θ : TauCeti.CoordinateSpace p} {t₀ t₁ : ℝ} {x_init x_obs : TauCeti.CoordinateSpace n}
    {x a : ℝ → TauCeti.CoordinateSpace n} {lam : ℝ → TauCeti.CoordinateSpace p}
    (hadj : IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs x a lam) :
    HasFDerivAt (fun q ↦ stepPredLoss (paramFlow f hv t₀ t₁ x_init q) x_obs)
      (innerSL ℝ (lam t₀)) θ := by
  have hx := hadj.eqOn_paramFlow hv
  let S_θ : ℝ → (TauCeti.CoordinateSpace p →L[ℝ] TauCeti.CoordinateSpace n) :=
    fun t ↦ fderiv ℝ (fun q ↦ paramFlow f hv t₀ t x_init q) θ
  have hS_deriv (t : ℝ) (ht : t ∈ Set.uIcc t₀ t₁) :
      HasDerivAt S_θ
        ((stateJacobian f (x t) θ t).comp (S_θ t) + paramJacobian f (x t) θ t) t := by
    have hS := hasDerivAt_fderiv_paramFlow_param hv hf t₀ t x_init θ
    have hxt : x t = paramFlow f hv t₀ t x_init θ := hx ht
    rw [hxt]
    exact hS
  have hcons (w : TauCeti.CoordinateSpace p) :
      ⟪lam t₀, w⟫_ℝ = ⟪terminalAdjoint (x t₁) x_obs, S_θ t₁ w⟫_ℝ :=
    inner_adjoint_lam_init_eq_terminal_paramSensitivity hadj
      (fderiv_paramFlow_param_self hv t₀ x_init θ) hS_deriv w
  have hflow := (differentiable_paramFlow_param hv hf t₀ t₁ x_init θ).hasFDerivAt
  have hcomp := (hasFDerivAt_stepPredLoss_left (paramFlow f hv t₀ t₁ x_init θ) x_obs).comp
    θ hflow
  refine hcomp.congr_fderiv ?_
  ext1 w
  have hxt₁ : x t₁ = paramFlow f hv t₀ t₁ x_init θ := hx Set.right_mem_uIcc
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← hxt₁]
  exact (hcons w).symm

/-- Exact gradient of the multi-segment dataset prediction loss with respect to `θ`, given by the
sample mean of the segment initial parameter adjoints `(N : ℝ)⁻¹ • ∑ i, lam_i i (t_start i)`. -/
theorem datasetPredLoss_param_gradient_eq_mean_adjoint {n p N : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    {θ : TauCeti.CoordinateSpace p} (t_start t_end : Fin N → ℝ)
    (x_init x_obs : Fin N → TauCeti.CoordinateSpace n)
    {x_i a_i : Fin N → ℝ → TauCeti.CoordinateSpace n}
    {lam_i : Fin N → ℝ → TauCeti.CoordinateSpace p}
    (hadj : ∀ i : Fin N, IsAdjointTrajectoryOn f θ (t_start i) (t_end i)
      (x_init i) (x_obs i) (x_i i) (a_i i) (lam_i i)) :
    HasFDerivAt
      (datasetPredLoss (fun i q ↦ paramFlow f hv (t_start i) (t_end i) (x_init i) q) x_obs)
      (innerSL ℝ ((N : ℝ)⁻¹ • ∑ i : Fin N, lam_i i (t_start i))) θ := by
  have hterm (i : Fin N) :
      HasFDerivAt (fun q ↦ stepPredLoss (paramFlow f hv (t_start i) (t_end i) (x_init i) q)
        (x_obs i)) (innerSL ℝ (lam_i i (t_start i))) θ :=
    adjoint_lambda_eq_stepPredLoss_param_gradient hv hf (hadj i)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_smul (N : ℝ)⁻¹
  refine hsum.congr_fderiv ?_
  ext1 w
  simp

/-- Bundled existence of the backward adjoint trajectory and exact state and parameter loss
gradients for `paramFlow`. -/
theorem exists_adjoint_gradient_of_paramFlow {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → TauCeti.CoordinateSpace n}
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦ f q.1.1 q.1.2 q.2)
    (θ : TauCeti.CoordinateSpace p) (t₀ t₁ : ℝ) (x_init x_obs : TauCeti.CoordinateSpace n) :
    ∃ (a : ℝ → TauCeti.CoordinateSpace n) (lam : ℝ → TauCeti.CoordinateSpace p),
      IsAdjointTrajectoryOn f θ t₀ t₁ x_init x_obs
        (fun t ↦ paramFlow f hv t₀ t x_init θ) a lam ∧
      HasFDerivAt (fun x₀ ↦ stepPredLoss (paramFlow f hv t₀ t₁ x₀ θ) x_obs)
        (innerSL ℝ (a t₀)) x_init ∧
      HasFDerivAt (fun q ↦ stepPredLoss (paramFlow f hv t₀ t₁ x_init q) x_obs)
        (innerSL ℝ (lam t₀)) θ := by
  obtain ⟨a, lam, hadj⟩ := exists_isAdjointTrajectoryOn_paramFlow hv hf θ t₀ t₁ x_init x_obs
  exact ⟨a, lam, hadj, adjoint_initial_eq_stepPredLoss_state_gradient hv hf hadj,
    adjoint_lambda_eq_stepPredLoss_param_gradient hv hf hadj⟩

/-! ### Non-vacuity witness on linear relaxation dynamics -/

/-- The linear relaxation vector field `f(x, θ, t) = -x + θ` on `TauCeti.CoordinateSpace n`
jointly satisfies the global Lipschitz suspension and `C¹` hypotheses, inhabiting the adjoint
trajectory and loss gradient theorems for every dimension `n : ℕ`. -/
theorem nonvacuity_linearRelaxation (n : ℕ) (θ x_init x_obs : TauCeti.CoordinateSpace n)
    (t₀ t₁ : ℝ) :
    ∃ (K : ℝ≥0) (hv : LipschitzWith K (TauCeti.timeDependentSuspension
        (extendedParamField (fun (x θ : TauCeti.CoordinateSpace n) (_ : ℝ) ↦ -x + θ))))
      (a lam : ℝ → TauCeti.CoordinateSpace n),
      IsAdjointTrajectoryOn (fun (x θ : TauCeti.CoordinateSpace n) (_ : ℝ) ↦ -x + θ)
        θ t₀ t₁ x_init x_obs
        (fun t ↦ paramFlow (fun (x θ : TauCeti.CoordinateSpace n) (_ : ℝ) ↦ -x + θ)
          hv t₀ t x_init θ) a lam ∧
      HasFDerivAt (fun x₀ ↦ stepPredLoss
        (paramFlow (fun (x θ : TauCeti.CoordinateSpace n) (_ : ℝ) ↦ -x + θ) hv t₀ t₁ x₀ θ) x_obs)
        (innerSL ℝ (a t₀)) x_init ∧
      HasFDerivAt (fun q ↦ stepPredLoss
        (paramFlow (fun (x θ : TauCeti.CoordinateSpace n) (_ : ℝ) ↦ -x + θ) hv t₀ t₁ x_init q)
        x_obs) (innerSL ℝ (lam t₀)) θ := by
  let f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n → ℝ →
      TauCeti.CoordinateSpace n := fun x θ _ ↦ -x + θ
  have hv : LipschitzWith 2 (TauCeti.timeDependentSuspension (extendedParamField f)) := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    have hd : dist (-p₁.2.1 + p₁.2.2) (-p₂.2.1 + p₂.2.2) ≤
        dist p₁.2.1 p₂.2.1 + dist p₁.2.2 p₂.2.2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      calc ‖(-p₁.2.1 + p₁.2.2) - (-p₂.2.1 + p₂.2.2)‖
          = ‖-(p₁.2.1 - p₂.2.1) + (p₁.2.2 - p₂.2.2)‖ := by congr 1; abel
        _ ≤ ‖-(p₁.2.1 - p₂.2.1)‖ + ‖p₁.2.2 - p₂.2.2‖ := norm_add_le _ _
        _ = ‖p₁.2.1 - p₂.2.1‖ + ‖p₁.2.2 - p₂.2.2‖ := by rw [norm_neg]
    have h1 : dist p₁.2.1 p₂.2.1 ≤ dist p₁ p₂ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact le_max_of_le_right (le_max_left _ _)
    have h2 : dist p₁.2.2 p₂.2.2 ≤ dist p₁ p₂ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact le_max_of_le_right (le_max_right _ _)
    have hfst : dist (1 : ℝ) (1 : ℝ) ≤ 2 * dist p₁ p₂ := by simp
    have hsnd : dist (0 : TauCeti.CoordinateSpace n) 0 ≤ 2 * dist p₁ p₂ := by simp
    rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
      extendedParamField_apply, extendedParamField_apply, Prod.dist_eq, Prod.dist_eq]
    norm_cast
    exact max_le hfst (max_le (hd.trans (by linarith)) hsnd)
  have hf : ContDiff ℝ 1 fun q :
      (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace n) × ℝ ↦ f q.1.1 q.1.2 q.2 := by
    dsimp [f]
    fun_prop
  obtain ⟨a, lam, hadj, hgx, hgθ⟩ :=
    exists_adjoint_gradient_of_paramFlow hv hf θ t₀ t₁ x_init x_obs
  exact ⟨2, hv, a, lam, hadj, hgx, hgθ⟩

end Papers.arxiv_2504_08769

end
