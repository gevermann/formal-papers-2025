module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Shamrai, "Closed-Form Robustness
   Bounds for Second-Order Pruning of Neural Controller Policies", arXiv:2507.02953 (v1),
   https://arxiv.org/abs/2507.02953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LipschitzNetwork

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Controlled Nonlinear Dynamics and Parametric Neural Feedback Policies

Formalizes Definitions `def:dynamics` and `def:policy` in Section 2 (`sec:setup`) of Maksym
Shamrai, *Closed-Form Robustness Bounds for Second-Order Pruning of Neural Controller Policies*
(`arXiv:2507.02953v1`), under standard Lean axioms:

1. **Controlled discrete-time dynamics (`def:dynamics`)**: state evolution
   `x_{t+1} = f(x_t, u_t)`, open-loop trajectories (`openLoopTraj`), trajectory predicate
   (`IsTrajectory`), existence and uniqueness (`existsUnique_trajectory`), forward invariance
   (`openLoopTraj_mem`), and flow continuity (`continuous_openLoopTraj`,
   `continuousOn_openLoopTraj`).
2. **Parametric neural feedback policies (`def:policy`)**: feedback policies `neuralPolicy`
   realized by `NeuralNetwork.EuclideanMLP`, closed-loop trajectories (`closedLoopTraj`),
   open-loop/closed-loop equivalence (`closedLoopTraj_eq_openLoopTraj`), forward invariance
   (`closedLoopTraj_mem`), existence and uniqueness (`existsUnique_closedLoopTraj`), policy
   continuity and spectral Lipschitz regularity (`continuous_neuralPolicy`,
   `lipschitzWith_neuralPolicy`), and closed-loop flow continuity (`continuous_closedLoopTraj`,
   `continuous_closedLoopTraj_neuralPolicy`, `continuousOn_closedLoopTraj`,
   `continuousOn_closedLoopTraj_neuralPolicy`).

## Source correspondence

`main.tex` (`sec:setup`):
* `def:dynamics`: `openLoopTraj`, `openLoopTraj_def`, `openLoopTraj_zero`, `openLoopTraj_succ`,
  `IsTrajectory`, `IsTrajectory_def`, `openLoopTraj_isTrajectory`, `existsUnique_trajectory`,
  `openLoopTraj_mem`, `existsUnique_trajectory_on`, `continuous_openLoopTraj`,
  `continuousOn_openLoopTraj`.
* `def:policy`: `neuralPolicy`, `neuralPolicy_def`, `neuralPolicy_apply`,
  `neuralPolicy_depth_zero`, `neuralPolicy_succ`, `continuous_neuralPolicy`,
  `lipschitzWith_neuralPolicy`, `closedLoopTraj`, `closedLoopTraj_def`, `closedLoopTraj_zero`,
  `closedLoopTraj_succ`, `closedLoopTraj_eq_openLoopTraj`, `closedLoopTraj_mem`,
  `existsUnique_closedLoopTraj`, `continuous_closedLoopTraj`,
  `continuous_closedLoopTraj_neuralPolicy`, `continuousOn_closedLoopTraj`,
  `continuousOn_closedLoopTraj_neuralPolicy`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_02953

open scoped NNReal

/-! ### 1. Controlled Dynamics (`def:dynamics`) -/

section ControlledDynamics

/-- Open-loop discrete-time trajectory `{x_t}_{t ≥ 0}` evolving via `x_{t+1} = f(x_t, u_t)`
from initial state `x₀` under control sequence `u`. -/
@[expose] def openLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Nat.rec x₀ (fun t xt ↦ f xt (u t))

/-- Definitional unfolding of `openLoopTraj`. -/
theorem openLoopTraj_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    openLoopTraj f u x₀ = Nat.rec x₀ (fun t xt ↦ f xt (u t)) :=
  rfl

/-- At time `t = 0`, `openLoopTraj` equals the initial state `x₀`. -/
@[simp]
theorem openLoopTraj_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    openLoopTraj f u x₀ 0 = x₀ :=
  rfl

/-- One-step recursion of `openLoopTraj`. -/
@[simp]
theorem openLoopTraj_succ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    openLoopTraj f u x₀ (t + 1) = f (openLoopTraj f u x₀ t) (u t) :=
  rfl

/-- Predicate stating that `x : ℕ → EuclideanSpace ℝ (Fin n)` satisfies the discrete-time
difference equation `x_{t+1} = f(x_t, u_t)` with initial condition `x_0 = x₀`. -/
@[expose] def IsTrajectory {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x₀ ∧ ∀ t, x (t + 1) = f (x t) (u t)

/-- Definitional characterization of `IsTrajectory`. -/
theorem IsTrajectory_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsTrajectory f u x₀ x ↔ x 0 = x₀ ∧ ∀ t, x (t + 1) = f (x t) (u t) :=
  Iff.rfl

/-- `openLoopTraj f u x₀` is a controlled trajectory for `(f, u, x₀)`. -/
theorem openLoopTraj_isTrajectory {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsTrajectory f u x₀ (openLoopTraj f u x₀) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Existence and uniqueness of the discrete-time trajectory for any transition map `f`, control
sequence `u`, and initial state `x₀`. -/
theorem existsUnique_trajectory {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! x, IsTrajectory f u x₀ x := by
  refine ⟨openLoopTraj f u x₀, openLoopTraj_isTrajectory f u x₀, fun x hx ↦ ?_⟩
  funext t
  induction t with
  | zero => exact hx.1
  | succ t ih => rw [hx.2 t, ih, openLoopTraj_succ]

/-- If `f` maps `X × U` into `X`, then every admissible control sequence `u` with values in `U`
keeps `openLoopTraj f u x₀` inside `X` whenever `x₀ ∈ X`. -/
theorem openLoopTraj_mem {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (hf : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    {u : ℕ → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ X) (hu : ∀ t, u t ∈ U) :
    ∀ t, openLoopTraj f u x₀ t ∈ X := by
  intro t
  induction t with
  | zero => exact hx₀
  | succ t ih => exact hf _ ih _ (hu t)

/-- Existence and uniqueness of the discrete-time trajectory remaining in an invariant state set
`X` for every initial state `x₀ ∈ X` and admissible control sequence `u` with values in `U`. -/
theorem existsUnique_trajectory_on {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (hf : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    {u : ℕ → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ X) (hu : ∀ t, u t ∈ U) :
    ∃! x : ℕ → EuclideanSpace ℝ (Fin n), IsTrajectory f u x₀ x ∧ ∀ t, x t ∈ X := by
  refine ⟨openLoopTraj f u x₀,
    ⟨openLoopTraj_isTrajectory f u x₀, openLoopTraj_mem f X U hf hx₀ hu⟩,
    fun x ⟨hx, _⟩ ↦
      (existsUnique_trajectory f u x₀).unique hx (openLoopTraj_isTrajectory f u x₀)⟩

/-- Continuity of the open-loop flow map `x₀ ↦ openLoopTraj f u x₀ t` at every horizon `t` when
`f` is jointly continuous. -/
theorem continuous_openLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hf : Continuous (Function.uncurry f))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    Continuous (fun x₀ ↦ openLoopTraj f u x₀ t) := by
  induction t with
  | zero => exact continuous_id
  | succ t ih =>
    simp only [openLoopTraj_succ]
    exact hf.comp (ih.prodMk continuous_const)

/-- Continuity on an invariant state set `X` of `x₀ ↦ openLoopTraj f u x₀ t` when `f` is
continuous on `X ×ˢ U`. -/
theorem continuousOn_openLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (hf_cont : ContinuousOn (Function.uncurry f) (X ×ˢ U))
    (hf_inv : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    {u : ℕ → EuclideanSpace ℝ (Fin m)} (hu : ∀ t, u t ∈ U) (t : ℕ) :
    ContinuousOn (fun x₀ ↦ openLoopTraj f u x₀ t) X := by
  induction t with
  | zero => exact continuousOn_id
  | succ t ih =>
    simp only [openLoopTraj_succ]
    refine hf_cont.comp (ih.prodMk continuousOn_const) fun x₀ hx₀ ↦ ?_
    exact ⟨openLoopTraj_mem f X U hf_inv hx₀ hu t, hu t⟩

end ControlledDynamics

/-! ### 2. Parametric Neural Policy and Closed-Loop Trajectories (`def:policy`) -/

section ParametricPolicy

open Matrix NeuralNetwork

/-- Parametric neural feedback policy `π(·; Θ) : ℝ^{d₀} → ℝ^{d_L}` defined by evaluating a
depth-`L` Euclidean multilayer perceptron `M` at parameters `θ`. -/
@[expose] def neuralPolicy {L : ℕ} (M : EuclideanMLP L) (θ : M.Params) :
    EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) :=
  M.eval θ

/-- Definitional unfolding of `neuralPolicy`. -/
theorem neuralPolicy_def {L : ℕ} (M : EuclideanMLP L) (θ : M.Params) :
    neuralPolicy M θ = M.eval θ :=
  rfl

/-- Pointwise evaluation of `neuralPolicy`. -/
@[simp]
theorem neuralPolicy_apply {L : ℕ} (M : EuclideanMLP L) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    neuralPolicy M θ x = M.eval θ x :=
  rfl

/-- A depth-zero neural policy reduces to the identity map. -/
theorem neuralPolicy_depth_zero (M : EuclideanMLP 0) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    neuralPolicy M θ x = x :=
  M.eval_depth_zero θ x

/-- Positive-depth evaluation of `neuralPolicy` applies the final layer to the last
hidden prefix. -/
theorem neuralPolicy_succ {L : ℕ} (M : EuclideanMLP (L + 1))
    (θ : M.Params) (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    neuralPolicy M θ x =
      EuclideanSpace.compMap (M.activation (Fin.last L))
        (WithLp.toLp 2 ((θ (Fin.last L)).1 *ᵥ M.evalPrefix θ x (Fin.last L).castSucc) +
          (θ (Fin.last L)).2) :=
  M.eval_succ θ x

private lemma continuous_compMap {n : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (EuclideanSpace.compMap φ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  have hfun : (EuclideanSpace.compMap φ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ WithLp.toLp 2 (fun i ↦ φ (x i)) :=
    funext (EuclideanSpace.compMap_def φ)
  rw [hfun]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ hφ.comp (PiLp.continuous_apply 2 _ i))

private lemma continuous_toLp_mulVec {dOut dIn : ℕ} (A : Matrix (Fin dOut) (Fin dIn) ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin dIn) ↦ WithLp.toLp 2 (A *ᵥ v)) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dOut ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma continuous_evalPrefix {L : ℕ} (M : EuclideanMLP L)
    (θ : M.Params) (hact : ∀ ℓ, Continuous (M.activation ℓ)) (i : Fin (L + 1)) :
    Continuous (fun x ↦ M.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero => exact continuous_id
  | succ ℓ ih =>
    have hfun : (fun x ↦ M.evalPrefix θ x ℓ.succ) =
        fun x ↦ EuclideanSpace.compMap (M.activation ℓ)
          (WithLp.toLp 2 ((θ ℓ).1 *ᵥ M.evalPrefix θ x ℓ.castSucc) + (θ ℓ).2) :=
      funext fun x ↦ M.evalPrefix_succ θ x ℓ
    rw [hfun]
    exact (continuous_compMap (hact ℓ)).comp
      (((continuous_toLp_mulVec (θ ℓ).1).comp ih).add continuous_const)

/-- Continuity of `neuralPolicy M θ` whenever every layer activation `M.activation ℓ` is
continuous. -/
theorem continuous_neuralPolicy {L : ℕ} (M : EuclideanMLP L)
    (θ : M.Params) (hact : ∀ ℓ, Continuous (M.activation ℓ)) :
    Continuous (neuralPolicy M θ) := by
  rw [neuralPolicy_def]
  have heval : M.eval θ = fun x ↦ M.evalPrefix θ x (Fin.last L) :=
    funext (M.eval_def θ)
  rw [heval]
  exact continuous_evalPrefix M θ hact (Fin.last L)

section SpectralLipschitz

open scoped Matrix.Norms.L2Operator

/-- Global spectral-norm Lipschitz bound for `neuralPolicy M θ` when every layer activation is
`1`-Lipschitz. -/
theorem lipschitzWith_neuralPolicy {L : ℕ} (M : EuclideanMLP L)
    (θ : M.Params) (hact : ∀ ℓ, LipschitzWith 1 (M.activation ℓ)) :
    LipschitzWith (∏ ℓ : Fin L, ‖(θ ℓ).1‖₊) (neuralPolicy M θ) := by
  rw [neuralPolicy_def]
  exact M.lipschitzWith_eval θ hact

end SpectralLipschitz

/-- Closed-loop discrete-time trajectory `{x_t}_{t ≥ 0}` evolving via `x_{t+1} = f(x_t, π(x_t))`
from initial state `x₀` under feedback policy `π`. -/
@[expose] def closedLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (fun x ↦ f x (π x))^[t] x₀

/-- Definitional unfolding of `closedLoopTraj`. -/
theorem closedLoopTraj_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    closedLoopTraj f π x₀ t = (fun x ↦ f x (π x))^[t] x₀ :=
  rfl

/-- At time `t = 0`, `closedLoopTraj` equals the initial state `x₀`. -/
@[simp]
theorem closedLoopTraj_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    closedLoopTraj f π x₀ 0 = x₀ :=
  rfl

/-- One-step recursion of `closedLoopTraj`. -/
@[simp]
theorem closedLoopTraj_succ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    closedLoopTraj f π x₀ (t + 1) =
      f (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t)) :=
  Function.iterate_succ_apply' (fun x ↦ f x (π x)) t x₀

/-- Every closed-loop trajectory agrees with the open-loop trajectory driven by the induced
feedback control sequence `u_t = π(x_t)`. -/
theorem closedLoopTraj_eq_openLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    closedLoopTraj f π x₀ =
      openLoopTraj f (fun t ↦ π (closedLoopTraj f π x₀ t)) x₀ := by
  funext t
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

/-- Forward invariance of `X` under closed-loop feedback `x ↦ f(x, π(x))` whenever
`f(X × U) ⊆ X` and `π(X) ⊆ U`. -/
theorem closedLoopTraj_mem {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (hf : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    (hπ : ∀ x ∈ X, π x ∈ U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    ∀ t, closedLoopTraj f π x₀ t ∈ X := by
  intro t
  induction t with
  | zero => simpa using hx₀
  | succ t ih =>
    rw [closedLoopTraj_succ]
    exact hf _ ih _ (hπ _ ih)

/-- Existence and uniqueness of the closed-loop trajectory for every initial state `x₀`. -/
theorem existsUnique_closedLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! x : ℕ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ ∀ t, x (t + 1) = f (x t) (π (x t)) := by
  refine ⟨closedLoopTraj f π x₀,
    ⟨closedLoopTraj_zero f π x₀, fun t ↦ closedLoopTraj_succ f π x₀ t⟩,
    fun x ⟨hx0, hxs⟩ ↦ ?_⟩
  funext t
  induction t with
  | zero => rw [hx0, closedLoopTraj_zero]
  | succ t ih => rw [hxs t, ih, closedLoopTraj_succ]

/-- Continuity of the closed-loop flow map `x₀ ↦ closedLoopTraj f π x₀ t` when `f` and `π` are
continuous. -/
theorem continuous_closedLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : Continuous (Function.uncurry f)) (hπ : Continuous π) (t : ℕ) :
    Continuous (fun x₀ ↦ closedLoopTraj f π x₀ t) := by
  have hg : Continuous (fun x ↦ f x (π x)) := hf.comp (continuous_id.prodMk hπ)
  exact hg.iterate t

/-- Continuity of the closed-loop flow map induced by a neural policy `neuralPolicy M θ` with
continuous layer activations. -/
theorem continuous_closedLoopTraj_neuralPolicy {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (f : EuclideanSpace ℝ (Fin (M.width 0)) →
      EuclideanSpace ℝ (Fin (M.width (Fin.last L))) →
      EuclideanSpace ℝ (Fin (M.width 0)))
    (hf : Continuous (Function.uncurry f))
    (hact : ∀ ℓ, Continuous (M.activation ℓ)) (t : ℕ) :
    Continuous (fun x₀ ↦ closedLoopTraj f (neuralPolicy M θ) x₀ t) :=
  continuous_closedLoopTraj f (neuralPolicy M θ) hf (continuous_neuralPolicy M θ hact) t

/-- Continuity on an invariant state set `X` of the closed-loop flow map
`x₀ ↦ closedLoopTraj f π x₀ t` when `f` is continuous on `X ×ˢ U` and `π` is continuous on `X`. -/
theorem continuousOn_closedLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (hf_cont : ContinuousOn (Function.uncurry f) (X ×ˢ U))
    (hf_inv : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    (hπ_cont : ContinuousOn π X)
    (hπ_mem : ∀ x ∈ X, π x ∈ U) (t : ℕ) :
    ContinuousOn (fun x₀ ↦ closedLoopTraj f π x₀ t) X := by
  induction t with
  | zero => exact continuousOn_id
  | succ t ih =>
    simp only [closedLoopTraj_succ]
    have hπ_traj : ContinuousOn (fun x₀ ↦ π (closedLoopTraj f π x₀ t)) X :=
      hπ_cont.comp ih fun x₀ hx₀ ↦ closedLoopTraj_mem f π X U hf_inv hπ_mem hx₀ t
    refine hf_cont.comp (ih.prodMk hπ_traj) fun x₀ hx₀ ↦ ?_
    have hmem : closedLoopTraj f π x₀ t ∈ X :=
      closedLoopTraj_mem f π X U hf_inv hπ_mem hx₀ t
    exact ⟨hmem, hπ_mem _ hmem⟩

/-- Continuity on an invariant state set `X` of the closed-loop flow map induced by a neural
policy `neuralPolicy M θ` with continuous layer activations when `f` is continuous on `X ×ˢ U`. -/
theorem continuousOn_closedLoopTraj_neuralPolicy {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (f : EuclideanSpace ℝ (Fin (M.width 0)) →
      EuclideanSpace ℝ (Fin (M.width (Fin.last L))) →
      EuclideanSpace ℝ (Fin (M.width 0)))
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0))))
    (U : Set (EuclideanSpace ℝ (Fin (M.width (Fin.last L)))))
    (hf_cont : ContinuousOn (Function.uncurry f) (X ×ˢ U))
    (hf_inv : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    (hact : ∀ ℓ, Continuous (M.activation ℓ))
    (hπ_mem : ∀ x ∈ X, neuralPolicy M θ x ∈ U) (t : ℕ) :
    ContinuousOn (fun x₀ ↦ closedLoopTraj f (neuralPolicy M θ) x₀ t) X :=
  continuousOn_closedLoopTraj f (neuralPolicy M θ) X U hf_cont hf_inv
    (continuous_neuralPolicy M θ hact).continuousOn hπ_mem t

end ParametricPolicy

end Papers.arxiv_2507_02953
