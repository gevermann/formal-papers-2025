module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Othmane, Kathrin Flaßkamp, "Neural
   network-enhanced integrators for simulating ordinary differential equations",
   arXiv:2504.05493v2, https://arxiv.org/abs/2504.05493v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Dynamics.Flow.OfLipschitz
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Analysis.ODE.Gronwall

/-!
# Problem Statement, Classical Explicit Schemes, and Neural Network Regularity

Formalizes the initial value problem, exact solution flow, explicit one-step numerical schemes,
local truncation error, order of accuracy, Forward Euler and Heun schemes, and Lipschitz regularity
of feedforward neural networks from Sections 2 and 3.1 of Othmane and Flaßkamp (`arXiv:2504.05493`).

## Main declarations

- `paramFlow`, `paramFlow_zero`, `hasDerivAt_paramFlow`, `eq_paramFlow`, `paramFlow_add`,
  `lipschitzWith_paramFlow`, `IsIVPSolutionOn`, `eqOn_of_isIVPSolutionOn`: parameterized
  autonomous ODE flow via `TauCeti.flowOfLipschitz` and local-in-domain uniqueness.
- `discreteTrajectory`, `stepLocalError`, `localError`, `HasIntegratorOrder`: one-step discrete
  trajectories, local truncation error, and order of accuracy.
- `eulerDiscreteFlow`, `eulerDiscreteFlow_apply`, `lipschitzWith_eulerDiscreteFlow`,
  `norm_eulerDiscreteFlow_localError_le`, `hasIntegratorOrder_eulerDiscreteFlow`: Forward Euler
  discrete flow and its quadratic local error bound.
- `heunDiscreteFlow`, `heunDiscreteFlow_eq_explicitStep`, `heunDiscreteFlow_apply`,
  `hasLipschitzIncrement_heunDiscreteFlow`, `norm_heunDiscreteFlow_localError_le`,
  `hasIntegratorOrder_heunDiscreteFlow`: Heun's explicit trapezoidal scheme via
  `ButcherTableau` and `heunStep`.
- `lipschitzWith_multidimAct`, `lipschitzWith_multidimAct_euclid`,
  `affineLayerSupLip`, `lipschitzWith_affineLayer_eval`, `affineLayerFrobLip`,
  `lipschitzWith_affineLayer_eval_euclid`, `annSupLip`, `lipschitzWith_ann_realize`,
  `annFrobLip`, `lipschitzWith_ann_realizeEuclidVec`, `lipschitzWith_append_left`: Lipschitz
  continuity of feedforward neural networks in both supremum and Euclidean norms.

## Source correspondence

- `main.tex` (`arXiv:2504.05493`):
  - Section 2 (`\label{sec:Problem_statement}`, Eq. `\eqref{eq:ODE}`, `\eqref{eq:explicit_num}`):
    `paramFlow`, `IsIVPSolutionOn`, `discreteTrajectory`, `localError`, `HasIntegratorOrder`.
  - Example 1 (`\label{exmp:Euler}`): `eulerDiscreteFlow`, `eulerDiscreteFlow_apply`,
    `lipschitzWith_eulerDiscreteFlow`, `norm_eulerDiscreteFlow_localError_le`,
    `hasIntegratorOrder_eulerDiscreteFlow`.
  - Example 2 (`\label{exmp:Heun}`): `heunDiscreteFlow`, `heunDiscreteFlow_eq_explicitStep`,
    `heunDiscreteFlow_apply`, `hasLipschitzIncrement_heunDiscreteFlow`,
    `norm_heunDiscreteFlow_localError_le`, `hasIntegratorOrder_heunDiscreteFlow`.
  - Section 3.1 (Feedforward neural networks): `lipschitzWith_multidimAct`,
    `lipschitzWith_ann_realize`, `lipschitzWith_ann_realizeEuclidVec`,
    `lipschitzWith_append_left`.

-/

namespace Papers.arxiv_2504_05493

open scoped NNReal

@[expose] public section

/-! ### Section 2: Initial Value Problem, Exact Flow, and One-Step Schemes -/

section IVPAndFlow

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact solution flow `ν_t(x₀, p₀)` of the parameterized autonomous initial value problem
`dx/dt = f(x(t), p₀)`, `x(0) = x₀` on a Banach space `E`, defined via `TauCeti.flowOfLipschitz`. -/
noncomputable def paramFlow [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (t : ℝ) (x₀ : E) : E :=
  TauCeti.flowOfLipschitz (fun x ↦ f (x, p₀)) hf t x₀

/-- Definitional unfolding of `paramFlow`. -/
lemma paramFlow_def [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun x ↦ f (x, p₀))) :
    paramFlow f p₀ hf = fun t x₀ ↦ TauCeti.flowOfLipschitz (fun x ↦ f (x, p₀)) hf t x₀ := rfl

/-- At `t = 0`, `paramFlow f p₀ hf 0 x₀` equals the initial state `x₀`. -/
@[simp, grind =]
lemma paramFlow_zero [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (x₀ : E) :
    paramFlow f p₀ hf 0 x₀ = x₀ :=
  Flow.map_zero_apply (TauCeti.flowOfLipschitz (fun x ↦ f (x, p₀)) hf) x₀

/-- Along `t ↦ paramFlow f p₀ hf t x₀`, the derivative equals `f (paramFlow f p₀ hf t x₀, p₀)`. -/
theorem hasDerivAt_paramFlow [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ paramFlow f p₀ hf s x₀) (f (paramFlow f p₀ hf t x₀, p₀)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz hf x₀ t

/-- Uniqueness of global solutions to `dx/dt = f(x(t), p₀)`: any global solution equals
`paramFlow f p₀ hf t (x 0)`. -/
theorem eq_paramFlow [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun x ↦ f (x, p₀))) {x : ℝ → E}
    (hx : ∀ t, HasDerivAt x (f (x t, p₀)) t) (t : ℝ) :
    x t = paramFlow f p₀ hf t (x 0) :=
  TauCeti.eq_flowOfLipschitz hf hx t

/-- Flow semigroup identity `ν_{s + t}(x₀, p₀) = ν_s(ν_t(x₀, p₀), p₀)`. -/
theorem paramFlow_add [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (x₀ : E) (s t : ℝ) :
    paramFlow f p₀ hf (s + t) x₀ = paramFlow f p₀ hf s (paramFlow f p₀ hf t x₀) :=
  Flow.map_add (TauCeti.flowOfLipschitz (fun x ↦ f (x, p₀)) hf) s t x₀

/-- Global Lipschitz continuity of `paramFlow f p₀ hf t` with respect to the initial state. -/
theorem lipschitzWith_paramFlow [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (t : ℝ) :
    LipschitzWith (Real.exp (K * |t|)).toNNReal (paramFlow f p₀ hf t) :=
  TauCeti.lipschitzWith_flowOfLipschitz hf t

/-- Grönwall distance bound between two trajectories of `paramFlow f p₀ hf`. -/
theorem dist_paramFlow_le [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (x y : E) (t : ℝ) :
    dist (paramFlow f p₀ hf t x) (paramFlow f p₀ hf t y) ≤ dist x y * Real.exp (K * |t|) := by
  simp only [paramFlow, TauCeti.flowOfLipschitz_apply]
  exact ODE.dist_globalSolution_le (fun z ↦ f (z, p₀)) hf x y t

/-- Solution predicate for an initial value problem on a state subset `S_x ⊆ E` and time interval
`[0, T]`. -/
def IsIVPSolutionOn (f : E × P → E) (S_x : Set E) (p₀ : P) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ S_x) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (x t, p₀)) (Set.Icc 0 T) t)

/-- Definitional unfolding of `IsIVPSolutionOn`. -/
lemma isIVPSolutionOn_def (f : E × P → E) (S_x : Set E) (p₀ : P) (x₀ : E) (T : ℝ) (x : ℝ → E) :
    IsIVPSolutionOn f S_x p₀ x₀ T x =
      (x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ S_x) ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (x t, p₀)) (Set.Icc 0 T) t)) := rfl

/-- Characterization of `IsIVPSolutionOn`. -/
@[simp, grind =]
lemma isIVPSolutionOn_iff {f : E × P → E} {S_x : Set E} {p₀ : P} {x₀ : E} {T : ℝ}
    {x : ℝ → E} :
    IsIVPSolutionOn f S_x p₀ x₀ T x ↔
      x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ S_x) ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (x t, p₀)) (Set.Icc 0 T) t) := Iff.rfl

/-- Uniqueness of solutions to `IsIVPSolutionOn` when `y ↦ f (y, p₀)` is Lipschitz on `S_x`. -/
theorem eqOn_of_isIVPSolutionOn {f : E × P → E} {S_x : Set E} {K : ℝ≥0} {p₀ : P} {x₀ : E}
    {T : ℝ} {x y : ℝ → E}
    (hf : LipschitzOnWith K (fun z ↦ f (z, p₀)) S_x)
    (hx : IsIVPSolutionOn f S_x p₀ x₀ T x) (hy : IsIVPSolutionOn f S_x p₀ x₀ T y) :
    Set.EqOn x y (Set.Icc 0 T) := by
  intro t ht
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun s hs ↦ (hx.2.2 s hs).continuousWithinAt
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    fun s hs ↦ (hy.2.2 s hs).continuousWithinAt
  have hx_r : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt x (f (x s, p₀)) (Set.Ici s) s :=
    fun s hs ↦ (hx.2.2 s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hy_r : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt y (f (y s, p₀)) (Set.Ici s) s :=
    fun s hs ↦ (hy.2.2 s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ z ↦ f (z, p₀))
    (s := fun _ ↦ S_x) (a := 0) (b := T) (δ := 0) (fun _ _ ↦ hf) hx_cont hx_r
    (fun s hs ↦ hx.2.1 s (Set.Ico_subset_Icc_self hs)) hy_cont hy_r
    (fun s hs ↦ hy.2.1 s (Set.Ico_subset_Icc_self hs))
    (by simp [hx.1, hy.1]) t ht
  simpa using hdist

end IVPAndFlow

section DiscreteSchemes

variable {E P : Type*}

/-- Discrete trajectory `\tilde{x}_{k+1} = η_h(\tilde{x}_k)` with `\tilde{x}_0 = x₀`. -/
def discreteTrajectory (η : ℝ → E → E) (h : ℝ) (x₀ : E) (k : ℕ) : E :=
  (η h)^[k] x₀

/-- Definitional unfolding of `discreteTrajectory`. -/
lemma discreteTrajectory_def (η : ℝ → E → E) (h : ℝ) (x₀ : E) :
    discreteTrajectory η h x₀ = fun k ↦ (η h)^[k] x₀ := rfl

/-- Initial state `\tilde{x}_0 = x₀` of `discreteTrajectory`. -/
@[simp, grind =]
lemma discreteTrajectory_zero (η : ℝ → E → E) (h : ℝ) (x₀ : E) :
    discreteTrajectory η h x₀ 0 = x₀ := rfl

/-- One-step recursion `\tilde{x}_{k+1} = η_h(\tilde{x}_k)` of `discreteTrajectory`. -/
@[simp, grind =]
lemma discreteTrajectory_succ (η : ℝ → E → E) (h : ℝ) (x₀ : E) (k : ℕ) :
    discreteTrajectory η h x₀ (k + 1) = η h (discreteTrajectory η h x₀ k) :=
  Function.iterate_succ_apply' (η h) k x₀

/-- Single-step local truncation error `ν_{(k+1)h}(x₀) - η_h(ν_{kh}(x₀))` for a parameter-free
flow `ν`. -/
def stepLocalError [Sub E] (ν η : ℝ → E → E) (h : ℝ) (k : ℕ) (x₀ : E) : E :=
  ν ((k + 1 : ℕ) * h) x₀ - η h (ν (k * h) x₀)

/-- Definitional unfolding of `stepLocalError`. -/
lemma stepLocalError_def [Sub E] (ν η : ℝ → E → E) (h : ℝ) (k : ℕ) (x₀ : E) :
    stepLocalError ν η h k x₀ = ν ((k + 1 : ℕ) * h) x₀ - η h (ν (k * h) x₀) := rfl

/-- Evaluation formula for `stepLocalError`. -/
@[simp, grind =]
lemma stepLocalError_apply [Sub E] (ν η : ℝ → E → E) (h : ℝ) (k : ℕ) (x₀ : E) :
    stepLocalError ν η h k x₀ = ν ((k + 1 : ℕ) * h) x₀ - η h (ν (k * h) x₀) := rfl

/-- Parameterized local truncation error `r(k, x₀, p₀) = ν_{(k+1)h}(x₀, p₀) - η_h(ν_{kh}(x₀, p₀))`
from Eq. `\eqref{eq:local_error}`. -/
def localError [Sub E] (ν : ℝ → E → P → E) (η : ℝ → E → E) (h : ℝ) (k : ℕ) (x₀ : E) (p₀ : P) :
    E :=
  ν ((k + 1 : ℕ) * h) x₀ p₀ - η h (ν (k * h) x₀ p₀)

/-- Definitional unfolding of `localError`. -/
lemma localError_def [Sub E] (ν : ℝ → E → P → E) (η : ℝ → E → E) (h : ℝ) (k : ℕ) (x₀ : E)
    (p₀ : P) :
    localError ν η h k x₀ p₀ = ν ((k + 1 : ℕ) * h) x₀ p₀ - η h (ν (k * h) x₀ p₀) := rfl

/-- Evaluation formula for `localError`. -/
@[simp, grind =]
lemma localError_apply [Sub E] (ν : ℝ → E → P → E) (η : ℝ → E → E) (h : ℝ) (k : ℕ) (x₀ : E)
    (p₀ : P) :
    localError ν η h k x₀ p₀ = ν ((k + 1 : ℕ) * h) x₀ p₀ - η h (ν (k * h) x₀ p₀) := rfl

/-- `localError` relates to `localTruncationDefect` via negation along the exact flow. -/
lemma localError_eq_neg_localTruncationDefect [AddCommGroup E] (ν : ℝ → E → P → E)
    (η : ℝ → E → E) (h : ℝ) (k : ℕ) (x₀ : E) (p₀ : P)
    (hflow : ν ((k + 1 : ℕ) * h) x₀ p₀ = ν h (ν (k * h) x₀ p₀) p₀) :
    localError ν η h k x₀ p₀ =
      -localTruncationDefect η (fun τ z ↦ ν τ z p₀) h (ν (k * h) x₀ p₀) := by
  rw [localError_apply, hflow, localTruncationDefect_apply, neg_sub]

/-- A numerical scheme `η` has order of accuracy `p` relative to flow `ν` if its single-step
local error `‖ν_h(x₀) - η_h(x₀)‖` is `O(h^{p+1})` as `h → 0⁺`. -/
def HasIntegratorOrder [NormedAddCommGroup E] (ν η : ℝ → E → E) (p : ℕ) : Prop :=
  ∀ x₀ : E, ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ‖ν h x₀ - η h x₀‖ ≤ C * h ^ (p + 1)

/-- Definitional unfolding of `HasIntegratorOrder`. -/
lemma hasIntegratorOrder_def [NormedAddCommGroup E] (ν η : ℝ → E → E) (p : ℕ) :
    HasIntegratorOrder ν η p =
      (∀ x₀ : E, ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ‖ν h x₀ - η h x₀‖ ≤ C * h ^ (p + 1)) :=
  rfl

/-- Characterization of `HasIntegratorOrder`. -/
@[simp, grind =]
lemma hasIntegratorOrder_iff [NormedAddCommGroup E] {ν η : ℝ → E → E} {p : ℕ} :
    HasIntegratorOrder ν η p ↔
      ∀ x₀ : E, ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ‖ν h x₀ - η h x₀‖ ≤ C * h ^ (p + 1) :=
  Iff.rfl

end DiscreteSchemes

/-! ### Example 1 and Example 2: Forward Euler and Heun Methods -/

section ClassicalExamples

variable {E P : Type*}

/-- Forward Euler discrete flow `η_h(x) = x + h • f(x, p₀)` (Example 1, `\label{exmp:Euler}`),
defined via `forwardEulerTableau.explicitStep`. -/
def eulerDiscreteFlow [AddCommMonoid E] [Module ℝ E] (f : E × P → E) (p₀ : P) (h : ℝ) (x : E) :
    E :=
  forwardEulerTableau.explicitStep (fun y ↦ f (y, p₀)) h x

/-- Definitional unfolding of `eulerDiscreteFlow`. -/
lemma eulerDiscreteFlow_def [AddCommMonoid E] [Module ℝ E] (f : E × P → E) (p₀ : P) (h : ℝ) :
    eulerDiscreteFlow f p₀ h = forwardEulerTableau.explicitStep (fun y ↦ f (y, p₀)) h := rfl

/-- Closed-form evaluation `eulerDiscreteFlow f p₀ h x = x + h • f (x, p₀)` matching Example 1. -/
@[simp, grind =]
theorem eulerDiscreteFlow_apply [AddCommMonoid E] [Module ℝ E] (f : E × P → E) (p₀ : P) (h : ℝ)
    (x : E) :
    eulerDiscreteFlow f p₀ h x = x + h • f (x, p₀) := by
  rw [eulerDiscreteFlow, ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_one]
  simp

/-- Global Lipschitz constant `1 + ‖h‖₊ * L` for `eulerDiscreteFlow f p₀ h`. -/
theorem lipschitzWith_eulerDiscreteFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × P → E) (p₀ : P) {L : ℝ≥0} (hf : LipschitzWith L (fun y ↦ f (y, p₀))) (h : ℝ) :
    LipschitzWith (1 + ‖h‖₊ * L) (eulerDiscreteFlow f p₀ h) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [dist_eq_norm, eulerDiscreteFlow_apply, NNReal.coe_add, NNReal.coe_one,
    NNReal.coe_mul, coe_nnNorm]
  have hsplit : u + h • f (u, p₀) - (v + h • f (v, p₀)) =
      (u - v) + h • (f (u, p₀) - f (v, p₀)) := by
    rw [smul_sub]; abel
  have hnorm := hsplit ▸ norm_add_le (u - v) (h • (f (u, p₀) - f (v, p₀)))
  rw [norm_smul] at hnorm
  have hfuv : ‖f (u, p₀) - f (v, p₀)‖ ≤ (L : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul u v
  linarith [mul_le_mul_of_nonneg_left hfuv (norm_nonneg h)]

private lemma norm_le_of_hasDerivWithinAt_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma norm_sub_euler_le_of_second_deriv [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {h M₂ : ℝ} (hh : 0 < h) (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 h))
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 γ (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖γ h - (γ 0 + h • iteratedDerivWithin 1 γ (Set.Icc 0 h) 0)‖ ≤ M₂ / 2 * h ^ 2 := by
  let y1 := iteratedDerivWithin 1 γ (Set.Icc 0 h)
  let y2 := iteratedDerivWithin 2 γ (Set.Icc 0 h)
  let G : ℝ → E := fun u ↦ γ (h - u) + u • y1 (h - u) - γ h
  have hmaps : ∀ u ∈ Set.Icc 0 h, h - u ∈ Set.Icc 0 h :=
    fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hG : ∀ u ∈ Set.Icc 0 h, HasDerivWithinAt G (-(u • y2 (h - u))) (Set.Icc 0 h) u := by
    intro u hu
    have h0' : HasDerivWithinAt γ (y1 (h - u)) (Set.Icc 0 h) (h - u) := by
      have h0d : HasDerivWithinAt (iteratedDerivWithin 0 γ (Set.Icc 0 h))
          (iteratedDerivWithin 1 γ (Set.Icc 0 h) (h - u)) (Set.Icc 0 h) (h - u) := by
        rw [iteratedDerivWithin_succ]
        exact (hγ.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num)
          (uniqueDiffOn_Icc hh) (h - u) (hmaps u hu)).hasDerivWithinAt
      exact h0d.congr (fun s _ ↦ (congrFun iteratedDerivWithin_zero s).symm)
        (congrFun iteratedDerivWithin_zero (h - u)).symm
    have h1' : HasDerivWithinAt y1 (y2 (h - u)) (Set.Icc 0 h) (h - u) := by
      dsimp only [y1, y2]
      rw [iteratedDerivWithin_succ (n := 1)]
      exact (hγ.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Icc hh) (h - u) (hmaps u hu)).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ h - s) (-1 : ℝ) (Set.Icc 0 h) u := by
      simpa using (hasDerivWithinAt_id u (Set.Icc 0 h)).const_sub h
    have h0 : HasDerivWithinAt (fun s ↦ γ (h - s)) ((-1 : ℝ) • y1 (h - u)) (Set.Icc 0 h) u :=
      h0'.scomp u hlin hmaps
    have h1 : HasDerivWithinAt (fun s ↦ y1 (h - s)) ((-1 : ℝ) • y2 (h - u)) (Set.Icc 0 h) u :=
      h1'.scomp u hlin hmaps
    exact ((h0.add ((hasDerivWithinAt_id u _).smul h1)).sub_const (γ h)).congr_deriv
      (by dsimp only [y1, y2, id]; module)
  have hbound := norm_le_of_hasDerivWithinAt_le (G := G) (G' := fun u ↦ -(u • y2 (h - u)))
    (B := fun u ↦ M₂ * u ^ 2 / 2) (B' := fun u ↦ M₂ * u) hh.le (by simp [G]) (by simp) hG
    (fun u ↦ (((hasDerivAt_pow 2 u).const_mul M₂).div_const 2).congr_deriv (by ring))
    (fun u hu ↦ by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_left
        (hM₂ (h - u) (hmaps u (Set.Ico_subset_Icc_self hu))) hu.1).trans_eq (by ring))
  have heq : ‖γ h - (γ 0 + h • y1 0)‖ = ‖G h‖ := by
    rw [← norm_neg]
    congr 1
    simp only [G, sub_self]
    abel
  rw [heq]
  exact hbound.trans_eq (by ring)

/-- Quadratic local truncation error bound `‖γ h - eulerDiscreteFlow f p₀ h (γ 0)‖ ≤ M₂ / 2 * h ^ 2`
along any `C^2` solution `γ` of `γ'(t) = f(γ(t), p₀)` on `[0, h]`. -/
theorem norm_eulerDiscreteFlow_localError_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × P → E) (p₀ : P) {γ : ℝ → E} {h M₂ : ℝ} (hh : 0 < h)
    (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 h))
    (hγ_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt γ (f (γ t, p₀)) (Set.Icc 0 h) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 γ (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖γ h - eulerDiscreteFlow f p₀ h (γ 0)‖ ≤ M₂ / 2 * h ^ 2 := by
  have hy1 : iteratedDerivWithin 1 γ (Set.Icc 0 h) 0 = f (γ 0, p₀) := by
    rw [iteratedDerivWithin_one]
    exact (hγ_ode 0 ⟨le_rfl, hh.le⟩).derivWithin (uniqueDiffOn_Icc hh 0 ⟨le_rfl, hh.le⟩)
  rw [eulerDiscreteFlow_apply, ← hy1]
  exact norm_sub_euler_le_of_second_deriv hh hγ hM₂

/-- Forward Euler has order of accuracy `1` along `paramFlow f p₀ hf` whenever `y ↦ f (y, p₀)` is
globally Lipschitz and `C^2`. -/
theorem hasIntegratorOrder_eulerDiscreteFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun y ↦ f (y, p₀)))
    (hf_cd : ContDiff ℝ 2 (fun y ↦ f (y, p₀))) :
    HasIntegratorOrder (paramFlow f p₀ hf) (eulerDiscreteFlow f p₀) 1 := by
  intro x₀
  have hflow_cd :
      ContDiff ℝ 2 (Function.uncurry (TauCeti.flowOfLipschitz (fun y ↦ f (y, p₀)) hf)) :=
    TauCeti.contDiff_flowOfLipschitz 1 (fun y ↦ f (y, p₀)) hf (by exact_mod_cast hf_cd)
  let γ : ℝ → E := fun t ↦ paramFlow f p₀ hf t x₀
  have hγ_cd : ContDiff ℝ 2 γ :=
    hflow_cd.comp (contDiff_id.prodMk contDiff_const)
  have hcont2 : Continuous (iteratedDeriv 2 γ) :=
    hγ_cd.continuous_iteratedDeriv (m := 2) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont2.continuousOn (s := Set.Icc 0 1))
  refine ⟨max M₂ 0 / 2, by positivity, 1, zero_lt_one, fun h hh ↦ ?_⟩
  have hbound : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 γ (Set.Icc 0 h) t‖ ≤ max M₂ 0 := by
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh.1)
      (hγ_cd.contDiffAt.of_le (by norm_num)) ht]
    exact (hM₂ t ⟨ht.1, ht.2.trans hh.2⟩).trans (le_max_left M₂ 0)
  have hloc := norm_eulerDiscreteFlow_localError_le f p₀ hh.1
    (hγ_cd.contDiffOn (s := Set.Icc 0 h))
    (fun t _ ↦ (hasDerivAt_paramFlow f p₀ hf x₀ t).hasDerivWithinAt) hbound
  simpa [γ, paramFlow_zero] using hloc

/-- Heun's explicit trapezoidal discrete flow
`η_h(x) = x + (h / 2) • (f(x, p₀) + f(x + h • f(x, p₀), p₀))` (Example 2, `\label{exmp:Heun}`). -/
noncomputable def heunDiscreteFlow [AddCommMonoid E] [Module ℝ E] (f : E × P → E) (p₀ : P)
    (h : ℝ) (x : E) : E :=
  heunStep (fun y ↦ f (y, p₀)) h x

/-- Definitional unfolding of `heunDiscreteFlow`. -/
lemma heunDiscreteFlow_def [AddCommMonoid E] [Module ℝ E] (f : E × P → E) (p₀ : P) (h : ℝ) :
    heunDiscreteFlow f p₀ h = heunStep (fun y ↦ f (y, p₀)) h := rfl

/-- Identification of `heunDiscreteFlow` with `heunTableau.explicitStep`. -/
theorem heunDiscreteFlow_eq_explicitStep [AddCommMonoid E] [Module ℝ E] (f : E × P → E) (p₀ : P)
    (h : ℝ) (x : E) :
    heunDiscreteFlow f p₀ h x = heunTableau.explicitStep (fun y ↦ f (y, p₀)) h x :=
  (heunTableau_explicitStep_eq_heunStep (fun y ↦ f (y, p₀)) h x).symm

/-- Closed-form evaluation of `heunDiscreteFlow` matching Example 2 (`\label{exmp:Heun}`). -/
@[simp, grind =]
theorem heunDiscreteFlow_apply [AddCommMonoid E] [Module ℝ E] (f : E × P → E) (p₀ : P) (h : ℝ)
    (x : E) :
    heunDiscreteFlow f p₀ h x = x + (h / 2) • (f (x, p₀) + f (x + h • f (x, p₀), p₀)) := rfl

/-- Sharp Lipschitz increment bound `L + h₀ * L ^ 2 / 2` for `heunDiscreteFlow f p₀` on
`(0, h₀]`. -/
theorem hasLipschitzIncrement_heunDiscreteFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × P → E) (p₀ : P) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f (u, p₀) - f (v, p₀)‖ ≤ L * ‖u - v‖) (h₀ : ℝ) :
    HasLipschitzIncrement (heunDiscreteFlow f p₀) h₀ (L + h₀ * L ^ 2 / 2) :=
  heun_hasLipschitzIncrement hL hf h₀

/-- Cubic local truncation error bound for `heunDiscreteFlow` along any `C^3` solution `γ` on
`[0, h]`, delegating directly to `norm_heunStep_local_error_le`. -/
theorem norm_heunDiscreteFlow_localError_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × P → E) (p₀ : P) {γ : ℝ → E} {L h M₂ M₃ : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f (u, p₀) - f (v, p₀)‖ ≤ L * ‖u - v‖)
    (hγ : ContDiffOn ℝ 3 γ (Set.Icc 0 h))
    (hγ_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt γ (f (γ t, p₀)) (Set.Icc 0 h) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 γ (Set.Icc 0 h) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 γ (Set.Icc 0 h) t‖ ≤ M₃) :
    ‖γ h - heunDiscreteFlow f p₀ h (γ 0)‖ ≤ (L * M₂ / 4 + M₃ / 12) * h ^ 3 := by
  rw [norm_sub_rev]
  exact norm_heunStep_local_error_le hh hL hf hγ hγ_ode hM₂ hM₃

/-- Heun's method has order of accuracy `2` along `paramFlow f p₀ hf` whenever `y ↦ f (y, p₀)` is
globally Lipschitz and `C^3`. -/
theorem hasIntegratorOrder_heunDiscreteFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E × P → E) {K : ℝ≥0} (p₀ : P)
    (hf : LipschitzWith K (fun y ↦ f (y, p₀)))
    (hf_cd : ContDiff ℝ 3 (fun y ↦ f (y, p₀))) :
    HasIntegratorOrder (paramFlow f p₀ hf) (heunDiscreteFlow f p₀) 2 := by
  intro x₀
  have hflow_cd :
      ContDiff ℝ 3 (Function.uncurry (TauCeti.flowOfLipschitz (fun y ↦ f (y, p₀)) hf)) :=
    TauCeti.contDiff_flowOfLipschitz 2 (fun y ↦ f (y, p₀)) hf (by exact_mod_cast hf_cd)
  let γ : ℝ → E := fun t ↦ paramFlow f p₀ hf t x₀
  have hγ_cd : ContDiff ℝ 3 γ := hflow_cd.comp (contDiff_id.prodMk contDiff_const)
  have hcont2 : Continuous (iteratedDeriv 2 γ) :=
    hγ_cd.continuous_iteratedDeriv (m := 2) (by norm_num)
  have hcont3 : Continuous (iteratedDeriv 3 γ) :=
    hγ_cd.continuous_iteratedDeriv (m := 3) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont2.continuousOn (s := Set.Icc 0 1))
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont3.continuousOn (s := Set.Icc 0 1))
  refine ⟨(K : ℝ) * max M₂ 0 / 4 + max M₃ 0 / 12, by positivity, 1, zero_lt_one, fun h hh ↦ ?_⟩
  have hb2 : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 γ (Set.Icc 0 h) t‖ ≤ max M₂ 0 := by
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh.1)
      (hγ_cd.contDiffAt.of_le (by norm_num)) ht]
    exact (hM₂ t ⟨ht.1, ht.2.trans hh.2⟩).trans (le_max_left M₂ 0)
  have hb3 : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 γ (Set.Icc 0 h) t‖ ≤ max M₃ 0 := by
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh.1)
      (hγ_cd.contDiffAt.of_le (by norm_num)) ht]
    exact (hM₃ t ⟨ht.1, ht.2.trans hh.2⟩).trans (le_max_left M₃ 0)
  have hloc := norm_heunDiscreteFlow_localError_le f p₀ hh.1 K.coe_nonneg
    (fun u v ↦ by simpa [dist_eq_norm] using hf.dist_le_mul u v)
    (hγ_cd.contDiffOn (s := Set.Icc 0 h))
    (fun t _ ↦ (hasDerivAt_paramFlow f p₀ hf x₀ t).hasDerivWithinAt) hb2 hb3
  simpa [γ, paramFlow_zero] using hloc

end ClassicalExamples

/-! ### Section 3.1: Feedforward Neural Networks and Lipschitz Continuity -/

section NeuralNetworkLipschitz

/-- Componentwise stacked activation `Ξ(x) = (ξ(x₁), ..., ξ(x_d))` (`NeuralNetwork.multidimAct ξ`)
preserves global Lipschitz continuity on `Fin d → ℝ`. -/
theorem lipschitzWith_multidimAct {ξ : ℝ → ℝ} {K : ℝ≥0} (hξ : LipschitzWith K ξ) (d : ℕ) :
    LipschitzWith K (NeuralNetwork.multidimAct ξ (d := d)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro i
  simp only [NeuralNetwork.multidimAct_apply]
  exact (hξ.dist_le_mul (x i) (y i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)

/-- Componentwise stacked activation `Ξ` preserves global Lipschitz continuity in the Euclidean
`ℓ²` norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_multidimAct_euclid {ξ : ℝ → ℝ} {K : ℝ≥0} (hξ : LipschitzWith K ξ) (d : ℕ) :
    LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (NeuralNetwork.multidimAct ξ x.ofLp)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [EuclideanSpace.dist_eq, NeuralNetwork.multidimAct_apply, Real.dist_eq]
  calc
    Real.sqrt (∑ i : Fin d, |ξ (x i) - ξ (y i)| ^ 2)
        ≤ Real.sqrt (∑ i : Fin d, ((K : ℝ) * |x i - y i|) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have hi : |ξ (x i) - ξ (y i)| ≤ (K : ℝ) * |x i - y i| := by
            simpa [Real.dist_eq] using hξ.dist_le_mul (x i) (y i)
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = Real.sqrt ((K : ℝ) ^ 2 * ∑ i : Fin d, |x i - y i| ^ 2) := by
          simp_rw [mul_pow, ← Finset.mul_sum]
    _ = (K : ℝ) * Real.sqrt (∑ i : Fin d, |x i - y i| ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg (K : ℝ)), Real.sqrt_sq K.coe_nonneg]

/-- Row-sum (`ℓ^∞` operator) Lipschitz bound for an `AffineLayer m n`. -/
noncomputable def affineLayerSupLip {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin m, ‖L.weight i j‖₊

/-- Definitional unfolding of `affineLayerSupLip`. -/
lemma affineLayerSupLip_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerSupLip L = Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin m, ‖L.weight i j‖₊ := rfl

/-- An affine layer `L : AffineLayer m n` is `affineLayerSupLip L`-Lipschitz in the supremum
norm on `Fin m → ℝ`. -/
theorem lipschitzWith_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    LipschitzWith (affineLayerSupLip L) L.eval := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_pi_le_iff (mul_nonneg (affineLayerSupLip L).coe_nonneg dist_nonneg)]
  intro i
  rw [Real.dist_eq, NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
  have hsub : ((L.weight.mulVec x) i + L.bias i) - ((L.weight.mulVec y) i + L.bias i) =
      ∑ j : Fin m, L.weight i j * (x j - y j) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]
    ring
  rw [hsub]
  calc
    |∑ j : Fin m, L.weight i j * (x j - y j)|
        ≤ ∑ j : Fin m, |L.weight i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |L.weight i j| * |x j - y j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin m, |L.weight i j| * dist x y :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist x y j)
              (abs_nonneg _)
    _ = (∑ j : Fin m, |L.weight i j|) * dist x y := (Finset.sum_mul _ _ _).symm
    _ ≤ (affineLayerSupLip L : ℝ) * dist x y := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          have hle : ((∑ j : Fin m, ‖L.weight i j‖₊ : ℝ≥0) : ℝ) ≤ (affineLayerSupLip L : ℝ) :=
            NNReal.coe_le_coe.mpr
              (Finset.le_sup (f := fun r : Fin n ↦ ∑ j : Fin m, ‖L.weight r j‖₊)
                (Finset.mem_univ i))
          simpa using hle

/-- Frobenius norm Lipschitz bound for an `AffineLayer m n` on Euclidean space. -/
noncomputable def affineLayerFrobLip {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℝ≥0 :=
  Real.toNNReal (Real.sqrt (∑ i : Fin n, ∑ j : Fin m, L.weight i j ^ 2))

/-- Definitional unfolding of `affineLayerFrobLip`. -/
lemma affineLayerFrobLip_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerFrobLip L =
      Real.toNNReal (Real.sqrt (∑ i : Fin n, ∑ j : Fin m, L.weight i j ^ 2)) := rfl

/-- An affine layer `L : AffineLayer m n` is `affineLayerFrobLip L`-Lipschitz with respect to
Euclidean `ℓ²` norms on `EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_affineLayer_eval_euclid {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    LipschitzWith (affineLayerFrobLip L)
      (fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (L.eval x.ofLp)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [EuclideanSpace.dist_eq, NeuralNetwork.AffineLayer.eval_apply, Real.dist_eq,
    affineLayerFrobLip, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hrow : ∀ i : Fin n,
      |((L.weight.mulVec x.ofLp i + L.bias i) - (L.weight.mulVec y.ofLp i + L.bias i))| ^ 2 ≤
        (∑ j : Fin m, L.weight i j ^ 2) * ∑ j : Fin m, |x j - y j| ^ 2 := by
    intro i
    have hsub : (L.weight.mulVec x.ofLp i + L.bias i) - (L.weight.mulVec y.ofLp i + L.bias i) =
        ∑ j : Fin m, L.weight i j * (x j - y j) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]
      ring
    rw [hsub, sq_abs]
    simpa [sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ L.weight i j) (fun j ↦ x j - y j))
  calc
    Real.sqrt (∑ i : Fin n,
        |((L.weight.mulVec x.ofLp i + L.bias i) - (L.weight.mulVec y.ofLp i + L.bias i))| ^ 2)
        ≤ Real.sqrt (∑ i : Fin n,
            (∑ j : Fin m, L.weight i j ^ 2) * ∑ j : Fin m, |x j - y j| ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hrow i)
    _ = Real.sqrt ((∑ i : Fin n, ∑ j : Fin m, L.weight i j ^ 2) *
          ∑ j : Fin m, |x j - y j| ^ 2) := by rw [← Finset.sum_mul]
    _ = Real.sqrt (∑ i : Fin n, ∑ j : Fin m, L.weight i j ^ 2) *
          Real.sqrt (∑ j : Fin m, |x j - y j| ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

/-- Recursive supremum-norm Lipschitz bound for an `ANNChain m n` with `K_ξ`-Lipschitz
activation. -/
noncomputable def annChainSupLip {m n : ℕ} : NeuralNetwork.ANNChain m n → ℝ≥0 → ℝ≥0
  | NeuralNetwork.ANNChain.single L, _ => affineLayerSupLip L
  | NeuralNetwork.ANNChain.cons head tail, K_ξ =>
      annChainSupLip tail K_ξ * (K_ξ * affineLayerSupLip head)

/-- Definitional unfolding of `annChainSupLip` on a single layer. -/
@[simp, grind =]
lemma annChainSupLip_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (K_ξ : ℝ≥0) :
    annChainSupLip (NeuralNetwork.ANNChain.single L) K_ξ = affineLayerSupLip L := rfl

/-- Definitional unfolding of `annChainSupLip` on a cons chain. -/
@[simp, grind =]
lemma annChainSupLip_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (K_ξ : ℝ≥0) :
    annChainSupLip (NeuralNetwork.ANNChain.cons head tail) K_ξ =
      annChainSupLip tail K_ξ * (K_ξ * affineLayerSupLip head) := rfl

/-- Every `ANNChain m n` with a `K_ξ`-Lipschitz activation function has a globally Lipschitz
realization in the supremum norm. -/
theorem lipschitzWith_annChain_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {ξ : ℝ → ℝ} {K_ξ : ℝ≥0} (hξ : LipschitzWith K_ξ ξ) :
    LipschitzWith (annChainSupLip c K_ξ) (c.realize ξ) := by
  induction c with
  | single L =>
      change LipschitzWith (affineLayerSupLip L) L.eval
      exact lipschitzWith_affineLayer_eval L
  | cons head tail ih =>
      change LipschitzWith (annChainSupLip tail K_ξ * (K_ξ * affineLayerSupLip head))
        (tail.realize ξ ∘ NeuralNetwork.multidimAct ξ ∘ head.eval)
      exact ih.comp ((lipschitzWith_multidimAct hξ _).comp (lipschitzWith_affineLayer_eval head))

/-- Supremum-norm Lipschitz constant of a bundled feedforward neural network
`Φ : NeuralNetwork.ANN`. -/
noncomputable def annSupLip (Φ : NeuralNetwork.ANN) (K_ξ : ℝ≥0) : ℝ≥0 :=
  annChainSupLip Φ.chain K_ξ

/-- Definitional unfolding of `annSupLip`. -/
lemma annSupLip_def (Φ : NeuralNetwork.ANN) (K_ξ : ℝ≥0) :
    annSupLip Φ K_ξ = annChainSupLip Φ.chain K_ξ := rfl

/-- Every feedforward neural network `Φ : NeuralNetwork.ANN` with `K_ξ`-Lipschitz activation
function is globally `annSupLip Φ K_ξ`-Lipschitz on `Fin Φ.inDim → ℝ`. -/
theorem lipschitzWith_ann_realize (Φ : NeuralNetwork.ANN) {ξ : ℝ → ℝ} {K_ξ : ℝ≥0}
    (hξ : LipschitzWith K_ξ ξ) :
    LipschitzWith (annSupLip Φ K_ξ) (Φ.realize ξ) :=
  lipschitzWith_annChain_realize Φ.chain hξ

/-- Recursive Frobenius-norm Lipschitz bound for an `ANNChain m n` with `K_ξ`-Lipschitz
activation. -/
noncomputable def annChainFrobLip {m n : ℕ} : NeuralNetwork.ANNChain m n → ℝ≥0 → ℝ≥0
  | NeuralNetwork.ANNChain.single L, _ => affineLayerFrobLip L
  | NeuralNetwork.ANNChain.cons head tail, K_ξ =>
      annChainFrobLip tail K_ξ * (K_ξ * affineLayerFrobLip head)

/-- Definitional unfolding of `annChainFrobLip` on a single layer. -/
@[simp, grind =]
lemma annChainFrobLip_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (K_ξ : ℝ≥0) :
    annChainFrobLip (NeuralNetwork.ANNChain.single L) K_ξ = affineLayerFrobLip L := rfl

/-- Definitional unfolding of `annChainFrobLip` on a cons chain. -/
@[simp, grind =]
lemma annChainFrobLip_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (K_ξ : ℝ≥0) :
    annChainFrobLip (NeuralNetwork.ANNChain.cons head tail) K_ξ =
      annChainFrobLip tail K_ξ * (K_ξ * affineLayerFrobLip head) := rfl

/-- Every `ANNChain m n` with `K_ξ`-Lipschitz activation has a globally Lipschitz Euclidean
realization. -/
theorem lipschitzWith_annChain_realize_euclid {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {ξ : ℝ → ℝ} {K_ξ : ℝ≥0} (hξ : LipschitzWith K_ξ ξ) :
    LipschitzWith (annChainFrobLip c K_ξ)
      (fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (c.realize ξ x.ofLp)) := by
  induction c with
  | single L =>
      simpa [NeuralNetwork.ANNChain.realize_single] using
        lipschitzWith_affineLayer_eval_euclid L
  | cons head tail ih =>
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [NeuralNetwork.ANNChain.realize_cons, annChainFrobLip_cons, NNReal.coe_mul,
        mul_assoc]
      have h1 := (lipschitzWith_affineLayer_eval_euclid head).dist_le_mul x y
      have h2 := (lipschitzWith_multidimAct_euclid hξ _).dist_le_mul
        (WithLp.toLp 2 (head.eval x.ofLp)) (WithLp.toLp 2 (head.eval y.ofLp))
      have h3 := ih.dist_le_mul
        (WithLp.toLp 2 (NeuralNetwork.multidimAct ξ (head.eval x.ofLp)))
        (WithLp.toLp 2 (NeuralNetwork.multidimAct ξ (head.eval y.ofLp)))
      exact h3.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1
        K_ξ.coe_nonneg)) (annChainFrobLip tail K_ξ).coe_nonneg)

/-- Frobenius-norm Lipschitz constant of `Φ : NeuralNetwork.ANN` on Euclidean space. -/
noncomputable def annFrobLip (Φ : NeuralNetwork.ANN) (K_ξ : ℝ≥0) : ℝ≥0 :=
  annChainFrobLip Φ.chain K_ξ

/-- Definitional unfolding of `annFrobLip`. -/
lemma annFrobLip_def (Φ : NeuralNetwork.ANN) (K_ξ : ℝ≥0) :
    annFrobLip Φ K_ξ = annChainFrobLip Φ.chain K_ξ := rfl

/-- Every `Φ : NeuralNetwork.ANN` with `K_ξ`-Lipschitz activation is globally `annFrobLip Φ K_ξ`-
Lipschitz on `EuclideanSpace ℝ (Fin Φ.inDim)`. -/
theorem lipschitzWith_ann_realizeEuclidVec (Φ : NeuralNetwork.ANN) {ξ : ℝ → ℝ} {K_ξ : ℝ≥0}
    (hξ : LipschitzWith K_ξ ξ) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    LipschitzWith (annFrobLip Φ K_ξ) (Φ.realizeEuclidVec ξ hin hout) := by
  rcases Φ with ⟨inDim, outDim, chain⟩
  dsimp only at hin hout
  rcases hin with rfl
  rcases hout with rfl
  exact lipschitzWith_annChain_realize_euclid chain hξ

/-- State-parameter concatenation `(x, p) ↦ Fin.append x p` is `1`-Lipschitz in `x` for fixed `p`
under the supremum norm. -/
theorem lipschitzWith_append_left {n_x n_p : ℕ} (p : Fin n_p → ℝ) :
    LipschitzWith 1 (fun x : Fin n_x → ℝ ↦ Fin.append x p) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · simpa using dist_le_pi_dist x y j
  · simp

end NeuralNetworkLipschitz

end

end Papers.arxiv_2504_05493
