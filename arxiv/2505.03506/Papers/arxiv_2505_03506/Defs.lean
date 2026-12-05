module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Chen, C. T. Kelley, Lei Wang, "A
   New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-H{\"o}lder
   Continuous Gradients", arXiv:2505.03506, https://arxiv.org/abs/2505.03506. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Definitions and Standing Assumptions for Locally Hölder Strongly Convex Optimization

Core definitions, iteration schemes, standing assumptions, and step-count thresholds from
Chen–Kelley–Wang (`arXiv:2505.03506`):

- Uniform local `α`-Hölder continuity (`IsLocallyHolderUniform`, class `ℋ(α, β, δ)`) and
  existential local `α`-Hölder continuity (`IsLocallyHolder`), with a bridge to Mathlib's
  `HolderWith` in the global case.
- Fixed-stepsize gradient descent iteration (`gradientDescentIterate`) and continuous-time
  negative gradient flow solutions (`IsGradientFlowSolution`).
- Standing strong convexity and local `α`-Hölder gradient assumptions
  (`StrongConvexGradientAssumptions`).
- Discretization constants and step-count thresholds (`discretizationConst`,
  `holderExponentDenom`, `stepCountCondition`, `eulerStepBudget`).

## Main declarations

- `IsLocallyHolderUniform`, `isLocallyHolderUniform_def`, `isLocallyHolderUniform_iff`,
  `IsLocallyHolder`, `isLocallyHolder_def`, `isLocallyHolder_iff`,
  `holderWith_of_forall_norm_rpow_le`.
- `gradientDescentIterate`, `gradientDescentIterate_zero`, `gradientDescentIterate_succ`.
- `IsGradientFlowSolution`, `isGradientFlowSolution_def`, `isGradientFlowSolution_iff`.
- `StrongConvexGradientAssumptions`, `strongConvexGradientAssumptions_def`,
  `strongConvexGradientAssumptions_iff`.
- `discretizationConst`, `holderExponentDenom`, `stepCountCondition`, `eulerStepBudget`.

## Source correspondence

- `Complexity.tex`, Section 1:
  - `\label{eq:gd}`: `gradientDescentIterate`.
  - `\label{def:Holder}`, `\label{eq:Holder}`: `IsLocallyHolderUniform`, `IsLocallyHolder`,
    `holderWith_of_forall_norm_rpow_le`.
- `Complexity.tex`, Section 2:
  - `IsGradientFlowSolution`.
- `Complexity.tex`, Section 3:
  - `StrongConvexGradientAssumptions`, `discretizationConst`, `holderExponentDenom`,
    `stepCountCondition`.
- `Complexity.tex`, Section 4:
  - `eulerStepBudget`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2505_03506

/-! ### 1. Local and Global `α`-Hölder Continuity -/

section HolderDefinitions

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Uniform local `α`-Hölder continuity (`g ∈ ℋ(α, β, δ)`):
`‖g u - g v‖ ≤ β * ‖u - v‖ ^ α` for all `u, v : H` satisfying `‖u - v‖ ≤ δ`. -/
def IsLocallyHolderUniform (α β δ : ℝ) (g : H → H) : Prop :=
  ∀ u v : H, ‖u - v‖ ≤ δ → ‖g u - g v‖ ≤ β * ‖u - v‖ ^ α

/-- Definitional unfolding of `IsLocallyHolderUniform`. -/
theorem isLocallyHolderUniform_def (α β δ : ℝ) (g : H → H) :
    IsLocallyHolderUniform α β δ g =
      (∀ u v : H, ‖u - v‖ ≤ δ → ‖g u - g v‖ ≤ β * ‖u - v‖ ^ α) := rfl

@[simp, grind =]
theorem isLocallyHolderUniform_iff {α β δ : ℝ} {g : H → H} :
    IsLocallyHolderUniform α β δ g ↔
      ∀ u v : H, ‖u - v‖ ≤ δ → ‖g u - g v‖ ≤ β * ‖u - v‖ ^ α :=
  Iff.rfl

/-- Evaluation bound for `IsLocallyHolderUniform`. -/
theorem IsLocallyHolderUniform.apply_le {α β δ : ℝ} {g : H → H}
    (hg : IsLocallyHolderUniform α β δ g) {u v : H} (huv : ‖u - v‖ ≤ δ) :
    ‖g u - g v‖ ≤ β * ‖u - v‖ ^ α :=
  hg u v huv

/-- A uniformly locally `α`-Hölder continuous map with `α > 0`, `β > 0`, `δ > 0` is continuous. -/
theorem IsLocallyHolderUniform.continuous {α β δ : ℝ} {g : H → H}
    (hg : IsLocallyHolderUniform α β δ g) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [Metric.continuousAt_iff]
  intro ε hε
  let r : ℝ := min δ ((ε / (2 * β)) ^ (1 / α))
  have hr_pos : 0 < r := lt_min hδ (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  refine ⟨r, hr_pos, fun {u} huv ↦ ?_⟩
  rw [dist_eq_norm] at huv ⊢
  have huv_δ : ‖u - v‖ ≤ δ := huv.le.trans (min_le_left _ _)
  have huv_pow : ‖u - v‖ ≤ (ε / (2 * β)) ^ (1 / α) := huv.le.trans (min_le_right _ _)
  have h1 : ‖u - v‖ ^ α ≤ ((ε / (2 * β)) ^ (1 / α)) ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) huv_pow hα.le
  rw [← Real.rpow_mul (div_nonneg hε.le (by positivity)), one_div_mul_cancel hα.ne',
    Real.rpow_one] at h1
  calc ‖g u - g v‖ ≤ β * ‖u - v‖ ^ α := hg.apply_le huv_δ
    _ ≤ β * (ε / (2 * β)) := mul_le_mul_of_nonneg_left h1 hβ.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Existential local `α`-Hölder continuity: `g ∈ ℋ(α, β, δ)` for some `β > 0` and `δ > 0`. -/
def IsLocallyHolder (α : ℝ) (g : H → H) : Prop :=
  ∃ β > 0, ∃ δ > 0, IsLocallyHolderUniform α β δ g

/-- Definitional unfolding of `IsLocallyHolder`. -/
theorem isLocallyHolder_def (α : ℝ) (g : H → H) :
    IsLocallyHolder α g = (∃ β > 0, ∃ δ > 0, IsLocallyHolderUniform α β δ g) := rfl

@[simp, grind =]
theorem isLocallyHolder_iff {α : ℝ} {g : H → H} :
    IsLocallyHolder α g ↔ ∃ β > 0, ∃ δ > 0, IsLocallyHolderUniform α β δ g :=
  Iff.rfl

/-- A map satisfying the global `α`-Hölder bound `‖g u - g v‖ ≤ β * ‖u - v‖ ^ α` for all `u, v`
satisfies Mathlib's `HolderWith β.toNNReal α.toNNReal g`. -/
theorem holderWith_of_forall_norm_rpow_le {E : Type*} [PseudoMetricSpace E]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {g : E → E}
    (hg : ∀ u v : E, dist (g u) (g v) ≤ β * dist u v ^ α) :
    HolderWith β.toNNReal α.toNNReal g := by
  intro u v
  rw [edist_dist, edist_dist]
  have hβ_coe : (β.toNNReal : ℝ) = β := Real.coe_toNNReal β hβ
  have hα_coe : (α.toNNReal : ℝ) = α := Real.coe_toNNReal α hα
  have hrhs : ENNReal.ofNNReal β.toNNReal * ENNReal.ofReal (dist u v) ^ (α.toNNReal : ℝ) =
      ENNReal.ofReal (β * dist u v ^ α) := by
    rw [ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα, hα_coe,
      ENNReal.ofReal_eq_coe_nnreal hβ]
    congr 2; ext; exact hβ_coe
  rw [hrhs]
  exact ENNReal.ofReal_le_ofReal (hg u v)

end HolderDefinitions

/-! ### 2. Gradient Descent Iteration, Gradient Flow, and Standing Assumptions -/

section OptimizationDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fixed-stepsize gradient descent iteration `u_{k+1} = u_k - τ • ∇ f u_k` starting at `u₀`. -/
noncomputable def gradientDescentIterate (f : H → ℝ) (τ : ℝ) (u₀ : H) : ℕ → H
  | 0 => u₀
  | k + 1 =>
      gradientDescentIterate f τ u₀ k - τ • gradient f (gradientDescentIterate f τ u₀ k)

@[simp]
theorem gradientDescentIterate_zero (f : H → ℝ) (τ : ℝ) (u₀ : H) :
    gradientDescentIterate f τ u₀ 0 = u₀ := rfl

@[simp]
theorem gradientDescentIterate_succ (f : H → ℝ) (τ : ℝ) (u₀ : H) (k : ℕ) :
    gradientDescentIterate f τ u₀ (k + 1) =
      gradientDescentIterate f τ u₀ k - τ • gradient f (gradientDescentIterate f τ u₀ k) := rfl

@[simp]
theorem gradientDescentIterate_zero_step (f : H → ℝ) (u₀ : H) (k : ℕ) :
    gradientDescentIterate f 0 u₀ k = u₀ := by
  induction k with
  | zero => rfl
  | succ j ih => simp only [gradientDescentIterate_succ, ih, zero_smul, sub_zero]

/-- Predicate that `u : ℝ → H` is a forward solution on `[0, ∞)` to the gradient flow initial value
problem `du/dt = -∇ f(u)`, `u(0) = u₀`. -/
def IsGradientFlowSolution (f : H → ℝ) (u₀ : H) (u : ℝ → H) : Prop :=
  u 0 = u₀ ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t ∧
        (0 < t → HasDerivAt u (-gradient f (u t)) t)

/-- Definitional unfolding of `IsGradientFlowSolution`. -/
theorem isGradientFlowSolution_def (f : H → ℝ) (u₀ : H) (u : ℝ → H) :
    IsGradientFlowSolution f u₀ u =
      (u 0 = u₀ ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t ∧
            (0 < t → HasDerivAt u (-gradient f (u t)) t)) := rfl

@[simp, grind =]
theorem isGradientFlowSolution_iff {f : H → ℝ} {u₀ : H} {u : ℝ → H} :
    IsGradientFlowSolution f u₀ u ↔
      u 0 = u₀ ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t ∧
            (0 < t → HasDerivAt u (-gradient f (u t)) t) :=
  Iff.rfl

theorem IsGradientFlowSolution.apply_zero {f : H → ℝ} {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) : u 0 = u₀ := hu.1

theorem IsGradientFlowSolution.hasDerivWithinAt {f : H → ℝ} {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t :=
  (hu.2 t ht).1

theorem IsGradientFlowSolution.hasDerivAt {f : H → ℝ} {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt u (-gradient f (u t)) t :=
  (hu.2 t ht.le).2 ht

theorem IsGradientFlowSolution.continuousOn {f : H → ℝ} {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) : ContinuousOn u (Set.Ici 0) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt

/-- Standing assumptions on the objective function `f : H → ℝ` (Assumption 1):
1. `f` is `μ`-strongly convex on `Set.univ` with `μ > 0` and continuously differentiable;
2. `gradient f ∈ ℋ(α, β, δ)` for some `β > 0`, `δ > 0`, and `α ∈ (0, 1]`. -/
def StrongConvexGradientAssumptions (f : H → ℝ) (μ α β δ : ℝ) : Prop :=
  0 < μ ∧ StrongConvexOn Set.univ μ f ∧ ContDiff ℝ 1 f ∧
    0 < α ∧ α ≤ 1 ∧ 0 < β ∧ 0 < δ ∧ IsLocallyHolderUniform α β δ (gradient f)

/-- Definitional unfolding of `StrongConvexGradientAssumptions`. -/
theorem strongConvexGradientAssumptions_def (f : H → ℝ) (μ α β δ : ℝ) :
    StrongConvexGradientAssumptions f μ α β δ =
      (0 < μ ∧ StrongConvexOn Set.univ μ f ∧ ContDiff ℝ 1 f ∧
        0 < α ∧ α ≤ 1 ∧ 0 < β ∧ 0 < δ ∧ IsLocallyHolderUniform α β δ (gradient f)) := rfl

@[simp, grind =]
theorem strongConvexGradientAssumptions_iff {f : H → ℝ} {μ α β δ : ℝ} :
    StrongConvexGradientAssumptions f μ α β δ ↔
      0 < μ ∧ StrongConvexOn Set.univ μ f ∧ ContDiff ℝ 1 f ∧
        0 < α ∧ α ≤ 1 ∧ 0 < β ∧ 0 < δ ∧ IsLocallyHolderUniform α β δ (gradient f) :=
  Iff.rfl

namespace StrongConvexGradientAssumptions

variable {f : H → ℝ} {μ α β δ : ℝ}

theorem mu_pos (h : StrongConvexGradientAssumptions f μ α β δ) : 0 < μ := h.1
theorem strongConvexOn (h : StrongConvexGradientAssumptions f μ α β δ) :
    StrongConvexOn Set.univ μ f := h.2.1
theorem contDiff (h : StrongConvexGradientAssumptions f μ α β δ) : ContDiff ℝ 1 f := h.2.2.1
theorem alpha_pos (h : StrongConvexGradientAssumptions f μ α β δ) : 0 < α := h.2.2.2.1
theorem alpha_le_one (h : StrongConvexGradientAssumptions f μ α β δ) : α ≤ 1 := h.2.2.2.2.1
theorem beta_pos (h : StrongConvexGradientAssumptions f μ α β δ) : 0 < β := h.2.2.2.2.2.1
theorem delta_pos (h : StrongConvexGradientAssumptions f μ α β δ) : 0 < δ := h.2.2.2.2.2.2.1
theorem locallyHolderUniform (h : StrongConvexGradientAssumptions f μ α β δ) :
    IsLocallyHolderUniform α β δ (gradient f) := h.2.2.2.2.2.2.2

theorem hasGradientAt (h : StrongConvexGradientAssumptions f μ α β δ) (x : H) :
    HasGradientAt f (gradient f x) x :=
  (h.contDiff.differentiable one_ne_zero x).hasGradientAt

theorem continuous_gradient (h : StrongConvexGradientAssumptions f μ α β δ) :
    Continuous (gradient f) :=
  h.locallyHolderUniform.continuous h.alpha_pos h.beta_pos h.delta_pos

theorem inner_sub_ge (h : StrongConvexGradientAssumptions f μ α β δ) (x y : H) :
    μ * ‖y - x‖ ^ 2 ≤ ⟪gradient f y - gradient f x, y - x⟫_ℝ :=
  (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ h.hasGradientAt z)).mp h.strongConvexOn x (mem_univ x) y (mem_univ y)

theorem tangent_le (h : StrongConvexGradientAssumptions f μ α β δ) (x y : H) :
    f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ h.hasGradientAt z)).mp h.strongConvexOn x (mem_univ x) y (mem_univ y)

end StrongConvexGradientAssumptions

end OptimizationDefinitions

/-! ### 3. Discretization Constants and Step-Count Thresholds -/

section ComplexityConstants

/-- Discretization error constant `C_E = β * M ^ α / μ` from Theorem 1. -/
noncomputable def discretizationConst (μ α β M : ℝ) : ℝ :=
  β * M ^ α / μ

theorem discretizationConst_def (μ α β M : ℝ) :
    discretizationConst μ α β M = β * M ^ α / μ := rfl

theorem discretizationConst_pos {μ α β M : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hM : 0 < M) :
    0 < discretizationConst μ α β M :=
  div_pos (mul_pos hβ (Real.rpow_pos_of_pos hM α)) hμ

/-- Exponent denominator `(1 - α) ^ 2 + α ^ 2` appearing in the step-count threshold of
Theorem 1. -/
def holderExponentDenom (α : ℝ) : ℝ :=
  (1 - α) ^ 2 + α ^ 2

theorem holderExponentDenom_def (α : ℝ) :
    holderExponentDenom α = (1 - α) ^ 2 + α ^ 2 := rfl

theorem holderExponentDenom_pos (α : ℝ) : 0 < holderExponentDenom α := by
  dsimp [holderExponentDenom]
  nlinarith [sq_nonneg (α - 1 / 2)]

/-- Step-count lower bound condition on `K` for the forward Euler discretization on `[0, T]`
in Theorem 1. -/
noncomputable def stepCountCondition (μ α β δ M T : ℝ) (K : ℕ) : Prop :=
  let cE := discretizationConst μ α β M
  let d := holderExponentDenom α
  T ≤ (K : ℝ) ∧
    4 * μ * T ≤ (K : ℝ) ∧
    M * T / δ ≤ (K : ℝ) ∧
    cE ^ (1 / α) * T / δ ^ (1 / α) ≤ (K : ℝ) ∧
    (2 * β ^ 2) ^ (1 / d) * T ^ (1 + 1 / d) / cE ^ (2 * (1 - α) / d) ≤ (K : ℝ)

theorem stepCountCondition_def (μ α β δ M T : ℝ) (K : ℕ) :
    stepCountCondition μ α β δ M T K =
      (let cE := discretizationConst μ α β M
      let d := holderExponentDenom α
      T ≤ (K : ℝ) ∧
        4 * μ * T ≤ (K : ℝ) ∧
        M * T / δ ≤ (K : ℝ) ∧
        cE ^ (1 / α) * T / δ ^ (1 / α) ≤ (K : ℝ) ∧
        (2 * β ^ 2) ^ (1 / d) * T ^ (1 + 1 / d) / cE ^ (2 * (1 - α) / d) ≤ (K : ℝ)) := rfl

/-- Forward Euler step budget `K_u(η) = μ ^ (-1 / α) * β ^ (1 / α) * M * T * η ^ (-1 / α)`
from Theorem 2. -/
noncomputable def eulerStepBudget (μ α β M T η : ℝ) : ℝ :=
  μ ^ (-(1 / α)) * β ^ (1 / α) * M * T * η ^ (-(1 / α))

theorem eulerStepBudget_def (μ α β M T η : ℝ) :
    eulerStepBudget μ α β M T η =
      μ ^ (-(1 / α)) * β ^ (1 / α) * M * T * η ^ (-(1 / α)) := rfl

theorem eulerStepBudget_nonneg {μ α β M T η : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hM : 0 ≤ M) (hT : 0 ≤ T) (hη : 0 ≤ η) :
    0 ≤ eulerStepBudget μ α β M T η := by
  dsimp [eulerStepBudget]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg hμ _) (Real.rpow_nonneg hβ _)) hM) hT) (Real.rpow_nonneg hη _)

end ComplexityConstants

end Papers.arxiv_2505_03506
