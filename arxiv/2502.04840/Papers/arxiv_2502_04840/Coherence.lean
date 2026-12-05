module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Otto, Jannis Kurtz, S. Ilker Birbil,
   "Coherent Local Explanations for Mathematical Optimization", arXiv:2502.04840,
   https://arxiv.org/abs/2502.04840. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Local Explanations for Mathematical Optimization: Core Framework and Convexity

Formalizes the parameterized mathematical optimization model, objective and feasibility coherence
conditions, radial basis function sample weights, accuracy losses (squared loss and mixed
continuous/binary logistic cross-entropy loss), coherence regularizer, constraint-violation
distance measure, linear surrogate parameterization, and convexity results of Otto, Kurtz, and
Birbil (`arXiv:2502.04840`).

## Main declarations

* `OptimizationProblem`: parameterized optimization problem
  $\min \{f(x; \theta) \mid x \in X(\theta)\}$.
* `IsObjectiveCoherent`, `IsFeasibilityCoherent`, `IsCoherent`: objective and feasibility coherence
  conditions for a surrogate model $g = (g_f, g_x)$ at parameter $\theta$.
* `rbfWeight`: radial basis function proximity weight $\exp(-d(\theta^i, \theta^0)^2 / \nu^2)$.
* `squaredAccuracyLoss`, `binaryLogLoss`, `mixedAccuracyLoss`: accuracy loss functions.
* `coherenceRegularizer`, `constraintViolation`: coherence regularizer $R_C$ and slack-sum
  constraint violation $\delta(x, \theta) = \sum_t \max(0, \gamma_t(x, \theta))$.
* `linearSurrogate`, `clemoObjective`: linear surrogate predictors and the regularized CLEMO
  empirical objective.
* `convexOn_coherenceRegularizer`, `convexOn_coherenceRegularizer_of_convex_constraints`,
  `convexOn_clemoObjective`, `isMinOn_univ_of_isLocalMin_of_convexOn`: convexity of the coherence
  regularizer and CLEMO objective in the linear model parameters, and global optimality of local
  minimizers.

## Source correspondence

* Section 2 (`sec:Preliminaries`): parameterized problem (`eqn:sampleproblem`).
* Section 3 (`sec:Methodology`): coherence conditions (`eq:coherence1`, `eq:coherence2`),
  independent LIME objective (`eqn:independentCLEMO`), CLEMO objective (`eqn:CLEMO`,
  `eqn:CLEMObeta`), squared accuracy loss (`eqn:lA`), coherence regularizer (`eqn:RC`),
  constraint-violation distance (`eq:delta_constraints_slacks`), Proposition (`prop:convex`),
  RBF weights (`eqn:rbf_weight`), and binary logistic loss (`eqn:bin_loss`).

## Formalization Notes

None for Sections 2–3; see `README.md#formalization-notes` for Appendix A.1 CVRP notation.
-/

@[expose] public section

namespace Papers.arxiv_2502_04840

open scoped Matrix Topology

/-! ### Parameterized Optimization Problems and Coherence -/

/-- A parameterized mathematical optimization problem
$\min \{f(x; \theta) \mid x \in \mathbb{X}(\theta)\}$ with decision space `J → ℝ` and
parameter space `Θ`. -/
structure OptimizationProblem (J : Type*) (Θ : Type*) where
  /-- Parameterized objective function $f(x; \theta)$. -/
  objective : (J → ℝ) → Θ → ℝ
  /-- Parameterized feasible region $\mathbb{X}(\theta) \subseteq \mathbb{R}^J$. -/
  feasibleSet : Θ → Set (J → ℝ)

/-- A surrogate model $g = (g_f, g_x)$ predicting the objective value and decision vector as
functions of the problem parameter $\theta \in \Theta$. -/
structure SurrogateModel (J : Type*) (Θ : Type*) where
  /-- Predicted objective value $g_f(\theta)$. -/
  predObj : Θ → ℝ
  /-- Predicted decision vector $g_x(\theta)$. -/
  predVar : Θ → (J → ℝ)

/-- Objective coherence of surrogate `g` for objective `f` at parameter `θ`:
$f(g_x(\theta); \theta) = g_f(\theta)$. -/
def IsObjectiveCoherent {J Θ : Type*} (f : (J → ℝ) → Θ → ℝ)
    (g : SurrogateModel J Θ) (θ : Θ) : Prop :=
  f (g.predVar θ) θ = g.predObj θ

/-- Feasibility coherence of surrogate `g` for feasible region `X` at parameter `θ`:
$g_x(\theta) \in \mathbb{X}(\theta)$. -/
def IsFeasibilityCoherent {J Θ : Type*} (X : Θ → Set (J → ℝ))
    (g : SurrogateModel J Θ) (θ : Θ) : Prop :=
  g.predVar θ ∈ X θ

/-- Full coherence of surrogate `g` for problem `P` at parameter `θ`, combining objective
coherence and feasibility coherence. -/
def IsCoherent {J Θ : Type*} (P : OptimizationProblem J Θ)
    (g : SurrogateModel J Θ) (θ : Θ) : Prop :=
  IsObjectiveCoherent P.objective g θ ∧ IsFeasibilityCoherent P.feasibleSet g θ

@[simp]
theorem isObjectiveCoherent_iff {J Θ : Type*} (f : (J → ℝ) → Θ → ℝ)
    (g : SurrogateModel J Θ) (θ : Θ) :
    IsObjectiveCoherent f g θ ↔ f (g.predVar θ) θ = g.predObj θ :=
  Iff.rfl

@[simp]
theorem isFeasibilityCoherent_iff {J Θ : Type*} (X : Θ → Set (J → ℝ))
    (g : SurrogateModel J Θ) (θ : Θ) :
    IsFeasibilityCoherent X g θ ↔ g.predVar θ ∈ X θ :=
  Iff.rfl

@[simp]
theorem isCoherent_iff {J Θ : Type*} (P : OptimizationProblem J Θ)
    (g : SurrogateModel J Θ) (θ : Θ) :
    IsCoherent P g θ ↔
      P.objective (g.predVar θ) θ = g.predObj θ ∧ g.predVar θ ∈ P.feasibleSet θ :=
  Iff.rfl

/-! ### Proximity Weights and Loss Functions -/

/-- Radial basis function proximity weight
$w(\theta^0, \theta, \nu) = \exp(-d(\theta, \theta^0)^2 / \nu^2)$. -/
noncomputable def rbfWeight {Θ : Type*} (d : Θ → Θ → ℝ) (ν : ℝ) (θ₀ θ : Θ) : ℝ :=
  Real.exp (-(d θ θ₀) ^ 2 / ν ^ 2)

theorem rbfWeight_pos {Θ : Type*} (d : Θ → Θ → ℝ) (ν : ℝ) (θ₀ θ : Θ) :
    0 < rbfWeight d ν θ₀ θ :=
  Real.exp_pos _

theorem rbfWeight_nonneg {Θ : Type*} (d : Θ → Θ → ℝ) (ν : ℝ) (θ₀ θ : Θ) :
    0 ≤ rbfWeight d ν θ₀ θ :=
  le_of_lt (rbfWeight_pos d ν θ₀ θ)

theorem rbfWeight_self {Θ : Type*} (d : Θ → Θ → ℝ) (ν : ℝ) (θ₀ : Θ) (hd : d θ₀ θ₀ = 0) :
    rbfWeight d ν θ₀ θ₀ = 1 := by
  simp [rbfWeight, hd]

/-- Squared Euclidean accuracy loss
$\ell_A(\hat{y}, y) = (\hat{y}_f - y_f)^2 + \sum_j (\hat{y}_{x,j} - y_{x,j})^2$. -/
def squaredAccuracyLoss {J : Type*} [Fintype J]
    (pred target : ℝ × (J → ℝ)) : ℝ :=
  (pred.1 - target.1) ^ 2 + ∑ j : J, (pred.2 j - target.2 j) ^ 2

theorem squaredAccuracyLoss_nonneg {J : Type*} [Fintype J]
    (pred target : ℝ × (J → ℝ)) :
    0 ≤ squaredAccuracyLoss pred target := by
  unfold squaredAccuracyLoss
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem squaredAccuracyLoss_eq_zero_iff {J : Type*} [Fintype J]
    (pred target : ℝ × (J → ℝ)) :
    squaredAccuracyLoss pred target = 0 ↔ pred = target := by
  unfold squaredAccuracyLoss
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero, Prod.ext_iff, funext_iff]

/-- Coherence regularizer
$R_C(g(\theta)) = \lambda_{C_1}(g_f(\theta) - f(g_x(\theta); \theta))^2
+ \lambda_{C_2}\delta(g_x(\theta), \theta)$. -/
def coherenceRegularizer {J Θ : Type*} (f : (J → ℝ) → Θ → ℝ)
    (δ : (J → ℝ) → Θ → ℝ) (lamC1 lamC2 : ℝ) (g : SurrogateModel J Θ) (θ : Θ) : ℝ :=
  lamC1 * (g.predObj θ - f (g.predVar θ) θ) ^ 2 + lamC2 * δ (g.predVar θ) θ

theorem coherenceRegularizer_nonneg {J Θ : Type*} (f : (J → ℝ) → Θ → ℝ)
    (δ : (J → ℝ) → Θ → ℝ) {lamC1 lamC2 : ℝ} (h1 : 0 ≤ lamC1) (h2 : 0 ≤ lamC2)
    (hδ : ∀ x θ, 0 ≤ δ x θ) (g : SurrogateModel J Θ) (θ : Θ) :
    0 ≤ coherenceRegularizer f δ lamC1 lamC2 g θ := by
  unfold coherenceRegularizer
  exact add_nonneg (mul_nonneg h1 (sq_nonneg _)) (mul_nonneg h2 (hδ _ _))

/-- When $\lambda_{C_1}, \lambda_{C_2} > 0$ and $\delta(\cdot, \theta) \ge 0$ vanishes precisely on
$\mathbb{X}(\theta)$, the coherence regularizer vanishes at $\theta$ if and only if $g$ is both
objective-coherent and feasibility-coherent at $\theta$. -/
theorem coherenceRegularizer_eq_zero_iff {J Θ : Type*} (P : OptimizationProblem J Θ)
    (δ : (J → ℝ) → Θ → ℝ) {lamC1 lamC2 : ℝ} (h1 : 0 < lamC1) (h2 : 0 < lamC2)
    (hδ_nonneg : ∀ x θ, 0 ≤ δ x θ)
    (hδ_zero : ∀ x θ, δ x θ = 0 ↔ x ∈ P.feasibleSet θ)
    (g : SurrogateModel J Θ) (θ : Θ) :
    coherenceRegularizer P.objective δ lamC1 lamC2 g θ = 0 ↔ IsCoherent P g θ := by
  unfold coherenceRegularizer IsCoherent IsObjectiveCoherent IsFeasibilityCoherent
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg (le_of_lt h1) (sq_nonneg _))
    (mul_nonneg (le_of_lt h2) (hδ_nonneg _ _))]
  simp only [mul_eq_zero, ne_of_gt h1, ne_of_gt h2, false_or, sq_eq_zero_iff,
    sub_eq_zero, hδ_zero]
  exact and_congr_left fun _ ↦ eq_comm

/-- Constraint-violation distance measure
$\delta(x, \theta) = \sum_{t \in T} \max(0, \gamma_t(x, \theta))$ for a constraint family
$\{\gamma_t(x, \theta) \le 0\}_{t \in T}$. -/
def constraintViolation {J Θ T : Type*} [Fintype T]
    (γ : T → (J → ℝ) → Θ → ℝ) (x : J → ℝ) (θ : Θ) : ℝ :=
  ∑ t : T, max 0 (γ t x θ)

theorem constraintViolation_nonneg {J Θ T : Type*} [Fintype T]
    (γ : T → (J → ℝ) → Θ → ℝ) (x : J → ℝ) (θ : Θ) :
    0 ≤ constraintViolation γ x θ :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

/-- The constraint-violation distance vanishes if and only if every constraint
$\gamma_t(x, \theta) \le 0$ is satisfied. -/
theorem constraintViolation_eq_zero_iff {J Θ T : Type*} [Fintype T]
    (γ : T → (J → ℝ) → Θ → ℝ) (x : J → ℝ) (θ : Θ) :
    constraintViolation γ x θ = 0 ↔ ∀ t : T, γ t x θ ≤ 0 := by
  unfold constraintViolation
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_left 0 _]
  simp

/-- Binary logistic cross-entropy loss
$-(y \ln(\sigma(z)) + (1 - y) \ln(1 - \sigma(z)))$. -/
noncomputable def binaryLogLoss (z y : ℝ) : ℝ :=
  -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z))

/-- Simplification of the binary logistic cross-entropy loss to $\ln(1 + e^z) - y z$. -/
theorem binaryLogLoss_eq_log_one_add_exp_sub (z y : ℝ) :
    binaryLogLoss z y = Real.log (1 + Real.exp z) - y * z := by
  unfold binaryLogLoss
  have h1 : 1 - Real.sigmoid z = (1 + Real.exp z)⁻¹ := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
  have h2 : Real.sigmoid z = Real.exp z * (1 + Real.exp z)⁻¹ := by
    rw [Real.sigmoid_def, Real.exp_neg]
    have hpos : 0 < 1 + Real.exp z := by positivity
    have hepos : 0 < Real.exp z := Real.exp_pos z
    field_simp
    ring
  have hpos : 0 < 1 + Real.exp z := by positivity
  rw [h1, h2, Real.log_inv, Real.log_mul (Real.exp_ne_zero z) (inv_ne_zero (ne_of_gt hpos)),
    Real.log_exp, Real.log_inv]
  ring

/-- Convexity of the binary logistic cross-entropy loss $z \mapsto \ell_{\mathrm{bin}}(z, y)$
on $\mathbb{R}$. -/
theorem convexOn_binaryLogLoss (y : ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ binaryLogLoss z y) := by
  have heq : (fun z ↦ binaryLogLoss z y) = (fun z ↦ Real.log (1 + Real.exp z) - y * z) :=
    funext fun z ↦ binaryLogLoss_eq_log_one_add_exp_sub z y
  rw [heq]
  have hd1 : ∀ z : ℝ, HasDerivAt (fun t ↦ Real.log (1 + Real.exp t) - y * t)
      (Real.sigmoid z - y) z := by
    intro z
    have hpos : 0 < 1 + Real.exp z := by positivity
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + Real.exp t))
        (Real.exp z / (1 + Real.exp z)) z :=
      ((Real.hasDerivAt_exp z).const_add 1).log (ne_of_gt hpos)
    have hlin : HasDerivAt (fun t ↦ y * t) y z := by
      simpa using (hasDerivAt_id z).const_mul y
    convert hlog.sub hlin using 1
    rw [Real.sigmoid_def, Real.exp_neg]
    have hepos : 0 < Real.exp z := Real.exp_pos z
    field_simp
    ring
  have hd2 : ∀ z : ℝ, HasDerivAt (fun t ↦ Real.sigmoid t - y)
      (Real.sigmoid z * (1 - Real.sigmoid z)) z := by
    intro z
    exact (Real.hasDerivAt_sigmoid z).sub_const y
  refine convexOn_univ_of_deriv2_nonneg
    (fun z ↦ (hd1 z).differentiableAt) ?_ ?_
  · have hderiv : deriv (fun t ↦ Real.log (1 + Real.exp t) - y * t) =
        fun t ↦ Real.sigmoid t - y :=
      funext fun z ↦ (hd1 z).deriv
    rw [hderiv]
    exact fun z ↦ (hd2 z).differentiableAt
  · intro z
    have hderiv : deriv (fun t ↦ Real.log (1 + Real.exp t) - y * t) =
        fun t ↦ Real.sigmoid t - y :=
      funext fun z ↦ (hd1 z).deriv
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv, (hd2 z).deriv]
    exact mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.mpr (Real.sigmoid_le_one z))

/-- Mixed continuous/binary accuracy loss combining squared error on continuous components
$c \notin \mathcal{B}$ and binary logistic cross-entropy loss on binary components
$c \in \mathcal{B}$ (with index type `Option J`, where `none` is the objective component $f$
and `some j` is decision variable $x_j$). -/
noncomputable def mixedAccuracyLoss {J : Type*} [Fintype J]
    (B : Set (Option J)) [DecidablePred (· ∈ B)] (lamA1 lamA2 : ℝ)
    (logitPred target : Option J → ℝ) : ℝ :=
  lamA1 * (∑ c : Option J, if c ∉ B then (logitPred c - target c) ^ 2 else 0) +
  lamA2 * (∑ c : Option J, if c ∈ B then binaryLogLoss (logitPred c) (target c) else 0)

/-! ### Linear Surrogate Models and CLEMO Empirical Objective -/

/-- Parameter vector $\beta = (\beta_f, \beta_{x_1}, \dots, \beta_{x_p})$ for a linear surrogate
model over parameter space $D \to \mathbb{R}$. -/
abbrev LinearSurrogateParams (J D : Type*) :=
  (D → ℝ) × (J → (D → ℝ))

/-- Linear surrogate model
$g(\theta; \beta) = (\beta_f^\top \theta, (\beta_{x_j}^\top \theta)_{j \in J})$. -/
def linearSurrogate {J D : Type*} [Fintype D]
    (β : LinearSurrogateParams J D) : SurrogateModel J (D → ℝ) where
  predObj θ := β.1 ⬝ᵥ θ
  predVar θ j := β.2 j ⬝ᵥ θ

@[simp]
theorem linearSurrogate_predObj {J D : Type*} [Fintype D]
    (β : LinearSurrogateParams J D) (θ : D → ℝ) :
    (linearSurrogate β).predObj θ = β.1 ⬝ᵥ θ :=
  rfl

@[simp]
theorem linearSurrogate_predVar {J D : Type*} [Fintype D]
    (β : LinearSurrogateParams J D) (θ : D → ℝ) (j : J) :
    (linearSurrogate β).predVar θ j = β.2 j ⬝ᵥ θ :=
  rfl

/-- Surrogate predictor restricted to a subset `S` of explained components, keeping fixed
components $c \notin S$ equal to the solver output $h(\theta)$. -/
def restrictedSurrogate {J Θ : Type*} (S : Set (Option J)) [DecidablePred (· ∈ S)]
    (g : SurrogateModel J Θ) (h : Θ → ℝ × (J → ℝ)) : SurrogateModel J Θ where
  predObj θ := if none ∈ S then g.predObj θ else (h θ).1
  predVar θ j := if some j ∈ S then g.predVar θ j else (h θ).2 j

/-- Independent weighted regression loss (benchmark without coherence regularization). -/
def independentLoss {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (h : (D → ℝ) → ℝ × (J → ℝ))
    (β : LinearSurrogateParams J D) : ℝ :=
  ∑ i : I, w i *
    squaredAccuracyLoss
      ((linearSurrogate β).predObj (θs i), (linearSurrogate β).predVar (θs i))
      (h (θs i))

/-- Regularized CLEMO empirical objective combining weighted accuracy loss and coherence
regularization across sampled parameter vectors $\theta^i$ ($i \in I$). -/
def clemoObjective {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    (f : (J → ℝ) → (D → ℝ) → ℝ) (δ : (J → ℝ) → (D → ℝ) → ℝ)
    (lamC1 lamC2 : ℝ) (θs : I → (D → ℝ)) (w : I → ℝ) (h : (D → ℝ) → ℝ × (J → ℝ))
    (β : LinearSurrogateParams J D) : ℝ :=
  ∑ i : I, w i *
    (squaredAccuracyLoss
        ((linearSurrogate β).predObj (θs i), (linearSurrogate β).predVar (θs i))
        (h (θs i)) +
      coherenceRegularizer f δ lamC1 lamC2 (linearSurrogate β) (θs i))

/-! ### Convexity of the Coherence Regularizer and Global Optimality -/

private lemma convexOn_add_fun {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {f g : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x : E ↦ f x + g x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have h2 := hg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    linarith⟩

private lemma convexOn_smul_fun {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {c : ℝ} (hc : 0 ≤ c) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun x : E ↦ c * f x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith⟩

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (convexOn_const (0 : ℝ) convex_univ : ConvexOn ℝ Set.univ (fun _ : E ↦ (0 : ℝ)))
  | @insert a s ha ih =>
    have ha' : ConvexOn ℝ Set.univ (g a) := hg a (Finset.mem_insert_self a s)
    have hs' : ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i ∈ s, g i x) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using convexOn_add_fun ha' hs'

private lemma convexOn_linear_sub_const_sq {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (φ : E → ℝ) (hφ : ∀ (x y : E) (a b : ℝ), φ (a • x + b • y) = a * φ x + b * φ y)
    (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (φ x - c) ^ 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hlin := hφ x y a b
    have hsq : 0 ≤ a * b * ((φ x - c) - (φ y - c)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    simp only [smul_eq_mul]
    have h1 : a * (φ x - c) ^ 2 + b * (φ y - c) ^ 2 =
        (a + b) * (a * (φ x - c) ^ 2 + b * (φ y - c) ^ 2) := by
      rw [hab, one_mul]
    have h2 : φ (a • x + b • y) - c = a * (φ x - c) + b * (φ y - c) := by
      rw [hlin]
      calc
        a * φ x + b * φ y - c = a * φ x + b * φ y - (a + b) * c := by rw [hab, one_mul]
        _ = a * (φ x - c) + b * (φ y - c) := by ring
    rw [h2]
    nlinarith⟩

private lemma convexOn_max_zero_comp {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x : E ↦ max 0 (g x)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := hg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    refine max_le ?_ ?_
    · exact add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _))
    · have hx : g x ≤ max 0 (g x) := le_max_right 0 _
      have hy : g y ≤ max 0 (g y) := le_max_right 0 _
      nlinarith⟩

/-- **Convexity of the Coherence Regularizer**: if $x \mapsto f(x; \theta)$ is affine and
$x \mapsto \delta(x, \theta)$ is convex, then for $\lambda_{C_1}, \lambda_{C_2} \ge 0$ the
coherence regularizer $R_C(\beta^\top \theta)$ is a convex function of the linear model
parameters $\beta$. -/
theorem convexOn_coherenceRegularizer {J D : Type*} [Fintype D]
    (f : (J → ℝ) → (D → ℝ) → ℝ) (δ : (J → ℝ) → (D → ℝ) → ℝ)
    {lamC1 lamC2 : ℝ} (hlam1 : 0 ≤ lamC1) (hlam2 : 0 ≤ lamC2) (θ : D → ℝ)
    (hf_aff : ∃ L : (J → ℝ) →ᵃ[ℝ] ℝ, ∀ x : J → ℝ, f x θ = L x)
    (hδ_conv : ConvexOn ℝ Set.univ (fun x : J → ℝ ↦ δ x θ)) :
    ConvexOn ℝ Set.univ
      (fun β : LinearSurrogateParams J D ↦
        coherenceRegularizer f δ lamC1 lamC2 (linearSurrogate β) θ) := by
  rcases hf_aff with ⟨L, hL⟩
  let φ : LinearSurrogateParams J D → ℝ :=
    fun β ↦ (linearSurrogate β).predObj θ - L.linear ((linearSurrogate β).predVar θ)
  have hφ_lin : ∀ (β₁ β₂ : LinearSurrogateParams J D) (a b : ℝ),
      φ (a • β₁ + b • β₂) = a * φ β₁ + b * φ β₂ := by
    intro β₁ β₂ a b
    have hv : (linearSurrogate (a • β₁ + b • β₂)).predVar θ =
        a • (linearSurrogate β₁).predVar θ + b • (linearSurrogate β₂).predVar θ := by
      ext j
      simp [linearSurrogate, add_dotProduct, smul_dotProduct]
    have ho : (linearSurrogate (a • β₁ + b • β₂)).predObj θ =
        a * (linearSurrogate β₁).predObj θ + b * (linearSurrogate β₂).predObj θ := by
      simp [linearSurrogate, add_dotProduct, smul_dotProduct]
    dsimp only [φ]
    rw [ho, hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hres : ∀ β : LinearSurrogateParams J D,
      (linearSurrogate β).predObj θ - f ((linearSurrogate β).predVar θ) θ = φ β - L 0 := by
    intro β
    have hL0 : L ((linearSurrogate β).predVar θ) =
        L.linear ((linearSurrogate β).predVar θ) + L 0 :=
      congrFun (AffineMap.decomp L) ((linearSurrogate β).predVar θ)
    rw [hL, hL0]
    dsimp only [φ]
    ring
  have hterm1_sq : ConvexOn ℝ Set.univ
      (fun β : LinearSurrogateParams J D ↦
        ((linearSurrogate β).predObj θ - f ((linearSurrogate β).predVar θ) θ) ^ 2) := by
    have hfun :
        (fun β : LinearSurrogateParams J D ↦
          ((linearSurrogate β).predObj θ - f ((linearSurrogate β).predVar θ) θ) ^ 2) =
        (fun β : LinearSurrogateParams J D ↦ (φ β - L 0) ^ 2) :=
      funext fun β ↦ by rw [hres]
    rw [hfun]
    exact convexOn_linear_sub_const_sq φ hφ_lin (L 0)
  have hterm1 := convexOn_smul_fun hlam1 hterm1_sq
  have hterm2_comp : ConvexOn ℝ Set.univ
      (fun β : LinearSurrogateParams J D ↦ δ ((linearSurrogate β).predVar θ) θ) := by
    refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
    have hv : (linearSurrogate (a • β₁ + b • β₂)).predVar θ =
        a • (linearSurrogate β₁).predVar θ + b • (linearSurrogate β₂).predVar θ := by
      ext j
      simp [linearSurrogate, add_dotProduct, smul_dotProduct]
    dsimp only
    rw [hv]
    exact hδ_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hterm2 := convexOn_smul_fun hlam2 hterm2_comp
  simpa [coherenceRegularizer] using convexOn_add_fun hterm1 hterm2

/-- Convexity of the slack-sum constraint violation
$\delta_\gamma(x, \theta) = \sum_t \max(0, \gamma_t(x, \theta))$ when each constraint function
$x \mapsto \gamma_t(x, \theta)$ is convex. -/
theorem convexOn_constraintViolation {J Θ T : Type*} [Fintype T]
    (γ : T → (J → ℝ) → Θ → ℝ) (θ : Θ)
    (hγ : ∀ t : T, ConvexOn ℝ Set.univ (fun x : J → ℝ ↦ γ t x θ)) :
    ConvexOn ℝ Set.univ (fun x : J → ℝ ↦ constraintViolation γ x θ) := by
  have hterm : ∀ t ∈ (Finset.univ : Finset T),
      ConvexOn ℝ Set.univ (fun x : J → ℝ ↦ max 0 (γ t x θ)) :=
    fun t _ ↦ convexOn_max_zero_comp (hγ t)
  simpa [constraintViolation] using convexOn_finset_sum Finset.univ hterm

/-- Corollary of convexity of the coherence regularizer for constraint-defined feasible regions:
if $x \mapsto f(x; \theta)$ is affine and each constraint $x \mapsto \gamma_t(x, \theta)$ is
convex, then the coherence regularizer with $\delta_\gamma$ is convex in $\beta$. -/
theorem convexOn_coherenceRegularizer_of_convex_constraints {J D T : Type*}
    [Fintype D] [Fintype T]
    (f : (J → ℝ) → (D → ℝ) → ℝ) (γ : T → (J → ℝ) → (D → ℝ) → ℝ)
    {lamC1 lamC2 : ℝ} (hlam1 : 0 ≤ lamC1) (hlam2 : 0 ≤ lamC2) (θ : D → ℝ)
    (hf_aff : ∃ L : (J → ℝ) →ᵃ[ℝ] ℝ, ∀ x : J → ℝ, f x θ = L x)
    (hγ : ∀ t : T, ConvexOn ℝ Set.univ (fun x : J → ℝ ↦ γ t x θ)) :
    ConvexOn ℝ Set.univ
      (fun β : LinearSurrogateParams J D ↦
        coherenceRegularizer f (constraintViolation γ) lamC1 lamC2 (linearSurrogate β) θ) :=
  convexOn_coherenceRegularizer f (constraintViolation γ) hlam1 hlam2 θ hf_aff
    (convexOn_constraintViolation γ θ hγ)

/-- Convexity of the squared accuracy loss in the linear surrogate parameters $\beta$. -/
theorem convexOn_squaredAccuracyLoss_linear {J D : Type*} [Fintype J] [Fintype D]
    (θ : D → ℝ) (target : ℝ × (J → ℝ)) :
    ConvexOn ℝ Set.univ
      (fun β : LinearSurrogateParams J D ↦
        squaredAccuracyLoss
          ((linearSurrogate β).predObj θ, (linearSurrogate β).predVar θ) target) := by
  have hobj : ConvexOn ℝ Set.univ
      (fun β : LinearSurrogateParams J D ↦ ((linearSurrogate β).predObj θ - target.1) ^ 2) :=
    convexOn_linear_sub_const_sq (fun β : LinearSurrogateParams J D ↦ β.1 ⬝ᵥ θ)
      (fun β₁ β₂ a b ↦ by simp [add_dotProduct, smul_dotProduct]) target.1
  have hvar : ∀ j ∈ (Finset.univ : Finset J),
      ConvexOn ℝ Set.univ
        (fun β : LinearSurrogateParams J D ↦ ((linearSurrogate β).predVar θ j - target.2 j) ^ 2) :=
    fun j _ ↦ convexOn_linear_sub_const_sq (fun β : LinearSurrogateParams J D ↦ β.2 j ⬝ᵥ θ)
      (fun β₁ β₂ a b ↦ by simp [add_dotProduct, smul_dotProduct]) (target.2 j)
  simpa [squaredAccuracyLoss] using convexOn_add_fun hobj (convexOn_finset_sum Finset.univ hvar)

/-- Convexity of the full weighted CLEMO objective over $\beta$ when $x \mapsto f(x; \theta^i)$
is affine, $x \mapsto \delta(x, \theta^i)$ is convex, $w^i \ge 0$, and
$\lambda_{C_1}, \lambda_{C_2} \ge 0$. -/
theorem convexOn_clemoObjective {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    (f : (J → ℝ) → (D → ℝ) → ℝ) (δ : (J → ℝ) → (D → ℝ) → ℝ)
    {lamC1 lamC2 : ℝ} (hlam1 : 0 ≤ lamC1) (hlam2 : 0 ≤ lamC2)
    (θs : I → (D → ℝ)) (w : I → ℝ) (hw : ∀ i : I, 0 ≤ w i)
    (h : (D → ℝ) → ℝ × (J → ℝ))
    (hf_aff : ∀ i : I, ∃ L : (J → ℝ) →ᵃ[ℝ] ℝ, ∀ x : J → ℝ, f x (θs i) = L x)
    (hδ_conv : ∀ i : I, ConvexOn ℝ Set.univ (fun x : J → ℝ ↦ δ x (θs i))) :
    ConvexOn ℝ Set.univ (clemoObjective f δ lamC1 lamC2 θs w h) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset I),
      ConvexOn ℝ Set.univ
        (fun β : LinearSurrogateParams J D ↦
          w i * (squaredAccuracyLoss
              ((linearSurrogate β).predObj (θs i), (linearSurrogate β).predVar (θs i))
              (h (θs i)) +
            coherenceRegularizer f δ lamC1 lamC2 (linearSurrogate β) (θs i))) := by
    intro i _
    have hsum := convexOn_add_fun (convexOn_squaredAccuracyLoss_linear (θs i) (h (θs i)))
      (convexOn_coherenceRegularizer f δ hlam1 hlam2 (θs i) (hf_aff i) (hδ_conv i))
    exact convexOn_smul_fun (hw i) hsum
  exact convexOn_finset_sum Finset.univ hterm

/-- Every local minimum of a convex real-valued function on a real normed vector space is a
global minimum. -/
theorem isMinOn_univ_of_isLocalMin_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ Φ) {x₀ : E} (hloc : IsLocalMin Φ x₀) :
    IsMinOn Φ Set.univ x₀ := by
  intro x _
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    exact le_rfl
  · have hnorm : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx₀)
    have hnhds : ∀ᶠ y in 𝓝 x₀, Φ x₀ ≤ Φ y := hloc
    rw [Filter.Eventually, Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    let t : ℝ := min (1 / 2) (ε / (2 * ‖x - x₀‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_eps : t ≤ ε / (2 * ‖x - x₀‖) := min_le_right _ _
    have h1t : 0 ≤ 1 - t := by linarith
    let y : E := (1 - t) • x₀ + t • x
    have hy_sub : y - x₀ = t • (x - x₀) := by
      dsimp [y]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hy_dist : dist y x₀ < ε := by
      rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      calc
        t * ‖x - x₀‖ ≤ (ε / (2 * ‖x - x₀‖)) * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right ht_le_eps (le_of_lt hnorm)
        _ = ε / 2 := by
          field_simp [ne_of_gt hnorm]
        _ < ε := half_lt_self hε
    have hxy : Φ x₀ ≤ Φ y := hball hy_dist
    have hconv_y : Φ y ≤ (1 - t) * Φ x₀ + t * Φ x := by
      have h := hconv.2 (Set.mem_univ x₀) (Set.mem_univ x) h1t (le_of_lt ht_pos)
        (sub_add_cancel 1 t)
      simpa [y, smul_eq_mul] using h
    have hmul : t * Φ x₀ ≤ t * Φ x := by linarith
    exact le_of_mul_le_mul_left hmul ht_pos

end Papers.arxiv_2502_04840
