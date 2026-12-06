module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurits Kaptein, "Incorporating structural
   uncertainty in causal decision making", arXiv:2507.23495 (v1),
   https://arxiv.org/abs/2507.23495v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Order.Compact

/-!
# Bivariate Causal Decision Framework (`arXiv:2507.23495v1`, Section 3 & Section 6.1)

Formalizes the bivariate structural causal model (SCM) framework, Pearl's intervention operator
$\mathrm{do}(X = x)$, causal effect functional $\tau_i(x)$, average treatment effect
$\mathrm{ATE}_i$, marginal causal effect $E_i(x)$, regularity conditions on decision problems,
model selection (MS) and model averaging (MA) decision rules, and the heteroskedastic and
nonlinear bivariate data-generating process (DGP) effect formulas.

## Main declarations

- `BivariateGraph`: The two candidate bivariate causal structures $\mathcal{G}_1 : X \to Y$
  and $\mathcal{G}_2 : Y \to X$.
- `ForwardSCM`, `ReverseSCM`, `BivariateSCM`: Canonical measure-theoretic bivariate SCMs built
  from `MeasureTheory.ProbabilityMeasure` and `ProbabilityTheory.Kernel`.
- `doX`, `causalEffect`, `ate`, `marginalCausalEffect`: Interventional distribution and causal
  effect functionals, with identification results under $\mathcal{G}_1$ and $\mathcal{G}_2$.
- `RegularDecisionProblem`: Decision problem with nonempty compact action space and continuous
  posterior expected losses.
- `IsOptimalActionOn`, `IsModelSelectionAction`, `IsModelAveragingAction`: Optimality, model
  selection, and model averaging.
- `heteroskedasticCausalEffect`, `nonlinearCausalEffect`: Exact causal effect and marginal
  effect identities for the simulation DGPs.

## Source correspondence

- `BivariateCausalDecisions.tex` (`arXiv:2507.23495v1`):
  - Section 3.1 (`BivariateCausalDecisions.tex:92-146`): `BivariateGraph`, `ForwardSCM`,
    `ReverseSCM`, `BivariateSCM`, `doX`, `causalEffect`, `ate`,
    `marginalCausalEffect`, and null-effect theorems under $\mathcal{G}_2$.
  - Assumption 1 (`BivariateCausalDecisions.tex:152-160`): `RegularDecisionProblem`,
    `exists_optimalAction₁`, `exists_optimalAction₂`, `exists_modelAveragingAction`.
  - Section 3.4, Eqs. (14)–(15) (`BivariateCausalDecisions.tex:198-214`):
    `IsModelSelectionAction`, `IsModelAveragingAction`.
  - Section 6.1 (`BivariateCausalDecisions.tex:420-443`): `heteroskedasticCausalEffect`,
    `nonlinearCausalEffect`.

## Formalization Notes

None for the definitions and identification identities in this module.
-/

public section

namespace Papers.arxiv_2507_23495

open MeasureTheory ProbabilityTheory Set

/-- The two candidate causal graphs on endogenous variables $(X, Y)$:
`.g1` represents $X \to Y$ and `.g2` represents $Y \to X$. -/
inductive BivariateGraph : Type
  | g1 : BivariateGraph
  | g2 : BivariateGraph

@[nolint defsWithUnderscore]
instance instDecidableEqBivariateGraph : DecidableEq BivariateGraph
  | .g1, .g1 => isTrue rfl
  | .g1, .g2 => isFalse (by intro h; cases h)
  | .g2, .g1 => isFalse (by intro h; cases h)
  | .g2, .g2 => isTrue rfl

@[nolint defsWithUnderscore]
instance instReprBivariateGraph : Repr BivariateGraph where
  reprPrec
    | .g1, _ => "Papers.arxiv_2507_23495.BivariateGraph.g1"
    | .g2, _ => "Papers.arxiv_2507_23495.BivariateGraph.g2"

@[nolint defsWithUnderscore]
instance instFintypeBivariateGraph : Fintype BivariateGraph where
  elems := {.g1, .g2}
  complete g := by cases g <;> simp

@[nolint defsWithUnderscore]
instance instMeasurableSpaceBivariateGraph : MeasurableSpace BivariateGraph := ⊤

instance instDiscreteMeasurableSpaceBivariateGraph :
    DiscreteMeasurableSpace BivariateGraph := ⟨fun _ ↦ trivial⟩

/-- Number of candidate bivariate causal graphs is `2`. -/
@[simp]
theorem card_bivariateGraph : Fintype.card BivariateGraph = 2 := rfl

/-- Universal quantification over `BivariateGraph` splits into `.g1` and `.g2`. -/
@[simp]
theorem forall_bivariateGraph {P : BivariateGraph → Prop} :
    (∀ g, P g) ↔ P .g1 ∧ P .g2 where
  mp h := ⟨h .g1, h .g2⟩
  mpr h g := by
    cases g
    · exact h.1
    · exact h.2

/-- A bivariate structural causal model oriented as $\mathcal{G}_1 : X \to Y$, consisting of a
cause distribution $P_X$ on `𝒳` and a Markov mechanism kernel
$\kappa : \mathcal{X} \rightsquigarrow \mathcal{Y}$. -/
structure ForwardSCM (𝒳 : Type*) (𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] where
  /-- Marginal distribution $P_X$ of the cause variable $X$. -/
  causeLaw : ProbabilityMeasure 𝒳
  /-- Structural transition mechanism $P(Y \mid \mathrm{do}(X = x))$ from $X$ to $Y$. -/
  mechanism : Kernel 𝒳 𝒴
  /-- Markov property of the structural kernel. -/
  isMarkovKernel : IsMarkovKernel mechanism

attribute [instance] ForwardSCM.isMarkovKernel
attribute [nolint defsWithUnderscore] ForwardSCM.causeLaw ForwardSCM.mechanism

/-- A bivariate structural causal model oriented as $\mathcal{G}_2 : Y \to X$, consisting of a
cause distribution $P_Y$ on `𝒴` and a Markov mechanism kernel
$\kappa : \mathcal{Y} \rightsquigarrow \mathcal{X}$. -/
structure ReverseSCM (𝒳 : Type*) (𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] where
  /-- Marginal distribution $P_Y$ of the cause variable $Y$. -/
  causeLaw : ProbabilityMeasure 𝒴
  /-- Structural transition mechanism $P(X \mid \mathrm{do}(Y = y))$ from $Y$ to $X$. -/
  mechanism : Kernel 𝒴 𝒳
  /-- Markov property of the structural kernel. -/
  isMarkovKernel : IsMarkovKernel mechanism

attribute [instance] ReverseSCM.isMarkovKernel
attribute [nolint defsWithUnderscore] ReverseSCM.causeLaw ReverseSCM.mechanism

/-- A bivariate structural causal model over $(X, Y)$, either oriented as $\mathcal{G}_1 : X \to Y$
or as $\mathcal{G}_2 : Y \to X$. -/
inductive BivariateSCM (𝒳 : Type*) (𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] where
  | forward : ForwardSCM 𝒳 𝒴 → BivariateSCM 𝒳 𝒴
  | reverse : ReverseSCM 𝒳 𝒴 → BivariateSCM 𝒳 𝒴

section SCMOperations

variable {𝒳 : Type*} {𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Underlying causal graph $\mathcal{G}_1$ or $\mathcal{G}_2$ of a `BivariateSCM`. -/
@[nolint defsWithUnderscore]
def BivariateSCM.graph : BivariateSCM 𝒳 𝒴 → BivariateGraph
  | .forward _ => .g1
  | .reverse _ => .g2

@[simp]
theorem BivariateSCM.graph_forward (m : ForwardSCM 𝒳 𝒴) :
    (BivariateSCM.forward m).graph = .g1 := by
  cases m
  simp [BivariateSCM.graph]

@[simp]
theorem BivariateSCM.graph_reverse (m : ReverseSCM 𝒳 𝒴) :
    (BivariateSCM.reverse m).graph = .g2 := by
  cases m
  simp [BivariateSCM.graph]

/-- Joint probability measure on $\mathcal{X} \times \mathcal{Y}$ induced by a `ForwardSCM`. -/
@[nolint defsWithUnderscore]
noncomputable def ForwardSCM.jointMeasure (m : ForwardSCM 𝒳 𝒴) : Measure (𝒳 × 𝒴) :=
  (m.causeLaw : Measure 𝒳) ⊗ₘ m.mechanism

instance (m : ForwardSCM 𝒳 𝒴) : IsProbabilityMeasure m.jointMeasure := by
  unfold ForwardSCM.jointMeasure
  infer_instance

/-- Joint probability distribution on $\mathcal{X} \times \mathcal{Y}$ of a `ForwardSCM`. -/
@[nolint defsWithUnderscore]
noncomputable def ForwardSCM.jointLaw (m : ForwardSCM 𝒳 𝒴) : ProbabilityMeasure (𝒳 × 𝒴) :=
  ⟨m.jointMeasure, inferInstance⟩

/-- Joint probability measure on $\mathcal{X} \times \mathcal{Y}$ induced by a `ReverseSCM`
via swapping the $(Y, X)$ composition product. -/
@[nolint defsWithUnderscore]
noncomputable def ReverseSCM.jointMeasure (m : ReverseSCM 𝒳 𝒴) : Measure (𝒳 × 𝒴) :=
  ((m.causeLaw : Measure 𝒴) ⊗ₘ m.mechanism).map Prod.swap

instance (m : ReverseSCM 𝒳 𝒴) : IsProbabilityMeasure m.jointMeasure := by
  unfold ReverseSCM.jointMeasure
  exact ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; simp⟩

/-- Joint probability distribution on $\mathcal{X} \times \mathcal{Y}$ of a `ReverseSCM`. -/
@[nolint defsWithUnderscore]
noncomputable def ReverseSCM.jointLaw (m : ReverseSCM 𝒳 𝒴) : ProbabilityMeasure (𝒳 × 𝒴) :=
  ⟨m.jointMeasure, inferInstance⟩

/-- Joint probability distribution on $\mathcal{X} \times \mathcal{Y}$ of any `BivariateSCM`. -/
@[nolint defsWithUnderscore]
noncomputable def BivariateSCM.jointLaw : BivariateSCM 𝒳 𝒴 → ProbabilityMeasure (𝒳 × 𝒴)
  | .forward m => m.jointLaw
  | .reverse m => m.jointLaw

/-- Interventional distribution $P(Y \mid \mathrm{do}(X = x))$ on $\mathcal{Y}$: under
$\mathcal{G}_1 : X \to Y$ it equals the structural kernel $\kappa(x)$, while under
$\mathcal{G}_2 : Y \to X$ setting $X = x$ breaks no incoming links to $Y$ and leaves
$Y \sim P_Y$. -/
@[nolint defsWithUnderscore]
noncomputable def BivariateSCM.doX : BivariateSCM 𝒳 𝒴 → 𝒳 → ProbabilityMeasure 𝒴
  | .forward m, x => ⟨m.mechanism x, inferInstance⟩
  | .reverse m, _ => m.causeLaw

@[simp]
theorem BivariateSCM.doX_forward (m : ForwardSCM 𝒳 𝒴) (x : 𝒳) :
    ((BivariateSCM.forward m).doX x : Measure 𝒴) = m.mechanism x := by
  cases m
  simp [BivariateSCM.doX]

@[simp]
theorem BivariateSCM.doX_reverse (m : ReverseSCM 𝒳 𝒴) (x : 𝒳) :
    (BivariateSCM.reverse m).doX x = m.causeLaw := by
  cases m
  simp [BivariateSCM.doX]

/-- Causal effect functional
$\tau_i(x) = \mathbb{E}[Y \mid \mathrm{do}(X = x), \mathcal{G}_i, \theta_i]$
for a real-valued outcome $Y$. -/
@[nolint defsWithUnderscore]
noncomputable def causalEffect (m : BivariateSCM 𝒳 ℝ) (x : 𝒳) : ℝ :=
  ∫ y, y ∂(m.doX x : Measure ℝ)

/-- Unapplied definitional equation for `causalEffect`. -/
theorem causalEffect_def (m : BivariateSCM 𝒳 ℝ) :
    causalEffect m = fun x ↦ ∫ y, y ∂(m.doX x : Measure ℝ) := by
  ext x
  simp [causalEffect]

@[simp]
theorem causalEffect_forward (m : ForwardSCM 𝒳 ℝ) (x : 𝒳) :
    causalEffect (.forward m) x = ∫ y, y ∂m.mechanism x := by
  rw [causalEffect, BivariateSCM.doX_forward m x]

@[simp]
theorem causalEffect_reverse (m : ReverseSCM 𝒳 ℝ) (x : 𝒳) :
    causalEffect (.reverse m) x = ∫ y, y ∂(m.causeLaw : Measure ℝ) := by
  rw [causalEffect, BivariateSCM.doX_reverse m x]

/-- Under $\mathcal{G}_2 : Y \to X$, the causal effect $\tau_2(x)$ is constant across all
interventions $x \in \mathcal{X}$ and equals the marginal expectation $\mathbb{E}[Y]$. -/
theorem causalEffect_reverse_const (m : ReverseSCM 𝒳 ℝ) (x₁ x₂ : 𝒳) :
    causalEffect (.reverse m) x₁ = causalEffect (.reverse m) x₂ := by
  rw [causalEffect_reverse m, causalEffect_reverse m]

/-- Average treatment effect $\mathrm{ATE}_i = \tau_i(1) - \tau_i(0)$ for binary treatments
$X \in \{0, 1\}$. -/
@[nolint defsWithUnderscore]
noncomputable def ate [Zero 𝒳] [One 𝒳] (m : BivariateSCM 𝒳 ℝ) : ℝ :=
  causalEffect m 1 - causalEffect m 0

/-- Unapplied definitional equation for `ate`. -/
theorem ate_def [Zero 𝒳] [One 𝒳] (m : BivariateSCM 𝒳 ℝ) :
    ate m = causalEffect m 1 - causalEffect m 0 := by
  simp [ate]

/-- Under $\mathcal{G}_2 : Y \to X$, the average treatment effect $\mathrm{ATE}_2$ vanishes
identically. -/
@[simp]
theorem ate_reverse_eq_zero [Zero 𝒳] [One 𝒳] (m : ReverseSCM 𝒳 ℝ) :
    ate (.reverse m) = 0 := by
  rw [ate_def, causalEffect_reverse m, causalEffect_reverse m, sub_self]

/-- Marginal causal effect $E_i(x) = \frac{d}{dx} \tau_i(x)$ for a continuous treatment
$X \in \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def marginalCausalEffect (m : BivariateSCM ℝ ℝ) (x : ℝ) : ℝ :=
  deriv (causalEffect m) x

/-- Unapplied definitional equation for `marginalCausalEffect`. -/
theorem marginalCausalEffect_def (m : BivariateSCM ℝ ℝ) :
    marginalCausalEffect m = deriv (causalEffect m) := by
  ext x
  simp [marginalCausalEffect]

/-- Under $\mathcal{G}_2 : Y \to X$, the marginal causal effect $E_2(x) = \frac{d}{dx}\tau_2(x)$
is identically zero for every $x \in \mathbb{R}$. -/
@[simp]
theorem marginalCausalEffect_reverse_eq_zero (m : ReverseSCM ℝ ℝ) (x : ℝ) :
    marginalCausalEffect (.reverse m) x = 0 := by
  have hfn : causalEffect (.reverse m) = fun _ ↦ ∫ y, y ∂(m.causeLaw : Measure ℝ) := by
    ext t
    simp
  rw [marginalCausalEffect_def, hfn, deriv_const]

end SCMOperations

/-! ### Decision-Theoretic Framework & Regularity Conditions -/

section DecisionFramework

/-- Predicate expressing that $a \in A$ minimizes an objective $R : \mathcal{A} \to \mathbb{R}$
over the feasible action set $A \subseteq \mathcal{A}$. -/
@[nolint defsWithUnderscore]
def IsOptimalActionOn {𝒜 : Type*} (A : Set 𝒜) (R : 𝒜 → ℝ) (a : 𝒜) : Prop :=
  a ∈ A ∧ IsMinOn R A a

@[simp]
theorem isOptimalActionOn_iff {𝒜 : Type*} {A : Set 𝒜} {R : 𝒜 → ℝ} {a : 𝒜} :
    IsOptimalActionOn A R a ↔ a ∈ A ∧ ∀ x ∈ A, R a ≤ R x := by
  simp [IsOptimalActionOn, isMinOn_iff]

/-- Regularity conditions (Assumption 1) for a bivariate causal
decision problem with action space `A : Set 𝒜` and expected posterior loss functions
$R_i(a) = \mathbb{E}[L(a, \mathcal{G}_i, \theta_i) \mid \mathcal{G}_i, \mathbf{D}]$ for
$i \in \{1, 2\}$. -/
structure RegularDecisionProblem (𝒜 : Type*) [TopologicalSpace 𝒜] where
  /-- Feasible action set $\mathcal{A}$. -/
  actions : Set 𝒜
  /-- Nonemptiness of the feasible action set. -/
  nonempty_actions : actions.Nonempty
  /-- Compactness of the feasible action set (Assumption 1, item 1). -/
  isCompact_actions : IsCompact actions
  /-- Expected posterior loss $R_1(a)$ under structure $\mathcal{G}_1 : X \to Y$. -/
  expectedLoss₁ : 𝒜 → ℝ
  /-- Expected posterior loss $R_2(a)$ under structure $\mathcal{G}_2 : Y \to X$. -/
  expectedLoss₂ : 𝒜 → ℝ
  /-- Continuity of $a \mapsto R_1(a)$ on the feasible action set (Assumption 1, item 3). -/
  continuousOn_expectedLoss₁ : ContinuousOn expectedLoss₁ actions
  /-- Continuity of $a \mapsto R_2(a)$ on the feasible action set (Assumption 1, item 3). -/
  continuousOn_expectedLoss₂ : ContinuousOn expectedLoss₂ actions

attribute [nolint defsWithUnderscore] RegularDecisionProblem.actions
  RegularDecisionProblem.expectedLoss₁ RegularDecisionProblem.expectedLoss₂

/-- Posterior expected loss under model averaging with structure probability
$p_1 = P(\mathcal{G}_1 \mid \mathbf{D})$ and $p_2 = 1 - p_1 = P(\mathcal{G}_2 \mid \mathbf{D})$. -/
@[nolint defsWithUnderscore]
def modelAveragedLoss {𝒜 : Type*} (R₁ R₂ : 𝒜 → ℝ) (p₁ : ℝ) (a : 𝒜) : ℝ :=
  p₁ * R₁ a + (1 - p₁) * R₂ a

@[simp]
theorem modelAveragedLoss_apply {𝒜 : Type*} (R₁ R₂ : 𝒜 → ℝ) (p₁ : ℝ) (a : 𝒜) :
    modelAveragedLoss R₁ R₂ p₁ a = p₁ * R₁ a + (1 - p₁) * R₂ a := by
  simp [modelAveragedLoss]

/-- Model selection (MS) decision rule: selects the MAP causal
structure ($\mathcal{G}_1$ when $p_1 \ge 1/2$, $\mathcal{G}_2$ when $p_1 < 1/2$) and chooses an
action minimizing expected posterior loss under that selected structure. -/
@[nolint defsWithUnderscore]
def IsModelSelectionAction {𝒜 : Type*} (A : Set 𝒜) (R₁ R₂ : 𝒜 → ℝ) (p₁ : ℝ) (a : 𝒜) : Prop :=
  (2⁻¹ ≤ p₁ ∧ IsOptimalActionOn A R₁ a) ∨ (p₁ < 2⁻¹ ∧ IsOptimalActionOn A R₂ a)

@[simp]
theorem isModelSelectionAction_of_ge {𝒜 : Type*} {A : Set 𝒜} {R₁ R₂ : 𝒜 → ℝ} {p₁ : ℝ}
    (hp : 2⁻¹ ≤ p₁) {a : 𝒜} :
    IsModelSelectionAction A R₁ R₂ p₁ a ↔ IsOptimalActionOn A R₁ a := by
  unfold IsModelSelectionAction
  constructor
  · rintro (⟨_, h⟩ | ⟨hlt, _⟩)
    · exact h
    · linarith
  · intro h
    exact Or.inl ⟨hp, h⟩

@[simp]
theorem isModelSelectionAction_of_lt {𝒜 : Type*} {A : Set 𝒜} {R₁ R₂ : 𝒜 → ℝ} {p₁ : ℝ}
    (hp : p₁ < 2⁻¹) {a : 𝒜} :
    IsModelSelectionAction A R₁ R₂ p₁ a ↔ IsOptimalActionOn A R₂ a := by
  unfold IsModelSelectionAction
  constructor
  · rintro (⟨hge, _⟩ | ⟨_, h⟩)
    · linarith
    · exact h
  · intro h
    exact Or.inr ⟨hp, h⟩

/-- Model averaging (MA) decision rule: chooses an action
minimizing the posterior-weighted expected loss $p_1 R_1(a) + (1 - p_1) R_2(a)$ over $A$. -/
@[nolint defsWithUnderscore]
def IsModelAveragingAction {𝒜 : Type*} (A : Set 𝒜) (R₁ R₂ : 𝒜 → ℝ) (p₁ : ℝ) (a : 𝒜) : Prop :=
  IsOptimalActionOn A (modelAveragedLoss R₁ R₂ p₁) a

@[simp]
theorem isModelAveragingAction_iff {𝒜 : Type*} {A : Set 𝒜} {R₁ R₂ : 𝒜 → ℝ} {p₁ : ℝ} {a : 𝒜} :
    IsModelAveragingAction A R₁ R₂ p₁ a ↔
      a ∈ A ∧ ∀ x ∈ A, p₁ * R₁ a + (1 - p₁) * R₂ a ≤ p₁ * R₁ x + (1 - p₁) * R₂ x := by
  simp [IsModelAveragingAction]

section Existence

variable {𝒜 : Type*} [TopologicalSpace 𝒜]

/-- Existence of an optimal action under $\mathcal{G}_1$ for any regular decision problem. -/
theorem RegularDecisionProblem.exists_optimalAction₁ (P : RegularDecisionProblem 𝒜) :
    ∃ a, IsOptimalActionOn P.actions P.expectedLoss₁ a := by
  obtain ⟨a, ha, hmin⟩ :=
    P.isCompact_actions.exists_isMinOn P.nonempty_actions P.continuousOn_expectedLoss₁
  exact ⟨a, ha, hmin⟩

/-- Existence of an optimal action under $\mathcal{G}_2$ for any regular decision problem. -/
theorem RegularDecisionProblem.exists_optimalAction₂ (P : RegularDecisionProblem 𝒜) :
    ∃ a, IsOptimalActionOn P.actions P.expectedLoss₂ a := by
  obtain ⟨a, ha, hmin⟩ :=
    P.isCompact_actions.exists_isMinOn P.nonempty_actions P.continuousOn_expectedLoss₂
  exact ⟨a, ha, hmin⟩

/-- Existence of a model-selection action for any regular decision problem and posterior
probability $p_1 \in \mathbb{R}$. -/
theorem RegularDecisionProblem.exists_modelSelectionAction (P : RegularDecisionProblem 𝒜)
    (p₁ : ℝ) :
    ∃ a, IsModelSelectionAction P.actions P.expectedLoss₁ P.expectedLoss₂ p₁ a := by
  by_cases hp : 2⁻¹ ≤ p₁
  · obtain ⟨a, ha⟩ := P.exists_optimalAction₁
    exact ⟨a, Or.inl ⟨hp, ha⟩⟩
  · push Not at hp
    obtain ⟨a, ha⟩ := P.exists_optimalAction₂
    exact ⟨a, Or.inr ⟨hp, ha⟩⟩

/-- Existence of a model-averaging action for any regular decision problem and posterior
probability $p_1 \in \mathbb{R}$. -/
theorem RegularDecisionProblem.exists_modelAveragingAction (P : RegularDecisionProblem 𝒜)
    (p₁ : ℝ) :
    ∃ a, IsModelAveragingAction P.actions P.expectedLoss₁ P.expectedLoss₂ p₁ a := by
  have hcont : ContinuousOn (modelAveragedLoss P.expectedLoss₁ P.expectedLoss₂ p₁) P.actions := by
    have hfn : modelAveragedLoss P.expectedLoss₁ P.expectedLoss₂ p₁ =
        fun a ↦ p₁ * P.expectedLoss₁ a + (1 - p₁) * P.expectedLoss₂ a := by
      ext a
      simp
    rw [hfn]
    exact (continuousOn_const.mul P.continuousOn_expectedLoss₁).add
      (continuousOn_const.mul P.continuousOn_expectedLoss₂)
  obtain ⟨a, ha, hmin⟩ := P.isCompact_actions.exists_isMinOn P.nonempty_actions hcont
  exact ⟨a, ha, hmin⟩

end Existence

end DecisionFramework

/-! ### Simulation DGP Causal Effects (`BivariateCausalDecisions.tex:420-443`, Section 6.1) -/

section SimulationDGPs

/-- Causal effect function $\tau_1(x) = \beta x$ of the heteroskedastic linear-mean DGP
$Y = \beta X + \epsilon_Y$ with $\mathbb{E}[\epsilon_Y \mid X] = 0$. -/
@[nolint defsWithUnderscore]
def heteroskedasticCausalEffect (β x : ℝ) : ℝ :=
  β * x

/-- Causal effect function $\tau_1(x) = \beta x + \gamma x^2$ of the nonlinear quadratic DGP
$Y = \beta X + \gamma X^2 + \epsilon_Y$ with $\mathbb{E}[\epsilon_Y \mid X] = 0$. -/
@[nolint defsWithUnderscore]
def nonlinearCausalEffect (β γ x : ℝ) : ℝ :=
  β * x + γ * x ^ 2

/-- Marginal causal effect $E_1(x) = \frac{d}{dx}(\beta x) = \beta$ for the heteroskedastic DGP. -/
@[simp]
theorem deriv_heteroskedasticCausalEffect (β x : ℝ) :
    deriv (heteroskedasticCausalEffect β) x = β := by
  have hfn : heteroskedasticCausalEffect β = fun t : ℝ ↦ β * t := by
    ext t
    simp [heteroskedasticCausalEffect]
  rw [hfn, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

/-- Marginal causal effect $E_1(x) = \frac{d}{dx}(\beta x + \gamma x^2) = \beta + 2\gamma x$ for
the nonlinear DGP. -/
@[simp]
theorem deriv_nonlinearCausalEffect (β γ x : ℝ) :
    deriv (nonlinearCausalEffect β γ) x = β + 2 * γ * x := by
  have hfn : nonlinearCausalEffect β γ = fun t : ℝ ↦ β * t + γ * t ^ 2 := by
    ext t
    simp [nonlinearCausalEffect]
  rw [hfn]
  have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ β * t) x :=
    differentiableAt_id.const_mul β
  have hd2 : DifferentiableAt ℝ (fun t : ℝ ↦ γ * t ^ 2) x :=
    (differentiableAt_id.pow 2).const_mul γ
  change deriv ((fun t : ℝ ↦ β * t) + (fun t : ℝ ↦ γ * t ^ 2)) x = β + 2 * γ * x
  rw [deriv_add hd1 hd2, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  rw [deriv_const_mul _ hpow.differentiableAt, hpow.deriv]
  ring

/-- Binary treatment ATE identity $\tau_1(1) - \tau_1(0) = \int_0^1 E_1(x)\,dx = \beta$ for the
heteroskedastic DGP (`BivariateCausalDecisions.tex:441`). -/
theorem heteroskedastic_ate_eq_integral (β : ℝ) :
    heteroskedasticCausalEffect β 1 - heteroskedasticCausalEffect β 0 =
      ∫ x in (0 : ℝ)..1, deriv (heteroskedasticCausalEffect β) x := by
  simp [heteroskedasticCausalEffect]

/-- Binary treatment ATE identity $\tau_1(1) - \tau_1(0) = \int_0^1 E_1(x)\,dx = \beta + \gamma$
for the nonlinear DGP (`BivariateCausalDecisions.tex:441`). -/
theorem nonlinear_ate_eq_integral (β γ : ℝ) :
    nonlinearCausalEffect β γ 1 - nonlinearCausalEffect β γ 0 =
      ∫ x in (0 : ℝ)..1, deriv (nonlinearCausalEffect β γ) x := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (nonlinearCausalEffect β γ) (β + 2 * γ * x) x := by
    intro x _
    have hfn : nonlinearCausalEffect β γ = fun t : ℝ ↦ β * t + γ * t ^ 2 := by
      ext t
      simp [nonlinearCausalEffect]
    rw [hfn]
    have h1 : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have h2 : HasDerivAt (fun t : ℝ ↦ γ * t ^ 2) (2 * γ * x) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul γ
      convert hp using 1
      ring
    exact h1.add h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ β + 2 * γ * x) volume 0 1 :=
    (Continuous.intervalIntegrable (by continuity) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [deriv_nonlinearCausalEffect]
  linarith [show nonlinearCausalEffect β γ 1 - nonlinearCausalEffect β γ 0 = β + γ by
    simp [nonlinearCausalEffect]]

end SimulationDGPs

end Papers.arxiv_2507_23495
