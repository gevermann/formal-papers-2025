module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, "Proof of admissible weights",
   arXiv:2506.18908 (v1), https://arxiv.org/abs/2506.18908. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.Growth.Nilpotent
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Core Definitions for Admissible Weights (`arXiv:2506.18908v1`)

Core definitions for Sections 2–4 of Hao Yu's *"Proof of admissible weights"*
(`arXiv:2506.18908v1`): group weights, two-variable kernel weights, polynomial and sub-exponential
weights, polynomial ball growth and minimal growth rate $d(X)$, counting-measure $\ell^q$ norms
via Mathlib's `MeasureTheory.eLpNorm`, $(p, r)$-admissible weights, and explicit polynomial-weight
constants.
-/

public section

open Filter Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2506_18908

/-! ### Group Weights and Kernel Weights -/

/-- A real-valued **group weight** $w : G \to [1, \infty)$ on a group $G$, satisfying $w(1) = 1$,
symmetry $w(x^{-1}) = w(x)$, and submultiplicativity $w(x y) \le w(x) w(y)$. -/
class IsGroupWeight {G : Type*} [Group G] (w : G → ℝ) : Prop where
  /-- Positivity lower bound $1 \le w(x)$ for all $x \in G$. -/
  one_le : ∀ x : G, 1 ≤ w x
  /-- Submultiplicativity $w(x y) \le w(x) w(y)$ for all $x, y \in G$. -/
  mul_le : ∀ x y : G, w (x * y) ≤ w x * w y
  /-- Inversion invariance $w(x^{-1}) = w(x)$ for all $x \in G$. -/
  map_inv : ∀ x : G, w x⁻¹ = w x
  /-- Normalization $w(1) = 1$ at the group identity. -/
  map_one : w 1 = 1

/-- Definitional unfolding of `IsGroupWeight`. -/
theorem isGroupWeight_def {G : Type*} [Group G] (w : G → ℝ) :
    IsGroupWeight w = ((∀ x : G, 1 ≤ w x) ∧ (∀ x y : G, w (x * y) ≤ w x * w y) ∧
      (∀ x : G, w x⁻¹ = w x) ∧ w 1 = 1) :=
  propext ⟨fun h ↦ ⟨h.one_le, h.mul_le, h.map_inv, h.map_one⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Logical characterization of `IsGroupWeight`. -/
@[simp, grind =] theorem isGroupWeight_iff {G : Type*} [Group G] {w : G → ℝ} :
    IsGroupWeight w ↔ (∀ x : G, 1 ≤ w x) ∧ (∀ x y : G, w (x * y) ≤ w x * w y) ∧
      (∀ x : G, w x⁻¹ = w x) ∧ w 1 = 1 :=
  ⟨fun h ↦ ⟨h.one_le, h.mul_le, h.map_inv, h.map_one⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The trivial constant group weight $x \mapsto 1$ on $G$. -/
def constGroupWeight (G : Type*) : G → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `constGroupWeight`. -/
lemma constGroupWeight_def (G : Type*) : constGroupWeight G = fun _ ↦ (1 : ℝ) := by rfl

/-- Evaluation of `constGroupWeight` at any point. -/
@[simp, grind =] lemma constGroupWeight_apply (G : Type*) (x : G) :
    constGroupWeight G x = 1 := by rfl

/-- A two-variable **kernel weight** $w : X \times X \to [1, \infty)$ on a set $X$, satisfying
$w(x, x) = 1$, symmetry $w(x, y) = w(y, x)$, and submultiplicativity
$w(x, y) \le w(x, z) w(z, y)$. -/
class IsKernelWeight {X : Type*} (w : X → X → ℝ) : Prop where
  /-- Lower bound $1 \le w(x, y)$ for all $x, y \in X$. -/
  one_le : ∀ x y : X, 1 ≤ w x y
  /-- Triangle submultiplicativity $w(x, y) \le w(x, z) w(z, y)$ for all $x, z, y \in X$. -/
  mul_le : ∀ x z y : X, w x y ≤ w x z * w z y
  /-- Symmetry $w(x, y) = w(y, x)$ for all $x, y \in X$. -/
  symm : ∀ x y : X, w x y = w y x
  /-- Diagonal normalization $w(x, x) = 1$ for all $x \in X$. -/
  diag : ∀ x : X, w x x = 1

/-- Definitional unfolding of `IsKernelWeight`. -/
theorem isKernelWeight_def {X : Type*} (w : X → X → ℝ) :
    IsKernelWeight w = ((∀ x y : X, 1 ≤ w x y) ∧ (∀ x z y : X, w x y ≤ w x z * w z y) ∧
      (∀ x y : X, w x y = w y x) ∧ (∀ x : X, w x x = 1)) :=
  propext ⟨fun h ↦ ⟨h.one_le, h.mul_le, h.symm, h.diag⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Logical characterization of `IsKernelWeight`. -/
@[simp, grind =] theorem isKernelWeight_iff {X : Type*} {w : X → X → ℝ} :
    IsKernelWeight w ↔ (∀ x y : X, 1 ≤ w x y) ∧ (∀ x z y : X, w x y ≤ w x z * w z y) ∧
      (∀ x y : X, w x y = w y x) ∧ (∀ x : X, w x x = 1) :=
  ⟨fun h ↦ ⟨h.one_le, h.mul_le, h.symm, h.diag⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The trivial constant kernel weight $(x, y) \mapsto 1$ on $X$. -/
def constKernelWeight (X : Type*) : X → X → ℝ := fun _ _ ↦ 1

/-- Definitional unfolding of `constKernelWeight`. -/
lemma constKernelWeight_def (X : Type*) : constKernelWeight X = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Evaluation of `constKernelWeight` at any pair $(x, y)$. -/
@[simp, grind =] lemma constKernelWeight_apply (X : Type*) (x y : X) :
    constKernelWeight X x y = 1 := by rfl

/-- A binary function $w : G \to G \to \mathbb{R}$ is **left-invariant** if
$w(g x, g y) = w(x, y)$ for all $g, x, y \in G$. -/
def IsLeftInvariant {G : Type*} [Mul G] (w : G → G → ℝ) : Prop :=
  ∀ g x y : G, w (g * x) (g * y) = w x y

/-- Definitional unfolding of `IsLeftInvariant`. -/
lemma isLeftInvariant_def {G : Type*} [Mul G] (w : G → G → ℝ) :
    IsLeftInvariant w = (∀ g x y : G, w (g * x) (g * y) = w x y) := by rfl

/-- Logical characterization of `IsLeftInvariant`. -/
@[simp, grind =] lemma isLeftInvariant_iff {G : Type*} [Mul G] {w : G → G → ℝ} :
    IsLeftInvariant w ↔ ∀ g x y : G, w (g * x) (g * y) = w x y := by rfl

/-- The left-invariant kernel $(x, y) \mapsto w(x^{-1} y)$ induced by $w : G \to \mathbb{R}$. -/
def leftInvariantKernel {G : Type*} [Group G] (w : G → ℝ) (x y : G) : ℝ := w (x⁻¹ * y)

/-- Definitional unfolding of `leftInvariantKernel`. -/
lemma leftInvariantKernel_def {G : Type*} [Group G] (w : G → ℝ) (x y : G) :
    leftInvariantKernel w x y = w (x⁻¹ * y) := by rfl

/-- Evaluation of `leftInvariantKernel`. -/
@[simp, grind =] lemma leftInvariantKernel_apply {G : Type*} [Group G] (w : G → ℝ) (x y : G) :
    leftInvariantKernel w x y = w (x⁻¹ * y) := by rfl

/-! ### Classic Weights -/

/-- The polynomial weight $w_s(x, y) = (1 + d(x, y))^s$ on a pseudometric space $X$. -/
noncomputable def polynomialWeight {X : Type*} [PseudoMetricSpace X] (s : ℝ) (x y : X) : ℝ :=
  (1 + dist x y) ^ s

/-- Definitional unfolding of `polynomialWeight`. -/
lemma polynomialWeight_def {X : Type*} [PseudoMetricSpace X] (s : ℝ) (x y : X) :
    polynomialWeight s x y = (1 + dist x y) ^ s := by rfl

/-- Evaluation of `polynomialWeight`. -/
@[simp, grind =] lemma polynomialWeight_apply {X : Type*} [PseudoMetricSpace X] (s : ℝ)
    (x y : X) : polynomialWeight s x y = (1 + dist x y) ^ s := by rfl

/-- The one-variable polynomial group weight $x \mapsto (1 + l(x))^s$ on a group. -/
noncomputable def polynomialGroupWeight {G : Type*} [Group G] (l : GroupSeminorm G) (s : ℝ)
    (x : G) : ℝ := (1 + l x) ^ s

/-- Definitional unfolding of `polynomialGroupWeight`. -/
lemma polynomialGroupWeight_def {G : Type*} [Group G] (l : GroupSeminorm G) (s : ℝ) (x : G) :
    polynomialGroupWeight l s x = (1 + l x) ^ s := by rfl

/-- Evaluation of `polynomialGroupWeight`. -/
@[simp, grind =] lemma polynomialGroupWeight_apply {G : Type*} [Group G] (l : GroupSeminorm G)
    (s : ℝ) (x : G) : polynomialGroupWeight l s x = (1 + l x) ^ s := by rfl

/-- The sub-exponential weight $f_{\alpha, \beta}(x, y) = \exp(\alpha \, d(x, y)^\beta)$ on a
pseudometric space $X$. -/
noncomputable def subExponentialWeight {X : Type*} [PseudoMetricSpace X] (α β : ℝ) (x y : X) :
    ℝ := Real.exp (α * dist x y ^ β)

/-- Definitional unfolding of `subExponentialWeight`. -/
lemma subExponentialWeight_def {X : Type*} [PseudoMetricSpace X] (α β : ℝ) (x y : X) :
    subExponentialWeight α β x y = Real.exp (α * dist x y ^ β) := by rfl

/-- Evaluation of `subExponentialWeight`. -/
@[simp, grind =] lemma subExponentialWeight_apply {X : Type*} [PseudoMetricSpace X] (α β : ℝ)
    (x y : X) : subExponentialWeight α β x y = Real.exp (α * dist x y ^ β) := by rfl

/-- The one-variable sub-exponential group weight $x \mapsto \exp(\alpha \, l(x)^\beta)$. -/
noncomputable def subExponentialGroupWeight {G : Type*} [Group G] (l : GroupSeminorm G)
    (α β : ℝ) (x : G) : ℝ := Real.exp (α * l x ^ β)

/-- Definitional unfolding of `subExponentialGroupWeight`. -/
lemma subExponentialGroupWeight_def {G : Type*} [Group G] (l : GroupSeminorm G) (α β : ℝ)
    (x : G) : subExponentialGroupWeight l α β x = Real.exp (α * l x ^ β) := by rfl

/-- Evaluation of `subExponentialGroupWeight`. -/
@[simp, grind =] lemma subExponentialGroupWeight_apply {G : Type*} [Group G] (l : GroupSeminorm G)
    (α β : ℝ) (x : G) : subExponentialGroupWeight l α β x = Real.exp (α * l x ^ β) := by rfl

/-! ### Polynomial Growth and Minimal Growth Rate -/

/-- A pseudometric space $X$ satisfies the **polynomial growth bound** with parameters $C > 0$
and $d > 0$ if every open ball $B(x, \tau)$ ($\tau \ge 1$) is finite with cardinality at most
$C \tau^d$. -/
def IsPolynomialGrowthBound (X : Type*) [PseudoMetricSpace X] (C d : ℝ) : Prop :=
  0 < C ∧ 0 < d ∧ ∀ x : X, ∀ τ : ℝ, 1 ≤ τ →
    (Metric.ball x τ).Finite ∧ ((Metric.ball x τ).ncard : ℝ) ≤ C * τ ^ d

/-- Definitional unfolding of `IsPolynomialGrowthBound`. -/
lemma isPolynomialGrowthBound_def (X : Type*) [PseudoMetricSpace X] (C d : ℝ) :
    IsPolynomialGrowthBound X C d = (0 < C ∧ 0 < d ∧ ∀ x : X, ∀ τ : ℝ, 1 ≤ τ →
      (Metric.ball x τ).Finite ∧ ((Metric.ball x τ).ncard : ℝ) ≤ C * τ ^ d) := by rfl

/-- Logical characterization of `IsPolynomialGrowthBound`. -/
@[simp, grind =] lemma isPolynomialGrowthBound_iff {X : Type*} [PseudoMetricSpace X] {C d : ℝ} :
    IsPolynomialGrowthBound X C d ↔ 0 < C ∧ 0 < d ∧ ∀ x : X, ∀ τ : ℝ, 1 ≤ τ →
      (Metric.ball x τ).Finite ∧ ((Metric.ball x τ).ncard : ℝ) ≤ C * τ ^ d := by rfl

/-- Positivity of the constant `C` in `IsPolynomialGrowthBound X C d`. -/
lemma IsPolynomialGrowthBound.C_pos {X : Type*} [PseudoMetricSpace X] {C d : ℝ}
    (h : IsPolynomialGrowthBound X C d) : 0 < C :=
  (isPolynomialGrowthBound_iff.mp h).1

/-- Positivity of the growth exponent `d` in `IsPolynomialGrowthBound X C d`. -/
lemma IsPolynomialGrowthBound.d_pos {X : Type*} [PseudoMetricSpace X] {C d : ℝ}
    (h : IsPolynomialGrowthBound X C d) : 0 < d :=
  (isPolynomialGrowthBound_iff.mp h).2.1

/-- Finiteness of open balls `Metric.ball x τ` ($\tau \ge 1$) under `IsPolynomialGrowthBound`. -/
lemma IsPolynomialGrowthBound.finite_ball {X : Type*} [PseudoMetricSpace X] {C d : ℝ}
    (h : IsPolynomialGrowthBound X C d) (x : X) {τ : ℝ} (hτ : 1 ≤ τ) :
    (Metric.ball x τ).Finite :=
  ((isPolynomialGrowthBound_iff.mp h).2.2 x τ hτ).1

/-- Polynomial cardinality bound on `Metric.ball x τ` ($\tau \ge 1$) under
`IsPolynomialGrowthBound`. -/
lemma IsPolynomialGrowthBound.ncard_ball_le {X : Type*} [PseudoMetricSpace X] {C d : ℝ}
    (h : IsPolynomialGrowthBound X C d) (x : X) {τ : ℝ} (hτ : 1 ≤ τ) :
    ((Metric.ball x τ).ncard : ℝ) ≤ C * τ ^ d :=
  ((isPolynomialGrowthBound_iff.mp h).2.2 x τ hτ).2

/-- The set of admissible polynomial growth exponents $d > 0$ for a pseudometric space $X$. -/
def polyGrowthExponents (X : Type*) [PseudoMetricSpace X] : Set ℝ :=
  {d : ℝ | ∃ C : ℝ, IsPolynomialGrowthBound X C d}

/-- Definitional unfolding of `polyGrowthExponents`. -/
lemma polyGrowthExponents_def (X : Type*) [PseudoMetricSpace X] :
    polyGrowthExponents X = {d : ℝ | ∃ C : ℝ, IsPolynomialGrowthBound X C d} := by rfl

/-- Membership characterization for `polyGrowthExponents`. -/
@[simp, grind =] lemma mem_polyGrowthExponents_iff {X : Type*} [PseudoMetricSpace X] {d : ℝ} :
    d ∈ polyGrowthExponents X ↔ ∃ C : ℝ, IsPolynomialGrowthBound X C d := by rfl

/-- A pseudometric space $X$ has **polynomial growth** if `polyGrowthExponents X` is nonempty. -/
def HasPolynomialGrowth (X : Type*) [PseudoMetricSpace X] : Prop := (polyGrowthExponents X).Nonempty

/-- Definitional unfolding of `HasPolynomialGrowth`. -/
lemma hasPolynomialGrowth_def (X : Type*) [PseudoMetricSpace X] :
    HasPolynomialGrowth X = (polyGrowthExponents X).Nonempty := by rfl

/-- Logical characterization of `HasPolynomialGrowth`. -/
@[simp, grind =] lemma hasPolynomialGrowth_iff {X : Type*} [PseudoMetricSpace X] :
    HasPolynomialGrowth X ↔ ∃ C d : ℝ, IsPolynomialGrowthBound X C d :=
  ⟨fun ⟨d, C, h⟩ ↦ ⟨C, d, h⟩, fun ⟨C, d, h⟩ ↦ ⟨d, C, h⟩⟩

/-- The minimal polynomial growth rate $d(X) = \inf \{d > 0 : \text{ball volume} \le C \tau^d\}$
of a pseudometric space $X$. -/
noncomputable def polynomialGrowthRate (X : Type*) [PseudoMetricSpace X] : ℝ :=
  sInf (polyGrowthExponents X)

/-- Definitional unfolding of `polynomialGrowthRate`. -/
lemma polynomialGrowthRate_def (X : Type*) [PseudoMetricSpace X] :
    polynomialGrowthRate X = sInf (polyGrowthExponents X) := by rfl

/-- The integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` equipped with the canonical
left-invariant word metric `Group.WithWordDist` generated by `{X, Y}`. -/
abbrev HeisenbergWordGroup :=
  Group.WithWordDist
    (TauCeti.HeisenbergGroup.stdGenFinset : Set (TauCeti.HeisenbergGroup ℤ))

/-- Scoped `Fact` witness enabling the canonical `Group.WithWordDist` metric on
`HeisenbergWordGroup`. -/
scoped instance instFactClosureHeisenbergStdGenFinset :
    Fact (Subgroup.closure
      (TauCeti.HeisenbergGroup.stdGenFinset : Set (TauCeti.HeisenbergGroup ℤ)) = ⊤) :=
  ⟨TauCeti.HeisenbergGroup.closure_stdGenFinset_eq_top⟩

/-! ### Counting-Measure $\ell^q$ Norm and $(p, r)$-Admissible Weights -/

/-- Canonical counting-measure $\ell^q$ norm on $X \to \mathbb{R}$, given directly by Mathlib's
`MeasureTheory.eLpNorm` for the counting measure on the discrete measurable space `⊤`. -/
noncomputable abbrev ellpNorm {X : Type*} (q : ℝ≥0∞) (f : X → ℝ) : ℝ≥0∞ :=
  @MeasureTheory.eLpNorm X ℝ _ _ ⊤ f q (@MeasureTheory.Measure.count X ⊤)

/-- The ball term $a_{r'}(\tau)$ in the $(p, r)$-admissibility condition. -/
noncomputable def admissibleBallTerm {X : Type*} [PseudoMetricSpace X] (r' : ℝ≥0∞)
    (v : X → X → ℝ) (τ : ℝ) : ℝ≥0∞ :=
  (⨆ x : X, ellpNorm r' ((Metric.ball x τ).indicator fun z ↦ v x z)) +
    (⨆ y : X, ellpNorm r' ((Metric.ball y τ).indicator fun z ↦ v z y))

/-- Definitional unfolding of `admissibleBallTerm`. -/
lemma admissibleBallTerm_def {X : Type*} [PseudoMetricSpace X] (r' : ℝ≥0∞) (v : X → X → ℝ)
    (τ : ℝ) :
    admissibleBallTerm r' v τ =
      (⨆ x : X, ellpNorm r' ((Metric.ball x τ).indicator fun z ↦ v x z)) +
        (⨆ y : X, ellpNorm r' ((Metric.ball y τ).indicator fun z ↦ v z y)) := by rfl

/-- The tail term $b_{p'}(\tau)$ in the $(p, r)$-admissibility condition. -/
noncomputable def admissibleTailTerm {X : Type*} [PseudoMetricSpace X] (p' : ℝ≥0∞)
    (w v : X → X → ℝ) (τ : ℝ) : ℝ≥0∞ :=
  (⨆ x : X, ellpNorm p' ((Metric.ball x τ)ᶜ.indicator fun z ↦ v x z * (w x z)⁻¹)) +
    (⨆ y : X, ellpNorm p' ((Metric.ball y τ)ᶜ.indicator fun z ↦ v z y * (w z y)⁻¹))

/-- Definitional unfolding of `admissibleTailTerm`. -/
lemma admissibleTailTerm_def {X : Type*} [PseudoMetricSpace X] (p' : ℝ≥0∞) (w v : X → X → ℝ)
    (τ : ℝ) :
    admissibleTailTerm p' w v τ =
      (⨆ x : X, ellpNorm p' ((Metric.ball x τ)ᶜ.indicator fun z ↦ v x z * (w x z)⁻¹)) +
        (⨆ y : X, ellpNorm p' ((Metric.ball y τ)ᶜ.indicator fun z ↦ v z y * (w z y)⁻¹)) := by rfl

/-- Explicit witness predicate that an auxiliary kernel weight $v$ and constants $D > 0$,
$\theta \in (0, 1)$ verify $(p, r)$-admissibility of $w$. -/
structure IsAdmissibleWeightWitness {X : Type*} [PseudoMetricSpace X] (p r : ℝ≥0∞)
    (w v : X → X → ℝ) (D θ : ℝ) : Prop where
  /-- Auxiliary weight condition on $v$. -/
  isKernelWeight_aux : IsKernelWeight v
  /-- Positive constant $D > 0$. -/
  D_pos : 0 < D
  /-- Lower exponent bound $0 < \theta$. -/
  θ_pos : 0 < θ
  /-- Upper exponent bound $\theta < 1$. -/
  θ_lt_one : θ < 1
  /-- Quasi-submultiplicativity $w(x, y) \le D (w(x, z) v(z, y) + v(x, z) w(z, y))$. -/
  quasi_submul : ∀ x y z : X, w x y ≤ D * (w x z * v z y + v x z * w z y)
  /-- Uniform row and column $\ell^{p'}$ bound on $v w^{-1}$. -/
  row_col_bound :
    (⨆ x : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x z * (w x z)⁻¹)) +
      (⨆ y : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y * (w z y)⁻¹)) ≤
      ENNReal.ofReal D
  /-- Balance bound $\inf_{\tau > 0} (a_{r'}(\tau) + b_{p'}(\tau) t) \le D t^\theta$ for
  $t \ge 1$. -/
  inf_bound : ∀ t : ℝ, 1 ≤ t →
    (⨅ (τ : ℝ) (_ : 0 < τ), admissibleBallTerm (ENNReal.conjExponent r) v τ +
      admissibleTailTerm (ENNReal.conjExponent p) w v τ * ENNReal.ofReal t) ≤
      ENNReal.ofReal (D * t ^ θ)

/-- Definitional unfolding of `IsAdmissibleWeightWitness`. -/
lemma isAdmissibleWeightWitness_def {X : Type*} [PseudoMetricSpace X] (p r : ℝ≥0∞)
    (w v : X → X → ℝ) (D θ : ℝ) :
    IsAdmissibleWeightWitness p r w v D θ = (IsKernelWeight v ∧ 0 < D ∧ 0 < θ ∧ θ < 1 ∧
      (∀ x y z : X, w x y ≤ D * (w x z * v z y + v x z * w z y)) ∧
      ((⨆ x : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x z * (w x z)⁻¹)) +
        (⨆ y : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y * (w z y)⁻¹)) ≤
        ENNReal.ofReal D) ∧
      (∀ t : ℝ, 1 ≤ t →
        (⨅ (τ : ℝ) (_ : 0 < τ), admissibleBallTerm (ENNReal.conjExponent r) v τ +
          admissibleTailTerm (ENNReal.conjExponent p) w v τ * ENNReal.ofReal t) ≤
          ENNReal.ofReal (D * t ^ θ))) :=
  propext ⟨fun h ↦ ⟨h.isKernelWeight_aux, h.D_pos, h.θ_pos, h.θ_lt_one, h.quasi_submul,
      h.row_col_bound, h.inf_bound⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Logical characterization of `IsAdmissibleWeightWitness`. -/
@[simp, grind =] lemma isAdmissibleWeightWitness_iff {X : Type*} [PseudoMetricSpace X]
    {p r : ℝ≥0∞} {w v : X → X → ℝ} {D θ : ℝ} :
    IsAdmissibleWeightWitness p r w v D θ ↔ IsKernelWeight v ∧ 0 < D ∧ 0 < θ ∧ θ < 1 ∧
      (∀ x y z : X, w x y ≤ D * (w x z * v z y + v x z * w z y)) ∧
      ((⨆ x : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x z * (w x z)⁻¹)) +
        (⨆ y : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y * (w z y)⁻¹)) ≤
        ENNReal.ofReal D) ∧
      (∀ t : ℝ, 1 ≤ t →
        (⨅ (τ : ℝ) (_ : 0 < τ), admissibleBallTerm (ENNReal.conjExponent r) v τ +
          admissibleTailTerm (ENNReal.conjExponent p) w v τ * ENNReal.ofReal t) ≤
          ENNReal.ofReal (D * t ^ θ)) :=
  ⟨fun h ↦ ⟨h.isKernelWeight_aux, h.D_pos, h.θ_pos, h.θ_lt_one, h.quasi_submul,
      h.row_col_bound, h.inf_bound⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- A kernel weight $w$ on a pseudometric space $X$ is **$(p, r)$-admissible** (with
$1 \le p, r \le \infty$) if there exist an auxiliary kernel weight $v$, $D > 0$, and
$\theta \in (0, 1)$ satisfying `IsAdmissibleWeightWitness p r w v D θ`. -/
def IsAdmissibleWeight {X : Type*} [PseudoMetricSpace X] (p r : ℝ≥0∞) (w : X → X → ℝ) : Prop :=
  1 ≤ p ∧ 1 ≤ r ∧ IsKernelWeight w ∧ ∃ v D θ, IsAdmissibleWeightWitness p r w v D θ

/-- Definitional unfolding of `IsAdmissibleWeight`. -/
lemma isAdmissibleWeight_def {X : Type*} [PseudoMetricSpace X] (p r : ℝ≥0∞) (w : X → X → ℝ) :
    IsAdmissibleWeight p r w =
      (1 ≤ p ∧ 1 ≤ r ∧ IsKernelWeight w ∧ ∃ v D θ, IsAdmissibleWeightWitness p r w v D θ) := by rfl

/-- Logical characterization of `IsAdmissibleWeight`. -/
@[simp, grind =] lemma isAdmissibleWeight_iff {X : Type*} [PseudoMetricSpace X]
    {p r : ℝ≥0∞} {w : X → X → ℝ} :
    IsAdmissibleWeight p r w ↔
      1 ≤ p ∧ 1 ≤ r ∧ IsKernelWeight w ∧ ∃ v D θ, IsAdmissibleWeightWitness p r w v D θ := by rfl

/-- Explicit uniform row/column $\ell^{p'}$ upper bound constant for `(polynomialWeight s)⁻¹`. -/
noncomputable def polynomialRowColBound (C d s : ℝ) (p : ℝ≥0∞) : ℝ :=
  if p = 1 then 2
  else 2 * (C + C * (2 : ℝ) ^ d /
    (1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s))) ^
      ((ENNReal.conjExponent p)⁻¹).toReal

/-- Definitional unfolding of `polynomialRowColBound`. -/
lemma polynomialRowColBound_def (C d s : ℝ) (p : ℝ≥0∞) :
    polynomialRowColBound C d s p =
      if p = 1 then 2
      else 2 * (C + C * (2 : ℝ) ^ d /
        (1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s))) ^
          ((ENNReal.conjExponent p)⁻¹).toReal := by rfl

/-- Evaluation of `polynomialRowColBound` at $p = 1$. -/
@[simp, grind =] lemma polynomialRowColBound_one (C d s : ℝ) :
    polynomialRowColBound C d s 1 = 2 := by simp [polynomialRowColBound_def]

/-- Evaluation of `polynomialRowColBound` for $1 < p$. -/
lemma polynomialRowColBound_of_one_lt (C d s : ℝ) {p : ℝ≥0∞} (hp : 1 < p) :
    polynomialRowColBound C d s p =
      2 * (C + C * (2 : ℝ) ^ d /
        (1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s))) ^
          ((ENNReal.conjExponent p)⁻¹).toReal := by
  rw [polynomialRowColBound_def, ite_eq_right hp.ne']

/-- Explicit $\tau$-independent constant in the tail estimate for $b_{p'}(\tau)$. -/
noncomputable def polynomialTailConst (C d s : ℝ) (p : ℝ≥0∞) : ℝ :=
  if p = 1 then 2
  else 2 * (C * (2 : ℝ) ^ d /
    (1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s))) ^
      ((ENNReal.conjExponent p)⁻¹).toReal

/-- Definitional unfolding of `polynomialTailConst`. -/
lemma polynomialTailConst_def (C d s : ℝ) (p : ℝ≥0∞) :
    polynomialTailConst C d s p =
      if p = 1 then 2
      else 2 * (C * (2 : ℝ) ^ d /
        (1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s))) ^
          ((ENNReal.conjExponent p)⁻¹).toReal := by rfl

/-- Evaluation of `polynomialTailConst` at $p = 1$. -/
@[simp, grind =] lemma polynomialTailConst_one (C d s : ℝ) :
    polynomialTailConst C d s 1 = 2 := by simp [polynomialTailConst_def]

/-- Evaluation of `polynomialTailConst` for $1 < p$. -/
lemma polynomialTailConst_of_one_lt (C d s : ℝ) {p : ℝ≥0∞} (hp : 1 < p) :
    polynomialTailConst C d s p =
      2 * (C * (2 : ℝ) ^ d /
        (1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s))) ^
          ((ENNReal.conjExponent p)⁻¹).toReal := by
  rw [polynomialTailConst_def, ite_eq_right hp.ne']

end Papers.arxiv_2506_18908

end
