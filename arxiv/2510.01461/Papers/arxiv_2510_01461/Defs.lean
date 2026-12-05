module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Yves Bouchet, Thibaut Vidal,
   "Optimization by Directional Attacks: Solving Problems with Neural Network Surrogates",
   arXiv:2510.01461, https://arxiv.org/abs/2510.01461. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.NonlinearProgramming.CoveringDirectSearch.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr

/-!
# Core Definitions for Composite Neural-Network Surrogate Optimization

Shared core definitions and basic API for Problem `(\mathbf{P})` and standing regularity
Assumption 1 from Pierre-Yves Bouchet and Thibaut Vidal, *Optimization by Directional Attacks:
Solving Problems with Neural Network Surrogates* (`arXiv:2510.01461`, Section 1), built on canonical
`Mathlib` and `PaperLib` carriers (`Optimization.IsAmple`, `Finset.softmax`).

## Main declarations

- `Papers.arxiv_2510_01461.IsAmple` (`public abbrev` for `Optimization.IsAmple`)
- `Papers.arxiv_2510_01461.feasibleSet`, `Papers.arxiv_2510_01461.IsGlobalSolution`,
  `Papers.arxiv_2510_01461.IsLocalSolution`, `Papers.arxiv_2510_01461.Dominates`,
  `Papers.arxiv_2510_01461.IsRegularCompositeProblem`,
  `Papers.arxiv_2510_01461.IsAscentDirection`
- `Papers.arxiv_2510_01461.reluVec`, `Papers.arxiv_2510_01461.softmaxVec`
-/

public section

namespace Papers.arxiv_2510_01461

open PaperLib
open scoped Topology

/-! ### Ampleness (`Optimization.IsAmple`) -/

section Ample
variable {X : Type*} [TopologicalSpace X]

/-- A subset `F` of a topological space is ample if `F ⊆ closure (interior F)`.
Alias for the canonical `PaperLib` carrier `Optimization.IsAmple`. -/
abbrev IsAmple (F : Set X) : Prop := Optimization.IsAmple F

lemma isAmple_def (F : Set X) : IsAmple F = (F ⊆ closure (interior F)) :=
  Optimization.isAmple_def F

@[grind =] lemma isAmple_iff {F : Set X} : IsAmple F ↔ F ⊆ closure (interior F) :=
  Optimization.isAmple_iff

/-- Every nonempty ample set has nonempty interior. -/
theorem IsAmple.interior_nonempty {F : Set X} (hF : IsAmple F) (hne : F.Nonempty) :
    (interior F).Nonempty := Optimization.IsAmple.nonempty_interior hF hne

/-- Every open subset of a topological space is ample. -/
theorem isAmple_of_isOpen {F : Set X} (hF : IsOpen F) : IsAmple F :=
  Optimization.isAmple_of_isOpen hF

end Ample

/-- A singleton in `ℝ` is not ample, witnessing that ampleness excludes isolated feasible points. -/
theorem not_isAmple_singleton_real (x : ℝ) : ¬ IsAmple ({x} : Set ℝ) := by
  intro h
  have hsub : ({x} : Set ℝ) ⊆ closure (interior ({x} : Set ℝ)) := isAmple_iff.mp h
  have hint : interior ({x} : Set ℝ) = ∅ := by simp
  have hmem : x ∈ closure (∅ : Set ℝ) := hint ▸ hsub (Set.mem_singleton x)
  simp at hmem

/-! ### Composite surrogate optimization problem, dominance, and regularity -/

section FeasibleAndGlobal
variable {X : Type*} {m p : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
  (f : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)

/-- The feasible set `{x | c (Φ x) ≤ 0}` of the composite surrogate optimization problem. -/
def feasibleSet : Set X := {x | c (Φ x) ≤ 0}

lemma feasibleSet_def : feasibleSet Φ c = {x | c (Φ x) ≤ 0} := by rfl

/-- `xStar` is a global solution to maximizing `f (Φ x)` subject to `c (Φ x) ≤ 0`. -/
def IsGlobalSolution (xStar : X) : Prop :=
  xStar ∈ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (feasibleSet Φ c) xStar

lemma isGlobalSolution_def (xStar : X) :
    IsGlobalSolution Φ f c xStar =
      (xStar ∈ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (feasibleSet Φ c) xStar) := by rfl

/-- `x₂` dominates `x₁` (`Dominates Φ f c x₁ x₂`) if `c (Φ x₂) ≤ 0` and `f (Φ x₁) < f (Φ x₂)`. -/
def Dominates (x₁ x₂ : X) : Prop := c (Φ x₂) ≤ 0 ∧ f (Φ x₁) < f (Φ x₂)

lemma dominates_def (x₁ x₂ : X) :
    Dominates Φ f c x₁ x₂ = (c (Φ x₂) ≤ 0 ∧ f (Φ x₁) < f (Φ x₂)) := by rfl

end FeasibleAndGlobal

section FeasibleAndGlobalLemmas
variable {X : Type*} {m p : ℕ} {Φ : X → EuclideanSpace ℝ (Fin m)}
  {f : EuclideanSpace ℝ (Fin m) → ℝ} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}

@[simp, grind =] lemma mem_feasibleSet_iff {x : X} : x ∈ feasibleSet Φ c ↔ c (Φ x) ≤ 0 := by
  rw [feasibleSet_def]; rfl

@[grind =] lemma isGlobalSolution_iff {xStar : X} :
    IsGlobalSolution Φ f c xStar ↔
      xStar ∈ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (feasibleSet Φ c) xStar := by
  rw [isGlobalSolution_def]

@[grind =] lemma dominates_iff {x₁ x₂ : X} :
    Dominates Φ f c x₁ x₂ ↔ c (Φ x₂) ≤ 0 ∧ f (Φ x₁) < f (Φ x₂) := by
  rw [dominates_def]

lemma Dominates.mem_feasibleSet {x₁ x₂ : X} (h : Dominates Φ f c x₁ x₂) : x₂ ∈ feasibleSet Φ c :=
  mem_feasibleSet_iff.mpr (dominates_iff.mp h).1

lemma Dominates.lt {x₁ x₂ : X} (h : Dominates Φ f c x₁ x₂) : f (Φ x₁) < f (Φ x₂) :=
  (dominates_iff.mp h).2

/-- Dominance is irreflexive. -/
theorem Dominates.irrefl (x : X) : ¬ Dominates Φ f c x x := fun h ↦ lt_irrefl _ h.lt

/-- Dominance is transitive. -/
theorem Dominates.trans {x₁ x₂ x₃ : X}
    (h₁₂ : Dominates Φ f c x₁ x₂) (h₂₃ : Dominates Φ f c x₂ x₃) : Dominates Φ f c x₁ x₃ :=
  dominates_iff.mpr ⟨(dominates_iff.mp h₂₃).1, h₁₂.lt.trans h₂₃.lt⟩

/-- Dominance is asymmetric. -/
theorem Dominates.asymm {x₁ x₂ : X} (h : Dominates Φ f c x₁ x₂) : ¬ Dominates Φ f c x₂ x₁ :=
  fun h' ↦ Dominates.irrefl x₁ (h.trans h')

end FeasibleAndGlobalLemmas

section LocalAndRegular
variable {X : Type*} [TopologicalSpace X] {m p : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
  (f : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)

/-- `xStar` is a local solution to maximizing `f (Φ x)` subject to `c (Φ x) ≤ 0`. -/
def IsLocalSolution (xStar : X) : Prop :=
  xStar ∈ feasibleSet Φ c ∧ IsLocalMaxOn (f ∘ Φ) (feasibleSet Φ c) xStar

lemma isLocalSolution_def (xStar : X) :
    IsLocalSolution Φ f c xStar =
      (xStar ∈ feasibleSet Φ c ∧ IsLocalMaxOn (f ∘ Φ) (feasibleSet Φ c) xStar) := by rfl

/-- Standing regularity requirements for composite optimization through a neural network surrogate:
`Φ` is continuous, `f` is differentiable over `ℝ`, and `feasibleSet Φ c` is nonempty, ample, and
compact. -/
def IsRegularCompositeProblem : Prop :=
  Continuous Φ ∧ Differentiable ℝ f ∧ (feasibleSet Φ c).Nonempty ∧
    IsAmple (feasibleSet Φ c) ∧ IsCompact (feasibleSet Φ c)

lemma isRegularCompositeProblem_def :
    IsRegularCompositeProblem Φ f c =
      (Continuous Φ ∧ Differentiable ℝ f ∧ (feasibleSet Φ c).Nonempty ∧
        IsAmple (feasibleSet Φ c) ∧ IsCompact (feasibleSet Φ c)) := by rfl

end LocalAndRegular

section LocalAndRegularLemmas
variable {X : Type*} [TopologicalSpace X] {m p : ℕ} {Φ : X → EuclideanSpace ℝ (Fin m)}
  {f : EuclideanSpace ℝ (Fin m) → ℝ} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}

/-- If both `Φ` and `c` are continuous, then `feasibleSet Φ c` is closed. -/
theorem isClosed_feasibleSet (hΦ : Continuous Φ) (hc : Continuous c) : IsClosed (feasibleSet Φ c) :=
  feasibleSet_def Φ c ▸ isClosed_Iic.preimage (hc.comp hΦ)

@[grind =] lemma isLocalSolution_iff {xStar : X} :
    IsLocalSolution Φ f c xStar ↔
      xStar ∈ feasibleSet Φ c ∧ IsLocalMaxOn (f ∘ Φ) (feasibleSet Φ c) xStar := by
  rw [isLocalSolution_def]

/-- Every global solution of the composite optimization problem is also a local solution. -/
theorem IsGlobalSolution.isLocalSolution {xStar : X} (h : IsGlobalSolution Φ f c xStar) :
    IsLocalSolution Φ f c xStar := by
  rw [isGlobalSolution_iff] at h
  exact isLocalSolution_iff.mpr ⟨h.1, h.2.isLocalMaxOn⟩

@[grind =] lemma isRegularCompositeProblem_iff :
    IsRegularCompositeProblem Φ f c ↔
      Continuous Φ ∧ Differentiable ℝ f ∧ (feasibleSet Φ c).Nonempty ∧
        IsAmple (feasibleSet Φ c) ∧ IsCompact (feasibleSet Φ c) := by
  rw [isRegularCompositeProblem_def]

theorem IsRegularCompositeProblem.continuous_surrogate (h : IsRegularCompositeProblem Φ f c) :
    Continuous Φ := (isRegularCompositeProblem_iff.mp h).1

theorem IsRegularCompositeProblem.differentiable_goal (h : IsRegularCompositeProblem Φ f c) :
    Differentiable ℝ f := (isRegularCompositeProblem_iff.mp h).2.1

theorem IsRegularCompositeProblem.feasibleSet_nonempty (h : IsRegularCompositeProblem Φ f c) :
    (feasibleSet Φ c).Nonempty := (isRegularCompositeProblem_iff.mp h).2.2.1

theorem IsRegularCompositeProblem.isAmple_feasibleSet (h : IsRegularCompositeProblem Φ f c) :
    IsAmple (feasibleSet Φ c) := (isRegularCompositeProblem_iff.mp h).2.2.2.1

theorem IsRegularCompositeProblem.isCompact_feasibleSet (h : IsRegularCompositeProblem Φ f c) :
    IsCompact (feasibleSet Φ c) := (isRegularCompositeProblem_iff.mp h).2.2.2.2

/-- Continuity of the composite objective `f ∘ Φ` under `IsRegularCompositeProblem`. -/
theorem IsRegularCompositeProblem.continuous_composite (h : IsRegularCompositeProblem Φ f c) :
    Continuous (f ∘ Φ) := h.differentiable_goal.continuous.comp h.continuous_surrogate

/-- Closedness of `feasibleSet Φ c` in any Hausdorff space under `IsRegularCompositeProblem`. -/
theorem IsRegularCompositeProblem.isClosed_feasibleSet [T2Space X]
    (h : IsRegularCompositeProblem Φ f c) : IsClosed (feasibleSet Φ c) :=
  h.isCompact_feasibleSet.isClosed

/-- Weierstrass attainment: every regular composite problem admits a global solution. -/
theorem IsRegularCompositeProblem.exists_isGlobalSolution (h : IsRegularCompositeProblem Φ f c) :
    ∃ xStar, IsGlobalSolution Φ f c xStar := by
  obtain ⟨xStar, hxmem, hxmax⟩ :=
    h.isCompact_feasibleSet.exists_isMaxOn
      h.feasibleSet_nonempty h.continuous_composite.continuousOn
  exact ⟨xStar, isGlobalSolution_iff.mpr ⟨hxmem, hxmax⟩⟩

/-- Every regular composite problem admits a local solution. -/
theorem IsRegularCompositeProblem.exists_isLocalSolution (h : IsRegularCompositeProblem Φ f c) :
    ∃ xStar, IsLocalSolution Φ f c xStar := by
  obtain ⟨xStar, hx⟩ := h.exists_isGlobalSolution; exact ⟨xStar, hx.isLocalSolution⟩

end LocalAndRegularLemmas

/-! ### Ascent directions and standard activation maps -/

section AscentAndActivations

/-- `d` is an ascent direction emanating from `x` (`IsAscentDirection Φ f c x d`) if `x + d`
dominates `x`. -/
def IsAscentDirection {X : Type*} [Add X] {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (x d : X) : Prop := Dominates Φ f c x (x + d)

lemma isAscentDirection_def {X : Type*} [Add X] {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (x d : X) :
    IsAscentDirection Φ f c x d = Dominates Φ f c x (x + d) := by rfl

section AscentLemmas
variable {X : Type*} [Add X] {m p : ℕ} {Φ : X → EuclideanSpace ℝ (Fin m)}
  {f : EuclideanSpace ℝ (Fin m) → ℝ} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}

@[grind =] lemma isAscentDirection_iff {x d : X} :
    IsAscentDirection Φ f c x d ↔ c (Φ (x + d)) ≤ 0 ∧ f (Φ x) < f (Φ (x + d)) := by
  rw [isAscentDirection_def, dominates_iff]

lemma IsAscentDirection.mem_feasibleSet {x d : X} (h : IsAscentDirection Φ f c x d) :
    x + d ∈ feasibleSet Φ c := mem_feasibleSet_iff.mpr (isAscentDirection_iff.mp h).1

lemma IsAscentDirection.lt {x d : X} (h : IsAscentDirection Φ f c x d) :
    f (Φ x) < f (Φ (x + d)) := (isAscentDirection_iff.mp h).2

/-- At a global solution `xStar`, no ascent direction exists. -/
theorem not_exists_ascentDirection_of_isGlobalSolution {xStar : X}
    (h : IsGlobalSolution Φ f c xStar) : ¬ ∃ d : X, IsAscentDirection Φ f c xStar d := by
  rintro ⟨d, hd⟩; exact not_le_of_gt hd.lt ((isGlobalSolution_iff.mp h).2 hd.mem_feasibleSet)

end AscentLemmas

/-- The zero displacement is never an ascent direction. -/
theorem not_isAscentDirection_zero {X : Type*} [AddZeroClass X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ} (x : X) : ¬ IsAscentDirection Φ f c x 0 := by
  rw [isAscentDirection_def, add_zero]; exact Dominates.irrefl x

/-- Characterization of global optimality in an additive group by feasibility and absence of any
ascent direction. -/
theorem isGlobalSolution_iff_mem_and_not_exists_ascentDirection {X : Type*} [AddGroup X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ} {xStar : X} :
    IsGlobalSolution Φ f c xStar ↔
      xStar ∈ feasibleSet Φ c ∧ ¬ ∃ d : X, IsAscentDirection Φ f c xStar d := by
  refine ⟨fun h ↦ ⟨(isGlobalSolution_iff.mp h).1, not_exists_ascentDirection_of_isGlobalSolution h⟩,
    ?_⟩
  rintro ⟨hmem, hno⟩
  refine isGlobalSolution_iff.mpr ⟨hmem, fun x hx ↦ le_of_not_gt fun hlt ↦ hno ⟨-xStar + x, ?_⟩⟩
  rw [isAscentDirection_iff, add_neg_cancel_left]; exact ⟨mem_feasibleSet_iff.mp hx, hlt⟩

/-- At a local solution `xStar` in a seminormed additive commutative group, there is an open ball
around `0` containing no ascent direction emanating from `xStar`. -/
theorem exists_ball_not_isAscentDirection_of_isLocalSolution
    {X : Type*} [SeminormedAddCommGroup X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ} {xStar : X} (h : IsLocalSolution Φ f c xStar) :
    ∃ r > 0, ∀ d ∈ Metric.ball (0 : X) r, ¬ IsAscentDirection Φ f c xStar d := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp (isLocalSolution_iff.mp h).2)
  refine ⟨r, hr, fun d hd hasc ↦ ?_⟩
  have hdist : xStar + d ∈ Metric.ball xStar r := by
    simpa [Metric.mem_ball, dist_self_add_left] using hd
  exact not_le_of_gt hasc.lt (hball (xStar + d) hdist hasc.mem_feasibleSet)

/-- Componentwise rectified linear unit map `v ↦ (max (v i) 0)_i` on `Fin a → ℝ`. -/
def reluVec {a : ℕ} (v : Fin a → ℝ) : Fin a → ℝ := fun i ↦ max (v i) 0

lemma reluVec_def {a : ℕ} (v : Fin a → ℝ) : reluVec v = fun i ↦ max (v i) 0 := by rfl

@[simp, grind =] lemma reluVec_apply {a : ℕ} (v : Fin a → ℝ) (i : Fin a) :
    reluVec v i = max (v i) 0 := by rfl

@[simp] lemma reluVec_zero {a : ℕ} : reluVec (0 : Fin a → ℝ) = 0 := by ext i; simp

theorem reluVec_nonneg {a : ℕ} (v : Fin a → ℝ) (i : Fin a) : 0 ≤ reluVec v i := le_max_right _ 0

theorem le_reluVec {a : ℕ} (v : Fin a → ℝ) (i : Fin a) : v i ≤ reluVec v i := le_max_left _ 0

@[simp, grind =] theorem reluVec_le_zero_iff {a : ℕ} {v : Fin a → ℝ} : reluVec v ≤ 0 ↔ v ≤ 0 :=
  ⟨fun h i ↦ (le_reluVec v i).trans (h i), fun h i ↦ max_le (h i) le_rfl⟩

/-- `reluVec` is continuous on `Fin a → ℝ`. -/
theorem continuous_reluVec {a : ℕ} : Continuous (reluVec (a := a)) :=
  continuous_pi fun i ↦ (continuous_apply i).max continuous_const

/-- Softmax vector map `Finset.univ.softmax v` on `Fin a → ℝ`. -/
noncomputable def softmaxVec {a : ℕ} (v : Fin a → ℝ) : Fin a → ℝ := Finset.univ.softmax v

lemma softmaxVec_def {a : ℕ} (v : Fin a → ℝ) : softmaxVec v = Finset.univ.softmax v := by rfl

@[simp, grind =] lemma softmaxVec_apply {a : ℕ} (v : Fin a → ℝ) (i : Fin a) :
    softmaxVec v i = Finset.univ.softmax v i := by rfl

theorem softmaxVec_nonneg {a : ℕ} (v : Fin a → ℝ) (i : Fin a) : 0 ≤ softmaxVec v i :=
  Finset.univ.softmax_nonneg v i

theorem softmaxVec_le_one {a : ℕ} (v : Fin a → ℝ) (i : Fin a) : softmaxVec v i ≤ 1 :=
  Finset.univ.softmax_le_one v (Finset.mem_univ i)

theorem softmaxVec_mem_Icc {a : ℕ} (v : Fin a → ℝ) (i : Fin a) : softmaxVec v i ∈ Set.Icc 0 1 :=
  ⟨softmaxVec_nonneg v i, softmaxVec_le_one v i⟩

theorem softmaxVec_pos {a : ℕ} [NeZero a] (v : Fin a → ℝ) (i : Fin a) : 0 < softmaxVec v i :=
  Finset.softmax_pos Finset.univ_nonempty v i

@[grind =] theorem sum_softmaxVec {a : ℕ} [NeZero a] (v : Fin a → ℝ) :
    ∑ i : Fin a, softmaxVec v i = 1 := Finset.sum_softmax Finset.univ_nonempty v

/-- `softmaxVec` is continuous on `Fin a → ℝ` when `a ≠ 0`. -/
theorem continuous_softmaxVec {a : ℕ} [NeZero a] : Continuous (softmaxVec (a := a)) := by
  refine continuous_pi fun i ↦ ?_
  simp only [softmaxVec_apply, Finset.softmax_apply]
  exact (Real.continuous_exp.comp (continuous_apply i)).div
    (continuous_finsetSum _ fun j _ ↦ Real.continuous_exp.comp (continuous_apply j))
    fun v ↦ (Finset.sum_exp_pos Finset.univ_nonempty v).ne'

end AscentAndActivations

end Papers.arxiv_2510_01461
