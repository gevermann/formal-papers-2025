module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Expansiveness for
   flows on noncompact spaces", arXiv:2510.13224, https://arxiv.org/abs/2510.13224. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Topology.Compactness.Compact

/-!
# Definitions for Topological Expansiveness of Flows on Noncompact Spaces

Core definitions and basic API for topological expansivity, rescaling expansivity,
dynamical isolation at infinity, periodic orbit counting, and the noncompact entropy-like
invariant `e*(ϕ)` for continuous-time flows `Flow ℝ X` on metric spaces.

## Main declarations

- `Papers.arxiv_2510_13224.PosContMap`: positive continuous functions `C^+(X)`.
- `Papers.arxiv_2510_13224.StronglyLt`: the strong domination relation `γ ≪ ρ` on `C^+(X)`.
- `Papers.arxiv_2510_13224.singSet`, `Papers.arxiv_2510_13224.RescalingModulus`:
  singularities `Sing(ϕ)` and rescaling gauge functions `C_ϕ(X)`.
- `Papers.arxiv_2510_13224.orbitSegment`, `Papers.arxiv_2510_13224.IsConjugateFlows`,
  `Papers.arxiv_2510_13224.IsExpansiveFlow`, `Papers.arxiv_2510_13224.IsRescalingExpansiveFlow`,
  `Papers.arxiv_2510_13224.IsTopologicalExpansiveFlow`: orbit segments, topological conjugacy,
  and the three notions of expansivity for flows.
- `Papers.arxiv_2510_13224.IsUniformlyDiscreteMetric`,
  `Papers.arxiv_2510_13224.IsDynamicallyIsolatedAtInfinity`: uniform discreteness and dynamical
  isolation at infinity.
- `Papers.arxiv_2510_13224.IsPeriodicPoint`, `Papers.arxiv_2510_13224.minimalPeriod`,
  `Papers.arxiv_2510_13224.IsPeriodicOrbit`, `Papers.arxiv_2510_13224.periodicOrbitCount`,
  `Papers.arxiv_2510_13224.periodicOrbitWindowCount`,
  `Papers.arxiv_2510_13224.periodicOrbitGrowthRate`: periodic orbits and exponential growth rate.
- `Papers.arxiv_2510_13224.IsVarSeparated`, `Papers.arxiv_2510_13224.IsVarSpanning`,
  `Papers.arxiv_2510_13224.varSepMaxcard`, `Papers.arxiv_2510_13224.varSpanMincard`,
  `Papers.arxiv_2510_13224.varMinScale`, `Papers.arxiv_2510_13224.starEntropyCompact`,
  `Papers.arxiv_2510_13224.starEntropy`, `Papers.arxiv_2510_13224.flowTopEntropy`:
  variable-scale separated/spanning cardinalities, minimal scale `β(t, δ, K)`, `e*(ϕ)`, and `e(ϕ)`.

## Source correspondence

Corresponds to Section 1 of `expansiveness_flows_noncompact_spaces_arXiv1.tex` (`arXiv:2510.13224`):
- Unnumbered definitions in Section 1 (`C_\phi(X)`, `C^+(X)`, expansivity, rescaling expansivity,
  topological conjugacy, uniform discreteness, periodic orbits, `S(t, \delta, K)`,
  `R(t, \delta, K)`, `\beta(t, \delta, K)`, `e^*(\phi)`, dynamical isolation at infinity)
  and Definition 1.2.
-/

@[expose] public section

namespace Papers.arxiv_2510_13224

open Set Filter Topology ENNReal EReal

/-! ### Positive continuous functions and strong domination -/

section PosContMap

/-- The type `C^+(X)` of strictly positive continuous real-valued functions on `X`. -/
abbrev PosContMap (X : Type*) [TopologicalSpace X] : Type _ :=
  {δ : C(X, ℝ) // ∀ x : X, 0 < δ x}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Constant positive continuous function `x ↦ c` for `0 < c`. -/
def posContConst (c : ℝ) (hc : 0 < c) : PosContMap X :=
  ⟨ContinuousMap.const X c, fun _ ↦ hc⟩

/-- Evaluation of `posContConst`. -/
@[simp, grind =]
lemma posContConst_apply (c : ℝ) (hc : 0 < c) (x : X) :
    (posContConst c hc : PosContMap X).1 x = c := rfl

/-- Pointwise minimum of two positive continuous functions. -/
def posContMin (δ₁ δ₂ : PosContMap X) : PosContMap X :=
  ⟨⟨fun x ↦ min (δ₁.1 x) (δ₂.1 x), δ₁.1.continuous.min δ₂.1.continuous⟩,
    fun x ↦ lt_min (δ₁.2 x) (δ₂.2 x)⟩

/-- Evaluation of `posContMin`. -/
@[simp, grind =]
lemma posContMin_apply (δ₁ δ₂ : PosContMap X) (x : X) :
    (posContMin δ₁ δ₂).1 x = min (δ₁.1 x) (δ₂.1 x) := rfl

/-- Positive scalar multiple `x ↦ c * δ x` of a positive continuous function. -/
def posContScale (c : ℝ) (hc : 0 < c) (δ : PosContMap X) : PosContMap X :=
  ⟨⟨fun x ↦ c * δ.1 x, continuous_const.mul δ.1.continuous⟩, fun x ↦ mul_pos hc (δ.2 x)⟩

/-- Evaluation of `posContScale`. -/
@[simp, grind =]
lemma posContScale_apply (c : ℝ) (hc : 0 < c) (δ : PosContMap X) (x : X) :
    (posContScale c hc δ).1 x = c * δ.1 x := rfl

/-- Pullback of a positive continuous function along a continuous map `f : C(Y, X)`. -/
def posContComp (δ : PosContMap X) (f : C(Y, X)) : PosContMap Y :=
  ⟨δ.1.comp f, fun y ↦ δ.2 (f y)⟩

/-- Evaluation of `posContComp`. -/
@[simp, grind =]
lemma posContComp_apply (δ : PosContMap X) (f : C(Y, X)) (y : Y) :
    (posContComp δ f).1 y = δ.1 (f y) := rfl

/-- Restriction of a positive continuous function to a subset `A : Set X`. -/
def posContRestrict (δ : PosContMap X) (A : Set X) : PosContMap A :=
  ⟨δ.1.comp ⟨Subtype.val, continuous_subtype_val⟩, fun a ↦ δ.2 a.1⟩

/-- Evaluation of `posContRestrict`. -/
@[simp, grind =]
lemma posContRestrict_apply (δ : PosContMap X) (A : Set X) (a : A) :
    (posContRestrict δ A).1 a = δ.1 a.1 := rfl

end PosContMap

section StronglyLt

variable {X : Type*} [PseudoMetricSpace X]

/-- Strong domination `γ ≪ ρ` between positive continuous functions:
`dist x y < γ x → γ x < ρ y`. -/
def StronglyLt (γ ρ : PosContMap X) : Prop :=
  ∀ x y : X, dist x y < γ.1 x → γ.1 x < ρ.1 y

/-- Definitional unfolding of `StronglyLt`. -/
lemma stronglyLt_def (γ ρ : PosContMap X) :
    StronglyLt γ ρ = (∀ x y : X, dist x y < γ.1 x → γ.1 x < ρ.1 y) := rfl

/-- Characterization of `StronglyLt`. -/
@[simp, grind =]
lemma stronglyLt_iff {γ ρ : PosContMap X} :
    StronglyLt γ ρ ↔ ∀ x y : X, dist x y < γ.1 x → γ.1 x < ρ.1 y := Iff.rfl

/-- Strong domination `γ ≪ ρ` implies strict pointwise inequality `γ x < ρ x`. -/
lemma StronglyLt.lt {γ ρ : PosContMap X} (h : StronglyLt γ ρ) (x : X) :
    γ.1 x < ρ.1 x :=
  h x x (by simpa using γ.2 x)

/-- Strong domination `γ ≪ ρ` implies pointwise inequality `γ x ≤ ρ x`. -/
lemma StronglyLt.le {γ ρ : PosContMap X} (h : StronglyLt γ ρ) (x : X) :
    γ.1 x ≤ ρ.1 x :=
  (h.lt x).le

end StronglyLt

/-! ### Singularities, orbit segments, conjugacy, and expansivity -/

section FlowExpansivity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The set `Sing(ϕ)` of singularities (fixed points for all times) of a flow `ϕ`. -/
def singSet (ϕ : Flow ℝ X) : Set X :=
  {x : X | ∀ t : ℝ, ϕ t x = x}

/-- Definitional unfolding of `singSet`. -/
lemma singSet_def (ϕ : Flow ℝ X) : singSet ϕ = {x : X | ∀ t : ℝ, ϕ t x = x} := rfl

/-- Membership characterization for `singSet`. -/
@[simp, grind =]
lemma mem_singSet_iff {ϕ : Flow ℝ X} {x : X} : x ∈ singSet ϕ ↔ ∀ t : ℝ, ϕ t x = x := Iff.rfl

/-- The singularity set `Sing(ϕ)` is invariant under `ϕ`. -/
lemma isInvariant_singSet (ϕ : Flow ℝ X) : IsInvariant (fun t x ↦ ϕ t x) (singSet ϕ) := by
  intro t x hx s
  change ϕ s (ϕ t x) = ϕ t x
  rw [← ϕ.map_add, hx (s + t), hx t]

/-- The complement of `Sing(ϕ)` (regular points) is invariant under `ϕ`. -/
lemma isInvariant_compl_singSet (ϕ : Flow ℝ X) : IsInvariant (fun t x ↦ ϕ t x) (singSet ϕ)ᶜ := by
  intro t x hx hmem
  apply hx
  intro s
  have h0 := hmem (-t)
  change ϕ (-t) (ϕ t x) = ϕ t x at h0
  rw [← ϕ.map_add, show -t + t = 0 by ring, ϕ.map_zero_apply] at h0
  have h1 := hmem (s - t)
  change ϕ (s - t) (ϕ t x) = ϕ t x at h1
  rw [← ϕ.map_add, show s - t + t = s by ring] at h1
  exact h1.trans h0.symm

/-- The singularity set `Sing(ϕ)` is closed in any Hausdorff space. -/
lemma isClosed_singSet [T2Space X] (ϕ : Flow ℝ X) : IsClosed (singSet ϕ) := by
  have heq : singSet ϕ = ⋂ t : ℝ, {x : X | ϕ t x = x} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_eq (ϕ.continuous_toFun t) continuous_id

/-- The class `C_ϕ(X)` of nonnegative continuous functions vanishing precisely on `Sing(ϕ)`. -/
abbrev RescalingModulus (ϕ : Flow ℝ X) : Type _ :=
  {δ : C(X, ℝ) // (∀ x : X, 0 ≤ δ x) ∧ ∀ x : X, δ x = 0 ↔ x ∈ singSet ϕ}

/-- The symmetric orbit segment `ϕ_{[-ε, ε]}(x)` of time radius `ε` centered at `x`. -/
def orbitSegment (ϕ : Flow ℝ X) (x : X) (ε : ℝ) : Set X :=
  {y : X | ∃ t ∈ Set.Icc (-ε) ε, ϕ t x = y}

/-- Definitional unfolding of `orbitSegment`. -/
lemma orbitSegment_def (ϕ : Flow ℝ X) (x : X) (ε : ℝ) :
    orbitSegment ϕ x ε = {y : X | ∃ t ∈ Set.Icc (-ε) ε, ϕ t x = y} := rfl

/-- Membership characterization for `orbitSegment`. -/
@[simp, grind =]
lemma mem_orbitSegment_iff {ϕ : Flow ℝ X} {x y : X} {ε : ℝ} :
    y ∈ orbitSegment ϕ x ε ↔ ∃ t ∈ Set.Icc (-ε) ε, ϕ t x = y := Iff.rfl

/-- Two flows `ϕ` on `X` and `φ` on `Y` are topologically conjugate if there is a homeomorphism
`h : Y ≃ₜ X` satisfying `ϕ t (h y) = h (φ t y)` for all `t : ℝ` and `y : Y`. -/
def IsConjugateFlows (ϕ : Flow ℝ X) (φ : Flow ℝ Y) : Prop :=
  ∃ h : Y ≃ₜ X, ∀ (t : ℝ) (y : Y), ϕ t (h y) = h (φ t y)

/-- Definitional unfolding of `IsConjugateFlows`. -/
lemma isConjugateFlows_def (ϕ : Flow ℝ X) (φ : Flow ℝ Y) :
    IsConjugateFlows ϕ φ = ∃ h : Y ≃ₜ X, ∀ (t : ℝ) (y : Y), ϕ t (h y) = h (φ t y) := rfl

/-- Characterization of `IsConjugateFlows`. -/
@[simp, grind =]
lemma isConjugateFlows_iff {ϕ : Flow ℝ X} {φ : Flow ℝ Y} :
    IsConjugateFlows ϕ φ ↔ ∃ h : Y ≃ₜ X, ∀ (t : ℝ) (y : Y), ϕ t (h y) = h (φ t y) := Iff.rfl

/-- Symmetry of topological conjugacy of flows. -/
lemma IsConjugateFlows.symm {ϕ : Flow ℝ X} {φ : Flow ℝ Y} (h : IsConjugateFlows ϕ φ) :
    IsConjugateFlows φ ϕ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun t x ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, ← he, e.apply_symm_apply]

end FlowExpansivity

section MetricExpansivity

variable {X : Type*} [PseudoMetricSpace X]

/-- Bowen-Walters expansivity of a flow `ϕ` on a metric space `X`. -/
def IsExpansiveFlow (ϕ : Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
      (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) < δ) → y ∈ orbitSegment ϕ x ε

/-- Definitional unfolding of `IsExpansiveFlow`. -/
lemma isExpansiveFlow_def (ϕ : Flow ℝ X) :
    IsExpansiveFlow ϕ = (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
        (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) < δ) → y ∈ orbitSegment ϕ x ε) := rfl

/-- Characterization of `IsExpansiveFlow`. -/
@[simp, grind =]
lemma isExpansiveFlow_iff {ϕ : Flow ℝ X} :
    IsExpansiveFlow ϕ ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
        (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) < δ) → y ∈ orbitSegment ϕ x ε := Iff.rfl

/-- Rescaling expansivity of a flow `ϕ` (Jung-Nguyen-Yang). -/
def IsRescalingExpansiveFlow (ϕ : Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : RescalingModulus ϕ,
    ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
      (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) ≤ δ.1 (ϕ t x)) → y ∈ orbitSegment ϕ x ε

/-- Definitional unfolding of `IsRescalingExpansiveFlow`. -/
lemma isRescalingExpansiveFlow_def (ϕ : Flow ℝ X) :
    IsRescalingExpansiveFlow ϕ = (∀ ε : ℝ, 0 < ε → ∃ δ : RescalingModulus ϕ,
      ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
        (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) ≤ δ.1 (ϕ t x)) → y ∈ orbitSegment ϕ x ε) := rfl

/-- Characterization of `IsRescalingExpansiveFlow`. -/
@[simp, grind =]
lemma isRescalingExpansiveFlow_iff {ϕ : Flow ℝ X} :
    IsRescalingExpansiveFlow ϕ ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : RescalingModulus ϕ,
      ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
        (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) ≤ δ.1 (ϕ t x)) → y ∈ orbitSegment ϕ x ε := Iff.rfl

/-- Topological expansivity of a flow `ϕ` on a metric space `X` (Definition 1.2). -/
def IsTopologicalExpansiveFlow (ϕ : Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : PosContMap X,
    ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
      (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) < δ.1 (ϕ t x)) → y ∈ orbitSegment ϕ x ε

/-- Definitional unfolding of `IsTopologicalExpansiveFlow`. -/
lemma isTopologicalExpansiveFlow_def (ϕ : Flow ℝ X) :
    IsTopologicalExpansiveFlow ϕ = (∀ ε : ℝ, 0 < ε → ∃ δ : PosContMap X,
      ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
        (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) < δ.1 (ϕ t x)) → y ∈ orbitSegment ϕ x ε) := rfl

/-- Characterization of `IsTopologicalExpansiveFlow`. -/
@[simp, grind =]
lemma isTopologicalExpansiveFlow_iff {ϕ : Flow ℝ X} :
    IsTopologicalExpansiveFlow ϕ ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : PosContMap X,
      ∀ (x y : X) (α : ℝ → ℝ), Continuous α → α 0 = 0 →
        (∀ t : ℝ, dist (ϕ t x) (ϕ (α t) y) < δ.1 (ϕ t x)) → y ∈ orbitSegment ϕ x ε := Iff.rfl

/-- Every Bowen-Walters expansive flow is topological expansive. -/
theorem IsExpansiveFlow.isTopologicalExpansiveFlow {ϕ : Flow ℝ X} (h : IsExpansiveFlow ϕ) :
    IsTopologicalExpansiveFlow ϕ := by
  intro ε hε
  obtain ⟨δ, hδ, hprop⟩ := h ε hε
  exact ⟨posContConst δ hδ, fun x y α hα h0 hdist ↦ hprop x y α hα h0 hdist⟩

/-- Topological expansivity is hereditary under restriction to any invariant subset. -/
theorem IsTopologicalExpansiveFlow.restrict {ϕ : Flow ℝ X} (h : IsTopologicalExpansiveFlow ϕ)
    {A : Set X} (hA : IsInvariant (fun t x ↦ ϕ t x) A) :
    IsTopologicalExpansiveFlow (ϕ.restrict hA) := by
  intro ε hε
  obtain ⟨δ, hδ⟩ := h ε hε
  refine ⟨posContRestrict δ A, fun x y α hα h0 hdist ↦ ?_⟩
  obtain ⟨t, ht, htx⟩ := hδ x.1 y.1 α hα h0 fun t ↦ hdist t
  exact ⟨t, ht, Subtype.ext htx⟩

end MetricExpansivity

/-! ### Uniform discreteness and dynamical isolation at infinity -/

section Isolation

variable {X : Type*}

/-- A metric space `X` is uniformly discrete if there is a uniform radius `ρ > 0` such that
every open ball `Metric.ball x ρ` is `{x}`. -/
def IsUniformlyDiscreteMetric (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : X, Metric.ball x ρ = {x}

/-- Definitional unfolding of `IsUniformlyDiscreteMetric`. -/
lemma isUniformlyDiscreteMetric_def (X : Type*) [PseudoMetricSpace X] :
    IsUniformlyDiscreteMetric X = ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : X, Metric.ball x ρ = {x} := rfl

/-- Characterization of `IsUniformlyDiscreteMetric`. -/
@[simp, grind =]
lemma isUniformlyDiscreteMetric_iff {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyDiscreteMetric X ↔ ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : X, Metric.ball x ρ = {x} := Iff.rfl

/-- A flow `ϕ` on `X` is dynamically isolated at infinity if there is a compact subset `K ⊆ X`
such that `⋂ t : ℝ, ϕ t '' Kᶜ ⊆ Sing(ϕ)`. -/
def IsDynamicallyIsolatedAtInfinity [TopologicalSpace X] (ϕ : Flow ℝ X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ (⋂ t : ℝ, (ϕ t '' Kᶜ)) ⊆ singSet ϕ

/-- Definitional unfolding of `IsDynamicallyIsolatedAtInfinity`. -/
lemma isDynamicallyIsolatedAtInfinity_def [TopologicalSpace X] (ϕ : Flow ℝ X) :
    IsDynamicallyIsolatedAtInfinity ϕ =
      ∃ K : Set X, IsCompact K ∧ (⋂ t : ℝ, (ϕ t '' Kᶜ)) ⊆ singSet ϕ := rfl

/-- Characterization of `IsDynamicallyIsolatedAtInfinity`. -/
@[simp, grind =]
lemma isDynamicallyIsolatedAtInfinity_iff [TopologicalSpace X] {ϕ : Flow ℝ X} :
    IsDynamicallyIsolatedAtInfinity ϕ ↔
      ∃ K : Set X, IsCompact K ∧ (⋂ t : ℝ, (ϕ t '' Kᶜ)) ⊆ singSet ϕ := Iff.rfl

/-- Dynamical isolation at infinity holds if and only if some compact set `K` intersects every
regular (nonsingular) orbit of `ϕ`. -/
theorem isDynamicallyIsolatedAtInfinity_iff_intersects_regular [TopologicalSpace X]
    {ϕ : Flow ℝ X} :
    IsDynamicallyIsolatedAtInfinity ϕ ↔
      ∃ K : Set X, IsCompact K ∧ ∀ x : X, x ∉ singSet ϕ → (ϕ.orbit x ∩ K).Nonempty := by
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hK x hx
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hx
    apply hK
    rw [Set.mem_iInter]
    intro t
    refine ⟨ϕ (-t) x, ?_, by rw [← ϕ.map_add, add_neg_cancel, ϕ.map_zero_apply]⟩
    intro hmemK
    have : ϕ (-t) x ∈ ϕ.orbit x ∩ K := ⟨ϕ.mem_orbit x (-t), hmemK⟩
    rw [hempty] at this
    exact this
  · intro hK x hx
    by_contra hreg
    obtain ⟨y, hy_orb, hyK⟩ := hK x hreg
    obtain ⟨t, rfl⟩ := ϕ.mem_orbit_iff.mp hy_orb
    rw [Set.mem_iInter] at hx
    obtain ⟨z, hz_compl, hz_eq⟩ := hx (-t)
    apply hz_compl
    have : z = ϕ t x := by
      have h1 := congrArg (ϕ t) hz_eq
      rw [← ϕ.map_add, add_neg_cancel, ϕ.map_zero_apply] at h1
      exact h1
    rwa [this]

/-- Every flow on a compact topological space is dynamically isolated at infinity. -/
theorem isDynamicallyIsolatedAtInfinity_of_compactSpace [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) : IsDynamicallyIsolatedAtInfinity ϕ :=
  ⟨Set.univ, isCompact_univ, fun _ hx ↦ by simp at hx⟩

end Isolation

/-! ### Periodic orbits and periodic orbit growth rate -/

section PeriodicOrbits

variable {X : Type*} [TopologicalSpace X]

/-- A point `x` is periodic for `ϕ` if there exists a minimal positive period `t > 0` with
`ϕ t x = x`. -/
def IsPeriodicPoint (ϕ : Flow ℝ X) (x : X) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ϕ t x = x ∧ ∀ s : ℝ, 0 < s → s < t → ϕ s x ≠ x

/-- The minimal positive period of a periodic point `x`. -/
noncomputable def minimalPeriod (ϕ : Flow ℝ X) (x : X) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ϕ t x = x}

/-- Characterization of `minimalPeriod` when `t` is the minimal positive period of `x`. -/
lemma minimalPeriod_eq_of_isLeast {ϕ : Flow ℝ X} {x : X} {t : ℝ} (ht0 : 0 < t)
    (ht : ϕ t x = x) (hmin : ∀ s : ℝ, 0 < s → s < t → ϕ s x ≠ x) :
    minimalPeriod ϕ x = t := by
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht0, ht⟩
  · refine le_csInf ⟨t, ht0, ht⟩ fun s hs ↦ ?_
    by_contra! hlt
    exact hmin s hs.1 hlt hs.2

/-- A periodic point has strictly positive minimal period. -/
lemma IsPeriodicPoint.minimalPeriod_pos {ϕ : Flow ℝ X} {x : X} (hx : IsPeriodicPoint ϕ x) :
    0 < minimalPeriod ϕ x := by
  obtain ⟨t, ht0, ht, hmin⟩ := hx
  rw [minimalPeriod_eq_of_isLeast ht0 ht hmin]
  exact ht0

/-- `ϕ (minimalPeriod ϕ x) x = x` for every periodic point `x`. -/
lemma IsPeriodicPoint.apply_minimalPeriod {ϕ : Flow ℝ X} {x : X} (hx : IsPeriodicPoint ϕ x) :
    ϕ (minimalPeriod ϕ x) x = x := by
  obtain ⟨t, ht0, ht, hmin⟩ := hx
  rw [minimalPeriod_eq_of_isLeast ht0 ht hmin]
  exact ht

/-- Every periodic point is regular (not a singularity). -/
lemma IsPeriodicPoint.not_mem_singSet {ϕ : Flow ℝ X} {x : X} (hx : IsPeriodicPoint ϕ x) :
    x ∉ singSet ϕ := by
  obtain ⟨t, ht0, _, hmin⟩ := hx
  intro hsing
  exact hmin (t / 2) (half_pos ht0) (half_lt_self ht0) (hsing (t / 2))

/-- Every point on the orbit of a periodic point is periodic with the same minimal period. -/
lemma IsPeriodicPoint.orbit_periodic {ϕ : Flow ℝ X} {x : X} (hx : IsPeriodicPoint ϕ x) (r : ℝ) :
    IsPeriodicPoint ϕ (ϕ r x) ∧ minimalPeriod ϕ (ϕ r x) = minimalPeriod ϕ x := by
  obtain ⟨t, ht0, ht, hmin⟩ := hx
  have h1 : ϕ t (ϕ r x) = ϕ r x := by
    rw [← ϕ.map_add, add_comm, ϕ.map_add, ht]
  have h2 : ∀ s : ℝ, 0 < s → s < t → ϕ s (ϕ r x) ≠ ϕ r x := by
    intro s hs0 hst heq
    apply hmin s hs0 hst
    have h3 := congrArg (ϕ (-r)) heq
    rw [← ϕ.map_add] at h3
    rw [← ϕ.map_add] at h3
    rw [← ϕ.map_add] at h3
    rw [show -r + s + r = s by ring, show -r + r = 0 by ring, ϕ.map_zero_apply] at h3
    exact h3
  refine ⟨⟨t, ht0, h1, h2⟩, ?_⟩
  rw [minimalPeriod_eq_of_isLeast ht0 h1 h2, minimalPeriod_eq_of_isLeast ht0 ht hmin]

/-- A subset `O : Set X` is a periodic orbit of `ϕ` if `O = ϕ.orbit x` for some periodic
point `x`. -/
def IsPeriodicOrbit (ϕ : Flow ℝ X) (O : Set X) : Prop :=
  ∃ x : X, IsPeriodicPoint ϕ x ∧ ϕ.orbit x = O

/-- A periodic orbit whose common minimal period lies in `I : Set ℝ`. -/
def IsPeriodicOrbitWithPeriodIn (ϕ : Flow ℝ X) (I : Set ℝ) (O : Set X) : Prop :=
  ∃ x : X, IsPeriodicPoint ϕ x ∧ ϕ.orbit x = O ∧ minimalPeriod ϕ x ∈ I

/-- Number (in `ℕ∞`) of periodic orbits of `ϕ` with minimal period in `I : Set ℝ`. -/
noncomputable def periodicOrbitCardIn (ϕ : Flow ℝ X) (I : Set ℝ) : ℕ∞ :=
  ⨆ (S : Finset (Set X)) (_ : ∀ O ∈ S, IsPeriodicOrbitWithPeriodIn ϕ I O), (S.card : ℕ∞)

/-- Definitional unfolding of `periodicOrbitCardIn`. -/
lemma periodicOrbitCardIn_def (ϕ : Flow ℝ X) (I : Set ℝ) :
    periodicOrbitCardIn ϕ I =
      ⨆ (S : Finset (Set X)) (_ : ∀ O ∈ S, IsPeriodicOrbitWithPeriodIn ϕ I O), (S.card : ℕ∞) :=
  rfl

/-- The counting function `v(t)` of periodic orbits of `ϕ` with period in `(0, t]`. -/
noncomputable def periodicOrbitCount (ϕ : Flow ℝ X) (t : ℝ) : ℕ∞ :=
  periodicOrbitCardIn ϕ (Set.Ioc 0 t)

/-- Definitional unfolding of `periodicOrbitCount`. -/
lemma periodicOrbitCount_def (ϕ : Flow ℝ X) (t : ℝ) :
    periodicOrbitCount ϕ t = periodicOrbitCardIn ϕ (Set.Ioc 0 t) := rfl

/-- The window counting function `v_ρ(t)` of periodic orbits of `ϕ` with period in
`[t - ρ, t + ρ]`. -/
noncomputable def periodicOrbitWindowCount (ϕ : Flow ℝ X) (t ρ : ℝ) : ℕ∞ :=
  periodicOrbitCardIn ϕ (Set.Icc (t - ρ) (t + ρ))

/-- Definitional unfolding of `periodicOrbitWindowCount`. -/
lemma periodicOrbitWindowCount_def (ϕ : Flow ℝ X) (t ρ : ℝ) :
    periodicOrbitWindowCount ϕ t ρ = periodicOrbitCardIn ϕ (Set.Icc (t - ρ) (t + ρ)) := rfl

/-- Exponential growth rate `limsup_{t → ∞} (1/t) log v(t)` of periodic orbits of `ϕ`. -/
noncomputable def periodicOrbitGrowthRate (ϕ : Flow ℝ X) : EReal :=
  Filter.limsup
    (fun t : ℝ ↦ (ENNReal.log (periodicOrbitCount ϕ t : ℝ≥0∞)) / (t : EReal)) Filter.atTop

/-- Definitional unfolding of `periodicOrbitGrowthRate`. -/
lemma periodicOrbitGrowthRate_def (ϕ : Flow ℝ X) :
    periodicOrbitGrowthRate ϕ =
      Filter.limsup
        (fun t : ℝ ↦ (ENNReal.log (periodicOrbitCount ϕ t : ℝ≥0∞)) / (t : EReal)) Filter.atTop :=
  rfl

end PeriodicOrbits

/-! ### Variable-scale separating/spanning cardinalities and entropy-like invariant `e*(ϕ)` -/

section StarEntropy

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `E ⊆ K` is `(t, δ, K)`-separating for `ϕ` if for all distinct `x, y ∈ E`, there is
`s ∈ [0, t]` with `dist (ϕ s x) (ϕ s y) ≥ δ (ϕ s x)`. -/
def IsVarSeparated (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K E : Set X) : Prop :=
  E ⊆ K ∧ E.Pairwise fun x y ↦ ∃ s ∈ Set.Icc (0 : ℝ) t, δ.1 (ϕ s x) ≤ dist (ϕ s x) (ϕ s y)

/-- Definitional unfolding of `IsVarSeparated`. -/
lemma isVarSeparated_def (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K E : Set X) :
    IsVarSeparated ϕ t δ K E =
      (E ⊆ K ∧ E.Pairwise fun x y ↦ ∃ s ∈ Set.Icc (0 : ℝ) t, δ.1 (ϕ s x) ≤ dist (ϕ s x) (ϕ s y)) :=
  rfl

/-- Characterization of `IsVarSeparated`. -/
@[simp, grind =]
lemma isVarSeparated_iff {ϕ : Flow ℝ X} {t : ℝ} {δ : PosContMap X} {K E : Set X} :
    IsVarSeparated ϕ t δ K E ↔
      E ⊆ K ∧ E.Pairwise fun x y ↦ ∃ s ∈ Set.Icc (0 : ℝ) t, δ.1 (ϕ s x) ≤ dist (ϕ s x) (ϕ s y) :=
  Iff.rfl

/-- A subset `F ⊆ X` is `(t, δ, K)`-spanning for `ϕ` if for every `y ∈ K` there exists `x ∈ F`
such that `dist (ϕ s x) (ϕ s y) ≤ δ (ϕ s x)` for all `s ∈ [0, t]`. -/
def IsVarSpanning (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K F : Set X) : Prop :=
  ∀ y ∈ K, ∃ x ∈ F, ∀ s ∈ Set.Icc (0 : ℝ) t, dist (ϕ s x) (ϕ s y) ≤ δ.1 (ϕ s x)

/-- Definitional unfolding of `IsVarSpanning`. -/
lemma isVarSpanning_def (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K F : Set X) :
    IsVarSpanning ϕ t δ K F =
      (∀ y ∈ K, ∃ x ∈ F, ∀ s ∈ Set.Icc (0 : ℝ) t, dist (ϕ s x) (ϕ s y) ≤ δ.1 (ϕ s x)) := rfl

/-- Characterization of `IsVarSpanning`. -/
@[simp, grind =]
lemma isVarSpanning_iff {ϕ : Flow ℝ X} {t : ℝ} {δ : PosContMap X} {K F : Set X} :
    IsVarSpanning ϕ t δ K F ↔
      ∀ y ∈ K, ∃ x ∈ F, ∀ s ∈ Set.Icc (0 : ℝ) t, dist (ϕ s x) (ϕ s y) ≤ δ.1 (ϕ s x) := Iff.rfl

/-- Maximal cardinality `S(t, δ, K, ϕ)` in `ℕ∞` of a finite `(t, δ, K)`-separating set. -/
noncomputable def varSepMaxcard (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K : Set X) : ℕ∞ :=
  ⨆ (E : Finset X) (_ : IsVarSeparated ϕ t δ K E), (E.card : ℕ∞)

/-- Definitional unfolding of `varSepMaxcard`. -/
lemma varSepMaxcard_def (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K : Set X) :
    varSepMaxcard ϕ t δ K = ⨆ (E : Finset X) (_ : IsVarSeparated ϕ t δ K E), (E.card : ℕ∞) := rfl

/-- Minimal cardinality `R(t, δ, K, ϕ)` in `ℕ∞` of a finite `(t, δ, K)`-spanning set. -/
noncomputable def varSpanMincard (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K : Set X) : ℕ∞ :=
  ⨅ (F : Finset X) (_ : IsVarSpanning ϕ t δ K F), (F.card : ℕ∞)

/-- Definitional unfolding of `varSpanMincard`. -/
lemma varSpanMincard_def (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K : Set X) :
    varSpanMincard ϕ t δ K =
      ⨅ (F : Finset X) (_ : IsVarSpanning ϕ t δ K F), (F.card : ℕ∞) := rfl

/-- Minimal gauge value `β(t, δ, K, ϕ) = inf { δ(ϕ_s(z)) | (z, s) ∈ K × [0, t] }`. -/
noncomputable def varMinScale (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K : Set X) : ℝ :=
  sInf ((fun p : X × ℝ ↦ δ.1 (ϕ p.2 p.1)) '' (K ×ˢ Set.Icc (0 : ℝ) t))

/-- Definitional unfolding of `varMinScale`. -/
lemma varMinScale_def (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) (K : Set X) :
    varMinScale ϕ t δ K =
      sInf ((fun p : X × ℝ ↦ δ.1 (ϕ p.2 p.1)) '' (K ×ˢ Set.Icc (0 : ℝ) t)) := rfl

/-- For nonempty compact `K` and `t ≥ 0`, `varMinScale ϕ t δ K` is attained and strictly
positive. -/
lemma varMinScale_pos {ϕ : Flow ℝ X} {t : ℝ} (ht : 0 ≤ t) (δ : PosContMap X)
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    0 < varMinScale ϕ t δ K := by
  have hcomp : IsCompact (K ×ˢ Set.Icc (0 : ℝ) t) := hK.prod isCompact_Icc
  have hne' : (K ×ˢ Set.Icc (0 : ℝ) t).Nonempty := hne.prod ⟨0, left_mem_Icc.mpr ht⟩
  have hcont : Continuous (fun p : X × ℝ ↦ δ.1 (ϕ p.2 p.1)) := by
    fun_prop
  obtain ⟨p, _, hp_min⟩ := hcomp.exists_isMinOn hne' hcont.continuousOn
  have hle : δ.1 (ϕ p.2 p.1) ≤ varMinScale ϕ t δ K :=
    le_csInf (hne'.image _) fun _ ⟨q, hq, hq_eq⟩ ↦ hq_eq ▸ hp_min hq
  exact lt_of_lt_of_le (δ.2 (ϕ p.2 p.1)) hle

/-- Every point `(z, s) ∈ K × [0, t]` satisfies `varMinScale ϕ t δ K ≤ δ (ϕ s z)`. -/
lemma varMinScale_le {ϕ : Flow ℝ X} {t : ℝ} (δ : PosContMap X) {K : Set X}
    {z : X} (hz : z ∈ K) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    varMinScale ϕ t δ K ≤ δ.1 (ϕ s z) := by
  have hbdd : BddBelow ((fun p : X × ℝ ↦ δ.1 (ϕ p.2 p.1)) '' (K ×ˢ Set.Icc (0 : ℝ) t)) :=
    ⟨0, fun _ ⟨q, _, hq⟩ ↦ hq ▸ (δ.2 (ϕ q.2 q.1)).le⟩
  exact csInf_le hbdd ⟨(z, s), ⟨hz, hs⟩, rfl⟩

/-- Compact-set entropy-like quantity `e*(ϕ, K)` of a flow `ϕ` on `K`. -/
noncomputable def starEntropyCompact (ϕ : Flow ℝ X) (K : Set X) : EReal :=
  ⨆ (δ : PosContMap X), Filter.limsup
    (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t δ K : ℝ≥0∞) /
      ENNReal.ofReal (varMinScale ϕ t δ K)) / (t : EReal)) Filter.atTop

/-- Definitional unfolding of `starEntropyCompact`. -/
lemma starEntropyCompact_def (ϕ : Flow ℝ X) (K : Set X) :
    starEntropyCompact ϕ K =
      ⨆ (δ : PosContMap X), Filter.limsup
        (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t δ K : ℝ≥0∞) /
          ENNReal.ofReal (varMinScale ϕ t δ K)) / (t : EReal)) Filter.atTop := rfl

/-- The noncompact entropy-like invariant `e*(ϕ) = sup_{K compact} e*(ϕ, K)`. -/
noncomputable def starEntropy (ϕ : Flow ℝ X) : EReal :=
  ⨆ (K : Set X) (_ : IsCompact K), starEntropyCompact ϕ K

/-- Definitional unfolding of `starEntropy`. -/
lemma starEntropy_def (ϕ : Flow ℝ X) :
    starEntropy ϕ = ⨆ (K : Set X) (_ : IsCompact K), starEntropyCompact ϕ K := rfl

/-- The classical topological entropy `e(ϕ) = h(ϕ_1)` of the time-1 map of `ϕ`. -/
noncomputable def flowTopEntropy (ϕ : Flow ℝ X) : EReal :=
  Dynamics.coverEntropy (ϕ 1) Set.univ

/-- Definitional unfolding of `flowTopEntropy`. -/
lemma flowTopEntropy_def (ϕ : Flow ℝ X) :
    flowTopEntropy ϕ = Dynamics.coverEntropy (ϕ 1) Set.univ := rfl

end StarEntropy

end Papers.arxiv_2510_13224
