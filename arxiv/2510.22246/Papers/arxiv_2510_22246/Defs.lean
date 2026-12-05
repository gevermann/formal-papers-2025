module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keonhee Lee, Seunghee Lee, C. A. Morales,
   "Topological stability from a measurable viewpoint", arXiv:2510.22246,
   https://arxiv.org/abs/2510.22246v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.ChainMixing
public import PaperLib.Dynamics.Topological.Embedding
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Measurable Topological Stability: Definitions and Foundational APIs

This module formalizes the core definitions, measure-set carriers, and elementary structural
relations of Keonhee Lee, Seunghee Lee, and C. A. Morales, *Topological stability from a
measurable viewpoint* (`arXiv:2510.22246`), inside `namespace Papers.arxiv_2510_22246`:

- **Uniform $C^0$-distance and topological stability**: `c0Dist`, `inclusionMap`,
  `IsTopologicallyStable`, `HasClosedShadowing`, and equivalence with open-ball shadowing
  `hasClosedShadowing_iff_hasShadowing`.
- **Set-valued, expansive, and shadowing measure classes**: `setValuedDom`, `IsMuSetValuedStable`,
  `IsMuExpansive`, `HasMuShadowing`, `HasWeakMuShadowing`, and their Borel probability measure loci
  `setValuedStableMeasures` ($\mathcal{M}_{top*}(f)$), `expansiveMeasures` ($\mathcal{M}_{exp}(f)$),
  `shadowingMeasures` ($\mathcal{M}_{sh}(f)$), and `weakShadowingMeasures`
  ($\mathcal{M}_{wsh}(f)$), together with `shadowingMeasures_subset_weakShadowingMeasures`.
- **Measurable factors and $\mu$-topological stability**: `IsMeasurableFactor`,
  `IsMuTopologicallyStable`, `topologicallyStableMeasures` ($\mathcal{M}_{top}(f)$), and Example 1
  (`topologicallyStableMeasures_eq_univ_of_isTopologicallyStable`).
- **Pointwise stability, shadowability, and measure classes**: `IsTopologicallyStablePt`,
  `topologicallyStablePts` ($T(f)$), `IsShadowablePt`, `shadowablePts` ($Sh(f)$), `measureAtoms`
  ($A(\mu)$), `IsAtomicProbMeasure`, `IsNonatomicProbMeasure`, `nonatomicMeasures`
  ($\mathcal{M}_{na}(X)$), `IsFinitelySupportedProbMeasure`, `finitelySupportedMeasures`
  ($\mathcal{M}_{fs}(X)$), `IsACInvariant`, `probConvexComb`, and `IsMeasureConvex`.

## Main declarations

- `Papers.arxiv_2510_22246.c0Dist`, `Papers.arxiv_2510_22246.IsTopologicallyStable`,
  `Papers.arxiv_2510_22246.HasClosedShadowing`,
  `Papers.arxiv_2510_22246.hasClosedShadowing_iff_hasShadowing`
- `Papers.arxiv_2510_22246.IsMuSetValuedStable`,
  `Papers.arxiv_2510_22246.setValuedStableMeasures`,
  `Papers.arxiv_2510_22246.IsMuExpansive`, `Papers.arxiv_2510_22246.expansiveMeasures`,
  `Papers.arxiv_2510_22246.HasMuShadowing`, `Papers.arxiv_2510_22246.shadowingMeasures`,
  `Papers.arxiv_2510_22246.HasWeakMuShadowing`, `Papers.arxiv_2510_22246.weakShadowingMeasures`,
  `Papers.arxiv_2510_22246.shadowingMeasures_subset_weakShadowingMeasures`
- `Papers.arxiv_2510_22246.IsMeasurableFactor`,
  `Papers.arxiv_2510_22246.IsMuTopologicallyStable`,
  `Papers.arxiv_2510_22246.topologicallyStableMeasures`,
  `Papers.arxiv_2510_22246.topologicallyStableMeasures_eq_univ_of_isTopologicallyStable`
- `Papers.arxiv_2510_22246.IsTopologicallyStablePt`,
  `Papers.arxiv_2510_22246.topologicallyStablePts`,
  `Papers.arxiv_2510_22246.IsShadowablePt`, `Papers.arxiv_2510_22246.shadowablePts`
- `Papers.arxiv_2510_22246.measureAtoms`, `Papers.arxiv_2510_22246.IsAtomicProbMeasure`,
  `Papers.arxiv_2510_22246.IsNonatomicProbMeasure`,
  `Papers.arxiv_2510_22246.nonatomicMeasures`,
  `Papers.arxiv_2510_22246.IsFinitelySupportedProbMeasure`,
  `Papers.arxiv_2510_22246.finitelySupportedMeasures`,
  `Papers.arxiv_2510_22246.IsACInvariant`, `Papers.arxiv_2510_22246.probConvexComb`,
  `Papers.arxiv_2510_22246.IsMeasureConvex`

## Source correspondence

- `topological_stability_from_a_measurable_viewpoint_arxiv1.tex`:
  - §1.1, Definition 1 & background (lines 134–162): `c0Dist`, `inclusionMap`,
    `IsTopologicallyStable`, `HasClosedShadowing`, `hasClosedShadowing_iff_hasShadowing` (and
    `Dynamics.IsPositivelyExpansive` from `PaperLib.Dynamics.Topological.Expansivity`).
  - §1.1, Definition 2 & measure sets (lines 171–232): `setValuedDom`, `IsMuSetValuedStable`,
    `IsMuExpansive`, `HasMuShadowing`, `HasWeakMuShadowing`, `setValuedStableMeasures`,
    `expansiveMeasures`, `shadowingMeasures`, `weakShadowingMeasures`,
    `shadowingMeasures_subset_weakShadowingMeasures`.
  - §1.1, Definition 3 (lines 248–260): `IsMeasurableFactor`.
  - §1.2, Definition 4 & Example 1 (`\label{octopussy}`, lines 282–307):
    `IsMuTopologicallyStable`, `topologicallyStableMeasures`,
    `topologicallyStableMeasures_eq_univ_of_isTopologicallyStable`.
  - §1.3, Definition 5 & measure notions (lines 325–356, 590, 636–641):
    `IsTopologicallyStablePt`, `topologicallyStablePts`, `measureAtoms`,
    `IsAtomicProbMeasure`, `IsNonatomicProbMeasure`, `nonatomicMeasures`,
    `IsFinitelySupportedProbMeasure`, `finitelySupportedMeasures`, `IsACInvariant`,
    `probConvexComb`, `IsMeasureConvex`, `IsShadowablePt`, `shadowablePts`.

## Formalization Notes

- In §1.1 (lines 176–177), the prose reminder of upper semicontinuity writes "every neighborhood
  $O$ of $x$" instead of "every neighborhood $O$ of $H(x)$", and in Definition 2 (line 184) writes
  $f \circ H = H \circ g$ without restricting to $\mathrm{Dom}(H)$ (or writing the graph inclusion
  $f(H(x)) \subseteq H(g(x))$), whereas Lemma 8 sets $H(x) = \emptyset$ off a
  merely forward $g$-invariant compact set $Y$ (with the piecewise branches of lines 800–801 also
  transposed relative to line 805 $\mathrm{Dom}(H) = Y$). Here `IsMuSetValuedStable` uses standard
  `UpperHemicontinuous H` (neighborhoods of $H(x)$) and `∀ x ∈ setValuedDom H, f '' H x = H (g x)`
  on $\mathrm{Dom}(H)$; see `README.md#formalization-notes` and `MeasureProperties.lean` for
  complete details and counterexamples to the unedited display equations.
-/

@[expose] public section

namespace Papers.arxiv_2510_22246

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Uniform $C^0$-distance, topological stability, and shadowing -/

section TopologicalDefs

variable {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y] [PseudoMetricSpace X]

/-- Uniform $C^0$-distance $d_{C^0}(l, r) = \sup_{y \in Y} d(l(y), r(y))$ between continuous maps
`l r : C(Y, X)` on a compact domain `Y`, realized as the `ContinuousMap` supremum metric `dist`. -/
noncomputable def c0Dist (l r : C(Y, X)) : ℝ :=
  dist l r

lemma c0Dist_def (l r : C(Y, X)) : c0Dist l r = dist l r := rfl

@[simp, grind =]
lemma c0Dist_eq_dist (l r : C(Y, X)) : c0Dist l r = dist l r := rfl

/-- For `0 ≤ ε`, `c0Dist l r ≤ ε` holds if and only if `dist (l y) (r y) ≤ ε` for every `y : Y`. -/
lemma c0Dist_le_iff {l r : C(Y, X)} {ε : ℝ} (hε : 0 ≤ ε) :
    c0Dist l r ≤ ε ↔ ∀ y : Y, dist (l y) (r y) ≤ ε :=
  ContinuousMap.dist_le hε

/-- Pointwise distance is bounded above by `c0Dist`. -/
lemma dist_apply_le_c0Dist (l r : C(Y, X)) (y : Y) : dist (l y) (r y) ≤ c0Dist l r :=
  ContinuousMap.dist_apply_le_dist y

end TopologicalDefs

section InclusionMap

variable {X : Type*} [TopologicalSpace X]

/-- Continuous inclusion map $i_S : S \hookrightarrow X$ for a subset `S : Set X`. -/
def inclusionMap {S : Set X} : C(↥S, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

lemma inclusionMap_def {S : Set X} :
    (inclusionMap (X := X) (S := S)) = ⟨Subtype.val, continuous_subtype_val⟩ := rfl

@[simp, grind =]
lemma inclusionMap_apply {S : Set X} (y : ↥S) : inclusionMap y = (y : X) := rfl

end InclusionMap

section ShadowingDefs

open PaperLib

variable {X : Type*} [PseudoMetricSpace X]

/-- One-sided closed-ball shadowing property for `f : X → X`: for every `ε > 0` there exists
`δ > 0` such that every sequence `(x_n)_{n ≥ 0}` with `dist (f (x n)) (x (n + 1)) ≤ δ` is
`ε`-traced in closed balls by some `z : X`. -/
def HasClosedShadowing (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
    ∃ z : X, ∀ n : ℕ, dist (f^[n] z) (x n) ≤ ε

lemma hasClosedShadowing_def (f : X → X) :
    HasClosedShadowing f =
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
        ∃ z : X, ∀ n : ℕ, dist (f^[n] z) (x n) ≤ ε) := rfl

@[simp, grind =]
lemma hasClosedShadowing_iff {f : X → X} :
    HasClosedShadowing f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
        ∃ z : X, ∀ n : ℕ, dist (f^[n] z) (x n) ≤ ε := Iff.rfl

/-- Closed-ball shadowing (`HasClosedShadowing`) is equivalent to open-ball shadowing
(`Dynamics.HasShadowing`). -/
theorem hasClosedShadowing_iff_hasShadowing {f : X → X} :
    HasClosedShadowing f ↔ Dynamics.HasShadowing f := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hsh⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨z, hz⟩ := hsh x fun n ↦ (hx n).le
    exact ⟨z, fun n ↦ (hz n).trans_lt (half_lt_self hε)⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hsh⟩ := h ε hε
    refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
    obtain ⟨z, hz⟩ := hsh x fun n ↦ (hx n).trans_lt (half_lt_self hδ)
    exact ⟨z, fun n ↦ (hz n).le⟩

/-- Pointwise shadowability for `f : X → X` at `p : X`: for every `ε > 0` there exists `δ > 0`
such that every `δ`-pseudo-orbit starting at `x 0 = p` is `ε`-traced by some point `z : X`. -/
def IsShadowablePt (f : X → X) (p : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, x 0 = p → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
    ∃ z : X, ∀ n : ℕ, dist (f^[n] z) (x n) ≤ ε

lemma isShadowablePt_def (f : X → X) (p : X) :
    IsShadowablePt f p =
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, x 0 = p → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
        ∃ z : X, ∀ n : ℕ, dist (f^[n] z) (x n) ≤ ε) := rfl

@[simp, grind =]
lemma isShadowablePt_iff {f : X → X} {p : X} :
    IsShadowablePt f p ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, x 0 = p → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
        ∃ z : X, ∀ n : ℕ, dist (f^[n] z) (x n) ≤ ε := Iff.rfl

/-- The set $Sh(f)$ of shadowable points of `f : X → X`. -/
def shadowablePts (f : X → X) : Set X :=
  {p : X | IsShadowablePt f p}

lemma shadowablePts_def (f : X → X) : shadowablePts f = {p : X | IsShadowablePt f p} := rfl

@[simp, grind =]
lemma mem_shadowablePts_iff {f : X → X} {p : X} :
    p ∈ shadowablePts f ↔ IsShadowablePt f p := Iff.rfl

end ShadowingDefs

section StabilityDefs

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Walters's topological stability for a continuous self-map `f : C(X, X)` of a compact metric
space: for every `ε > 0` there exists `δ > 0` such that every `g : C(X, X)` within $C^0$-distance
`δ` of `f` admits a continuous semiconjugacy `h : C(X, X)` within $C^0$-distance `ε` of `id`. -/
def IsTopologicallyStable (f : C(X, X)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
    ∃ h : C(X, X), c0Dist h (ContinuousMap.id X) ≤ ε ∧ ∀ x : X, f (h x) = h (g x)

lemma isTopologicallyStable_def (f : C(X, X)) :
    IsTopologicallyStable f =
      (∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ h : C(X, X), c0Dist h (ContinuousMap.id X) ≤ ε ∧ ∀ x : X, f (h x) = h (g x)) := rfl

@[simp, grind =]
lemma isTopologicallyStable_iff {f : C(X, X)} :
    IsTopologicallyStable f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ h : C(X, X), c0Dist h (ContinuousMap.id X) ≤ ε ∧ ∀ x : X, f (h x) = h (g x) := Iff.rfl

/-- Pointwise topological stability of `p : X` for `f : C(X, X)` (Koo–Lee–Morales): for every
`ε > 0` there exists `δ > 0` such that for every `g : C(X, X)` with `c0Dist f g ≤ δ`, there exists
a continuous map `h` on $\overline{O_g(p)}$ (`Dynamics.forwardOrbitClosure (⇑g) p`) within
$C^0$-distance `ε` of the inclusion intertwining `g` and `f`. -/
def IsTopologicallyStablePt (f : C(X, X)) (p : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
    ∃ h : C(↥(Dynamics.forwardOrbitClosure (⇑g) p), X),
      @c0Dist ↥(Dynamics.forwardOrbitClosure (⇑g) p) X _
        (isCompact_iff_compactSpace.mp (Dynamics.isClosed_forwardOrbitClosure (⇑g) p).isCompact) _
        h inclusionMap ≤ ε ∧
      ∀ y : ↥(Dynamics.forwardOrbitClosure (⇑g) p),
        f (h y) = h ⟨g y, Dynamics.mapsTo_forwardOrbitClosure g.continuous p y.2⟩

lemma isTopologicallyStablePt_def (f : C(X, X)) (p : X) :
    IsTopologicallyStablePt f p =
      (∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ h : C(↥(Dynamics.forwardOrbitClosure (⇑g) p), X),
          @c0Dist ↥(Dynamics.forwardOrbitClosure (⇑g) p) X _
            (isCompact_iff_compactSpace.mp
              (Dynamics.isClosed_forwardOrbitClosure (⇑g) p).isCompact) _
            h inclusionMap ≤ ε ∧
          ∀ y : ↥(Dynamics.forwardOrbitClosure (⇑g) p),
            f (h y) = h ⟨g y, Dynamics.mapsTo_forwardOrbitClosure g.continuous p y.2⟩) := rfl

@[simp, grind =]
lemma isTopologicallyStablePt_iff {f : C(X, X)} {p : X} :
    IsTopologicallyStablePt f p ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ h : C(↥(Dynamics.forwardOrbitClosure (⇑g) p), X),
          @c0Dist ↥(Dynamics.forwardOrbitClosure (⇑g) p) X _
            (isCompact_iff_compactSpace.mp
              (Dynamics.isClosed_forwardOrbitClosure (⇑g) p).isCompact) _
            h inclusionMap ≤ ε ∧
          ∀ y : ↥(Dynamics.forwardOrbitClosure (⇑g) p),
            f (h y) = h ⟨g y, Dynamics.mapsTo_forwardOrbitClosure g.continuous p y.2⟩ := Iff.rfl

/-- Equivalent formulation of `IsTopologicallyStablePt` using pointwise `dist (h y) y ≤ ε` on the
forward orbit closure $\overline{O_g(p)}$. -/
lemma isTopologicallyStablePt_iff_forall_dist {f : C(X, X)} {p : X} :
    IsTopologicallyStablePt f p ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ h : C(↥(Dynamics.forwardOrbitClosure (⇑g) p), X),
          (∀ y : ↥(Dynamics.forwardOrbitClosure (⇑g) p), dist (h y) (y : X) ≤ ε) ∧
          ∀ y : ↥(Dynamics.forwardOrbitClosure (⇑g) p),
            f (h y) = h ⟨g y, Dynamics.mapsTo_forwardOrbitClosure g.continuous p y.2⟩ := by
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right' <|
    forall₂_congr fun g _ ↦ ?_
  have : CompactSpace ↥(Dynamics.forwardOrbitClosure (⇑g) p) :=
    isCompact_iff_compactSpace.mp (Dynamics.isClosed_forwardOrbitClosure (⇑g) p).isCompact
  exact exists_congr fun h ↦ and_congr_left' (c0Dist_le_iff hε.le)

/-- The set $T(f)$ of topologically stable points of `f : C(X, X)`. -/
def topologicallyStablePts (f : C(X, X)) : Set X :=
  {p : X | IsTopologicallyStablePt f p}

lemma topologicallyStablePts_def (f : C(X, X)) :
    topologicallyStablePts f = {p : X | IsTopologicallyStablePt f p} := rfl

@[simp, grind =]
lemma mem_topologicallyStablePts_iff {f : C(X, X)} {p : X} :
    p ∈ topologicallyStablePts f ↔ IsTopologicallyStablePt f p := Iff.rfl

end StabilityDefs

/-! ### Set-valued domain, expansivity, shadowing, and measurable factors -/

section SetValuedDom

/-- Effective domain $\mathrm{Dom}(H) = \{x \in X \mid H(x) \neq \emptyset\}$ of a set-valued map
`H : X → Set X`. -/
def setValuedDom {X : Type*} (H : X → Set X) : Set X :=
  {x : X | (H x).Nonempty}

lemma setValuedDom_def {X : Type*} (H : X → Set X) : setValuedDom H = {x : X | (H x).Nonempty} :=
  rfl

@[simp, grind =]
lemma mem_setValuedDom_iff {X : Type*} {H : X → Set X} {x : X} :
    x ∈ setValuedDom H ↔ (H x).Nonempty := Iff.rfl

end SetValuedDom

section MeasureExpansiveAndShadowing

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- $\mu$-expansivity of `f : C(X, X)` for `μ : ProbabilityMeasure X`: there exists `e > 0` such
that every infinite forward dynamical `e`-ball has `μ`-measure zero. -/
def IsMuExpansive (f : C(X, X)) (μ : ProbabilityMeasure X) : Prop :=
  ∃ e > 0, ∀ x : X, (μ : Measure X) {y : X | ∀ n : ℕ, dist ((⇑f)^[n] x) ((⇑f)^[n] y) ≤ e} = 0

lemma isMuExpansive_def (f : C(X, X)) (μ : ProbabilityMeasure X) :
    IsMuExpansive f μ =
      (∃ e > 0, ∀ x : X,
        (μ : Measure X) {y : X | ∀ n : ℕ, dist ((⇑f)^[n] x) ((⇑f)^[n] y) ≤ e} = 0) := rfl

@[simp, grind =]
lemma isMuExpansive_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    IsMuExpansive f μ ↔
      ∃ e > 0, ∀ x : X,
        (μ : Measure X) {y : X | ∀ n : ℕ, dist ((⇑f)^[n] x) ((⇑f)^[n] y) ≤ e} = 0 := Iff.rfl

/-- The set $\mathcal{M}_{exp}(f)$ of Borel probability measures for which `f` is
$\mu$-expansive. -/
def expansiveMeasures (f : C(X, X)) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | IsMuExpansive f μ}

lemma expansiveMeasures_def (f : C(X, X)) :
    expansiveMeasures f = {μ : ProbabilityMeasure X | IsMuExpansive f μ} := rfl

@[simp, grind =]
lemma mem_expansiveMeasures_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    μ ∈ expansiveMeasures f ↔ IsMuExpansive f μ := Iff.rfl

/-- The $\mu$-shadowing property for `f : C(X, X)` and `μ : ProbabilityMeasure X`: for every
`ε > 0` there exist `δ > 0` and a Borel set `B` of full `μ`-measure such that every
`δ`-pseudo-orbit starting in `B` is `ε`-traced by some point of `X`. -/
def HasMuShadowing (f : C(X, X)) (μ : ProbabilityMeasure X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ (μ : Measure X) B = 1 ∧
    ∀ x : ℕ → X, x 0 ∈ B → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
      ∃ z : X, ∀ n : ℕ, dist ((⇑f)^[n] z) (x n) ≤ ε

lemma hasMuShadowing_def (f : C(X, X)) (μ : ProbabilityMeasure X) :
    HasMuShadowing f μ =
      (∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ (μ : Measure X) B = 1 ∧
        ∀ x : ℕ → X, x 0 ∈ B → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
          ∃ z : X, ∀ n : ℕ, dist ((⇑f)^[n] z) (x n) ≤ ε) := rfl

@[simp, grind =]
lemma hasMuShadowing_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    HasMuShadowing f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ (μ : Measure X) B = 1 ∧
        ∀ x : ℕ → X, x 0 ∈ B → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
          ∃ z : X, ∀ n : ℕ, dist ((⇑f)^[n] z) (x n) ≤ ε := Iff.rfl

/-- The set $\mathcal{M}_{sh}(f)$ of Borel probability measures for which `f` has the
$\mu$-shadowing property. -/
def shadowingMeasures (f : C(X, X)) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | HasMuShadowing f μ}

lemma shadowingMeasures_def (f : C(X, X)) :
    shadowingMeasures f = {μ : ProbabilityMeasure X | HasMuShadowing f μ} := rfl

@[simp, grind =]
lemma mem_shadowingMeasures_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    μ ∈ shadowingMeasures f ↔ HasMuShadowing f μ := Iff.rfl

/-- The weak $\mu$-shadowing property for `f : C(X, X)` and `μ : ProbabilityMeasure X` (Lee–Rojas):
for every `ε > 0` there exist `δ > 0` and a Borel set `B` with `μ(X \ B) ≤ ε` such that every
`δ`-pseudo-orbit starting in `B` is `ε`-traced by some point of `X`. -/
def HasWeakMuShadowing (f : C(X, X)) (μ : ProbabilityMeasure X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ (μ : Measure X).real Bᶜ ≤ ε ∧
    ∀ x : ℕ → X, x 0 ∈ B → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
      ∃ z : X, ∀ n : ℕ, dist ((⇑f)^[n] z) (x n) ≤ ε

lemma hasWeakMuShadowing_def (f : C(X, X)) (μ : ProbabilityMeasure X) :
    HasWeakMuShadowing f μ =
      (∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ (μ : Measure X).real Bᶜ ≤ ε ∧
        ∀ x : ℕ → X, x 0 ∈ B → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
          ∃ z : X, ∀ n : ℕ, dist ((⇑f)^[n] z) (x n) ≤ ε) := rfl

@[simp, grind =]
lemma hasWeakMuShadowing_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    HasWeakMuShadowing f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ (μ : Measure X).real Bᶜ ≤ ε ∧
        ∀ x : ℕ → X, x 0 ∈ B → (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
          ∃ z : X, ∀ n : ℕ, dist ((⇑f)^[n] z) (x n) ≤ ε := Iff.rfl

/-- The set $\mathcal{M}_{wsh}(f)$ of Borel probability measures for which `f` has the weak
$\mu$-shadowing property. -/
def weakShadowingMeasures (f : C(X, X)) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | HasWeakMuShadowing f μ}

lemma weakShadowingMeasures_def (f : C(X, X)) :
    weakShadowingMeasures f = {μ : ProbabilityMeasure X | HasWeakMuShadowing f μ} := rfl

@[simp, grind =]
lemma mem_weakShadowingMeasures_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    μ ∈ weakShadowingMeasures f ↔ HasWeakMuShadowing f μ := Iff.rfl

/-- Every $\mu$-shadowable measure is weakly $\mu$-shadowable. -/
theorem HasMuShadowing.hasWeakMuShadowing {f : C(X, X)} {μ : ProbabilityMeasure X}
    (h : HasMuShadowing f μ) : HasWeakMuShadowing f μ := by
  intro ε hε
  obtain ⟨δ, hδ, B, hBm, hB1, hsh⟩ := h ε hε
  have hcompl : (μ : Measure X) Bᶜ = 0 := (prob_compl_eq_zero_iff hBm).mpr hB1
  refine ⟨δ, hδ, B, hBm, ?_, hsh⟩
  rw [Measure.real, hcompl, ENNReal.toReal_zero]
  exact hε.le

/-- Inclusion $\mathcal{M}_{sh}(f) \subseteq \mathcal{M}_{wsh}(f)$ between the $\mu$-shadowing and
weak $\mu$-shadowing measure loci. -/
theorem shadowingMeasures_subset_weakShadowingMeasures (f : C(X, X)) :
    shadowingMeasures f ⊆ weakShadowingMeasures f :=
  fun _ hμ ↦ hμ.hasWeakMuShadowing

/-- Walters's measurable factor relation between measure-preserving continuous maps `f g : C(X, X)`
with respect to `μ : ProbabilityMeasure X`: existence of forward `f`- and `g`-invariant Borel sets
`Yf, Yg` of full `μ`-measure and a measure-preserving map `h : ↥Yg → ↥Yf` intertwining the
restricted maps. -/
def IsMeasurableFactor (μ : ProbabilityMeasure X) (f g : C(X, X)) : Prop :=
  MeasurePreserving (⇑f) (μ : Measure X) (μ : Measure X) ∧
  MeasurePreserving (⇑g) (μ : Measure X) (μ : Measure X) ∧
  ∃ (Yf Yg : Set X) (hfg : MapsTo (⇑f) Yf Yf) (hgg : MapsTo (⇑g) Yg Yg),
    MeasurableSet Yf ∧ MeasurableSet Yg ∧
    (μ : Measure X) Yf = 1 ∧ (μ : Measure X) Yg = 1 ∧
    ∃ h : ↥Yg → ↥Yf,
      MeasurePreserving h ((μ : Measure X).comap Subtype.val)
        ((μ : Measure X).comap Subtype.val) ∧
      ∀ y : ↥Yg, (⟨f (h y), hfg (h y).2⟩ : ↥Yf) = h ⟨g y, hgg y.2⟩

lemma isMeasurableFactor_def (μ : ProbabilityMeasure X) (f g : C(X, X)) :
    IsMeasurableFactor μ f g =
      (MeasurePreserving (⇑f) (μ : Measure X) (μ : Measure X) ∧
      MeasurePreserving (⇑g) (μ : Measure X) (μ : Measure X) ∧
      ∃ (Yf Yg : Set X) (hfg : MapsTo (⇑f) Yf Yf) (hgg : MapsTo (⇑g) Yg Yg),
        MeasurableSet Yf ∧ MeasurableSet Yg ∧
        (μ : Measure X) Yf = 1 ∧ (μ : Measure X) Yg = 1 ∧
        ∃ h : ↥Yg → ↥Yf,
          MeasurePreserving h ((μ : Measure X).comap Subtype.val)
            ((μ : Measure X).comap Subtype.val) ∧
          ∀ y : ↥Yg, (⟨f (h y), hfg (h y).2⟩ : ↥Yf) = h ⟨g y, hgg y.2⟩) := rfl

@[simp, grind =]
lemma isMeasurableFactor_iff {μ : ProbabilityMeasure X} {f g : C(X, X)} :
    IsMeasurableFactor μ f g ↔
      MeasurePreserving (⇑f) (μ : Measure X) (μ : Measure X) ∧
      MeasurePreserving (⇑g) (μ : Measure X) (μ : Measure X) ∧
      ∃ (Yf Yg : Set X) (hfg : MapsTo (⇑f) Yf Yf) (hgg : MapsTo (⇑g) Yg Yg),
        MeasurableSet Yf ∧ MeasurableSet Yg ∧
        (μ : Measure X) Yf = 1 ∧ (μ : Measure X) Yg = 1 ∧
        ∃ h : ↥Yg → ↥Yf,
          MeasurePreserving h ((μ : Measure X).comap Subtype.val)
            ((μ : Measure X).comap Subtype.val) ∧
          ∀ y : ↥Yg, (⟨f (h y), hfg (h y).2⟩ : ↥Yf) = h ⟨g y, hgg y.2⟩ := Iff.rfl

end MeasureExpansiveAndShadowing

/-! ### $\mu$-topological set-valued stability and $\mu$-topological stability -/

section MeasureStabilityDefs

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]

/-- $\mu$-topological set-valued stability of `f : C(X, X)` with respect to a Borel probability
measure `μ : ProbabilityMeasure X` (Lee–Morales): for every `ε > 0` there exists `δ > 0` such that
for every `g : C(X, X)` with `c0Dist f g ≤ δ`, there exists an upper hemicontinuous compact-valued
correspondence `H : X → Set X` satisfying `(μ : Measure X).real (setValuedDom H) ≥ 1 - ε`,
`(μ : Measure X) (H x) = 0` and `H x ⊆ Metric.closedBall x ε` for all `x : X`, and
`f '' H x = H (g x)` for all `x ∈ setValuedDom H`. -/
def IsMuSetValuedStable (f : C(X, X)) (μ : ProbabilityMeasure X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
    ∃ H : X → Set X, UpperHemicontinuous H ∧ (∀ x : X, IsCompact (H x)) ∧
      1 - ε ≤ (μ : Measure X).real (setValuedDom H) ∧
      (∀ x : X, (μ : Measure X) (H x) = 0) ∧
      (∀ x : X, H x ⊆ Metric.closedBall x ε) ∧
      (∀ x ∈ setValuedDom H, (⇑f) '' H x = H (g x))

lemma isMuSetValuedStable_def (f : C(X, X)) (μ : ProbabilityMeasure X) :
    IsMuSetValuedStable f μ =
      (∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ H : X → Set X, UpperHemicontinuous H ∧ (∀ x : X, IsCompact (H x)) ∧
          1 - ε ≤ (μ : Measure X).real (setValuedDom H) ∧
          (∀ x : X, (μ : Measure X) (H x) = 0) ∧
          (∀ x : X, H x ⊆ Metric.closedBall x ε) ∧
          (∀ x ∈ setValuedDom H, (⇑f) '' H x = H (g x))) := rfl

@[simp, grind =]
lemma isMuSetValuedStable_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    IsMuSetValuedStable f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ H : X → Set X, UpperHemicontinuous H ∧ (∀ x : X, IsCompact (H x)) ∧
          1 - ε ≤ (μ : Measure X).real (setValuedDom H) ∧
          (∀ x : X, (μ : Measure X) (H x) = 0) ∧
          (∀ x : X, H x ⊆ Metric.closedBall x ε) ∧
          (∀ x ∈ setValuedDom H, (⇑f) '' H x = H (g x)) := Iff.rfl

/-- The set $\mathcal{M}_{top*}(f)$ of Borel probability measures for which `f` is
$\mu$-topologically set-valued stable. -/
def setValuedStableMeasures (f : C(X, X)) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | IsMuSetValuedStable f μ}

lemma setValuedStableMeasures_def (f : C(X, X)) :
    setValuedStableMeasures f = {μ : ProbabilityMeasure X | IsMuSetValuedStable f μ} := rfl

@[simp, grind =]
lemma mem_setValuedStableMeasures_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    μ ∈ setValuedStableMeasures f ↔ IsMuSetValuedStable f μ := Iff.rfl

/-- $\mu$-topological stability of a continuous self-map `f : C(X, X)` with respect to a Borel
probability measure `μ : ProbabilityMeasure X`: for every `ε > 0` there exists `δ > 0` such that
every `g : C(X, X)` with `c0Dist f g ≤ δ` admits a compact forward `g`-invariant subset `Y ⊆ X`
with `μ(X \ Y) ≤ ε` and a continuous map `h : C(↥Y, X)` satisfying `c0Dist h inclusionMap ≤ ε` and
`f (h y) = h (g y)` on `Y`. -/
def IsMuTopologicallyStable (f : C(X, X)) (μ : ProbabilityMeasure X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
    ∃ (Y : Set X) (hY : IsCompact Y) (hgY : MapsTo (⇑g) Y Y),
      (μ : Measure X).real Yᶜ ≤ ε ∧
      ∃ h : C(↥Y, X),
        @c0Dist ↥Y X _ (isCompact_iff_compactSpace.mp hY) _ h inclusionMap ≤ ε ∧
        ∀ y : ↥Y, f (h y) = h ⟨g y, hgY y.2⟩

lemma isMuTopologicallyStable_def (f : C(X, X)) (μ : ProbabilityMeasure X) :
    IsMuTopologicallyStable f μ =
      (∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ (Y : Set X) (hY : IsCompact Y) (hgY : MapsTo (⇑g) Y Y),
          (μ : Measure X).real Yᶜ ≤ ε ∧
          ∃ h : C(↥Y, X),
            @c0Dist ↥Y X _ (isCompact_iff_compactSpace.mp hY) _ h inclusionMap ≤ ε ∧
            ∀ y : ↥Y, f (h y) = h ⟨g y, hgY y.2⟩) := rfl

@[simp, grind =]
lemma isMuTopologicallyStable_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    IsMuTopologicallyStable f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ (Y : Set X) (hY : IsCompact Y) (hgY : MapsTo (⇑g) Y Y),
          (μ : Measure X).real Yᶜ ≤ ε ∧
          ∃ h : C(↥Y, X),
            @c0Dist ↥Y X _ (isCompact_iff_compactSpace.mp hY) _ h inclusionMap ≤ ε ∧
            ∀ y : ↥Y, f (h y) = h ⟨g y, hgY y.2⟩ := Iff.rfl

/-- Equivalent formulation of `IsMuTopologicallyStable` using pointwise `dist (h y) y ≤ ε` on `Y`
without needing `CompactSpace ↥Y` synthesis. -/
lemma isMuTopologicallyStable_iff_forall_dist {f : C(X, X)} {μ : ProbabilityMeasure X} :
    IsMuTopologicallyStable f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ (Y : Set X) (_ : IsCompact Y) (hgY : MapsTo (⇑g) Y Y),
          (μ : Measure X).real Yᶜ ≤ ε ∧
          ∃ h : C(↥Y, X), (∀ y : ↥Y, dist (h y) (y : X) ≤ ε) ∧
            ∀ y : ↥Y, f (h y) = h ⟨g y, hgY y.2⟩ := by
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right' <|
    forall₂_congr fun g _ ↦ exists_congr fun Y ↦ exists_congr fun hY ↦
      exists_congr fun _ ↦ and_congr_right' ?_
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hY
  exact exists_congr fun h ↦ and_congr_left' (c0Dist_le_iff hε.le)

/-- The set $\mathcal{M}_{top}(f)$ of Borel probability measures for which `f` is
$\mu$-topologically stable. -/
def topologicallyStableMeasures (f : C(X, X)) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | IsMuTopologicallyStable f μ}

lemma topologicallyStableMeasures_def (f : C(X, X)) :
    topologicallyStableMeasures f = {μ : ProbabilityMeasure X | IsMuTopologicallyStable f μ} := rfl

@[simp, grind =]
lemma mem_topologicallyStableMeasures_iff {f : C(X, X)} {μ : ProbabilityMeasure X} :
    μ ∈ topologicallyStableMeasures f ↔ IsMuTopologicallyStable f μ := Iff.rfl

/-- Every topologically stable map `f : C(X, X)` is $\mu$-topologically stable for every Borel
probability measure `μ`. -/
theorem IsTopologicallyStable.isMuTopologicallyStable {f : C(X, X)}
    (hf : IsTopologicallyStable f) (μ : ProbabilityMeasure X) :
    IsMuTopologicallyStable f μ := by
  rw [isMuTopologicallyStable_iff_forall_dist]
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := hf ε hε
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨h, hh_dist, hh_conj⟩ := hstab g hg
  refine ⟨Set.univ, isCompact_univ, mapsTo_univ _ _, ?_,
    ⟨fun y ↦ h y.1, h.continuous.comp continuous_subtype_val⟩,
    fun y ↦ (dist_apply_le_c0Dist h (ContinuousMap.id X) y.1).trans hh_dist,
    fun y ↦ hh_conj y.1⟩
  have hempty : (Set.univ : Set X)ᶜ = ∅ := compl_univ
  rw [hempty, Measure.real, measure_empty, ENNReal.toReal_zero]
  exact hε.le

/-- If `f : C(X, X)` is topologically stable, then $\mathcal{M}_{top}(f) = \mathcal{M}(X)$. -/
theorem topologicallyStableMeasures_eq_univ_of_isTopologicallyStable {f : C(X, X)}
    (hf : IsTopologicallyStable f) :
    topologicallyStableMeasures f = Set.univ :=
  Set.eq_univ_of_forall hf.isMuTopologicallyStable

end MeasureStabilityDefs

/-! ### Atoms, nonatomic and finitely supported measures, $\prec$-invariance, and convexity -/

section MeasureClasses

variable {X : Type*} [MeasurableSpace X]

/-- The set $A(\mu) = \{p \in X \mid \mu(\{p\}) > 0\}$ of atoms of a Borel probability measure
`μ : ProbabilityMeasure X`. -/
def measureAtoms (μ : ProbabilityMeasure X) : Set X :=
  {p : X | 0 < (μ : Measure X) {p}}

lemma measureAtoms_def (μ : ProbabilityMeasure X) :
    measureAtoms μ = {p : X | 0 < (μ : Measure X) {p}} := rfl

@[simp, grind =]
lemma mem_measureAtoms_iff {μ : ProbabilityMeasure X} {p : X} :
    p ∈ measureAtoms μ ↔ 0 < (μ : Measure X) {p} := Iff.rfl

/-- A probability measure `μ : ProbabilityMeasure X` is atomic if it admits at least one point of
strictly positive measure. -/
def IsAtomicProbMeasure (μ : ProbabilityMeasure X) : Prop :=
  (measureAtoms μ).Nonempty

lemma isAtomicProbMeasure_def (μ : ProbabilityMeasure X) :
    IsAtomicProbMeasure μ = (measureAtoms μ).Nonempty := rfl

@[simp, grind =]
lemma isAtomicProbMeasure_iff {μ : ProbabilityMeasure X} :
    IsAtomicProbMeasure μ ↔ (measureAtoms μ).Nonempty := Iff.rfl

/-- A probability measure `μ : ProbabilityMeasure X` is nonatomic if every singleton has measure
zero (`NullSingletonClass (μ : Measure X)`). -/
def IsNonatomicProbMeasure (μ : ProbabilityMeasure X) : Prop :=
  NullSingletonClass (μ : Measure X)

lemma isNonatomicProbMeasure_def (μ : ProbabilityMeasure X) :
    IsNonatomicProbMeasure μ = NullSingletonClass (μ : Measure X) := rfl

@[simp, grind =]
lemma isNonatomicProbMeasure_iff {μ : ProbabilityMeasure X} :
    IsNonatomicProbMeasure μ ↔ ∀ p : X, (μ : Measure X) {p} = 0 :=
  ⟨fun h p ↦ @measure_singleton X _ (μ : Measure X) h p, fun h ↦ ⟨h⟩⟩

/-- A probability measure is nonatomic if and only if its atom set $A(\mu)$ is empty. -/
lemma isNonatomicProbMeasure_iff_measureAtoms_eq_empty {μ : ProbabilityMeasure X} :
    IsNonatomicProbMeasure μ ↔ measureAtoms μ = ∅ := by
  rw [isNonatomicProbMeasure_iff, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun p ↦ ?_
  rw [mem_measureAtoms_iff, pos_iff_ne_zero, not_not]

variable (X) in
/-- The set $\mathcal{M}_{na}(X)$ of nonatomic Borel probability measures on `X`. -/
def nonatomicMeasures : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | IsNonatomicProbMeasure μ}

variable (X) in
lemma nonatomicMeasures_def :
    nonatomicMeasures X = {μ : ProbabilityMeasure X | IsNonatomicProbMeasure μ} := rfl

@[simp, grind =]
lemma mem_nonatomicMeasures_iff {μ : ProbabilityMeasure X} :
    μ ∈ nonatomicMeasures X ↔ IsNonatomicProbMeasure μ := Iff.rfl

/-- A probability measure `μ : ProbabilityMeasure X` is finitely supported if it is a finite
convex combination $\sum_{i=1}^k t_i m_{p_i}$ of Dirac measures with strictly positive weights
$t_i > 0$ summing to $1$ (including the single-Dirac case $k = 1, t_1 = 1$). -/
def IsFinitelySupportedProbMeasure (μ : ProbabilityMeasure X) : Prop :=
  ∃ (k : ℕ) (t : Fin k → ℝ≥0) (p : Fin k → X),
    (∀ i : Fin k, 0 < t i) ∧ (∑ i : Fin k, t i) = 1 ∧
    (μ : Measure X) = ∑ i : Fin k, (t i : ℝ≥0∞) • Measure.dirac (p i)

lemma isFinitelySupportedProbMeasure_def (μ : ProbabilityMeasure X) :
    IsFinitelySupportedProbMeasure μ =
      (∃ (k : ℕ) (t : Fin k → ℝ≥0) (p : Fin k → X),
        (∀ i : Fin k, 0 < t i) ∧ (∑ i : Fin k, t i) = 1 ∧
        (μ : Measure X) = ∑ i : Fin k, (t i : ℝ≥0∞) • Measure.dirac (p i)) := rfl

@[simp, grind =]
lemma isFinitelySupportedProbMeasure_iff {μ : ProbabilityMeasure X} :
    IsFinitelySupportedProbMeasure μ ↔
      ∃ (k : ℕ) (t : Fin k → ℝ≥0) (p : Fin k → X),
        (∀ i : Fin k, 0 < t i) ∧ (∑ i : Fin k, t i) = 1 ∧
        (μ : Measure X) = ∑ i : Fin k, (t i : ℝ≥0∞) • Measure.dirac (p i) := Iff.rfl

/-- Every Dirac probability measure `diracProba p` is finitely supported ($k = 1, t_0 = 1$). -/
theorem isFinitelySupportedProbMeasure_diracProba (p : X) :
    IsFinitelySupportedProbMeasure (diracProba p) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ p, fun _ ↦ zero_lt_one, by simp, ?_⟩
  simp [diracProba]

variable (X) in
/-- The set $\mathcal{M}_{fs}(X)$ of finitely supported Borel probability measures on `X`. -/
def finitelySupportedMeasures : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | IsFinitelySupportedProbMeasure μ}

variable (X) in
lemma finitelySupportedMeasures_def :
    finitelySupportedMeasures X =
      {μ : ProbabilityMeasure X | IsFinitelySupportedProbMeasure μ} := rfl

@[simp, grind =]
lemma mem_finitelySupportedMeasures_iff {μ : ProbabilityMeasure X} :
    μ ∈ finitelySupportedMeasures X ↔ IsFinitelySupportedProbMeasure μ := Iff.rfl

/-- Downward closure ($\prec$-invariance) of a set `ℳ : Set (ProbabilityMeasure X)` under
measure-theoretic absolute continuity `μ ≪ ν`. -/
def IsACInvariant (ℳ : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃ν μ : ProbabilityMeasure X⦄, ν ∈ ℳ → (μ : Measure X) ≪ (ν : Measure X) → μ ∈ ℳ

lemma isACInvariant_def (ℳ : Set (ProbabilityMeasure X)) :
    IsACInvariant ℳ =
      (∀ ⦃ν μ : ProbabilityMeasure X⦄, ν ∈ ℳ → (μ : Measure X) ≪ (ν : Measure X) → μ ∈ ℳ) := rfl

@[simp, grind =]
lemma isACInvariant_iff {ℳ : Set (ProbabilityMeasure X)} :
    IsACInvariant ℳ ↔
      ∀ ⦃ν μ : ProbabilityMeasure X⦄, ν ∈ ℳ → (μ : Measure X) ≪ (ν : Measure X) → μ ∈ ℳ := Iff.rfl

/-- Convex combination $t \mu + (1 - t) \nu$ of probability measures `μ ν : ProbabilityMeasure X`
for $t \in [0, 1]$ (`ht₀ : 0 ≤ t`, `ht₁ : t ≤ 1`). -/
noncomputable def probConvexComb (μ ν : ProbabilityMeasure X) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal t • (μ : Measure X) + ENNReal.ofReal (1 - t) • (ν : Measure X), by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht₀ (sub_nonneg.mpr ht₁), add_sub_cancel, ENNReal.ofReal_one]⟩

lemma probConvexComb_def (μ ν : ProbabilityMeasure X) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (probConvexComb μ ν ht₀ ht₁ : Measure X) =
      ENNReal.ofReal t • (μ : Measure X) + ENNReal.ofReal (1 - t) • (ν : Measure X) := rfl

@[simp, grind =]
lemma toMeasure_probConvexComb (μ ν : ProbabilityMeasure X) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (probConvexComb μ ν ht₀ ht₁ : Measure X) =
      ENNReal.ofReal t • (μ : Measure X) + ENNReal.ofReal (1 - t) • (ν : Measure X) := rfl

/-- Real measure of a set under the probability-measure convex combination
`probConvexComb μ ν ht₀ ht₁`. -/
lemma measureReal_probConvexComb_apply (μ ν : ProbabilityMeasure X) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (s : Set X) :
    (probConvexComb μ ν ht₀ ht₁ : Measure X).real s =
      t * (μ : Measure X).real s + (1 - t) * (ν : Measure X).real s := by
  have h1 : ENNReal.ofReal t * (μ : Measure X) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h2 : ENNReal.ofReal (1 - t) * (ν : Measure X) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simp only [Measure.real, toMeasure_probConvexComb, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht₀, ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁)]

/-- Convexity of a subset `ℳ : Set (ProbabilityMeasure X)` under probability-measure convex
combinations $t \mu + (1 - t) \nu$ for $0 \le t \le 1$. -/
def IsMeasureConvex (ℳ : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ ℳ → ν ∈ ℳ →
    ∀ ⦃t : ℝ⦄ (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1), probConvexComb μ ν ht₀ ht₁ ∈ ℳ

lemma isMeasureConvex_def (ℳ : Set (ProbabilityMeasure X)) :
    IsMeasureConvex ℳ =
      (∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ ℳ → ν ∈ ℳ →
        ∀ ⦃t : ℝ⦄ (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1), probConvexComb μ ν ht₀ ht₁ ∈ ℳ) := rfl

@[simp, grind =]
lemma isMeasureConvex_iff {ℳ : Set (ProbabilityMeasure X)} :
    IsMeasureConvex ℳ ↔
      ∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ ℳ → ν ∈ ℳ →
        ∀ ⦃t : ℝ⦄ (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1), probConvexComb μ ν ht₀ ht₁ ∈ ℳ := Iff.rfl

end MeasureClasses

end Papers.arxiv_2510_22246
