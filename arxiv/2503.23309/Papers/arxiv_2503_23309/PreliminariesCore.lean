module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioan Trifoi, "Fixed points theorems for
   $b$-enriched multivalued nonexpansive mappings and *-$b$-enriched nonexpansive mappings",
   arXiv:2503.23309, https://arxiv.org/abs/2503.23309. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Topology.FixedPoint.Nadler
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Hilbert Tools, Best Approximation Operator, and Chebyshev Weak Properties

This module provides the auxiliary Hilbert-space affine square identity, hemicompactness, best
approximation operator $P_T$, selectors, and Chebyshev/weak convergence properties used in the
convergence theorems for $b$-enriched multivalued and \*-\(b\)-enriched nonexpansive mappings in
Ioan Trifoi, *"Fixed points theorems for $b$-enriched multivalued nonexpansive mappings and
\*-\(b\)-enriched nonexpansive mappings"* (`arXiv:2503.23309`), under standard Lean axioms.

## Main declarations

- `multivaluedFixedPtsOn`, `IsClosedBoundedValuedOn`, `IsCompactValuedOn`,
  `IsClosedConvexValuedOn`, `averagedSetMap`, `hausdorffDist_smul`,
  `hausdorffDist_smul_of_nonneg`, `hausdorffDist_add_eq_mul_averagedSetMap`: subset multivalued
  fixed-point loci, $CB(C)$, $K(C)$, $CC(C)$ carriers, averaged multivalued operators $T_\mu$,
  and Hausdorff scaling laws.
- `norm_combo_sq_hilbert`: Hilbert-space affine square identity `\label{lambdapatrate}`.
- `IsMultivaluedHemicompactOn`, `isMultivaluedHemicompactOn_of_isCompact`: hemicompactness of
  multivalued mappings.
- `bestApproxOp`, `multivaluedFixedPtsOn_bestApproxOp`, `infDist_averagedSetMap`,
  `bestApproxOp_averagedSetMap`: best approximation operator $P_T$ and covariance under $T_\mu$.
- `IsSingleSelectorOn`, `IsMultiSelectorOn`, `isMultiSelectorOn_bestApproxOp`: single-valued
  and multivalued selectors.
- `isChebyshev_of_reflexive_strictConvex`, `isChebyshev_of_isCompact_toWeakSpace`,
  `isBounded_and_norm_le_liminf_of_tendsto_weak`, `strictConvexSpace_of_uniformConvexSpace`,
  `uniformConvexSpace_of_hilbert`, `isChebyshev_of_uniformConvex`, `isChebyshev_of_hilbert`:
  Chebyshev properties of convex sets and weak convergence properties
  (`\label{lemma closed convex set Chebyshev}` and `\label{Banach Hilbert}`).

## Source correspondence

- `\label{lambdapatrate}`, `\label{lambdapatrate1}`: `norm_combo_sq_hilbert`
- Definition 3: `IsMultivaluedHemicompactOn`, `isMultivaluedHemicompactOn_of_isCompact`
- Definition 4: `NormedSpace.metricProjSet`, `NormedSpace.IsProximinal`, `NormedSpace.IsChebyshev`,
  `NormedSpace.chebyshevProj` (imported from `PaperLib.Analysis.Normed.BestApproximation`)
- Definition 5: `bestApproxOp`, `multivaluedFixedPtsOn_bestApproxOp`, `infDist_averagedSetMap`,
  `bestApproxOp_averagedSetMap`
- Definition 6: `IsSingleSelectorOn`, `IsMultiSelectorOn`, `isMultiSelectorOn_bestApproxOp`
- `\label{lemma closed convex set Chebyshev}`: `isChebyshev_of_reflexive_strictConvex`,
  `isChebyshev_of_isCompact_toWeakSpace`
- `\label{Banach Hilbert}`: `isBounded_and_norm_le_liminf_of_tendsto_weak`,
  `strictConvexSpace_of_uniformConvexSpace`, `uniformConvexSpace_of_hilbert`

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Set
open scoped NNReal Pointwise Topology

namespace Papers.arxiv_2503_23309

/-! ### Subset Multivalued Carriers and Averaged Set Maps -/

section SubsetMultivalued

/-- The set of fixed points of a multivalued mapping `T : X → Set X` belonging to `C ⊆ X`,
defined by `{x ∈ C | x ∈ T x}`. -/
def multivaluedFixedPtsOn {X : Type*} (C : Set X) (T : X → Set X) : Set X :=
  {x ∈ C | x ∈ T x}

/-- Definitional equality for `multivaluedFixedPtsOn`. -/
theorem multivaluedFixedPtsOn_def {X : Type*} (C : Set X) (T : X → Set X) :
    multivaluedFixedPtsOn C T = {x ∈ C | x ∈ T x} := rfl

/-- Membership characterization of `multivaluedFixedPtsOn`. -/
@[simp, grind =]
theorem mem_multivaluedFixedPtsOn_iff {X : Type*} {C : Set X} {T : X → Set X} {x : X} :
    x ∈ multivaluedFixedPtsOn C T ↔ x ∈ C ∧ x ∈ T x := Iff.rfl

/-- Every fixed point in `multivaluedFixedPtsOn C T` belongs to `C`. -/
theorem multivaluedFixedPtsOn_subset {X : Type*} (C : Set X) (T : X → Set X) :
    multivaluedFixedPtsOn C T ⊆ C := fun _ hx ↦ hx.1

/-- On `Set.univ`, `multivaluedFixedPtsOn` is the global multivalued fixed-point set. -/
@[simp]
theorem multivaluedFixedPtsOn_univ {X : Type*} (T : X → Set X) :
    multivaluedFixedPtsOn Set.univ T = {x | Function.IsMultivaluedFixedPt T x} := by
  ext x; simp [Function.isMultivaluedFixedPt_iff]

section ClosedBoundedValuedOn

variable {X : Type*} [PseudoMetricSpace X]

/-- A multivalued mapping `T : X → Set X` takes closed-bounded values on `C` (written
$T : C \to CB(C)$) if `T x ⊆ C` and `Metric.IsClosedBounded (T x)` for every `x ∈ C`. -/
def IsClosedBoundedValuedOn (C : Set X) (T : X → Set X) : Prop :=
  ∀ x ∈ C, T x ⊆ C ∧ Metric.IsClosedBounded (T x)

/-- Definitional equality for `IsClosedBoundedValuedOn`. -/
theorem isClosedBoundedValuedOn_def (C : Set X) (T : X → Set X) :
    IsClosedBoundedValuedOn C T = (∀ x ∈ C, T x ⊆ C ∧ Metric.IsClosedBounded (T x)) := rfl

/-- Characterization of `IsClosedBoundedValuedOn`. -/
@[simp, grind =]
theorem isClosedBoundedValuedOn_iff {C : Set X} {T : X → Set X} :
    IsClosedBoundedValuedOn C T ↔ ∀ x ∈ C, T x ⊆ C ∧ Metric.IsClosedBounded (T x) := Iff.rfl

/-- The image of `x ∈ C` under `T` is contained in `C` when `IsClosedBoundedValuedOn C T`. -/
theorem IsClosedBoundedValuedOn.subset {C : Set X} {T : X → Set X}
    (hT : IsClosedBoundedValuedOn C T) {x : X} (hx : x ∈ C) : T x ⊆ C := (hT x hx).1

/-- The image `T x` is closed and bounded for `x ∈ C` when `IsClosedBoundedValuedOn C T`. -/
theorem IsClosedBoundedValuedOn.isClosedBounded {C : Set X} {T : X → Set X}
    (hT : IsClosedBoundedValuedOn C T) {x : X} (hx : x ∈ C) :
    Metric.IsClosedBounded (T x) := (hT x hx).2

/-- The image `T x` is nonempty for `x ∈ C` when `IsClosedBoundedValuedOn C T`. -/
theorem IsClosedBoundedValuedOn.nonempty {C : Set X} {T : X → Set X}
    (hT : IsClosedBoundedValuedOn C T) {x : X} (hx : x ∈ C) : (T x).Nonempty :=
  (hT.isClosedBounded hx).nonempty

/-- The image `T x` is closed for `x ∈ C` when `IsClosedBoundedValuedOn C T`. -/
theorem IsClosedBoundedValuedOn.isClosed {C : Set X} {T : X → Set X}
    (hT : IsClosedBoundedValuedOn C T) {x : X} (hx : x ∈ C) : IsClosed (T x) :=
  (hT.isClosedBounded hx).isClosed

/-- The image `T x` is bounded for `x ∈ C` when `IsClosedBoundedValuedOn C T`. -/
theorem IsClosedBoundedValuedOn.isBounded {C : Set X} {T : X → Set X}
    (hT : IsClosedBoundedValuedOn C T) {x : X} (hx : x ∈ C) : Bornology.IsBounded (T x) :=
  (hT.isClosedBounded hx).isBounded

/-- On `Set.univ`, `IsClosedBoundedValuedOn` coincides with `Metric.IsClosedBoundedValued`. -/
theorem isClosedBoundedValuedOn_univ {T : X → Set X} :
    IsClosedBoundedValuedOn Set.univ T ↔ Metric.IsClosedBoundedValued T := by
  simp [isClosedBoundedValuedOn_iff, Metric.isClosedBoundedValued_iff]

end ClosedBoundedValuedOn

section CompactValuedOn

variable {X : Type*} [TopologicalSpace X]

/-- A multivalued mapping `T : X → Set X` takes compact values on `C` (written $T : C \to K(C)$)
if `T x ⊆ C`, `(T x).Nonempty`, and `IsCompact (T x)` for every `x ∈ C`. -/
def IsCompactValuedOn (C : Set X) (T : X → Set X) : Prop :=
  ∀ x ∈ C, T x ⊆ C ∧ (T x).Nonempty ∧ IsCompact (T x)

/-- Definitional equality for `IsCompactValuedOn`. -/
theorem isCompactValuedOn_def (C : Set X) (T : X → Set X) :
    IsCompactValuedOn C T = (∀ x ∈ C, T x ⊆ C ∧ (T x).Nonempty ∧ IsCompact (T x)) := rfl

/-- Characterization of `IsCompactValuedOn`. -/
@[simp, grind =]
theorem isCompactValuedOn_iff {C : Set X} {T : X → Set X} :
    IsCompactValuedOn C T ↔ ∀ x ∈ C, T x ⊆ C ∧ (T x).Nonempty ∧ IsCompact (T x) := Iff.rfl

/-- The image `T x` is contained in `C` for `x ∈ C` when `IsCompactValuedOn C T`. -/
theorem IsCompactValuedOn.subset {C : Set X} {T : X → Set X}
    (hT : IsCompactValuedOn C T) {x : X} (hx : x ∈ C) : T x ⊆ C := (hT x hx).1

/-- The image `T x` is nonempty for `x ∈ C` when `IsCompactValuedOn C T`. -/
theorem IsCompactValuedOn.nonempty {C : Set X} {T : X → Set X}
    (hT : IsCompactValuedOn C T) {x : X} (hx : x ∈ C) : (T x).Nonempty := (hT x hx).2.1

/-- The image `T x` is compact for `x ∈ C` when `IsCompactValuedOn C T`. -/
theorem IsCompactValuedOn.isCompact {C : Set X} {T : X → Set X}
    (hT : IsCompactValuedOn C T) {x : X} (hx : x ∈ C) : IsCompact (T x) := (hT x hx).2.2

/-- On `Set.univ`, `IsCompactValuedOn` coincides with `Metric.IsCompactValued`. -/
theorem isCompactValuedOn_univ {T : X → Set X} :
    IsCompactValuedOn Set.univ T ↔ Metric.IsCompactValued T := by
  simp [isCompactValuedOn_iff, Metric.isCompactValued_iff]

end CompactValuedOn

section CompactToClosedBoundedOn

variable {X : Type*} [PseudoMetricSpace X]

/-- On a Hausdorff pseudometric space, every compact-valued mapping on `C` is closed-bounded
valued on `C`. -/
theorem IsCompactValuedOn.isClosedBoundedValuedOn [T2Space X] {C : Set X} {T : X → Set X}
    (hT : IsCompactValuedOn C T) : IsClosedBoundedValuedOn C T :=
  fun _ hx ↦ ⟨hT.subset hx, (hT.isCompact hx).isClosedBounded (hT.nonempty hx)⟩

/-- When `C` is compact, every closed-bounded-valued mapping `T : C → CB(C)` is compact valued on
`C`. -/
theorem isCompactValuedOn_of_isCompact {C : Set X} (hC : IsCompact C) {T : X → Set X}
    (hT : IsClosedBoundedValuedOn C T) : IsCompactValuedOn C T :=
  fun _ hx ↦ ⟨hT.subset hx, hT.nonempty hx,
    hC.of_isClosed_subset (hT.isClosed hx) (hT.subset hx)⟩

end CompactToClosedBoundedOn

section ClosedConvexValuedOn

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A multivalued mapping `T : E → Set E` takes nonempty closed convex values on `C` (written
$T : C \to CC(C)$) if `T x ⊆ C`, `(T x).Nonempty`, `IsClosed (T x)`, and `Convex ℝ (T x)` for
every `x ∈ C`. -/
def IsClosedConvexValuedOn (C : Set E) (T : E → Set E) : Prop :=
  ∀ x ∈ C, T x ⊆ C ∧ (T x).Nonempty ∧ IsClosed (T x) ∧ Convex ℝ (T x)

/-- Definitional equality for `IsClosedConvexValuedOn`. -/
theorem isClosedConvexValuedOn_def (C : Set E) (T : E → Set E) :
    IsClosedConvexValuedOn C T =
      (∀ x ∈ C, T x ⊆ C ∧ (T x).Nonempty ∧ IsClosed (T x) ∧ Convex ℝ (T x)) := rfl

/-- Characterization of `IsClosedConvexValuedOn`. -/
@[simp, grind =]
theorem isClosedConvexValuedOn_iff {C : Set E} {T : E → Set E} :
    IsClosedConvexValuedOn C T ↔
      ∀ x ∈ C, T x ⊆ C ∧ (T x).Nonempty ∧ IsClosed (T x) ∧ Convex ℝ (T x) := Iff.rfl

/-- The image `T x` is contained in `C` for `x ∈ C` when `IsClosedConvexValuedOn C T`. -/
theorem IsClosedConvexValuedOn.subset {C : Set E} {T : E → Set E}
    (hT : IsClosedConvexValuedOn C T) {x : E} (hx : x ∈ C) : T x ⊆ C := (hT x hx).1

/-- The image `T x` is nonempty for `x ∈ C` when `IsClosedConvexValuedOn C T`. -/
theorem IsClosedConvexValuedOn.nonempty {C : Set E} {T : E → Set E}
    (hT : IsClosedConvexValuedOn C T) {x : E} (hx : x ∈ C) : (T x).Nonempty := (hT x hx).2.1

/-- The image `T x` is closed for `x ∈ C` when `IsClosedConvexValuedOn C T`. -/
theorem IsClosedConvexValuedOn.isClosed {C : Set E} {T : E → Set E}
    (hT : IsClosedConvexValuedOn C T) {x : E} (hx : x ∈ C) : IsClosed (T x) := (hT x hx).2.2.1

/-- The image `T x` is convex for `x ∈ C` when `IsClosedConvexValuedOn C T`. -/
theorem IsClosedConvexValuedOn.convex {C : Set E} {T : E → Set E}
    (hT : IsClosedConvexValuedOn C T) {x : E} (hx : x ∈ C) : Convex ℝ (T x) := (hT x hx).2.2.2

end ClosedConvexValuedOn

section AveragedSetMap

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The averaged multivalued mapping $T_\mu(x) = (1 - \mu) x + \mu T(x)$ for a scalar
$\mu \in \mathbb{R}$. -/
def averagedSetMap (μ : ℝ) (T : E → Set E) (x : E) : Set E :=
  (fun y ↦ (1 - μ) • x + μ • y) '' T x

/-- Definitional equality for `averagedSetMap`. -/
theorem averagedSetMap_def (μ : ℝ) (T : E → Set E) :
    averagedSetMap μ T = fun x ↦ (fun y ↦ (1 - μ) • x + μ • y) '' T x := rfl

/-- Pointwise formula for `averagedSetMap`. -/
@[simp, grind =]
theorem averagedSetMap_apply (μ : ℝ) (T : E → Set E) (x : E) :
    averagedSetMap μ T x = (fun y ↦ (1 - μ) • x + μ • y) '' T x := rfl

/-- Membership characterization of `averagedSetMap`. -/
theorem mem_averagedSetMap_iff {μ : ℝ} {T : E → Set E} {x z : E} :
    z ∈ averagedSetMap μ T x ↔ ∃ y ∈ T x, (1 - μ) • x + μ • y = z := Iff.rfl

/-- At $\mu = 1$, `averagedSetMap` equals `T`. -/
@[simp]
theorem averagedSetMap_one (T : E → Set E) : averagedSetMap 1 T = T := by
  ext x z; simp

/-- Iterated set-valued averaging composes multiplicatively: $(T_t)_s = T_{st}$. -/
@[simp]
theorem averagedSetMap_averagedSetMap (s t : ℝ) (T : E → Set E) :
    averagedSetMap s (averagedSetMap t T) = averagedSetMap (s * t) T := by
  ext x z
  simp only [averagedSetMap_apply, mem_image]
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by module⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(1 - t) • x + t • y, ⟨y, hy, rfl⟩, by module⟩

/-- `averagedSetMap μ T x` is nonempty if and only if `T x` is nonempty. -/
theorem nonempty_averagedSetMap_iff (μ : ℝ) (T : E → Set E) (x : E) :
    (averagedSetMap μ T x).Nonempty ↔ (T x).Nonempty := Set.image_nonempty

/-- `averagedSetMap` preserves convexity of values. -/
theorem convex_averagedSetMap {μ : ℝ} {T : E → Set E} {x : E} (hconv : Convex ℝ (T x)) :
    Convex ℝ (averagedSetMap μ T x) := by
  have himg : averagedSetMap μ T x = ((1 - μ) • x +ᵥ ·) '' (μ • T x) := by
    ext z
    simp only [averagedSetMap_apply, mem_image, mem_smul_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨μ • y, ⟨y, hy, rfl⟩, hyz⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyz⟩ ↦ ⟨y, hy, hyz⟩⟩
  rw [himg]
  exact (hconv.smul μ).vadd ((1 - μ) • x)

/-- If `C` is convex and `μ ∈ [0, 1]`, then `T x ⊆ C` implies `averagedSetMap μ T x ⊆ C`. -/
theorem averagedSetMap_subset_of_convex {C : Set E} (hC : Convex ℝ C) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) {T : E → Set E} {x : E} (hx : x ∈ C) (hTx : T x ⊆ C) :
    averagedSetMap μ T x ⊆ C := by
  rintro _ ⟨y, hy, rfl⟩
  exact hC hx (hTx hy) (sub_nonneg.mpr hμ.2) hμ.1 (sub_add_cancel 1 μ)

end VectorSpace

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousConstSMul ℝ E]

/-- `averagedSetMap` preserves compactness of values. -/
theorem isCompact_averagedSetMap {μ : ℝ} {T : E → Set E} {x : E} (hcpt : IsCompact (T x)) :
    IsCompact (averagedSetMap μ T x) :=
  hcpt.image (continuous_const.add (continuous_const_smul μ))

/-- When $\mu \ne 0$, `averagedSetMap` preserves closedness of values. -/
theorem isClosed_averagedSetMap {μ : ℝ} (hμ : μ ≠ 0) {T : E → Set E} {x : E}
    (hcl : IsClosed (T x)) : IsClosed (averagedSetMap μ T x) := by
  let e : E ≃ₜ E := (Homeomorph.smulOfNeZero μ hμ).trans (Homeomorph.addLeft ((1 - μ) • x))
  change IsClosed (e '' T x)
  exact e.isClosed_image.mpr hcl

/-- If `C` is convex and `μ ∈ [0, 1]`, then `IsCompactValuedOn C T` implies
`IsCompactValuedOn C (averagedSetMap μ T)`. -/
theorem isCompactValuedOn_averagedSetMap {C : Set E} (hC : Convex ℝ C) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) {T : E → Set E} (hT : IsCompactValuedOn C T) :
    IsCompactValuedOn C (averagedSetMap μ T) := fun _ hx ↦
  ⟨averagedSetMap_subset_of_convex hC hμ hx (hT.subset hx),
    (nonempty_averagedSetMap_iff _ _ _).mpr (hT.nonempty hx),
    isCompact_averagedSetMap (hT.isCompact hx)⟩

/-- If `C` is convex, `μ ∈ [0, 1]`, and `μ ≠ 0`, then `IsClosedConvexValuedOn C T` implies
`IsClosedConvexValuedOn C (averagedSetMap μ T)`. -/
theorem isClosedConvexValuedOn_averagedSetMap {C : Set E} (hC : Convex ℝ C) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hμ₀ : μ ≠ 0) {T : E → Set E}
    (hT : IsClosedConvexValuedOn C T) : IsClosedConvexValuedOn C (averagedSetMap μ T) :=
  fun _ hx ↦
    ⟨averagedSetMap_subset_of_convex hC hμ hx (hT.subset hx),
      (nonempty_averagedSetMap_iff _ _ _).mpr (hT.nonempty hx),
      isClosed_averagedSetMap hμ₀ (hT.isClosed hx),
      convex_averagedSetMap (hT.convex hx)⟩

end Topological

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `averagedSetMap` preserves boundedness of values. -/
theorem isBounded_averagedSetMap {μ : ℝ} {T : E → Set E} {x : E}
    (hbdd : Bornology.IsBounded (T x)) : Bornology.IsBounded (averagedSetMap μ T x) := by
  have himg : averagedSetMap μ T x = ((1 - μ) • x +ᵥ ·) '' (μ • T x) := by
    ext z
    simp only [averagedSetMap_apply, mem_image, mem_smul_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨μ • y, ⟨y, hy, rfl⟩, hyz⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyz⟩ ↦ ⟨y, hy, hyz⟩⟩
  rw [himg]
  exact ((hbdd.smul₀ μ).vadd ((1 - μ) • x))

/-- When $\mu \ne 0$, `averagedSetMap` preserves closed-boundedness of values. -/
theorem isClosedBounded_averagedSetMap {μ : ℝ} (hμ : μ ≠ 0) {T : E → Set E} {x : E}
    (hcb : Metric.IsClosedBounded (T x)) : Metric.IsClosedBounded (averagedSetMap μ T x) :=
  Metric.isClosedBounded_iff.mpr
    ⟨(nonempty_averagedSetMap_iff μ T x).mpr hcb.nonempty,
      isClosed_averagedSetMap hμ hcb.isClosed, isBounded_averagedSetMap hcb.isBounded⟩

/-- If `C` is convex, `μ ∈ [0, 1]`, and `μ ≠ 0`, then `IsClosedBoundedValuedOn C T` implies
`IsClosedBoundedValuedOn C (averagedSetMap μ T)`. -/
theorem isClosedBoundedValuedOn_averagedSetMap {C : Set E} (hC : Convex ℝ C) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hμ₀ : μ ≠ 0) {T : E → Set E}
    (hT : IsClosedBoundedValuedOn C T) : IsClosedBoundedValuedOn C (averagedSetMap μ T) :=
  fun _ hx ↦ ⟨averagedSetMap_subset_of_convex hC hμ hx (hT.subset hx),
    isClosedBounded_averagedSetMap hμ₀ (hT.isClosedBounded hx)⟩

/-- Scaling of extended Hausdorff distance under nonzero scalar multiplication. -/
theorem hausdorffEDist_smul₀ {c : ℝ} (hc : c ≠ 0) (s t : Set E) :
    Metric.hausdorffEDist ((c • ·) '' s) ((c • ·) '' t) =
      ‖c‖₊ • Metric.hausdorffEDist s t := by
  rw [Metric.hausdorffEDist_def, Metric.hausdorffEDist_def]
  have hs : ∀ u v : Set E, ⨆ x ∈ c • u, Metric.infEDist x (c • v) =
      (‖c‖₊ : ENNReal) * ⨆ x ∈ u, Metric.infEDist x v := fun u v ↦ by
    rw [← Set.image_smul, iSup_image, ENNReal.mul_iSup]
    refine iSup_congr fun x ↦ ?_
    by_cases hx : x ∈ u
    · simp only [hx, iSup_pos, infEDist_smul₀ hc, ENNReal.smul_def, smul_eq_mul]
    · simp only [hx, iSup_false, bot_eq_zero, mul_zero]
  rw [Set.image_smul, Set.image_smul, hs s t, hs t s,
    ← mul_max_of_nonneg _ _ (by positivity), ENNReal.smul_def, smul_eq_mul]

/-- Scaling of Pompeiu--Hausdorff distance under scalar multiplication. -/
theorem hausdorffDist_smul (c : ℝ) (s t : Set E) :
    Metric.hausdorffDist ((c • ·) '' s) ((c • ·) '' t) = ‖c‖ * Metric.hausdorffDist s t := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    have h0s : ((0 : ℝ) • ·) '' s = {(0 : E)} := by
      ext z
      simp only [mem_image, zero_smul, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hs.some, hs.some_mem, h.symm⟩⟩
    have h0t : ((0 : ℝ) • ·) '' t = {(0 : E)} := by
      ext z
      simp only [mem_image, zero_smul, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨ht.some, ht.some_mem, h.symm⟩⟩
    rw [h0s, h0t]
    simp
  · rw [Metric.hausdorffDist, hausdorffEDist_smul₀ hc, ENNReal.toReal_smul,
      NNReal.smul_def, coe_nnNorm, smul_eq_mul, Metric.hausdorffDist]

/-- Scaling of Pompeiu--Hausdorff distance under nonnegative scalar multiplication. -/
theorem hausdorffDist_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (s t : Set E) :
    Metric.hausdorffDist ((c • ·) '' s) ((c • ·) '' t) = c * Metric.hausdorffDist s t := by
  rw [hausdorffDist_smul, Real.norm_of_nonneg hc]

/-- Scaling and translation formula for Pompeiu--Hausdorff distance: for $0 < c$,
$H(a + c S, a' + c T) = c \, H(c^{-1} a + S, c^{-1} a' + T)$. -/
theorem hausdorffDist_add_smul {c : ℝ} (hc : 0 < c) (a a' : E) (s t : Set E) :
    Metric.hausdorffDist ((fun z ↦ a + c • z) '' s) ((fun z ↦ a' + c • z) '' t) =
      c * Metric.hausdorffDist ((fun z ↦ c⁻¹ • a + z) '' s) ((fun z ↦ c⁻¹ • a' + z) '' t) := by
  have hs : (fun z ↦ a + c • z) '' s = (c • ·) '' ((fun z ↦ c⁻¹ • a + z) '' s) := by
    ext w
    simp only [mem_image, exists_exists_and_eq_and, smul_add, smul_inv_smul₀ hc.ne']
  have ht : (fun z ↦ a' + c • z) '' t = (c • ·) '' ((fun z ↦ c⁻¹ • a' + z) '' t) := by
    ext w
    simp only [mem_image, exists_exists_and_eq_and, smul_add, smul_inv_smul₀ hc.ne']
  rw [hs, ht, hausdorffDist_smul_of_nonneg hc.le]

/-- Exact Pompeiu--Hausdorff relation between $b$-enriched translates and the averaged map
$T_{1/(b+1)}$ for $b \ge 0$. -/
theorem hausdorffDist_add_eq_mul_averagedSetMap {b : ℝ} (hb : 0 ≤ b) (T : E → Set E) (x y : E) :
    Metric.hausdorffDist ((fun u ↦ b • x + u) '' T x) ((fun v ↦ b • y + v) '' T y) =
      (b + 1) * Metric.hausdorffDist
        (averagedSetMap (1 / (b + 1)) T x) (averagedSetMap (1 / (b + 1)) T y) := by
  have hb1 : 0 < b + 1 := by linarith
  have hμ : (1 / (b + 1)) * b = 1 - 1 / (b + 1) := by field_simp; ring
  have hx : averagedSetMap (1 / (b + 1)) T x =
      ((1 / (b + 1)) • ·) '' ((fun u ↦ b • x + u) '' T x) := by
    ext w
    simp only [averagedSetMap_apply, mem_image, exists_exists_and_eq_and, smul_add, smul_smul, hμ]
  have hy : averagedSetMap (1 / (b + 1)) T y =
      ((1 / (b + 1)) • ·) '' ((fun v ↦ b • y + v) '' T y) := by
    ext w
    simp only [averagedSetMap_apply, mem_image, exists_exists_and_eq_and, smul_add, smul_smul, hμ]
  rw [hx, hy, hausdorffDist_smul_of_nonneg (by positivity)]
  field_simp

end Seminormed

end AveragedSetMap

end SubsetMultivalued

/-! ### Hilbert Affine Square Identity, Hemicompactness, Best Approximation, and Selectors -/

section HilbertAndMultivaluedTools

section HilbertSquare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space, every affine combination $t x + (1 - t) y$ satisfies
$\|t x + (1 - t) y\|^2 = t \|x\|^2 + (1 - t) \|y\|^2 - t (1 - t) \|x - y\|^2$. -/
theorem norm_combo_sq_hilbert (x y : H) (t : ℝ) :
    ‖t • x + (1 - t) • y‖ ^ 2 =
      t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  have h := norm_combo_sq (1 - t) x y
  simpa [sub_sub_cancel, mul_comm (1 - t) t] using h

end HilbertSquare

section Hemicompact

variable {X : Type*} [PseudoMetricSpace X]

/-- A multivalued mapping `T : X → Set X` is hemicompact on `C ⊆ X` if every sequence `x : ℕ → X`
in `C` satisfying `Metric.infDist (x n) (T (x n)) → 0` admits a subsequence converging to a point
in `C`. -/
def IsMultivaluedHemicompactOn (C : Set X) (T : X → Set X) : Prop :=
  ∀ x : ℕ → X, (∀ n, x n ∈ C) →
    Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) →
    ∃ q ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds q)

/-- Definitional equality for `IsMultivaluedHemicompactOn`. -/
theorem isMultivaluedHemicompactOn_def (C : Set X) (T : X → Set X) :
    IsMultivaluedHemicompactOn C T =
      (∀ x : ℕ → X, (∀ n, x n ∈ C) →
        Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) →
        ∃ q ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds q)) := rfl

/-- Characterization of `IsMultivaluedHemicompactOn`. -/
@[simp, grind =]
theorem isMultivaluedHemicompactOn_iff {C : Set X} {T : X → Set X} :
    IsMultivaluedHemicompactOn C T ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ C) →
        Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) →
        ∃ q ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds q) := Iff.rfl

/-- Every multivalued mapping on a compact subset `K ⊆ X` is hemicompact on `K`. -/
theorem isMultivaluedHemicompactOn_of_isCompact {K : Set X} (hK : IsCompact K)
    (T : X → Set X) : IsMultivaluedHemicompactOn K T :=
  fun _ hx _ ↦ hK.tendsto_subseq hx

end Hemicompact

section BestApproximationOp

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The best approximation operator $P_T(x) = \{u \in T(x) \mid d(x, u) = d(x, T(x))\}$ of a
multivalued mapping `T : X → Set X`. -/
def bestApproxOp (T : X → Set X) (x : X) : Set X :=
  NormedSpace.metricProjSet (T x) x

/-- Definitional equality for `bestApproxOp`. -/
theorem bestApproxOp_def (T : X → Set X) :
    bestApproxOp T = fun x ↦ NormedSpace.metricProjSet (T x) x := rfl

/-- Pointwise formula for `bestApproxOp`. -/
@[simp, grind =]
theorem bestApproxOp_apply (T : X → Set X) (x : X) :
    bestApproxOp T x = NormedSpace.metricProjSet (T x) x := rfl

/-- Membership characterization of `bestApproxOp`. -/
@[grind =]
theorem mem_bestApproxOp_iff {T : X → Set X} {x y : X} :
    y ∈ bestApproxOp T x ↔ y ∈ T x ∧ dist x y = Metric.infDist x (T x) :=
  NormedSpace.mem_metricProjSet_iff

/-- Every element of `bestApproxOp T x` belongs to `T x`. -/
theorem bestApproxOp_subset (T : X → Set X) (x : X) : bestApproxOp T x ⊆ T x :=
  NormedSpace.metricProjSet_subset (T x) x

/-- Pointwise fixed-point equivalence between `bestApproxOp T` and `T`: `x ∈ bestApproxOp T x`
if and only if `x ∈ T x`. -/
theorem mem_bestApproxOp_self_iff (T : X → Set X) (x : X) :
    x ∈ bestApproxOp T x ↔ x ∈ T x := by
  rw [mem_bestApproxOp_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [Metric.infDist_zero_of_mem h]⟩⟩

/-- For any subset `C` and multivalued mapping `T`, the fixed-point set of `bestApproxOp T` on
`C` equals that of `T`. -/
theorem multivaluedFixedPtsOn_bestApproxOp (C : Set X) (T : X → Set X) :
    multivaluedFixedPtsOn C (bestApproxOp T) = multivaluedFixedPtsOn C T := by
  ext x
  simp only [mem_multivaluedFixedPtsOn_iff, mem_bestApproxOp_self_iff]

end PseudoMetric

section NormedScaling

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distance from `x` to the averaged image `averagedSetMap μ T x` scales by `μ` for `0 ≤ μ`. -/
theorem infDist_averagedSetMap {μ : ℝ} (hμ : 0 ≤ μ) (T : E → Set E) (x : E) :
    Metric.infDist x (averagedSetMap μ T x) = μ * Metric.infDist x (T x) := by
  have himg : averagedSetMap μ T x = ((1 - μ) • x +ᵥ ·) '' (μ • T x) := by
    ext z
    simp only [averagedSetMap_apply, mem_image, mem_smul_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨μ • y, ⟨y, hy, rfl⟩, hyz⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyz⟩ ↦ ⟨y, hy, hyz⟩⟩
  have hx : x = (1 - μ) • x +ᵥ (μ • x) := by
    rw [vadd_eq_add]; module
  rw [himg]
  nth_rw 1 [hx]
  rw [Metric.infDist_image (isometry_vadd E ((1 - μ) • x)), infDist_smul₀,
    Real.norm_of_nonneg hμ]

/-- Exact covariance of the best approximation operator under `averagedSetMap` for $\mu > 0$:
`bestApproxOp (averagedSetMap μ T) x = averagedSetMap μ (bestApproxOp T) x`. -/
theorem bestApproxOp_averagedSetMap {μ : ℝ} (hμ : 0 < μ) (T : E → Set E) (x : E) :
    bestApproxOp (averagedSetMap μ T) x = averagedSetMap μ (bestApproxOp T) x := by
  ext z
  simp only [mem_bestApproxOp_iff, averagedSetMap_apply, mem_image]
  have hinf := infDist_averagedSetMap hμ.le T x
  rw [averagedSetMap_apply] at hinf
  have hdist : ∀ y : E, dist x ((1 - μ) • x + μ • y) = μ * dist x y := fun y ↦ by
    have hsub : x - ((1 - μ) • x + μ • y) = μ • (x - y) := by module
    rw [dist_eq_norm, hsub, norm_smul_of_nonneg hμ.le, dist_eq_norm]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hd⟩
    rw [hdist, hinf] at hd
    exact ⟨y, ⟨hy, mul_left_cancel₀ hμ.ne' hd⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rw [hdist, hinf, hd]⟩

end NormedScaling

end BestApproximationOp

section Selectors

variable {X : Type*}

/-- A single-valued mapping `f : X → X` is a selector of `T : X → Set X` on `C` if
`f x ∈ T x` for every `x ∈ C`. -/
def IsSingleSelectorOn (C : Set X) (T : X → Set X) (f : X → X) : Prop :=
  ∀ x ∈ C, f x ∈ T x

/-- Definitional equality for `IsSingleSelectorOn`. -/
theorem isSingleSelectorOn_def (C : Set X) (T : X → Set X) (f : X → X) :
    IsSingleSelectorOn C T f = (∀ x ∈ C, f x ∈ T x) := rfl

/-- Characterization of `IsSingleSelectorOn`. -/
@[simp, grind =]
theorem isSingleSelectorOn_iff {C : Set X} {T : X → Set X} {f : X → X} :
    IsSingleSelectorOn C T f ↔ ∀ x ∈ C, f x ∈ T x := Iff.rfl

/-- A multivalued mapping `F : X → Set X` is a multivalued selector of `T : X → Set X` on `C`
if `F x ⊆ T x` for every `x ∈ C`. -/
def IsMultiSelectorOn (C : Set X) (T F : X → Set X) : Prop :=
  ∀ x ∈ C, F x ⊆ T x

/-- Definitional equality for `IsMultiSelectorOn`. -/
theorem isMultiSelectorOn_def (C : Set X) (T F : X → Set X) :
    IsMultiSelectorOn C T F = (∀ x ∈ C, F x ⊆ T x) := rfl

/-- Characterization of `IsMultiSelectorOn`. -/
@[simp, grind =]
theorem isMultiSelectorOn_iff {C : Set X} {T F : X → Set X} :
    IsMultiSelectorOn C T F ↔ ∀ x ∈ C, F x ⊆ T x := Iff.rfl

/-- The best approximation operator `bestApproxOp T` is a multivalued selector of `T`. -/
theorem isMultiSelectorOn_bestApproxOp [PseudoMetricSpace X] (C : Set X) (T : X → Set X) :
    IsMultiSelectorOn C T (bestApproxOp T) :=
  fun x _ ↦ bestApproxOp_subset T x

end Selectors

end HilbertAndMultivaluedTools

/-! ### Chebyshev Sets and Weak Convergence Properties -/

section ChebyshevAndWeakProperties

section StrictlyConvexReflexiveOrWeakCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section StrictConvex

variable [StrictConvexSpace ℝ E]

/-- Every nonempty closed convex subset of a strictly convex reflexive real Banach space is a
Chebyshev set. -/
theorem isChebyshev_of_reflexive_strictConvex
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) :
    NormedSpace.IsChebyshev C :=
  NormedSpace.isChebyshev_of_surjective_inclusionInDoubleDual hE hCne hCcl hCconv

/-- In any strictly convex real normed space `E`, every nonempty convex weakly compact subset `K`
is a Chebyshev set (without requiring reflexivity of `E`). -/
theorem isChebyshev_of_isCompact_toWeakSpace {K : Set E} (hKne : K.Nonempty)
    (hKconv : Convex ℝ K) (hKwc : IsCompact (toWeakSpace ℝ E '' K)) :
    NormedSpace.IsChebyshev K := by
  have hKcl : IsClosed K := by
    have hpre : K = (toWeakSpaceCLM ℝ E) ⁻¹' (toWeakSpace ℝ E '' K) := by
      ext z
      simp [toWeakSpaceCLM_eq_toWeakSpace, (toWeakSpace ℝ E).injective.eq_iff]
    rw [hpre]
    exact hKwc.isClosed.preimage (toWeakSpaceCLM ℝ E).continuous
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' ℝ
  refine (NormedSpace.isChebyshev_iff_isProximinal_of_convex hKconv).mpr fun x ↦ ?_
  let A : ℕ → Set E := fun n ↦ K ∩ Metric.closedBall x (Metric.infDist x K + 1 / ((n : ℝ) + 1))
  have hA_ne : ∀ n, (A n).Nonempty := fun n ↦ by
    obtain ⟨y, hyK, hy⟩ := (Metric.infDist_lt_iff hKne).mp
      (lt_add_of_pos_right (Metric.infDist x K) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨y, hyK, Metric.mem_closedBall'.mpr hy.le⟩
  have hA_wcl : ∀ n, IsClosed (toWeakSpace ℝ E '' A n) := fun n ↦ by
    have hcl : IsClosed (A n) := hKcl.inter Metric.isClosed_closedBall
    have hcv : Convex ℝ (A n) := hKconv.inter (convex_closedBall x _)
    have heq : toWeakSpace ℝ E '' A n = closure (toWeakSpace ℝ E '' A n) := by
      rw [← hcv.toWeakSpace_closure ℝ, hcl.closure_eq]
    rw [heq]
    exact isClosed_closure
  have hA_cpt0 : IsCompact (toWeakSpace ℝ E '' A 0) :=
    hKwc.of_isClosed_subset (hA_wcl 0) (Set.image_mono Set.inter_subset_left)
  have hA_anti : ∀ n, toWeakSpace ℝ E '' A (n + 1) ⊆ toWeakSpace ℝ E '' A n := fun n ↦ by
    refine Set.image_mono (Set.inter_subset_inter_right K (Metric.closedBall_subset_closedBall ?_))
    gcongr
    exact Nat.le_succ n
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ toWeakSpace ℝ E '' A n) hA_anti (fun n ↦ (hA_ne n).image _) hA_cpt0 hA_wcl
  rw [Set.mem_iInter] at hw
  let y : E := (toWeakSpace ℝ E).symm w
  have hyA : ∀ n, y ∈ A n := fun n ↦ by
    obtain ⟨z, hz, hzw⟩ := hw n
    have hzy : z = y := by simpa [y] using congrArg (toWeakSpace ℝ E).symm hzw
    rwa [← hzy]
  refine ⟨y, (hyA 0).1, le_antisymm ?_ (Metric.infDist_le_dist_of_mem (hyA 0).1)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hyn : dist x y ≤ Metric.infDist x K + 1 / ((n : ℝ) + 1) := by
    simpa [Metric.mem_closedBall, dist_comm] using (hyA n).2
  linarith

end StrictConvex

/-- Any weakly convergent sequence `(x n)` in a real normed space `E` is norm bounded and
satisfies weak lower semicontinuity of the norm: `‖a‖ ≤ Filter.liminf (fun n ↦ ‖x n‖) atTop`. -/
theorem isBounded_and_norm_le_liminf_of_tendsto_weak {x : ℕ → E} {a : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (nhds (toWeakSpace ℝ E a))) :
    IsBounded (range x) ∧ ‖a‖ ≤ Filter.liminf (fun n ↦ ‖x n‖) atTop := by
  have hbdd : IsBounded (range x) := hx.isBounded_range_of_toWeakSpace
  refine ⟨hbdd, ?_⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hbu : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖) :=
    isBoundedUnder_of ⟨M, fun n ↦ hM (x n) (mem_range_self n)⟩
  have hbl : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n‖) :=
    isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg (x n)⟩
  obtain ⟨g, hg_norm, hga⟩ := exists_dual_vector'' ℝ a
  let eval_g : WeakSpace ℝ E → ℝ := WeakBilin.eval (topDualPairing ℝ E).flip g
  have heval_cont : Continuous eval_g := WeakBilin.eval_continuous (topDualPairing ℝ E).flip g
  have hgtend : Tendsto (fun n ↦ g (x n)) atTop (nhds ‖a‖) := by
    have ht : Tendsto (fun n ↦ eval_g (toWeakSpace ℝ E (x n))) atTop
        (nhds (eval_g (toWeakSpace ℝ E a))) :=
      heval_cont.continuousAt.tendsto.comp hx
    have hev : ∀ u : E, eval_g (toWeakSpace ℝ E u) = g u := fun _ ↦ rfl
    have hga' : g a = ‖a‖ := by simpa using hga
    simpa only [hev, hga'] using ht
  rw [Filter.le_liminf_iff hbu.isCoboundedUnder_ge hbl]
  intro b hb
  filter_upwards [hgtend.eventually (lt_mem_nhds hb)] with n hn
  have hle : g (x n) ≤ ‖x n‖ := by
    calc g (x n) ≤ |g (x n)| := le_abs_self _
      _ = ‖g (x n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ * ‖x n‖ := g.le_opNorm (x n)
      _ ≤ 1 * ‖x n‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = ‖x n‖ := one_mul _
  exact hn.trans_le hle

end StrictlyConvexReflexiveOrWeakCompact

section UniformAndHilbert

/-- Every uniformly convex real normed space is strictly convex. -/
theorem strictConvexSpace_of_uniformConvexSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] : StrictConvexSpace ℝ E :=
  inferInstance

/-- Every real inner product space (in particular, every Hilbert space) is uniformly convex. -/
theorem uniformConvexSpace_of_hilbert (H : Type*) [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] : UniformConvexSpace H :=
  inferInstance

/-- Every nonempty closed convex subset of a uniformly convex real Banach space is a Chebyshev
set. -/
theorem isChebyshev_of_uniformConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] [CompleteSpace E] {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) : NormedSpace.IsChebyshev C :=
  isChebyshev_of_reflexive_strictConvex
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hCne hCcl hCconv

/-- Every nonempty closed convex subset of a real Hilbert space is a Chebyshev set. -/
theorem isChebyshev_of_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) :
    NormedSpace.IsChebyshev C :=
  isChebyshev_of_uniformConvex hCne hCcl hCconv

end UniformAndHilbert

end ChebyshevAndWeakProperties

end Papers.arxiv_2503_23309
