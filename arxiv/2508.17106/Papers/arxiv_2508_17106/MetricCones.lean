/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Superposition Property in Metric Spaces via Comparison with Cones

Formalization of Section 4 of Qing Liu, Juan J. Manfredi, and Xiaodan Zhou,
*Superposition Property in Disjoint Variables for the Infinity Laplace Equation*
(`arXiv:2508.17106v2`, `2509010Revision.tex`, lines 643--750):

1. Geodesic and properness permanence for `Metric.ProdL1`, `Metric.ProdL2`, and
   `Metric.ScaledMetric` (`properSpace_prodL1`, `isGeodesicSpace_prodL1`, `properSpace_prodL2`,
   `isGeodesicSpace_prodL2`, `isGeodesicSpace_scaledMetric`), with scoped instances on those
   imported metric wrappers.
2. Local upper boundedness (`IsLocallyBoundedAboveOn`) and comparison with cones from above, from
   below, and from both sides (`SatisfiesComparisonWithConesAboveOn`,
   `SatisfiesComparisonWithConesBelowOn`, `SatisfiesComparisonWithConesOn`, Definition 2).
3. Disjoint-variable superposition for comparison with cones on `Metric.ProdL1` (Theorem 3):
`comparisonWithConesAbove_prodL1`,
   `comparisonWithConesBelow_prodL1`, and `comparisonWithConesOn_prodL1` strictly generalize the
   proper geodesic statement by dropping unused geodesic assumptions while covering all three
   cases at the cone vertex (matching the `v2` proof at lines 722--744).
4. Supplementary scaled $\ell^2 \to \ell^1$ comparison results
   (`comparisonWithConesAbove_prodL1_of_scaled_prodL2`,
   `comparisonWithConesBelow_prodL1_of_scaled_prodL2`,
   `comparisonWithConesOn_prodL1_of_scaled_prodL2`), treating both interior and
   coordinate-aligned cases of `z₀ ≠ zHat` (in `v2`, lines 747--750 discuss the $\ell^2$ open
   status while the scaled $\ell^2 \to \ell^1$ discussion at lines 752--774 is inside
   `\begin{comment}`).
5. Non-degenerate cone-comparison helpers and joint non-vacuity witnesses
   (`satisfiesComparisonWithConesAboveOn_continuousLinearMap`,
   `satisfiesComparisonWithConesOn_continuousLinearMap`,
   `satisfiesComparisonWithConesOn_comp_isometryEquiv`,
   `satisfiesComparisonWithConesOn_witness`, `comparisonWithConesOn_prodL1_witness`,
   `comparisonWithConesOn_prodL1_of_scaled_prodL2_witness`).

## Main declarations

* `properSpace_prodL1`, `isGeodesicSegment_prodL1`, `isGeodesicSpace_prodL1`,
  `properSpace_prodL2`, `isGeodesicSegment_prodL2`, `isGeodesicSpace_prodL2`,
  `isGeodesicSegment_scaledMetric`, `isGeodesicSpace_scaledMetric`.
* `IsLocallyBoundedAboveOn`, `SatisfiesComparisonWithConesAboveOn`,
  `SatisfiesComparisonWithConesBelowOn`, `SatisfiesComparisonWithConesOn`.
* `comparisonWithConesAbove_prodL1`, `comparisonWithConesBelow_prodL1`,
  `comparisonWithConesOn_prodL1`.
* `comparisonWithConesAbove_prodL1_of_scaled_prodL2`,
  `comparisonWithConesBelow_prodL1_of_scaled_prodL2`,
  `comparisonWithConesOn_prodL1_of_scaled_prodL2`.
* `satisfiesComparisonWithConesAboveOn_continuousLinearMap`,
  `satisfiesComparisonWithConesOn_continuousLinearMap`,
  `satisfiesComparisonWithConesOn_comp_isometryEquiv`,
  `satisfiesComparisonWithConesOn_witness`, `comparisonWithConesOn_prodL1_witness`,
  `comparisonWithConesOn_prodL1_of_scaled_prodL2_witness`.

## Source correspondence (`2509010Revision.tex`, Section 4)

* Definition 2 (`\label{def cpc}`, lines 651--669): `IsLocallyBoundedAboveOn`,
  `SatisfiesComparisonWithConesAboveOn`, `SatisfiesComparisonWithConesBelowOn`,
  `SatisfiesComparisonWithConesOn`.
* Theorem 3 (`\label{thm superposition1}`, lines 698--744): `comparisonWithConesAbove_prodL1`,
  `comparisonWithConesBelow_prodL1`, `comparisonWithConesOn_prodL1`.
* Supplementary scaled $\ell^2 \to \ell^1$ comparison results (complementing lines 747--750 on
  the $\ell^2$ open status; scaled discussion inside `\begin{comment}` at lines 752--774):
  `comparisonWithConesAbove_prodL1_of_scaled_prodL2`,
  `comparisonWithConesBelow_prodL1_of_scaled_prodL2`,
  `comparisonWithConesOn_prodL1_of_scaled_prodL2`.

## Formalization Notes

None. (In `v2`, the authors fixed Theorem 3's slice proof at `2509010Revision.tex:722-744`,
and the scaled $\ell^2 \to \ell^1$ theorems above are supplementary results also handling the
coordinate-aligned cases `x₀ = xHat` and `y₀ = yHat`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Bornology Filter Metric Set Topology
open scoped NNReal

/-! ### Section 1: Product and Scaled Proper Geodesic Spaces -/

section ProductAndScaledSpaces

/-- Binary $\ell^1$-product of proper pseudometric spaces is a proper space. -/
theorem properSpace_prodL1 {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y] :
    ProperSpace (Metric.ProdL1 X Y) :=
  Metric.ProdL1.instProperSpace

/-- Scoped proper space instance on `Metric.ProdL1 X Y`. -/
scoped instance instProperSpaceProdL1 {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y] :
    ProperSpace (Metric.ProdL1 X Y) :=
  properSpace_prodL1

/-- Product of geodesic segments is a geodesic segment in the $\ell^1$-product `Metric.ProdL1`. -/
theorem isGeodesicSegment_prodL1 {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γX : ℝ → X} {x₁ x₂ : X} (hγX : TauCeti.IsGeodesicSegment γX x₁ x₂)
    {γY : ℝ → Y} {y₁ y₂ : Y} (hγY : TauCeti.IsGeodesicSegment γY y₁ y₂) :
    TauCeti.IsGeodesicSegment (fun t ↦ (⟨γX t, γY t⟩ : Metric.ProdL1 X Y))
      ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ := by
  refine TauCeti.isGeodesicSegment_of_dist_le (by simp [hγX.source, hγY.source])
    (by simp [hγX.target, hγY.target]) fun s hs t ht hst ↦ ?_
  have habs : |s - t| = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  simp only [Metric.ProdL1.dist_eq, hγX.dist_eq s hs t ht, hγY.dist_eq s hs t ht, habs]
  linarith

/-- Binary $\ell^1$-product of geodesic pseudometric spaces is a geodesic space. -/
theorem isGeodesicSpace_prodL1 {X Y : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    [PseudoMetricSpace Y] [TauCeti.IsGeodesicSpace Y] :
    TauCeti.IsGeodesicSpace (Metric.ProdL1 X Y) :=
  ⟨fun p q ↦ by
    obtain ⟨γX, hγX⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p.fst q.fst
    obtain ⟨γY, hγY⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p.snd q.snd
    exact ⟨_, isGeodesicSegment_prodL1 hγX hγY⟩⟩

/-- Scoped geodesic space instance on `Metric.ProdL1 X Y`. -/
scoped instance instIsGeodesicSpaceProdL1 {X Y : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [PseudoMetricSpace Y] [TauCeti.IsGeodesicSpace Y] :
    TauCeti.IsGeodesicSpace (Metric.ProdL1 X Y) :=
  isGeodesicSpace_prodL1

/-- Binary $\ell^2$-product of proper pseudometric spaces is a proper space. -/
theorem properSpace_prodL2 {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y] :
    ProperSpace (Metric.ProdL2 X Y) where
  isCompact_closedBall p r :=
    ((Metric.ProdL2.homeomorphProd X Y).isCompact_preimage.mpr
      ((isCompact_closedBall p.fst r).prod (isCompact_closedBall p.snd r))).of_isClosed_subset
      isClosed_closedBall fun q hq ↦ by
        rw [mem_closedBall] at hq
        have hmax := (Metric.ProdL2.max_dist_le_dist q p).trans hq
        simp only [mem_preimage, Metric.ProdL2.homeomorphProd_apply, mem_prod, mem_closedBall]
        exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩

/-- Scoped proper space instance on `Metric.ProdL2 X Y`. -/
scoped instance instProperSpaceProdL2 {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y] :
    ProperSpace (Metric.ProdL2 X Y) :=
  properSpace_prodL2

/-- Product of geodesic segments is a geodesic segment in the $\ell^2$-product `Metric.ProdL2`. -/
theorem isGeodesicSegment_prodL2 {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γX : ℝ → X} {x₁ x₂ : X} (hγX : TauCeti.IsGeodesicSegment γX x₁ x₂)
    {γY : ℝ → Y} {y₁ y₂ : Y} (hγY : TauCeti.IsGeodesicSegment γY y₁ y₂) :
    TauCeti.IsGeodesicSegment (fun t ↦ (⟨γX t, γY t⟩ : Metric.ProdL2 X Y))
      ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ := by
  refine TauCeti.isGeodesicSegment_of_dist_le (by simp [hγX.source, hγY.source])
    (by simp [hγX.target, hγY.target]) fun s hs t ht hst ↦ ?_
  have habs : |s - t| = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  simp only [Metric.ProdL2.dist_eq, hγX.dist_eq s hs t ht, hγY.dist_eq s hs t ht, habs]
  have hsq : ((t - s) * dist x₁ x₂) ^ 2 + ((t - s) * dist y₁ y₂) ^ 2 =
      (t - s) ^ 2 * (dist x₁ x₂ ^ 2 + dist y₁ y₂ ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hts]

/-- Binary $\ell^2$-product of geodesic pseudometric spaces is a geodesic space. -/
theorem isGeodesicSpace_prodL2 {X Y : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    [PseudoMetricSpace Y] [TauCeti.IsGeodesicSpace Y] :
    TauCeti.IsGeodesicSpace (Metric.ProdL2 X Y) :=
  ⟨fun p q ↦ by
    obtain ⟨γX, hγX⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p.fst q.fst
    obtain ⟨γY, hγY⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p.snd q.snd
    exact ⟨_, isGeodesicSegment_prodL2 hγX hγY⟩⟩

/-- Scoped geodesic space instance on `Metric.ProdL2 X Y`. -/
scoped instance instIsGeodesicSpaceProdL2 {X Y : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [PseudoMetricSpace Y] [TauCeti.IsGeodesicSpace Y] :
    TauCeti.IsGeodesicSpace (Metric.ProdL2 X Y) :=
  isGeodesicSpace_prodL2

/-- Rescaling a geodesic segment yields a geodesic segment in `Metric.ScaledMetric r X`. -/
theorem isGeodesicSegment_scaledMetric (r : ℝ≥0) {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    TauCeti.IsGeodesicSegment (fun t ↦ Metric.ScaledMetric.ofVal r (γ t))
      (Metric.ScaledMetric.ofVal r x) (Metric.ScaledMetric.ofVal r y) := by
  refine TauCeti.isGeodesicSegment_of_dist_le (by simp [hγ.source])
    (by simp [hγ.target]) fun s hs t ht hst ↦ ?_
  have habs : |s - t| = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  simp only [Metric.ScaledMetric.dist_eq, Metric.ScaledMetric.ofVal_val,
    hγ.dist_eq s hs t ht, habs]
  linarith

/-- Metric rescaling preserves geodesic spaces for all `r : ℝ≥0`. -/
theorem isGeodesicSpace_scaledMetric (r : ℝ≥0) {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] :
    TauCeti.IsGeodesicSpace (Metric.ScaledMetric r X) :=
  ⟨fun x y ↦ by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.val y.val
    simpa only [Metric.ScaledMetric.val_ofVal] using ⟨_, isGeodesicSegment_scaledMetric r hγ⟩⟩

/-- Scoped geodesic space instance on `Metric.ScaledMetric r X`. -/
scoped instance instIsGeodesicSpaceScaledMetric {r : ℝ≥0} {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] :
    TauCeti.IsGeodesicSpace (Metric.ScaledMetric r X) :=
  isGeodesicSpace_scaledMetric r

end ProductAndScaledSpaces

/-! ### Section 2: Comparison with Cones in Metric Spaces -/

section ComparisonWithCones

/-- A real-valued function `u` is locally bounded from above on `Ω` if every point of `Ω` admits
a neighborhood within `Ω` on which `u` is bounded above. -/
def IsLocallyBoundedAboveOn {X : Type*} [TopologicalSpace X] (Ω : Set X) (u : X → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ s ∈ 𝓝[Ω] x, BddAbove (u '' s)

/-- Definitional unfolding of `IsLocallyBoundedAboveOn`. -/
theorem isLocallyBoundedAboveOn_def {X : Type*} [TopologicalSpace X] (Ω : Set X) (u : X → ℝ) :
    IsLocallyBoundedAboveOn Ω u = ∀ x ∈ Ω, ∃ s ∈ 𝓝[Ω] x, BddAbove (u '' s) := by
  rw [IsLocallyBoundedAboveOn]

/-- Equivalence characterization of `IsLocallyBoundedAboveOn`. -/
@[simp, grind =]
theorem isLocallyBoundedAboveOn_iff {X : Type*} [TopologicalSpace X] {Ω : Set X} {u : X → ℝ} :
    IsLocallyBoundedAboveOn Ω u ↔ ∀ x ∈ Ω, ∃ s ∈ 𝓝[Ω] x, BddAbove (u '' s) := by
  rw [isLocallyBoundedAboveOn_def]

/-- Any function continuous on `Ω` is locally bounded from above on `Ω`. -/
theorem ContinuousOn.isLocallyBoundedAboveOn {X : Type*} [TopologicalSpace X]
    {Ω : Set X} {u : X → ℝ} (hu : ContinuousOn u Ω) :
    IsLocallyBoundedAboveOn Ω u := by
  rw [isLocallyBoundedAboveOn_iff]
  intro x hx
  exact ⟨u ⁻¹' Iio (u x + 1), (hu x hx) (isOpen_Iio.mem_nhds (lt_add_one (u x))), u x + 1,
    by rintro _ ⟨_, hy, rfl⟩; exact le_of_lt hy⟩

/-- Comparison with cones from above on `Ω` (Definition 2): `u` is locally
bounded from above on `Ω`, and for every vertex `xHat ∈ Ω`, `c : ℝ`, `κ ≥ 0`, and bounded open
set `O` with `closure O ⊆ Ω` and `xHat ∉ O`, `u ≤ c + κ * dist xHat ·` on `frontier O` implies
`u ≤ c + κ * dist xHat ·` on `closure O`. -/
def SatisfiesComparisonWithConesAboveOn {X : Type*} [MetricSpace X]
    (Ω : Set X) (u : X → ℝ) : Prop :=
  IsLocallyBoundedAboveOn Ω u ∧
    ∀ xHat ∈ Ω, ∀ c : ℝ, ∀ κ ≥ 0, ∀ O : Set X,
      IsOpen O → Bornology.IsBounded O → closure O ⊆ Ω → xHat ∉ O →
      (∀ x ∈ frontier O, u x ≤ c + κ * dist xHat x) →
      ∀ x ∈ closure O, u x ≤ c + κ * dist xHat x

/-- Definitional unfolding of `SatisfiesComparisonWithConesAboveOn`. -/
theorem satisfiesComparisonWithConesAboveOn_def {X : Type*} [MetricSpace X]
    (Ω : Set X) (u : X → ℝ) :
    SatisfiesComparisonWithConesAboveOn Ω u =
      (IsLocallyBoundedAboveOn Ω u ∧
        ∀ xHat ∈ Ω, ∀ c : ℝ, ∀ κ ≥ 0, ∀ O : Set X,
          IsOpen O → Bornology.IsBounded O → closure O ⊆ Ω → xHat ∉ O →
          (∀ x ∈ frontier O, u x ≤ c + κ * dist xHat x) →
          ∀ x ∈ closure O, u x ≤ c + κ * dist xHat x) := by
  rw [SatisfiesComparisonWithConesAboveOn]

/-- Equivalence characterization of `SatisfiesComparisonWithConesAboveOn`. -/
theorem satisfiesComparisonWithConesAboveOn_iff {X : Type*} [MetricSpace X]
    {Ω : Set X} {u : X → ℝ} :
    SatisfiesComparisonWithConesAboveOn Ω u ↔
      IsLocallyBoundedAboveOn Ω u ∧
        ∀ xHat ∈ Ω, ∀ c : ℝ, ∀ κ ≥ 0, ∀ O : Set X,
          IsOpen O → Bornology.IsBounded O → closure O ⊆ Ω → xHat ∉ O →
          (∀ x ∈ frontier O, u x ≤ c + κ * dist xHat x) →
          ∀ x ∈ closure O, u x ≤ c + κ * dist xHat x := by
  rw [satisfiesComparisonWithConesAboveOn_def]

/-- Comparison with cones from below on `Ω` (Definition 2): `-u` satisfies
comparison with cones from above on `Ω`. -/
def SatisfiesComparisonWithConesBelowOn {X : Type*} [MetricSpace X]
    (Ω : Set X) (u : X → ℝ) : Prop :=
  SatisfiesComparisonWithConesAboveOn Ω (-u)

/-- Definitional unfolding of `SatisfiesComparisonWithConesBelowOn`. -/
theorem satisfiesComparisonWithConesBelowOn_def {X : Type*} [MetricSpace X]
    (Ω : Set X) (u : X → ℝ) :
    SatisfiesComparisonWithConesBelowOn Ω u = SatisfiesComparisonWithConesAboveOn Ω (-u) := by
  rw [SatisfiesComparisonWithConesBelowOn]

/-- Equivalence characterization of `SatisfiesComparisonWithConesBelowOn`. -/
@[simp, grind =]
theorem satisfiesComparisonWithConesBelowOn_iff {X : Type*} [MetricSpace X]
    {Ω : Set X} {u : X → ℝ} :
    SatisfiesComparisonWithConesBelowOn Ω u ↔ SatisfiesComparisonWithConesAboveOn Ω (-u) := by
  rw [satisfiesComparisonWithConesBelowOn_def]

/-- Two-sided comparison with cones on `Ω` (Definition 2). -/
def SatisfiesComparisonWithConesOn {X : Type*} [MetricSpace X]
    (Ω : Set X) (u : X → ℝ) : Prop :=
  SatisfiesComparisonWithConesAboveOn Ω u ∧ SatisfiesComparisonWithConesBelowOn Ω u

/-- Definitional unfolding of `SatisfiesComparisonWithConesOn`. -/
theorem satisfiesComparisonWithConesOn_def {X : Type*} [MetricSpace X]
    (Ω : Set X) (u : X → ℝ) :
    SatisfiesComparisonWithConesOn Ω u =
      (SatisfiesComparisonWithConesAboveOn Ω u ∧ SatisfiesComparisonWithConesBelowOn Ω u) := by
  rw [SatisfiesComparisonWithConesOn]

/-- Equivalence characterization of `SatisfiesComparisonWithConesOn`. -/
@[simp, grind =]
theorem satisfiesComparisonWithConesOn_iff {X : Type*} [MetricSpace X]
    {Ω : Set X} {u : X → ℝ} :
    SatisfiesComparisonWithConesOn Ω u ↔
      SatisfiesComparisonWithConesAboveOn Ω u ∧ SatisfiesComparisonWithConesBelowOn Ω u := by
  rw [satisfiesComparisonWithConesOn_def]

end ComparisonWithCones

/-! ### Section 3: Superposition for Comparison with Cones on `Metric.ProdL1` -/

section ProdL1Superposition

private lemma exists_max_sub_cone_on_interior {Z : Type*} [MetricSpace Z] [ProperSpace Z]
    {W : Set Z} {w φ : Z → ℝ} (hw_cont : ContinuousOn w W) (hφ_cont : Continuous φ)
    {O : Set Z} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O) (hO_cl : closure O ⊆ W)
    (h_bdry : ∀ z ∈ frontier O, w z ≤ φ z) (h_viol : ∃ z₁ ∈ closure O, φ z₁ < w z₁) :
    ∃ z₀ ∈ O, φ z₀ < w z₀ ∧ ∀ z ∈ closure O, w z - φ z ≤ w z₀ - φ z₀ := by
  obtain ⟨z₁, hz₁_cl, hz₁_lt⟩ := h_viol
  have hcomp : IsCompact (closure O) := hO_bdd.isCompact_closure
  have hcont : ContinuousOn (fun z ↦ w z - φ z) (closure O) :=
    (hw_cont.mono hO_cl).sub hφ_cont.continuousOn
  obtain ⟨z₀, hz₀_cl, hz₀_max⟩ := hcomp.exists_isMaxOn ⟨z₁, hz₁_cl⟩ hcont
  have hz₀_pos : 0 < w z₀ - φ z₀ := lt_of_lt_of_le (sub_pos.mpr hz₁_lt) (hz₀_max hz₁_cl)
  have hz₀_not_bdry : z₀ ∉ frontier O := fun hz₀_f ↦ by linarith [h_bdry z₀ hz₀_f]
  have hz₀_O : z₀ ∈ O := by_contra fun hz₀_nO ↦
    hz₀_not_bdry (hO_open.frontier_eq.symm ▸ ⟨hz₀_cl, hz₀_nO⟩)
  exact ⟨z₀, hz₀_O, sub_pos.mp hz₀_pos, fun z hz ↦ hz₀_max hz⟩

private lemma prodL1_continuousOn_pair {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {W : Set (X × Y)} {w : X × Y → ℝ} (hw : ContinuousOn w W) :
    ContinuousOn (fun p : Metric.ProdL1 X Y ↦ w (p.fst, p.snd))
      {p : Metric.ProdL1 X Y | (p.fst, p.snd) ∈ W} :=
  hw.comp (Metric.ProdL1.homeomorphProd X Y).continuous.continuousOn fun _ hp ↦ hp

private lemma slice_properties {A Z : Type*} [MetricSpace A] [MetricSpace Z]
    {S : Set A} (hS : IsOpen S) {O : Set Z} (hO_open : IsOpen O)
    (hO_bdd : Bornology.IsBounded O) {ι : A → Z} (hι : Isometry ι)
    (hι_S : ∀ a, ι a ∈ closure O → a ∈ S) :
    let O_A : Set A := {a ∈ S | ι a ∈ O}
    IsOpen O_A ∧ Bornology.IsBounded O_A ∧ closure O_A ⊆ S ∧
      ∀ a ∈ frontier O_A, ι a ∈ frontier O := by
  intro O_A
  have hOA_open : IsOpen O_A := hS.inter (hO_open.preimage hι.continuous)
  have hOA_bdd : Bornology.IsBounded O_A := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hO_bdd
    refine Metric.isBounded_iff.mpr ⟨C, fun a₁ ha₁ a₂ ha₂ ↦ ?_⟩
    rw [← hι.dist_eq a₁ a₂]
    exact hC ha₁.2 ha₂.2
  have hOA_cl_O : ∀ a ∈ closure O_A, ι a ∈ closure O := fun a ha ↦ by
    have him : ι '' closure O_A ⊆ closure (ι '' O_A) :=
      image_closure_subset_closure_image hι.continuous
    have hsub : ι '' O_A ⊆ O := by rintro _ ⟨b, hb, rfl⟩; exact hb.2
    exact closure_mono hsub (him ⟨a, ha, rfl⟩)
  have hOA_cl : closure O_A ⊆ S := fun a ha ↦ hι_S a (hOA_cl_O a ha)
  have hOA_bdry : ∀ a ∈ frontier O_A, ι a ∈ frontier O := by
    intro a ha
    have ha_cl : a ∈ closure O_A := frontier_subset_closure ha
    rw [hOA_open.frontier_eq] at ha
    rw [hO_open.frontier_eq]
    exact ⟨hOA_cl_O a ha_cl, fun haO ↦ ha.2 ⟨hOA_cl ha_cl, haO⟩⟩
  exact ⟨hOA_open, hOA_bdd, hOA_cl, hOA_bdry⟩

/-- Disjoint-variable superposition for comparison with cones from above on `Metric.ProdL1`
(Theorem 3). Strictly generalizes the proper geodesic theorem in
`2509010Revision.tex` (lines 698--744) by omitting unused geodesic assumptions while handling all
three boundary cases at the cone vertex. -/
theorem comparisonWithConesAbove_prodL1 {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {u : X → ℝ} {v : Y → ℝ} (hu_cont : ContinuousOn u U) (hv_cont : ContinuousOn v V)
    (hu : SatisfiesComparisonWithConesAboveOn U u)
    (hv : SatisfiesComparisonWithConesAboveOn V v) :
    SatisfiesComparisonWithConesAboveOn
      {p : Metric.ProdL1 X Y | p.fst ∈ U ∧ p.snd ∈ V}
      (fun p ↦ u p.fst + v p.snd) := by
  let W : Set (Metric.ProdL1 X Y) := {p | p.fst ∈ U ∧ p.snd ∈ V}
  let w : Metric.ProdL1 X Y → ℝ := fun p ↦ u p.fst + v p.snd
  have hw_cont : ContinuousOn w W :=
    ContinuousOn.add
      (hu_cont.comp (continuous_fst.comp (Metric.ProdL1.homeomorphProd X Y).continuous).continuousOn
        fun p (hp : p ∈ W) ↦ hp.1)
      (hv_cont.comp (continuous_snd.comp (Metric.ProdL1.homeomorphProd X Y).continuous).continuousOn
        fun p (hp : p ∈ W) ↦ hp.2)
  refine ⟨ContinuousOn.isLocallyBoundedAboveOn hw_cont, ?_⟩
  intro zHat hzHat c κ hκ O hO_open hO_bdd hO_cl hzHat_not h_bdry
  by_contra h_not
  push Not at h_not
  let φ : Metric.ProdL1 X Y → ℝ := fun z ↦ c + κ * dist zHat z
  have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul (continuous_dist.comp
    (continuous_const.prodMk continuous_id)))
  obtain ⟨z₀, hz₀_O, hz₀_lt, -⟩ :=
    exists_max_sub_cone_on_interior hw_cont hφ_cont hO_open hO_bdd hO_cl h_bdry h_not
  have hz₀_W : z₀ ∈ W := hO_cl (subset_closure hz₀_O)
  let x₀ := z₀.fst
  let y₀ := z₀.snd
  let xHat := zHat.fst
  let yHat := zHat.snd
  let ι_X : X → Metric.ProdL1 X Y := fun x ↦ ⟨x, y₀⟩
  have hι_X : Isometry ι_X := Isometry.of_dist_eq fun x₁ x₂ ↦ by simp [ι_X, Metric.ProdL1.dist_eq]
  obtain ⟨hOX_open, hOX_bdd, hOX_cl, hOX_f⟩ :=
    slice_properties hU hO_open hO_bdd hι_X fun x hx ↦ (hO_cl hx).1
  let O_X : Set X := {x ∈ U | ι_X x ∈ O}
  let c_X : ℝ := c + κ * dist yHat y₀ - v y₀
  have hOX_bdry : ∀ x ∈ frontier O_X, u x ≤ c_X + κ * dist xHat x := by
    intro x hx
    have hle := h_bdry (ι_X x) (hOX_f x hx)
    simp only [ι_X, Metric.ProdL1.dist_eq, mul_add] at hle
    dsimp only [c_X, xHat, yHat]
    linarith
  have hx₀_OX : x₀ ∈ O_X := ⟨hz₀_W.1, hz₀_O⟩
  have hu_x₀ : c_X + κ * dist xHat x₀ < u x₀ := by
    simp only [w, φ, Metric.ProdL1.dist_eq, mul_add] at hz₀_lt
    dsimp only [c_X, x₀, y₀, xHat, yHat]
    linarith
  by_cases hxHat_OX : xHat ∈ O_X
  · by_cases hxHat_le : u xHat ≤ c_X + κ * dist xHat xHat
    · let O_X' : Set X := O_X \ {xHat}
      have hOX'_open : IsOpen O_X' := hOX_open.sdiff isClosed_singleton
      have hOX'_bdd : Bornology.IsBounded O_X' := hOX_bdd.subset sdiff_subset
      have hOX'_cl : closure O_X' ⊆ U := (closure_mono sdiff_subset).trans hOX_cl
      have hxHat_not' : xHat ∉ O_X' := fun h ↦ h.2 rfl
      have hOX'_bdry : ∀ x ∈ frontier O_X', u x ≤ c_X + κ * dist xHat x := by
        intro x hx
        rw [hOX'_open.frontier_eq] at hx
        have hx_cl : x ∈ closure O_X := closure_mono sdiff_subset hx.1
        by_cases hxeq : x = xHat
        · subst hxeq; exact hxHat_le
        · exact hOX_bdry x (by rw [hOX_open.frontier_eq]; exact ⟨hx_cl, fun h ↦ hx.2 ⟨h, hxeq⟩⟩)
      have hle_cl := (satisfiesComparisonWithConesAboveOn_iff.mp hu).2 xHat hzHat.1 c_X κ hκ
        O_X' hOX'_open hOX'_bdd hOX'_cl hxHat_not' hOX'_bdry
      have hx₀_ne : x₀ ≠ xHat := fun heq ↦ by rw [heq] at hu_x₀; linarith
      linarith [hle_cl x₀ (subset_closure ⟨hx₀_OX, hx₀_ne⟩)]
    · push Not at hxHat_le
      let ι_Y : Y → Metric.ProdL1 X Y := fun y ↦ ⟨xHat, y⟩
      have hι_Y : Isometry ι_Y :=
        Isometry.of_dist_eq fun y₁ y₂ ↦ by simp [ι_Y, Metric.ProdL1.dist_eq]
      obtain ⟨hOY_open, hOY_bdd, hOY_cl, hOY_f⟩ :=
        slice_properties hV hO_open hO_bdd hι_Y fun y hy ↦ (hO_cl hy).2
      let O_Y : Set Y := {y ∈ V | ι_Y y ∈ O}
      let c_Y : ℝ := c - u xHat
      have hyHat_not : yHat ∉ O_Y := fun hy ↦ hzHat_not hy.2
      have hOY_bdry : ∀ y ∈ frontier O_Y, v y ≤ c_Y + κ * dist yHat y := by
        intro y hy
        have hle := h_bdry (ι_Y y) (hOY_f y hy)
        simp only [ι_Y, Metric.ProdL1.dist_eq] at hle
        dsimp only [c_Y, xHat, yHat] at hle ⊢
        rw [dist_self, zero_add] at hle
        linarith
      have hle_cl := (satisfiesComparisonWithConesAboveOn_iff.mp hv).2 yHat hzHat.2 c_Y κ hκ
        O_Y hOY_open hOY_bdd hOY_cl hyHat_not hOY_bdry
      have hv_y₀ := hle_cl y₀ (subset_closure ⟨hz₀_W.2, hxHat_OX.2⟩)
      simp only [c_X, dist_self, mul_zero, add_zero] at hxHat_le
      dsimp only [c_Y] at hv_y₀
      linarith
  · have hle_cl := (satisfiesComparisonWithConesAboveOn_iff.mp hu).2 xHat hzHat.1 c_X κ hκ
      O_X hOX_open hOX_bdd hOX_cl hxHat_OX hOX_bdry
    linarith [hle_cl x₀ (subset_closure hx₀_OX)]

/-- Disjoint-variable superposition for comparison with cones from below on `Metric.ProdL1`
(Theorem 3). -/
theorem comparisonWithConesBelow_prodL1 {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {u : X → ℝ} {v : Y → ℝ} (hu_cont : ContinuousOn u U) (hv_cont : ContinuousOn v V)
    (hu : SatisfiesComparisonWithConesBelowOn U u)
    (hv : SatisfiesComparisonWithConesBelowOn V v) :
    SatisfiesComparisonWithConesBelowOn
      {p : Metric.ProdL1 X Y | p.fst ∈ U ∧ p.snd ∈ V}
      (fun p ↦ u p.fst + v p.snd) := by
  rw [satisfiesComparisonWithConesBelowOn_iff] at hu hv ⊢
  have hneg : -(fun p : Metric.ProdL1 X Y ↦ u p.fst + v p.snd) =
      fun p : Metric.ProdL1 X Y ↦ (-u) p.fst + (-v) p.snd := by
    ext p; simp only [Pi.neg_apply]; ring
  rw [hneg]
  exact comparisonWithConesAbove_prodL1 hU hV hu_cont.neg hv_cont.neg hu hv

/-- Disjoint-variable superposition for two-sided comparison with cones on `Metric.ProdL1`
(Theorem 3). -/
theorem comparisonWithConesOn_prodL1 {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {u : X → ℝ} {v : Y → ℝ} (hu_cont : ContinuousOn u U) (hv_cont : ContinuousOn v V)
    (hu : SatisfiesComparisonWithConesOn U u)
    (hv : SatisfiesComparisonWithConesOn V v) :
    SatisfiesComparisonWithConesOn
      {p : Metric.ProdL1 X Y | p.fst ∈ U ∧ p.snd ∈ V}
      (fun p ↦ u p.fst + v p.snd) :=
  ⟨comparisonWithConesAbove_prodL1 hU hV hu_cont hv_cont hu.1 hv.1,
    comparisonWithConesBelow_prodL1 hU hV hu_cont hv_cont hu.2 hv.2⟩

end ProdL1Superposition

/-! ### Section 4: Supplementary Scaled `ℓ² → ℓ¹` Comparison Results -/

section ScaledProdL2Implication

private lemma add_le_sqrt_mul_sqrt_weighted {a b m : ℝ} (hm : 0 < m) :
    a + b ≤ Real.sqrt (1 + m⁻¹) * Real.sqrt (a ^ 2 + m * b ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have hdiff : 0 ≤ (a - m * b) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
  have hid : (1 + m⁻¹) * (a ^ 2 + m * b ^ 2) - (a + b) ^ 2 = (a - m * b) ^ 2 / m := by
    field_simp [hm.ne']
    ring
  linarith

private lemma sqrt_one_add_le {t : ℝ} (ht : 0 ≤ t) : Real.sqrt (1 + t) ≤ 1 + t :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

private lemma mul_div_two_mul_lt {κ d δ : ℝ} (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hδ : 0 < δ) :
    κ * (δ / (2 * (κ * d + 1))) * d < δ := by
  have h1 : κ * (δ / (2 * (κ * d + 1))) * d = (κ * d) / (2 * (κ * d + 1)) * δ := by ring
  have h2 : (κ * d) / (2 * (κ * d + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [mul_nonneg hκ hd]
  rw [h1]
  nlinarith

private lemma exists_scaled_parameter {dX dY κ δ : ℝ} (hdX : 0 ≤ dX) (hdY : 0 ≤ dY)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hne : dX ≠ 0 ∨ dY ≠ 0) :
    ∃ r : ℝ≥0, NeZero r ∧
      κ * Real.sqrt (1 + ((r : ℝ) ^ 2)⁻¹) * Real.sqrt (dX ^ 2 + (r : ℝ) ^ 2 * dY ^ 2) <
        κ * (dX + dY) + δ := by
  rcases eq_or_ne dX 0 with hX0 | hX0 <;> rcases eq_or_ne dY 0 with hY0 | hY0
  · exact absurd ⟨hX0, hY0⟩ (not_and_or.mpr hne)
  · let m : ℝ := δ / (2 * (κ * dY + 1))
    have hm_pos : 0 < m := by positivity
    let r : ℝ≥0 := ⟨Real.sqrt m, Real.sqrt_nonneg m⟩
    have hrm : (r : ℝ) ^ 2 = m := Real.sq_sqrt hm_pos.le
    refine ⟨r, ⟨NNReal.coe_ne_zero.mp (Real.sqrt_pos.mpr hm_pos).ne'⟩, ?_⟩
    rw [hX0, hrm, zero_pow two_ne_zero, zero_add, Real.sqrt_mul hm_pos.le, Real.sqrt_sq hdY,
      ← mul_assoc, mul_assoc κ, ← Real.sqrt_mul (by positivity)]
    have hid : (1 + m⁻¹) * m = 1 + m := by field_simp [hm_pos.ne']; ring
    rw [hid, mul_assoc]
    have hmul : κ * (Real.sqrt (1 + m) * dY) ≤ κ * ((1 + m) * dY) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sqrt_one_add_le hm_pos.le) hdY) hκ
    linarith [mul_div_two_mul_lt hκ hdY hδ]
  · let m : ℝ := 2 * (κ * dX + 1) / δ
    have hm_pos : 0 < m := by positivity
    let r : ℝ≥0 := ⟨Real.sqrt m, Real.sqrt_nonneg m⟩
    have hrm : (r : ℝ) ^ 2 = m := Real.sq_sqrt hm_pos.le
    refine ⟨r, ⟨NNReal.coe_ne_zero.mp (Real.sqrt_pos.mpr hm_pos).ne'⟩, ?_⟩
    rw [hY0, hrm, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq hdX]
    have hmul : κ * Real.sqrt (1 + m⁻¹) * dX ≤ κ * (1 + m⁻¹) * dX :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_one_add_le (inv_nonneg.mpr hm_pos.le)) hκ) hdX
    have hminv : m⁻¹ = δ / (2 * (κ * dX + 1)) := by dsimp only [m]; rw [inv_div]
    rw [hminv] at hmul ⊢
    linarith [mul_div_two_mul_lt hκ hdX hδ]
  · have hdX_pos : 0 < dX := lt_of_le_of_ne hdX hX0.symm
    have hdY_pos : 0 < dY := lt_of_le_of_ne hdY hY0.symm
    let m : ℝ := dX / dY
    have hm_pos : 0 < m := div_pos hdX_pos hdY_pos
    let r : ℝ≥0 := ⟨Real.sqrt m, Real.sqrt_nonneg m⟩
    have hrm : (r : ℝ) ^ 2 = m := Real.sq_sqrt hm_pos.le
    refine ⟨r, ⟨NNReal.coe_ne_zero.mp (Real.sqrt_pos.mpr hm_pos).ne'⟩, ?_⟩
    rw [hrm, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hid : (1 + m⁻¹) * (dX ^ 2 + m * dY ^ 2) = (dX + dY) ^ 2 := by
      dsimp only [m]; field_simp [hdX_pos.ne', hdY_pos.ne']
    rw [hid, Real.sqrt_sq (add_nonneg hdX hdY)]
    linarith

private def prodL1HomeomorphProdL2Scaled (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (r : ℝ≥0) [NeZero r] :
    Metric.ProdL1 X Y ≃ₜ Metric.ProdL2 X (Metric.ScaledMetric r Y) :=
  (Metric.ProdL1.homeomorphProd X Y).trans
    ((Homeomorph.prodCongr (Homeomorph.refl X) (Metric.ScaledMetric.homeomorphVal r Y).symm).trans
      (Metric.ProdL2.homeomorphProd X (Metric.ScaledMetric r Y)).symm)

private lemma prodL1HomeomorphProdL2Scaled_dist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (r : ℝ≥0) [NeZero r] (p q : Metric.ProdL1 X Y) :
    dist (prodL1HomeomorphProdL2Scaled X Y r p) (prodL1HomeomorphProdL2Scaled X Y r q) =
      Real.sqrt (dist p.fst q.fst ^ 2 + (r : ℝ) ^ 2 * dist p.snd q.snd ^ 2) := by
  change Real.sqrt (dist p.fst q.fst ^ 2 + ((r : ℝ) * dist p.snd q.snd) ^ 2) = _
  rw [mul_pow]

/-- Supplementary scaled $\ell^2 \to \ell^1$ comparison result (above): comparison with cones
from above with respect to every scaled $\ell^2$-product metric
`Metric.ProdL2 X (Metric.ScaledMetric r Y)` (`r > 0`) implies comparison with cones from above with
respect to the $\ell^1$-product metric `Metric.ProdL1 X Y`, holding for arbitrary `W : Set (X × Y)`
on which `w` is continuous (strictly generalizing open `W`) and covering both interior and
coordinate-aligned cases of `z₀ ≠ zHat`. -/
theorem comparisonWithConesAbove_prodL1_of_scaled_prodL2 {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {W : Set (X × Y)} {w : X × Y → ℝ} (hw_cont : ContinuousOn w W)
    (hw : ∀ (r : ℝ≥0) [NeZero r],
      SatisfiesComparisonWithConesAboveOn
        {p : Metric.ProdL2 X (Metric.ScaledMetric r Y) | (p.fst, p.snd.val) ∈ W}
        (fun p ↦ w (p.fst, p.snd.val))) :
    SatisfiesComparisonWithConesAboveOn
      {p : Metric.ProdL1 X Y | (p.fst, p.snd) ∈ W}
      (fun p ↦ w (p.fst, p.snd)) := by
  let W₁ : Set (Metric.ProdL1 X Y) := {p | (p.fst, p.snd) ∈ W}
  let w₁ : Metric.ProdL1 X Y → ℝ := fun p ↦ w (p.fst, p.snd)
  have hw₁_cont : ContinuousOn w₁ W₁ := prodL1_continuousOn_pair hw_cont
  refine ⟨ContinuousOn.isLocallyBoundedAboveOn hw₁_cont, ?_⟩
  intro zHat hzHat c κ hκ O hO_open hO_bdd hO_cl hzHat_not h_bdry
  by_contra h_not
  push Not at h_not
  let φ₁ : Metric.ProdL1 X Y → ℝ := fun z ↦ c + κ * dist zHat z
  have hφ₁_cont : Continuous φ₁ := continuous_const.add (continuous_const.mul (continuous_dist.comp
    (continuous_const.prodMk continuous_id)))
  obtain ⟨z₀, hz₀_O, hz₀_lt, -⟩ :=
    exists_max_sub_cone_on_interior hw₁_cont hφ₁_cont hO_open hO_bdd hO_cl h_bdry h_not
  have hz₀_ne : z₀ ≠ zHat := fun heq ↦ hzHat_not (heq ▸ hz₀_O)
  have hcoord_ne : dist zHat.fst z₀.fst ≠ 0 ∨ dist zHat.snd z₀.snd ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hz₀_ne (Metric.ProdL1.ext (eq_of_dist_eq_zero hboth.1).symm
      (eq_of_dist_eq_zero hboth.2).symm)
  obtain ⟨r, hr_nz, hr_lt⟩ := exists_scaled_parameter (dist_nonneg (x := zHat.fst) (y := z₀.fst))
    (dist_nonneg (x := zHat.snd) (y := z₀.snd)) hκ (sub_pos.mpr hz₀_lt) hcoord_ne
  let e := prodL1HomeomorphProdL2Scaled X Y r
  let W₂ : Set (Metric.ProdL2 X (Metric.ScaledMetric r Y)) := {p | (p.fst, p.snd.val) ∈ W}
  let O₂ : Set (Metric.ProdL2 X (Metric.ScaledMetric r Y)) := e.symm ⁻¹' O
  let κ₂ : ℝ := κ * Real.sqrt (1 + ((r : ℝ) ^ 2)⁻¹)
  have hκ₂ : 0 ≤ κ₂ := by positivity
  have hO₂_open : IsOpen O₂ := hO_open.preimage e.symm.continuous
  have hO₂_bdd : Bornology.IsBounded O₂ := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hO_bdd
    refine Metric.isBounded_iff.mpr ⟨max 1 (r : ℝ) * max C 0, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    have hle1 : dist q₁ q₂ ≤ dist q₁.fst q₂.fst + (r : ℝ) * dist q₁.snd.val q₂.snd.val := by
      simpa only [Metric.ScaledMetric.dist_eq] using Metric.ProdL2.dist_le_add_dist q₁ q₂
    have hle2 : dist q₁.fst q₂.fst + (r : ℝ) * dist q₁.snd.val q₂.snd.val ≤
        max 1 (r : ℝ) * dist (e.symm q₁) (e.symm q₂) := by
      have hdist_e : dist (e.symm q₁) (e.symm q₂) =
          dist q₁.fst q₂.fst + dist q₁.snd.val q₂.snd.val := rfl
      rw [hdist_e, mul_add]
      exact add_le_add (le_mul_of_one_le_left dist_nonneg (le_max_left 1 (r : ℝ)))
        (mul_le_mul_of_nonneg_right (le_max_right 1 (r : ℝ)) dist_nonneg)
    exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left ((hC hq₁ hq₂).trans (le_max_left C 0))
      (le_trans zero_le_one (le_max_left 1 (r : ℝ)))))
  have hO₂_cl : closure O₂ ⊆ W₂ := fun q hq ↦ by
    rw [← e.symm.isOpenMap.preimage_closure_eq_closure_preimage e.symm.continuous] at hq
    exact hO_cl hq
  have hqHat_not : e zHat ∉ O₂ := by change e.symm (e zHat) ∉ O; rwa [e.symm_apply_apply]
  have h_cone_ineq : ∀ q : Metric.ProdL2 X (Metric.ScaledMetric r Y),
      φ₁ (e.symm q) ≤ c + κ₂ * dist (e zHat) q := fun q ↦ by
    have hdist_q : dist (e zHat) q = dist (e zHat) (e (e.symm q)) := by rw [e.apply_symm_apply]
    rw [hdist_q, prodL1HomeomorphProdL2Scaled_dist]
    have hr_pos : 0 < (r : ℝ) ^ 2 := sq_pos_of_pos (NNReal.coe_pos.mpr (pos_of_ne_zero hr_nz.out))
    have hineq := add_le_sqrt_mul_sqrt_weighted hr_pos (a := dist zHat.fst (e.symm q).fst)
      (b := dist zHat.snd (e.symm q).snd)
    have hdist_p : dist zHat (e.symm q) =
        dist zHat.fst (e.symm q).fst + dist zHat.snd (e.symm q).snd := rfl
    simp only [φ₁, hdist_p, κ₂]
    linarith [mul_le_mul_of_nonneg_left hineq hκ]
  have hO₂_bdry :
      ∀ q ∈ frontier O₂, w (q.fst, q.snd.val) ≤ c + κ₂ * dist (e zHat) q := fun q hq ↦ by
    rw [← e.symm.isOpenMap.preimage_frontier_eq_frontier_preimage e.symm.continuous] at hq
    exact (h_bdry (e.symm q) hq).trans (h_cone_ineq q)
  have hle_cl := (satisfiesComparisonWithConesAboveOn_iff.mp (hw r)).2 (e zHat) hzHat c κ₂ hκ₂
    O₂ hO₂_open hO₂_bdd hO₂_cl hqHat_not hO₂_bdry
  have hq₀_le := hle_cl (e z₀)
    (subset_closure (by change e.symm (e z₀) ∈ O; rwa [e.symm_apply_apply]))
  have hw_z₀ : w ((e z₀).fst, (e z₀).snd.val) = w₁ z₀ := rfl
  rw [hw_z₀, prodL1HomeomorphProdL2Scaled_dist] at hq₀_le
  dsimp only [κ₂] at hq₀_le
  dsimp only [φ₁] at hr_lt
  have hdist_z₀ : dist zHat z₀ = dist zHat.fst z₀.fst + dist zHat.snd z₀.snd := rfl
  rw [hdist_z₀] at hr_lt
  linarith

/-- Supplementary scaled $\ell^2 \to \ell^1$ comparison result (below): comparison with cones
from below with respect to every scaled $\ell^2$-product metric
`Metric.ProdL2 X (Metric.ScaledMetric r Y)` (`r > 0`) implies comparison with cones from below with
respect to `Metric.ProdL1 X Y` (for arbitrary `W : Set (X × Y)` on which `w` is continuous,
including coordinate-aligned cases). -/
theorem comparisonWithConesBelow_prodL1_of_scaled_prodL2 {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {W : Set (X × Y)} {w : X × Y → ℝ} (hw_cont : ContinuousOn w W)
    (hw : ∀ (r : ℝ≥0) [NeZero r],
      SatisfiesComparisonWithConesBelowOn
        {p : Metric.ProdL2 X (Metric.ScaledMetric r Y) | (p.fst, p.snd.val) ∈ W}
        (fun p ↦ w (p.fst, p.snd.val))) :
    SatisfiesComparisonWithConesBelowOn
      {p : Metric.ProdL1 X Y | (p.fst, p.snd) ∈ W}
      (fun p ↦ w (p.fst, p.snd)) := by
  rw [satisfiesComparisonWithConesBelowOn_iff]
  exact comparisonWithConesAbove_prodL1_of_scaled_prodL2 hw_cont.neg fun r _ ↦
    (satisfiesComparisonWithConesBelowOn_iff.mp (hw r))

/-- Supplementary scaled $\ell^2 \to \ell^1$ comparison result (two-sided): two-sided comparison
with cones with respect to every scaled $\ell^2$-product metric
`Metric.ProdL2 X (Metric.ScaledMetric r Y)` (`r > 0`) implies two-sided comparison with cones with
respect to `Metric.ProdL1 X Y` (for arbitrary `W : Set (X × Y)` on which `w` is continuous,
including coordinate-aligned cases). -/
theorem comparisonWithConesOn_prodL1_of_scaled_prodL2 {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {W : Set (X × Y)} {w : X × Y → ℝ} (hw_cont : ContinuousOn w W)
    (hw : ∀ (r : ℝ≥0) [NeZero r],
      SatisfiesComparisonWithConesOn
        {p : Metric.ProdL2 X (Metric.ScaledMetric r Y) | (p.fst, p.snd.val) ∈ W}
        (fun p ↦ w (p.fst, p.snd.val))) :
    SatisfiesComparisonWithConesOn
      {p : Metric.ProdL1 X Y | (p.fst, p.snd) ∈ W}
      (fun p ↦ w (p.fst, p.snd)) :=
  ⟨comparisonWithConesAbove_prodL1_of_scaled_prodL2 hw_cont fun r _ ↦ (hw r).1,
    comparisonWithConesBelow_prodL1_of_scaled_prodL2 hw_cont fun r _ ↦ (hw r).2⟩

end ScaledProdL2Implication

/-! ### Section 5: Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Every continuous linear functional on a real normed space satisfies comparison with cones from
above on any subset `Ω` (in particular, any open subset). -/
theorem satisfiesComparisonWithConesAboveOn_continuousLinearMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set E) (L : E →L[ℝ] ℝ) :
    SatisfiesComparisonWithConesAboveOn Ω L := by
  refine ⟨ContinuousOn.isLocallyBoundedAboveOn L.continuous.continuousOn, ?_⟩
  intro xHat _ c κ hκ O hO_open hO_bdd _ hxHat_not h_bdry x₀ hx₀_cl
  by_cases hx₀_O : x₀ ∈ O
  · let d : E := x₀ - xHat
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun h ↦ hxHat_not (h ▸ hx₀_O)
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let γ : ℝ → E := fun t ↦ xHat + t • d
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = xHat := by simp [γ]
    have hγ1 : γ 1 = x₀ := by simp [γ, d]
    have hdist_γ : ∀ {t : ℝ}, 0 ≤ t → dist xHat (γ t) = t * ‖d‖ := fun {t} ht ↦ by
      rw [dist_eq_norm]
      have hsub : xHat - γ t = -(t • d) := by simp [γ]
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht]
    have hL_γ : ∀ t : ℝ, L (γ t) = L xHat + t * L d := fun t ↦ by
      simp [γ, map_add, map_smul, smul_eq_mul]
    have hdist_x₀ : dist xHat x₀ = ‖d‖ := by
      simpa [hγ1] using hdist_γ zero_le_one
    by_cases hslope : 0 ≤ L d - κ * ‖d‖
    · let S : Set ℝ := {t : ℝ | 1 ≤ t ∧ γ t ∉ O}
      have hS_closed : IsClosed S :=
        isClosed_Ici.inter (hO_open.isClosed_compl.preimage hγ_cont)
      have hS_bddBelow : BddBelow S := ⟨1, fun _ ht ↦ ht.1⟩
      have hS_nonempty : S.Nonempty := by
        obtain ⟨R, hR⟩ := hO_bdd.subset_closedBall xHat
        let t₁ : ℝ := max 1 (max R 0 / ‖d‖ + 1)
        have ht₁_ge : 1 ≤ t₁ := le_max_left _ _
        refine ⟨t₁, ht₁_ge, fun hmem ↦ ?_⟩
        have hle : dist (γ t₁) xHat ≤ R := mem_closedBall.mp (hR hmem)
        rw [dist_comm, hdist_γ (zero_le_one.trans ht₁_ge)] at hle
        have hgt : max R 0 < t₁ * ‖d‖ := by
          have ht₁_ge2 : max R 0 / ‖d‖ + 1 ≤ t₁ := le_max_right _ _
          have hmul : (max R 0 / ‖d‖ + 1) * ‖d‖ ≤ t₁ * ‖d‖ :=
            mul_le_mul_of_nonneg_right ht₁_ge2 hd_pos.le
          rw [add_mul, div_mul_cancel₀ _ hd_pos.ne', one_mul] at hmul
          linarith
        linarith [le_max_left R 0]
      let tStar : ℝ := sInf S
      have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_nonempty hS_bddBelow
      have htStar_gt : 1 < tStar := lt_of_le_of_ne htStar_mem.1 fun heq ↦
        htStar_mem.2 (heq ▸ hγ1 ▸ hx₀_O)
      have hsub_O : γ '' Ico 1 tStar ⊆ O := by
        rintro _ ⟨t, ⟨ht1, htlt⟩, rfl⟩
        by_contra hnot
        exact not_le.mpr htlt (csInf_le hS_bddBelow ⟨ht1, hnot⟩)
      have htStar_cl : tStar ∈ closure (Ico 1 tStar) := by
        rw [closure_Ico htStar_gt.ne]
        exact ⟨htStar_gt.le, le_rfl⟩
      have hγ_fr : γ tStar ∈ frontier O := by
        rw [hO_open.frontier_eq]
        refine ⟨closure_mono hsub_O
          (image_closure_subset_closure_image hγ_cont ⟨tStar, htStar_cl, rfl⟩),
          htStar_mem.2⟩
      have hbd := h_bdry (γ tStar) hγ_fr
      rw [hL_γ tStar, hdist_γ (zero_le_one.trans htStar_mem.1)] at hbd
      have hL_x₀ : L x₀ = L xHat + 1 * L d := by simpa [hγ1] using hL_γ 1
      rw [hL_x₀, hdist_x₀]
      have hmul : 1 * (L d - κ * ‖d‖) ≤ tStar * (L d - κ * ‖d‖) :=
        mul_le_mul_of_nonneg_right htStar_mem.1 hslope
      linarith
    · push Not at hslope
      let T : Set ℝ := {t : ℝ | t ≤ 1 ∧ γ t ∉ O}
      have hT_closed : IsClosed T :=
        isClosed_Iic.inter (hO_open.isClosed_compl.preimage hγ_cont)
      have hT_bddAbove : BddAbove T := ⟨1, fun _ ht ↦ ht.1⟩
      have hT_nonempty : T.Nonempty := ⟨0, zero_le_one, by rwa [hγ0]⟩
      let tStar : ℝ := sSup T
      have htStar_mem : tStar ∈ T := hT_closed.csSup_mem hT_nonempty hT_bddAbove
      have htStar_nonneg : 0 ≤ tStar := le_csSup hT_bddAbove ⟨zero_le_one, by rwa [hγ0]⟩
      have htStar_lt : tStar < 1 := lt_of_le_of_ne htStar_mem.1 fun heq ↦
        htStar_mem.2 (heq ▸ hγ1 ▸ hx₀_O)
      have hsub_O : γ '' Ioc tStar 1 ⊆ O := by
        rintro _ ⟨t, ⟨htgt, ht1⟩, rfl⟩
        by_contra hnot
        exact not_le.mpr htgt (le_csSup hT_bddAbove ⟨ht1, hnot⟩)
      have htStar_cl : tStar ∈ closure (Ioc tStar 1) := by
        rw [closure_Ioc htStar_lt.ne]
        exact ⟨le_rfl, htStar_lt.le⟩
      have hγ_fr : γ tStar ∈ frontier O := by
        rw [hO_open.frontier_eq]
        refine ⟨closure_mono hsub_O
          (image_closure_subset_closure_image hγ_cont ⟨tStar, htStar_cl, rfl⟩),
          htStar_mem.2⟩
      have hbd := h_bdry (γ tStar) hγ_fr
      rw [hL_γ tStar, hdist_γ htStar_nonneg] at hbd
      have hL_x₀ : L x₀ = L xHat + 1 * L d := by simpa [hγ1] using hL_γ 1
      rw [hL_x₀, hdist_x₀]
      have hmul : 1 * (L d - κ * ‖d‖) ≤ tStar * (L d - κ * ‖d‖) :=
        mul_le_mul_of_nonpos_right htStar_mem.1 hslope.le
      linarith
  · exact h_bdry x₀ (by rw [hO_open.frontier_eq]; exact ⟨hx₀_cl, hx₀_O⟩)

/-- Every continuous linear functional on a real normed space satisfies two-sided comparison with
cones on any subset `Ω` (in particular, any open subset). -/
theorem satisfiesComparisonWithConesOn_continuousLinearMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set E) (L : E →L[ℝ] ℝ) :
    SatisfiesComparisonWithConesOn Ω L := by
  refine ⟨satisfiesComparisonWithConesAboveOn_continuousLinearMap Ω L, ?_⟩
  rw [satisfiesComparisonWithConesBelowOn_iff]
  have hneg : -(L : E → ℝ) = ((-L : E →L[ℝ] ℝ) : E → ℝ) := by
    ext x; simp
  rw [hneg]
  exact satisfiesComparisonWithConesAboveOn_continuousLinearMap Ω (-L)

private lemma satisfiesComparisonWithConesAboveOn_comp_isometryEquiv {Z₁ Z₂ : Type*}
    [MetricSpace Z₁] [MetricSpace Z₂] (e : Z₁ ≃ᵢ Z₂) {Ω : Set Z₂} {u : Z₂ → ℝ}
    (hu : SatisfiesComparisonWithConesAboveOn Ω u) :
    SatisfiesComparisonWithConesAboveOn (e ⁻¹' Ω) (u ∘ e) := by
  rw [satisfiesComparisonWithConesAboveOn_iff] at hu ⊢
  refine ⟨?_, ?_⟩
  · rw [isLocallyBoundedAboveOn_iff]
    intro x hx
    obtain ⟨s, hs, M, hM⟩ := (isLocallyBoundedAboveOn_iff.mp hu.1) (e x) hx
    rw [mem_nhdsWithin] at hs
    obtain ⟨U, hU_open, hexU, hUs⟩ := hs
    refine ⟨e ⁻¹' s, mem_nhdsWithin.mpr ⟨e ⁻¹' U, hU_open.preimage e.continuous, hexU, ?_⟩, M, ?_⟩
    · intro z hz
      exact hUs ⟨hz.1, hz.2⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hM ⟨e z, hz, rfl⟩
  · intro xHat hxHat c κ hκ O hO_open hO_bdd hO_cl hxHat_not h_bdry x hx_cl
    let O₂ : Set Z₂ := e.symm ⁻¹' O
    have hO₂_open : IsOpen O₂ := hO_open.preimage e.symm.continuous
    have hO₂_bdd : Bornology.IsBounded O₂ := by
      obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hO_bdd
      refine Metric.isBounded_iff.mpr ⟨C, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
      rw [← e.symm.dist_eq y₁ y₂]
      exact hC hy₁ hy₂
    have hcl_eq : closure O₂ = e.symm ⁻¹' closure O :=
      (e.symm.toHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage
        e.symm.toHomeomorph.continuous O).symm
    have hfr_eq : frontier O₂ = e.symm ⁻¹' frontier O :=
      (e.symm.toHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage
        e.symm.toHomeomorph.continuous O).symm
    have hO₂_cl : closure O₂ ⊆ Ω := fun y hy ↦ by
      rw [hcl_eq] at hy
      simpa only [mem_preimage, e.apply_symm_apply] using hO_cl hy
    have heHat_not : e xHat ∉ O₂ := by
      change e.symm (e xHat) ∉ O
      rwa [e.symm_apply_apply]
    have hO₂_bdry : ∀ y ∈ frontier O₂, u y ≤ c + κ * dist (e xHat) y := fun y hy ↦ by
      rw [hfr_eq] at hy
      have hle := h_bdry (e.symm y) hy
      have hdist : dist (e xHat) y = dist xHat (e.symm y) := by
        simpa only [e.apply_symm_apply] using e.dist_eq xHat (e.symm y)
      simpa only [Function.comp_apply, e.apply_symm_apply, hdist] using hle
    have hcl_y : e x ∈ closure O₂ := by
      rw [hcl_eq]
      simpa only [mem_preimage, e.symm_apply_apply] using hx_cl
    have hres := hu.2 (e xHat) hxHat c κ hκ O₂ hO₂_open hO₂_bdd hO₂_cl heHat_not hO₂_bdry
      (e x) hcl_y
    simpa only [Function.comp_apply, e.dist_eq] using hres

/-- Two-sided comparison with cones is preserved under composition with a surjective isometry. -/
theorem satisfiesComparisonWithConesOn_comp_isometryEquiv {Z₁ Z₂ : Type*}
    [MetricSpace Z₁] [MetricSpace Z₂] (e : Z₁ ≃ᵢ Z₂) {Ω : Set Z₂} {u : Z₂ → ℝ}
    (hu : SatisfiesComparisonWithConesOn Ω u) :
    SatisfiesComparisonWithConesOn (e ⁻¹' Ω) (u ∘ e) := by
  refine ⟨satisfiesComparisonWithConesAboveOn_comp_isometryEquiv e hu.1, ?_⟩
  rw [satisfiesComparisonWithConesBelowOn_iff]
  have hneg : -(u ∘ e) = (-u) ∘ e := rfl
  rw [hneg]
  exact satisfiesComparisonWithConesAboveOn_comp_isometryEquiv e
    (satisfiesComparisonWithConesBelowOn_iff.mp hu.2)

private def prodL2ScaledRealIsometryEquiv (r : ℝ≥0) [NeZero r] :
    Metric.ProdL2 ℝ (Metric.ScaledMetric r ℝ) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.fst, (r : ℝ) * p.snd.val]
  invFun z := ⟨z 0, Metric.ScaledMetric.ofVal r ((r : ℝ)⁻¹ * z 1)⟩
  left_inv p := by
    have hr : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne r)
    refine Metric.ProdL2.ext rfl ?_
    apply Metric.ScaledMetric.ext
    simp [inv_mul_cancel_left₀ hr]
  right_inv z := by
    have hr : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne r)
    ext i
    fin_cases i
    · rfl
    · simp [mul_inv_cancel_left₀ hr]
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [EuclideanSpace.dist_eq, Metric.ProdL2.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Metric.ScaledMetric.dist_eq, Real.dist_eq]
    congr 1
    have hmul : (r : ℝ) * p.snd.val - (r : ℝ) * q.snd.val =
        (r : ℝ) * (p.snd.val - q.snd.val) := by ring
    rw [hmul, abs_mul, abs_of_nonneg r.coe_nonneg]

/-- Non-degenerate witness for Definition 2 (`SatisfiesComparisonWithConesOn`): on the proper open
connected subset `Metric.ball (0 : ℝ) 1` of the proper geodesic space `ℝ`, the non-constant
function `u x = x` satisfies two-sided comparison with cones. -/
theorem satisfiesComparisonWithConesOn_witness :
    let U : Set ℝ := Metric.ball 0 1
    let u : ℝ → ℝ := fun x ↦ x
    ProperSpace ℝ ∧ TauCeti.IsGeodesicSpace ℝ ∧ IsOpen U ∧ U.Nonempty ∧
      IsPreconnected U ∧ U ≠ Set.univ ∧ ContinuousOn u U ∧
      (∃ x₁ ∈ U, ∃ x₂ ∈ U, u x₁ ≠ u x₂) ∧
      SatisfiesComparisonWithConesOn U u := by
  refine ⟨inferInstance, inferInstance, isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩, ?_, ?_,
    continuousOn_id, ?_, ?_⟩
  · rw [Real.ball_eq_Ioo]
    exact isPreconnected_Ioo
  · intro h
    have h1 : (1 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by rw [h]; trivial
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg zero_le_one] at h1
    linarith
  · exact ⟨0, mem_ball_self zero_lt_one, 1 / 2, by norm_num [mem_ball], by norm_num⟩
  · exact satisfiesComparisonWithConesOn_continuousLinearMap (Metric.ball (0 : ℝ) 1)
      (ContinuousLinearMap.id ℝ ℝ)

/-- Joint non-vacuity witness for Theorem 3 (`comparisonWithConesOn_prodL1`): on
`U = V = Metric.ball (0 : ℝ) 1`, `u x = x` and `v y = 2 * y` satisfy all hypotheses of Theorem 3
simultaneously and their disjoint sum satisfies two-sided comparison with cones on
`Metric.ProdL1 ℝ ℝ`. -/
theorem comparisonWithConesOn_prodL1_witness :
    let U : Set ℝ := Metric.ball 0 1
    let V : Set ℝ := Metric.ball 0 1
    let u : ℝ → ℝ := fun x ↦ x
    let v : ℝ → ℝ := fun y ↦ 2 * y
    ProperSpace ℝ ∧ TauCeti.IsGeodesicSpace ℝ ∧
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      IsPreconnected U ∧ IsPreconnected V ∧ U ≠ Set.univ ∧ V ≠ Set.univ ∧
      ContinuousOn u U ∧ ContinuousOn v V ∧
      SatisfiesComparisonWithConesOn U u ∧ SatisfiesComparisonWithConesOn V v ∧
      SatisfiesComparisonWithConesOn
        {p : Metric.ProdL1 ℝ ℝ | p.fst ∈ U ∧ p.snd ∈ V}
        (fun p ↦ u p.fst + v p.snd) := by
  let U : Set ℝ := Metric.ball 0 1
  let u : ℝ → ℝ := fun x ↦ x
  let v : ℝ → ℝ := fun y ↦ 2 * y
  have hU_conn : IsPreconnected U := by
    rw [show U = Ioo (0 - 1) (0 + 1) from Real.ball_eq_Ioo 0 1]
    exact isPreconnected_Ioo
  have hU_ne : U ≠ Set.univ := fun h ↦ by
    have h1 : (1 : ℝ) ∈ U := by rw [h]; trivial
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg zero_le_one] at h1
    linarith
  have hu_cont : ContinuousOn u U := continuousOn_id
  have hv_cont : ContinuousOn v U := (continuous_const.mul continuous_id).continuousOn
  have hu : SatisfiesComparisonWithConesOn U u :=
    satisfiesComparisonWithConesOn_continuousLinearMap U (ContinuousLinearMap.id ℝ ℝ)
  have hv : SatisfiesComparisonWithConesOn U v :=
    satisfiesComparisonWithConesOn_continuousLinearMap U ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  exact ⟨inferInstance, inferInstance, isOpen_ball, isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩,
    ⟨0, mem_ball_self zero_lt_one⟩, hU_conn, hU_conn, hU_ne, hU_ne, hu_cont, hv_cont, hu, hv,
    comparisonWithConesOn_prodL1 isOpen_ball isOpen_ball hu_cont hv_cont hu hv⟩

/-- Joint non-vacuity witness for the supplementary scaled $\ell^2 \to \ell^1$ comparison result
(`comparisonWithConesOn_prodL1_of_scaled_prodL2`): on
`W = Metric.ball (0 : ℝ) 1 ×ˢ Metric.ball (0 : ℝ) 1`, `w (x, y) = x + 2 * y` satisfies comparison
with cones on every scaled $\ell^2$-product `Metric.ProdL2 ℝ (Metric.ScaledMetric r ℝ)` (`r ≠ 0`)
and consequently on `Metric.ProdL1 ℝ ℝ`. -/
theorem comparisonWithConesOn_prodL1_of_scaled_prodL2_witness :
    let W : Set (ℝ × ℝ) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let w : ℝ × ℝ → ℝ := fun p ↦ p.1 + 2 * p.2
    ProperSpace ℝ ∧ TauCeti.IsGeodesicSpace ℝ ∧ IsOpen W ∧ W.Nonempty ∧ W ≠ Set.univ ∧
      ContinuousOn w W ∧
      (∀ (r : ℝ≥0) [NeZero r],
        SatisfiesComparisonWithConesOn
          {p : Metric.ProdL2 ℝ (Metric.ScaledMetric r ℝ) | (p.fst, p.snd.val) ∈ W}
          (fun p ↦ w (p.fst, p.snd.val))) ∧
      SatisfiesComparisonWithConesOn
        {p : Metric.ProdL1 ℝ ℝ | (p.fst, p.snd) ∈ W}
        (fun p ↦ w (p.fst, p.snd)) := by
  let W : Set (ℝ × ℝ) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
  let w : ℝ × ℝ → ℝ := fun p ↦ p.1 + 2 * p.2
  have hW_open : IsOpen W := isOpen_ball.prod isOpen_ball
  have hW_ne : W ≠ Set.univ := fun h ↦ by
    have h1 : ((1 : ℝ), (0 : ℝ)) ∈ W := by rw [h]; trivial
    have h1' : (1 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := h1.1
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg zero_le_one] at h1'
    linarith
  have hw_cont : ContinuousOn w W :=
    (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
  have hw_scaled : ∀ (r : ℝ≥0) [NeZero r],
      SatisfiesComparisonWithConesOn
        {p : Metric.ProdL2 ℝ (Metric.ScaledMetric r ℝ) | (p.fst, p.snd.val) ∈ W}
        (fun p ↦ w (p.fst, p.snd.val)) := by
    intro r _
    let e := prodL2ScaledRealIsometryEquiv r
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (0 : Fin 2) + (2 / (r : ℝ)) • EuclideanSpace.proj (1 : Fin 2)
    let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      e.symm ⁻¹' {p : Metric.ProdL2 ℝ (Metric.ScaledMetric r ℝ) | (p.fst, p.snd.val) ∈ W}
    have hpre : e ⁻¹' Ω₂ =
        {p : Metric.ProdL2 ℝ (Metric.ScaledMetric r ℝ) | (p.fst, p.snd.val) ∈ W} := by
      ext p
      simp [Ω₂]
    have hcomp : ((L : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ e) =
        fun p : Metric.ProdL2 ℝ (Metric.ScaledMetric r ℝ) ↦ w (p.fst, p.snd.val) := by
      ext p
      have hr : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne r)
      simp only [Function.comp_apply, L, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
      change p.fst + 2 / (r : ℝ) * ((r : ℝ) * p.snd.val) = p.fst + 2 * p.snd.val
      field_simp [hr]
    have hres := satisfiesComparisonWithConesOn_comp_isometryEquiv e
      (satisfiesComparisonWithConesOn_continuousLinearMap Ω₂ L)
    rwa [hpre, hcomp] at hres
  exact ⟨inferInstance, inferInstance, hW_open,
    ⟨(0, 0), mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩, hW_ne, hw_cont, hw_scaled,
    comparisonWithConesOn_prodL1_of_scaled_prodL2 hw_cont hw_scaled⟩

end Witnesses

end Papers.arxiv_2508_17106

end
