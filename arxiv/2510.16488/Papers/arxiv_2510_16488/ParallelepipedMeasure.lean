module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2510_16488.SphericalReduction

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Euclidean Hausdorff Measures of Parallelepiped Skeletons and Boundaries

This module connects the algebraic edge-length and facet-area functionals
`CentredParallelepiped.totalEdgeLength` and `CentredParallelepiped.totalFacetArea` from
`Papers.arxiv_2510_16488.SphericalReduction` directly to genuine Euclidean Hausdorff measures
(`μHE[d]`):

1. **The $1$-skeleton and `μHE[1]`**: Each edge segment `CentredParallelepiped.edgeSegment P i ε`
   is an affine translate of the linear image of `[0, 1]` along `P.edgeVec i` and has
   $1$-dimensional Euclidean Hausdorff measure `‖P.edgeVec i‖`. Distinct positively indexed edge
   segments intersect in at most one point, so `μHE[1]` of `P.oneSkeleton` equals
   `ENNReal.ofReal P.totalEdgeLength` for all dimensions `n`.
2. **Facets, topological boundary, and `μHE[n - 1]`**: For `P : CentredParallelepiped (m + 1)`, the
   topological boundary `frontier P.toSet` is the union of the $2(m + 1)$ facets
   `CentredParallelepiped.facet P i b`. Each facet is an affine translate of the linear image of
   the unit cube `[-1/2, 1/2]^m` under the remaining $m$ edge vectors, so its $m$-dimensional
   Euclidean Hausdorff measure `μHE[m]` equals `√(det G_{-i,-i})` via `LinearMap.normDet`. Distinct
   facets are `μHE[m]`-almost everywhere disjoint, yielding
   `μHE[m] (frontier P.toSet) = ENNReal.ofReal P.totalFacetArea`.

## Main declarations

* **Edge segments and the $1$-skeleton**:
  `CentredParallelepiped.edgeSegment`,
  `CentredParallelepiped.edgeSegment_def`,
  `CentredParallelepiped.edgeSegment_update`,
  `CentredParallelepiped.edgeSegment_eq_vadd_linearImage`,
  `CentredParallelepiped.mem_edgeSegment_iff`,
  `CentredParallelepiped.isCompact_edgeSegment`,
  `CentredParallelepiped.edgeSegment_subset_toSet`,
  `CentredParallelepiped.vertex_mem_edgeSegment`,
  `CentredParallelepiped.oneSkeleton`,
  `CentredParallelepiped.oneSkeleton_def`,
  `CentredParallelepiped.oneSkeleton_eq_biUnion_pos`,
  `CentredParallelepiped.isCompact_oneSkeleton`,
  `CentredParallelepiped.oneSkeleton_subset_toSet`,
  `CentredParallelepiped.flipSigns_oneSkeleton`,
  `CentredParallelepiped.reindex_oneSkeleton`,
  `CentredParallelepiped.euclideanHausdorffMeasure_edgeSegment`,
  `CentredParallelepiped.subsingleton_inter_edgeSegment`,
  `CentredParallelepiped.aedisjoint_edgeSegment`,
  `CentredParallelepiped.euclideanHausdorffMeasure_oneSkeleton`.
* **Facets, boundary decomposition, and hypersurface measure**:
  `CentredParallelepiped.facet`,
  `CentredParallelepiped.facet_def`,
  `CentredParallelepiped.mem_facet_iff`,
  `CentredParallelepiped.facet_subset_toSet`,
  `CentredParallelepiped.isCompact_facet`,
  `CentredParallelepiped.frontier_toSet_eq_biUnion_facet`,
  `CentredParallelepiped.oneSkeleton_subset_frontier_toSet`,
  `CentredParallelepiped.euclideanHausdorffMeasure_facet`,
  `CentredParallelepiped.aedisjoint_facet`,
  `CentredParallelepiped.euclideanHausdorffMeasure_frontier`,
  `CentredParallelepiped.euclideanHausdorffMeasure_sub_one_frontier`,
  `euclideanHausdorffMeasure_frontier_fin_two_eq_oneSkeleton`.

## Source correspondence

* `main.tex` (`arXiv:2510.16488v4`):
  - Section 3 (`\label{eq:L-formula}`, `lines 256–263`):
    `CentredParallelepiped.edgeSegment`,
    `CentredParallelepiped.oneSkeleton`,
    `CentredParallelepiped.euclideanHausdorffMeasure_edgeSegment`,
    `CentredParallelepiped.aedisjoint_edgeSegment`,
    `CentredParallelepiped.euclideanHausdorffMeasure_oneSkeleton`.
  - Section 4 (`\label{eq:S-gram}`, `lines 403–409`):
    `CentredParallelepiped.facet`,
    `CentredParallelepiped.frontier_toSet_eq_biUnion_facet`,
    `CentredParallelepiped.euclideanHausdorffMeasure_facet`,
    `CentredParallelepiped.aedisjoint_facet`,
    `CentredParallelepiped.euclideanHausdorffMeasure_frontier`,
    `CentredParallelepiped.euclideanHausdorffMeasure_sub_one_frontier`,
    `euclideanHausdorffMeasure_frontier_fin_two_eq_oneSkeleton`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix NNReal Pointwise

namespace Papers.arxiv_2510_16488

namespace CentredParallelepiped

/-! ### Basis Coordinate Helpers -/

section Coordinates

private lemma toBasis_repr_edgeVec {n : ℕ} (P : CentredParallelepiped n) (i j : Fin n) :
    P.toBasis.repr (P.edgeVec i) j = if i = j then 1 else 0 := by
  rw [← P.toBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]

private lemma toBasis_repr_sum_smul {n : ℕ} (P : CentredParallelepiped n) (t : Fin n → ℝ)
    (j : Fin n) :
    P.toBasis.repr (∑ i, t i • P.edgeVec i) j = t j := by
  rw [← Module.Basis.equivFun_apply, map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, ← P.toBasis_apply, Module.Basis.equivFun_self]
  simp

private lemma sum_repr_smul_edgeVec {n : ℕ} (P : CentredParallelepiped n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, P.toBasis.repr x i • P.edgeVec i = x := by
  simpa only [toBasis_apply] using P.toBasis.sum_repr x

/-- The `j`-th coordinate of `P.vertex ε` in `P.toBasis` is `1 / 2` if `ε j = true` and
`-(1 / 2)` if `ε j = false`. -/
@[simp]
theorem toBasis_repr_vertex {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) (j : Fin n) :
    P.toBasis.repr (P.vertex ε) j = if ε j then 1 / 2 else -(1 / 2) := by
  rw [vertex_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, toBasis_repr_sum_smul]
  cases ε j <;> norm_num

/-- A vector `x` belongs to `P.toSet` if and only if all of its coordinates in `P.toBasis` lie in
`[-(1 / 2), 1 / 2]`. -/
theorem mem_toSet_iff_toBasis_repr {n : ℕ} {P : CentredParallelepiped n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.toSet ↔ ∀ i : Fin n, P.toBasis.repr x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [mem_toSet_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    rw [toBasis_repr_sum_smul]
    exact abs_le.mp (ht i)
  · intro hx
    exact ⟨fun i ↦ P.toBasis.repr x i, fun i ↦ abs_le.mpr (hx i),
      (P.sum_repr_smul_edgeVec x).symm⟩

end Coordinates

/-! ### 1-Skeleton and $1$-Dimensional Euclidean Hausdorff Measure -/

section OneSkeleton

/-- The closed line segment joining the two vertices of `P` obtained by setting the `i`-th sign of
`ε` to `false` and `true`. -/
@[expose] noncomputable def edgeSegment {n : ℕ} (P : CentredParallelepiped n) (i : Fin n)
    (ε : Fin n → Bool) : Set (EuclideanSpace ℝ (Fin n)) :=
  segment ℝ (P.vertex (Function.update ε i false)) (P.vertex (Function.update ε i true))

/-- Definitional unfolding of `CentredParallelepiped.edgeSegment`. -/
theorem edgeSegment_def {n : ℕ} (P : CentredParallelepiped n) (i : Fin n) (ε : Fin n → Bool) :
    P.edgeSegment i ε =
      segment ℝ (P.vertex (Function.update ε i false)) (P.vertex (Function.update ε i true)) :=
  rfl

/-- Updating the `i`-th coordinate of `ε` does not change `P.edgeSegment i ε`. -/
@[simp]
theorem edgeSegment_update {n : ℕ} (P : CentredParallelepiped n) (i : Fin n) (ε : Fin n → Bool)
    (b : Bool) :
    P.edgeSegment i (Function.update ε i b) = P.edgeSegment i ε := by
  simp only [edgeSegment_def, Function.update_idem]

private lemma vertex_update_true_sub_false {n : ℕ} (P : CentredParallelepiped n) (i : Fin n)
    (ε : Fin n → Bool) :
    P.vertex (Function.update ε i true) - P.vertex (Function.update ε i false) = P.edgeVec i := by
  rw [vertex_def, vertex_def, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [Function.update_self, ↓reduceIte, one_smul, Bool.false_eq_true, neg_smul]
    module
  · intro j _ hji
    simp only [Function.update_of_ne hji, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Each edge segment is the translate by `P.vertex (Function.update ε i false)` of the linear
image of `[0, 1]` along `P.edgeVec i`. -/
theorem edgeSegment_eq_vadd_linearImage {n : ℕ} (P : CentredParallelepiped n) (i : Fin n)
    (ε : Fin n → Bool) :
    P.edgeSegment i ε =
      P.vertex (Function.update ε i false) +ᵥ
        (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin n)) (P.edgeVec i) ''
          Set.Icc (0 : ℝ) 1) := by
  rw [edgeSegment_def, segment_eq_image', P.vertex_update_true_sub_false i ε, ← Set.image_vadd,
    ← Set.image_comp]
  rfl

/-- Coordinate characterization of `P.edgeSegment i ε` in `P.toBasis`: the `i`-th coordinate lies
in `[-(1 / 2), 1 / 2]` and every other coordinate `j ≠ i` equals `±(1 / 2)` according to `ε j`. -/
theorem mem_edgeSegment_iff {n : ℕ} {P : CentredParallelepiped n} {i : Fin n}
    {ε : Fin n → Bool} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.edgeSegment i ε ↔
      P.toBasis.repr x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        ∀ j : Fin n, j ≠ i → P.toBasis.repr x j = if ε j then 1 / 2 else -(1 / 2) := by
  rw [edgeSegment_eq_vadd_linearImage, Set.mem_vadd_set]
  constructor
  · rintro ⟨_, ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩, rfl⟩
    refine ⟨?_, fun j hji ↦ ?_⟩
    · simp only [vadd_eq_add, LinearMap.toSpanSingleton_apply, map_add, map_smul, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toBasis_repr_vertex,
        Function.update_self, Bool.false_eq_true, ↓reduceIte, toBasis_repr_edgeVec, mul_one,
        Set.mem_Icc]
      constructor <;> linarith
    · have hij : i ≠ j := hji.symm
      simp only [vadd_eq_add, LinearMap.toSpanSingleton_apply, map_add, map_smul, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toBasis_repr_vertex,
        Function.update_of_ne hji, toBasis_repr_edgeVec, hij, ↓reduceIte, mul_zero, add_zero]
  · rintro ⟨⟨hxi_lo, hxi_hi⟩, hxj⟩
    refine ⟨(P.toBasis.repr x i + 1 / 2) • P.edgeVec i,
      ⟨P.toBasis.repr x i + 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    apply P.toBasis.repr.injective
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [vadd_eq_add, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, toBasis_repr_vertex, Function.update_self, Bool.false_eq_true,
        ↓reduceIte, toBasis_repr_edgeVec, mul_one]
      ring
    · have hij : i ≠ j := Ne.symm hji
      simp only [vadd_eq_add, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, toBasis_repr_vertex, Function.update_of_ne hji,
        toBasis_repr_edgeVec, hij, ↓reduceIte, mul_zero, add_zero, hxj j hji]

/-- Every edge segment of `P` is compact. -/
theorem isCompact_edgeSegment {n : ℕ} (P : CentredParallelepiped n) (i : Fin n)
    (ε : Fin n → Bool) : IsCompact (P.edgeSegment i ε) := by
  rw [P.edgeSegment_eq_vadd_linearImage i ε]
  exact (isCompact_Icc.image
    (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin n))
      (P.edgeVec i)).continuous_of_finiteDimensional).vadd _

/-- Every edge segment of `P` is contained in `P.toSet`. -/
theorem edgeSegment_subset_toSet {n : ℕ} (P : CentredParallelepiped n) (i : Fin n)
    (ε : Fin n → Bool) : P.edgeSegment i ε ⊆ P.toSet := by
  rw [edgeSegment_def]
  exact P.convex_toSet.segment_subset (P.vertex_mem_toSet _) (P.vertex_mem_toSet _)

/-- The vertex `P.vertex ε` belongs to `P.edgeSegment i ε` for every direction `i`. -/
theorem vertex_mem_edgeSegment {n : ℕ} (P : CentredParallelepiped n) (i : Fin n)
    (ε : Fin n → Bool) : P.vertex ε ∈ P.edgeSegment i ε := by
  rw [edgeSegment_def]
  cases h : ε i
  · have hε : Function.update ε i false = ε := Function.update_eq_self_iff.mpr h.symm
    rw [hε]
    exact left_mem_segment ℝ _ _
  · have hε : Function.update ε i true = ε := Function.update_eq_self_iff.mpr h.symm
    rw [hε]
    exact right_mem_segment ℝ _ _

/-- The $1$-skeleton of `P`, defined as the union of all edge segments of `P`. -/
@[expose] noncomputable def oneSkeleton {n : ℕ} (P : CentredParallelepiped n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ (i : Fin n) (ε : Fin n → Bool), P.edgeSegment i ε

/-- Definitional unfolding of `CentredParallelepiped.oneSkeleton`. -/
theorem oneSkeleton_def {n : ℕ} (P : CentredParallelepiped n) :
    P.oneSkeleton = ⋃ (i : Fin n) (ε : Fin n → Bool), P.edgeSegment i ε :=
  rfl

/-- `P.oneSkeleton` is the finite union of `P.edgeSegment p.1 p.2.1` indexed irredundantly by
`p : Σ i : Fin n, {ε : Fin n → Bool // ε i = true}`, so that each of the $n \cdot 2^{n-1}$ edges
appears once. -/
theorem oneSkeleton_eq_biUnion_pos {n : ℕ} (P : CentredParallelepiped n) :
    P.oneSkeleton =
      ⋃ p ∈ (Finset.univ : Finset (Σ i : Fin n, {ε : Fin n → Bool // ε i = true})),
        P.edgeSegment p.1 p.2.1 := by
  ext x
  simp only [oneSkeleton_def, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Sigma.exists,
    Subtype.exists]
  constructor
  · rintro ⟨i, ε, hx⟩
    exact ⟨i, Function.update ε i true, Function.update_self i true ε, by simpa using hx⟩
  · rintro ⟨i, ε, _, hx⟩
    exact ⟨i, ε, hx⟩

/-- The $1$-skeleton of `P` is compact. -/
theorem isCompact_oneSkeleton {n : ℕ} (P : CentredParallelepiped n) : IsCompact P.oneSkeleton := by
  rw [oneSkeleton_def]
  exact isCompact_iUnion fun i ↦ isCompact_iUnion fun ε ↦ P.isCompact_edgeSegment i ε

/-- The $1$-skeleton of `P` is contained in `P.toSet`. -/
theorem oneSkeleton_subset_toSet {n : ℕ} (P : CentredParallelepiped n) :
    P.oneSkeleton ⊆ P.toSet := by
  rw [oneSkeleton_def]
  exact Set.iUnion₂_subset fun i ε ↦ P.edgeSegment_subset_toSet i ε

/-- Flipping edge signs preserves the $1$-skeleton of `P`. -/
@[simp]
theorem flipSigns_oneSkeleton {n : ℕ} (P : CentredParallelepiped n) (δ : Fin n → Bool) :
    (P.flipSigns δ).oneSkeleton = P.oneSkeleton := by
  have hedge : ∀ (i : Fin n) (ε : Fin n → Bool),
      (P.flipSigns δ).edgeSegment i ε = P.edgeSegment i (fun j ↦ ε j == δ j) := by
    intro i ε
    rw [edgeSegment_def, edgeSegment_def, flipSigns_vertex, flipSigns_vertex]
    have h0 : (fun j ↦ Function.update ε i false j == δ j) =
        Function.update (fun j ↦ ε j == δ j) i (!δ i) := by
      ext j
      by_cases hji : j = i
      · subst hji; cases δ j <;> simp
      · simp [hji]
    have h1 : (fun j ↦ Function.update ε i true j == δ j) =
        Function.update (fun j ↦ ε j == δ j) i (δ i) := by
      ext j
      by_cases hji : j = i
      · subst hji; cases δ j <;> simp
      · simp [hji]
    rw [h0, h1]
    cases hδ : δ i
    · simp only [Bool.not_false]
      exact segment_symm ℝ _ _
    · simp only [Bool.not_true]
  ext x
  simp only [oneSkeleton_def, Set.mem_iUnion, hedge]
  constructor
  · rintro ⟨i, ε, hx⟩
    exact ⟨i, fun j ↦ ε j == δ j, hx⟩
  · rintro ⟨i, ε, hx⟩
    refine ⟨i, fun j ↦ ε j == δ j, ?_⟩
    have hinv : (fun j ↦ (ε j == δ j) == δ j) = ε := by
      ext j
      cases ε j <;> cases δ j <;> rfl
    rwa [hinv]

/-- Reindexing edge vectors preserves the $1$-skeleton of `P`. -/
@[simp]
theorem reindex_oneSkeleton {n : ℕ} (P : CentredParallelepiped n) (σ : Equiv.Perm (Fin n)) :
    (P.reindex σ).oneSkeleton = P.oneSkeleton := by
  have hedge : ∀ (i : Fin n) (ε : Fin n → Bool),
      (P.reindex σ).edgeSegment i ε = P.edgeSegment (σ i) (ε ∘ σ.symm) := by
    intro i ε
    rw [edgeSegment_def, edgeSegment_def, reindex_vertex, reindex_vertex]
    have hup : ∀ b : Bool,
        Function.update ε i b ∘ σ.symm = Function.update (ε ∘ σ.symm) (σ i) b := by
      intro b
      ext j
      by_cases hj : j = σ i
      · subst hj; simp
      · have hne : σ.symm j ≠ i := fun h ↦ hj (by rw [← h, σ.apply_symm_apply])
        simp [hj, hne]
    rw [hup false, hup true]
  ext x
  simp only [oneSkeleton_def, Set.mem_iUnion, hedge]
  constructor
  · rintro ⟨i, ε, hx⟩
    exact ⟨σ i, ε ∘ σ.symm, hx⟩
  · rintro ⟨j, ε, hx⟩
    refine ⟨σ.symm j, ε ∘ σ, ?_⟩
    have hcomp : (ε ∘ σ) ∘ σ.symm = ε := by ext k; simp
    simpa [hcomp] using hx

/-- The $1$-dimensional Euclidean Hausdorff measure of `P.edgeSegment i ε` is `‖P.edgeVec i‖`. -/
theorem euclideanHausdorffMeasure_edgeSegment {n : ℕ} (P : CentredParallelepiped n) (i : Fin n)
    (ε : Fin n → Bool) :
    μHE[1] (P.edgeSegment i ε) = ENNReal.ofReal ‖P.edgeVec i‖ := by
  let f : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin n)) (P.edgeVec i)
  have h1 : (1 : ℕ) = Module.finrank ℝ ℝ := (Module.finrank_self ℝ).symm
  rw [P.edgeSegment_eq_vadd_linearImage i ε, measure_vadd, h1,
    f.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, f.normDet_eq_norm_apply_one,
    Real.volume_Icc]
  simp [f]

/-- Two distinct positively indexed edge segments of `P` intersect in at most a single point. -/
theorem subsingleton_inter_edgeSegment {n : ℕ} (P : CentredParallelepiped n)
    {i₁ i₂ : Fin n} {ε₁ ε₂ : Fin n → Bool} (hε₁ : ε₁ i₁ = true) (hε₂ : ε₂ i₂ = true)
    (hne : (i₁, ε₁) ≠ (i₂, ε₂)) :
    (P.edgeSegment i₁ ε₁ ∩ P.edgeSegment i₂ ε₂).Subsingleton := by
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  rw [mem_edgeSegment_iff] at hx₁ hx₂ hy₁ hy₂
  by_cases hi : i₁ = i₂
  · subst hi
    have hε_ne : ε₁ ≠ ε₂ := fun h ↦ hne (congrArg (i₁, ·) h)
    have hex : ∃ k : Fin n, ε₁ k ≠ ε₂ k := by
      by_contra hall
      push Not at hall
      exact hε_ne (funext hall)
    obtain ⟨k, hk⟩ := hex
    have hki : k ≠ i₁ := by
      intro hkeq
      subst hkeq
      exact hk (hε₁.trans hε₂.symm)
    have hxk := (hx₁.2 k hki).symm.trans (hx₂.2 k hki)
    cases h1 : ε₁ k <;> cases h2 : ε₂ k
    · exact absurd (h1.trans h2.symm) hk
    · rw [h1, h2] at hxk; norm_num at hxk
    · rw [h1, h2] at hxk; norm_num at hxk
    · exact absurd (h1.trans h2.symm) hk
  · apply P.toBasis.repr.injective
    ext j
    by_cases hj₁ : j = i₁
    · subst hj₁
      exact (hx₂.2 j hi).trans (hy₂.2 j hi).symm
    · exact (hx₁.2 j hj₁).trans (hy₁.2 j hj₁).symm

/-- Distinct positively indexed edge segments of `P` are almost everywhere disjoint with respect
to `μHE[1]`. -/
theorem aedisjoint_edgeSegment {n : ℕ} (P : CentredParallelepiped n)
    {i₁ i₂ : Fin n} {ε₁ ε₂ : Fin n → Bool} (hε₁ : ε₁ i₁ = true) (hε₂ : ε₂ i₂ = true)
    (hne : (i₁, ε₁) ≠ (i₂, ε₂)) :
    AEDisjoint μHE[1] (P.edgeSegment i₁ ε₁) (P.edgeSegment i₂ ε₂) := by
  change μHE[1] (P.edgeSegment i₁ ε₁ ∩ P.edgeSegment i₂ ε₂) = 0
  have hsub := P.subsingleton_inter_edgeSegment hε₁ hε₂ hne
  have h0 : μH[(1 : ℝ≥0)] (P.edgeSegment i₁ ε₁ ∩ P.edgeSegment i₂ ε₂) = 0 :=
    hausdorffMeasure_of_dimH_lt (by simp [hsub.dimH_zero])
  have h0' : μH[(1 : ℕ)] (P.edgeSegment i₁ ε₁ ∩ P.edgeSegment i₂ ε₂) = 0 := by simpa using h0
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, h0', smul_zero]

private lemma card_sign_pos {n : ℕ} (i : Fin n) :
    Fintype.card {ε : Fin n → Bool // ε i = true} = 2 ^ (n - 1) := by
  let S : Finset (Fin n) := Finset.univ.erase i
  let e : {ε : Fin n → Bool // ε i = true} ≃ (S → Bool) :=
    { toFun := fun ε j ↦ ε.1 j.1
      invFun := fun g ↦ ⟨fun j ↦ if h : j = i then true else
        g ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩, by simp⟩
      left_inv := fun ⟨ε, hε⟩ ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [hε]
        · simp [hj])
      right_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- The $1$-dimensional Euclidean Hausdorff measure of `P.oneSkeleton` equals
`ENNReal.ofReal P.totalEdgeLength` in every dimension `n : ℕ` (including `n = 0`). -/
theorem euclideanHausdorffMeasure_oneSkeleton {n : ℕ} (P : CentredParallelepiped n) :
    μHE[1] P.oneSkeleton = ENNReal.ofReal P.totalEdgeLength := by
  by_cases hn : n = 0
  · subst hn
    have hempty : P.oneSkeleton = ∅ := by
      rw [oneSkeleton_def]
      simp
    rw [hempty, measure_empty, totalEdgeLength_def]
    simp
  · rw [P.oneSkeleton_eq_biUnion_pos, MeasureTheory.measure_biUnion_finset₀]
    · simp_rw [P.euclideanHausdorffMeasure_edgeSegment]
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, card_sign_pos, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← Finset.mul_sum]
      rw [totalEdgeLength_def]
      simp only [hn, ↓reduceIte]
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    · intro p₁ _ p₂ _ hpne
      refine P.aedisjoint_edgeSegment p₁.2.2 p₂.2.2 fun heq ↦ hpne ?_
      rcases p₁ with ⟨i₁, ε₁, hε₁⟩
      rcases p₂ with ⟨i₂, ε₂, hε₂⟩
      injection heq with hi hε
      subst hi hε
      rfl
    · intro p _
      exact (P.isCompact_edgeSegment p.1 p.2.1).isClosed.measurableSet.nullMeasurableSet

end OneSkeleton

/-! ### Facets, Boundary Decomposition, and $(n - 1)$-Dimensional Hausdorff Measure -/

section Facets

/-- The facet of `P : CentredParallelepiped (m + 1)` in coordinate direction `i` with sign `b`,
consisting of all `x ∈ P.toSet` whose `i`-th coordinate in `P.toBasis` equals `1 / 2` (for
`b = true`) or `-(1 / 2)` (for `b = false`). -/
@[expose] noncomputable def facet {m : ℕ} (P : CentredParallelepiped (m + 1)) (i : Fin (m + 1))
    (b : Bool) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x ∈ P.toSet | P.toBasis.repr x i = if b then 1 / 2 else -(1 / 2)}

/-- Definitional unfolding of `CentredParallelepiped.facet`. -/
theorem facet_def {m : ℕ} (P : CentredParallelepiped (m + 1)) (i : Fin (m + 1)) (b : Bool) :
    P.facet i b = {x ∈ P.toSet | P.toBasis.repr x i = if b then 1 / 2 else -(1 / 2)} :=
  rfl

/-- Membership characterization for `CentredParallelepiped.facet`. -/
theorem mem_facet_iff {m : ℕ} {P : CentredParallelepiped (m + 1)} {i : Fin (m + 1)} {b : Bool}
    {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ P.facet i b ↔
      x ∈ P.toSet ∧ P.toBasis.repr x i = if b then 1 / 2 else -(1 / 2) :=
  Iff.rfl

/-- Every facet of `P` is contained in `P.toSet`. -/
theorem facet_subset_toSet {m : ℕ} (P : CentredParallelepiped (m + 1)) (i : Fin (m + 1))
    (b : Bool) : P.facet i b ⊆ P.toSet :=
  fun _ hx ↦ hx.1

/-- Every facet of `P` is compact. -/
theorem isCompact_facet {m : ℕ} (P : CentredParallelepiped (m + 1)) (i : Fin (m + 1))
    (b : Bool) : IsCompact (P.facet i b) := by
  rw [facet_def]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ P.toBasis.repr x i := by
    change Continuous ((fun p : Fin (m + 1) → ℝ ↦ p i) ∘ P.toBasis.equivFunL)
    exact (continuous_apply i).comp P.toBasis.equivFunL.continuous
  exact P.isCompact_toSet.inter_right (isClosed_eq hcont continuous_const)

/-- The topological boundary `frontier P.toSet` of a centred parallelepiped in dimension `m + 1`
is the union of its $2(m + 1)$ facets `P.facet i b`. -/
theorem frontier_toSet_eq_biUnion_facet {m : ℕ} (P : CentredParallelepiped (m + 1)) :
    frontier P.toSet = ⋃ (i : Fin (m + 1)) (b : Bool), P.facet i b := by
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₜ (Fin (m + 1) → ℝ) :=
    P.toBasis.equivFunL.toHomeomorph
  let B : Set (Fin (m + 1) → ℝ) :=
    Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hpre : P.toSet = e ⁻¹' B := by
    ext x
    rw [mem_toSet_iff_toBasis_repr]
    simp only [e, B, ContinuousLinearEquiv.coe_toHomeomorph, Module.Basis.equivFunL_apply,
      Set.mem_preimage, Set.mem_univ_pi]
  have hint_B : interior B =
      Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    simp only [B, interior_pi_set Set.finite_univ, interior_Icc]
  have hint : interior P.toSet =
      {x | ∀ i : Fin (m + 1), P.toBasis.repr x i ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)} := by
    rw [hpre, ← e.preimage_interior, hint_B]
    ext x
    simp only [e, ContinuousLinearEquiv.coe_toHomeomorph, Module.Basis.equivFunL_apply,
      Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
  rw [P.isCompact_toSet.isClosed.frontier_eq, hint]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion, mem_facet_iff]
  constructor
  · rintro ⟨hxP, hxnot⟩
    push Not at hxnot
    obtain ⟨i, hi⟩ := hxnot
    have hxi : P.toBasis.repr x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      mem_toSet_iff_toBasis_repr.mp hxP i
    rcases eq_or_lt_of_le hxi.1 with hlo | hlo
    · exact ⟨i, false, hxP, by simp [← hlo]⟩
    · rcases eq_or_lt_of_le hxi.2 with hhi | hhi
      · exact ⟨i, true, hxP, by simp [hhi]⟩
      · exact absurd ⟨hlo, hhi⟩ hi
  · rintro ⟨i, b, hxP, hxi⟩
    refine ⟨hxP, fun hall ↦ ?_⟩
    have hioo := hall i
    rw [hxi] at hioo
    cases b <;> simp at hioo

/-- In dimension `m + 2 ≥ 2`, the entire $1$-skeleton of `P` lies in `frontier P.toSet`. -/
theorem oneSkeleton_subset_frontier_toSet {m : ℕ} (P : CentredParallelepiped (m + 2)) :
    P.oneSkeleton ⊆ frontier P.toSet := by
  rw [oneSkeleton_def, P.frontier_toSet_eq_biUnion_facet]
  refine Set.iUnion₂_subset fun i ε x hx ↦ ?_
  have hex : ∃ j : Fin (m + 2), j ≠ i := by
    by_cases hi : i = 0
    · exact ⟨1, by rw [hi]; simp⟩
    · exact ⟨0, Ne.symm hi⟩
  obtain ⟨j, hji⟩ := hex
  have hxP : x ∈ P.toSet := P.edgeSegment_subset_toSet i ε hx
  have hxj : P.toBasis.repr x j = if ε j then 1 / 2 else -(1 / 2) :=
    (mem_edgeSegment_iff.mp hx).2 j hji
  exact Set.mem_iUnion₂.mpr ⟨j, ε j, hxP, hxj⟩

private noncomputable def facetLinearMap {m : ℕ} (P : CentredParallelepiped (m + 1))
    (i : Fin (m + 1)) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ fun j : Fin m ↦ P.edgeVec (i.succAbove j)

private lemma facetLinearMap_apply {m : ℕ} (P : CentredParallelepiped (m + 1))
    (i : Fin (m + 1)) (u : EuclideanSpace ℝ (Fin m)) :
    P.facetLinearMap i u = ∑ j : Fin m, u j • P.edgeVec (i.succAbove j) := by
  rw [facetLinearMap, Module.Basis.constr_apply_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.basisFun_repr]

private lemma normDet_facetLinearMap {m : ℕ} (P : CentredParallelepiped (m + 1))
    (i : Fin (m + 1)) :
    (P.facetLinearMap i).normDet =
      √((P.gramMatrix.submatrix i.succAbove i.succAbove).det) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have hsq : (P.facetLinearMap i).normDet ^ 2 =
      (P.gramMatrix.submatrix i.succAbove i.succAbove).det := by
    have hgram := (P.facetLinearMap i).normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hgram
    rw [hgram]
    congr 1
    ext a c
    have hb_apply : ∀ j : Fin m, P.facetLinearMap i (b j) = P.edgeVec (i.succAbove j) := by
      intro j
      simp [facetLinearMap, b]
    rw [Matrix.gram_apply, hb_apply, hb_apply, Matrix.submatrix_apply, P.gramMatrix_apply]
  rw [← Real.sqrt_sq (P.facetLinearMap i).normDet_nonneg, hsq]

private lemma facet_eq_vadd_image_facetLinearMap {m : ℕ} (P : CentredParallelepiped (m + 1))
    (i : Fin (m + 1)) (b : Bool) :
    P.facet i b =
      ((if b then (1 / 2 : ℝ) else -(1 / 2)) • P.edgeVec i) +ᵥ
        (P.facetLinearMap i ''
          (WithLp.ofLp ⁻¹'
            Set.Icc (fun _ : Fin m ↦ -(1 / 2 : ℝ)) (fun _ : Fin m ↦ (1 / 2 : ℝ)))) := by
  let s : ℝ := if b then 1 / 2 else -(1 / 2)
  ext x
  rw [mem_facet_iff, Set.mem_vadd_set]
  constructor
  · rintro ⟨hxP, hxi⟩
    have hxi' : P.toBasis.repr x i = s := hxi
    let u : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun j : Fin m ↦ P.toBasis.repr x (i.succAbove j)
    have hu : u ∈ WithLp.ofLp ⁻¹'
        Set.Icc (fun _ : Fin m ↦ -(1 / 2 : ℝ)) (fun _ : Fin m ↦ (1 / 2 : ℝ)) := by
      rw [Set.mem_preimage, Set.mem_Icc]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · exact (mem_toSet_iff_toBasis_repr.mp hxP (i.succAbove j)).1
      · exact (mem_toSet_iff_toBasis_repr.mp hxP (i.succAbove j)).2
    refine ⟨P.facetLinearMap i u, ⟨u, hu, rfl⟩, ?_⟩
    rw [vadd_eq_add, P.facetLinearMap_apply i u]
    have hsum := P.sum_repr_smul_edgeVec x
    rw [Fin.sum_univ_succAbove _ i, hxi'] at hsum
    exact hsum
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [Set.mem_preimage, Set.mem_Icc] at hu
    let t : Fin (m + 1) → ℝ := i.insertNth s u.ofLp
    have hsum : s • P.edgeVec i + P.facetLinearMap i u = ∑ k : Fin (m + 1), t k • P.edgeVec k := by
      rw [Fin.sum_univ_succAbove _ i]
      simp only [t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, facetLinearMap_apply]
    have ht_mem : ∀ k : Fin (m + 1), t k ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      intro k
      refine i.succAboveCases ?_ ?_ k
      · simp only [t, Fin.insertNth_apply_same, s]
        cases b <;> norm_num
      · intro j
        simp only [t, Fin.insertNth_apply_succAbove]
        exact ⟨hu.1 j, hu.2 j⟩
    rw [vadd_eq_add, hsum]
    refine ⟨?_, ?_⟩
    · rw [mem_toSet_iff_toBasis_repr]
      intro k
      rw [P.toBasis_repr_sum_smul t k]
      exact ht_mem k
    · rw [P.toBasis_repr_sum_smul t i]
      simp [t, s]

/-- The $m$-dimensional Euclidean Hausdorff measure of `P.facet i b` equals the square root of the
`i`-th principal minor of `P.gramMatrix`. -/
theorem euclideanHausdorffMeasure_facet {m : ℕ} (P : CentredParallelepiped (m + 1))
    (i : Fin (m + 1)) (b : Bool) :
    μHE[m] (P.facet i b) =
      ENNReal.ofReal √((P.gramMatrix.submatrix i.succAbove i.succAbove).det) := by
  let Q : Set (Fin m → ℝ) :=
    Set.Icc (fun _ : Fin m ↦ -(1 / 2 : ℝ)) (fun _ : Fin m ↦ (1 / 2 : ℝ))
  have hQ_meas : MeasurableSet Q := by
    have hQ_eq : Q = Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      ext u
      simp [Q, Set.mem_Icc, Pi.le_def]
    rw [hQ_eq]
    exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).measurableSet
  have hvol : volume (WithLp.ofLp ⁻¹' Q : Set (EuclideanSpace ℝ (Fin m))) = 1 := by
    rw [(PiLp.volume_preserving_ofLp (Fin m)).measure_preimage hQ_meas.nullMeasurableSet,
      Real.volume_Icc_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    norm_num
  have hmeas :=
    (P.facetLinearMap i).euclideanHausdorffMeasure_image_eq_normDet_mul_volume (WithLp.ofLp ⁻¹' Q)
  rw [finrank_euclideanSpace_fin] at hmeas
  rw [P.facet_eq_vadd_image_facetLinearMap i b, measure_vadd, hmeas, P.normDet_facetLinearMap i,
    hvol, mul_one]

/-- Distinct facets `P.facet i₁ b₁` and `P.facet i₂ b₂` (with `(i₁, b₁) ≠ (i₂, b₂)`) are almost
everywhere disjoint with respect to `μHE[m]`. -/
theorem aedisjoint_facet {m : ℕ} (P : CentredParallelepiped (m + 1))
    {i₁ i₂ : Fin (m + 1)} {b₁ b₂ : Bool} (hne : (i₁, b₁) ≠ (i₂, b₂)) :
    AEDisjoint μHE[m] (P.facet i₁ b₁) (P.facet i₂ b₂) := by
  change μHE[m] (P.facet i₁ b₁ ∩ P.facet i₂ b₂) = 0
  by_cases hi : i₁ = i₂
  · subst hi
    have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (i₁, ·) h)
    have hempty : P.facet i₁ b₁ ∩ P.facet i₁ b₂ = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, mem_facet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩
      have heq := hx₁.symm.trans hx₂
      cases b₁ <;> cases b₂
      · exact hb rfl
      · norm_num at heq
      · norm_num at heq
      · exact hb rfl
    rw [hempty, measure_empty]
  · cases m with
    | zero =>
      exact absurd (Fin.ext (by omega)) hi
    | succ k =>
      let s₁ : ℝ := if b₁ then 1 / 2 else -(1 / 2)
      let s₂ : ℝ := if b₂ then 1 / 2 else -(1 / 2)
      let S : Finset (Fin (k + 2)) := (Finset.univ.erase i₂).erase i₁
      let M : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
        (EuclideanSpace.basisFun S ℝ).toBasis.constr ℝ fun j : S ↦ P.edgeVec j.1
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := LinearMap.range M
      let v₀ : EuclideanSpace ℝ (Fin (k + 2)) := s₁ • P.edgeVec i₁ + s₂ • P.edgeVec i₂
      have hsub : P.facet i₁ b₁ ∩ P.facet i₂ b₂ ⊆ v₀ +ᵥ (W : Set _) := by
        rintro x ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩
        have hsum := (P.sum_repr_smul_edgeVec x).symm
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i₁⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂),
          ← Finset.add_sum_erase (Finset.univ.erase i₂) _ hi₁_mem] at hsum
        have hx₁' : P.toBasis.repr x i₁ = s₁ := hx₁
        have hx₂' : P.toBasis.repr x i₂ = s₂ := hx₂
        rw [hx₁', hx₂'] at hsum
        let u : EuclideanSpace ℝ S := WithLp.toLp 2 fun j : S ↦ P.toBasis.repr x j.1
        have hMu : M u = ∑ j ∈ S, P.toBasis.repr x j • P.edgeVec j := by
          rw [Module.Basis.constr_apply_fintype]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
            (Finset.sum_coe_sort S fun j ↦ P.toBasis.repr x j • P.edgeVec j)
          simp [EuclideanSpace.basisFun_repr, u]
        refine ⟨M u, LinearMap.mem_range_self M u, ?_⟩
        dsimp only [v₀, S] at hsum hMu ⊢
        rw [vadd_eq_add, hMu]
        conv_rhs => rw [hsum]
        abel
      have hcard_S : S.card = k := by
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i₁⟩
        rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₂),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hrank : Module.finrank ℝ W < k + 1 := by
        have hle : Module.finrank ℝ W ≤ Module.finrank ℝ (EuclideanSpace ℝ S) :=
          LinearMap.finrank_range_le M
        rw [finrank_euclideanSpace, Fintype.card_coe, hcard_S] at hle
        omega
      have hW_zero : μHE[k + 1] (W : Set (EuclideanSpace ℝ (Fin (k + 2)))) = 0 := by
        have himg : (W : Set (EuclideanSpace ℝ (Fin (k + 2)))) =
            W.subtypeₗᵢ '' (Set.univ : Set W) := by
          ext x
          simp
        rw [himg, W.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image,
          Measure.euclideanHausdorffMeasure_def, smul_apply]
        have hlt : (Module.finrank ℝ W : ℝ) < (k + 1 : ℕ) := by exact_mod_cast hrank
        rw [Real.hausdorffMeasure_of_finrank_lt hlt]
        simp
      rw [← nonpos_iff_eq_zero]
      calc
        μHE[k + 1] (P.facet i₁ b₁ ∩ P.facet i₂ b₂) ≤ μHE[k + 1] (v₀ +ᵥ (W : Set _)) :=
          measure_mono hsub
        _ = μHE[k + 1] (W : Set (EuclideanSpace ℝ (Fin (k + 2)))) :=
          measure_vadd μHE[k + 1] v₀ (W : Set (EuclideanSpace ℝ (Fin (k + 2))))
        _ = 0 := hW_zero

/-- The $m$-dimensional Euclidean Hausdorff measure of `frontier P.toSet` for
`P : CentredParallelepiped (m + 1)` equals `ENNReal.ofReal P.totalFacetArea`. -/
theorem euclideanHausdorffMeasure_frontier {m : ℕ} (P : CentredParallelepiped (m + 1)) :
    μHE[m] (frontier P.toSet) = ENNReal.ofReal P.totalFacetArea := by
  have hunion : frontier P.toSet =
      ⋃ p ∈ (Finset.univ : Finset (Fin (m + 1) × Bool)), P.facet p.1 p.2 := by
    rw [P.frontier_toSet_eq_biUnion_facet]
    ext x
    simp
  rw [hunion, MeasureTheory.measure_biUnion_finset₀]
  · simp_rw [P.euclideanHausdorffMeasure_facet]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← two_mul]
    rw [P.totalFacetArea_succ, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _), ← Finset.mul_sum,
      ENNReal.ofReal_ofNat]
  · intro p₁ _ p₂ _ hpne
    exact P.aedisjoint_facet (by simpa [Prod.ext_iff] using hpne)
  · intro p _
    exact (P.isCompact_facet p.1 p.2).isClosed.measurableSet.nullMeasurableSet

/-- Uniform-dimension companion to `CentredParallelepiped.euclideanHausdorffMeasure_frontier`:
for every `n : ℕ` (including `n = 0`), `μHE[n - 1] (frontier P.toSet)` equals
`ENNReal.ofReal P.totalFacetArea`. -/
theorem euclideanHausdorffMeasure_sub_one_frontier {n : ℕ} (P : CentredParallelepiped n) :
    μHE[n - 1] (frontier P.toSet) = ENNReal.ofReal P.totalFacetArea := by
  cases n with
  | zero =>
    have huniv : P.toSet = Set.univ := by
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
      simp only [Set.mem_univ, iff_true, mem_toSet_iff]
      exact ⟨0, fun i ↦ Fin.elim0 i, by simp⟩
    rw [huniv, frontier_univ, measure_empty, P.totalFacetArea_def]
    simp
  | succ m =>
    exact P.euclideanHausdorffMeasure_frontier

end Facets

end CentredParallelepiped

/-- In dimension `2`, the $1$-dimensional Euclidean Hausdorff measure of the topological boundary
`frontier P.toSet` equals that of the $1$-skeleton `P.oneSkeleton`. -/
theorem euclideanHausdorffMeasure_frontier_fin_two_eq_oneSkeleton (P : CentredParallelepiped 2) :
    μHE[1] (frontier P.toSet) = μHE[1] P.oneSkeleton := by
  rw [P.euclideanHausdorffMeasure_frontier, P.euclideanHausdorffMeasure_oneSkeleton,
    totalFacetArea_fin_two_eq_totalEdgeLength]

end Papers.arxiv_2510_16488
