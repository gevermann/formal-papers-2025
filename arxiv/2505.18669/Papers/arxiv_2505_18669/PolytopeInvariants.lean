module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Basic.Real.Pointwise
import TauCeti.Analysis.Convex.Exposed

/-!
# Polytope Invariants for the Generalized Chaos Game

Polytope geometric invariants used in the derivation of the optimal contraction ratio for the
generalized chaos game in convex polytopes, formalized under standard Lean axioms.

## Main declarations

- `IsParallelVectors`: parallelism of nonzero vectors, equivalence/linear transport, and
  Cauchy–Schwarz characterization (`isParallelVectors_iff_abs_inner_eq`).
- `vertexDiffVectors`, `edgeDiffVectors`: vertex/edge difference vectors, finiteness, negation
  symmetry, `extremePoints_segment_of_ne`, `exists_endpoints_eq_segment_of_isEdge`, and
  `exists_isEdge_of_finrank_ge_one`.
- `IsOrientedVertexDiffSet`, `exists_isOrientedVertexDiffSet`: oriented half-choices of nonzero
  vertex difference pairs.
- `edgeLengthSet`, `edgeLength`, `parallelDiffNorms`, `deltaParallel`, `optimalRatioFormula`:
  edge length $\ell$, parallel diameter $\delta_\parallel$, oriented invariance
  (`deltaParallel_eq_sSup_oriented`), and ratio identities.
- `directionalWidth`: directional width, extreme-point attainment
  (`directionalWidth_eq_extremePoints`), and similarity transport.

## Source correspondence

`main.tex`, Section 4:
- Line 345: `IsParallelVectors`, `isParallelVectors_iff_abs_inner_eq`.
- Lines 350–353: `vertexDiffVectors`, `edgeDiffVectors`, `IsOrientedVertexDiffSet`, `edgeLength`.
- Definition 8, Cases 1–2, Equation (2): `parallelDiffNorms`, `deltaParallel`,
  `deltaParallel_eq_sSup_oriented`, `optimalRatioFormula` and ratio equivalences.
- Section 4.1: `directionalWidth`, `directionalWidth_eq_extremePoints`, and similarity transport.
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2505_18669

/-! ### Parallel nonzero vectors -/

section ParallelVectors

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two vectors `u` and `v` are **parallel nonzero vectors** when `u ≠ 0`, `v ≠ 0`, and
`u = c • v` for some scalar `c : ℝ`. -/
@[expose] def IsParallelVectors (u v : E) : Prop := u ≠ 0 ∧ v ≠ 0 ∧ ∃ c : ℝ, u = c • v

/-- Definitional unfolding of `IsParallelVectors`. -/
theorem isParallelVectors_def (u v : E) :
    IsParallelVectors u v = (u ≠ 0 ∧ v ≠ 0 ∧ ∃ c : ℝ, u = c • v) := rfl

/-- Characterization of `IsParallelVectors`. -/
@[simp, grind =] theorem isParallelVectors_iff {u v : E} :
    IsParallelVectors u v ↔ u ≠ 0 ∧ v ≠ 0 ∧ ∃ c : ℝ, u = c • v := Iff.rfl

/-- Every nonzero vector is parallel to itself. -/
theorem IsParallelVectors.refl {u : E} (hu : u ≠ 0) : IsParallelVectors u u :=
  ⟨hu, hu, 1, (one_smul ℝ u).symm⟩

/-- Parallelism of nonzero vectors is symmetric. -/
theorem IsParallelVectors.symm {u v : E} (h : IsParallelVectors u v) : IsParallelVectors v u := by
  rcases h with ⟨hu, hv, c, rfl⟩
  exact ⟨hv, hu, c⁻¹, (inv_smul_smul₀ (by rintro rfl; exact hu (zero_smul ℝ v)) v).symm⟩

/-- Parallelism of nonzero vectors is transitive. -/
theorem IsParallelVectors.trans {u v w : E} (h₁ : IsParallelVectors u v)
    (h₂ : IsParallelVectors v w) : IsParallelVectors u w := by
  rcases h₁ with ⟨hu, _, c₁, rfl⟩; rcases h₂ with ⟨_, hw, c₂, rfl⟩
  exact ⟨hu, hw, c₁ * c₂, (mul_smul c₁ c₂ w).symm⟩

/-- Negating the left vector preserves parallelism. -/
theorem IsParallelVectors.neg_left {u v : E} (h : IsParallelVectors u v) :
    IsParallelVectors (-u) v := by
  rcases h with ⟨hu, hv, c, rfl⟩; exact ⟨neg_ne_zero.mpr hu, hv, -c, by rw [neg_smul]⟩

/-- Negating the right vector preserves parallelism. -/
theorem IsParallelVectors.neg_right {u v : E} (h : IsParallelVectors u v) :
    IsParallelVectors u (-v) := (h.symm.neg_left).symm

/-- Scaling the left vector by a nonzero scalar preserves parallelism. -/
theorem IsParallelVectors.smul_left {u v : E} {c : ℝ} (hc : c ≠ 0)
    (h : IsParallelVectors u v) : IsParallelVectors (c • u) v := by
  rcases h with ⟨hu, hv, c', rfl⟩; exact ⟨smul_ne_zero hc hu, hv, c * c', (mul_smul c c' v).symm⟩

/-- Scaling the right vector by a nonzero scalar preserves parallelism. -/
theorem IsParallelVectors.smul_right {u v : E} {c : ℝ} (hc : c ≠ 0)
    (h : IsParallelVectors u v) : IsParallelVectors u (c • v) := (h.symm.smul_left hc).symm

/-- Linear equivalences preserve `IsParallelVectors`. -/
theorem isParallelVectors_map_linearEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (e : E ≃ₗ[ℝ] E') {u v : E} : IsParallelVectors (e u) (e v) ↔ IsParallelVectors u v := by
  simp only [isParallelVectors_iff, ne_eq, map_eq_zero_iff e e.injective]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun c ↦ ?_
  rw [← map_smul, e.injective.eq_iff]

end ParallelVectors

/-- In a real inner product space, two nonzero vectors are parallel if and only if they saturate
the Cauchy–Schwarz inequality: `|⟪u, v⟫| = ‖u‖ * ‖v‖`. -/
theorem isParallelVectors_iff_abs_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} :
    IsParallelVectors u v ↔ u ≠ 0 ∧ v ≠ 0 ∧ |⟪u, v⟫| = ‖u‖ * ‖v‖ := by
  rw [isParallelVectors_iff]; refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  have hnorm : |⟪u, v⟫| = ‖u‖ * ‖v‖ ↔ ‖⟪v, u⟫‖ = ‖v‖ * ‖u‖ := by
    rw [real_inner_comm, Real.norm_eq_abs, mul_comm ‖v‖ ‖u‖]
  rw [hnorm, norm_inner_eq_norm_iff hv hu]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun hc0 ↦ hu (hc.trans (hc0 ▸ zero_smul ℝ v)), hc⟩,
    fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩

/-! ### Vertex difference vectors, edge difference vectors, and oriented half-choices -/

section DiffVectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of all nonzero difference vectors `u - v` between distinct extreme points of `P`. -/
@[expose] def vertexDiffVectors (P : Set E) : Set E :=
  {x : E | ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v ∧ x = u - v}

/-- Definitional unfolding of `vertexDiffVectors`. -/
theorem vertexDiffVectors_def (P : Set E) : vertexDiffVectors P =
    {x : E | ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v ∧ x = u - v} := rfl

/-- Membership characterization for `vertexDiffVectors`. -/
@[simp, grind =] theorem mem_vertexDiffVectors_iff {P : Set E} {x : E} : x ∈ vertexDiffVectors P ↔
    ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v ∧ x = u - v := Iff.rfl

/-- The set of all edge difference vectors `u - v` between distinct extreme points of `P` whose
joining segment is an edge of `P`. -/
@[expose] def edgeDiffVectors (P : Set E) : Set E :=
  {x : E | ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ,
    u ≠ v ∧ Convex.IsEdge P (segment ℝ u v) ∧ x = u - v}

/-- Definitional unfolding of `edgeDiffVectors`. -/
theorem edgeDiffVectors_def (P : Set E) : edgeDiffVectors P =
    {x : E | ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ,
      u ≠ v ∧ Convex.IsEdge P (segment ℝ u v) ∧ x = u - v} := rfl

/-- Membership characterization for `edgeDiffVectors`. -/
@[simp, grind =] theorem mem_edgeDiffVectors_iff {P : Set E} {x : E} : x ∈ edgeDiffVectors P ↔
    ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ,
      u ≠ v ∧ Convex.IsEdge P (segment ℝ u v) ∧ x = u - v := Iff.rfl

/-- Every edge difference vector is a vertex difference vector. -/
theorem edgeDiffVectors_subset_vertexDiffVectors (P : Set E) :
    edgeDiffVectors P ⊆ vertexDiffVectors P := by
  rintro _ ⟨u, hu, v, hv, huv, _, rfl⟩; exact ⟨u, hu, v, hv, huv, rfl⟩

/-- The zero vector is never a vertex difference vector. -/
theorem zero_notMem_vertexDiffVectors (P : Set E) : (0 : E) ∉ vertexDiffVectors P := by
  rintro ⟨u, _, v, _, huv, heq⟩; exact huv (sub_eq_zero.mp heq.symm)

/-- The zero vector is never an edge difference vector. -/
theorem zero_notMem_edgeDiffVectors (P : Set E) : (0 : E) ∉ edgeDiffVectors P :=
  fun h ↦ zero_notMem_vertexDiffVectors P (edgeDiffVectors_subset_vertexDiffVectors P h)

/-- Vertex difference vectors are closed under negation. -/
theorem neg_mem_vertexDiffVectors_iff {P : Set E} {x : E} :
    -x ∈ vertexDiffVectors P ↔ x ∈ vertexDiffVectors P := by
  suffices h : ∀ y : E, y ∈ vertexDiffVectors P → -y ∈ vertexDiffVectors P from
    ⟨fun hn ↦ neg_neg x ▸ h (-x) hn, h x⟩
  rintro _ ⟨u, hu, v, hv, huv, rfl⟩; exact ⟨v, hv, u, hu, huv.symm, by abel⟩

/-- Edge difference vectors are closed under negation. -/
theorem neg_mem_edgeDiffVectors_iff {P : Set E} {x : E} :
    -x ∈ edgeDiffVectors P ↔ x ∈ edgeDiffVectors P := by
  suffices h : ∀ y : E, y ∈ edgeDiffVectors P → -y ∈ edgeDiffVectors P from
    ⟨fun hn ↦ neg_neg x ▸ h (-x) hn, h x⟩
  rintro _ ⟨u, hu, v, hv, huv, hedge, rfl⟩
  refine ⟨v, hv, u, hu, huv.symm, ?_, by abel⟩; rwa [segment_symm ℝ v u]

/-- A convex polytope has only finitely many vertex difference vectors. -/
theorem vertexDiffVectors_finite {P : Set E} (hP : Convex.IsPolytope P) :
    (vertexDiffVectors P).Finite := by
  refine ((hP.extremePoints_finite.prod hP.extremePoints_finite).image
    (fun p : E × E ↦ p.1 - p.2)).subset ?_
  rintro _ ⟨u, hu, v, hv, _, rfl⟩; exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- A convex polytope has only finitely many edge difference vectors. -/
theorem edgeDiffVectors_finite {P : Set E} (hP : Convex.IsPolytope P) :
    (edgeDiffVectors P).Finite :=
  (vertexDiffVectors_finite hP).subset (edgeDiffVectors_subset_vertexDiffVectors P)

end DiffVectors

/-- The extreme points of a nondegenerate closed segment `segment ℝ u v` (`u ≠ v`) are `{u, v}`. -/
theorem extremePoints_segment_of_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : E} (huv : u ≠ v) : (segment ℝ u v).extremePoints ℝ = {u, v} := by
  have hleft : ∀ a b : E, a ≠ b → a ∈ (segment ℝ a b).extremePoints ℝ := by
    intro a b hab; refine mem_extremePoints.mpr ⟨left_mem_segment ℝ a b, ?_⟩
    rintro x₁ ⟨c₁, d₁, hc₁, hd₁, hcd₁, hx₁⟩ x₂ ⟨c₂, d₂, hc₂, hd₂, hcd₂, hx₂⟩
      ⟨α, β, hα, hβ, hαβ, hmix⟩
    have h₁ : x₁ = a + d₁ • (b - a) := by
      rw [← hx₁, show c₁ = 1 - d₁ by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
    have h₂ : x₂ = a + d₂ • (b - a) := by
      rw [← hx₂, show c₂ = 1 - d₂ by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
    have hcomb : (α * d₁ + β * d₂) • (b - a) = 0 := by
      have hsub := sub_eq_zero.mpr hmix; rw [h₁, h₂] at hsub
      rwa [← show α • (a + d₁ • (b - a)) + β • (a + d₂ • (b - a)) - a =
          (α * d₁ + β * d₂) • (b - a) by
        calc α • (a + d₁ • (b - a)) + β • (a + d₂ • (b - a)) - a
            = (α + β - 1) • a + (α * d₁ + β * d₂) • (b - a) := by
              simp only [smul_add, smul_smul, add_smul, sub_smul, one_smul]; abel
          _ = (α * d₁ + β * d₂) • (b - a) := by rw [hαβ, sub_self, zero_smul, zero_add]]
    rcases smul_eq_zero.mp hcomb with hcoeff | hba
    · rw [h₁, show d₁ = 0 by nlinarith, zero_smul, add_zero, h₂, show d₂ = 0 by nlinarith,
        zero_smul, add_zero]; exact ⟨rfl, rfl⟩
    · exact False.elim (hab (sub_eq_zero.mp hba).symm)
  refine Subset.antisymm (by rw [← convexHull_pair]; exact extremePoints_convexHull_subset) ?_
  rintro z (rfl | rfl); exacts [hleft z v huv, by rw [segment_symm ℝ u z]; exact hleft z u huv.symm]

private lemma extremePoints_nonempty_of_isPolytope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hP : Convex.IsPolytope P) (hne : P.Nonempty) :
    (P.extremePoints ℝ).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h1 := hP.convexHull_extremePoints; rw [hemp, convexHull_empty] at h1
  exact hne.ne_empty h1

section StructuralEdges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every edge of a convex polytope in a finite-dimensional real normed space is the closed segment
joining two distinct extreme points of the polytope. -/
theorem exists_endpoints_eq_segment_of_isEdge {P e : Set E} (hP : Convex.IsPolytope P)
    (he : Convex.IsEdge P e) :
    ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v ∧ e = segment ℝ u v := by
  rw [Convex.isEdge_iff, Convex.isKFace_iff] at he; obtain ⟨heFace, _, heDim⟩ := he
  have heHull : e = convexHull ℝ (e.extremePoints ℝ) :=
    (hP.of_isFace heFace).convexHull_extremePoints
  have heNontriv : (e.extremePoints ℝ).Nontrivial := by
    by_contra hnot; rw [Set.not_nontrivial_iff] at hnot
    have heSub : e.Subsingleton := by
      rcases hnot.eq_empty_or_singleton with h0 | ⟨x, hx⟩
      · rw [heHull, h0, convexHull_empty]; exact subsingleton_empty
      · rw [heHull, hx, convexHull_singleton]; exact subsingleton_singleton
    have hdim0 : Convex.affineDim e = 0 := Convex.affineDim_eq_zero_iff_subsingleton.mpr heSub
    omega
  obtain ⟨u, hu_ext, v, hv_ext, huv⟩ := heNontriv
  have hu_e : u ∈ e := extremePoints_subset hu_ext; have hv_e : v ∈ e := extremePoints_subset hv_ext
  have hle : vectorSpan ℝ ({u, v} : Set E) ≤ vectorSpan ℝ e :=
    vectorSpan_mono ℝ (pair_subset hu_e hv_e)
  have hspan_eq : vectorSpan ℝ ({u, v} : Set E) = vectorSpan ℝ e := by
    refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
    have hvu : v - u ∈ vectorSpan ℝ ({u, v} : Set E) := by
      rw [vectorSpan_pair_rev ℝ u v, vsub_eq_sub]; exact Submodule.subset_span (mem_singleton _)
    have h1 : Module.finrank ℝ (ℝ ∙ (v - u)) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr huv.symm)
    rw [← Convex.affineDim_def, heDim, ← h1]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (singleton_subset_iff.mpr hvu))
  have hext_sub : e.extremePoints ℝ ⊆ {u, v} := by
    intro w hw_ext; have hw_e : w ∈ e := extremePoints_subset hw_ext
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by
      rw [← vsub_eq_sub, ← vectorSpan_pair_rev ℝ u v, hspan_eq]
      exact vsub_mem_vectorSpan ℝ hw_e hu_e : w - u ∈ ℝ ∙ (v - u))
    have hw_eq : w = (1 - t) • u + t • v := by
      calc w = u + (w - u) := (add_sub_cancel u w).symm
        _ = u + t • (v - u) := by rw [← ht]
        _ = (1 - t) • u + t • v := by simp only [sub_smul, one_smul, smul_sub]; abel
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_nonneg
    · exfalso; have hpos1 : 0 < 1 - t := by linarith
      have hseg : u ∈ openSegment ℝ w v := by
        refine ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr hpos1,
          mul_pos (neg_pos.mpr ht_neg) (inv_pos.mpr hpos1), by field_simp; ring, ?_⟩
        rw [hw_eq, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
          inv_mul_cancel₀ hpos1.ne', one_smul,
          show (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 by ring, zero_smul, add_zero]
      exact huv (hu_ext.2 hv_e hw_e (openSegment_symm ℝ w v ▸ hseg)).symm
    · left; simp [hw_eq]
    · by_cases ht_le : t ≤ 1
      · have hw_seg : w ∈ segment ℝ u v :=
          ⟨1 - t, t, sub_nonneg.mpr ht_le, ht_nonneg.le, sub_add_cancel 1 t, hw_eq.symm⟩
        rw [← insert_endpoints_openSegment] at hw_seg
        rcases hw_seg with rfl | rfl | hw_open
        · exact mem_insert w {v}
        · exact mem_insert_of_mem u (mem_singleton w)
        · exact mem_of_eq_of_mem (hw_ext.2 hu_e hv_e hw_open).symm (mem_insert u {v})
      · exfalso; have hpos_t : 0 < t := by linarith
        have hseg : v ∈ openSegment ℝ u w := by
          refine ⟨(t - 1) * t⁻¹, t⁻¹, mul_pos (by linarith) (inv_pos.mpr hpos_t),
            inv_pos.mpr hpos_t, by field_simp; ring, ?_⟩
          rw [hw_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hpos_t.ne', one_smul,
            ← add_assoc, ← add_smul,
            show (t - 1) * t⁻¹ + t⁻¹ * (1 - t) = 0 by ring, zero_smul, zero_add]
        exact huv (hv_ext.2 hu_e hw_e hseg)
  refine ⟨u, (heFace.extremePoints_eq ▸ hu_ext).1, v, (heFace.extremePoints_eq ▸ hv_ext).1, huv, ?_⟩
  rw [heHull, Subset.antisymm hext_sub (pair_subset hu_ext hv_ext), convexHull_pair]

/-- Every full-dimensional convex polytope in a positive-dimensional real normed space has at least
one edge. -/
theorem exists_isEdge_of_finrank_ge_one {P : Set E} (hP : Convex.IsPolytope P)
    (hfull : Convex.IsFullDimensional P) (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ e : Set E, Convex.IsEdge P e := by
  have hPne : P.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : E) ∈ affineSpan ℝ P := by
      rw [Convex.isFullDimensional_iff.mp hfull]; exact AffineSubspace.mem_top ℝ E 0
    rw [hemp, AffineSubspace.span_empty] at h0; exact False.elim h0
  obtain ⟨u, hu⟩ := extremePoints_nonempty_of_isPolytope hP hPne
  have hdimP : 0 < Convex.affineDim P := by
    rw [Convex.affineDim_eq_finrank_direction_affineSpan, Convex.isFullDimensional_iff.mp hfull,
      AffineSubspace.direction_top, finrank_top]; omega
  obtain ⟨e, _, he⟩ := Convex.exists_isKFace_succ_of_isKFace hP (Convex.isKFace_iff.mpr
    ⟨(hP.isFace_iff_isExtreme (convex_singleton u)).mpr (isExtreme_singleton.mpr hu),
      singleton_nonempty u, Convex.affineDim_singleton u⟩) hdimP
  exact ⟨e, Convex.isEdge_iff.mpr he⟩

end StructuralEdges

section OrientedChoice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An **oriented vertex difference set** for `P` selects exactly one vector from each opposite pair
`{u - v, v - u}` of nonzero differences between extreme points of `P`. -/
@[expose] def IsOrientedVertexDiffSet (P A : Set E) : Prop :=
  A ⊆ vertexDiffVectors P ∧
    (∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, u ≠ v → u - v ∈ A ∨ v - u ∈ A) ∧
    ∀ x ∈ A, -x ∉ A

/-- Definitional unfolding of `IsOrientedVertexDiffSet`. -/
theorem isOrientedVertexDiffSet_def (P A : Set E) : IsOrientedVertexDiffSet P A =
    (A ⊆ vertexDiffVectors P ∧ (∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ,
      u ≠ v → u - v ∈ A ∨ v - u ∈ A) ∧ ∀ x ∈ A, -x ∉ A) := rfl

/-- Characterization of `IsOrientedVertexDiffSet`. -/
@[simp, grind =] theorem isOrientedVertexDiffSet_iff {P A : Set E} :
    IsOrientedVertexDiffSet P A ↔ A ⊆ vertexDiffVectors P ∧ (∀ u ∈ P.extremePoints ℝ,
      ∀ v ∈ P.extremePoints ℝ, u ≠ v → u - v ∈ A ∨ v - u ∈ A) ∧ ∀ x ∈ A, -x ∉ A := Iff.rfl

private lemma exists_oriented_subset_finset (T : Finset E) :
    ∃ A : Set E, A ⊆ (T : Set E) ∧ (∀ x ∈ T, x ≠ 0 → x ∈ A ∨ -x ∈ A) ∧ ∀ x ∈ A, -x ∉ A := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, Set.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩
  | @insert x T hxT ih =>
    obtain ⟨A, hAT, hcov, hneg⟩ := ih
    have hsub := hAT.trans (Finset.coe_subset.mpr (Finset.subset_insert x T))
    by_cases hskip : x = 0 ∨ -x ∈ A
    · refine ⟨A, hsub, fun y hy hy0 ↦ ?_, hneg⟩
      rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact hskip.elim (fun h ↦ False.elim (hy0 h)) Or.inr
      · exact hcov y hyT hy0
    · push Not at hskip
      refine ⟨insert x A, by rw [Finset.coe_insert]; exact Set.insert_subset_insert hAT,
        fun y hy hy0 ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact Or.inl (mem_insert y A)
        · exact (hcov y hyT hy0).imp (mem_insert_of_mem x) (mem_insert_of_mem x)
      · rintro y (rfl | hyA)
        · rintro (hxeq | hnegxA)
          · have h2 : (2 : ℝ) • y = 0 := by
              rw [two_smul]; nth_rw 1 [← hxeq]; exact neg_add_cancel y
            exact hskip.1 ((smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2)
          · exact hskip.2 hnegxA
        · rintro (hyx | hnegyA); exacts [hskip.2 (by rwa [← hyx, neg_neg]), hneg y hyA hnegyA]

/-- Every convex polytope admits an oriented vertex difference set. -/
theorem exists_isOrientedVertexDiffSet {P : Set E} (hP : Convex.IsPolytope P) :
    ∃ A : Set E, IsOrientedVertexDiffSet P A := by
  classical
  let T : Finset E := (vertexDiffVectors_finite hP).toFinset
  obtain ⟨A, hAT, hcov, hneg⟩ := exists_oriented_subset_finset T
  refine ⟨A, isOrientedVertexDiffSet_iff.mpr
    ⟨hAT.trans (by simp [T]), fun u hu v hv huv ↦ ?_, hneg⟩⟩
  have hmem : u - v ∈ T := (vertexDiffVectors_finite hP).mem_toFinset.mpr ⟨u, hu, v, hv, huv, rfl⟩
  simpa [sub_eq_add_neg, neg_sub] using hcov (u - v) hmem (sub_ne_zero.mpr huv)

end OrientedChoice

/-! ### Edge length, parallel diameter, and the optimal ratio formula -/

section Invariants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of Euclidean lengths of all edge difference vectors of `P`. -/
@[expose] noncomputable def edgeLengthSet (P : Set E) : Set ℝ :=
  (fun x : E ↦ ‖x‖) '' edgeDiffVectors P

/-- Definitional unfolding of `edgeLengthSet`. -/
theorem edgeLengthSet_def (P : Set E) :
    edgeLengthSet P = (fun x : E ↦ ‖x‖) '' edgeDiffVectors P := rfl

/-- Membership characterization for `edgeLengthSet`. -/
@[simp, grind =] theorem mem_edgeLengthSet_iff {P : Set E} {r : ℝ} :
    r ∈ edgeLengthSet P ↔ ∃ x ∈ edgeDiffVectors P, ‖x‖ = r := Iff.rfl

/-- The **edge length** $\ell$ of a polytope `P`: the supremum of norms of edge difference vectors
(defaulting to `0` if `P` has no edges). -/
@[expose] noncomputable def edgeLength (P : Set E) : ℝ := sSup (edgeLengthSet P)

/-- Definitional unfolding of `edgeLength`. -/
theorem edgeLength_def (P : Set E) : edgeLength P = sSup (edgeLengthSet P) := rfl

/-- The set of norms `‖u‖` of vertex difference vectors `u` that are parallel to at least one edge
difference vector `v` of `P`. -/
@[expose] noncomputable def parallelDiffNorms (P : Set E) : Set ℝ :=
  {r : ℝ | ∃ u ∈ vertexDiffVectors P, ∃ v ∈ edgeDiffVectors P, IsParallelVectors u v ∧ r = ‖u‖}

/-- Definitional unfolding of `parallelDiffNorms`. -/
theorem parallelDiffNorms_def (P : Set E) : parallelDiffNorms P =
    {r : ℝ | ∃ u ∈ vertexDiffVectors P, ∃ v ∈ edgeDiffVectors P,
      IsParallelVectors u v ∧ r = ‖u‖} := rfl

/-- Membership characterization for `parallelDiffNorms`. -/
@[simp, grind =] theorem mem_parallelDiffNorms_iff {P : Set E} {r : ℝ} : r ∈ parallelDiffNorms P ↔
    ∃ u ∈ vertexDiffVectors P, ∃ v ∈ edgeDiffVectors P, IsParallelVectors u v ∧ r = ‖u‖ := Iff.rfl

/-- The **parallel diameter** $\delta_\parallel$ of a polytope `P`: the supremum of lengths of
vertex difference vectors parallel to an edge difference vector. -/
@[expose] noncomputable def deltaParallel (P : Set E) : ℝ := sSup (parallelDiffNorms P)

/-- Definitional unfolding of `deltaParallel`. -/
theorem deltaParallel_def (P : Set E) : deltaParallel P = sSup (parallelDiffNorms P) := rfl

/-- The **optimal ratio formula** $\delta_\parallel / (\delta_\parallel + \ell)$ for a polytope
`P`. -/
@[expose] noncomputable def optimalRatioFormula (P : Set E) : ℝ :=
  deltaParallel P / (deltaParallel P + edgeLength P)

/-- Definitional unfolding of `optimalRatioFormula`. -/
theorem optimalRatioFormula_def (P : Set E) :
    optimalRatioFormula P = deltaParallel P / (deltaParallel P + edgeLength P) := rfl

/-- The edge length of any subset is nonnegative. -/
theorem edgeLength_nonneg (P : Set E) : 0 ≤ edgeLength P :=
  Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x

/-- The parallel diameter of any subset is nonnegative. -/
theorem deltaParallel_nonneg (P : Set E) : 0 ≤ deltaParallel P :=
  Real.sSup_nonneg <| by rintro _ ⟨u, _, _, _, _, rfl⟩; exact norm_nonneg u

/-- For a convex polytope `P`, `edgeLengthSet P` is bounded above. -/
theorem bddAbove_edgeLengthSet {P : Set E} (hP : Convex.IsPolytope P) :
    BddAbove (edgeLengthSet P) := ((edgeDiffVectors_finite hP).image (fun x : E ↦ ‖x‖)).bddAbove

/-- For a convex polytope `P`, `parallelDiffNorms P` is bounded above. -/
theorem bddAbove_parallelDiffNorms {P : Set E} (hP : Convex.IsPolytope P) :
    BddAbove (parallelDiffNorms P) :=
  ((vertexDiffVectors_finite hP).image (fun x : E ↦ ‖x‖)).bddAbove.mono
    (by rintro _ ⟨u, hu, _, _, _, rfl⟩; exact ⟨u, hu, rfl⟩)

/-- If `P` is a convex polytope admitting an edge in a finite-dimensional space, then
`edgeDiffVectors P` is nonempty. -/
theorem edgeDiffVectors_nonempty_of_exists_isEdge [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (he : ∃ e : Set E, Convex.IsEdge P e) :
    (edgeDiffVectors P).Nonempty := by
  obtain ⟨e, hedge⟩ := he
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := exists_endpoints_eq_segment_of_isEdge hP hedge
  exact ⟨u - v, u, hu, v, hv, huv, hedge, rfl⟩

/-- If `P` is a convex polytope admitting an edge in a finite-dimensional space, then
`edgeLengthSet P` is nonempty. -/
theorem edgeLengthSet_nonempty_of_exists_isEdge [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (he : ∃ e : Set E, Convex.IsEdge P e) :
    (edgeLengthSet P).Nonempty := (edgeDiffVectors_nonempty_of_exists_isEdge hP he).image _

/-- If `P` is a convex polytope admitting an edge in a finite-dimensional space, then
`parallelDiffNorms P` is nonempty. -/
theorem parallelDiffNorms_nonempty_of_exists_isEdge [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (he : ∃ e : Set E, Convex.IsEdge P e) :
    (parallelDiffNorms P).Nonempty := by
  obtain ⟨x, hx⟩ := edgeDiffVectors_nonempty_of_exists_isEdge hP he
  exact ⟨‖x‖, x, edgeDiffVectors_subset_vertexDiffVectors P hx, x, hx,
    IsParallelVectors.refl (fun h0 ↦ zero_notMem_edgeDiffVectors P (h0 ▸ hx)), rfl⟩

/-- Every convex polytope admitting an edge has strictly positive edge length. -/
theorem edgeLength_pos_of_exists_isEdge [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (he : ∃ e : Set E, Convex.IsEdge P e) : 0 < edgeLength P := by
  obtain ⟨x, hx⟩ := edgeDiffVectors_nonempty_of_exists_isEdge hP he
  exact (norm_pos_iff.mpr (fun h0 ↦ zero_notMem_edgeDiffVectors P (h0 ▸ hx))).trans_le
    (le_csSup (bddAbove_edgeLengthSet hP) ⟨x, hx, rfl⟩)

/-- The norm of every edge difference vector of a polytope `P` is at most `edgeLength P`. -/
theorem norm_le_edgeLength {P : Set E} (hP : Convex.IsPolytope P) {x : E}
    (hx : x ∈ edgeDiffVectors P) : ‖x‖ ≤ edgeLength P :=
  le_csSup (bddAbove_edgeLengthSet hP) ⟨x, hx, rfl⟩

/-- For an equilateral polytope (all edge difference vectors have equal norm), `edgeLength P` equals
the common norm `‖x‖`. -/
theorem edgeLength_eq_norm_of_equilateral {P : Set E}
    (heq : ∀ y ∈ edgeDiffVectors P, ∀ z ∈ edgeDiffVectors P, ‖y‖ = ‖z‖)
    {x : E} (hx : x ∈ edgeDiffVectors P) : edgeLength P = ‖x‖ := by
  have hset : edgeLengthSet P = {‖x‖} := by
    ext r; simp only [mem_edgeLengthSet_iff, mem_singleton_iff]
    exact ⟨fun ⟨y, hy, hyr⟩ ↦ hyr ▸ heq y hy x hx, fun hr ↦ ⟨x, hx, hr.symm⟩⟩
  rw [edgeLength_def, hset, csSup_singleton]

/-- Every vertex difference vector parallel to an edge difference vector has norm at most
`deltaParallel P`. -/
theorem le_deltaParallel_of_isParallelVectors {P : Set E} (hP : Convex.IsPolytope P) {u v : E}
    (hu : u ∈ vertexDiffVectors P) (hv : v ∈ edgeDiffVectors P) (hpar : IsParallelVectors u v) :
    ‖u‖ ≤ deltaParallel P := le_csSup (bddAbove_parallelDiffNorms hP) ⟨u, hu, v, hv, hpar, rfl⟩

/-- For any convex polytope `P`, `edgeLength P ≤ deltaParallel P`. -/
theorem edgeLength_le_deltaParallel {P : Set E} (hP : Convex.IsPolytope P) :
    edgeLength P ≤ deltaParallel P := by
  refine Real.sSup_le ?_ (deltaParallel_nonneg P); rintro _ ⟨x, hx, rfl⟩
  exact le_deltaParallel_of_isParallelVectors hP (edgeDiffVectors_subset_vertexDiffVectors P hx)
    hx (IsParallelVectors.refl (fun h0 ↦ zero_notMem_edgeDiffVectors P (h0 ▸ hx)))

/-- Every convex polytope admitting an edge has strictly positive parallel diameter. -/
theorem deltaParallel_pos_of_exists_isEdge [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (he : ∃ e : Set E, Convex.IsEdge P e) : 0 < deltaParallel P :=
  (edgeLength_pos_of_exists_isEdge hP he).trans_le (edgeLength_le_deltaParallel hP)

/-- `deltaParallel P` is independent of the choice of oriented half-set `A` and edge subset
`B = A ∩ edgeDiffVectors P`. -/
theorem deltaParallel_eq_sSup_oriented {P A : Set E} (hA : IsOrientedVertexDiffSet P A) :
    deltaParallel P =
      sSup {r : ℝ | ∃ u ∈ A, ∃ v ∈ A ∩ edgeDiffVectors P, IsParallelVectors u v ∧ r = ‖u‖} := by
  classical
  rw [isOrientedVertexDiffSet_iff] at hA; rw [deltaParallel_def]; congr 1; ext r
  simp only [mem_parallelDiffNorms_iff, mem_ofPred_eq, mem_inter_iff]; constructor
  · rintro ⟨_, ⟨pu, hpu, pv, hpv, hpne, rfl⟩, _, ⟨qu, hqu, qv, hqv, hqne, hqedge, rfl⟩, hpar, rfl⟩
    let pick (a b : E) : E := if a - b ∈ A then a - b else -(a - b)
    have hpick : ∀ a ∈ P.extremePoints ℝ, ∀ b ∈ P.extremePoints ℝ, a ≠ b → pick a b ∈ A := by
      intro a ha b hb hab; dsimp only [pick]; split_ifs with h
      exacts [h, by simpa [neg_sub] using (hA.2.1 a ha b hb hab).resolve_left h]
    have hv'E : pick qu qv ∈ edgeDiffVectors P := by
      dsimp only [pick]; split_ifs
      exacts [⟨qu, hqu, qv, hqv, hqne, hqedge, rfl⟩,
        neg_mem_edgeDiffVectors_iff.mpr ⟨qu, hqu, qv, hqv, hqne, hqedge, rfl⟩]
    have hpar' : IsParallelVectors (pick pu pv) (pick qu qv) := by
      dsimp only [pick]; split_ifs
      exacts [hpar, hpar.neg_right, hpar.neg_left, hpar.neg_left.neg_right]
    have hnorm : ‖pu - pv‖ = ‖pick pu pv‖ := by
      dsimp only [pick]; split_ifs; exacts [rfl, (norm_neg _).symm]
    exact ⟨pick pu pv, hpick pu hpu pv hpv hpne, pick qu qv, ⟨hpick qu hqu qv hqv hqne, hv'E⟩,
      hpar', hnorm⟩
  · rintro ⟨u, huA, v, ⟨_, hvE⟩, hpar, rfl⟩; exact ⟨u, hA.1 huA, v, hvE, hpar, rfl⟩

/-- When `0 < edgeLength P ≤ deltaParallel P`, the optimal ratio formula lies strictly in
`(0, 1)`. -/
theorem optimalRatioFormula_mem_Ioo {P : Set E} (hℓ : 0 < edgeLength P)
    (hle : edgeLength P ≤ deltaParallel P) : optimalRatioFormula P ∈ Set.Ioo (0 : ℝ) 1 := by
  have hδ : 0 < deltaParallel P := hℓ.trans_le hle
  have hsum : 0 < deltaParallel P + edgeLength P := add_pos hδ hℓ
  exact ⟨div_pos hδ hsum, (div_lt_one hsum).mpr (lt_add_of_pos_right _ hℓ)⟩

/-- Equal-diameter specialization of the optimal ratio formula: when
`deltaParallel P = edgeLength P` and `edgeLength P ≠ 0`, `optimalRatioFormula P = 1 / 2` and
`optimalRatioFormula P = 1 - edgeLength P / (2 * deltaParallel P)`. -/
theorem optimalRatioFormula_eq_half_of_deltaParallel_eq_edgeLength {P : Set E}
    (hℓ : edgeLength P ≠ 0) (heq : deltaParallel P = edgeLength P) :
    optimalRatioFormula P = 1 / 2 ∧
      optimalRatioFormula P = 1 - edgeLength P / (2 * deltaParallel P) := by
  rw [optimalRatioFormula_def, heq]; exact ⟨by field_simp [hℓ]; ring, by field_simp [hℓ]; ring⟩

/-- Algebraic equivalence for the equal-diameter ratio equation `(1 - r) δ_∥ = (1 / 2) ℓ`. -/
theorem optimalRatioFormula_iff_case1_eq {P : Set E} (hδ : deltaParallel P ≠ 0) (r : ℝ) :
    (1 - r) * deltaParallel P = 1 / 2 * edgeLength P ↔
      r = 1 - edgeLength P / (2 * deltaParallel P) := by
  constructor <;> intro h
  · have : 1 - r = edgeLength P / (2 * deltaParallel P) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hδ)]; linarith
    linarith
  · rw [h]; field_simp [hδ]; ring

/-- Algebraic equivalence for the general ratio equation
`(1 / 2)(1 - r)(δ_∥ + ℓ) = (1 / 2) ℓ`. -/
theorem optimalRatioFormula_iff_case2_eq {P : Set E}
    (hsum : deltaParallel P + edgeLength P ≠ 0) (r : ℝ) :
    1 / 2 * (1 - r) * (deltaParallel P + edgeLength P) = 1 / 2 * edgeLength P ↔
      r = deltaParallel P / (deltaParallel P + edgeLength P) := by
  constructor <;> intro h
  · rw [eq_div_iff hsum]
    linarith [show (1 - r) * (deltaParallel P + edgeLength P) =
      (deltaParallel P + edgeLength P) - r * (deltaParallel P + edgeLength P) by ring]
  · rw [h]; field_simp [hsum]; ring

end Invariants

/-! ### Directional width -/

section DirectionalWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **directional width** of `P` along a vector `d`: the span of inner products with the
normalized direction `‖d‖⁻¹ • d` (defaulting to `0` when `d = 0` or `P = ∅`). -/
@[expose] noncomputable def directionalWidth (P : Set E) (d : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P) - sInf ((fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P)

/-- Definitional unfolding of `directionalWidth`. -/
theorem directionalWidth_def (P : Set E) (d : E) : directionalWidth P d =
    sSup ((fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P) - sInf ((fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P) := rfl

/-- Directional width along the zero vector vanishes. -/
@[simp] theorem directionalWidth_zero_dir (P : Set E) : directionalWidth P 0 = 0 := by
  rw [directionalWidth_def]; simp only [norm_zero, inv_zero, zero_smul, inner_zero_right]
  rcases P.eq_empty_or_nonempty with rfl | hne
  exacts [by simp, by rw [hne.image_const, csSup_singleton, csInf_singleton, sub_self]]

/-- Directional width is invariant under negating the direction vector. -/
@[simp] theorem directionalWidth_neg (P : Set E) (d : E) :
    directionalWidth P (-d) = directionalWidth P d := by
  rw [directionalWidth_def, directionalWidth_def]
  have himg : (fun x : E ↦ ⟪x, ‖-d‖⁻¹ • (-d)⟫) '' P = -((fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P) := by
    ext r; simp only [mem_image, mem_neg, norm_neg, smul_neg, inner_neg_right]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩
  rw [himg, Real.sSup_neg, Real.sInf_neg]; ring

/-- Directional width is invariant under scaling the direction vector by a nonzero scalar. -/
theorem directionalWidth_smul_dir (P : Set E) {c : ℝ} (hc : c ≠ 0) (d : E) :
    directionalWidth P (c • d) = directionalWidth P d := by
  have hunit : ∀ {a : ℝ}, 0 < a → ‖a • d‖⁻¹ • (a • d) = ‖d‖⁻¹ • d := fun ha ↦ by
    rw [norm_smul, Real.norm_of_nonneg ha.le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ ha.ne', one_mul]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [show c • d = -((-c) • d) by rw [neg_smul, neg_neg], directionalWidth_neg,
      directionalWidth_def, hunit (neg_pos.mpr hc_neg), ← directionalWidth_def]
  · rw [directionalWidth_def, hunit hc_pos, ← directionalWidth_def]

/-- For a bounded set `P`, directional width is nonnegative. -/
theorem directionalWidth_nonneg {P : Set E} (hP : Bornology.IsBounded P) (d : E) :
    0 ≤ directionalWidth P d := by
  rw [directionalWidth_def]
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp hP
    have hbound : ∀ r ∈ (fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P, |r| ≤ R * ‖‖d‖⁻¹ • d‖ := by
      rintro _ ⟨x, hx, rfl⟩
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      exact (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg _))
    exact sub_nonneg.mpr ((csInf_le ⟨-(R * ‖‖d‖⁻¹ • d‖), fun r hr ↦ (abs_le.mp (hbound r hr)).1⟩
      ⟨x₀, hx₀, rfl⟩).trans (le_csSup ⟨R * ‖‖d‖⁻¹ • d‖, fun r hr ↦ (abs_le.mp (hbound r hr)).2⟩
      ⟨x₀, hx₀, rfl⟩))

/-- For a convex polytope `P`, the supremum of `⟪x, v⟫` over `P` equals its supremum over
`P.extremePoints ℝ`. -/
theorem sSup_inner_image_eq_extremePoints {P : Set E} (hP : Convex.IsPolytope P) (v : E) :
    sSup ((fun x : E ↦ ⟪x, v⟫) '' P) = sSup ((fun x : E ↦ ⟪x, v⟫) '' P.extremePoints ℝ) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  let S : Set ℝ := (fun x : E ↦ ⟪x, v⟫) '' P.extremePoints ℝ
  have hsub : P ⊆ {x : E | ⟪x, v⟫ ≤ sSup S} := by
    rw [hP.convexHull_extremePoints]
    refine convexHull_min
      (fun x hx ↦ le_csSup (hP.extremePoints_finite.image (fun y : E ↦ ⟪y, v⟫)).bddAbove
        ⟨x, hx, rfl⟩) ?_
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
    calc a * ⟪x, v⟫ + b * ⟪y, v⟫ ≤ a * sSup S + b * sSup S :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = sSup S := by rw [← add_mul, hab, one_mul]
  exact le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hsub hx))
    (csSup_le_csSup ⟨sSup S, by rintro _ ⟨x, hx, rfl⟩; exact hsub hx⟩
      ((extremePoints_nonempty_of_isPolytope hP hne).image _) (image_mono extremePoints_subset))

/-- For a convex polytope `P`, the infimum of `⟪x, v⟫` over `P` equals its infimum over
`P.extremePoints ℝ`. -/
theorem sInf_inner_image_eq_extremePoints {P : Set E} (hP : Convex.IsPolytope P) (v : E) :
    sInf ((fun x : E ↦ ⟪x, v⟫) '' P) = sInf ((fun x : E ↦ ⟪x, v⟫) '' P.extremePoints ℝ) := by
  have hneg (A : Set E) : (fun x : E ↦ ⟪x, v⟫) '' A = -((fun x : E ↦ ⟪x, -v⟫) '' A) := by
    ext r; simp only [mem_image, mem_neg, inner_neg_right]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩
  rw [hneg P, hneg (P.extremePoints ℝ), Real.sInf_neg, Real.sInf_neg,
    sSup_inner_image_eq_extremePoints hP (-v)]

/-- For any convex polytope `P`, `directionalWidth P d` is attained on `P.extremePoints ℝ`. -/
theorem directionalWidth_eq_extremePoints {P : Set E} (hP : Convex.IsPolytope P) (d : E) :
    directionalWidth P d = directionalWidth (P.extremePoints ℝ) d := by
  rw [directionalWidth_def, directionalWidth_def,
    sSup_inner_image_eq_extremePoints hP, sInf_inner_image_eq_extremePoints hP]

end DirectionalWidth

/-! ### Affine similarity transport -/

section Transport

private lemma affineEquiv_image_extremePoints {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (e : E ≃ᵃ[ℝ] E') (P : Set E) :
    e '' P.extremePoints ℝ = (e '' P).extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b : E, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    fun a b ↦ image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private lemma isEdge_image_continuousAffineEquiv_iff {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᴬ[ℝ] E') (P F : Set E) : Convex.IsEdge (e '' P) (e '' F) ↔ Convex.IsEdge P F := by
  rw [Convex.isEdge_iff, Convex.isEdge_iff, Convex.isKFace_iff, Convex.isKFace_iff]
  have hface : Convex.IsFace (e '' P) (e '' F) ↔ Convex.IsFace P F :=
    ⟨fun h ↦ by
      have hb := h.image_continuousAffineEquiv e.symm
      rwa [← Set.image_comp, ← Set.image_comp,
        show (e.symm ∘ e : E → E) = id from funext e.symm_apply_apply, Set.image_id, Set.image_id]
        at hb,
    fun h ↦ h.image_continuousAffineEquiv e⟩
  have hdim : Convex.affineDim (e '' F) = Convex.affineDim F := by
    rw [Convex.affineDim_def, Convex.affineDim_def, show vectorSpan ℝ (e '' F) =
      (vectorSpan ℝ F).map e.toAffineEquiv.linear.toLinearMap by
        simpa [ContinuousAffineEquiv.coe_coe, AffineEquiv.coe_toAffineMap,
          AffineEquiv.linear_toAffineMap] using
          (e.toAffineEquiv.toAffineMap.map_vectorSpan (s := F)).symm,
      e.toAffineEquiv.linear.finrank_map_eq]
  rw [hface, Set.image_nonempty, hdim]

private noncomputable def smulContinuousAffineEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : c ≠ 0) : E ≃ᴬ[ℝ] E where
  toAffineEquiv := (LinearEquiv.smulOfNeZero ℝ E c hc).toAffineEquiv
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

private lemma continuousAffineEquiv_extremePoints {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᴬ[ℝ] E') (P : Set E) : (e '' P).extremePoints ℝ = e '' P.extremePoints ℝ := by
  simpa [ContinuousAffineEquiv.coe_coe] using
    (affineEquiv_image_extremePoints e.toAffineEquiv P).symm

private lemma continuousAffineEquiv_linear_sub {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᴬ[ℝ] E') (a b : E) : e.linear (a - b) = e a - e b := by
  simpa [vsub_eq_sub, ContinuousAffineEquiv.coe_coe] using
    e.toAffineEquiv.toAffineMap.linear_apply_vsub a b

private lemma vertexDiffVectors_image_continuousAffineEquiv {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᴬ[ℝ] E') (P : Set E) :
    vertexDiffVectors (e '' P) = e.linear '' vertexDiffVectors P := by
  ext y; rw [mem_vertexDiffVectors_iff, continuousAffineEquiv_extremePoints e P]
  simp only [mem_image, mem_vertexDiffVectors_iff]; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, rfl⟩
    exact ⟨u - v, ⟨u, hu, v, hv, fun h ↦ huv (congrArg e h), rfl⟩,
      continuousAffineEquiv_linear_sub e u v⟩
  · rintro ⟨_, ⟨u, hu, v, hv, huv, rfl⟩, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, fun h ↦ huv (e.injective h),
      continuousAffineEquiv_linear_sub e u v⟩

private lemma edgeDiffVectors_image_continuousAffineEquiv {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᴬ[ℝ] E') (P : Set E) :
    edgeDiffVectors (e '' P) = e.linear '' edgeDiffVectors P := by
  have hseg (a b : E) : segment ℝ (e a) (e b) = e '' segment ℝ a b := by
    simpa [ContinuousAffineEquiv.coe_coe] using
      (image_segment ℝ e.toAffineEquiv.toAffineMap a b).symm
  ext y; rw [mem_edgeDiffVectors_iff, continuousAffineEquiv_extremePoints e P]
  simp only [mem_image, mem_edgeDiffVectors_iff]; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, hedge, rfl⟩
    rw [hseg u v, isEdge_image_continuousAffineEquiv_iff e P (segment ℝ u v)] at hedge
    exact ⟨u - v, ⟨u, hu, v, hv, fun h ↦ huv (congrArg e h), hedge, rfl⟩,
      continuousAffineEquiv_linear_sub e u v⟩
  · rintro ⟨_, ⟨u, hu, v, hv, huv, hedge, rfl⟩, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, fun h ↦ huv (e.injective h),
      by rw [hseg u v]; exact (isEdge_image_continuousAffineEquiv_iff e P _).mpr hedge,
      continuousAffineEquiv_linear_sub e u v⟩

private lemma image_constVAdd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (P : Set E) : (AffineIsometryEquiv.constVAdd ℝ E v : E → E) '' P = v +ᵥ P := by
  ext y; simp only [mem_image, mem_vadd_set]; rfl

private lemma sSup_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (c : ℝ) :
    sSup ((fun r : ℝ ↦ r + c) '' S) = sSup S + c := by
  obtain ⟨M, hM⟩ := id hbdd
  have himg : BddAbove ((fun r : ℝ ↦ r + c) '' S) :=
    ⟨M + c, by rintro _ ⟨r, hr, rfl⟩; exact add_le_add_left (hM hr) c⟩
  refine le_antisymm (csSup_le (hne.image _)
    (by rintro _ ⟨r, hr, rfl⟩; exact add_le_add_left (le_csSup hbdd hr) c)) ?_
  rw [← le_sub_iff_add_le]
  exact csSup_le hne fun r hr ↦ le_sub_iff_add_le.mpr (le_csSup himg ⟨r, hr, rfl⟩)

private lemma sInf_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) (c : ℝ) :
    sInf ((fun r : ℝ ↦ r + c) '' S) = sInf S + c := by
  obtain ⟨m, hm⟩ := id hbdd
  have himg : BddBelow ((fun r : ℝ ↦ r + c) '' S) :=
    ⟨m + c, by rintro _ ⟨r, hr, rfl⟩; exact add_le_add_left (hm hr) c⟩
  refine le_antisymm ?_ (le_csInf (hne.image _)
    (by rintro _ ⟨r, hr, rfl⟩; exact add_le_add_left (csInf_le hbdd hr) c))
  rw [← sub_le_iff_le_add]
  exact le_csInf hne fun r hr ↦ sub_le_iff_le_add.mpr (csInf_le himg ⟨r, hr, rfl⟩)

section NormedTransport

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Affine isometry equivalences transport `vertexDiffVectors` by their linear part. -/
theorem vertexDiffVectors_image_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E') (P : Set E) :
    vertexDiffVectors (g '' P) = g.linearIsometryEquiv '' vertexDiffVectors P := by
  rw [← g.coe_toContinuousAffineEquiv,
    vertexDiffVectors_image_continuousAffineEquiv g.toContinuousAffineEquiv P]; rfl

/-- Affine isometry equivalences transport `edgeDiffVectors` by their linear part. -/
theorem edgeDiffVectors_image_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E') (P : Set E) :
    edgeDiffVectors (g '' P) = g.linearIsometryEquiv '' edgeDiffVectors P := by
  rw [← g.coe_toContinuousAffineEquiv,
    edgeDiffVectors_image_continuousAffineEquiv g.toContinuousAffineEquiv P]; rfl

/-- Translation leaves `vertexDiffVectors` invariant. -/
@[simp] theorem vertexDiffVectors_vadd (v : E) (P : Set E) :
    vertexDiffVectors (v +ᵥ P) = vertexDiffVectors P := by
  rw [← image_constVAdd_eq v P, vertexDiffVectors_image_affineIsometryEquiv]; exact Set.image_id _

/-- Translation leaves `edgeDiffVectors` invariant. -/
@[simp] theorem edgeDiffVectors_vadd (v : E) (P : Set E) :
    edgeDiffVectors (v +ᵥ P) = edgeDiffVectors P := by
  rw [← image_constVAdd_eq v P, edgeDiffVectors_image_affineIsometryEquiv]; exact Set.image_id _

/-- Nonzero scaling scales `vertexDiffVectors` by the same factor. -/
theorem vertexDiffVectors_smul {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    vertexDiffVectors (c • P) = c • vertexDiffVectors P := by
  have himg : (smulContinuousAffineEquiv (E := E) hc : E → E) '' P = c • P := by
    ext y; simp only [mem_image, mem_smul_set]; rfl
  rw [← himg, vertexDiffVectors_image_continuousAffineEquiv]; ext y
  simp only [mem_image, mem_smul_set]; rfl

/-- Nonzero scaling scales `edgeDiffVectors` by the same factor. -/
theorem edgeDiffVectors_smul {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    edgeDiffVectors (c • P) = c • edgeDiffVectors P := by
  have himg : (smulContinuousAffineEquiv (E := E) hc : E → E) '' P = c • P := by
    ext y; simp only [mem_image, mem_smul_set]; rfl
  rw [← himg, edgeDiffVectors_image_continuousAffineEquiv]; ext y
  simp only [mem_image, mem_smul_set]; rfl

/-- Affine isometry equivalences preserve `edgeLength`. -/
@[simp] theorem edgeLength_image_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E') (P : Set E) :
    edgeLength (g '' P) = edgeLength P := by
  rw [edgeLength_def, edgeLength_def]; congr 1; ext r
  simp only [mem_edgeLengthSet_iff, edgeDiffVectors_image_affineIsometryEquiv, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (g.linearIsometryEquiv.norm_map x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g.linearIsometryEquiv x, ⟨x, hx, rfl⟩, g.linearIsometryEquiv.norm_map x⟩

/-- Translation preserves `edgeLength`. -/
@[simp] theorem edgeLength_vadd (v : E) (P : Set E) : edgeLength (v +ᵥ P) = edgeLength P := by
  rw [← image_constVAdd_eq v P]; exact edgeLength_image_affineIsometryEquiv _ P

/-- Nonzero scaling multiplies `edgeLength` by `|c|`. -/
theorem edgeLength_smul {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    edgeLength (c • P) = |c| * edgeLength P := by
  rw [edgeLength_def, edgeLength_def]
  have himg : edgeLengthSet (c • P) = |c| • edgeLengthSet P := by
    ext r; simp only [mem_edgeLengthSet_iff, mem_smul_set, smul_eq_mul, edgeDiffVectors_smul hc]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨‖x‖, ⟨x, hx, rfl⟩, by rw [norm_smul, Real.norm_eq_abs]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, by rw [norm_smul, Real.norm_eq_abs]⟩
  rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Positive scaling multiplies `edgeLength` by `c`. -/
theorem edgeLength_smul_of_pos {c : ℝ} (hc : 0 < c) (P : Set E) :
    edgeLength (c • P) = c * edgeLength P := by rw [edgeLength_smul hc.ne', abs_of_pos hc]

/-- Affine isometry equivalences preserve `deltaParallel`. -/
@[simp] theorem deltaParallel_image_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E') (P : Set E) :
    deltaParallel (g '' P) = deltaParallel P := by
  rw [deltaParallel_def, deltaParallel_def]; congr 1; ext r
  simp only [mem_parallelDiffNorms_iff, vertexDiffVectors_image_affineIsometryEquiv,
    edgeDiffVectors_image_affineIsometryEquiv, mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hpar, rfl⟩
    exact ⟨u, hu, v, hv,
      (isParallelVectors_map_linearEquiv g.linearIsometryEquiv.toLinearEquiv).mp hpar,
      g.linearIsometryEquiv.norm_map u⟩
  · rintro ⟨u, hu, v, hv, hpar, rfl⟩
    exact ⟨g.linearIsometryEquiv u, ⟨u, hu, rfl⟩, g.linearIsometryEquiv v, ⟨v, hv, rfl⟩,
      (isParallelVectors_map_linearEquiv g.linearIsometryEquiv.toLinearEquiv).mpr hpar,
      (g.linearIsometryEquiv.norm_map u).symm⟩

/-- Translation preserves `deltaParallel`. -/
@[simp] theorem deltaParallel_vadd (v : E) (P : Set E) :
    deltaParallel (v +ᵥ P) = deltaParallel P := by
  rw [← image_constVAdd_eq v P]; exact deltaParallel_image_affineIsometryEquiv _ P

/-- Nonzero scaling multiplies `deltaParallel` by `|c|`. -/
theorem deltaParallel_smul {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    deltaParallel (c • P) = |c| * deltaParallel P := by
  rw [deltaParallel_def, deltaParallel_def]
  have himg : parallelDiffNorms (c • P) = |c| • parallelDiffNorms P := by
    ext r; simp only [mem_parallelDiffNorms_iff, mem_smul_set, smul_eq_mul,
      vertexDiffVectors_smul hc, edgeDiffVectors_smul hc]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hpar, rfl⟩
      exact ⟨‖u‖, ⟨u, hu, v, hv, by simpa [smul_smul, inv_mul_cancel₀ hc] using
        (hpar.smul_left (inv_ne_zero hc)).smul_right (inv_ne_zero hc), rfl⟩,
        by rw [norm_smul, Real.norm_eq_abs]⟩
    · rintro ⟨_, ⟨u, hu, v, hv, hpar, rfl⟩, rfl⟩
      exact ⟨c • u, ⟨u, hu, rfl⟩, c • v, ⟨v, hv, rfl⟩, (hpar.smul_left hc).smul_right hc,
        by rw [norm_smul, Real.norm_eq_abs]⟩
  rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Positive scaling multiplies `deltaParallel` by `c`. -/
theorem deltaParallel_smul_of_pos {c : ℝ} (hc : 0 < c) (P : Set E) :
    deltaParallel (c • P) = c * deltaParallel P := by rw [deltaParallel_smul hc.ne', abs_of_pos hc]

/-- Affine isometry equivalences preserve `optimalRatioFormula`. -/
@[simp] theorem optimalRatioFormula_image_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E') (P : Set E) :
    optimalRatioFormula (g '' P) = optimalRatioFormula P := by
  rw [optimalRatioFormula_def, optimalRatioFormula_def,
    deltaParallel_image_affineIsometryEquiv, edgeLength_image_affineIsometryEquiv]

/-- Translation preserves `optimalRatioFormula`. -/
@[simp] theorem optimalRatioFormula_vadd (v : E) (P : Set E) :
    optimalRatioFormula (v +ᵥ P) = optimalRatioFormula P := by
  rw [optimalRatioFormula_def, optimalRatioFormula_def, deltaParallel_vadd, edgeLength_vadd]

/-- Nonzero scaling preserves `optimalRatioFormula`. -/
theorem optimalRatioFormula_smul {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    optimalRatioFormula (c • P) = optimalRatioFormula P := by
  rw [optimalRatioFormula_def, optimalRatioFormula_def, deltaParallel_smul hc, edgeLength_smul hc,
    ← mul_add, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

end NormedTransport

section InnerTransport

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- Scaling `P` by `c : ℝ` scales `directionalWidth P d` by `|c|`. -/
theorem directionalWidth_smul (c : ℝ) (P : Set E) (d : E) :
    directionalWidth (c • P) d = |c| * directionalWidth P d := by
  rw [directionalWidth_def, directionalWidth_def]
  have himg : (fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' (c • P) =
      c • ((fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P) := by
    ext r; simp only [mem_image, mem_smul_set, smul_eq_mul]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟪x, ‖d‖⁻¹ • d⟫, ⟨x, hx, rfl⟩, (real_inner_smul_left x _ c).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨c • x, ⟨x, hx, rfl⟩, real_inner_smul_left x _ c⟩
  rw [himg]; rcases le_total c 0 with hc_le | hc_ge
  · rw [abs_of_nonpos hc_le, Real.sSup_smul_of_nonpos hc_le, Real.sInf_smul_of_nonpos hc_le,
      smul_eq_mul, smul_eq_mul]; ring
  · rw [abs_of_nonneg hc_ge, Real.sSup_smul_of_nonneg hc_ge, Real.sInf_smul_of_nonneg hc_ge,
      smul_eq_mul, smul_eq_mul]; ring

/-- Positive scaling multiplies `directionalWidth` by `c`. -/
theorem directionalWidth_smul_of_pos {c : ℝ} (hc : 0 < c) (P : Set E) (d : E) :
    directionalWidth (c • P) d = c * directionalWidth P d := by
  rw [directionalWidth_smul, abs_of_pos hc]

/-- Affine isometry equivalences transport `directionalWidth` by their linear part on bounded
sets. -/
theorem directionalWidth_image_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E')
    {P : Set E} (hP : Bornology.IsBounded P) (d : E) :
    directionalWidth (g '' P) (g.linearIsometryEquiv d) = directionalWidth P d := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp [directionalWidth_def]
  rw [directionalWidth_def, directionalWidth_def]
  let c : ℝ := ⟪g 0, g.linearIsometryEquiv (‖d‖⁻¹ • d)⟫
  have hinner (x : E) : ⟪g x, g.linearIsometryEquiv (‖d‖⁻¹ • d)⟫ = ⟪x, ‖d‖⁻¹ • d⟫ + c := by
    have hgx : g x = g.linearIsometryEquiv x + g 0 := by simpa [vadd_eq_add] using g.map_vadd 0 x
    rw [hgx, inner_add_left, g.linearIsometryEquiv.inner_map_map]
  have himg : (fun y : E' ↦ ⟪y, ‖g.linearIsometryEquiv d‖⁻¹ • g.linearIsometryEquiv d⟫) ''
      (g '' P) = (fun r : ℝ ↦ r + c) '' ((fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P) := by
    rw [show ‖g.linearIsometryEquiv d‖⁻¹ • g.linearIsometryEquiv d =
      g.linearIsometryEquiv (‖d‖⁻¹ • d) by rw [g.linearIsometryEquiv.norm_map d, map_smul]]
    ext r; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟪x, ‖d‖⁻¹ • d⟫, ⟨x, hx, rfl⟩, (hinner x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, hx, rfl⟩, hinner x⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp hP
  have hbound : ∀ r ∈ (fun x : E ↦ ⟪x, ‖d‖⁻¹ • d⟫) '' P, |r| ≤ R * ‖‖d‖⁻¹ • d‖ := by
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    exact (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg _))
  rw [himg, sSup_image_add_const (hne.image _)
      ⟨R * ‖‖d‖⁻¹ • d‖, fun r hr ↦ (abs_le.mp (hbound r hr)).2⟩ c,
    sInf_image_add_const (hne.image _)
      ⟨-(R * ‖‖d‖⁻¹ • d‖), fun r hr ↦ (abs_le.mp (hbound r hr)).1⟩ c]
  ring

/-- Translation preserves `directionalWidth` on bounded sets. -/
theorem directionalWidth_vadd {P : Set E} (hP : Bornology.IsBounded P) (v d : E) :
    directionalWidth (v +ᵥ P) d = directionalWidth P d := by
  rw [← image_constVAdd_eq v P]
  exact directionalWidth_image_affineIsometryEquiv (AffineIsometryEquiv.constVAdd ℝ E v) hP d

end InnerTransport

end Transport

end Papers.arxiv_2505_18669
