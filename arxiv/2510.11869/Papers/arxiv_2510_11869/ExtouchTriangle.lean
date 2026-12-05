module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Geometry.Euclidean.Incenter.Basic

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extouch Triangles and Existence of Preimages (`arXiv:2510.11869`, Section 2.3)

This module formalizes Section 2.3 (Definition 2.2 and Theorem 1, `\label{thm:extouch}`) of
Lael Edwards-Costa, *"Outer length billiards on polygons"* (`arXiv:2510.11869v1`), under
standard Lean axioms:

* **Extouch circles and the extouch triangle** (`extouchCircle`, `extouchPoint`,
  `sbtw_touchpoint_extension`, `extouchTriangle`, Definition 2.2): side-line tangency,
  disjointness of open excircle disks from `convexHull ℝ (Set.range R.points)`, affine
  independence, isometry/permutation covariance, and orientation preservation.
* **Tangent segments, Heron's formula, and extouch side relations** (`triSide`,
  `triSemiperimeter`, `heron_volume_sq`, `triSide_extouchTriangle_zero_sq`): vertex-to-touchpoint
  distances and `a ^ 2 = x ^ 2 - 4 * |R| ^ 2 / (y * z)` (correcting the missing factor of `4` in
  Equations (2)–(3) of `fourth_polygons.tex:322-347`).
* **Theorem 1** (`exists_extouchTriangle_eq`): every planar triangle is the extouch triangle of
  some planar triangle, proved via the paper's Intermediate Value Theorem argument.
-/

public section

namespace Papers.arxiv_2510_11869

open EuclideanGeometry Filter
open scoped EuclideanGeometry Affine RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private theorem triangle_areaForm_ne_zero (T : Affine.Triangle ℝ E2) :
    stdPlaneOrientation.areaForm (T.points 1 -ᵥ T.points 0) (T.points 2 -ᵥ T.points 0) ≠ 0 := by
  have hpts : T.points = ![T.points 0, T.points 1, T.points 2] := List.ofFn_inj.mp rfl
  exact (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    (T.points 0) (T.points 1) (T.points 2)).mpr (hpts ▸ T.independent)

/-! ### Section 1: Extouch Circles and the Extouch Triangle (Definition 2.2) -/

/-- The `i`-th extouch circle (excircle opposite vertex `i`) of a planar triangle `R`
(Definition 2.2, `fourth_polygons.tex:279-286`). -/
noncomputable def extouchCircle (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := R.exsphere {i}
/-- Definitional expansion of `extouchCircle`. -/
theorem extouchCircle_def (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    extouchCircle R i = R.exsphere {i} := by rfl
/-- The center of `extouchCircle R i` is `R.excenter {i}`. -/
@[simp] theorem extouchCircle_center (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (extouchCircle R i).center = R.excenter {i} := by rfl
/-- The radius of `extouchCircle R i` is `R.exradius {i}`. -/
@[simp] theorem extouchCircle_radius (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (extouchCircle R i).radius = R.exradius {i} := by rfl
/-- Every extouch circle of `R` has strictly positive radius. -/
theorem extouchCircle_radius_pos (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    0 < (extouchCircle R i).radius := R.exradius_singleton_pos i

/-- The `i`-th extouch point of `R`, where `extouchCircle R i` is tangent to the side of `R`
opposite vertex `i` (Definition 2.2). -/
noncomputable def extouchPoint (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := R.touchpoint {i} i
/-- Definitional expansion of `extouchPoint`. -/
theorem extouchPoint_def (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    extouchPoint R i = R.touchpoint {i} i := by rfl

/-- Each `extouchCircle R i` is tangent to all three extended side lines of `R` at
`R.touchpoint {i} j` (`j : Fin 3`). -/
theorem isTangentAt_extouchCircle_touchpoint (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) : (extouchCircle R i).IsTangentAt (R.touchpoint {i} j)
      (affineSpan ℝ (Set.range (R.faceOpposite j).points)) :=
  (R.excenterExists {i}).isTangentAt_touchpoint j
/-- `extouchCircle R i` is tangent to the opposite side line of `R` at `extouchPoint R i`. -/
theorem isTangentAt_extouchCircle_extouchPoint (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (extouchCircle R i).IsTangentAt (extouchPoint R i)
      (affineSpan ℝ (Set.range (R.faceOpposite i).points)) :=
  isTangentAt_extouchCircle_touchpoint R i i

/-- For distinct `i₁, i₂, i₃`, `extouchPoint R i₂` lies strictly between `R.points i₁` and
`R.points i₃`. -/
theorem sbtw_extouchPoint (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Sbtw ℝ (R.points i₁) (extouchPoint R i₂) (R.points i₃) :=
  R.sbtw_touchpoint_singleton h₁₂ h₁₃ h₂₃
/-- For distinct `i₁, i₂, i₃`, `R.touchpoint {i₁} i₂` lies on the side-line extension past
`R.points i₃`. -/
theorem sbtw_touchpoint_extension (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Sbtw ℝ (R.touchpoint {i₁} i₂) (R.points i₃) (R.points i₁) :=
  R.touchpoint_singleton_sbtw h₁₂ h₁₃ h₂₃
/-- `(extouchCircle R i).center` lies strictly on the opposite side of the line opposite `i` from
`R.points i`. -/
theorem sOppSide_extouchCircle_center (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (affineSpan ℝ (Set.range (R.faceOpposite i).points)).SOppSide
      (extouchCircle R i).center (R.points i) :=
  R.sOppSide_excenter_singleton_point i

/-- Every `extouchPoint R i` belongs to `convexHull ℝ (Set.range R.points)`. -/
theorem extouchPoint_mem_convexHull (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : extouchPoint R i ∈ convexHull ℝ (Set.range R.points) := by
  have hmem (i₁ i₃ : Fin 3) (hs : Sbtw ℝ (R.points i₁) (extouchPoint R i) (R.points i₃)) :
      extouchPoint R i ∈ convexHull ℝ (Set.range R.points) :=
    segment_subset_convexHull (Set.mem_range_self i₁) (Set.mem_range_self i₃) hs.wbtw.mem_segment
  fin_cases i
  · exact hmem 1 2 (sbtw_extouchPoint R (by decide) (by decide) (by decide))
  · exact hmem 2 0 (sbtw_extouchPoint R (by decide) (by decide) (by decide))
  · exact hmem 0 1 (sbtw_extouchPoint R (by decide) (by decide) (by decide))

private theorem signedInfDist_nonneg_of_mem_convexHull (R : Affine.Triangle ℝ E2) (i : Fin 3)
    {x : E2} (hx : x ∈ convexHull ℝ (Set.range R.points)) : 0 ≤ R.signedInfDist i x := by
  refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage (R.signedInfDist i).toAffineMap) hx
  rintro _ ⟨j, rfl⟩; by_cases hji : j = i
  · subst hji; change 0 ≤ R.signedInfDist j (R.points j)
    rw [R.signedInfDist_apply_self j]; exact norm_nonneg _
  · change 0 ≤ R.signedInfDist i (R.points j); rw [R.signedInfDist_apply_of_ne hji]

private theorem signedInfDist_sub_excenter_le_dist (R : Affine.Triangle ℝ E2) (i : Fin 3)
    (x : E2) : R.signedInfDist i x + R.exradius {i} ≤ dist x (R.excenter {i}) := by
  have hex : R.signedInfDist i (R.excenter {i}) = -R.exradius {i} := by
    rw [(R.excenterExists {i}).signedInfDist_excenter i,
      sign_eq_one_iff.mpr (R.sum_excenterWeightsUnnorm_singleton_pos i)]; simp
  have hsub : R.signedInfDist i x - R.signedInfDist i (R.excenter {i}) ≤
      dist (R.excenter {i}) x := by
    unfold Affine.Simplex.signedInfDist
    rw [AffineSubspace.signedInfDist_def, ContinuousAffineMap.coe_mk]
    simpa [signedDist_triangle_left] using signedDist_le_dist _ (R.excenter {i}) x
  rw [hex, sub_neg_eq_add, dist_comm] at hsub; exact hsub

/-- The open disk bounded by `extouchCircle R i` is disjoint from `R` (Definition 2.2). -/
theorem disjoint_ball_excenter_convexHull (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : Disjoint (Metric.ball (R.excenter {i}) (R.exradius {i}))
      (convexHull ℝ (Set.range R.points)) := by
  rw [Set.disjoint_left]; intro x hball hconv
  linarith [signedInfDist_nonneg_of_mem_convexHull R i hconv,
    signedInfDist_sub_excenter_le_dist R i x, Metric.mem_ball.mp hball]

/-- `extouchCircle R i` meets `convexHull ℝ (Set.range R.points)` uniquely at
`extouchPoint R i`. -/
theorem extouchCircle_inter_convexHull (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (extouchCircle R i : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (Set.range R.points) = {extouchPoint R i} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hsph, hconv⟩ ↦ ?_, fun hx ↦ hx ▸
    ⟨(R.excenterExists {i}).touchpoint_mem_exsphere i, extouchPoint_mem_convexHull R i⟩⟩
  have hdist : dist x (R.excenter {i}) = R.exradius {i} := mem_sphere.mp hsph
  have hzero : R.signedInfDist i x = 0 := by
    linarith [signedInfDist_nonneg_of_mem_convexHull R i hconv,
      signedInfDist_sub_excenter_le_dist R i x]
  have horth := R.abs_signedInfDist_eq_dist_of_mem_affineSpan_range i
    (convexHull_subset_affineSpan _ hconv)
  rw [hzero, abs_zero, eq_comm, dist_eq_zero] at horth
  exact (isTangentAt_extouchCircle_extouchPoint R i).eq_of_mem_of_mem hsph
    (horth ▸ ((R.faceOpposite i).orthogonalProjectionSpan x).property)

private theorem sbtw_exists_Ioo {p q r : E2} (h : Sbtw ℝ p q r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap p r t = q := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hq⟩, hql, hqr⟩ := h
  exact ⟨t, ht0.lt_of_ne' fun e ↦ hql (by rw [← hq, e]; simp),
    ht1.lt_of_ne fun e ↦ hqr (by rw [← hq, e]; simp), hq⟩

private theorem extouchPoint_areaForm_factor (R : Affine.Triangle ℝ E2)
    (o : Orientation ℝ E2 (Fin 2)) :
    ∃ c : ℝ, 0 < c ∧ o.areaForm (extouchPoint R 1 -ᵥ extouchPoint R 0)
        (extouchPoint R 2 -ᵥ extouchPoint R 0) =
      c * o.areaForm (R.points 1 -ᵥ R.points 0) (R.points 2 -ᵥ R.points 0) := by
  obtain ⟨t₀, ht₀0, ht₀1, hP₀⟩ := sbtw_exists_Ioo
    (sbtw_extouchPoint R (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide))
  obtain ⟨t₁, ht₁0, ht₁1, hP₁⟩ := sbtw_exists_Ioo
    (sbtw_extouchPoint R (i₁ := 2) (i₂ := 1) (i₃ := 0) (by decide) (by decide) (by decide))
  obtain ⟨t₂, ht₂0, ht₂1, hP₂⟩ := sbtw_exists_Ioo
    (sbtw_extouchPoint R (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide))
  refine ⟨t₀ * t₁ * t₂ + (1 - t₀) * (1 - t₁) * (1 - t₂), ?_, ?_⟩
  · have := sub_pos.mpr ht₀1; have := sub_pos.mpr ht₁1; have := sub_pos.mpr ht₂1; positivity
  · set u := R.points 1 -ᵥ R.points 0; set v := R.points 2 -ᵥ R.points 0
    have hv₁ : extouchPoint R 1 -ᵥ extouchPoint R 0 = (-(1 - t₀)) • u + (1 - t₁ - t₀) • v := by
      rw [← hP₀, ← hP₁, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        ← vsub_sub_vsub_cancel_right _ _ (R.points 0), vadd_vsub_assoc, vadd_vsub_assoc,
        ← vsub_sub_vsub_cancel_right (R.points 2) (R.points 1) (R.points 0),
        ← neg_vsub_eq_vsub_rev (R.points 2) (R.points 0)]; module
    have hv₂ : extouchPoint R 2 -ᵥ extouchPoint R 0 = (t₂ - 1 + t₀) • u + (-t₀) • v := by
      rw [← hP₀, ← hP₂, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        ← vsub_sub_vsub_cancel_right _ _ (R.points 0), vadd_vsub_assoc, vadd_vsub_assoc,
        vsub_self, ← vsub_sub_vsub_cancel_right (R.points 2) (R.points 1) (R.points 0)]; module
    rw [hv₁, hv₂]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      o.areaForm_apply_self, (LinearMap.IsAlt.neg o.areaForm_apply_self u v).symm]; ring

/-- The three extouch points `extouchPoint R` of a planar triangle `R` are affinely
independent. -/
theorem affineIndependent_extouchPoint (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    AffineIndependent ℝ (extouchPoint R) := by
  obtain ⟨c, hc_pos, hc_eq⟩ := extouchPoint_areaForm_factor R stdPlaneOrientation
  have hext := (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    (extouchPoint R 0) (extouchPoint R 1) (extouchPoint R 2)).mp
    (by rw [hc_eq]; exact mul_ne_zero hc_pos.ne' (triangle_areaForm_ne_zero R))
  have hfn : extouchPoint R = ![extouchPoint R 0, extouchPoint R 1, extouchPoint R 2] :=
    List.ofFn_inj.mp rfl
  rwa [hfn]

/-- The **extouch triangle** of a planar triangle `R`, with vertices `extouchPoint R i`
(Definition 2.2, `fourth_polygons.tex:279-286`). -/
noncomputable def extouchTriangle (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨extouchPoint R, affineIndependent_extouchPoint R⟩
/-- Definitional expansion of `extouchTriangle`. -/
theorem extouchTriangle_def (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    extouchTriangle R = ⟨extouchPoint R, affineIndependent_extouchPoint R⟩ := by rfl
/-- Vertex `i` of `extouchTriangle R` is `extouchPoint R i`. -/
@[simp] theorem extouchTriangle_points (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (extouchTriangle R).points i = extouchPoint R i := by rfl
/-- `extouchTriangle` commutes with planar affine isometric equivalences. -/
theorem extouchTriangle_map (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    extouchTriangle (R.map f.toAffineEquiv.toAffineMap f.injective) =
      (extouchTriangle R).map f.toAffineEquiv.toAffineMap f.injective :=
  Affine.Simplex.ext fun i ↦ (R.excenterExists {i}).touchpoint_map f.toAffineIsometry i
/-- `extouchTriangle` commutes with arbitrary vertex permutations `e : Fin 3 ≃ Fin 3`. -/
theorem extouchTriangle_reindex (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Fin 3 ≃ Fin 3) : extouchTriangle (R.reindex e) = (extouchTriangle R).reindex e :=
  Affine.Simplex.ext fun i ↦ by simp [extouchTriangle, extouchPoint, R.touchpoint_reindex]

/-- `extouchTriangle R` has strictly positive signed area if and only if `R` does. -/
theorem signedArea_extouchTriangle_pos_iff (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :
    0 < (extouchTriangle R).toPolygon.signedArea o ↔ 0 < R.toPolygon.signedArea o := by
  obtain ⟨c, hc_pos, hc_eq⟩ := extouchPoint_areaForm_factor R o
  rw [Polygon.signedArea_three, Polygon.signedArea_three]
  change 0 < 2⁻¹ * o.areaForm (extouchPoint R 1 -ᵥ extouchPoint R 0)
      (extouchPoint R 2 -ᵥ extouchPoint R 0) ↔
    0 < 2⁻¹ * o.areaForm (R.points 1 -ᵥ R.points 0) (R.points 2 -ᵥ R.points 0)
  rw [hc_eq, ← mul_assoc, mul_comm (2⁻¹ : ℝ) c, mul_assoc]
  exact mul_pos_iff_of_pos_left hc_pos
/-- `extouchTriangle R` has strictly negative signed area if and only if `R` does. -/
theorem signedArea_extouchTriangle_neg_iff (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :
    (extouchTriangle R).toPolygon.signedArea o < 0 ↔ R.toPolygon.signedArea o < 0 := by
  simpa [Polygon.signedArea_neg_orientation] using signedArea_extouchTriangle_pos_iff R (-o)

/-! ### Section 2: Tangent-Segment Formulas, Heron's Formula, and Extouch Side Relations -/

/-- Length of the side of `T` opposite vertex `i`. -/
noncomputable def triSide (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Fin 3 → ℝ
  | 0 => dist (T.points 1) (T.points 2)
  | 1 => dist (T.points 2) (T.points 0)
  | 2 => dist (T.points 0) (T.points 1)
/-- Definitional expansion of `triSide`. -/
theorem triSide_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triSide T i = match i with
      | 0 => dist (T.points 1) (T.points 2)
      | 1 => dist (T.points 2) (T.points 0)
      | 2 => dist (T.points 0) (T.points 1) := by rfl
/-- Side opposite vertex `0` has length `dist (T.points 1) (T.points 2)`. -/
@[simp] theorem triSide_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triSide T 0 = dist (T.points 1) (T.points 2) := by rfl
/-- Side opposite vertex `1` has length `dist (T.points 2) (T.points 0)`. -/
@[simp] theorem triSide_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triSide T 1 = dist (T.points 2) (T.points 0) := by rfl
/-- Side opposite vertex `2` has length `dist (T.points 0) (T.points 1)`. -/
@[simp] theorem triSide_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triSide T 2 = dist (T.points 0) (T.points 1) := by rfl
/-- Every side length of a triangle `T` is strictly positive. -/
theorem triSide_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    0 < triSide T i := by fin_cases i <;> simp [triSide, dist_pos, T.independent.injective.ne]
/-- Planar affine isometric equivalences preserve `triSide`. -/
theorem triSide_map (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triSide (T.map f.toAffineEquiv.toAffineMap f.injective) i = triSide T i := by
  fin_cases i <;> exact f.isometry.dist_eq _ _

/-- Semiperimeter `(triSide T 0 + triSide T 1 + triSide T 2) / 2` of a planar triangle `T`. -/
noncomputable def triSemiperimeter (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (triSide T 0 + triSide T 1 + triSide T 2) / 2
/-- Definitional expansion of `triSemiperimeter`. -/
theorem triSemiperimeter_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triSemiperimeter T = (triSide T 0 + triSide T 1 + triSide T 2) / 2 := by rfl
/-- The semiperimeter of any planar triangle is strictly positive. -/
theorem triSemiperimeter_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < triSemiperimeter T := by
  rw [triSemiperimeter_def]; linarith [triSide_pos T 0, triSide_pos T 1, triSide_pos T 2]

private theorem wbtw_dist_add_dist {a b c : E2} (h : Wbtw ℝ a b c) :
    dist a b + dist b c = dist a c := by
  rcases h with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg (sub_nonneg.mpr ht1)]; ring

/-- General tangent-segment formula from `R.points i₂` to `extouchPoint R i₁` for distinct
`i₁, i₂, i₃ : Fin 3`. -/
theorem dist_point_extouchPoint (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    dist (R.points i₂) (extouchPoint R i₁) =
      (dist (R.points i₂) (R.points i₃) + dist (R.points i₁) (R.points i₃) -
        dist (R.points i₁) (R.points i₂)) / 2 := by
  have hm (j k : Fin 3) (hjk : j ≠ k) :
      R.points j ∈ affineSpan ℝ (Set.range (R.faceOpposite k).points) := by
    rw [Affine.Simplex.range_faceOpposite_points]; exact R.mem_affineSpan_image_iff.mpr hjk
  have ht := isTangentAt_extouchCircle_touchpoint R i₁
  have heq₁ := (ht i₂).dist_eq_of_mem_of_mem (ht i₃) (hm i₁ i₂ h₁₂) (hm i₁ i₃ h₁₃)
  have heq₂ := (ht i₁).dist_eq_of_mem_of_mem (ht i₃) (hm i₂ i₁ h₁₂.symm) (hm i₂ i₃ h₂₃)
  have heq₃ := (ht i₁).dist_eq_of_mem_of_mem (ht i₂) (hm i₃ i₁ h₁₃.symm) (hm i₃ i₂ h₂₃.symm)
  have hsb₁ := wbtw_dist_add_dist
    (sbtw_extouchPoint R (i₁ := i₂) (i₂ := i₁) (i₃ := i₃) h₁₂.symm h₂₃ h₁₃).wbtw
  have hsb₂ := wbtw_dist_add_dist (sbtw_touchpoint_extension R h₁₂ h₁₃ h₂₃).symm.wbtw
  have hsb₃ := wbtw_dist_add_dist (sbtw_touchpoint_extension R h₁₃ h₁₂ h₂₃.symm).symm.wbtw
  change dist (R.points i₂) (extouchPoint R i₁) = _ at heq₂
  change dist (R.points i₃) (extouchPoint R i₁) = _ at heq₃
  rw [dist_comm (extouchPoint R i₁) (R.points i₃)] at hsb₁; linarith

/-- Tangent-segment length `dist (R.points 0) (extouchPoint R 2) = S - y`. -/
theorem dist_point_zero_extouchPoint_two (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (R.points 0) (extouchPoint R 2) = triSemiperimeter R - triSide R 1 := by
  rw [dist_point_extouchPoint R (i₃ := 1) (by decide) (by decide) (by decide),
    triSemiperimeter_def, triSide_zero, triSide_one, triSide_two, dist_comm (R.points 2)]; ring
/-- Tangent-segment length `dist (R.points 0) (extouchPoint R 1) = S - z`. -/
theorem dist_point_zero_extouchPoint_one (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (R.points 0) (extouchPoint R 1) = triSemiperimeter R - triSide R 2 := by
  rw [dist_point_extouchPoint R (i₃ := 2) (by decide) (by decide) (by decide),
    triSemiperimeter_def, triSide_zero, triSide_one, triSide_two,
    dist_comm (R.points 0) (R.points 2), dist_comm (R.points 1) (R.points 0)]; ring
/-- Tangent-segment length `dist (R.points 1) (extouchPoint R 0) = S - z`. -/
theorem dist_point_one_extouchPoint_zero (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (R.points 1) (extouchPoint R 0) = triSemiperimeter R - triSide R 2 := by
  rw [dist_point_extouchPoint R (i₃ := 2) (by decide) (by decide) (by decide),
    triSemiperimeter_def, triSide_zero, triSide_one, triSide_two, dist_comm (R.points 0)]; ring
/-- Tangent-segment length `dist (R.points 1) (extouchPoint R 2) = S - x`. -/
theorem dist_point_one_extouchPoint_two (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (R.points 1) (extouchPoint R 2) = triSemiperimeter R - triSide R 0 := by
  rw [dist_point_extouchPoint R (i₃ := 0) (by decide) (by decide) (by decide),
    triSemiperimeter_def, triSide_zero, triSide_one, triSide_two,
    dist_comm (R.points 1) (R.points 0), dist_comm (R.points 2) (R.points 1)]; ring
/-- Tangent-segment length `dist (R.points 2) (extouchPoint R 0) = S - y`. -/
theorem dist_point_two_extouchPoint_zero (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (R.points 2) (extouchPoint R 0) = triSemiperimeter R - triSide R 1 := by
  rw [dist_point_extouchPoint R (i₃ := 1) (by decide) (by decide) (by decide),
    triSemiperimeter_def, triSide_zero, triSide_one, triSide_two,
    dist_comm (R.points 2) (R.points 1), dist_comm (R.points 0) (R.points 2)]; ring
/-- Tangent-segment length `dist (R.points 2) (extouchPoint R 1) = S - x`. -/
theorem dist_point_two_extouchPoint_one (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (R.points 2) (extouchPoint R 1) = triSemiperimeter R - triSide R 0 := by
  rw [dist_point_extouchPoint R (i₃ := 0) (by decide) (by decide) (by decide),
    triSemiperimeter_def, triSide_zero, triSide_one, triSide_two,
    dist_comm (R.points 1) (R.points 0), dist_comm (R.points 1) (R.points 2)]; ring

/-- Strict triangle inequality in semiperimeter form: `0 < triSemiperimeter T - triSide T i`. -/
theorem sub_triSide_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    0 < triSemiperimeter T - triSide T i := by
  fin_cases i
  · change 0 < triSemiperimeter T - triSide T 0; rw [← dist_point_one_extouchPoint_two T, dist_pos]
    exact (sbtw_extouchPoint T (i₁ := 0) (i₃ := 1)
      (by decide) (by decide) (by decide)).ne_right.symm
  · change 0 < triSemiperimeter T - triSide T 1; rw [← dist_point_zero_extouchPoint_two T, dist_pos]
    exact (sbtw_extouchPoint T (i₁ := 0) (i₃ := 1)
      (by decide) (by decide) (by decide)).ne_left.symm
  · change 0 < triSemiperimeter T - triSide T 2; rw [← dist_point_zero_extouchPoint_one T, dist_pos]
    exact (sbtw_extouchPoint T (i₁ := 2) (i₃ := 0)
      (by decide) (by decide) (by decide)).ne_right.symm

/-- Every planar triangle `T` has strictly positive area `0 < T.volume`. -/
theorem volume_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : 0 < T.volume := by
  rw [← T.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation]
  exact abs_pos.mpr (T.signedArea_toPolygon_ne_zero stdPlaneOrientation)

/-- **Heron's formula** for the squared area of a planar triangle `R`:
`R.volume ^ 2 = S * (S - x) * (S - y) * (S - z)`. -/
theorem heron_volume_sq (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    R.volume ^ 2 = triSemiperimeter R * (triSemiperimeter R - triSide R 0) *
      (triSemiperimeter R - triSide R 1) * (triSemiperimeter R - triSide R 2) := by
  have hvol := R.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hcos := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (R.points 1) (R.points 0) (R.points 2)
  have hsc := Real.sin_sq_add_cos_sq (∠ (R.points 1) (R.points 0) (R.points 2))
  rw [dist_comm (R.points 1) (R.points 0), dist_comm (R.points 0) (R.points 2)] at hvol
  rw [dist_comm (R.points 1) (R.points 0)] at hcos
  rw [triSemiperimeter_def, triSide_zero, triSide_one, triSide_two]
  set x := dist (R.points 1) (R.points 2); set y := dist (R.points 2) (R.points 0)
  set z := dist (R.points 0) (R.points 1); set θ := ∠ (R.points 1) (R.points 0) (R.points 2)
  have h16 : 16 * R.volume ^ 2 = 16 * ((x + y + z) / 2 * ((x + y + z) / 2 - x) *
      ((x + y + z) / 2 - y) * ((x + y + z) / 2 - z)) := by
    linear_combination (norm := ring) 16 * (R.volume + 2⁻¹ * z * y * Real.sin θ) * hvol +
      4 * z ^ 2 * y ^ 2 * hsc - (z * z + y * y - x * x + 2 * z * y * Real.cos θ) * hcos
  linarith

private theorem angle_extouchPoint_eq_angle_points (R : Affine.Triangle ℝ E2)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ∠ (extouchPoint R i₃) (R.points i₁) (extouchPoint R i₂) =
      ∠ (R.points i₂) (R.points i₁) (R.points i₃) := by
  obtain ⟨t₃, ht₃_pos, _, hP₃⟩ :=
    sbtw_exists_Ioo (sbtw_extouchPoint R (i₁ := i₁) (i₂ := i₃) (i₃ := i₂) h₁₃ h₁₂ h₂₃.symm)
  obtain ⟨t₂, _, ht₂_lt, hP₂⟩ := sbtw_exists_Ioo
    (sbtw_extouchPoint R (i₁ := i₃) (i₂ := i₂) (i₃ := i₁) h₂₃.symm h₁₃.symm h₁₂.symm)
  have hv₃ : extouchPoint R i₃ -ᵥ R.points i₁ = t₃ • (R.points i₂ -ᵥ R.points i₁) := by
    rw [← hP₃, AffineMap.lineMap_apply, vadd_vsub]
  have hv₂ : extouchPoint R i₂ -ᵥ R.points i₁ = (1 - t₂) • (R.points i₃ -ᵥ R.points i₁) := by
    rw [← hP₂, AffineMap.lineMap_apply, ← vsub_sub_vsub_cancel_right _ _ (R.points i₁),
      vadd_vsub_assoc, vsub_self, ← neg_vsub_eq_vsub_rev (R.points i₁) (R.points i₃)]; module
  unfold EuclideanGeometry.angle
  rw [hv₃, hv₂, InnerProductGeometry.angle_smul_left_of_pos _ _ ht₃_pos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ (sub_pos.mpr ht₂_lt)]

private theorem extouch_side_sq_aux (R : Affine.Triangle ℝ E2)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    let x := dist (R.points i₂) (R.points i₃)
    let y := dist (R.points i₁) (R.points i₃)
    let z := dist (R.points i₁) (R.points i₂)
    z * y * (x ^ 2 - dist (extouchPoint R i₃) (extouchPoint R i₂) ^ 2) =
      (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) / 4 := by
  intro x y z
  have hcosR := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (R.points i₂) (R.points i₁) (R.points i₃)
  have hcosE := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (extouchPoint R i₃) (R.points i₁) (extouchPoint R i₂)
  rw [angle_extouchPoint_eq_angle_points R h₁₂ h₁₃ h₂₃,
    dist_comm (extouchPoint R i₃) (R.points i₁), dist_comm (extouchPoint R i₂) (R.points i₁),
    dist_point_extouchPoint R (i₁ := i₃) (i₂ := i₁) (i₃ := i₂) h₁₃.symm h₂₃.symm h₁₂,
    dist_point_extouchPoint R (i₁ := i₂) (i₂ := i₁) (i₃ := i₃) h₁₂.symm h₂₃ h₁₃] at hcosE
  rw [dist_comm (R.points i₂) (R.points i₁), dist_comm (R.points i₃) (R.points i₁)] at hcosR
  rw [dist_comm (R.points i₃) (R.points i₂), dist_comm (R.points i₃) (R.points i₁),
    dist_comm (R.points i₂) (R.points i₁)] at hcosE
  linear_combination (norm := ring) -z * y * hcosE + (x - y + z) * (x + y - z) / 4 * hcosR

/-- Product form of the extouch side-length relation opposite vertex `0`
(correcting Equation (3) of `fourth_polygons.tex:332` by the factor of `4`). -/
theorem four_mul_volume_sq_eq_extouch_zero (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    4 * R.volume ^ 2 =
      triSide R 1 * triSide R 2 * ((triSide R 0) ^ 2 - (triSide (extouchTriangle R) 0) ^ 2) := by
  have h := extouch_side_sq_aux R (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  dsimp only at h; rw [heron_volume_sq R, triSemiperimeter_def]
  simp only [triSide_zero, triSide_one, triSide_two, extouchTriangle_points]
  rw [dist_comm (R.points 2) (R.points 0), dist_comm (extouchPoint R 1)]; linear_combination -h
/-- Product form of the extouch side-length relation opposite vertex `1`. -/
theorem four_mul_volume_sq_eq_extouch_one (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    4 * R.volume ^ 2 =
      triSide R 2 * triSide R 0 * ((triSide R 1) ^ 2 - (triSide (extouchTriangle R) 1) ^ 2) := by
  have h := extouch_side_sq_aux R (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)
  dsimp only at h; rw [heron_volume_sq R, triSemiperimeter_def]
  simp only [triSide_zero, triSide_one, triSide_two, extouchTriangle_points]
  rw [dist_comm (R.points 0) (R.points 1), dist_comm (extouchPoint R 2)]; linear_combination -h
/-- Product form of the extouch side-length relation opposite vertex `2`. -/
theorem four_mul_volume_sq_eq_extouch_two (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    4 * R.volume ^ 2 =
      triSide R 0 * triSide R 1 * ((triSide R 2) ^ 2 - (triSide (extouchTriangle R) 2) ^ 2) := by
  have h := extouch_side_sq_aux R (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
  dsimp only at h; rw [heron_volume_sq R, triSemiperimeter_def]
  simp only [triSide_zero, triSide_one, triSide_two, extouchTriangle_points]
  rw [dist_comm (R.points 1) (R.points 2), dist_comm (extouchPoint R 0)]; linear_combination -h

/-- Squared side length opposite vertex `0` of `extouchTriangle R`
(correcting Equation (2) of `fourth_polygons.tex:322`). -/
theorem triSide_extouchTriangle_zero_sq (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (triSide (extouchTriangle R) 0) ^ 2 =
      (triSide R 0) ^ 2 - 4 * R.volume ^ 2 / (triSide R 1 * triSide R 2) := by
  rw [four_mul_volume_sq_eq_extouch_zero R,
    mul_div_cancel_left₀ _ (mul_ne_zero (triSide_pos R 1).ne' (triSide_pos R 2).ne')]; ring
/-- Squared side length opposite vertex `1` of `extouchTriangle R`. -/
theorem triSide_extouchTriangle_one_sq (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (triSide (extouchTriangle R) 1) ^ 2 =
      (triSide R 1) ^ 2 - 4 * R.volume ^ 2 / (triSide R 2 * triSide R 0) := by
  rw [four_mul_volume_sq_eq_extouch_one R,
    mul_div_cancel_left₀ _ (mul_ne_zero (triSide_pos R 2).ne' (triSide_pos R 0).ne')]; ring
/-- Squared side length opposite vertex `2` of `extouchTriangle R`. -/
theorem triSide_extouchTriangle_two_sq (R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (triSide (extouchTriangle R) 2) ^ 2 =
      (triSide R 2) ^ 2 - 4 * R.volume ^ 2 / (triSide R 0 * triSide R 1) := by
  rw [four_mul_volume_sq_eq_extouch_two R,
    mul_div_cancel_left₀ _ (mul_ne_zero (triSide_pos R 0).ne' (triSide_pos R 1).ne')]; ring

/-! ### Section 3: Planar SSS Congruence and Proof of Theorem 1 (`thm:extouch`) -/

private theorem dist_fin_two_sq (p q : E2) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp [Real.dist_eq]

/-- Existence of a planar triangle with prescribed side lengths `(x, y, z)` satisfying strict
positivity and strict semiperimeter inequalities. -/
theorem exists_triangle_of_sides {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsx : 0 < (x + y + z) / 2 - x) (hsy : 0 < (x + y + z) / 2 - y)
    (hsz : 0 < (x + y + z) / 2 - z) :
    ∃ R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      triSide R 0 = x ∧ triSide R 1 = y ∧ triSide R 2 = z := by
  set px : ℝ := (z ^ 2 + y ^ 2 - x ^ 2) / (2 * z)
  have hdiff_pos : 0 < y ^ 2 - px ^ 2 := by
    have : 0 < (x + y + z) / 2 := by linarith
    have hid : y ^ 2 - px ^ 2 = 16 * ((x + y + z) / 2) * ((x + y + z) / 2 - x) *
        ((x + y + z) / 2 - y) * ((x + y + z) / 2 - z) / (4 * z ^ 2) := by
      dsimp only [px]; field_simp; ring
    rw [hid]; exact div_pos (by positivity) (by positivity)
  set py : ℝ := Real.sqrt (y ^ 2 - px ^ 2)
  have hpy_pos : 0 < py := Real.sqrt_pos.mpr hdiff_pos
  have hpy_sq : py ^ 2 = y ^ 2 - px ^ 2 := Real.sq_sqrt hdiff_pos.le
  let p₀ : E2 := !₂[(0 : ℝ), 0]; let p₁ : E2 := !₂[z, 0]; let p₂ : E2 := !₂[px, py]
  have hind : AffineIndependent ℝ ![p₀, p₁, p₂] :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p₀ p₁ p₂).mp
      (by simp [p₀, p₁, p₂, mul_ne_zero hz.ne' hpy_pos.ne'])
  refine ⟨⟨![p₀, p₁, p₂], hind⟩, (sq_eq_sq₀ dist_nonneg hx.le).mp ?_,
    (sq_eq_sq₀ dist_nonneg hy.le).mp ?_, (sq_eq_sq₀ dist_nonneg hz.le).mp ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      dist_fin_two_sq, p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_fin_one, zero_sub, neg_sq,
      hpy_sq]; dsimp only [px]; field_simp; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      dist_fin_two_sq, p₀, p₂, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    linarith [hpy_sq]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_fin_two_sq, p₀, p₁,
      Matrix.cons_val_fin_one]; ring

private noncomputable def cramerMap (u₁ v₁ u₂ v₂ : E2) : E2 →ₗ[ℝ] E2 :=
  let d := (stdPlaneOrientation.areaForm u₁ v₁)⁻¹
  (d • stdPlaneOrientation.areaForm.flip v₁).smulRight u₂ +
    (d • stdPlaneOrientation.areaForm u₁).smulRight v₂
private theorem cramerMap_apply (u₁ v₁ u₂ v₂ w : E2) : cramerMap u₁ v₁ u₂ v₂ w =
    ((stdPlaneOrientation.areaForm u₁ v₁)⁻¹ * stdPlaneOrientation.areaForm w v₁) • u₂ +
      ((stdPlaneOrientation.areaForm u₁ v₁)⁻¹ * stdPlaneOrientation.areaForm u₁ w) • v₂ := rfl
private theorem cramer_decomp {u v : E2} (hd : stdPlaneOrientation.areaForm u v ≠ 0) (w : E2) :
    ((stdPlaneOrientation.areaForm u v)⁻¹ * stdPlaneOrientation.areaForm w v) • u +
      ((stdPlaneOrientation.areaForm u v)⁻¹ * stdPlaneOrientation.areaForm u w) • v = w := by
  simp only [stdPlaneOrientation_areaForm_apply] at hd ⊢
  ext j; fin_cases j <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
    Fin.mk_one] <;> (field_simp; ring)
private theorem cramerMap_fst {u₁ v₁ : E2} (hd : stdPlaneOrientation.areaForm u₁ v₁ ≠ 0)
    (u₂ v₂ : E2) : cramerMap u₁ v₁ u₂ v₂ u₁ = u₂ := by
  rw [cramerMap_apply, stdPlaneOrientation.areaForm_apply_self, mul_zero, zero_smul, add_zero,
    inv_mul_cancel₀ hd, one_smul]
private theorem cramerMap_snd {u₁ v₁ : E2} (hd : stdPlaneOrientation.areaForm u₁ v₁ ≠ 0)
    (u₂ v₂ : E2) : cramerMap u₁ v₁ u₂ v₂ v₁ = v₂ := by
  rw [cramerMap_apply, stdPlaneOrientation.areaForm_apply_self, mul_zero, zero_smul, zero_add,
    inv_mul_cancel₀ hd, one_smul]
private theorem cramerMap_comp {u₁ v₁ u₂ v₂ : E2} (hd₁ : stdPlaneOrientation.areaForm u₁ v₁ ≠ 0)
    (hd₂ : stdPlaneOrientation.areaForm u₂ v₂ ≠ 0) :
    (cramerMap u₁ v₁ u₂ v₂).comp (cramerMap u₂ v₂ u₁ v₁) = LinearMap.id :=
  LinearMap.ext fun w ↦ by
    rw [LinearMap.comp_apply, cramerMap_apply u₂ v₂ u₁ v₁ w, map_add, map_smul, map_smul,
      cramerMap_fst hd₁, cramerMap_snd hd₁, cramer_decomp hd₂ w, LinearMap.id_apply]

/-- **Planar SSS triangle congruence**: if two triangles `T₁, T₂` in `EuclideanSpace ℝ (Fin 2)`
have equal corresponding side lengths, some planar affine isometric equivalence maps `T₁` to
`T₂`. -/
theorem exists_affineIsometryEquiv_of_triSide_eq
    (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀ i : Fin 3, triSide T₁ i = triSide T₂ i) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      T₁.map Φ.toAffineEquiv.toAffineMap Φ.injective = T₂ := by
  set u₁ := T₁.points 1 -ᵥ T₁.points 0; set v₁ := T₁.points 2 -ᵥ T₁.points 0
  set u₂ := T₂.points 1 -ᵥ T₂.points 0; set v₂ := T₂.points 2 -ᵥ T₂.points 0
  have hd₁ : stdPlaneOrientation.areaForm u₁ v₁ ≠ 0 := triangle_areaForm_ne_zero T₁
  have hd₂ : stdPlaneOrientation.areaForm u₂ v₂ ≠ 0 := triangle_areaForm_ne_zero T₂
  let L : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofLinearMap (cramerMap u₁ v₁ u₂ v₂) (cramerMap u₂ v₂ u₁ v₁)
    (cramerMap_comp hd₁ hd₂) (cramerMap_comp hd₂ hd₁)
  have hu_norm : ‖u₁‖ = ‖u₂‖ := by
    simpa only [triSide_two, dist_comm (T₁.points 0), dist_comm (T₂.points 0),
      dist_eq_norm_vsub] using hside 2
  have hv_norm : ‖v₁‖ = ‖v₂‖ := by simpa [v₁, v₂, dist_eq_norm_vsub] using hside 1
  have huv_norm : ‖v₁ - u₁‖ = ‖v₂ - u₂‖ := by
    have h0 := hside 0
    simp only [triSide_zero, dist_comm (T₁.points 1), dist_comm (T₂.points 1),
      dist_eq_norm_vsub] at h0
    rwa [← vsub_sub_vsub_cancel_right (T₁.points 2) (T₁.points 1) (T₁.points 0),
      ← vsub_sub_vsub_cancel_right (T₂.points 2) (T₂.points 1) (T₂.points 0)] at h0
  have hinner : ⟪u₁, v₁⟫ = ⟪u₂, v₂⟫ := by
    have hp₁ := norm_sub_sq_real v₁ u₁; have hp₂ := norm_sub_sq_real v₂ u₂
    rw [real_inner_comm u₁ v₁, hu_norm, hv_norm, huv_norm] at hp₁
    rw [real_inner_comm u₂ v₂] at hp₂; linarith
  have hnorm (w : E2) : ‖L w‖ = ‖w‖ := by
    set c₀ := (stdPlaneOrientation.areaForm u₁ v₁)⁻¹ * stdPlaneOrientation.areaForm w v₁
    set c₁ := (stdPlaneOrientation.areaForm u₁ v₁)⁻¹ * stdPlaneOrientation.areaForm u₁ w
    have hlhs : L w = c₀ • u₂ + c₁ • v₂ := cramerMap_apply u₁ v₁ u₂ v₂ w
    have hrhs : w = c₀ • u₁ + c₁ • v₁ := (cramer_decomp hd₁ w).symm
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hlhs, hrhs, norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      hu_norm, hv_norm, hinner]
  let e' : E2 ≃ₗᵢ[ℝ] E2 := { L with norm_map' := hnorm }
  let Φ : E2 ≃ᵃⁱ[ℝ] E2 := AffineIsometryEquiv.mk'
    (fun p ↦ e' (p -ᵥ T₁.points 0) +ᵥ T₂.points 0) e' (T₁.points 0) (fun _ ↦ by simp)
  refine ⟨Φ, Affine.Simplex.ext fun i ↦ ?_⟩; fin_cases i
  · simp [Φ]
  · change cramerMap u₁ v₁ u₂ v₂ u₁ +ᵥ T₂.points 0 = T₂.points 1; rw [cramerMap_fst hd₁, vsub_vadd]
  · change cramerMap u₁ v₁ u₂ v₂ v₁ +ᵥ T₂.points 0 = T₂.points 2; rw [cramerMap_snd hd₁, vsub_vadd]

private noncomputable def ivtSide (a s x : ℝ) : ℝ :=
  (x ^ 2 - a ^ 2 + Real.sqrt (x ^ 4 + 2 * (2 * s ^ 2 - a ^ 2) * x ^ 2 + a ^ 4)) / (2 * x)
private noncomputable def ivtSemiperim (a b c x : ℝ) : ℝ :=
  (x + ivtSide a b x + ivtSide a c x) / 2
private noncomputable def ivtFunc (a b c x : ℝ) : ℝ :=
  ivtSide a b x * ivtSide a c x * (x ^ 2 - a ^ 2) -
    4 * ivtSemiperim a b c x * (ivtSemiperim a b c x - x) *
      (ivtSemiperim a b c x - ivtSide a b x) * (ivtSemiperim a b c x - ivtSide a c x)
private theorem ivtDisc_eq (a s x : ℝ) :
    x ^ 4 + 2 * (2 * s ^ 2 - a ^ 2) * x ^ 2 + a ^ 4 = (x ^ 2 - a ^ 2) ^ 2 + (2 * s * x) ^ 2 := by
  ring
private theorem ivtSide_pos {a s x : ℝ} (hs : 0 < s) (hx : a ≤ x) (ha : 0 < a) :
    0 < ivtSide a s x := by
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx
  have hx_sq : a ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos ha, abs_of_pos hx_pos]; exact hx)
  have hpos_sq : 0 < (2 * s * x) ^ 2 := sq_pos_of_pos (by positivity)
  have hsqrt : 0 < Real.sqrt (x ^ 4 + 2 * (2 * s ^ 2 - a ^ 2) * x ^ 2 + a ^ 4) :=
    Real.sqrt_pos.mpr (by rw [ivtDisc_eq]; linarith [sq_nonneg (x ^ 2 - a ^ 2)])
  unfold ivtSide; exact div_pos (by linarith) (by positivity)
private theorem ivtSide_eval_left {a s : ℝ} (ha : 0 < a) (hs : 0 < s) : ivtSide a s a = s := by
  unfold ivtSide
  have hd : a ^ 4 + 2 * (2 * s ^ 2 - a ^ 2) * a ^ 2 + a ^ 4 = (2 * s * a) ^ 2 := by ring
  rw [hd, sub_self, zero_add, Real.sqrt_sq (by positivity)]; field_simp
private theorem ivtSide_quad_eq {a s x : ℝ} (hx : 0 < x) :
    x * (ivtSide a s x ^ 2 - s ^ 2) = ivtSide a s x * (x ^ 2 - a ^ 2) := by
  have hdisc : 0 ≤ x ^ 4 + 2 * (2 * s ^ 2 - a ^ 2) * x ^ 2 + a ^ 4 := by rw [ivtDisc_eq]; positivity
  have hrel : 2 * x * ivtSide a s x - (x ^ 2 - a ^ 2) =
      Real.sqrt (x ^ 4 + 2 * (2 * s ^ 2 - a ^ 2) * x ^ 2 + a ^ 4) := by
    unfold ivtSide; field_simp; ring
  have hsq : (2 * x * ivtSide a s x - (x ^ 2 - a ^ 2)) ^ 2 =
      (x ^ 2 - a ^ 2) ^ 2 + (2 * s * x) ^ 2 := by rw [hrel, Real.sq_sqrt hdisc, ivtDisc_eq]
  have hmul : 4 * x * (x * (ivtSide a s x ^ 2 - s ^ 2) - ivtSide a s x * (x ^ 2 - a ^ 2)) = 0 := by
    linear_combination hsq
  linarith [mul_eq_zero.mp hmul |>.resolve_left (by positivity : 4 * x ≠ 0)]

private theorem continuousOn_ivtFunc {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ContinuousOn (ivtFunc a b c) (Set.Ici a) := by
  have hne : ∀ x ∈ Set.Ici a, 2 * x ≠ 0 := fun x hx ↦ by have : a ≤ x := hx; linarith
  have hside (s : ℝ) : ContinuousOn (ivtSide a s) (Set.Ici a) := by
    unfold ivtSide; fun_prop (disch := assumption)
  have hsemi : ContinuousOn (ivtSemiperim a b c) (Set.Ici a) :=
    ((continuousOn_id.add (hside b)).add (hside c)).div_const 2
  unfold ivtFunc
  exact (((hside b).mul (hside c)).mul ((continuousOn_id.pow 2).sub continuousOn_const)).sub
    ((((continuousOn_const.mul hsemi).mul (hsemi.sub continuousOn_id)).mul
      (hsemi.sub (hside b))).mul (hsemi.sub (hside c)))

private theorem tendsto_inv_pow {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun x : ℝ ↦ (x ^ n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn)
private theorem tendsto_one_sub_inv_sq (a : ℝ) :
    Tendsto (fun x : ℝ ↦ 1 - a ^ 2 * (x ^ 2)⁻¹) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub ((tendsto_inv_pow (by decide)).const_mul (a ^ 2))

private theorem tendsto_ivtSide_div (a s : ℝ) :
    Tendsto (fun x : ℝ ↦ ivtSide a s x / x) atTop (𝓝 1) := by
  have hrad : Tendsto (fun x : ℝ ↦
      1 + 2 * (2 * s ^ 2 - a ^ 2) * (x ^ 2)⁻¹ + a ^ 4 * (x ^ 4)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add
      ((tendsto_inv_pow (by decide)).const_mul (2 * (2 * s ^ 2 - a ^ 2)))).add
      ((tendsto_inv_pow (by decide)).const_mul (a ^ 4))
  have hg : Tendsto (fun x : ℝ ↦ (1 - a ^ 2 * (x ^ 2)⁻¹ +
      Real.sqrt (1 + 2 * (2 * s ^ 2 - a ^ 2) * (x ^ 2)⁻¹ + a ^ 4 * (x ^ 4)⁻¹)) / 2)
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((tendsto_one_sub_inv_sq a).add ((Real.continuous_sqrt.tendsto 1).comp hrad)).div_const 2
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp only [ivtSide]
  have hf : x ^ 4 + 2 * (2 * s ^ 2 - a ^ 2) * x ^ 2 + a ^ 4 =
      (x ^ 2) ^ 2 * (1 + 2 * (2 * s ^ 2 - a ^ 2) * (x ^ 2)⁻¹ + a ^ 4 * (x ^ 4)⁻¹) := by field_simp
  rw [hf, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; field_simp

private theorem tendsto_ivtFunc_atTop (a b c : ℝ) :
    Tendsto (ivtFunc a b c) atTop atTop := by
  have hy := tendsto_ivtSide_div a b; have hz := tendsto_ivtSide_div a c
  have hs : Tendsto (fun x : ℝ ↦ ivtSemiperim a b c x / x) atTop (𝓝 (3 / 2 : ℝ)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hy).add hz).div_const 2
    norm_num at h; refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; unfold ivtSemiperim; field_simp
  have hq := ((hy.mul hz).mul (tendsto_one_sub_inv_sq a)).sub
    (((((tendsto_const_nhds (x := (4 : ℝ))).mul hs).mul
      (hs.sub (tendsto_const_nhds (x := (1 : ℝ))))).mul (hs.sub hy)).mul (hs.sub hz))
  norm_num at hq
  refine (Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hq
    (tendsto_pow_atTop (by decide : 4 ≠ 0))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp only [ivtFunc]; field_simp

private theorem pos_of_mul_three_pos {u v w : ℝ}
    (hprod : 0 < u * v * w) (huv : 0 < u + v) (hvw : 0 < v + w) (hwu : 0 < w + u) :
    0 < u ∧ 0 < v ∧ 0 < w := by
  have aux (x y z : ℝ) (hp : 0 < x * y * z) (hxy : 0 < x + y) (hxz : 0 < x + z) : 0 < x := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (mul_pos (by linarith : 0 < y) (by linarith)).le]
  exact ⟨aux u v w hprod huv (by linarith), aux v w u (by linear_combination hprod) hvw
    (by linarith), aux w u v (by linear_combination hprod) hwu (by linarith)⟩

/-- **Theorem 1** (`thm:extouch`, `fourth_polygons.tex:300-304`): every triangle in the Euclidean
plane is the extouch triangle of some triangle. -/
theorem exists_extouchTriangle_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ R : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), extouchTriangle R = T := by
  set a := triSide T 0; set b := triSide T 1; set c := triSide T 2
  have ha := triSide_pos T 0; have hb := triSide_pos T 1; have hc := triSide_pos T 2
  have hfa : ivtFunc a b c a = -4 * T.volume ^ 2 := by
    unfold ivtFunc ivtSemiperim
    rw [ivtSide_eval_left ha hb, ivtSide_eval_left ha hc, sub_self, mul_zero, zero_sub,
      heron_volume_sq T, triSemiperimeter_def]; ring
  have hfa_neg : ivtFunc a b c a < 0 := by rw [hfa]; have := volume_pos T; nlinarith
  obtain ⟨M, hMa, hfM_pos⟩ := ((eventually_gt_atTop a).and
    ((tendsto_atTop.mp (tendsto_ivtFunc_atTop a b c) (1 : ℝ)).mono
      fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx)).exists
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hMa.le
    ((continuousOn_ivtFunc ha b c).mono Set.Icc_subset_Ici_self) ⟨hfa_neg.le, hfM_pos.le⟩
  have hx₀_gt : a < x₀ := hx₀_mem.1.lt_of_ne fun h ↦ by rw [← h] at hx₀_eq; linarith
  have hx₀_pos : 0 < x₀ := lt_trans ha hx₀_gt
  set y₀ := ivtSide a b x₀; set z₀ := ivtSide a c x₀; set S₀ := (x₀ + y₀ + z₀) / 2
  have hy₀_pos : 0 < y₀ := ivtSide_pos hb hx₀_gt.le ha
  have hz₀_pos : 0 < z₀ := ivtSide_pos hc hx₀_gt.le ha
  have hheron_eq : 4 * S₀ * (S₀ - x₀) * (S₀ - y₀) * (S₀ - z₀) = y₀ * z₀ * (x₀ ^ 2 - a ^ 2) := by
    unfold ivtFunc ivtSemiperim at hx₀_eq; dsimp only [y₀, z₀, S₀]; linarith
  have hprod_pos : 0 < (S₀ - x₀) * (S₀ - y₀) * (S₀ - z₀) := by
    have hrhs : 0 < y₀ * z₀ * (x₀ ^ 2 - a ^ 2) := mul_pos (mul_pos hy₀_pos hz₀_pos) (by nlinarith)
    have h4S : 0 < 4 * S₀ := by dsimp only [S₀]; positivity
    have hmul : 4 * S₀ * ((S₀ - x₀) * (S₀ - y₀) * (S₀ - z₀)) = y₀ * z₀ * (x₀ ^ 2 - a ^ 2) := by
      linear_combination hheron_eq
    exact pos_of_mul_pos_right (hmul.symm ▸ hrhs) h4S.le
  obtain ⟨hSx, hSy, hSz⟩ := pos_of_mul_three_pos hprod_pos
    (by dsimp only [S₀]; linarith) (by dsimp only [S₀]; linarith) (by dsimp only [S₀]; linarith)
  obtain ⟨R₀, hR₀0, hR₀1, hR₀2⟩ := exists_triangle_of_sides hx₀_pos hy₀_pos hz₀_pos hSx hSy hSz
  have hvolR₀ : 4 * R₀.volume ^ 2 = y₀ * z₀ * (x₀ ^ 2 - a ^ 2) := by
    rw [heron_volume_sq R₀, triSemiperimeter_def, hR₀0, hR₀1, hR₀2]
    dsimp only [S₀] at hheron_eq; linear_combination hheron_eq
  have hside_eq (i : Fin 3) : triSide (extouchTriangle R₀) i = triSide T i := by
    fin_cases i
    · have h0 := four_mul_volume_sq_eq_extouch_zero R₀; rw [hvolR₀, hR₀0, hR₀1, hR₀2] at h0
      exact (sq_eq_sq₀ (triSide_pos _ 0).le ha.le).mp
        (mul_left_cancel₀ (by positivity : y₀ * z₀ ≠ 0) (by linear_combination h0))
    · have h1 := four_mul_volume_sq_eq_extouch_one R₀
      have hqb : z₀ * x₀ * (y₀ ^ 2 - b ^ 2) = y₀ * z₀ * (x₀ ^ 2 - a ^ 2) := by
        linear_combination z₀ * ivtSide_quad_eq (a := a) (s := b) hx₀_pos
      rw [hvolR₀, ← hqb, hR₀0, hR₀1, hR₀2] at h1
      exact (sq_eq_sq₀ (triSide_pos _ 1).le hb.le).mp
        (mul_left_cancel₀ (by positivity : z₀ * x₀ ≠ 0) (by linear_combination h1))
    · have h2 := four_mul_volume_sq_eq_extouch_two R₀
      have hqc : x₀ * y₀ * (z₀ ^ 2 - c ^ 2) = y₀ * z₀ * (x₀ ^ 2 - a ^ 2) := by
        linear_combination y₀ * ivtSide_quad_eq (a := a) (s := c) hx₀_pos
      rw [hvolR₀, ← hqc, hR₀0, hR₀1, hR₀2] at h2
      exact (sq_eq_sq₀ (triSide_pos _ 2).le hc.le).mp
        (mul_left_cancel₀ (by positivity : x₀ * y₀ ≠ 0) (by linear_combination h2))
  obtain ⟨Φ, hΦ⟩ := exists_affineIsometryEquiv_of_triSide_eq (extouchTriangle R₀) T hside_eq
  exact ⟨R₀.map Φ.toAffineEquiv.toAffineMap Φ.injective, by rw [extouchTriangle_map, hΦ]⟩

end Papers.arxiv_2510_11869
