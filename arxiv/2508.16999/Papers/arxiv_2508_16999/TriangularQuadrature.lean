module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Gong, Yida He, Yue Mei, Xiaoying
   Zhuang, Fei Qin, Timon Rabczuk, "Physics-Informed Kolmogorov-Arnold Networks for
   multi-material elasticity problems in electronic packaging", arXiv:2508.16999,
   https://arxiv.org/abs/2508.16999v1, DOI: https://doi.org/10.1016/j.apm.2026.116793. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import Papers.arxiv_2508_16999.Defs

/-!
# Triangular Centroid vs. Delaunay Mesh Quadrature and Discrete Error Metrics

Planar mesh-based and uniform-grid quadrature rules and discrete error metrics for the
Physics-Informed Kolmogorov-Arnold Network (PIKAN) multi-material elasticity framework
(`arXiv:2508.16999`):

1. **Planar triangles and median-dual area partition** (`PlanarTriangle`,
   `PlanarTriangle.medianDualQuad0`, `PlanarTriangle.medianDualQuad1`,
   `PlanarTriangle.medianDualQuad2`): vertices, centroids, edge midpoints, barycentric coordinates
   on `EuclideanSpace ℝ (Fin 2)`, oriented and unsigned areas bridged to `Polygon.signedArea` and
   `EuclideanGeometry.stdPlaneOrientation`, and the equal-thirds theorem showing each corner
   median-dual quadrilateral has signed area `(1 / 3) * T.signedArea` and unsigned area
   `(1 / 3) * T.area`.
2. **Weighted mesh quadrature and Delaunay control areas** (`weightedSampleQuad`,
   `centroidMeshQuad`, `delaunayControlArea`, `delaunayMeshQuad`): total control-area conservation
   and elementwise three-vertex average rearrangement.
3. **Affine exactness, quadratic accuracy ratio, multi-material interfaces, and grid rules**
   (`triangleRefIntegral`, `planarQuadratic`, `sqNormIntegrand`, `diagBimaterialDensity`,
   `meshQuadratureWitness_unitSquare`, `compositeTrapezoidal2D`, `compositeSimpson1D`,
   `compositeSimpson2D`, `monteCarloQuad`): affine exactness of both rules, exact `1 / 3` quadratic
   error reduction of centroid over Delaunay quadrature, zero centroid error vs.
   `(1 / 3) * (ψ₁ - ψ₂)` Delaunay interface error on `[0, 1]^2`, and bridges to
   `intervalIntegral.compositeTrapezoidal`, `Quadrature.simpsonAvg`, and
   `NumericalAnalysis.meanGridValue`.
4. **Pointwise and discrete error metrics** (`pointwiseAbsError`, `pointwiseVecAbsError`,
   `percentRelError`, `vecPercentRelError`, `vecRelativeL2Error`): scalar and Euclidean displacement
   metrics bridged to `NeuralNetwork.meanAbsError`, `NeuralNetwork.maxAbsError`,
   `NeuralNetwork.overallRootMeanSquareError`, `NumericalAnalysis.l2GridNorm`, and
   `NumericalAnalysis.relativeL2Error`.

## Main declarations

* `Papers.arxiv_2508_16999.PlanarTriangle.centroid`,
  `Papers.arxiv_2508_16999.PlanarTriangle.signedArea`,
  `Papers.arxiv_2508_16999.PlanarTriangle.area`,
  `Papers.arxiv_2508_16999.PlanarTriangle.IsNonDegenerate`,
  `Papers.arxiv_2508_16999.PlanarTriangle.baryMap`,
  `Papers.arxiv_2508_16999.PlanarTriangle.baryMap_mem_convexHull`,
  `Papers.arxiv_2508_16999.PlanarTriangle.medianDualQuad0`,
  `Papers.arxiv_2508_16999.PlanarTriangle.medianDualQuad1`,
  `Papers.arxiv_2508_16999.PlanarTriangle.medianDualQuad2`,
  `Papers.arxiv_2508_16999.PlanarTriangle.signedArea_medianDualQuad0`,
  `Papers.arxiv_2508_16999.PlanarTriangle.signedArea_medianDualQuad1`,
  `Papers.arxiv_2508_16999.PlanarTriangle.signedArea_medianDualQuad2`,
  `Papers.arxiv_2508_16999.PlanarTriangle.abs_signedArea_medianDualQuad0`,
  `Papers.arxiv_2508_16999.PlanarTriangle.abs_signedArea_medianDualQuad1`,
  `Papers.arxiv_2508_16999.PlanarTriangle.abs_signedArea_medianDualQuad2`,
  `Papers.arxiv_2508_16999.PlanarTriangle.sum_abs_signedArea_medianDualQuads`.
* `Papers.arxiv_2508_16999.weightedSampleQuad`, `Papers.arxiv_2508_16999.centroidMeshQuad`,
  `Papers.arxiv_2508_16999.delaunayControlArea`,
  `Papers.arxiv_2508_16999.sum_delaunayControlArea`,
  `Papers.arxiv_2508_16999.delaunayMeshQuad`,
  `Papers.arxiv_2508_16999.delaunayMeshQuad_eq_sum_vertex_avg`.
* `Papers.arxiv_2508_16999.triangleRefIntegral`,
  `Papers.arxiv_2508_16999.triangleRefIntegral_coord_affine_eq_centroid`,
  `Papers.arxiv_2508_16999.triangleRefIntegral_coord_affine_eq_vertex_avg`,
  `Papers.arxiv_2508_16999.triangleRefIntegral_inner_affine_eq_centroid`,
  `Papers.arxiv_2508_16999.triangleRefIntegral_inner_affine_eq_vertex_avg`,
  `Papers.arxiv_2508_16999.planarQuadratic`, `Papers.arxiv_2508_16999.sqNormIntegrand`,
  `Papers.arxiv_2508_16999.abs_centroid_quad_error_planarQuadratic_eq_one_third`,
  `Papers.arxiv_2508_16999.abs_centroid_quad_error_lt_delaunay_of_isNonDegenerate`,
  `Papers.arxiv_2508_16999.unitRightTriangle_sqNormIntegrand_errors`,
  `Papers.arxiv_2508_16999.centroidMeshQuad_diagBimaterial_error`,
  `Papers.arxiv_2508_16999.delaunayMeshQuad_diagBimaterial_error`,
  `Papers.arxiv_2508_16999.meshQuadratureWitness_unitSquare`,
  `Papers.arxiv_2508_16999.compositeTrapezoidal2D`,
  `Papers.arxiv_2508_16999.compositeSimpson1D`,
  `Papers.arxiv_2508_16999.compositeSimpson2D`, `Papers.arxiv_2508_16999.monteCarloQuad`.
* `Papers.arxiv_2508_16999.pointwiseAbsError`, `Papers.arxiv_2508_16999.pointwiseVecAbsError`,
  `Papers.arxiv_2508_16999.percentRelError`, `Papers.arxiv_2508_16999.vecPercentRelError`,
  `Papers.arxiv_2508_16999.vecRelativeL2Error`,
  `Papers.arxiv_2508_16999.scalarRelativeL2Error_eq_eq23`,
  `Papers.arxiv_2508_16999.vecRelativeL2Error_eq_product_relativeL2Error`,
  `Papers.arxiv_2508_16999.vecRelativeL2Error_eq_zero_iff`,
  `Papers.arxiv_2508_16999.scalarRelativeL2Error_le_maxAbsError_div_rmse`.

## Source correspondence

`PIKAN_manuscritp.tex`:
* Section 3.3, Eq. (19), Fig. 3, and
  Fig. 4: `PlanarTriangle`, `PlanarTriangle.centroid`,
  `PlanarTriangle.area`, `PlanarTriangle.medianDualQuad0`, `PlanarTriangle.medianDualQuad1`,
  `PlanarTriangle.medianDualQuad2`, `PlanarTriangle.abs_signedArea_medianDualQuad0`,
  `PlanarTriangle.abs_signedArea_medianDualQuad1`, `PlanarTriangle.abs_signedArea_medianDualQuad2`,
  `PlanarTriangle.sum_abs_signedArea_medianDualQuads`, `weightedSampleQuad`, `centroidMeshQuad`,
  `delaunayControlArea`, `sum_delaunayControlArea`, `delaunayMeshQuad`,
  `delaunayMeshQuad_eq_sum_vertex_avg`, `meshQuadratureWitness_unitSquare`,
  `compositeTrapezoidal2D`, `compositeSimpson1D`, `compositeSimpson2D`, `monteCarloQuad`.
* Section 5, Figs. 25–26, and Figs. 40–41: `triangleRefIntegral`,
  `triangleRefIntegral_coord_affine_eq_centroid`, `triangleRefIntegral_coord_affine_eq_vertex_avg`,
  `abs_centroid_quad_error_planarQuadratic_eq_one_third`,
  `abs_centroid_quad_error_lt_delaunay_of_isNonDegenerate`,
  `centroidMeshQuad_diagBimaterial_error`, `delaunayMeshQuad_diagBimaterial_error`,
  `compositeTrapezoidal2D_sub_compositeSimpson2D_sqNormIntegrand_unit`.
* Section 5, Eqs. (21)–(23): `pointwiseAbsError`,
  `pointwiseVecAbsError`, `mean_pointwiseAbsError_eq_meanAbsError`,
  `sup_pointwiseAbsError_eq_maxAbsError`, `percentRelError`, `percentRelError_eq_zero_iff`,
  `percentRelError_const_mul`, `percentRelError_triangle`, `vecPercentRelError`,
  `scalarRelativeL2Error_eq_eq23`, `vecRelativeL2Error`, `vecRelativeL2Error_eq_zero_iff`,
  `vecRelativeL2Error_smul`, `scalarRelativeL2Error_le_maxAbsError_div_rmse`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16999

open MeasureTheory Set
open scoped EuclideanGeometry RealInnerProductSpace

/-! ### 1. Planar Triangle Geometry and Barycentric Coordinates -/

namespace PlanarTriangle

/-- Indexed vertex lookup `Fin 3 → EuclideanSpace ℝ (Fin 2)` for a `PlanarTriangle`. -/
def vertex (T : PlanarTriangle) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) := ![T.v0, T.v1, T.v2] i

/-- Definitional expansion of `PlanarTriangle.vertex`. -/
theorem vertex_def (T : PlanarTriangle) (i : Fin 3) : T.vertex i = ![T.v0, T.v1, T.v2] i := rfl
@[simp, grind =] theorem vertex_zero (T : PlanarTriangle) : T.vertex 0 = T.v0 := rfl
@[simp, grind =] theorem vertex_one (T : PlanarTriangle) : T.vertex 1 = T.v1 := rfl
@[simp, grind =] theorem vertex_two (T : PlanarTriangle) : T.vertex 2 = T.v2 := rfl

/-- Underlying `3`-vertex `Polygon` in `EuclideanSpace ℝ (Fin 2)` of a `PlanarTriangle`. -/
def toPolygon (T : PlanarTriangle) : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨![T.v0, T.v1, T.v2]⟩

/-- Definitional expansion of `PlanarTriangle.toPolygon`. -/
theorem toPolygon_def (T : PlanarTriangle) : T.toPolygon = ⟨![T.v0, T.v1, T.v2]⟩ := rfl
@[simp, grind =] theorem toPolygon_zero (T : PlanarTriangle) : T.toPolygon 0 = T.v0 := rfl
@[simp, grind =] theorem toPolygon_one (T : PlanarTriangle) : T.toPolygon 1 = T.v1 := rfl
@[simp, grind =] theorem toPolygon_two (T : PlanarTriangle) : T.toPolygon 2 = T.v2 := rfl

/-- Centroid `(1 / 3) • (v0 + v1 + v2)` of a planar triangle. -/
noncomputable def centroid (T : PlanarTriangle) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 3 : ℝ) • (T.v0 + T.v1 + T.v2)

/-- Definitional expansion of `PlanarTriangle.centroid`. -/
theorem centroid_def (T : PlanarTriangle) :
    T.centroid = (1 / 3 : ℝ) • (T.v0 + T.v1 + T.v2) := rfl
@[simp, grind =] theorem centroid_apply (T : PlanarTriangle) (j : Fin 2) :
    T.centroid j = (T.v0 j + T.v1 j + T.v2 j) / 3 := by
  simp only [centroid_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Midpoint `(1 / 2) • (v0 + v1)` of edge `(v0, v1)`. -/
noncomputable def mid01 (T : PlanarTriangle) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (T.v0 + T.v1)
/-- Midpoint `(1 / 2) • (v1 + v2)` of edge `(v1, v2)`. -/
noncomputable def mid12 (T : PlanarTriangle) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (T.v1 + T.v2)
/-- Midpoint `(1 / 2) • (v2 + v0)` of edge `(v2, v0)`. -/
noncomputable def mid20 (T : PlanarTriangle) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (T.v2 + T.v0)

/-- Definitional expansion of `PlanarTriangle.mid01`. -/
theorem mid01_def (T : PlanarTriangle) : T.mid01 = (1 / 2 : ℝ) • (T.v0 + T.v1) := rfl
/-- Definitional expansion of `PlanarTriangle.mid12`. -/
theorem mid12_def (T : PlanarTriangle) : T.mid12 = (1 / 2 : ℝ) • (T.v1 + T.v2) := rfl
/-- Definitional expansion of `PlanarTriangle.mid20`. -/
theorem mid20_def (T : PlanarTriangle) : T.mid20 = (1 / 2 : ℝ) • (T.v2 + T.v0) := rfl

@[simp, grind =] theorem mid01_apply (T : PlanarTriangle) (j : Fin 2) :
    T.mid01 j = (T.v0 j + T.v1 j) / 2 := by
  simp only [mid01_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
@[simp, grind =] theorem mid12_apply (T : PlanarTriangle) (j : Fin 2) :
    T.mid12 j = (T.v1 j + T.v2 j) / 2 := by
  simp only [mid12_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
@[simp, grind =] theorem mid20_apply (T : PlanarTriangle) (j : Fin 2) :
    T.mid20 j = (T.v2 j + T.v0 j) / 2 := by
  simp only [mid20_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Oriented planar signed area of `T` via `Polygon.signedArea` and
`EuclideanGeometry.stdPlaneOrientation`. -/
noncomputable def signedArea (T : PlanarTriangle) : ℝ :=
  T.toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation

/-- Definitional expansion of `PlanarTriangle.signedArea`. -/
theorem signedArea_def (T : PlanarTriangle) :
    T.signedArea = T.toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation := rfl

/-- Explicit `2 × 2` edge-determinant formula for `PlanarTriangle.signedArea`. -/
theorem signedArea_eq_det (T : PlanarTriangle) :
    T.signedArea = 2⁻¹ * ((T.v1 0 - T.v0 0) * (T.v2 1 - T.v0 1) -
      (T.v1 1 - T.v0 1) * (T.v2 0 - T.v0 0)) := by
  rw [signedArea_def, Polygon.signedArea_three,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  simp only [toPolygon_zero, toPolygon_one, toPolygon_two, vsub_eq_sub, PiLp.sub_apply]

/-- Unsigned planar area `|T.signedArea|` of a `PlanarTriangle`. -/
noncomputable def area (T : PlanarTriangle) : ℝ := |T.signedArea|

/-- Definitional expansion of `PlanarTriangle.area`. -/
theorem area_def (T : PlanarTriangle) : T.area = |T.signedArea| := rfl
/-- Unsigned triangle area is always nonnegative. -/
theorem area_nonneg (T : PlanarTriangle) : 0 ≤ T.area := abs_nonneg _

/-- A planar triangle is nondegenerate when its unsigned area is strictly positive. -/
def IsNonDegenerate (T : PlanarTriangle) : Prop := 0 < T.area

/-- Definitional expansion of `PlanarTriangle.IsNonDegenerate`. -/
theorem isNonDegenerate_def (T : PlanarTriangle) : T.IsNonDegenerate ↔ 0 < T.area := Iff.rfl
@[simp, grind =] theorem isNonDegenerate_iff_signedArea_ne_zero (T : PlanarTriangle) :
    T.IsNonDegenerate ↔ T.signedArea ≠ 0 := by rw [isNonDegenerate_def, area_def, abs_pos]

/-- `T.IsNonDegenerate` holds iff `T.toPolygon` has affinely independent vertices. -/
theorem isNonDegenerate_iff_hasNondegenerateVertices (T : PlanarTriangle) :
    T.IsNonDegenerate ↔ T.toPolygon.HasNondegenerateVertices ℝ := by
  rw [isNonDegenerate_iff_signedArea_ne_zero, signedArea_def,
    Polygon.signedArea_three_ne_zero_iff_hasNondegenerateVertices]

/-- If `T` is nondegenerate, its vertices `v0` and `v1` are distinct. -/
theorem v1_ne_v0_of_isNonDegenerate {T : PlanarTriangle} (hT : T.IsNonDegenerate) :
    T.v1 ≠ T.v0 := fun heq ↦ by
  have hdet := T.signedArea_eq_det
  rw [heq, sub_self, sub_self, zero_mul, zero_mul, sub_self, mul_zero] at hdet
  exact (T.isNonDegenerate_iff_signedArea_ne_zero.mp hT) hdet

/-- Compatibility of `PlanarTriangle.area` with `Affine.Simplex.volume`. -/
theorem volume_toTriangle_eq_area (T : PlanarTriangle)
    (h : T.toPolygon.HasNondegenerateVertices ℝ) :
    (T.toPolygon.toTriangle ℝ h).volume = T.area := by
  rw [Polygon.volume_toTriangle_eq_abs_signedArea EuclideanGeometry.stdPlaneOrientation,
    ← signedArea_def, ← area_def]

/-- Barycentric affine parametrization `(1 - s - t) • v0 + s • v1 + t • v2` on `T`. -/
noncomputable def baryMap (T : PlanarTriangle) (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - s - t) • T.v0 + s • T.v1 + t • T.v2

/-- Definitional expansion of `PlanarTriangle.baryMap`. -/
theorem baryMap_def (T : PlanarTriangle) (s t : ℝ) :
    T.baryMap s t = (1 - s - t) • T.v0 + s • T.v1 + t • T.v2 := rfl
@[simp, grind =] theorem baryMap_apply (T : PlanarTriangle) (s t : ℝ) (j : Fin 2) :
    T.baryMap s t j = (1 - s - t) * T.v0 j + s * T.v1 j + t * T.v2 j := by simp [baryMap_def]
@[simp, grind =] theorem baryMap_zero_zero (T : PlanarTriangle) : T.baryMap 0 0 = T.v0 := by
  ext j; simp
@[simp, grind =] theorem baryMap_one_zero (T : PlanarTriangle) : T.baryMap 1 0 = T.v1 := by
  ext j; simp
@[simp, grind =] theorem baryMap_zero_one (T : PlanarTriangle) : T.baryMap 0 1 = T.v2 := by
  ext j; simp

/-- Barycentric coordinates `(1 / 3, 1 / 3)` map to the triangle centroid. -/
theorem baryMap_one_third (T : PlanarTriangle) : T.baryMap (1 / 3) (1 / 3) = T.centroid := by
  ext j; simp only [baryMap_apply, centroid_apply]; ring

/-- Barycentric coordinates `(1 / 2, 0)`, `(1 / 2, 1 / 2)`, `(0, 1 / 2)` give the edge midpoints. -/
theorem baryMap_edge_midpoints (T : PlanarTriangle) :
    T.baryMap (1 / 2) 0 = T.mid01 ∧ T.baryMap (1 / 2) (1 / 2) = T.mid12 ∧
      T.baryMap 0 (1 / 2) = T.mid20 := by
  refine ⟨?_, ?_, ?_⟩ <;> {
    ext j; simp only [baryMap_apply, mid01_apply, mid12_apply, mid20_apply]; ring }

/-- Every reference point `(s, t)` with `0 ≤ s`, `0 ≤ t`, and `s + t ≤ 1` maps into
`convexHull ℝ {T.v0, T.v1, T.v2}`. -/
theorem baryMap_mem_convexHull {T : PlanarTriangle} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    T.baryMap s t ∈ convexHull ℝ ({T.v0, T.v1, T.v2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {T.v0, T.v1, T.v2}
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hv0 : T.v0 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have hv1 : T.v1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have hv2 : T.v2 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  by_cases hsum : s + t = 0
  · simpa [show s = 0 by linarith, show t = 0 by linarith] using hv0
  · have hpos : 0 < s + t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hsum)
    have hp := hconv hv1 hv2 (a := s / (s + t)) (b := t / (s + t))
      (div_nonneg hs hpos.le) (div_nonneg ht hpos.le) (by field_simp)
    have hq := hconv hv0 hp (a := 1 - s - t) (b := s + t) (by linarith) hpos.le (by ring)
    have heq : (1 - s - t) • T.v0 +
        (s + t) • ((s / (s + t)) • T.v1 + (t / (s + t)) • T.v2) = T.baryMap s t := by
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, baryMap_apply]
      field_simp; ring
    rwa [← heq]

/-- The centroid of any planar triangle lies in the convex hull of its vertices. -/
theorem centroid_mem_convexHull (T : PlanarTriangle) :
    T.centroid ∈ convexHull ℝ ({T.v0, T.v1, T.v2} : Set (EuclideanSpace ℝ (Fin 2))) :=
  T.baryMap_one_third ▸ T.baryMap_mem_convexHull (by norm_num) (by norm_num) (by norm_num)

/-! ### 2. Median-Dual Corner Quadrilaterals and Equal-Thirds Area Theorem -/

/-- Corner `0` median-dual quadrilateral `(v0, mid01, centroid, mid20)`. -/
noncomputable def medianDualQuad0 (T : PlanarTriangle) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![T.v0, T.mid01, T.centroid, T.mid20]⟩
/-- Corner `1` median-dual quadrilateral `(v1, mid12, centroid, mid01)`. -/
noncomputable def medianDualQuad1 (T : PlanarTriangle) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![T.v1, T.mid12, T.centroid, T.mid01]⟩
/-- Corner `2` median-dual quadrilateral `(v2, mid20, centroid, mid12)`. -/
noncomputable def medianDualQuad2 (T : PlanarTriangle) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![T.v2, T.mid20, T.centroid, T.mid12]⟩

/-- Definitional expansion of `PlanarTriangle.medianDualQuad0`. -/
theorem medianDualQuad0_def (T : PlanarTriangle) :
    T.medianDualQuad0 = ⟨![T.v0, T.mid01, T.centroid, T.mid20]⟩ := rfl
/-- Definitional expansion of `PlanarTriangle.medianDualQuad1`. -/
theorem medianDualQuad1_def (T : PlanarTriangle) :
    T.medianDualQuad1 = ⟨![T.v1, T.mid12, T.centroid, T.mid01]⟩ := rfl
/-- Definitional expansion of `PlanarTriangle.medianDualQuad2`. -/
theorem medianDualQuad2_def (T : PlanarTriangle) :
    T.medianDualQuad2 = ⟨![T.v2, T.mid20, T.centroid, T.mid12]⟩ := rfl

/-- **Median-dual equal-thirds signed area (corner `0`)**: `medianDualQuad0` has signed area
`(1 / 3) * T.signedArea`. -/
theorem signedArea_medianDualQuad0 (T : PlanarTriangle) :
    T.medianDualQuad0.signedArea EuclideanGeometry.stdPlaneOrientation =
      (1 / 3 : ℝ) * T.signedArea := by
  have h : T.medianDualQuad0 0 = T.v0 ∧ T.medianDualQuad0 1 = T.mid01 ∧
      T.medianDualQuad0 2 = T.centroid ∧ T.medianDualQuad0 3 = T.mid20 := ⟨rfl, rfl, rfl, rfl⟩
  rw [Polygon.signedArea_four_eq_diag, T.signedArea_eq_det,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, h.1, h.2.1, h.2.2.1, h.2.2.2]
  simp only [vsub_eq_sub, PiLp.sub_apply, centroid_apply, mid20_apply, mid01_apply]; ring

/-- **Median-dual equal-thirds signed area (corner `1`)**: `medianDualQuad1` has signed area
`(1 / 3) * T.signedArea`. -/
theorem signedArea_medianDualQuad1 (T : PlanarTriangle) :
    T.medianDualQuad1.signedArea EuclideanGeometry.stdPlaneOrientation =
      (1 / 3 : ℝ) * T.signedArea := by
  have h : T.medianDualQuad1 0 = T.v1 ∧ T.medianDualQuad1 1 = T.mid12 ∧
      T.medianDualQuad1 2 = T.centroid ∧ T.medianDualQuad1 3 = T.mid01 := ⟨rfl, rfl, rfl, rfl⟩
  rw [Polygon.signedArea_four_eq_diag, T.signedArea_eq_det,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, h.1, h.2.1, h.2.2.1, h.2.2.2]
  simp only [vsub_eq_sub, PiLp.sub_apply, centroid_apply, mid01_apply, mid12_apply]; ring

/-- **Median-dual equal-thirds signed area (corner `2`)**: `medianDualQuad2` has signed area
`(1 / 3) * T.signedArea`. -/
theorem signedArea_medianDualQuad2 (T : PlanarTriangle) :
    T.medianDualQuad2.signedArea EuclideanGeometry.stdPlaneOrientation =
      (1 / 3 : ℝ) * T.signedArea := by
  have h : T.medianDualQuad2 0 = T.v2 ∧ T.medianDualQuad2 1 = T.mid20 ∧
      T.medianDualQuad2 2 = T.centroid ∧ T.medianDualQuad2 3 = T.mid12 := ⟨rfl, rfl, rfl, rfl⟩
  rw [Polygon.signedArea_four_eq_diag, T.signedArea_eq_det,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, h.1, h.2.1, h.2.2.1, h.2.2.2]
  simp only [vsub_eq_sub, PiLp.sub_apply, centroid_apply, mid12_apply, mid20_apply]; ring

/-- The three median-dual corner quadrilaterals sum in oriented signed area to `T.signedArea`. -/
theorem sum_signedArea_medianDualQuads (T : PlanarTriangle) :
    T.medianDualQuad0.signedArea EuclideanGeometry.stdPlaneOrientation +
      T.medianDualQuad1.signedArea EuclideanGeometry.stdPlaneOrientation +
      T.medianDualQuad2.signedArea EuclideanGeometry.stdPlaneOrientation = T.signedArea := by
  rw [T.signedArea_medianDualQuad0, T.signedArea_medianDualQuad1, T.signedArea_medianDualQuad2]
  ring

/-- **Median-dual equal-thirds unsigned area (corner `0`)**: unsigned area `(1 / 3) * T.area`. -/
theorem abs_signedArea_medianDualQuad0 (T : PlanarTriangle) :
    |T.medianDualQuad0.signedArea EuclideanGeometry.stdPlaneOrientation| =
      (1 / 3 : ℝ) * T.area := by
  rw [T.signedArea_medianDualQuad0, abs_mul, abs_of_nonneg (by norm_num), T.area_def]

/-- **Median-dual equal-thirds unsigned area (corner `1`)**: unsigned area `(1 / 3) * T.area`. -/
theorem abs_signedArea_medianDualQuad1 (T : PlanarTriangle) :
    |T.medianDualQuad1.signedArea EuclideanGeometry.stdPlaneOrientation| =
      (1 / 3 : ℝ) * T.area := by
  rw [T.signedArea_medianDualQuad1, abs_mul, abs_of_nonneg (by norm_num), T.area_def]

/-- **Median-dual equal-thirds unsigned area (corner `2`)**: unsigned area `(1 / 3) * T.area`. -/
theorem abs_signedArea_medianDualQuad2 (T : PlanarTriangle) :
    |T.medianDualQuad2.signedArea EuclideanGeometry.stdPlaneOrientation| =
      (1 / 3 : ℝ) * T.area := by
  rw [T.signedArea_medianDualQuad2, abs_mul, abs_of_nonneg (by norm_num), T.area_def]

/-- The unsigned areas of the three median-dual corner quadrilaterals sum exactly to `T.area`. -/
theorem sum_abs_signedArea_medianDualQuads (T : PlanarTriangle) :
    |T.medianDualQuad0.signedArea EuclideanGeometry.stdPlaneOrientation| +
      |T.medianDualQuad1.signedArea EuclideanGeometry.stdPlaneOrientation| +
      |T.medianDualQuad2.signedArea EuclideanGeometry.stdPlaneOrientation| = T.area := by
  rw [T.abs_signedArea_medianDualQuad0, T.abs_signedArea_medianDualQuad1,
    T.abs_signedArea_medianDualQuad2]; ring

end PlanarTriangle

/-! ### 3. Mesh-Wide Weighted Quadrature and Delaunay Control Areas -/

section WeightedQuad
variable {ι : Type*} [Fintype ι]

/-- Weighted sample-point quadrature `∑ k, F (pts k) * areas k`. -/
def weightedSampleQuad (pts : ι → EuclideanSpace ℝ (Fin 2)) (areas : ι → ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ := ∑ k, F (pts k) * areas k

/-- Definitional expansion of `weightedSampleQuad`. -/
theorem weightedSampleQuad_def (pts : ι → EuclideanSpace ℝ (Fin 2)) (areas : ι → ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedSampleQuad pts areas F = ∑ k, F (pts k) * areas k := rfl
@[simp, grind =] theorem weightedSampleQuad_zero (pts : ι → EuclideanSpace ℝ (Fin 2))
    (areas : ι → ℝ) : weightedSampleQuad pts areas 0 = 0 := by simp [weightedSampleQuad_def]
@[simp] theorem weightedSampleQuad_const (pts : ι → EuclideanSpace ℝ (Fin 2)) (areas : ι → ℝ)
    (c : ℝ) : weightedSampleQuad pts areas (fun _ ↦ c) = c * ∑ k, areas k := by
  simp [weightedSampleQuad_def, Finset.mul_sum]
@[simp] theorem weightedSampleQuad_add (pts : ι → EuclideanSpace ℝ (Fin 2)) (areas : ι → ℝ)
    (F G : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedSampleQuad pts areas (fun x ↦ F x + G x) =
      weightedSampleQuad pts areas F + weightedSampleQuad pts areas G := by
  simp [weightedSampleQuad_def, add_mul, Finset.sum_add_distrib]
@[simp] theorem weightedSampleQuad_smul (pts : ι → EuclideanSpace ℝ (Fin 2)) (areas : ι → ℝ)
    (c : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedSampleQuad pts areas (fun x ↦ c * F x) = c * weightedSampleQuad pts areas F := by
  simp only [weightedSampleQuad_def, Finset.mul_sum, mul_assoc]

/-- Monotonicity of `weightedSampleQuad` under nonnegative control areas. -/
theorem weightedSampleQuad_mono {pts : ι → EuclideanSpace ℝ (Fin 2)} {areas : ι → ℝ}
    {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hareas : ∀ k, 0 ≤ areas k) (hFG : ∀ k, F (pts k) ≤ G (pts k)) :
    weightedSampleQuad pts areas F ≤ weightedSampleQuad pts areas G :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hFG k) (hareas k)

end WeightedQuad

section CentroidQuad
variable {κ : Type*} [Fintype κ]

/-- Triangular centroid quadrature rule evaluating `F` at each triangle centroid weighted by its
triangle area. -/
noncomputable def centroidMeshQuad (mesh : κ → PlanarTriangle)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  weightedSampleQuad (fun k ↦ (mesh k).centroid) (fun k ↦ (mesh k).area) F

/-- Definitional expansion of `centroidMeshQuad`. -/
theorem centroidMeshQuad_def (mesh : κ → PlanarTriangle) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    centroidMeshQuad mesh F =
      weightedSampleQuad (fun k ↦ (mesh k).centroid) (fun k ↦ (mesh k).area) F := rfl
/-- Explicit elementwise sum expansion of `centroidMeshQuad`. -/
theorem centroidMeshQuad_eq_sum (mesh : κ → PlanarTriangle) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    centroidMeshQuad mesh F = ∑ k, F (mesh k).centroid * (mesh k).area := rfl
@[simp] theorem centroidMeshQuad_const (mesh : κ → PlanarTriangle) (c : ℝ) :
    centroidMeshQuad mesh (fun _ ↦ c) = c * ∑ k, (mesh k).area := weightedSampleQuad_const _ _ c

end CentroidQuad

section DelaunayControl
variable {κ ν : Type*} [Fintype κ]

/-- Delaunay vertex control area assigned to training node `p : ν` by accumulating
`(mesh k).area / 3` over incident corners `(k, i)`. -/
noncomputable def delaunayControlArea (mesh : κ → PlanarTriangle) (verts : κ → Fin 3 → ν)
    (p : ν) : ℝ :=
  ∑ k : κ, ∑ i : Fin 3, ({verts k i} : Set ν).indicator (fun _ ↦ (mesh k).area / 3) p

/-- Definitional expansion of `delaunayControlArea`. -/
theorem delaunayControlArea_def (mesh : κ → PlanarTriangle) (verts : κ → Fin 3 → ν) (p : ν) :
    delaunayControlArea mesh verts p =
      ∑ k : κ, ∑ i : Fin 3, ({verts k i} : Set ν).indicator (fun _ ↦ (mesh k).area / 3) p := rfl

/-- Every Delaunay vertex control area is nonnegative. -/
theorem delaunayControlArea_nonneg (mesh : κ → PlanarTriangle) (verts : κ → Fin 3 → ν) (p : ν) :
    0 ≤ delaunayControlArea mesh verts p :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ div_nonneg (mesh k).area_nonneg (by norm_num)) p

end DelaunayControl

section DelaunayQuad
variable {κ ν : Type*} [Fintype κ] [Fintype ν]

private lemma sum_univ_singleton_indicator (q : ν) (g : ν → ℝ) :
    ∑ p : ν, ({q} : Set ν).indicator g p = g q := by
  classical
  have h : ∀ p : ν, ({q} : Set ν).indicator g p = if p = q then g p else 0 := fun p ↦ by
    by_cases hp : p = q <;> simp [hp]
  simp [h]

/-- **Total Delaunay control-area conservation**: summing `delaunayControlArea` across all vertices
recovers the exact total mesh area `∑ k, (mesh k).area`. -/
theorem sum_delaunayControlArea (mesh : κ → PlanarTriangle) (verts : κ → Fin 3 → ν) :
    ∑ p : ν, delaunayControlArea mesh verts p = ∑ k : κ, (mesh k).area := by
  simp_rw [delaunayControlArea_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [sum_univ_singleton_indicator, Fin.sum_univ_three]; ring

/-- Delaunay vertex-based mesh quadrature evaluating `F` at `nodePos p` weighted by
`delaunayControlArea mesh verts p`. -/
noncomputable def delaunayMeshQuad (mesh : κ → PlanarTriangle) (verts : κ → Fin 3 → ν)
    (nodePos : ν → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  weightedSampleQuad nodePos (delaunayControlArea mesh verts) F

/-- Definitional expansion of `delaunayMeshQuad`. -/
theorem delaunayMeshQuad_def (mesh : κ → PlanarTriangle) (verts : κ → Fin 3 → ν)
    (nodePos : ν → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    delaunayMeshQuad mesh verts nodePos F =
      weightedSampleQuad nodePos (delaunayControlArea mesh verts) F := rfl

@[simp] theorem delaunayMeshQuad_const (mesh : κ → PlanarTriangle) (verts : κ → Fin 3 → ν)
    (nodePos : ν → EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    delaunayMeshQuad mesh verts nodePos (fun _ ↦ c) = c * ∑ k : κ, (mesh k).area := by
  rw [delaunayMeshQuad_def, weightedSampleQuad_const, sum_delaunayControlArea]

/-- **Element-vertex average rearrangement**: when `nodePos (verts k i) = (mesh k).vertex i` for
every element `k` and corner `i`, `delaunayMeshQuad` rearranges into the sum of elementwise
three-vertex averages `((mesh k).area / 3) * (F v0 + F v1 + F v2)`. -/
theorem delaunayMeshQuad_eq_sum_vertex_avg (mesh : κ → PlanarTriangle) (verts : κ → Fin 3 → ν)
    (nodePos : ν → EuclideanSpace ℝ (Fin 2))
    (hmesh : ∀ k i, nodePos (verts k i) = (mesh k).vertex i)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    delaunayMeshQuad mesh verts nodePos F =
      ∑ k : κ, ((mesh k).area / 3) * (F (mesh k).v0 + F (mesh k).v1 + F (mesh k).v2) := by
  rw [delaunayMeshQuad_def, weightedSampleQuad_def]
  simp_rw [delaunayControlArea_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hcorner : ∀ i : Fin 3,
      (∑ p : ν, F (nodePos p) * ({verts k i} : Set ν).indicator (fun _ ↦ (mesh k).area / 3) p) =
        F ((mesh k).vertex i) * ((mesh k).area / 3) := fun i ↦ by
    have hmul : ∀ p : ν,
        F (nodePos p) * ({verts k i} : Set ν).indicator (fun _ ↦ (mesh k).area / 3) p =
          ({verts k i} : Set ν).indicator (fun q ↦ F (nodePos q) * ((mesh k).area / 3)) p :=
      fun p ↦ by by_cases hp : p = verts k i <;> simp [hp]
    simp_rw [hmul, sum_univ_singleton_indicator, hmesh k i]
  simp_rw [hcorner, Fin.sum_univ_three, PlanarTriangle.vertex_zero, PlanarTriangle.vertex_one,
    PlanarTriangle.vertex_two]; ring

end DelaunayQuad

/-! ### 4. Reference-Pullback Integral, Affine Exactness, Quadratic Error Ratio, and Interfaces -/

section QuadratureAccuracy

/-- Planar integral of `F` over `T : PlanarTriangle`, defined via affine pullback to the reference
triangle `{(s, t) | 0 ≤ s, 0 ≤ t, s + t ≤ 1}` with Jacobian `2 * T.area`. -/
noncomputable def triangleRefIntegral (T : PlanarTriangle)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  2 * T.area * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), F (T.baryMap s t)

/-- Definitional expansion of `triangleRefIntegral`. -/
theorem triangleRefIntegral_def (T : PlanarTriangle) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    triangleRefIntegral T F =
      2 * T.area * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), F (T.baryMap s t) := rfl

private lemma integral_cubic_on_interval (a b c₀ c₁ c₂ c₃ : ℝ) :
    (∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 +
        c₂ * (b ^ 3 - a ^ 3) / 3 + c₃ * (b ^ 4 - a ^ 4) / 4 := by
  have hi : ∀ p : ℝ → ℝ, Continuous p → IntervalIntegrable p volume a b :=
    fun _ hp ↦ hp.intervalIntegrable a b
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow, smul_eq_mul]; ring

private lemma ref_simplex_integral_poly (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s),
      (c₀ + c₁ * s + c₂ * t + c₃ * s ^ 2 + c₄ * t ^ 2 + c₅ * (s * t))) =
      c₀ / 2 + c₁ / 6 + c₂ / 6 + c₃ / 12 + c₄ / 12 + c₅ / 24 := by
  have dinner : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..(1 - s),
        (c₀ + c₁ * s + c₂ * t + c₃ * s ^ 2 + c₄ * t ^ 2 + c₅ * (s * t))) =
        (c₀ + c₂ / 2 + c₄ / 3) + (-c₀ + c₁ - c₂ + c₅ / 2 - c₄) * s +
          (-c₁ + c₂ / 2 + c₃ - c₅ + c₄) * s ^ 2 + (-c₃ + c₅ / 2 - c₄ / 3) * s ^ 3 := fun s ↦ by
    have hrew : (fun t : ℝ ↦ c₀ + c₁ * s + c₂ * t + c₃ * s ^ 2 + c₄ * t ^ 2 + c₅ * (s * t)) =
        fun t : ℝ ↦ (c₀ + c₁ * s + c₃ * s ^ 2) + (c₂ + c₅ * s) * t + c₄ * t ^ 2 + 0 * t ^ 3 := by
      ext t; ring
    rw [hrew, integral_cubic_on_interval]; ring
  simp_rw [dinner, integral_cubic_on_interval]; ring

@[simp] theorem triangleRefIntegral_const (T : PlanarTriangle) (c : ℝ) :
    triangleRefIntegral T (fun _ ↦ c) = c * T.area := by
  rw [triangleRefIntegral_def]
  have h := ref_simplex_integral_poly c 0 0 0 0 0
  simp only [zero_mul, add_zero, zero_div] at h; rw [h]; ring

/-- General quadratic polynomial `c + a x₀ + b x₁ + α x₀² + β x₀ x₁ + γ x₁²` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarQuadratic (c a b α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c + a * x 0 + b * x 1 + α * x 0 ^ 2 + β * (x 0 * x 1) + γ * x 1 ^ 2

/-- Definitional expansion of `planarQuadratic`. -/
theorem planarQuadratic_def (c a b α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadratic c a b α β γ x =
      c + a * x 0 + b * x 1 + α * x 0 ^ 2 + β * (x 0 * x 1) + γ * x 1 ^ 2 := rfl

private lemma triangleRefIntegral_planarQuadratic_closed (T : PlanarTriangle)
    (c a b α β γ : ℝ) :
    triangleRefIntegral T (planarQuadratic c a b α β γ) =
      (T.area / 12) * (4 * (planarQuadratic c a b α β γ T.v0 +
        planarQuadratic c a b α β γ T.v1 + planarQuadratic c a b α β γ T.v2) -
        (2 * (α * (T.v1 0 - T.v0 0) ^ 2 + β * ((T.v1 0 - T.v0 0) * (T.v1 1 - T.v0 1)) +
              γ * (T.v1 1 - T.v0 1) ^ 2) +
         2 * (α * (T.v2 0 - T.v0 0) ^ 2 + β * ((T.v2 0 - T.v0 0) * (T.v2 1 - T.v0 1)) +
              γ * (T.v2 1 - T.v0 1) ^ 2) -
         (2 * α * (T.v1 0 - T.v0 0) * (T.v2 0 - T.v0 0) +
          β * ((T.v1 0 - T.v0 0) * (T.v2 1 - T.v0 1) + (T.v1 1 - T.v0 1) * (T.v2 0 - T.v0 0)) +
          2 * γ * (T.v1 1 - T.v0 1) * (T.v2 1 - T.v0 1)))) := by
  let u0 := T.v1 0 - T.v0 0; let u1 := T.v1 1 - T.v0 1
  let w0 := T.v2 0 - T.v0 0; let w1 := T.v2 1 - T.v0 1
  let c₀ := planarQuadratic c a b α β γ T.v0
  let c₁ := a * u0 + b * u1 + 2 * α * T.v0 0 * u0 +
    β * (T.v0 0 * u1 + T.v0 1 * u0) + 2 * γ * T.v0 1 * u1
  let c₂ := a * w0 + b * w1 + 2 * α * T.v0 0 * w0 +
    β * (T.v0 0 * w1 + T.v0 1 * w0) + 2 * γ * T.v0 1 * w1
  let c₃ := α * u0 ^ 2 + β * (u0 * u1) + γ * u1 ^ 2
  let c₄ := α * w0 ^ 2 + β * (w0 * w1) + γ * w1 ^ 2
  let c₅ := 2 * α * u0 * w0 + β * (u0 * w1 + u1 * w0) + 2 * γ * u1 * w1
  have hexpand : ∀ s t : ℝ, planarQuadratic c a b α β γ (T.baryMap s t) =
      c₀ + c₁ * s + c₂ * t + c₃ * s ^ 2 + c₄ * t ^ 2 + c₅ * (s * t) := fun s t ↦ by
    simp only [planarQuadratic_def, PlanarTriangle.baryMap_apply, c₀, c₁, c₂, c₃, c₄, c₅,
      u0, u1, w0, w1]; ring
  rw [triangleRefIntegral_def]; simp_rw [hexpand]; rw [ref_simplex_integral_poly]
  dsimp only [c₀, c₁, c₂, c₃, c₄, c₅, u0, u1, w0, w1]; simp only [planarQuadratic_def]; ring

/-- **Centroid affine exactness (coordinate form)**: for every planar affine function
`F x = c + a * x 0 + b * x 1`, `triangleRefIntegral T F = F T.centroid * T.area`. -/
theorem triangleRefIntegral_coord_affine_eq_centroid (T : PlanarTriangle) (c a b : ℝ) :
    triangleRefIntegral T (fun x ↦ c + a * x 0 + b * x 1) =
      (c + a * T.centroid 0 + b * T.centroid 1) * T.area := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ c + a * x 0 + b * x 1) =
      planarQuadratic c a b 0 0 0 := by ext x; simp [planarQuadratic_def]
  rw [heq, triangleRefIntegral_planarQuadratic_closed T c a b 0 0 0]
  simp only [planarQuadratic_def, PlanarTriangle.centroid_apply]; ring

/-- **Vertex-average affine exactness (coordinate form)**: for every planar affine function
`F x = c + a * x 0 + b * x 1`, `triangleRefIntegral T F = (T.area / 3) * (F v0 + F v1 + F v2)`. -/
theorem triangleRefIntegral_coord_affine_eq_vertex_avg (T : PlanarTriangle) (c a b : ℝ) :
    triangleRefIntegral T (fun x ↦ c + a * x 0 + b * x 1) =
      (T.area / 3) * ((c + a * T.v0 0 + b * T.v0 1) +
        (c + a * T.v1 0 + b * T.v1 1) + (c + a * T.v2 0 + b * T.v2 1)) := by
  rw [triangleRefIntegral_coord_affine_eq_centroid T c a b]
  simp only [PlanarTriangle.centroid_apply]; ring

/-- **Centroid affine exactness (inner-product form)**: for every `c : ℝ` and gradient `g`,
`triangleRefIntegral T (fun x ↦ c + ⟪g, x⟫) = (c + ⟪g, T.centroid⟫) * T.area`. -/
theorem triangleRefIntegral_inner_affine_eq_centroid (T : PlanarTriangle) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    triangleRefIntegral T (fun x ↦ c + ⟪g, x⟫) = (c + ⟪g, T.centroid⟫) * T.area := by
  have dinner : ∀ x : EuclideanSpace ℝ (Fin 2), c + ⟪g, x⟫ = c + g 0 * x 0 + g 1 * x 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring
  simp_rw [dinner]; exact triangleRefIntegral_coord_affine_eq_centroid T c (g 0) (g 1)

/-- **Vertex-average affine exactness (inner-product form)**: for every `c : ℝ` and gradient `g`,
`triangleRefIntegral T (fun x ↦ c + ⟪g, x⟫) = (T.area / 3) * (F v0 + F v1 + F v2)`. -/
theorem triangleRefIntegral_inner_affine_eq_vertex_avg (T : PlanarTriangle) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    triangleRefIntegral T (fun x ↦ c + ⟪g, x⟫) =
      (T.area / 3) * ((c + ⟪g, T.v0⟫) + (c + ⟪g, T.v1⟫) + (c + ⟪g, T.v2⟫)) := by
  have dinner : ∀ x : EuclideanSpace ℝ (Fin 2), c + ⟪g, x⟫ = c + g 0 * x 0 + g 1 * x 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring
  simp_rw [dinner]; exact triangleRefIntegral_coord_affine_eq_vertex_avg T c (g 0) (g 1)

/-- **Signed `-1 / 3` quadratic quadrature error identity**: on every planar quadratic integrand,
centroid quadrature error equals `-(1 / 3)` times vertex-lumped Delaunay quadrature error. -/
theorem centroid_quad_error_planarQuadratic_eq_neg_one_third (T : PlanarTriangle)
    (c a b α β γ : ℝ) :
    planarQuadratic c a b α β γ T.centroid * T.area -
        triangleRefIntegral T (planarQuadratic c a b α β γ) =
      -(1 / 3 : ℝ) * ((T.area / 3) * (planarQuadratic c a b α β γ T.v0 +
        planarQuadratic c a b α β γ T.v1 + planarQuadratic c a b α β γ T.v2) -
          triangleRefIntegral T (planarQuadratic c a b α β γ)) := by
  rw [triangleRefIntegral_planarQuadratic_closed T c a b α β γ]
  simp only [planarQuadratic_def, PlanarTriangle.centroid_apply]; ring

/-- **Exact `1 / 3` quadratic error-magnitude reduction**: on every planar quadratic integrand,
centroid quadrature has `1 / 3` the error magnitude of vertex-lumped Delaunay quadrature. -/
theorem abs_centroid_quad_error_planarQuadratic_eq_one_third (T : PlanarTriangle)
    (c a b α β γ : ℝ) :
    |planarQuadratic c a b α β γ T.centroid * T.area -
        triangleRefIntegral T (planarQuadratic c a b α β γ)| =
      (1 / 3 : ℝ) * |(T.area / 3) * (planarQuadratic c a b α β γ T.v0 +
        planarQuadratic c a b α β γ T.v1 + planarQuadratic c a b α β γ T.v2) -
          triangleRefIntegral T (planarQuadratic c a b α β γ)| := by
  rw [centroid_quad_error_planarQuadratic_eq_neg_one_third T c a b α β γ, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- Isotropic quadratic energy-like integrand `x ↦ x 0 ^ 2 + x 1 ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def sqNormIntegrand (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- Definitional expansion of `sqNormIntegrand`. -/
theorem sqNormIntegrand_def (x : EuclideanSpace ℝ (Fin 2)) :
    sqNormIntegrand x = x 0 ^ 2 + x 1 ^ 2 := rfl

private lemma sqNormIntegrand_eq_planarQuadratic :
    sqNormIntegrand = planarQuadratic 0 0 0 1 0 1 := by
  ext x; simp [sqNormIntegrand_def, planarQuadratic_def]

/-- Exact edge-length-squared formula for the vertex-lumped Delaunay quadrature error on
`sqNormIntegrand`: `(T.area / 12) * (‖v1 - v0‖² + ‖v2 - v0‖² + ‖v2 - v1‖²)`. -/
theorem delaunay_vertex_error_sqNormIntegrand (T : PlanarTriangle) :
    (T.area / 3) * (sqNormIntegrand T.v0 + sqNormIntegrand T.v1 + sqNormIntegrand T.v2) -
        triangleRefIntegral T sqNormIntegrand =
      (T.area / 12) * (‖T.v1 - T.v0‖ ^ 2 + ‖T.v2 - T.v0‖ ^ 2 + ‖T.v2 - T.v1‖ ^ 2) := by
  rw [sqNormIntegrand_eq_planarQuadratic, triangleRefIntegral_planarQuadratic_closed T 0 0 0 1 0 1]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
    planarQuadratic_def]; ring

/-- **Strict quadratic error separation**: on every nondegenerate planar triangle `T`, centroid
quadrature achieves strictly smaller integration error than vertex-lumped Delaunay quadrature on
`sqNormIntegrand`. -/
theorem abs_centroid_quad_error_lt_delaunay_of_isNonDegenerate {T : PlanarTriangle}
    (hT : T.IsNonDegenerate) :
    |sqNormIntegrand T.centroid * T.area - triangleRefIntegral T sqNormIntegrand| <
      |(T.area / 3) * (sqNormIntegrand T.v0 + sqNormIntegrand T.v1 + sqNormIntegrand T.v2) -
        triangleRefIntegral T sqNormIntegrand| := by
  have harea : 0 < T.area := hT
  have he01 : 0 < ‖T.v1 - T.v0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (T.v1_ne_v0_of_isNonDegenerate hT)))
  have hsum_pos : 0 < ‖T.v1 - T.v0‖ ^ 2 + ‖T.v2 - T.v0‖ ^ 2 + ‖T.v2 - T.v1‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg he01 (sq_nonneg _)) (sq_nonneg _)
  have hdel_pos : 0 < |(T.area / 3) *
      (sqNormIntegrand T.v0 + sqNormIntegrand T.v1 + sqNormIntegrand T.v2) -
      triangleRefIntegral T sqNormIntegrand| := by
    rw [delaunay_vertex_error_sqNormIntegrand T, abs_of_pos (by positivity)]; positivity
  have hratio : |sqNormIntegrand T.centroid * T.area - triangleRefIntegral T sqNormIntegrand| =
      (1 / 3 : ℝ) * |(T.area / 3) *
        (sqNormIntegrand T.v0 + sqNormIntegrand T.v1 + sqNormIntegrand T.v2) -
        triangleRefIntegral T sqNormIntegrand| := by
    simpa [sqNormIntegrand_eq_planarQuadratic] using
      abs_centroid_quad_error_planarQuadratic_eq_one_third T 0 0 0 1 0 1
  linarith

/-- Standard unit right triangle `((0, 0), (1, 0), (0, 1))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitRightTriangle : PlanarTriangle := ⟨!₂[0, 0], !₂[1, 0], !₂[0, 1]⟩

/-- Definitional expansion of `unitRightTriangle`. -/
theorem unitRightTriangle_def : unitRightTriangle = ⟨!₂[0, 0], !₂[1, 0], !₂[0, 1]⟩ := rfl

/-- Explicit benchmark on `unitRightTriangle`: `area = 1 / 2`, exact integral `1 / 6`, centroid
error `1 / 18`, and Delaunay vertex-lumped error `1 / 6 = 3 * (1 / 18)`. -/
theorem unitRightTriangle_sqNormIntegrand_errors :
    unitRightTriangle.area = 1 / 2 ∧ unitRightTriangle.IsNonDegenerate ∧
    triangleRefIntegral unitRightTriangle sqNormIntegrand = 1 / 6 ∧
    |sqNormIntegrand unitRightTriangle.centroid * unitRightTriangle.area -
        triangleRefIntegral unitRightTriangle sqNormIntegrand| = 1 / 18 ∧
    |(unitRightTriangle.area / 3) *
        (sqNormIntegrand unitRightTriangle.v0 + sqNormIntegrand unitRightTriangle.v1 +
          sqNormIntegrand unitRightTriangle.v2) -
        triangleRefIntegral unitRightTriangle sqNormIntegrand| = 1 / 6 := by
  have harea : unitRightTriangle.area = 1 / 2 := by
    rw [PlanarTriangle.area_def, PlanarTriangle.signedArea_eq_det]
    simp only [unitRightTriangle_def, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnd : unitRightTriangle.IsNonDegenerate := by
    rw [PlanarTriangle.isNonDegenerate_def, harea]; norm_num
  have hint : triangleRefIntegral unitRightTriangle sqNormIntegrand = 1 / 6 := by
    rw [sqNormIntegrand_eq_planarQuadratic,
      triangleRefIntegral_planarQuadratic_closed unitRightTriangle 0 0 0 1 0 1, harea]
    simp only [unitRightTriangle_def, planarQuadratic_def, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  refine ⟨harea, hnd, hint, ?_, ?_⟩ <;>
    (rw [hint, harea]; simp only [unitRightTriangle_def, sqNormIntegrand_def,
      PlanarTriangle.centroid_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

/-! #### Multi-Material Interface-Straddling Error Separation on `[0, 1]^2` -/

/-- Lower-right diagonal triangle `((0, 0), (1, 0), (1, 1))` for Material 1 (`x₁ ≤ x₀`). -/
noncomputable def lowerDiagTriangle : PlanarTriangle := ⟨!₂[0, 0], !₂[1, 0], !₂[1, 1]⟩
/-- Upper-left diagonal triangle `((0, 0), (1, 1), (0, 1))` for Material 2 (`x₀ < x₁`). -/
noncomputable def upperDiagTriangle : PlanarTriangle := ⟨!₂[0, 0], !₂[1, 1], !₂[0, 1]⟩
/-- Four corner vertices `(0, 0), (1, 0), (1, 1), (0, 1)` of `[0, 1]^2`. -/
noncomputable def unitSquareNodes : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]
/-- Two-element interface-conforming triangulation of `[0, 1]^2` along `x₁ = x₀`. -/
noncomputable def diagBimaterialMesh : Fin 2 → PlanarTriangle :=
  ![lowerDiagTriangle, upperDiagTriangle]
/-- Vertex-incidence map for `diagBimaterialMesh` over `unitSquareNodes`. -/
def diagBimaterialVerts : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 2, 3]]

/-- Piecewise-constant two-material strain energy density (`ψ₁` on `x₁ ≤ x₀`, `ψ₂` on `x₀ < x₁`). -/
noncomputable def diagBimaterialDensity (ψ₁ ψ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 1 ≤ x 0 then ψ₁ else ψ₂

/-- Definitional expansion of `diagBimaterialDensity`. -/
theorem diagBimaterialDensity_def (ψ₁ ψ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagBimaterialDensity ψ₁ ψ₂ x = if x 1 ≤ x 0 then ψ₁ else ψ₂ := rfl

private lemma area_lowerDiagTriangle : lowerDiagTriangle.area = 1 / 2 := by
  rw [PlanarTriangle.area_def, PlanarTriangle.signedArea_eq_det]; simp [lowerDiagTriangle]
private lemma area_upperDiagTriangle : upperDiagTriangle.area = 1 / 2 := by
  rw [PlanarTriangle.area_def, PlanarTriangle.signedArea_eq_det]; simp [upperDiagTriangle]

private lemma triangleRefIntegral_const_on_interior {T : PlanarTriangle}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {ψ : ℝ}
    (hF : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ∀ t ∈ Set.uIoc (0 : ℝ) (1 - s), F (T.baryMap s t) = ψ) :
    triangleRefIntegral T F = T.area * ψ := by
  rw [triangleRefIntegral_def]
  have dinner : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..(1 - s), F (T.baryMap s t)) = (1 - s) * ψ := fun s hs ↦ by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (hF s hs)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall dinner)]
  have hrew : (fun s : ℝ ↦ (1 - s) * ψ) = fun s : ℝ ↦ ψ + (-ψ) * s + 0 * s ^ 2 + 0 * s ^ 3 := by
    ext s; ring
  rw [hrew, integral_cubic_on_interval]; ring

/-- Exact domain strain energy integral over `diagBimaterialMesh` equals `(ψ₁ + ψ₂) / 2`. -/
theorem sum_triangleRefIntegral_diagBimaterial (ψ₁ ψ₂ : ℝ) :
    (∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) (diagBimaterialDensity ψ₁ ψ₂)) =
      (ψ₁ + ψ₂) / 2 := by
  rw [Fin.sum_univ_two]; dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hlow := triangleRefIntegral_const_on_interior (T := lowerDiagTriangle)
    (F := diagBimaterialDensity ψ₁ ψ₂) (ψ := ψ₁) fun s hs t _ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs; rw [diagBimaterialDensity_def, ite_eq_left_iff]
      intro hnot; exfalso; apply hnot
      simp only [lowerDiagTriangle, PlanarTriangle.baryMap_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith [hs.1]
  have hupp := triangleRefIntegral_const_on_interior (T := upperDiagTriangle)
    (F := diagBimaterialDensity ψ₁ ψ₂) (ψ := ψ₂) fun s hs t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs; rw [Set.uIoc_of_le (by linarith [hs.2])] at ht
      rw [diagBimaterialDensity_def, ite_eq_right_iff]; intro hle; exfalso
      simp only [upperDiagTriangle, PlanarTriangle.baryMap_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hle; linarith [ht.1]
  rw [hlow, hupp, area_lowerDiagTriangle, area_upperDiagTriangle]; ring

/-- **Zero interface error of centroid triangular quadrature**: `centroidMeshQuad` integrates the
piecewise-constant two-material density `diagBimaterialDensity ψ₁ ψ₂` with exact zero error. -/
theorem centroidMeshQuad_diagBimaterial_error (ψ₁ ψ₂ : ℝ) :
    centroidMeshQuad diagBimaterialMesh (diagBimaterialDensity ψ₁ ψ₂) -
      (∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) (diagBimaterialDensity ψ₁ ψ₂)) =
        0 := by
  rw [sum_triangleRefIntegral_diagBimaterial, centroidMeshQuad_eq_sum, Fin.sum_univ_two]
  dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [area_lowerDiagTriangle, area_upperDiagTriangle]
  have hc0 : diagBimaterialDensity ψ₁ ψ₂ lowerDiagTriangle.centroid = ψ₁ := by
    rw [diagBimaterialDensity_def, ite_eq_left_iff]; intro h; exfalso; apply h
    simp only [lowerDiagTriangle, PlanarTriangle.centroid_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hc1 : diagBimaterialDensity ψ₁ ψ₂ upperDiagTriangle.centroid = ψ₂ := by
    rw [diagBimaterialDensity_def, ite_eq_right_iff]; intro h; exfalso
    simp only [upperDiagTriangle, PlanarTriangle.centroid_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h; linarith
  rw [hc0, hc1]; ring

/-- **Explicit nonzero interface error of Delaunay vertex quadrature**: because the diagonal
interface vertices `(0, 0)` and `(1, 1)` carry control areas straddling both materials,
`delaunayMeshQuad` incurs error `(1 / 3) * (ψ₁ - ψ₂)`, nonzero iff `ψ₁ ≠ ψ₂`. -/
theorem delaunayMeshQuad_diagBimaterial_error (ψ₁ ψ₂ : ℝ) :
    delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes
        (diagBimaterialDensity ψ₁ ψ₂) -
      (∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) (diagBimaterialDensity ψ₁ ψ₂)) =
        (1 / 3 : ℝ) * (ψ₁ - ψ₂) ∧
    (delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes
        (diagBimaterialDensity ψ₁ ψ₂) ≠
      (∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) (diagBimaterialDensity ψ₁ ψ₂)) ↔
        ψ₁ ≠ ψ₂) := by
  have hcompat : ∀ k i,
      unitSquareNodes (diagBimaterialVerts k i) = (diagBimaterialMesh k).vertex i := by
    intro k i; fin_cases k <;> fin_cases i <;> rfl
  have hval : delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes
      (diagBimaterialDensity ψ₁ ψ₂) -
      (∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) (diagBimaterialDensity ψ₁ ψ₂)) =
        (1 / 3 : ℝ) * (ψ₁ - ψ₂) := by
    rw [delaunayMeshQuad_eq_sum_vertex_avg _ _ _ hcompat, sum_triangleRefIntegral_diagBimaterial,
      Fin.sum_univ_two]
    dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [area_lowerDiagTriangle, area_upperDiagTriangle]
    have hv : diagBimaterialDensity ψ₁ ψ₂ !₂[0, 0] = ψ₁ ∧
        diagBimaterialDensity ψ₁ ψ₂ !₂[1, 0] = ψ₁ ∧
        diagBimaterialDensity ψ₁ ψ₂ !₂[1, 1] = ψ₁ ∧
        diagBimaterialDensity ψ₁ ψ₂ !₂[0, 1] = ψ₂ := by simp [diagBimaterialDensity_def]
    simp only [lowerDiagTriangle, upperDiagTriangle, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]; ring
  exact ⟨hval, by rw [← sub_ne_zero, hval]; simp [sub_eq_zero]⟩

/-- Concrete non-vacuity witness on the two-triangle partition `diagBimaterialMesh` of `[0, 1]^2`
(`lowerDiagTriangle`, `upperDiagTriangle`), proving simultaneously:
(i) non-degeneracy (`IsNonDegenerate`) of both triangles,
(ii) total area `1` under both `centroidMeshQuad` and `delaunayMeshQuad`,
(iii) exact affine integration of `fAff x = 2 + 3 * x 0 - 4 * x 1` (`= 3 / 2`), and
(iv) exact `1 / 3` quadratic error-magnitude reduction (`1 / 9 = (1 / 3) * (1 / 3)`) of
`centroidMeshQuad` over `delaunayMeshQuad` on `sqNormIntegrand`. -/
theorem meshQuadratureWitness_unitSquare :
    let fAff : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 + 3 * x 0 - 4 * x 1
    (lowerDiagTriangle.IsNonDegenerate ∧ upperDiagTriangle.IsNonDegenerate) ∧
      (centroidMeshQuad diagBimaterialMesh (fun _ ↦ 1) = 1 ∧
        delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes (fun _ ↦ 1) = 1) ∧
      (centroidMeshQuad diagBimaterialMesh fAff =
          ∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) fAff ∧
        delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes fAff =
          ∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) fAff ∧
        (∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) fAff) = 3 / 2) ∧
      (|centroidMeshQuad diagBimaterialMesh sqNormIntegrand -
          ∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) sqNormIntegrand| = 1 / 9 ∧
        |delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes sqNormIntegrand -
          ∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) sqNormIntegrand| = 1 / 3 ∧
        |centroidMeshQuad diagBimaterialMesh sqNormIntegrand -
          ∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) sqNormIntegrand| =
          (1 / 3 : ℝ) *
            |delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes
                sqNormIntegrand -
              ∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) sqNormIntegrand|) := by
  dsimp only
  let fAff : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 + 3 * x 0 - 4 * x 1
  have hnd : lowerDiagTriangle.IsNonDegenerate ∧ upperDiagTriangle.IsNonDegenerate :=
    ⟨by rw [PlanarTriangle.isNonDegenerate_def, area_lowerDiagTriangle]; norm_num,
     by rw [PlanarTriangle.isNonDegenerate_def, area_upperDiagTriangle]; norm_num⟩
  have harea_sum : (∑ k : Fin 2, (diagBimaterialMesh k).area) = 1 := by
    rw [Fin.sum_univ_two]; dsimp only [diagBimaterialMesh, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [area_lowerDiagTriangle, area_upperDiagTriangle]; norm_num
  have hcompat : ∀ k i,
      unitSquareNodes (diagBimaterialVerts k i) = (diagBimaterialMesh k).vertex i := by
    intro k i; fin_cases k <;> fin_cases i <;> rfl
  have harea_quad :
      centroidMeshQuad diagBimaterialMesh (fun _ ↦ 1) = 1 ∧
      delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes (fun _ ↦ 1) = 1 := by
    rw [centroidMeshQuad_const, delaunayMeshQuad_const, harea_sum]; norm_num
  have haff_form : fAff = fun x ↦ 2 + 3 * x 0 + (-4) * x 1 := by ext x; simp [fAff]; ring
  have haff_ref : (∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) fAff) = 3 / 2 := by
    rw [haff_form, Fin.sum_univ_two]
    dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [triangleRefIntegral_coord_affine_eq_centroid,
      triangleRefIntegral_coord_affine_eq_centroid,
      area_lowerDiagTriangle, area_upperDiagTriangle]
    simp only [lowerDiagTriangle, upperDiagTriangle, PlanarTriangle.centroid_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have haff_cent : centroidMeshQuad diagBimaterialMesh fAff = 3 / 2 := by
    rw [centroidMeshQuad_eq_sum, Fin.sum_univ_two]
    dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [area_lowerDiagTriangle, area_upperDiagTriangle]
    simp only [fAff, lowerDiagTriangle, upperDiagTriangle, PlanarTriangle.centroid_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have haff_del :
      delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes fAff = 3 / 2 := by
    rw [delaunayMeshQuad_eq_sum_vertex_avg _ _ _ hcompat, Fin.sum_univ_two]
    dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [area_lowerDiagTriangle, area_upperDiagTriangle]
    simp only [fAff, lowerDiagTriangle, upperDiagTriangle, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hsq_ref :
      (∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) sqNormIntegrand) = 2 / 3 := by
    rw [sqNormIntegrand_eq_planarQuadratic, Fin.sum_univ_two]
    dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [triangleRefIntegral_planarQuadratic_closed lowerDiagTriangle 0 0 0 1 0 1,
      triangleRefIntegral_planarQuadratic_closed upperDiagTriangle 0 0 0 1 0 1,
      area_lowerDiagTriangle, area_upperDiagTriangle]
    simp only [lowerDiagTriangle, upperDiagTriangle, planarQuadratic_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hsq_cent : centroidMeshQuad diagBimaterialMesh sqNormIntegrand = 5 / 9 := by
    rw [centroidMeshQuad_eq_sum, Fin.sum_univ_two]
    dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [area_lowerDiagTriangle, area_upperDiagTriangle]
    simp only [sqNormIntegrand_def, lowerDiagTriangle, upperDiagTriangle,
      PlanarTriangle.centroid_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hsq_del :
      delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes sqNormIntegrand =
        1 := by
    rw [delaunayMeshQuad_eq_sum_vertex_avg _ _ _ hcompat, Fin.sum_univ_two]
    dsimp only [diagBimaterialMesh, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [area_lowerDiagTriangle, area_upperDiagTriangle]
    simp only [sqNormIntegrand_def, lowerDiagTriangle, upperDiagTriangle,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have herr_c : |centroidMeshQuad diagBimaterialMesh sqNormIntegrand -
      ∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) sqNormIntegrand| = 1 / 9 := by
    rw [hsq_cent, hsq_ref]; norm_num
  have herr_d : |delaunayMeshQuad diagBimaterialMesh diagBimaterialVerts unitSquareNodes
      sqNormIntegrand -
      ∑ k : Fin 2, triangleRefIntegral (diagBimaterialMesh k) sqNormIntegrand| = 1 / 3 := by
    rw [hsq_del, hsq_ref]; norm_num
  exact ⟨hnd, harea_quad, ⟨by rw [haff_cent, haff_ref], by rw [haff_del, haff_ref], haff_ref⟩,
    ⟨herr_c, herr_d, by rw [herr_c, herr_d]; norm_num⟩⟩

/-! #### 2D Regular-Grid Trapezoidal, Simpson, and Monte Carlo Quadrature Bridges -/

/-- Tensor-product 2D uniform-grid composite trapezoidal quadrature on `[a₀, b₀] × [a₁, b₁]` with
`n₀ × n₁` panels, reusing `intervalIntegral.compositeTrapezoidal`. -/
noncomputable def compositeTrapezoidal2D
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (a₀ b₀ a₁ b₁ : ℝ) (n₀ n₁ : ℕ) : ℝ :=
  intervalIntegral.compositeTrapezoidal
    (fun x ↦ intervalIntegral.compositeTrapezoidal (fun y ↦ F !₂[x, y]) a₁ b₁ n₁) a₀ b₀ n₀

/-- Definitional expansion of `compositeTrapezoidal2D`. -/
theorem compositeTrapezoidal2D_def
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (a₀ b₀ a₁ b₁ : ℝ) (n₀ n₁ : ℕ) :
    compositeTrapezoidal2D F a₀ b₀ a₁ b₁ n₀ n₁ =
      intervalIntegral.compositeTrapezoidal
        (fun x ↦ intervalIntegral.compositeTrapezoidal (fun y ↦ F !₂[x, y]) a₁ b₁ n₁)
        a₀ b₀ n₀ := rfl

/-- Constant exactness of `compositeTrapezoidal2D` for `n₀ ≠ 0` and `n₁ ≠ 0`. -/
theorem compositeTrapezoidal2D_const (c a₀ b₀ a₁ b₁ : ℝ) {n₀ n₁ : ℕ}
    (hn₀ : n₀ ≠ 0) (hn₁ : n₁ ≠ 0) :
    compositeTrapezoidal2D (fun _ ↦ c) a₀ b₀ a₁ b₁ n₀ n₁ = (b₀ - a₀) * (b₁ - a₁) * c := by
  rw [compositeTrapezoidal2D_def]
  simp_rw [intervalIntegral.compositeTrapezoidal_const c a₁ b₁ hn₁]
  rw [intervalIntegral.compositeTrapezoidal_const _ a₀ b₀ hn₀]; ring

/-- Separable product factorization of `compositeTrapezoidal2D`. -/
theorem compositeTrapezoidal2D_mul (f g : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) (n₀ n₁ : ℕ) :
    compositeTrapezoidal2D (fun x ↦ f (x 0) * g (x 1)) a₀ b₀ a₁ b₁ n₀ n₁ =
      intervalIntegral.compositeTrapezoidal f a₀ b₀ n₀ *
        intervalIntegral.compositeTrapezoidal g a₁ b₁ n₁ := by
  rw [compositeTrapezoidal2D_def]
  have h1 : (fun x : ℝ ↦ intervalIntegral.compositeTrapezoidal
      (fun y : ℝ ↦ f (!₂[x, y] 0) * g (!₂[x, y] 1)) a₁ b₁ n₁) =
      fun x : ℝ ↦ intervalIntegral.compositeTrapezoidal g a₁ b₁ n₁ * f x := by
    ext x; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      intervalIntegral.compositeTrapezoidal_smul]; ring
  rw [h1, intervalIntegral.compositeTrapezoidal_smul]; ring

/-- `n`-panel uniform composite Simpson rule on `[a, b]`, built from `Quadrature.simpsonAvg` and
`intervalIntegral.trapezoidalNode`. -/
noncomputable def compositeSimpson1D (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, intervalIntegral.trapezoidalStep a b n *
    Quadrature.simpsonAvg f
      (intervalIntegral.trapezoidalNode a b n k) (intervalIntegral.trapezoidalNode a b n (k + 1))

/-- Definitional expansion of `compositeSimpson1D`. -/
theorem compositeSimpson1D_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpson1D f a b n = ∑ k ∈ Finset.range n, intervalIntegral.trapezoidalStep a b n *
      Quadrature.simpsonAvg f (intervalIntegral.trapezoidalNode a b n k)
        (intervalIntegral.trapezoidalNode a b n (k + 1)) := rfl

@[simp, grind =] theorem compositeSimpson1D_one (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpson1D f a b 1 = (b - a) * Quadrature.simpsonAvg f a b := by
  simp [compositeSimpson1D_def, intervalIntegral.trapezoidalNode_self a b one_ne_zero]

/-- **Degree-`3` exactness of `compositeSimpson1D`**: for `n ≠ 0`, `compositeSimpson1D` integrates
every cubic polynomial exactly on `[a, b]`. -/
theorem compositeSimpson1D_cubic_poly {n : ℕ} (hn : n ≠ 0) (a b c₀ c₁ c₂ c₃ : ℝ) :
    compositeSimpson1D (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) a b n =
      ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) := by
  rw [compositeSimpson1D_def]
  have hpanel : ∀ k ∈ Finset.range n,
      intervalIntegral.trapezoidalStep a b n *
        Quadrature.simpsonAvg (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)
          (intervalIntegral.trapezoidalNode a b n k)
          (intervalIntegral.trapezoidalNode a b n (k + 1)) =
        ∫ x in intervalIntegral.trapezoidalNode a b n k..
          intervalIntegral.trapezoidalNode a b n (k + 1),
          (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) := fun k _ ↦ by
    rw [← intervalIntegral.trapezoidalNode_succ_sub a b n k, Quadrature.mul_simpsonAvg_cubic_poly]
  rw [Finset.sum_congr rfl hpanel,
    intervalIntegral.sum_integral_adjacent_intervals (fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.trapezoidalNode_zero, intervalIntegral.trapezoidalNode_self a b hn]

/-- Tensor-product 2D uniform-grid composite Simpson quadrature on `[a₀, b₀] × [a₁, b₁]` with
`n₀ × n₁` panels. -/
noncomputable def compositeSimpson2D
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (a₀ b₀ a₁ b₁ : ℝ) (n₀ n₁ : ℕ) : ℝ :=
  compositeSimpson1D (fun x ↦ compositeSimpson1D (fun y ↦ F !₂[x, y]) a₁ b₁ n₁) a₀ b₀ n₀

/-- Definitional expansion of `compositeSimpson2D`. -/
theorem compositeSimpson2D_def
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (a₀ b₀ a₁ b₁ : ℝ) (n₀ n₁ : ℕ) :
    compositeSimpson2D F a₀ b₀ a₁ b₁ n₀ n₁ =
      compositeSimpson1D (fun x ↦ compositeSimpson1D (fun y ↦ F !₂[x, y]) a₁ b₁ n₁) a₀ b₀ n₀ := rfl

/-- Quantitative precision comparison between 2D Simpson and 2D trapezoidal rules on
`sqNormIntegrand` over `[0, 1]^2`. -/
theorem compositeTrapezoidal2D_sub_compositeSimpson2D_sqNormIntegrand_unit
    {n₀ n₁ : ℕ} (hn₀ : n₀ ≠ 0) (hn₁ : n₁ ≠ 0) :
    compositeSimpson2D sqNormIntegrand 0 1 0 1 n₀ n₁ = 2 / 3 ∧
    compositeTrapezoidal2D sqNormIntegrand 0 1 0 1 n₀ n₁ -
      compositeSimpson2D sqNormIntegrand 0 1 0 1 n₀ n₁ =
        1 / (6 * (n₀ : ℝ) ^ 2) + 1 / (6 * (n₁ : ℝ) ^ 2) := by
  have hsimp : compositeSimpson2D sqNormIntegrand 0 1 0 1 n₀ n₁ = 2 / 3 := by
    rw [compositeSimpson2D_def]
    have hinner : ∀ x : ℝ, compositeSimpson1D (fun y ↦ sqNormIntegrand !₂[x, y]) 0 1 n₁ =
        (1 / 3 : ℝ) + 0 * x + 1 * x ^ 2 + 0 * x ^ 3 := fun x ↦ by
      have hfun : (fun y : ℝ ↦ sqNormIntegrand !₂[x, y]) =
          fun y : ℝ ↦ x ^ 2 + 0 * y + 1 * y ^ 2 + 0 * y ^ 3 := by ext y; simp [sqNormIntegrand_def]
      rw [hfun, compositeSimpson1D_cubic_poly hn₁ 0 1 (x ^ 2) 0 1 0, integral_cubic_on_interval]
      ring
    simp_rw [hinner, compositeSimpson1D_cubic_poly hn₀ 0 1 (1 / 3) 0 1 0,
      integral_cubic_on_interval]; ring
  have htrap : compositeTrapezoidal2D sqNormIntegrand 0 1 0 1 n₀ n₁ =
      2 / 3 + 1 / (6 * (n₀ : ℝ) ^ 2) + 1 / (6 * (n₁ : ℝ) ^ 2) := by
    rw [compositeTrapezoidal2D_def]
    have hinner : ∀ x : ℝ,
        intervalIntegral.compositeTrapezoidal (fun y ↦ sqNormIntegrand !₂[x, y]) 0 1 n₁ =
          x ^ 2 + (1 / 3 + 1 / (6 * (n₁ : ℝ) ^ 2)) := fun x ↦ by
      have hsplit : (fun y : ℝ ↦ sqNormIntegrand !₂[x, y]) =
          fun y : ℝ ↦ (fun _ : ℝ ↦ x ^ 2) y + (fun t : ℝ ↦ t ^ 2) y := by
        ext y; simp [sqNormIntegrand_def]
      rw [hsplit, intervalIntegral.compositeTrapezoidal_add,
        intervalIntegral.compositeTrapezoidal_const (x ^ 2) 0 1 hn₁,
        intervalIntegral.compositeTrapezoidal_sq_unit hn₁]; ring
    simp_rw [hinner, intervalIntegral.compositeTrapezoidal_add,
      intervalIntegral.compositeTrapezoidal_sq_unit hn₀,
      intervalIntegral.compositeTrapezoidal_const _ 0 1 hn₀]; ring
  exact ⟨hsimp, by rw [htrap, hsimp]; ring⟩

/-- Empirical Monte Carlo quadrature `volΩ * meanGridValue (F ∘ pts)` over a domain of area `volΩ`
from a finite sample `pts`. -/
noncomputable def monteCarloQuad {ι : Type*} [Fintype ι] (volΩ : ℝ)
    (pts : ι → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  volΩ * NumericalAnalysis.meanGridValue (fun i ↦ F (pts i))

/-- Definitional expansion of `monteCarloQuad`. -/
theorem monteCarloQuad_def {ι : Type*} [Fintype ι] (volΩ : ℝ)
    (pts : ι → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    monteCarloQuad volΩ pts F = volΩ * NumericalAnalysis.meanGridValue (fun i ↦ F (pts i)) := rfl

/-- Bridge identifying `monteCarloQuad` with uniform-weight `weightedSampleQuad` of weight
`volΩ / |ι|`. -/
theorem monteCarloQuad_eq_weightedSampleQuad {ι : Type*} [Fintype ι] (volΩ : ℝ)
    (pts : ι → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    monteCarloQuad volΩ pts F =
      weightedSampleQuad pts (fun _ ↦ volΩ / (Fintype.card ι : ℝ)) F := by
  rw [monteCarloQuad_def, NumericalAnalysis.meanGridValue_def, weightedSampleQuad_def,
    ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem monteCarloQuad_const {ι : Type*} [Fintype ι] [Nonempty ι] (volΩ : ℝ)
    (pts : ι → EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    monteCarloQuad volΩ pts (fun _ ↦ c) = volΩ * c := by
  rw [monteCarloQuad_def, NumericalAnalysis.meanGridValue_const]

end QuadratureAccuracy

/-! ### 5. Pointwise and Discrete Error Metrics -/

section PointwiseScalarError

/-- Scalar pointwise absolute error `|uPred - uRef|`. -/
def pointwiseAbsError (uPred uRef : ℝ) : ℝ := |uPred - uRef|

/-- Definitional expansion of `pointwiseAbsError`. -/
theorem pointwiseAbsError_def (uPred uRef : ℝ) :
    pointwiseAbsError uPred uRef = |uPred - uRef| := rfl
@[simp, grind =] theorem pointwiseAbsError_self (u : ℝ) : pointwiseAbsError u u = 0 := by
  simp [pointwiseAbsError_def]
/-- Symmetry of `pointwiseAbsError`. -/
theorem pointwiseAbsError_comm (uPred uRef : ℝ) :
    pointwiseAbsError uPred uRef = pointwiseAbsError uRef uPred := abs_sub_comm uPred uRef
/-- Nonnegativity of `pointwiseAbsError`. -/
theorem pointwiseAbsError_nonneg (uPred uRef : ℝ) : 0 ≤ pointwiseAbsError uPred uRef :=
  abs_nonneg _
@[simp, grind =] theorem pointwiseAbsError_eq_zero_iff (uPred uRef : ℝ) :
    pointwiseAbsError uPred uRef = 0 ↔ uPred = uRef := by
  rw [pointwiseAbsError_def, abs_eq_zero, sub_eq_zero]
/-- Triangle inequality for `pointwiseAbsError`. -/
theorem pointwiseAbsError_triangle (u v w : ℝ) :
    pointwiseAbsError u w ≤ pointwiseAbsError u v + pointwiseAbsError v w := abs_sub_le u v w

/-- Pointwise percentage relative error `|(uPred - uRef) / uRef| * 100`. At `uRef = 0`, real
division totalizes this expression to `0`; meaningful relative error properties guard with
`uRef ≠ 0`. -/
noncomputable def percentRelError (uPred uRef : ℝ) : ℝ := |(uPred - uRef) / uRef| * 100

/-- Definitional expansion of `percentRelError`. -/
theorem percentRelError_def (uPred uRef : ℝ) :
    percentRelError uPred uRef = |(uPred - uRef) / uRef| * 100 := rfl
/-- Nonnegativity of `percentRelError`. -/
theorem percentRelError_nonneg (uPred uRef : ℝ) : 0 ≤ percentRelError uPred uRef :=
  mul_nonneg (abs_nonneg _) (by norm_num)
@[simp, grind =] theorem percentRelError_self (u : ℝ) : percentRelError u u = 0 := by
  simp [percentRelError_def]
@[simp, grind =] theorem percentRelError_zero_right (uPred : ℝ) : percentRelError uPred 0 = 0 := by
  simp [percentRelError_def]

/-- Guarded definiteness of `percentRelError` for `uRef ≠ 0`. -/
theorem percentRelError_eq_zero_iff {uPred uRef : ℝ} (hu : uRef ≠ 0) :
    percentRelError uPred uRef = 0 ↔ uPred = uRef := by
  rw [percentRelError_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0), abs_eq_zero,
    div_eq_zero_iff, or_iff_left hu, sub_eq_zero]

/-- Scale invariance of `percentRelError` under simultaneous multiplication by any `c ≠ 0`. -/
theorem percentRelError_const_mul {c : ℝ} (hc : c ≠ 0) (uPred uRef : ℝ) :
    percentRelError (c * uPred) (c * uRef) = percentRelError uPred uRef := by
  rw [percentRelError_def, percentRelError_def, ← mul_sub, mul_div_mul_left _ _ hc]

/-- Triangle inequality for `percentRelError` relative to a fixed reference value `uRef`. -/
theorem percentRelError_triangle (uPred uMid uRef : ℝ) :
    percentRelError uPred uRef ≤ percentRelError uMid uRef + |(uPred - uMid) / uRef| * 100 := by
  rw [percentRelError_def, percentRelError_def, abs_div, abs_div, abs_div, ← add_mul, ← add_div]
  refine mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (abs_nonneg uRef)) (by norm_num)
  rw [add_comm]; exact abs_sub_le uPred uMid uRef

end PointwiseScalarError

section PointwiseVecError
variable {d : ℕ}

/-- Euclidean vector pointwise absolute error `‖uPred - uRef‖`. -/
noncomputable def pointwiseVecAbsError (uPred uRef : EuclideanSpace ℝ (Fin d)) : ℝ := ‖uPred - uRef‖

/-- Definitional expansion of `pointwiseVecAbsError`. -/
theorem pointwiseVecAbsError_def (uPred uRef : EuclideanSpace ℝ (Fin d)) :
    pointwiseVecAbsError uPred uRef = ‖uPred - uRef‖ := rfl
@[simp, grind =] theorem pointwiseVecAbsError_self (u : EuclideanSpace ℝ (Fin d)) :
    pointwiseVecAbsError u u = 0 := by simp [pointwiseVecAbsError_def]
/-- Nonnegativity of `pointwiseVecAbsError`. -/
theorem pointwiseVecAbsError_nonneg (uPred uRef : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pointwiseVecAbsError uPred uRef := norm_nonneg _
@[simp, grind =] theorem pointwiseVecAbsError_eq_zero_iff (uPred uRef : EuclideanSpace ℝ (Fin d)) :
    pointwiseVecAbsError uPred uRef = 0 ↔ uPred = uRef := by
  rw [pointwiseVecAbsError_def, norm_eq_zero, sub_eq_zero]
/-- Triangle inequality for `pointwiseVecAbsError`. -/
theorem pointwiseVecAbsError_triangle (u v w : EuclideanSpace ℝ (Fin d)) :
    pointwiseVecAbsError u w ≤ pointwiseVecAbsError u v + pointwiseVecAbsError v w := by
  simpa only [pointwiseVecAbsError_def, dist_eq_norm] using dist_triangle u v w

/-- Squared Euclidean displacement error decomposes into per-coordinate squared
`pointwiseAbsError`s. -/
theorem pointwiseVecAbsError_sq_eq_sum (uPred uRef : EuclideanSpace ℝ (Fin d)) :
    pointwiseVecAbsError uPred uRef ^ 2 =
      ∑ j : Fin d, pointwiseAbsError (uPred j) (uRef j) ^ 2 := by
  rw [pointwiseVecAbsError_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pointwiseAbsError_def, PiLp.sub_apply, sq_abs]

/-- Euclidean vector percentage relative error `(‖uPred - uRef‖ / ‖uRef‖) * 100`, guarded by
`uRef ≠ 0` against totalized division at `0`. -/
noncomputable def vecPercentRelError (uPred uRef : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (pointwiseVecAbsError uPred uRef / ‖uRef‖) * 100

/-- Definitional expansion of `vecPercentRelError`. -/
theorem vecPercentRelError_def (uPred uRef : EuclideanSpace ℝ (Fin d)) :
    vecPercentRelError uPred uRef = (pointwiseVecAbsError uPred uRef / ‖uRef‖) * 100 := rfl

/-- Guarded definiteness of `vecPercentRelError` for `uRef ≠ 0`. -/
theorem vecPercentRelError_eq_zero_iff {uPred uRef : EuclideanSpace ℝ (Fin d)} (hu : uRef ≠ 0) :
    vecPercentRelError uPred uRef = 0 ↔ uPred = uRef := by
  rw [vecPercentRelError_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hu), pointwiseVecAbsError_eq_zero_iff]

/-- Scale invariance of `vecPercentRelError` under simultaneous multiplication by `c ≠ 0`. -/
theorem vecPercentRelError_smul {c : ℝ} (hc : c ≠ 0) (uPred uRef : EuclideanSpace ℝ (Fin d)) :
    vecPercentRelError (c • uPred) (c • uRef) = vecPercentRelError uPred uRef := by
  rw [vecPercentRelError_def, vecPercentRelError_def, pointwiseVecAbsError_def,
    pointwiseVecAbsError_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Triangle inequality for `vecPercentRelError` relative to a fixed reference vector `uRef`. -/
theorem vecPercentRelError_triangle (uPred uMid uRef : EuclideanSpace ℝ (Fin d)) :
    vecPercentRelError uPred uRef ≤
      vecPercentRelError uMid uRef + (pointwiseVecAbsError uPred uMid / ‖uRef‖) * 100 := by
  rw [vecPercentRelError_def, vecPercentRelError_def, ← add_mul, ← add_div]
  refine mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (norm_nonneg uRef)) (by norm_num)
  rw [add_comm]; exact pointwiseVecAbsError_triangle uPred uMid uRef

end PointwiseVecError

section DiscreteScalarGridError
variable {ι : Type*} [Fintype ι]

/-- Bridge identifying the grid mean of `pointwiseAbsError` with `NeuralNetwork.meanAbsError`. -/
theorem mean_pointwiseAbsError_eq_meanAbsError (uPred uRef : ι → ℝ) :
    NumericalAnalysis.meanGridValue (fun i ↦ pointwiseAbsError (uPred i) (uRef i)) =
      NeuralNetwork.meanAbsError uPred uRef := by
  rw [NumericalAnalysis.meanGridValue_def, NeuralNetwork.meanAbsError_def]; rfl

/-- Bridge identifying the grid supremum of `pointwiseAbsError` with `NeuralNetwork.maxAbsError`. -/
theorem sup_pointwiseAbsError_eq_maxAbsError [Nonempty ι] (uPred uRef : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ pointwiseAbsError (uPred i) (uRef i)) =
      NeuralNetwork.maxAbsError uPred uRef := by rw [NeuralNetwork.maxAbsError_def]; rfl

/-- Exact coordinate-sum quotient identity for `NumericalAnalysis.relativeL2Error uRef uPred`:
`√(∑ i, |uPred i - uRef i|²) / √(∑ i, |uRef i|²)`. -/
theorem scalarRelativeL2Error_eq_eq23 (uPred uRef : ι → ℝ) :
    NumericalAnalysis.relativeL2Error uRef uPred =
      Real.sqrt (∑ i : ι, |uPred i - uRef i| ^ 2) / Real.sqrt (∑ i : ι, |uRef i| ^ 2) := by
  rw [NumericalAnalysis.relativeL2Error_def, NumericalAnalysis.l2GridNorm_def,
    NumericalAnalysis.l2GridNorm_def]
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Pi.sub_apply, sq_abs]; ring
  · exact Finset.sum_congr rfl fun i _ ↦ (sq_abs (uRef i)).symm

/-- Guarded definiteness of scalar `NumericalAnalysis.relativeL2Error uRef uPred` under
`∃ i, uRef i ≠ 0`. -/
theorem scalarRelativeL2Error_eq_zero_iff_of_exists_ne_zero {uPred uRef : ι → ℝ}
    (hu : ∃ i, uRef i ≠ 0) :
    NumericalAnalysis.relativeL2Error uRef uPred = 0 ↔ uPred = uRef := by
  obtain ⟨i, hi⟩ := hu
  exact NumericalAnalysis.relativeL2Error_eq_zero_iff fun h0 ↦ hi (congrFun h0 i)

/-- Two-sided MAE and MaxAE comparison bounds on scalar `NumericalAnalysis.relativeL2Error` over a
nonempty finite grid. -/
theorem scalarRelativeL2Error_le_maxAbsError_div_rmse [Nonempty ι] (uPred uRef : ι → ℝ) :
    NeuralNetwork.meanAbsError uPred uRef / NumericalAnalysis.rootMeanSquareError uRef 0 ≤
      NumericalAnalysis.relativeL2Error uRef uPred ∧
    NumericalAnalysis.relativeL2Error uRef uPred ≤
      NeuralNetwork.maxAbsError uPred uRef / NumericalAnalysis.rootMeanSquareError uRef 0 := by
  rw [NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div]
  exact ⟨div_le_div_of_nonneg_right (NeuralNetwork.meanAbsError_le_rootMeanSquareError uPred uRef)
      (NumericalAnalysis.rootMeanSquareError_nonneg uRef 0),
    div_le_div_of_nonneg_right (NeuralNetwork.rootMeanSquareError_le_maxAbsError uPred uRef)
      (NumericalAnalysis.rootMeanSquareError_nonneg uRef 0)⟩

end DiscreteScalarGridError

section DiscreteVecGridError
variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Discrete relative `L₂` norm error `√(∑ i, ‖uPred i - uRef i‖²) / √(∑ i, ‖uRef i‖²)` for
Euclidean displacement fields. -/
noncomputable def vecRelativeL2Error (uPred uRef : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ i : ι, ‖uPred i - uRef i‖ ^ 2) / Real.sqrt (∑ i : ι, ‖uRef i‖ ^ 2)

/-- Definitional expansion of `vecRelativeL2Error`. -/
theorem vecRelativeL2Error_def (uPred uRef : ι → EuclideanSpace ℝ (Fin d)) :
    vecRelativeL2Error uPred uRef =
      Real.sqrt (∑ i : ι, ‖uPred i - uRef i‖ ^ 2) / Real.sqrt (∑ i : ι, ‖uRef i‖ ^ 2) := rfl

/-- Exact bridge identifying `vecRelativeL2Error uPred uRef` with
`NumericalAnalysis.relativeL2Error` on the flattened sample-component grid `ι × Fin d`. -/
theorem vecRelativeL2Error_eq_product_relativeL2Error
    (uPred uRef : ι → EuclideanSpace ℝ (Fin d)) :
    vecRelativeL2Error uPred uRef =
      NumericalAnalysis.relativeL2Error
        (fun p : ι × Fin d ↦ uRef p.1 p.2) (fun p : ι × Fin d ↦ uPred p.1 p.2) := by
  rw [vecRelativeL2Error_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
  congr 2
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply, PiLp.sub_apply]; ring
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ EuclideanSpace.real_norm_sq_eq (uRef i)

/-- Exact bridge between `vecRelativeL2Error` and `NeuralNetwork.overallRootMeanSquareError`. -/
theorem vecRelativeL2Error_eq_overallRMSE_div [Nonempty ι] [NeZero d]
    (uPred uRef : ι → EuclideanSpace ℝ (Fin d)) :
    vecRelativeL2Error uPred uRef =
      NeuralNetwork.overallRootMeanSquareError (fun i j ↦ uPred i j) (fun i j ↦ uRef i j) /
        NeuralNetwork.overallRootMeanSquareError (fun i j ↦ uRef i j) 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  rw [vecRelativeL2Error_eq_product_relativeL2Error,
    NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div,
    NeuralNetwork.overallRootMeanSquareError_def, NeuralNetwork.overallRootMeanSquareError_def]
  rfl

/-- Nonnegativity of `vecRelativeL2Error`. -/
theorem vecRelativeL2Error_nonneg (uPred uRef : ι → EuclideanSpace ℝ (Fin d)) :
    0 ≤ vecRelativeL2Error uPred uRef := by
  rw [vecRelativeL2Error_eq_product_relativeL2Error]
  exact NumericalAnalysis.relativeL2Error_nonneg _ _

@[simp, grind =] theorem vecRelativeL2Error_self (u : ι → EuclideanSpace ℝ (Fin d)) :
    vecRelativeL2Error u u = 0 := by
  rw [vecRelativeL2Error_eq_product_relativeL2Error, NumericalAnalysis.relativeL2Error_self]
@[simp, grind =] theorem vecRelativeL2Error_zero_right (uPred : ι → EuclideanSpace ℝ (Fin d)) :
    vecRelativeL2Error uPred 0 = 0 := by simp [vecRelativeL2Error_def]

/-- Guarded definiteness of `vecRelativeL2Error` under `∃ i, uRef i ≠ 0`. -/
theorem vecRelativeL2Error_eq_zero_iff {uPred uRef : ι → EuclideanSpace ℝ (Fin d)}
    (hu : ∃ i, uRef i ≠ 0) :
    vecRelativeL2Error uPred uRef = 0 ↔ uPred = uRef := by
  have hflat : (fun p : ι × Fin d ↦ uRef p.1 p.2) ≠ 0 := by
    obtain ⟨i, hi⟩ := hu; exact fun h0 ↦ hi (by ext j; exact congrFun h0 (i, j))
  rw [vecRelativeL2Error_eq_product_relativeL2Error,
    NumericalAnalysis.relativeL2Error_eq_zero_iff hflat]
  exact ⟨fun h ↦ by ext i j; exact congrFun h (i, j), fun h ↦ by rw [h]⟩

/-- Scale invariance of `vecRelativeL2Error` under simultaneous multiplication by `c ≠ 0`. -/
theorem vecRelativeL2Error_smul {c : ℝ} (hc : c ≠ 0)
    (uPred uRef : ι → EuclideanSpace ℝ (Fin d)) :
    vecRelativeL2Error (fun i ↦ c • uPred i) (fun i ↦ c • uRef i) =
      vecRelativeL2Error uPred uRef := by
  rw [vecRelativeL2Error_eq_product_relativeL2Error, vecRelativeL2Error_eq_product_relativeL2Error]
  exact NumericalAnalysis.relativeL2Error_const_mul hc _ _

/-- Pointwise and maximum-displacement bounds relating `pointwiseVecAbsError` and
`vecRelativeL2Error` on nonempty finite sample sets. -/
theorem vecRelativeL2Error_pointwise_and_sup_bounds [Nonempty ι]
    {uPred uRef : ι → EuclideanSpace ℝ (Fin d)} (hu : ∃ k, uRef k ≠ 0) :
    (∀ i : ι, pointwiseVecAbsError (uPred i) (uRef i) ≤
      vecRelativeL2Error uPred uRef * Real.sqrt (∑ k : ι, ‖uRef k‖ ^ 2)) ∧
    vecRelativeL2Error uPred uRef ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ pointwiseVecAbsError (uPred i) (uRef i)) *
        Real.sqrt (Fintype.card ι : ℝ)) / Real.sqrt (∑ i : ι, ‖uRef i‖ ^ 2) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hu
    have hk₀_le : ‖uRef k₀‖ ^ 2 ≤ ∑ k : ι, ‖uRef k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : ι ↦ ‖uRef k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
    have href_pos : 0 < Real.sqrt (∑ k : ι, ‖uRef k‖ ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk₀)) hk₀_le)
    rw [vecRelativeL2Error_def, div_mul_cancel₀ _ href_pos.ne', pointwiseVecAbsError_def]
    have hi_le : ‖uPred i - uRef i‖ ^ 2 ≤ ∑ k : ι, ‖uPred k - uRef k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : ι ↦ ‖uPred k - uRef k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hi_le
  · rw [vecRelativeL2Error_def]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    let M := Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ pointwiseVecAbsError (uPred i) (uRef i))
    have hM_nn : 0 ≤ M := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact (pointwiseVecAbsError_nonneg _ _).trans
        (Finset.le_sup' (fun i ↦ pointwiseVecAbsError (uPred i) (uRef i)) (Finset.mem_univ i₀))
    have hsum : (∑ i : ι, ‖uPred i - uRef i‖ ^ 2) ≤ (Fintype.card ι : ℝ) * M ^ 2 := by
      calc (∑ i : ι, ‖uPred i - uRef i‖ ^ 2)
          ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : ‖uPred i - uRef i‖ ≤ M :=
              Finset.le_sup' (fun j ↦ pointwiseVecAbsError (uPred j) (uRef j)) (Finset.mem_univ i)
            nlinarith [norm_nonneg (uPred i - uRef i)]
        _ = (Fintype.card ι : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc Real.sqrt (∑ i : ι, ‖uPred i - uRef i‖ ^ 2)
        ≤ Real.sqrt ((Fintype.card ι : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (M ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg _) (M ^ 2)
      _ = M * Real.sqrt (Fintype.card ι : ℝ) := by rw [Real.sqrt_sq hM_nn, mul_comm]

end DiscreteVecGridError

end Papers.arxiv_2508_16999
