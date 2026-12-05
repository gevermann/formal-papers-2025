module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Marazzato, Shankar Venkataramani,
   "Computation of stresses in jammed packings modeled with Tresca friction", arXiv:2510.13021,
   https://arxiv.org/abs/2510.13021. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.Geometry.Polygon.Regular.Inradius
public import PaperLib.Geometry.Polygon.Regular.Isoperimetric
public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convex Cell Fan Triangulation and Barycenter Quadrature

This module formalizes the geometric fan triangulation $\mathcal{M}_c$ of a strictly positively
convex polygonal cell $c \in \mathcal{M}$ and exact simplicial quadrature needed for local
$\mathbb{RT}_0$ stress reconstruction in Section 3.1 of Frédéric Marazzato and Shankar
Venkataramani, *Computation of stresses in jammed packings modeled with Tresca friction*
(`arXiv:2510.13021`), in Lean with standard axioms:

1. Boundary outward unit normals `cellSideOutwardNormal`, edge midpoints `cellSideMidpoint`, and
   positively oriented fan triangles `fanCellTriangle` anchored at any interior center
   $x_c \in \mathrm{int}(c)$.
2. Exact cover `hull_eq_iUnion_fanCellTriangle`, measure-zero pairwise overlap
   `volume_inter_fanCellTriangle_closedInterior_eq_zero`, and additive set-integral splitting
   `setIntegral_hull_eq_sum_fanCellTriangle`.
3. Exact barycenter quadrature `setIntegral_closedInterior_affineMap_eq_mul_centroid` for affine
   maps on planar triangles.
4. Radial edge unit normals `radialEdgeUnitNormal` and exact identification of the three outward
   face normals and segment characterizations of `fanCellTriangle hpoly hxc i`.

## Main declarations

* `Papers.arxiv_2510_13021.cellSideOutwardNormal`,
  `Papers.arxiv_2510_13021.cellSideMidpoint`,
  `Papers.arxiv_2510_13021.fanCellTriangle`,
  `Papers.arxiv_2510_13021.hull_eq_iUnion_fanCellTriangle`,
  `Papers.arxiv_2510_13021.setIntegral_hull_eq_sum_fanCellTriangle`,
  `Papers.arxiv_2510_13021.setIntegral_closedInterior_affineMap_eq_mul_centroid`,
  `Papers.arxiv_2510_13021.radialEdgeUnitNormal`,
  `Papers.arxiv_2510_13021.simplexOutwardNormal_fanCellTriangle_zero`,
  `Papers.arxiv_2510_13021.simplexOutwardNormal_fanCellTriangle_one`,
  `Papers.arxiv_2510_13021.simplexOutwardNormal_fanCellTriangle_two`.

## Source correspondence

* `arxiv.tex`, Section 3 (`\label{sec:reconstruction}`, lines
  474–546): Figure 4 and Subsection 3.1 geometric setup.

## Formalization Notes

None in the geometric setup; see `Papers/arxiv_2510_13021/StressReconstruction.lean` and
`README.md#formalization-notes` for Proposition 8.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_13021

open EuclideanGeometry FiniteElement MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Convex Cell Fan Triangulation and Simplex Barycenter Quadrature -/

section FanTriangulation

variable {n : ℕ}

/-- Integrability and linearity of finite sums for Bochner integrals. -/
theorem integrable_and_integral_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hsum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hfs, by rw [integral_add hfa hfs, hsum]⟩

/-- Closure of `MemLp` under finite pointwise sums. -/
theorem memLp_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) {p : ℝ≥0∞}
    {f : ι → α → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Outward unit normal vector $\mathbf{n}_{c,i}$ to the $i$-th boundary side of a positively
oriented planar polygon `poly`. -/
def cellSideOutwardNormal (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  -(poly.edgeLength i)⁻¹ • stdPlaneOrientation.rightAngleRotation (poly.edgeVec i)

/-- Definitional unfolding of `cellSideOutwardNormal`. -/
theorem cellSideOutwardNormal_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    cellSideOutwardNormal poly i =
      -(poly.edgeLength i)⁻¹ • stdPlaneOrientation.rightAngleRotation (poly.edgeVec i) := rfl

/-- Midpoint $\mathbf{x}_{e_i}$ of the $i$-th boundary side `[poly i, poly (finRotate n i)]`. -/
def cellSideMidpoint (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ (poly i) (poly (finRotate n i))

/-- Definitional unfolding of `cellSideMidpoint`. -/
theorem cellSideMidpoint_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    cellSideMidpoint poly i = midpoint ℝ (poly i) (poly (finRotate n i)) := rfl

/-- Every outward side normal of a strictly positively convex polygon has unit Euclidean norm. -/
@[simp]
theorem norm_cellSideOutwardNormal {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin n) :
    ‖cellSideOutwardNormal poly i‖ = 1 := by
  have hlen : 0 < poly.edgeLength i :=
    (poly.edgeLength_pos_iff i).mpr (hpoly.isWeaklyPosConvex.hasNondegenerateEdges i)
  rw [cellSideOutwardNormal_def, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hlen.le),
    LinearIsometryEquiv.norm_map, ← poly.edgeLength_eq_norm_edgeVec, inv_mul_cancel₀ hlen.ne']

/-- Orthogonal tangent-normal pairing on side `i`. -/
@[simp]
theorem inner_edgeVec_cellSideOutwardNormal (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (i : Fin n) : ⟪poly.edgeVec i, cellSideOutwardNormal poly i⟫_ℝ = 0 := by
  rw [cellSideOutwardNormal_def, real_inner_smul_right,
    stdPlaneOrientation.inner_rightAngleRotation_right, stdPlaneOrientation.areaForm_apply_self,
    neg_zero, mul_zero]

/-- Pairing any vector with `cellSideOutwardNormal poly i` via `stdPlaneOrientation.areaForm`. -/
theorem inner_cellSideOutwardNormal_eq_areaForm (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (i : Fin n) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, cellSideOutwardNormal poly i⟫_ℝ =
      -(poly.edgeLength i)⁻¹ * stdPlaneOrientation.areaForm (poly.edgeVec i) v := by
  rw [cellSideOutwardNormal_def, real_inner_smul_right, real_inner_comm,
    stdPlaneOrientation.inner_rightAngleRotation_left]

/-- For every interior point `xc ∈ interior (poly.hull ℝ)` of a strictly positively convex polygon,
each radial sector `(xc, poly i, poly (finRotate n i))` has strictly positive oriented area form. -/
theorem fanCellTriangle_areaForm_pos {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    0 < stdPlaneOrientation.areaForm (poly i - xc) (poly (finRotate n i) - xc) := by
  have hmem : xc ∈ poly.openEdgeHalfPlane stdPlaneOrientation i :=
    mem_iInter.mp (hpoly.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hxc) i
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hmem
  have hsplit : poly (finRotate n i) - xc = (poly (finRotate n i) - poly i) + (poly i - xc) :=
    (sub_add_sub_cancel _ _ _).symm
  have hneg : poly i - xc = -(xc - poly i) := (neg_sub _ _).symm
  rw [hsplit, map_add, stdPlaneOrientation.areaForm_apply_self, add_zero, hneg, map_neg,
    LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap, neg_neg]
  exact hmem

/-- The $i$-th triangle `(xc, poly i, poly (finRotate n i))` of the fan triangulation
$\mathcal{M}_c$ of a strictly positively convex polygonal cell `poly` anchored at
`xc ∈ interior (poly.hull ℝ)`. -/
def fanCellTriangle {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![xc, poly i, poly (finRotate n i)],
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent xc (poly i)
      (poly (finRotate n i))).mp (fanCellTriangle_areaForm_pos hpoly hxc i).ne'⟩

/-- Definitional unfolding of `fanCellTriangle`. -/
theorem fanCellTriangle_def {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    (fanCellTriangle hpoly hxc i).points = ![xc, poly i, poly (finRotate n i)] := rfl

/-- Vertex `0` of `fanCellTriangle hpoly hxc i` is the interior anchor `xc`. -/
@[simp, grind =]
theorem fanCellTriangle_points_zero {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    (fanCellTriangle hpoly hxc i).points 0 = xc := rfl

/-- Vertex `1` of `fanCellTriangle hpoly hxc i` is `poly i`. -/
@[simp, grind =]
theorem fanCellTriangle_points_one {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    (fanCellTriangle hpoly hxc i).points 1 = poly i := rfl

/-- Vertex `2` of `fanCellTriangle hpoly hxc i` is `poly (finRotate n i)`. -/
@[simp, grind =]
theorem fanCellTriangle_points_two {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    (fanCellTriangle hpoly hxc i).points 2 = poly (finRotate n i) := rfl

/-- Exact area formula for `fanCellTriangle hpoly hxc i`. -/
theorem fanCellTriangle_volume {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    (fanCellTriangle hpoly hxc i).volume =
      2⁻¹ * stdPlaneOrientation.areaForm (poly i - xc) (poly (finRotate n i) - xc) := by
  have hpos : 0 < (fanCellTriangle hpoly hxc i).toPolygon.signedArea stdPlaneOrientation := by
    rw [Polygon.signedArea_three]
    exact mul_pos (by positivity) (fanCellTriangle_areaForm_pos hpoly hxc i)
  rw [← (fanCellTriangle hpoly hxc i).abs_signedArea_toPolygon_eq_volume stdPlaneOrientation,
    abs_of_pos hpos, Polygon.signedArea_three]
  rfl

/-- Strict positivity of `(fanCellTriangle hpoly hxc i).volume`. -/
theorem fanCellTriangle_volume_pos {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    0 < (fanCellTriangle hpoly hxc i).volume := by
  rw [fanCellTriangle_volume]
  exact mul_pos (by positivity) (fanCellTriangle_areaForm_pos hpoly hxc i)

/-- Lebesgue real measure of `(fanCellTriangle hpoly hxc i).closedInterior` equals its Euclidean
triangle volume `2⁻¹ * areaForm (poly i - xc) (poly (finRotate n i) - xc)`. -/
theorem measureReal_fanCellTriangle_closedInterior {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    volume.real (fanCellTriangle hpoly hxc i).closedInterior =
      2⁻¹ * stdPlaneOrientation.areaForm (poly i - xc) (poly (finRotate n i) - xc) := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    ← (fanCellTriangle hpoly hxc i).volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    fanCellTriangle_volume]

/-- Strict positivity of `volume.real (fanCellTriangle hpoly hxc i).closedInterior`. -/
theorem measureReal_fanCellTriangle_closedInterior_pos
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    0 < volume.real (fanCellTriangle hpoly hxc i).closedInterior := by
  rw [measureReal_fanCellTriangle_closedInterior]
  exact mul_pos (by positivity) (fanCellTriangle_areaForm_pos hpoly hxc i)

/-- If a planar vector has zero oriented area with two non-collinear vectors, it is zero. -/
theorem eq_zero_of_areaForm_eq_zero_pair {u v w : EuclideanSpace ℝ (Fin 2)}
    (huv : stdPlaneOrientation.areaForm u v ≠ 0)
    (huw : stdPlaneOrientation.areaForm u w = 0)
    (hvw : stdPlaneOrientation.areaForm v w = 0) : w = 0 := by
  have hwu : stdPlaneOrientation.areaForm w u = 0 := by
    rw [stdPlaneOrientation.areaForm_swap, huw, neg_zero]
  have hwv : stdPlaneOrientation.areaForm w v = 0 := by
    rw [stdPlaneOrientation.areaForm_swap, hvw, neg_zero]
  have hid := stdPlaneOrientation.inner_mul_areaForm_sub w u v
  rw [hwu, hwv] at hid
  have hmul0 : ‖w‖ ^ 2 * stdPlaneOrientation.areaForm u v = 0 := by linarith
  have hsq : ‖w‖ ^ 2 = 0 := (mul_eq_zero.mp hmul0).resolve_right huv
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Cell fan cover**: `poly.hull ℝ` is the union of the closed interiors of the $n$ fan triangles
anchored at `xc ∈ interior (poly.hull ℝ)`. -/
theorem hull_eq_iUnion_fanCellTriangle {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    poly.hull ℝ = ⋃ i : Fin n, (fanCellTriangle hpoly hxc i).closedInterior := by
  have hn3 : 3 ≤ n := hpoly.three_le
  let i₀ : Fin n := ⟨0, by omega⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦ ?_)
  · by_cases hxxc : x = xc
    · subst hxxc
      refine mem_iUnion.mpr ⟨i₀, ?_⟩
      simpa using (fanCellTriangle hpoly hxc i₀).point_mem_closedInterior 0
    · classical
      let φ : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun i z ↦ stdPlaneOrientation.areaForm (poly.edgeVec i) (z - poly i)
      let d : Fin n → ℝ := fun i ↦ stdPlaneOrientation.areaForm (poly.edgeVec i) (x - xc)
      have hφ_xc : ∀ i : Fin n, 0 < φ i xc := fun i ↦
        Polygon.mem_openEdgeHalfPlane_iff.mp
          (mem_iInter.mp (hpoly.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hxc) i)
      have hφ_x : ∀ i : Fin n, 0 ≤ φ i x := fun i ↦
        Polygon.mem_closedEdgeHalfPlane_iff.mp
          (mem_iInter.mp (hpoly.hull_eq_iInter_closedEdgeHalfPlane ▸ hx) i)
      have hφ_ray : ∀ (i : Fin n) (t : ℝ), φ i (xc + t • (x - xc)) = φ i xc + t * d i :=
        fun i t ↦ by
          dsimp only [φ, d]
          rw [show xc + t • (x - xc) - poly i = (xc - poly i) + t • (x - xc) by abel,
            map_add, map_smul, smul_eq_mul]
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ d i < 0)
      have hS_ne : S.Nonempty := by
        by_contra hS_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i ↦ by
          by_contra hneg
          have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hneg⟩
          rw [hS_empty] at hmem
          exact Finset.notMem_empty i hmem
        have hd_sum : ∑ i : Fin n, d i = 0 := by
          dsimp only [d]
          have hlin : (∑ i : Fin n, stdPlaneOrientation.areaForm (poly.edgeVec i) (x - xc)) =
              stdPlaneOrientation.areaForm (∑ i : Fin n, poly.edgeVec i) (x - xc) := by
            rw [map_sum, LinearMap.sum_apply]
          rw [hlin, poly.sum_edgeVec, map_zero, LinearMap.zero_apply]
        have hd_zero : ∀ i : Fin n, d i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hd_nn j).mp hd_sum i (Finset.mem_univ i)
        have hzero : x - xc = 0 := eq_zero_of_areaForm_eq_zero_pair
          (hpoly.areaForm_edgeVec_pos i₀).ne' (hd_zero i₀) (hd_zero (finRotate n i₀))
        exact hxxc (sub_eq_zero.mp hzero)
      obtain ⟨iStar, hiStarS, hiStar_min⟩ :=
        Finset.exists_min_image S (fun i ↦ φ i xc / (-d i)) hS_ne
      have hd_neg : d iStar < 0 := (Finset.mem_filter.mp hiStarS).2
      have hnd_pos : 0 < -d iStar := neg_pos.mpr hd_neg
      set tStar : ℝ := φ iStar xc / (-d iStar)
      have ht_pos : 0 < tStar := div_pos (hφ_xc iStar) hnd_pos
      have ht_ge_one : 1 ≤ tStar := by
        have hx_i : 0 ≤ φ iStar xc + d iStar := by
          have h1 := hφ_ray iStar 1
          simp only [one_smul, add_sub_cancel, one_mul] at h1
          linarith [hφ_x iStar]
        exact (one_le_div hnd_pos).mpr (by linarith)
      let y : EuclideanSpace ℝ (Fin 2) := xc + tStar • (x - xc)
      have hy_hull : y ∈ poly.hull ℝ := by
        rw [hpoly.hull_eq_iInter_closedEdgeHalfPlane]
        refine mem_iInter.mpr fun j ↦ Polygon.mem_closedEdgeHalfPlane_iff.mpr ?_
        change 0 ≤ φ j y
        rw [hφ_ray j tStar]
        by_cases hdj : d j < 0
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
          have hle := hiStar_min j hjS
          have hmul : tStar * (-d j) ≤ φ j xc := (le_div_iff₀ (neg_pos.mpr hdj)).mp hle
          linarith
        · have hdj_nn : 0 ≤ d j := le_of_not_gt hdj
          nlinarith [hφ_xc j]
      have hy_zero : φ iStar y = 0 := by
        rw [hφ_ray iStar tStar]
        have hmul : tStar * (-d iStar) = φ iStar xc := div_mul_cancel₀ _ hnd_pos.ne'
        linarith
      let ev := poly.edgeVec iStar
      have hev_ne : ev ≠ 0 := by
        dsimp only [ev]
        rw [Polygon.edgeVec_def, vsub_ne_zero]
        exact (hpoly.isWeaklyPosConvex.hasNondegenerateEdges iStar).symm
      have hev_sq : 0 < ‖ev‖ ^ 2 := by positivity
      let s : ℝ := ⟪ev, y - poly iStar⟫_ℝ / ‖ev‖ ^ 2
      have hy_edge : y - poly iStar = s • ev := by
        have hdecomp : ‖ev‖ ^ 2 • (y - poly iStar) =
            ⟪ev, y - poly iStar⟫_ℝ • ev +
              stdPlaneOrientation.areaForm ev (y - poly iStar) •
                stdPlaneOrientation.rightAngleRotation ev := by
          apply ext_inner_left ℝ; intro z
          rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            stdPlaneOrientation.inner_rightAngleRotation_right,
            stdPlaneOrientation.areaForm_swap z ev, neg_neg,
            real_inner_comm (y - poly iStar) z, real_inner_comm ev z]
          linarith [stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm
            ev (y - poly iStar) z]
        have harea0 : stdPlaneOrientation.areaForm ev (y - poly iStar) = 0 := hy_zero
        rw [harea0, zero_smul, add_zero] at hdecomp
        have hsmul := congrArg ((‖ev‖ ^ 2)⁻¹ • ·) hdecomp
        simpa [smul_smul, inv_mul_cancel₀ hev_sq.ne', s, div_eq_mul_inv, mul_comm] using hsmul
      have hs_nonneg : 0 ≤ s := by
        let iPrev := (finRotate n).symm iStar
        have hrot_prev : finRotate n iPrev = iStar := Equiv.apply_symm_apply _ _
        have hy_prev : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec iPrev) (y - poly iPrev) :=
          Polygon.mem_closedEdgeHalfPlane_iff.mp
            (mem_iInter.mp (hpoly.hull_eq_iInter_closedEdgeHalfPlane ▸ hy_hull) iPrev)
        have hsplit_y : y - poly iPrev = s • ev + poly.edgeVec iPrev := by
          rw [Polygon.edgeVec_def, hrot_prev, vsub_eq_sub, ← hy_edge]; abel
        rw [hsplit_y, map_add, map_smul, stdPlaneOrientation.areaForm_apply_self, add_zero,
          smul_eq_mul] at hy_prev
        have hturn : 0 < stdPlaneOrientation.areaForm (poly.edgeVec iPrev) ev := by
          simpa [ev, hrot_prev] using hpoly.areaForm_edgeVec_pos iPrev
        exact nonneg_of_mul_nonneg_left hy_prev hturn
      have hs_le_one : s ≤ 1 := by
        let iNext := finRotate n iStar
        have hy_next : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec iNext) (y - poly iNext) :=
          Polygon.mem_closedEdgeHalfPlane_iff.mp
            (mem_iInter.mp (hpoly.hull_eq_iInter_closedEdgeHalfPlane ▸ hy_hull) iNext)
        have hsplit_y : y - poly iNext = (s - 1) • ev := by
          have hy_eq : y = poly iStar + s • ev := eq_add_of_sub_eq' hy_edge
          rw [hy_eq, show poly iNext = poly iStar + ev by
            dsimp [ev, iNext]; rw [Polygon.edgeVec_def, vsub_eq_sub]; abel]
          module
        rw [hsplit_y, map_smul, smul_eq_mul, stdPlaneOrientation.areaForm_swap] at hy_next
        have hturn : 0 < stdPlaneOrientation.areaForm ev (poly.edgeVec iNext) :=
          hpoly.areaForm_edgeVec_pos iStar
        nlinarith
      refine mem_iUnion.mpr ⟨iStar, ?_⟩
      rw [← (fanCellTriangle hpoly hxc iStar).convexHull_eq_closedInterior]
      let τInv : ℝ := tStar⁻¹
      have hτ_nn : 0 ≤ τInv := inv_nonneg.mpr ht_pos.le
      have hτ_le : τInv ≤ 1 := inv_le_one_of_one_le₀ ht_ge_one
      let w : Fin 3 → ℝ := ![1 - τInv, τInv * (1 - s), τInv * s]
      have hw_sum : ∑ k : Fin 3, w k = 1 := by simp [Fin.sum_univ_three, w]; ring
      have hx_comb : Finset.univ.affineCombination ℝ
          (fanCellTriangle hpoly hxc iStar).points w = x := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
        change (1 - τInv) • xc + (τInv * (1 - s)) • poly iStar +
          (τInv * s) • poly (finRotate n iStar) = x
        have hy_val : y = (1 - s) • poly iStar + s • poly (finRotate n iStar) := by
          have hy_eq : y = poly iStar + s • ev := eq_add_of_sub_eq' hy_edge
          rw [hy_eq]; dsimp only [ev]; rw [Polygon.edgeVec_def, vsub_eq_sub]; module
        have hx_val : x = (1 - τInv) • xc + τInv • y := by
          dsimp only [y, τInv]
          rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
          module
        rw [hx_val, hy_val, smul_add, smul_smul, smul_smul, add_assoc]
      rw [← hx_comb]
      refine affineCombination_mem_convexHull (fun k _ ↦ ?_) hw_sum
      fin_cases k
      · change 0 ≤ 1 - τInv; linarith
      · change 0 ≤ τInv * (1 - s); exact mul_nonneg hτ_nn (sub_nonneg.mpr hs_le_one)
      · change 0 ≤ τInv * s; exact mul_nonneg hτ_nn hs_nonneg
  · rw [← (fanCellTriangle hpoly hxc i).convexHull_eq_closedInterior]
    refine convexHull_min ?_ (poly.convex_hull ℝ)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact interior_subset hxc
    · exact poly.apply_mem_hull ℝ i
    · exact poly.apply_mem_hull ℝ (finRotate n i)

/-- Sum of the Lebesgue areas of the $n$ fan triangles equals `volume.real (poly.hull ℝ)`. -/
theorem sum_measureReal_fanCellTriangle_closedInterior
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    ∑ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior =
      volume.real (poly.hull ℝ) := by
  simp_rw [measureReal_fanCellTriangle_closedInterior, ← Finset.mul_sum]
  rw [hpoly.measureReal_hull_eq_signedArea, poly.signedArea_eq_shoelaceAt stdPlaneOrientation xc,
    Polygon.shoelaceAt_def]
  rfl

/-- Distinct fan triangles in $\mathcal{M}_c$ overlap in a set of Lebesgue measure zero. -/
theorem volume_inter_fanCellTriangle_closedInterior_eq_zero
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) {i j : Fin n} (hij : i ≠ j) :
    volume ((fanCellTriangle hpoly hxc i).closedInterior ∩
      (fanCellTriangle hpoly hxc j).closedInterior) = 0 := by
  let T := fanCellTriangle hpoly hxc
  have hfin : ∀ k : Fin n, volume (T k).closedInterior ≠ ⊤ := fun k ↦
    (isCompact_closedInterior (T k)).measure_lt_top.ne
  have hmeas : ∀ k : Fin n, MeasurableSet (T k).closedInterior := fun k ↦
    (isClosed_closedInterior (T k)).measurableSet
  let rest : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hcov : poly.hull ℝ ⊆ ((T i).closedInterior ∪ (T j).closedInterior) ∪
      ⋃ k ∈ rest, (T k).closedInterior := by
    rw [hull_eq_iUnion_fanCellTriangle hpoly hxc]
    refine iUnion_subset fun k ↦ ?_
    by_cases hki : k = i
    · subst hki; exact subset_union_of_subset_left subset_union_left _
    · by_cases hkj : k = j
      · subst hkj; exact subset_union_of_subset_left subset_union_right _
      · refine subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun m ↦ (T m).closedInterior) ?_) _
        exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
  have hcov_fin : volume (((T i).closedInterior ∪ (T j).closedInterior) ∪
      ⋃ k ∈ rest, (T k).closedInterior) ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt (lt_of_le_of_lt
      (measure_union_le _ _)
      (ENNReal.add_lt_top.mpr ⟨measure_union_lt_top (hfin i).lt_top (hfin j).lt_top,
        lt_of_le_of_lt (measure_biUnion_finset_le rest _)
          (ENNReal.sum_lt_top.mpr fun k _ ↦ (hfin k).lt_top)⟩))) le_rfl
  have hmono : volume.real (poly.hull ℝ) ≤
      volume.real ((T i).closedInterior ∪ (T j).closedInterior) +
        ∑ k ∈ rest, volume.real (T k).closedInterior := by
    calc volume.real (poly.hull ℝ)
        ≤ volume.real (((T i).closedInterior ∪ (T j).closedInterior) ∪
            ⋃ k ∈ rest, (T k).closedInterior) := measureReal_mono hcov hcov_fin
      _ ≤ volume.real ((T i).closedInterior ∪ (T j).closedInterior) +
            volume.real (⋃ k ∈ rest, (T k).closedInterior) := measureReal_union_le _ _
      _ ≤ volume.real ((T i).closedInterior ∪ (T j).closedInterior) +
            ∑ k ∈ rest, volume.real (T k).closedInterior :=
          add_le_add le_rfl (measureReal_biUnion_finset_le rest _)
  have hunion : volume.real ((T i).closedInterior ∪ (T j).closedInterior) +
      volume.real ((T i).closedInterior ∩ (T j).closedInterior) =
      volume.real (T i).closedInterior + volume.real (T j).closedInterior :=
    measureReal_union_add_inter (hmeas j) (hfin i) (hfin j)
  have hsum_split : ∑ k : Fin n, volume.real (T k).closedInterior =
      volume.real (T i).closedInterior + volume.real (T j).closedInterior +
        ∑ k ∈ rest, volume.real (T k).closedInterior := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]
  have htot := sum_measureReal_fanCellTriangle_closedInterior hpoly hxc
  have hle0 : volume.real ((T i).closedInterior ∩ (T j).closedInterior) ≤ 0 := by linarith
  have heq0 : volume.real ((T i).closedInterior ∩ (T j).closedInterior) = 0 :=
    le_antisymm hle0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left))).mp
    heq0

/-- **Elementwise integral decomposition on $\mathcal{M}_c$**: for any Banach-space-valued function
`F` integrable on `poly.hull ℝ`, its integral over `poly.hull ℝ` equals the sum of its integrals
over the $n$ fan triangles. -/
theorem setIntegral_hull_eq_sum_fanCellTriangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ))
    {F : EuclideanSpace ℝ (Fin 2) → E} (hF : IntegrableOn F (poly.hull ℝ) volume) :
    ∫ x in poly.hull ℝ, F x =
      ∑ i : Fin n, ∫ x in (fanCellTriangle hpoly hxc i).closedInterior, F x := by
  have hnull : ∀ i : Fin n,
      NullMeasurableSet (fanCellTriangle hpoly hxc i).closedInterior volume := fun i ↦
    (isClosed_closedInterior (fanCellTriangle hpoly hxc i)).measurableSet.nullMeasurableSet
  rw [hull_eq_iUnion_fanCellTriangle hpoly hxc,
    integral_iUnion_ae hnull
      (fun _ _ hij ↦ volume_inter_fanCellTriangle_closedInterior_eq_zero hpoly hxc hij)
      (hull_eq_iUnion_fanCellTriangle hpoly hxc ▸ hF),
    tsum_fintype]

private lemma affineMap_eq_of_vertices
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E}
    (h : ∀ k : Fin 3, f (T.points k) = g (T.points k)) : f = g := by
  ext x
  have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun k ↦ (simplexAffineBasis T).coord k x) hw f
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun k ↦ (simplexAffineBasis T).coord k x) hw g
  rw [hx] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Function.comp_apply, simplexAffineBasis_apply, h k]

private lemma setIntegral_closedInterior_barycentricCoord
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (j : Fin 3) :
    ∫ x in T.closedInterior, barycentricCoord T j x =
      3⁻¹ * volume.real T.closedInterior := by
  have heq : ∀ j₁ j₂ : Fin 3,
      ∫ x in T.closedInterior, barycentricCoord T j₁ x =
        ∫ x in T.closedInterior, barycentricCoord T j₂ x := fun j₁ j₂ ↦ by
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap j₁ j₂
    let Tσ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := T.reindex σ
    let A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (simplexChart T).symm.trans (simplexChart Tσ)
    have hA_vert : ∀ k : Fin 3, A (T.points k) = T.points (σ k) := fun k ↦ by
      dsimp only [A, Tσ]
      rw [AffineEquiv.trans_apply, ← simplexChart_apply_vertex T k,
        AffineEquiv.symm_apply_apply, simplexChart_apply_vertex]
      simp [σ]
    have haff_inv : (A.trans A).toAffineMap = AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      affineMap_eq_of_vertices T fun k ↦ by
        change A (A (T.points k)) = T.points k
        rw [hA_vert, hA_vert, Equiv.swap_apply_self]
    have hdet_sq : LinearMap.det A.linear.toLinearMap * LinearMap.det A.linear.toLinearMap = 1 := by
      have hlin : A.linear.toLinearMap.comp A.linear.toLinearMap = LinearMap.id :=
        congrArg AffineMap.linear haff_inv
      rw [← LinearMap.det_comp, hlin, LinearMap.det_id]
    have hdet_abs : |LinearMap.det A.linear.toLinearMap| = 1 := by
      have hsq : |LinearMap.det A.linear.toLinearMap| ^ 2 = 1 ^ 2 := by
        rw [sq_abs, sq, hdet_sq, one_pow]
      exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    have himg : (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ''
        T.closedInterior = T.closedInterior := by
      have h1 : (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ''
          (simplexChart T '' (refSimplex 2).closedInterior) = Tσ.closedInterior := by
        rw [← image_comp]
        have hcomp : (A : EuclideanSpace ℝ (Fin 2) → _) ∘ simplexChart T = simplexChart Tσ := by
          ext u; simp [A]
        rw [hcomp, image_closedInterior_simplexChart]
      rw [image_closedInterior_simplexChart T] at h1
      exact h1.trans (T.closedInterior_reindex σ)
    let Ac := A.toContinuousAffineEquiv.toContinuousAffineMap
    have hf' : ∀ x ∈ T.closedInterior,
        HasFDerivWithinAt (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          Ac.contLinear T.closedInterior x :=
      fun _ _ ↦ Ac.hasFDerivWithinAt
    have hdet_eq : Ac.contLinear.det = LinearMap.det A.linear.toLinearMap := rfl
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (isClosed_closedInterior T).measurableSet hf' A.injective.injOn (barycentricCoord T j₁)
    rw [himg] at hcov
    simp_rw [hdet_eq, hdet_abs, one_smul] at hcov
    have hcoord : ∀ x : EuclideanSpace ℝ (Fin 2),
        barycentricCoord T j₁ (A x) = barycentricCoord T j₂ x := by
      have haff : (barycentricCoord T j₁).comp A.toAffineMap = barycentricCoord T j₂ :=
        affineMap_eq_of_vertices T fun k ↦ by
          change barycentricCoord T j₁ (A (T.points k)) = barycentricCoord T j₂ (T.points k)
          rw [hA_vert, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
          have hiff : (j₁ = σ k) ↔ (j₂ = k) := by
            dsimp only [σ]
            exact ⟨fun h ↦ by simpa using congrArg (Equiv.swap j₁ j₂) h,
              fun h ↦ by subst h; simp⟩
          simp [hiff]
      intro x
      exact congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ ↦ f x) haff
    rw [hcov]
    simp_rw [hcoord]
  have hsum_int : ∑ k : Fin 3, ∫ x in T.closedInterior, barycentricCoord T k x =
      volume.real T.closedInterior := by
    rw [← (integrable_and_integral_finset_sum Finset.univ fun k _ ↦
      (barycentricCoord T k).continuous_of_finiteDimensional.continuousOn.integrableOn_compact
        (isCompact_closedInterior T)).2]
    simp_rw [sum_barycentricCoord, setIntegral_const, smul_eq_mul, mul_one]
  have hconst : ∑ k : Fin 3, ∫ x in T.closedInterior, barycentricCoord T k x =
      3 * ∫ x in T.closedInterior, barycentricCoord T j x := by
    simp_rw [fun k ↦ heq k j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  linarith

/-- **Simplex Barycenter Quadrature Theorem**: for every planar triangle `T` and affine function
`f : ℝ² →ᵃ[ℝ] ℝ`, the Lebesgue integral of `f` over `T.closedInterior` equals
`volume.real T.closedInterior * f T.centroid`. -/
theorem setIntegral_closedInterior_affineMap_eq_mul_centroid
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    ∫ x in T.closedInterior, f x = volume.real T.closedInterior * f T.centroid := by
  have hf_expand : ∀ x : EuclideanSpace ℝ (Fin 2),
      f x = ∑ k : Fin 3, f (T.points k) * barycentricCoord T k x := fun x ↦ by
    have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
    have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
    have hmap := Finset.univ.map_affineCombination (simplexAffineBasis T)
      (fun k ↦ (simplexAffineBasis T).coord k x) hw f
    rw [hx] at hmap
    rw [hmap, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((simplexAffineBasis T).coord k x) * f (simplexAffineBasis T k) =
      f (T.points k) * barycentricCoord T k x
    rw [simplexAffineBasis_apply, ← barycentricCoord_def, mul_comm]
  rw [setIntegral_congr_fun (isClosed_closedInterior T).measurableSet fun x _ ↦ hf_expand x,
    (integrable_and_integral_finset_sum Finset.univ fun k _ ↦
      ((barycentricCoord T k).continuous_of_finiteDimensional.const_mul
        (f (T.points k))).continuousOn.integrableOn_compact (isCompact_closedInterior T)).2]
  simp_rw [integral_const_mul, setIntegral_closedInterior_barycentricCoord]
  have hcent : f T.centroid = 3⁻¹ * ∑ k : Fin 3, f (T.points k) := by
    rw [← simplexBarycenter_def, hf_expand (simplexBarycenter T)]
    simp_rw [barycentricCoord_apply_simplexBarycenter]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    norm_num [mul_comm]
  rw [hcent, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unit normal vector to the radial ray `[xc, poly i]` rotated counterclockwise by `π / 2`. -/
def radialEdgeUnitNormal (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  ‖poly i - xc‖⁻¹ • stdPlaneOrientation.rightAngleRotation (poly i - xc)

/-- Definitional unfolding of `radialEdgeUnitNormal`. -/
theorem radialEdgeUnitNormal_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    radialEdgeUnitNormal poly xc i =
      ‖poly i - xc‖⁻¹ • stdPlaneOrientation.rightAngleRotation (poly i - xc) := rfl

/-- Every radial ray vector `poly i - xc` from an interior point is nonzero. -/
theorem poly_sub_xc_ne_zero {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    poly i - xc ≠ 0 := by
  intro h0
  have hpos := fanCellTriangle_areaForm_pos hpoly hxc i
  rw [h0, map_zero, LinearMap.zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- Every radial unit normal has Euclidean norm `1`. -/
@[simp]
theorem norm_radialEdgeUnitNormal {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    ‖radialEdgeUnitNormal poly xc i‖ = 1 := by
  have hne : poly i - xc ≠ 0 := poly_sub_xc_ne_zero hpoly hxc i
  have hn : ‖poly i - xc‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [radialEdgeUnitNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hn]

private lemma unit_orth_unique {r w ν : EuclideanSpace ℝ (Fin 2)}
    (hr : r ≠ 0) (hw_orth : ⟪r, w⟫_ℝ = 0) (hν_orth : ⟪r, ν⟫_ℝ = 0)
    (hw_norm : ‖w‖ = 1) (hν_norm : ‖ν‖ = 1)
    {u : EuclideanSpace ℝ (Fin 2)} (huw : 0 < ⟪u, w⟫_ℝ) (huν : 0 < ⟪u, ν⟫_ℝ) :
    w = ν := by
  have hid := stdPlaneOrientation.inner_mul_areaForm_sub r w ν
  rw [hw_orth, hν_orth, zero_mul, mul_zero, sub_self] at hid
  have hr2 : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
  have harea0 : stdPlaneOrientation.areaForm w ν = 0 :=
    (mul_eq_zero.mp hid.symm).resolve_left hr2
  have hsq : ‖w - ⟪w, ν⟫_ℝ • ν‖ ^ 2 = 0 := by
    have ha := stdPlaneOrientation.inner_sq_add_areaForm_sq w ν
    rw [hw_norm, hν_norm, one_pow, mul_one, harea0, zero_pow two_ne_zero, add_zero] at ha
    rw [norm_sub_sq_real, norm_smul, hν_norm, Real.norm_eq_abs, real_inner_smul_right,
      hw_norm, one_pow, mul_one, sq_abs]
    linarith
  have hw_eq : w = ⟪w, ν⟫_ℝ • ν := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have habs : |⟪w, ν⟫_ℝ| = 1 := by
    have h1 := congrArg norm hw_eq
    rwa [norm_smul, hν_norm, mul_one, Real.norm_eq_abs, hw_norm, eq_comm] at h1
  rcases abs_eq zero_le_one |>.mp habs with h1 | hneg1
  · rw [hw_eq, h1, one_smul]
  · exfalso
    rw [hw_eq, hneg1, neg_one_smul, inner_neg_right] at huw
    linarith

/-- Outward normal vector of fan triangle `fanCellTriangle hpoly hxc i` opposite vertex `0`
(the exterior boundary side `[poly i, poly (finRotate n i)]`). -/
theorem simplexOutwardNormal_fanCellTriangle_zero
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    simplexOutwardNormal (fanCellTriangle hpoly hxc i) 0 = cellSideOutwardNormal poly i := by
  let T := fanCellTriangle hpoly hxc i
  let ν := cellSideOutwardNormal poly i
  have hev_ne : poly (finRotate n i) - poly i ≠ 0 := by
    rw [← vsub_eq_sub, ← Polygon.edgeVec_def]
    exact vsub_ne_zero.mpr (hpoly.isWeaklyPosConvex.hasNondegenerateEdges i).symm
  have hν_orth : ⟪poly (finRotate n i) - poly i, ν⟫_ℝ = 0 := by
    simpa [ν, Polygon.edgeVec_def] using inner_edgeVec_cellSideOutwardNormal poly i
  have hν_pos : 0 < ⟪poly i - xc, ν⟫_ℝ := by
    rw [inner_cellSideOutwardNormal_eq_areaForm, Polygon.edgeVec_def, vsub_eq_sub]
    have hlen : 0 < poly.edgeLength i :=
      (poly.edgeLength_pos_iff i).mpr (hpoly.isWeaklyPosConvex.hasNondegenerateEdges i)
    have harea : stdPlaneOrientation.areaForm (poly (finRotate n i) - poly i) (poly i - xc) =
        -stdPlaneOrientation.areaForm (poly i - xc) (poly (finRotate n i) - xc) := by
      have hsp : poly (finRotate n i) - poly i = (poly (finRotate n i) - xc) - (poly i - xc) :=
        (sub_sub_sub_cancel_right _ _ _).symm
      rw [hsp, LinearMap.map_sub₂, stdPlaneOrientation.areaForm_apply_self, sub_zero,
        stdPlaneOrientation.areaForm_swap]
    rw [harea]
    have hfa := fanCellTriangle_areaForm_pos hpoly hxc i
    nlinarith [inv_pos.mpr hlen]
  have hgrad_orth : ⟪poly (finRotate n i) - poly i, simplexOutwardNormal T 0⟫_ℝ = 0 := by
    have hdiff := inner_affineGrad_sub (barycentricCoord T 0) (poly i) (poly (finRotate n i))
    have hp1 : T.points 1 = poly i := fanCellTriangle_points_one hpoly hxc i
    have hp2 : T.points 2 = poly (finRotate n i) := fanCellTriangle_points_two hpoly hxc i
    rw [← hp1, ← hp2]
    rw [← hp1, ← hp2, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex] at hdiff
    simp only [Fin.reduceEq, ↓reduceIte, sub_self] at hdiff
    rw [simplexOutwardNormal_def, real_inner_smul_right, real_inner_comm, hdiff, mul_zero]
  have hgrad_pos : 0 < ⟪poly i - xc, simplexOutwardNormal T 0⟫_ℝ := by
    have hdiff := inner_affineGrad_sub (barycentricCoord T 0) xc (poly i)
    have hp0 : T.points 0 = xc := fanCellTriangle_points_zero hpoly hxc i
    have hp1 : T.points 1 = poly i := fanCellTriangle_points_one hpoly hxc i
    rw [← hp0, ← hp1]
    rw [← hp0, ← hp1, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex] at hdiff
    have h01 : ((0 : Fin 3) = (1 : Fin 3)) = False := by decide
    simp only [h01, ↓reduceIte, zero_sub] at hdiff
    rw [simplexOutwardNormal_def, real_inner_smul_right, real_inner_comm, hdiff]
    have halt := simplexAltitude_pos T 0
    nlinarith
  exact unit_orth_unique hev_ne hgrad_orth hν_orth (norm_simplexOutwardNormal T 0)
    (norm_cellSideOutwardNormal hpoly i) hgrad_pos hν_pos

/-- Outward normal of `fanCellTriangle hpoly hxc i` opposite vertex `1` (`poly i`) is
`+radialEdgeUnitNormal poly xc (finRotate n i)`. -/
theorem simplexOutwardNormal_fanCellTriangle_one
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    simplexOutwardNormal (fanCellTriangle hpoly hxc i) 1 =
      radialEdgeUnitNormal poly xc (finRotate n i) := by
  let j := finRotate n i
  let T := fanCellTriangle hpoly hxc i
  let r := poly j - xc
  have hr_ne : r ≠ 0 := poly_sub_xc_ne_zero hpoly hxc j
  have hν_orth : ⟪r, radialEdgeUnitNormal poly xc j⟫_ℝ = 0 := by
    rw [radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
      stdPlaneOrientation.inner_rightAngleRotation_left, stdPlaneOrientation.areaForm_apply_self,
      mul_zero]
  have hν_pos : 0 < ⟪-(poly i - xc), radialEdgeUnitNormal poly xc j⟫_ℝ := by
    rw [inner_neg_left, radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
      stdPlaneOrientation.inner_rightAngleRotation_left, stdPlaneOrientation.areaForm_swap]
    have hfa := fanCellTriangle_areaForm_pos hpoly hxc i
    have hinv : 0 < ‖r‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hr_ne)
    change 0 < -(‖r‖⁻¹ * -stdPlaneOrientation.areaForm (poly i - xc) r)
    nlinarith
  have hgrad_orth : ⟪r, simplexOutwardNormal T 1⟫_ℝ = 0 := by
    have hd := inner_affineGrad_sub (barycentricCoord T 1) xc (poly j)
    have hp0 : T.points 0 = xc := fanCellTriangle_points_zero hpoly hxc i
    have hp2 : T.points 2 = poly j := fanCellTriangle_points_two hpoly hxc i
    have hr_eq : r = T.points 2 - T.points 0 := by rw [hp0, hp2]
    rw [← hp0, ← hp2, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex] at hd
    simp only [Fin.reduceEq, ↓reduceIte, sub_self] at hd
    rw [hr_eq, simplexOutwardNormal_def, real_inner_smul_right, real_inner_comm, hd, mul_zero]
  have hgrad_pos : 0 < ⟪-(poly i - xc), simplexOutwardNormal T 1⟫_ℝ := by
    have hd := inner_affineGrad_sub (barycentricCoord T 1) xc (poly i)
    have hp0 : T.points 0 = xc := fanCellTriangle_points_zero hpoly hxc i
    have hp1 : T.points 1 = poly i := fanCellTriangle_points_one hpoly hxc i
    rw [← hp0, ← hp1]
    rw [← hp0, ← hp1, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex] at hd
    have h10 : ((1 : Fin 3) = (0 : Fin 3)) = False := by decide
    simp only [h10, ↓reduceIte, sub_zero] at hd
    rw [inner_neg_left, simplexOutwardNormal_def, real_inner_smul_right, real_inner_comm, hd]
    have halt := simplexAltitude_pos T 1
    nlinarith
  exact unit_orth_unique hr_ne hgrad_orth hν_orth (norm_simplexOutwardNormal T 1)
    (norm_radialEdgeUnitNormal hpoly hxc j) hgrad_pos hν_pos

/-- Outward normal of `fanCellTriangle hpoly hxc i` opposite vertex `2` (`poly (finRotate n i)`) is
`-radialEdgeUnitNormal poly xc i`. -/
theorem simplexOutwardNormal_fanCellTriangle_two
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    simplexOutwardNormal (fanCellTriangle hpoly hxc i) 2 =
      -radialEdgeUnitNormal poly xc i := by
  let T := fanCellTriangle hpoly hxc i
  let r := poly i - xc
  have hr_ne : r ≠ 0 := poly_sub_xc_ne_zero hpoly hxc i
  have hν_orth : ⟪r, -radialEdgeUnitNormal poly xc i⟫_ℝ = 0 := by
    rw [inner_neg_right, radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
      stdPlaneOrientation.inner_rightAngleRotation_left, stdPlaneOrientation.areaForm_apply_self,
      mul_zero, neg_zero]
  have hν_pos : 0 < ⟪-(poly (finRotate n i) - xc), -radialEdgeUnitNormal poly xc i⟫_ℝ := by
    rw [inner_neg_left, inner_neg_right, neg_neg, radialEdgeUnitNormal_def, real_inner_smul_right,
      real_inner_comm, stdPlaneOrientation.inner_rightAngleRotation_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hr_ne)) (fanCellTriangle_areaForm_pos hpoly hxc i)
  have hgrad_orth : ⟪r, simplexOutwardNormal T 2⟫_ℝ = 0 := by
    have hd := inner_affineGrad_sub (barycentricCoord T 2) xc (poly i)
    have hp0 : T.points 0 = xc := fanCellTriangle_points_zero hpoly hxc i
    have hp1 : T.points 1 = poly i := fanCellTriangle_points_one hpoly hxc i
    have hr_eq : r = T.points 1 - T.points 0 := by rw [hp0, hp1]
    rw [← hp0, ← hp1, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex] at hd
    simp only [Fin.reduceEq, ↓reduceIte, sub_self] at hd
    rw [hr_eq, simplexOutwardNormal_def, real_inner_smul_right, real_inner_comm, hd, mul_zero]
  have hgrad_pos : 0 < ⟪-(poly (finRotate n i) - xc), simplexOutwardNormal T 2⟫_ℝ := by
    have hd := inner_affineGrad_sub (barycentricCoord T 2) xc (poly (finRotate n i))
    have hp0 : T.points 0 = xc := fanCellTriangle_points_zero hpoly hxc i
    have hp2 : T.points 2 = poly (finRotate n i) := fanCellTriangle_points_two hpoly hxc i
    rw [← hp0, ← hp2]
    rw [← hp0, ← hp2, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex] at hd
    have h20 : ((2 : Fin 3) = (0 : Fin 3)) = False := by decide
    simp only [h20, ↓reduceIte, sub_zero] at hd
    rw [inner_neg_left, simplexOutwardNormal_def, real_inner_smul_right, real_inner_comm, hd]
    have halt := simplexAltitude_pos T 2
    nlinarith
  exact unit_orth_unique hr_ne hgrad_orth hν_orth (norm_simplexOutwardNormal T 2)
    (by rw [norm_neg]; exact norm_radialEdgeUnitNormal hpoly hxc i) hgrad_pos hν_pos

private lemma mem_simplexFace_iff_segment_aux
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (k a b : Fin 3)
    (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ simplexFace T k) :
    x ∈ segment ℝ (T.points a) (T.points b) := by
  have hxb := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1
  have hw := sum_barycentricCoord T x
  have hxk : barycentricCoord T k x = 0 := hx.2
  let s : Finset (Fin 3) := {k, a, b}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hab
    · simp [hka, hkb]
  have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs_card)
  have hsum_pair : barycentricCoord T a x + barycentricCoord T b x = 1 := by
    rw [← hs_univ, Finset.sum_insert (by simp [hka, hkb]),
      Finset.sum_insert (Finset.notMem_singleton.mpr hab), Finset.sum_singleton, hxk, zero_add]
      at hw
    exact hw
  have hx_comb := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hsum_coord : ∑ j : Fin 3, (simplexAffineBasis T).coord j x = 1 := by
    simpa only [← barycentricCoord_def] using sum_barycentricCoord T x
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_coord, ← hs_univ,
    Finset.sum_insert (by simp [hka, hkb]), Finset.sum_insert (Finset.notMem_singleton.mpr hab),
    Finset.sum_singleton] at hx_comb
  simp only [simplexAffineBasis_apply, ← barycentricCoord_def, hxk, zero_smul, zero_add] at hx_comb
  exact ⟨barycentricCoord T a x, barycentricCoord T b x, hxb a, hxb b, hsum_pair, hx_comb⟩

/-- Opposite face `0` of `fanCellTriangle hpoly hxc i` lies on exterior edge `poly.edgeSet ℝ i`. -/
theorem mem_simplexFace_zero_subset_edgeSet
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    simplexFace (fanCellTriangle hpoly hxc i) 0 ⊆ poly.edgeSet ℝ i := fun x hx ↦ by
  have hseg := mem_simplexFace_iff_segment_aux (fanCellTriangle hpoly hxc i) 0 1 2
    (by decide) (by decide) (by decide) x hx
  simpa [Polygon.edgeSet, affineSegment_eq_segment, fanCellTriangle_points_one,
    fanCellTriangle_points_two] using hseg

/-- Opposite face `1` of `fanCellTriangle hpoly hxc i` equals radial edge
`segment ℝ xc (poly (finRotate n i))`. -/
theorem simplexFace_one_eq_segment
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    simplexFace (fanCellTriangle hpoly hxc i) 1 = segment ℝ xc (poly (finRotate n i)) := by
  let T := fanCellTriangle hpoly hxc i
  ext x; constructor
  · intro hx
    simpa [T, fanCellTriangle_points_zero, fanCellTriangle_points_two] using
      mem_simplexFace_iff_segment_aux T 1 0 2 (by decide) (by decide) (by decide) x hx
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let w : Fin 3 → ℝ := ![a, 0, b]
    have hw_sum : ∑ k : Fin 3, w k = 1 := by simp [Fin.sum_univ_three, w, hab]
    have hcomb : Finset.univ.affineCombination ℝ T.points w =
        a • xc + b • poly (finRotate n i) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      simp [w, T, fanCellTriangle_points_zero, fanCellTriangle_points_two]
    have hmem : a • xc + b • poly (finRotate n i) ∈ T.closedInterior := by
      rw [← hcomb, T.affineCombination_mem_closedInterior_iff hw_sum]
      intro k; fin_cases k
      · refine ⟨ha, ?_⟩; change a ≤ 1; linarith
      · exact ⟨le_rfl, zero_le_one⟩
      · refine ⟨hb, ?_⟩; change b ≤ 1; linarith
    refine ⟨hmem, ?_⟩
    rw [← hcomb, barycentricCoord_def]
    exact ((simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ 1) hw_sum)

/-- Opposite face `2` of `fanCellTriangle hpoly hxc i` equals radial edge
`segment ℝ xc (poly i)`. -/
theorem simplexFace_two_eq_segment
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    simplexFace (fanCellTriangle hpoly hxc i) 2 = segment ℝ xc (poly i) := by
  let T := fanCellTriangle hpoly hxc i
  ext x; constructor
  · intro hx
    simpa [T, fanCellTriangle_points_zero, fanCellTriangle_points_one] using
      mem_simplexFace_iff_segment_aux T 2 0 1 (by decide) (by decide) (by decide) x hx
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let w : Fin 3 → ℝ := ![a, b, 0]
    have hw_sum : ∑ k : Fin 3, w k = 1 := by simp [Fin.sum_univ_three, w, hab]
    have hcomb : Finset.univ.affineCombination ℝ T.points w = a • xc + b • poly i := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      simp [w, T, fanCellTriangle_points_zero, fanCellTriangle_points_one]
    have hmem : a • xc + b • poly i ∈ T.closedInterior := by
      rw [← hcomb, T.affineCombination_mem_closedInterior_iff hw_sum]
      intro k; fin_cases k
      · refine ⟨ha, ?_⟩; change a ≤ 1; linarith
      · refine ⟨hb, ?_⟩; change b ≤ 1; linarith
      · exact ⟨le_rfl, zero_le_one⟩
    refine ⟨hmem, ?_⟩
    rw [← hcomb, barycentricCoord_def]
    exact ((simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ 2) hw_sum)

/-- Adjacent radial faces `simplexFace (T i) 1` and `simplexFace (T (finRotate n i)) 2` coincide. -/
theorem simplexFace_one_eq_two_rotate
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    simplexFace (fanCellTriangle hpoly hxc i) 1 =
      simplexFace (fanCellTriangle hpoly hxc (finRotate n i)) 2 := by
  rw [simplexFace_one_eq_segment, simplexFace_two_eq_segment]

end FanTriangulation

end Papers.arxiv_2510_13021

end
