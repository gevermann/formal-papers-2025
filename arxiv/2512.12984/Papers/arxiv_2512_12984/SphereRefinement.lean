module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayin Lu, Ying Jiang, Yumeng He, Yin Yang,
   Chenfanfu Jiang, "VoroLight: Learning Voronoi Surface Meshes via Sphere Intersection",
   arXiv:2512.12984 (v1), https://arxiv.org/abs/2512.12984. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RadicalLine.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.Centroid
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import PaperLib.Geometry.Euclidean.RadicalLine.Intersection

/-!
# Stage II of VoroLight: Surface Sphere Refinement

This module formalizes Stage II (surface sphere refinement) of *VoroLight* on
`EuclideanSpace ℝ (Fin 3)`:

- **Symmetric face intersection points**: the symmetric pair
  $\bm{p}_f^{(1)} = \bm{c}_f + \delta_f \bm{n}_f$ (`faceIntersectionPos`) and
  $\bm{p}_f^{(2)} = \bm{c}_f - \delta_f \bm{n}_f$ (`faceIntersectionNeg`), indexed via
  `faceIntersectionPoint`, midpoint symmetry (`midpoint_faceIntersection`), distinctness
  (`faceIntersectionPos_ne_neg`), and perpendicular bisector plane characterization
  (`dist_faceIntersection_eq_iff`).
- **Power distance, face-sphere mesh, and sphere losses**: Euclidean power distance
  `powerDist` coinciding with `EuclideanGeometry.Sphere.power` (`powerDist_eq_sphere_power`),
  default exclusion safety margin `defaultExclusionMargin`, the `FaceSphereMesh` structure,
  incident sphere intersection loss `FaceSphereMesh.intersectionLoss`, non-incident sphere
  exclusion loss `FaceSphereMesh.exclusionLoss`, combined sphere loss
  `FaceSphereMesh.sphereLoss`, nonnegativity, and zero-loss characterizations
  (`FaceSphereMesh.intersectionLoss_eq_zero_iff`, `FaceSphereMesh.exclusionLoss_eq_zero_iff`,
  `FaceSphereMesh.sphereLoss_eq_zero_iff`).
- **Voronoi surface reconstruction**: when `intersectionLoss = 0` and `exclusionLoss m = 0` with
  `0 < m`, every incident vertex center lies in the closed Voronoi cell of both face
  intersection points (`mem_voronoiCell_intersectionSiteSet_of_sphereLoss_eq_zero`), the pair
  `(\bm{p}_f^{(1)}, \bm{p}_f^{(2)})` forms a Delaunay pair when `faceVerts f` is nonempty,
  `δ_f ≠ 0`, and `‖n_f‖ = 1` (`isDelaunayPair_faceIntersection_of_sphereLoss_eq_zero`), and the
  convex hull of incident face vertices lies inside both the shared Voronoi face and the face
  supporting plane (`convexHull_faceVerts_subset_voronoiFace`,
  `voronoiFace_subset_facePlane`).
- **Polygon coplanarity rigidity vs. triangle-face three-sphere realizability**: forcing all
  incident sphere centers onto a common plane when both face intersection points have zero power
  distance (`coplanar_of_powerDist_faceIntersection_eq_zero`), explicit non-coplanar
  quadrilateral infeasibility (`exists_noncoplanar_quad_no_zero_intersectionLoss`), centroid-based
  sub-triangle subdivision (`subTriangleVertices`), radical-line three-sphere intersection bridge
  (`three_sphere_radicalLine_inter_eq_pair`), and universal exact solvability on non-degenerate
  triangle faces (`exists_triangle_faceSphere_exact_solution`,
  `exists_triangle_centroid_faceSphere_exact_solution`).

## Main declarations

- `Papers.arxiv_2512_12984.faceIntersectionPos`,
  `Papers.arxiv_2512_12984.faceIntersectionNeg`,
  `Papers.arxiv_2512_12984.faceIntersectionPoint`,
  `Papers.arxiv_2512_12984.midpoint_faceIntersection`,
  `Papers.arxiv_2512_12984.faceIntersectionPos_ne_neg`,
  `Papers.arxiv_2512_12984.dist_faceIntersection_eq_iff`
- `Papers.arxiv_2512_12984.powerDist`,
  `Papers.arxiv_2512_12984.powerDist_eq_sphere_power`,
  `Papers.arxiv_2512_12984.defaultExclusionMargin`,
  `Papers.arxiv_2512_12984.defaultExclusionMargin_pos`,
  `Papers.arxiv_2512_12984.FaceSphereMesh`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.intersectionPairsCount`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.intersectionLoss`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.exclusionViolations`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.exclusionLoss`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.sphereLoss`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.intersectionLoss_nonneg`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.exclusionLoss_nonneg`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.sphereLoss_nonneg`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.intersectionLoss_eq_zero_iff`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.exclusionLoss_eq_zero_iff`,
  `Papers.arxiv_2512_12984.FaceSphereMesh.sphereLoss_eq_zero_iff`
- `Papers.arxiv_2512_12984.FaceSphereMesh.intersectionSiteSet`,
  `Papers.arxiv_2512_12984.mem_voronoiCell_intersectionSiteSet_of_sphereLoss_eq_zero`,
  `Papers.arxiv_2512_12984.isDelaunayPair_faceIntersection_of_sphereLoss_eq_zero`,
  `Papers.arxiv_2512_12984.convexHull_faceVerts_subset_voronoiFace`,
  `Papers.arxiv_2512_12984.voronoiFace_subset_facePlane`
- `Papers.arxiv_2512_12984.coplanar_of_powerDist_faceIntersection_eq_zero`,
  `Papers.arxiv_2512_12984.exists_noncoplanar_quad_no_zero_intersectionLoss`,
  `Papers.arxiv_2512_12984.subTriangleVertices`,
  `Papers.arxiv_2512_12984.three_sphere_radicalLine_inter_eq_pair`,
  `Papers.arxiv_2512_12984.exists_triangle_faceSphere_exact_solution`,
  `Papers.arxiv_2512_12984.exists_triangle_centroid_faceSphere_exact_solution`,
  `Papers.arxiv_2512_12984.triangleFaceMesh_sphereLoss_eq_zero_witness`

## Source correspondence

- `sec/3_method.tex`

## Formalization Notes

None.
-/

public section

namespace EuclideanGeometry.Sphere
export PaperLib.EuclideanGeometry.Sphere (radicalCenter radicalLine)
end EuclideanGeometry.Sphere

open scoped Affine EuclideanSpace Real RealInnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2512_12984

/-! ### Private Geometric Helpers -/

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl

private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl

private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma fin3_vec_eq {α : Type*} (c : Fin 3 → α) : ![c 0, c 1, c 2] = c := by
  ext i
  fin_cases i <;> rfl

private lemma set_range_fin3 {α : Type*} (c : Fin 3 → α) :
    Set.range c = ({c 0, c 1, c 2} : Set α) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma sum_pos_of_exists_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hex : ∃ i ∈ s, 0 < f i) : 0 < ∑ i ∈ s, f i := by
  obtain ⟨i₀, hi₀, hpos⟩ := hex
  have hle : f i₀ ≤ ∑ i ∈ s, f i := Finset.single_le_sum hf hi₀
  linarith

/-! ### 1. Symmetric Face Intersection Points -/

/-- Positive symmetric intersection point $\bm{p}_f^{(1)} = \bm{c}_f + \delta_f \bm{n}_f$
associated with a face of centroid $\bm{c}_f$, unit normal $\bm{n}_f$, and offset $\delta_f$. -/
def faceIntersectionPos (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c_f + δ_f • n_f

/-- Definitional unfolding of `faceIntersectionPos`. -/
lemma faceIntersectionPos_def (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) :
    faceIntersectionPos c_f n_f δ_f = c_f + δ_f • n_f := by
  rfl

/-- Negative symmetric intersection point $\bm{p}_f^{(2)} = \bm{c}_f - \delta_f \bm{n}_f$
associated with a face of centroid $\bm{c}_f$, unit normal $\bm{n}_f$, and offset $\delta_f$. -/
def faceIntersectionNeg (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c_f - δ_f • n_f

/-- Definitional unfolding of `faceIntersectionNeg`. -/
lemma faceIntersectionNeg_def (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) :
    faceIntersectionNeg c_f n_f δ_f = c_f - δ_f • n_f := by
  rfl

/-- Indexed pair of symmetric face intersection points $\bm{p}_f^{(1)}$ (`k = 0`) and
$\bm{p}_f^{(2)}$ (`k = 1`). -/
def faceIntersectionPoint (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => faceIntersectionPos c_f n_f δ_f
  | ⟨1, _⟩ => faceIntersectionNeg c_f n_f δ_f

/-- Definitional unfolding of `faceIntersectionPoint`. -/
lemma faceIntersectionPoint_def (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) (k : Fin 2) :
    faceIntersectionPoint c_f n_f δ_f k =
      if k = 0 then faceIntersectionPos c_f n_f δ_f else faceIntersectionNeg c_f n_f δ_f := by
  fin_cases k <;> rfl

/-- Evaluation of `faceIntersectionPoint` at index `0`. -/
@[simp, grind =]
lemma faceIntersectionPoint_zero (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) :
    faceIntersectionPoint c_f n_f δ_f 0 = faceIntersectionPos c_f n_f δ_f := by
  rfl

/-- Evaluation of `faceIntersectionPoint` at index `1`. -/
@[simp, grind =]
lemma faceIntersectionPoint_one (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) :
    faceIntersectionPoint c_f n_f δ_f 1 = faceIntersectionNeg c_f n_f δ_f := by
  rfl

/-- The midpoint of `faceIntersectionPos c_f n_f δ_f` and `faceIntersectionNeg c_f n_f δ_f`
equals the face centroid `c_f`. -/
@[simp, grind =]
theorem midpoint_faceIntersection (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) :
    midpoint ℝ (faceIntersectionPos c_f n_f δ_f) (faceIntersectionNeg c_f n_f δ_f) = c_f := by
  rw [faceIntersectionPos_def, faceIntersectionNeg_def, midpoint_eq_smul_add, invOf_eq_inv]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- When `δ_f ≠ 0` and `n_f ≠ 0`, the two symmetric face intersection points
`faceIntersectionPos c_f n_f δ_f` and `faceIntersectionNeg c_f n_f δ_f` are distinct. -/
theorem faceIntersectionPos_ne_neg {c_f n_f : EuclideanSpace ℝ (Fin 3)} {δ_f : ℝ}
    (hδ : δ_f ≠ 0) (hn : n_f ≠ 0) :
    faceIntersectionPos c_f n_f δ_f ≠ faceIntersectionNeg c_f n_f δ_f := by
  rw [faceIntersectionPos_def, faceIntersectionNeg_def, ne_eq, ← sub_eq_zero]
  have hsub : (c_f + δ_f • n_f) - (c_f - δ_f • n_f) = (2 * δ_f) • n_f := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsub]
  exact smul_ne_zero (mul_ne_zero two_ne_zero hδ) hn

/-- Perpendicular bisector plane characterization: when `δ_f ≠ 0` and `‖n_f‖ = 1`, a point
`x : EuclideanSpace ℝ (Fin 3)` is equidistant from `faceIntersectionPos c_f n_f δ_f` and
`faceIntersectionNeg c_f n_f δ_f` if and only if `⟪x - c_f, n_f⟫ = 0`. -/
theorem dist_faceIntersection_eq_iff {c_f n_f : EuclideanSpace ℝ (Fin 3)} {δ_f : ℝ}
    (hδ : δ_f ≠ 0) (hn : ‖n_f‖ = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    dist x (faceIntersectionPos c_f n_f δ_f) = dist x (faceIntersectionNeg c_f n_f δ_f) ↔
      ⟪x - c_f, n_f⟫ = 0 := by
  have hn_pos : 0 < ‖n_f‖ := by rw [hn]; exact one_pos
  rw [faceIntersectionPos_def, faceIntersectionNeg_def, dist_eq_norm, dist_eq_norm]
  have hpos : x - (c_f + δ_f • n_f) = (x - c_f) - δ_f • n_f := sub_add_eq_sub_sub _ _ _
  have hneg : x - (c_f - δ_f • n_f) = (x - c_f) + δ_f • n_f := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
  rw [hpos, hneg]
  have hsq : ‖(x - c_f) - δ_f • n_f‖ = ‖(x - c_f) + δ_f • n_f‖ ↔
      ‖(x - c_f) - δ_f • n_f‖ ^ 2 = ‖(x - c_f) + δ_f • n_f‖ ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by
      nlinarith [norm_nonneg ((x - c_f) - δ_f • n_f), norm_nonneg ((x - c_f) + δ_f • n_f)]⟩
  rw [hsq, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right]
  constructor
  · intro h
    have hmul : δ_f * ⟪x - c_f, n_f⟫ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hδ
  · intro h
    rw [h, mul_zero]
    ring

/-! ### 2. Power Distance, Face-Sphere Mesh Structure, and Sphere Losses -/

/-- Power distance $g(\bm{p}, \bm{c}, r) = \|\bm{p} - \bm{c}\|^2 - r^2$ from point $\bm{p}$ to
the sphere with center $\bm{c}$ and radius $r$. -/
noncomputable def powerDist (p c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : ℝ :=
  ‖p - c‖ ^ 2 - r ^ 2

/-- Definitional unfolding of `powerDist`. -/
lemma powerDist_def (p c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    powerDist p c r = ‖p - c‖ ^ 2 - r ^ 2 := by
  rfl

/-- Agreement of `powerDist p c r` with Mathlib's `EuclideanGeometry.Sphere.power`. -/
@[simp, grind =]
theorem powerDist_eq_sphere_power (p c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    powerDist p c r = (EuclideanGeometry.Sphere.mk c r).power p := by
  rw [powerDist_def, EuclideanGeometry.Sphere.power, dist_eq_norm]

/-- Zero power distance characterization in terms of squared Euclidean distance. -/
lemma powerDist_eq_zero_iff_sq (p c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    powerDist p c r = 0 ↔ dist c p ^ 2 = r ^ 2 := by
  rw [powerDist_def, dist_comm, dist_eq_norm, sub_eq_zero]

/-- Lower bound on power distance in terms of squared Euclidean distance. -/
lemma le_powerDist_iff_sq (p c : EuclideanSpace ℝ (Fin 3)) (r m : ℝ) :
    m ≤ powerDist p c r ↔ r ^ 2 + m ≤ dist c p ^ 2 := by
  rw [powerDist_def, dist_comm, dist_eq_norm]
  constructor <;> intro h <;> linarith

/-- Default safety margin $m = 10^{-13}$ in the non-incident sphere exclusion loss. -/
noncomputable def defaultExclusionMargin : ℝ := (10 : ℝ) ^ (-13 : ℤ)

/-- Definitional unfolding of `defaultExclusionMargin`. -/
lemma defaultExclusionMargin_def : defaultExclusionMargin = (10 : ℝ) ^ (-13 : ℤ) := by
  rfl

/-- Strict positivity of `defaultExclusionMargin`. -/
theorem defaultExclusionMargin_pos : 0 < defaultExclusionMargin := by
  rw [defaultExclusionMargin_def]
  positivity

/-- Geometric data of a surface mesh equipped with trainable vertex spheres $S_v = (\bm{c}_v, r_v)$
and per-face centroids $\bm{c}_f$, unit normals $\bm{n}_f$, and normal offsets $\delta_f$. -/
@[ext]
structure FaceSphereMesh (V F : Type*) [Fintype V] [Fintype F] [DecidableEq V] where
  /-- Incident vertex set $V(f)$ for each surface face $f$. -/
  faceVerts : F → Finset V
  /-- Face centroid $\bm{c}_f$. -/
  faceCentroid : F → EuclideanSpace ℝ (Fin 3)
  /-- Face normal $\bm{n}_f$. -/
  faceNormal : F → EuclideanSpace ℝ (Fin 3)
  /-- Face normal offset $\delta_f$. -/
  faceOffset : F → ℝ
  /-- Sphere center $\bm{c}_v$ attached to vertex $v$. -/
  sphereCenter : V → EuclideanSpace ℝ (Fin 3)
  /-- Sphere radius $r_v$ attached to vertex $v$. -/
  sphereRadius : V → ℝ

namespace FaceSphereMesh

section MeshLosses

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]

/-- Symmetric intersection point $\bm{p}_f^{(k)}$ ($k \in \mathrm{Fin}\,2$) of face $f$. -/
def intersectionPoint (M : FaceSphereMesh V F) (f : F) (k : Fin 2) :
    EuclideanSpace ℝ (Fin 3) :=
  faceIntersectionPoint (M.faceCentroid f) (M.faceNormal f) (M.faceOffset f) k

/-- Definitional unfolding of `FaceSphereMesh.intersectionPoint`. -/
lemma intersectionPoint_def (M : FaceSphereMesh V F) (f : F) (k : Fin 2) :
    M.intersectionPoint f k =
      faceIntersectionPoint (M.faceCentroid f) (M.faceNormal f) (M.faceOffset f) k := by
  rfl

/-- Evaluation of `M.intersectionPoint f` at `0`. -/
@[simp, grind =]
lemma intersectionPoint_zero (M : FaceSphereMesh V F) (f : F) :
    M.intersectionPoint f 0 =
      faceIntersectionPos (M.faceCentroid f) (M.faceNormal f) (M.faceOffset f) := by
  rfl

/-- Evaluation of `M.intersectionPoint f` at `1`. -/
@[simp, grind =]
lemma intersectionPoint_one (M : FaceSphereMesh V F) (f : F) :
    M.intersectionPoint f 1 =
      faceIntersectionNeg (M.faceCentroid f) (M.faceNormal f) (M.faceOffset f) := by
  rfl

/-- Total count $N_{\mathrm{pairs}} = \sum_f |V(f)|$ of face-vertex incidence pairs. -/
def intersectionPairsCount (M : FaceSphereMesh V F) : ℕ :=
  ∑ f : F, (M.faceVerts f).card

/-- Definitional unfolding of `FaceSphereMesh.intersectionPairsCount`. -/
lemma intersectionPairsCount_def (M : FaceSphereMesh V F) :
    M.intersectionPairsCount = ∑ f : F, (M.faceVerts f).card := by
  rfl

/-- Incident sphere intersection loss
$\mathcal{L}_{\mathrm{int}} = \frac{1}{2 N_{\mathrm{pairs}}} \sum_f \sum_{v \in V(f)} \sum_{k}
g(\bm{p}_f^{(k)}, \bm{c}_v, r_v)^2$. -/
noncomputable def intersectionLoss (M : FaceSphereMesh V F) : ℝ :=
  (2 * (M.intersectionPairsCount : ℝ))⁻¹ *
    ∑ f : F, ∑ v ∈ M.faceVerts f, ∑ k : Fin 2,
      (powerDist (M.intersectionPoint f k) (M.sphereCenter v) (M.sphereRadius v)) ^ 2

/-- Definitional unfolding of `FaceSphereMesh.intersectionLoss`. -/
lemma intersectionLoss_def (M : FaceSphereMesh V F) :
    M.intersectionLoss =
      (2 * (M.intersectionPairsCount : ℝ))⁻¹ *
        ∑ f : F, ∑ v ∈ M.faceVerts f, ∑ k : Fin 2,
          (powerDist (M.intersectionPoint f k) (M.sphereCenter v) (M.sphereRadius v)) ^ 2 := by
  rfl

/-- Finset of violating triples $(f, v, k)$ with $v \notin V(f)$ and
$g(\bm{p}_f^{(k)}, \bm{c}_v, r_v) < m$. -/
noncomputable def exclusionViolations (M : FaceSphereMesh V F) (m : ℝ) :
    Finset (F × V × Fin 2) := by
  classical
  exact Finset.univ.filter fun fvk ↦
    fvk.2.1 ∉ M.faceVerts fvk.1 ∧
      powerDist (M.intersectionPoint fvk.1 fvk.2.2)
        (M.sphereCenter fvk.2.1) (M.sphereRadius fvk.2.1) < m

/-- Membership characterization for `FaceSphereMesh.exclusionViolations`. -/
@[simp, grind =]
lemma mem_exclusionViolations_iff (M : FaceSphereMesh V F) (m : ℝ) (f : F) (v : V) (k : Fin 2) :
    (f, v, k) ∈ M.exclusionViolations m ↔
      v ∉ M.faceVerts f ∧
        powerDist (M.intersectionPoint f k) (M.sphereCenter v) (M.sphereRadius v) < m := by
  classical
  simp [exclusionViolations]

/-- Non-incident sphere exclusion loss
$\mathcal{L}_{\mathrm{excl}} = \frac{1}{N_{\mathrm{viol}}} \sum_f \sum_{v \notin V(f)} \sum_k
[\max(0, m - g(\bm{p}_f^{(k)}, \bm{c}_v, r_v))]^2$. -/
noncomputable def exclusionLoss (M : FaceSphereMesh V F) (m : ℝ) : ℝ :=
  ((M.exclusionViolations m).card : ℝ)⁻¹ *
    ∑ f : F, ∑ v ∈ Finset.univ.filter (· ∉ M.faceVerts f), ∑ k : Fin 2,
      (max 0 (m - powerDist (M.intersectionPoint f k)
        (M.sphereCenter v) (M.sphereRadius v))) ^ 2

/-- Definitional unfolding of `FaceSphereMesh.exclusionLoss`. -/
lemma exclusionLoss_def (M : FaceSphereMesh V F) (m : ℝ) :
    M.exclusionLoss m =
      ((M.exclusionViolations m).card : ℝ)⁻¹ *
        ∑ f : F, ∑ v ∈ Finset.univ.filter (· ∉ M.faceVerts f), ∑ k : Fin 2,
          (max 0 (m - powerDist (M.intersectionPoint f k)
            (M.sphereCenter v) (M.sphereRadius v))) ^ 2 := by
  rfl

/-- Combined Stage II sphere loss $\mathcal{L}_{\mathrm{sphere}} =
\mathcal{L}_{\mathrm{int}} + \mathcal{L}_{\mathrm{excl}}$. -/
noncomputable def sphereLoss (M : FaceSphereMesh V F) (m : ℝ) : ℝ :=
  M.intersectionLoss + M.exclusionLoss m

/-- Definitional unfolding of `FaceSphereMesh.sphereLoss`. -/
lemma sphereLoss_def (M : FaceSphereMesh V F) (m : ℝ) :
    M.sphereLoss m = M.intersectionLoss + M.exclusionLoss m := by
  rfl

/-- Nonnegativity of `FaceSphereMesh.intersectionLoss`. -/
theorem intersectionLoss_nonneg (M : FaceSphereMesh V F) : 0 ≤ M.intersectionLoss := by
  rw [intersectionLoss_def]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `FaceSphereMesh.exclusionLoss`. -/
theorem exclusionLoss_nonneg (M : FaceSphereMesh V F) (m : ℝ) : 0 ≤ M.exclusionLoss m := by
  rw [exclusionLoss_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `FaceSphereMesh.sphereLoss`. -/
theorem sphereLoss_nonneg (M : FaceSphereMesh V F) (m : ℝ) : 0 ≤ M.sphereLoss m :=
  add_nonneg M.intersectionLoss_nonneg (M.exclusionLoss_nonneg m)

/-- When `0 < M.intersectionPairsCount`, `M.intersectionLoss` vanishes if and only if every
incident vertex sphere passes through both symmetric intersection points of the face. -/
theorem intersectionLoss_eq_zero_iff (M : FaceSphereMesh V F)
    (hpairs : 0 < M.intersectionPairsCount) :
    M.intersectionLoss = 0 ↔
      ∀ f : F, ∀ v ∈ M.faceVerts f, ∀ k : Fin 2,
        powerDist (M.intersectionPoint f k) (M.sphereCenter v) (M.sphereRadius v) = 0 := by
  have hne : (2 * (M.intersectionPairsCount : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hpairs.ne'))
  rw [intersectionLoss_def, mul_eq_zero, or_iff_right hne]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall_congr' fun f ↦ ?_
  simp only [Finset.mem_univ, forall_true_left]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun v _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

/-- Unconditional zero-loss characterization for `M.exclusionLoss m` (valid even when
`N_viol = 0`): `M.exclusionLoss m = 0` if and only if every non-incident sphere satisfies
$m \le g(\bm{p}_f^{(k)}, \bm{c}_v, r_v)$ at both face intersection points. -/
theorem exclusionLoss_eq_zero_iff (M : FaceSphereMesh V F) (m : ℝ) :
    M.exclusionLoss m = 0 ↔
      ∀ f : F, ∀ v : V, v ∉ M.faceVerts f → ∀ k : Fin 2,
        m ≤ powerDist (M.intersectionPoint f k) (M.sphereCenter v) (M.sphereRadius v) := by
  by_cases hzero : (M.exclusionViolations m).card = 0
  · have hemp : M.exclusionViolations m = ∅ := Finset.card_eq_zero.mp hzero
    have hall : ∀ f : F, ∀ v : V, v ∉ M.faceVerts f → ∀ k : Fin 2,
        m ≤ powerDist (M.intersectionPoint f k) (M.sphereCenter v) (M.sphereRadius v) := by
      intro f v hv k
      by_contra hlt
      have hmem : (f, v, k) ∈ M.exclusionViolations m :=
        (M.mem_exclusionViolations_iff m f v k).mpr ⟨hv, not_le.mp hlt⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    have hloss : M.exclusionLoss m = 0 := by
      rw [exclusionLoss_def, hzero, Nat.cast_zero, inv_zero, zero_mul]
    exact iff_of_true hloss hall
  · have hpos : 0 < (M.exclusionViolations m).card := Nat.pos_of_ne_zero hzero
    obtain ⟨⟨f₀, v₀, k₀⟩, hmem₀⟩ := Finset.card_pos.mp hpos
    rw [M.mem_exclusionViolations_iff] at hmem₀
    rcases hmem₀ with ⟨hv₀, hlt₀⟩
    have hsub : 0 < m - powerDist (M.intersectionPoint f₀ k₀)
        (M.sphereCenter v₀) (M.sphereRadius v₀) := sub_pos.mpr hlt₀
    have hterm : 0 < (max 0 (m - powerDist (M.intersectionPoint f₀ k₀)
        (M.sphereCenter v₀) (M.sphereRadius v₀))) ^ 2 := by
      rw [max_eq_right hsub.le]
      exact sq_pos_of_pos hsub
    have hsum_pos : 0 < ∑ f : F, ∑ v ∈ Finset.univ.filter (· ∉ M.faceVerts f), ∑ k : Fin 2,
        (max 0 (m - powerDist (M.intersectionPoint f k)
          (M.sphereCenter v) (M.sphereRadius v))) ^ 2 := by
      refine sum_pos_of_exists_pos
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨f₀, Finset.mem_univ f₀,
          sum_pos_of_exists_pos (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩,
              sum_pos_of_exists_pos (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, hterm⟩⟩⟩
    have hloss_pos : 0 < M.exclusionLoss m := by
      rw [exclusionLoss_def]
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hpos)) hsum_pos
    exact iff_of_false hloss_pos.ne' fun hall ↦ not_le.mpr hlt₀ (hall f₀ v₀ hv₀ k₀)

/-- Decomposition of zero combined sphere loss into zero intersection and exclusion losses. -/
theorem sphereLoss_eq_zero_iff (M : FaceSphereMesh V F) (m : ℝ) :
    M.sphereLoss m = 0 ↔ M.intersectionLoss = 0 ∧ M.exclusionLoss m = 0 := by
  rw [sphereLoss_def,
    add_eq_zero_iff_of_nonneg M.intersectionLoss_nonneg (M.exclusionLoss_nonneg m)]

/-- Equivalence of zero combined sphere loss with exact incident sphere intersection and strict
margin separation for all non-incident spheres. -/
theorem sphereLoss_eq_zero_iff_powerDist (M : FaceSphereMesh V F)
    (hpairs : 0 < M.intersectionPairsCount) (m : ℝ) :
    M.sphereLoss m = 0 ↔
      (∀ f : F, ∀ v ∈ M.faceVerts f, ∀ k : Fin 2,
        powerDist (M.intersectionPoint f k) (M.sphereCenter v) (M.sphereRadius v) = 0) ∧
      (∀ f : F, ∀ v : V, v ∉ M.faceVerts f → ∀ k : Fin 2,
        m ≤ powerDist (M.intersectionPoint f k) (M.sphereCenter v) (M.sphereRadius v)) := by
  rw [M.sphereLoss_eq_zero_iff m, M.intersectionLoss_eq_zero_iff hpairs,
    M.exclusionLoss_eq_zero_iff m]

end MeshLosses

/-! ### 3. Voronoi Surface Reconstruction from Zero Sphere Loss -/

section VoronoiReconstruction

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]

/-- Site set $\mathcal{P} = \{\bm{p}_f^{(k)} : f \in F,\; k \in \mathrm{Fin}\,2\}$ of all
symmetric face intersection points of `M`. -/
def intersectionSiteSet (M : FaceSphereMesh V F) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range (fun fk : F × Fin 2 ↦ M.intersectionPoint fk.1 fk.2)

/-- Definitional unfolding of `FaceSphereMesh.intersectionSiteSet`. -/
lemma intersectionSiteSet_def (M : FaceSphereMesh V F) :
    M.intersectionSiteSet = Set.range (fun fk : F × Fin 2 ↦ M.intersectionPoint fk.1 fk.2) := by
  rfl

/-- Every symmetric face intersection point `M.intersectionPoint f k` belongs to
`M.intersectionSiteSet`. -/
@[simp]
lemma intersectionPoint_mem_intersectionSiteSet (M : FaceSphereMesh V F) (f : F) (k : Fin 2) :
    M.intersectionPoint f k ∈ M.intersectionSiteSet :=
  ⟨(f, k), rfl⟩

private lemma intersectionPairsCount_pos_of_mem {M : FaceSphereMesh V F} {f : F} {v : V}
    (hv : v ∈ M.faceVerts f) : 0 < M.intersectionPairsCount := by
  have hcard : 0 < (M.faceVerts f).card := Finset.card_pos.mpr ⟨v, hv⟩
  have hle : (M.faceVerts f).card ≤ M.intersectionPairsCount :=
    Finset.single_le_sum (f := fun f' ↦ (M.faceVerts f').card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ f)
  exact lt_of_lt_of_le hcard hle

end VoronoiReconstruction

end FaceSphereMesh

section VoronoiTheorems

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]

/-- When `M.intersectionLoss = 0` and `M.exclusionLoss m = 0` with `0 < m`, every vertex sphere
center `M.sphereCenter v` incident to face `f` belongs to the closed Voronoi cell of both
symmetric intersection points `M.intersectionPoint f k` (`k : Fin 2`) relative to
`M.intersectionSiteSet`. -/
theorem mem_voronoiCell_intersectionSiteSet_of_sphereLoss_eq_zero
    (M : FaceSphereMesh V F) {m : ℝ} (hint : M.intersectionLoss = 0)
    (hexcl : M.exclusionLoss m = 0) (hm : 0 < m)
    {f : F} {v : V} (hv : v ∈ M.faceVerts f) (k : Fin 2) :
    M.sphereCenter v ∈ Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f k) := by
  have hpairs : 0 < M.intersectionPairsCount :=
    FaceSphereMesh.intersectionPairsCount_pos_of_mem hv
  have hint_all := (M.intersectionLoss_eq_zero_iff hpairs).mp hint
  have hexcl_all := (M.exclusionLoss_eq_zero_iff m).mp hexcl
  rw [Metric.mem_voronoiCell_iff]
  rintro z ⟨⟨f', k'⟩, rfl⟩
  have hfk_sq :
      dist (M.sphereCenter v) (M.intersectionPoint f k) ^ 2 = (M.sphereRadius v) ^ 2 :=
    (powerDist_eq_zero_iff_sq _ _ _).mp (hint_all f v hv k)
  have hsq_le :
      dist (M.sphereCenter v) (M.intersectionPoint f k) ^ 2 ≤
        dist (M.sphereCenter v) (M.intersectionPoint f' k') ^ 2 := by
    by_cases hv' : v ∈ M.faceVerts f'
    · have hf'k'_sq :
          dist (M.sphereCenter v) (M.intersectionPoint f' k') ^ 2 = (M.sphereRadius v) ^ 2 :=
        (powerDist_eq_zero_iff_sq _ _ _).mp (hint_all f' v hv' k')
      linarith
    · have hf'k'_le :
          (M.sphereRadius v) ^ 2 + m ≤
            dist (M.sphereCenter v) (M.intersectionPoint f' k') ^ 2 :=
        (le_powerDist_iff_sq _ _ _ _).mp (hexcl_all f' v hv' k')
      linarith
  exact le_of_sq_le_sq hsq_le dist_nonneg

/-- Under zero sphere loss with `0 < m`, every incident vertex center `M.sphereCenter v` lies on
the Voronoi bisector face shared by `M.intersectionPoint f 0` and `M.intersectionPoint f 1`. -/
theorem mem_inter_voronoiCell_intersectionSiteSet_of_sphereLoss_eq_zero
    (M : FaceSphereMesh V F) {m : ℝ} (hint : M.intersectionLoss = 0)
    (hexcl : M.exclusionLoss m = 0) (hm : 0 < m)
    {f : F} {v : V} (hv : v ∈ M.faceVerts f) :
    M.sphereCenter v ∈
      Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 0) ∩
        Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 1) :=
  ⟨mem_voronoiCell_intersectionSiteSet_of_sphereLoss_eq_zero M hint hexcl hm hv 0,
   mem_voronoiCell_intersectionSiteSet_of_sphereLoss_eq_zero M hint hexcl hm hv 1⟩

/-- When `M.intersectionLoss = 0` and `M.exclusionLoss m = 0` with `0 < m`, for any face `f` with
`(M.faceVerts f).Nonempty`, `M.faceOffset f ≠ 0`, and `‖M.faceNormal f‖ = 1`, the two symmetric
face intersection points form a Delaunay pair relative to `M.intersectionSiteSet`. -/
theorem isDelaunayPair_faceIntersection_of_sphereLoss_eq_zero
    (M : FaceSphereMesh V F) {m : ℝ} (hint : M.intersectionLoss = 0)
    (hexcl : M.exclusionLoss m = 0) (hm : 0 < m)
    {f : F} (hne : (M.faceVerts f).Nonempty)
    (hδ : M.faceOffset f ≠ 0) (hn : ‖M.faceNormal f‖ = 1) :
    Metric.IsDelaunayPair M.intersectionSiteSet
      (M.intersectionPoint f 0) (M.intersectionPoint f 1) := by
  rw [Metric.isDelaunayPair_iff]
  have hn_ne : M.faceNormal f ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  obtain ⟨v, hv⟩ := hne
  refine ⟨M.intersectionPoint_mem_intersectionSiteSet f 0,
    M.intersectionPoint_mem_intersectionSiteSet f 1, ?_, M.sphereCenter v,
    mem_inter_voronoiCell_intersectionSiteSet_of_sphereLoss_eq_zero M hint hexcl hm hv⟩
  rw [M.intersectionPoint_zero, M.intersectionPoint_one]
  exact faceIntersectionPos_ne_neg hδ hn_ne

/-- By convexity of Voronoi cells, under zero sphere loss with `0 < m`, the entire convex hull of
the incident sphere centers of face `f` is contained in the Voronoi face separating
`M.intersectionPoint f 0` and `M.intersectionPoint f 1`. -/
theorem convexHull_faceVerts_subset_voronoiFace
    (M : FaceSphereMesh V F) {m : ℝ} (hint : M.intersectionLoss = 0)
    (hexcl : M.exclusionLoss m = 0) (hm : 0 < m) (f : F) :
    convexHull ℝ (M.sphereCenter '' (M.faceVerts f : Set V)) ⊆
      Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 0) ∩
        Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 1) := by
  refine convexHull_min ?_ ((Metric.convex_voronoiCell _ _).inter (Metric.convex_voronoiCell _ _))
  rintro _ ⟨v, hv, rfl⟩
  exact mem_inter_voronoiCell_intersectionSiteSet_of_sphereLoss_eq_zero M hint hexcl hm hv

/-- Whenever `M.faceOffset f ≠ 0` and `‖M.faceNormal f‖ = 1`, the Voronoi face shared by
`M.intersectionPoint f 0` and `M.intersectionPoint f 1` lies inside the face supporting plane
`{x | ⟪x - M.faceCentroid f, M.faceNormal f⟫ = 0}`. -/
theorem voronoiFace_subset_facePlane (M : FaceSphereMesh V F) {f : F}
    (hδ : M.faceOffset f ≠ 0) (hn : ‖M.faceNormal f‖ = 1) :
    Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 0) ∩
        Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 1) ⊆
      {x | ⟪x - M.faceCentroid f, M.faceNormal f⟫ = 0} := by
  intro x ⟨hx0, hx1⟩
  have hle01 : dist x (M.intersectionPoint f 0) ≤ dist x (M.intersectionPoint f 1) :=
    (Metric.mem_voronoiCell_iff.mp hx0) _ (M.intersectionPoint_mem_intersectionSiteSet f 1)
  have hle10 : dist x (M.intersectionPoint f 1) ≤ dist x (M.intersectionPoint f 0) :=
    (Metric.mem_voronoiCell_iff.mp hx1) _ (M.intersectionPoint_mem_intersectionSiteSet f 0)
  have heq : dist x (M.intersectionPoint f 0) = dist x (M.intersectionPoint f 1) :=
    le_antisymm hle01 hle10
  rw [M.intersectionPoint_zero, M.intersectionPoint_one] at heq
  exact (dist_faceIntersection_eq_iff hδ hn x).mp heq

/-- Under zero sphere loss with `0 < m`, `M.faceOffset f ≠ 0`, and `‖M.faceNormal f‖ = 1`, the
convex hull of the incident sphere centers of face `f` lies in the face supporting plane. -/
theorem convexHull_faceVerts_subset_facePlane
    (M : FaceSphereMesh V F) {m : ℝ} (hint : M.intersectionLoss = 0)
    (hexcl : M.exclusionLoss m = 0) (hm : 0 < m) {f : F}
    (hδ : M.faceOffset f ≠ 0) (hn : ‖M.faceNormal f‖ = 1) :
    convexHull ℝ (M.sphereCenter '' (M.faceVerts f : Set V)) ⊆
      {x | ⟪x - M.faceCentroid f, M.faceNormal f⟫ = 0} :=
  (convexHull_faceVerts_subset_voronoiFace M hint hexcl hm f).trans
    (voronoiFace_subset_facePlane M hδ hn)

/-- Combined Voronoi surface reconstruction theorem for face `f` under zero sphere loss with
`0 < m`, nonempty `M.faceVerts f`, `M.faceOffset f ≠ 0`, and `‖M.faceNormal f‖ = 1`. -/
theorem voronoiSurface_face_reconstruction_of_sphereLoss_eq_zero
    (M : FaceSphereMesh V F) {m : ℝ} (hint : M.intersectionLoss = 0)
    (hexcl : M.exclusionLoss m = 0) (hm : 0 < m) {f : F}
    (hne : (M.faceVerts f).Nonempty) (hδ : M.faceOffset f ≠ 0) (hn : ‖M.faceNormal f‖ = 1) :
    Metric.IsDelaunayPair M.intersectionSiteSet
        (M.intersectionPoint f 0) (M.intersectionPoint f 1) ∧
      convexHull ℝ (M.sphereCenter '' (M.faceVerts f : Set V)) ⊆
        Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 0) ∩
          Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 1) ∧
      Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 0) ∩
          Metric.voronoiCell M.intersectionSiteSet (M.intersectionPoint f 1) ⊆
        {x | ⟪x - M.faceCentroid f, M.faceNormal f⟫ = 0} :=
  ⟨isDelaunayPair_faceIntersection_of_sphereLoss_eq_zero M hint hexcl hm hne hδ hn,
   convexHull_faceVerts_subset_voronoiFace M hint hexcl hm f,
   voronoiFace_subset_facePlane M hδ hn⟩

end VoronoiTheorems

/-! ### 4. Polygon Coplanarity Rigidity vs. Triangle-Face Three-Sphere Realizability -/

section PolygonRigidityAndTriangles

/-- **Polygon coplanarity rigidity**: if `δ_f ≠ 0` and `‖n_f‖ = 1`, any collection `S` of vertex
spheres passing through both symmetric face intersection points `faceIntersectionPos c_f n_f δ_f`
and `faceIntersectionNeg c_f n_f δ_f` must have all sphere centers `c v` (`v ∈ S`) coplanar in
the plane `{x | ⟪x - c_f, n_f⟫ = 0}`. -/
theorem coplanar_of_powerDist_faceIntersection_eq_zero {V : Type*} {S : Finset V}
    {c : V → EuclideanSpace ℝ (Fin 3)} {r : V → ℝ}
    {c_f n_f : EuclideanSpace ℝ (Fin 3)} {δ_f : ℝ}
    (hδ : δ_f ≠ 0) (hn : ‖n_f‖ = 1)
    (hzero : ∀ v ∈ S,
      powerDist (faceIntersectionPos c_f n_f δ_f) (c v) (r v) = 0 ∧
      powerDist (faceIntersectionNeg c_f n_f δ_f) (c v) (r v) = 0) :
    ∀ v ∈ S, ⟪c v - c_f, n_f⟫ = 0 := by
  intro v hv
  obtain ⟨hpos, hneg⟩ := hzero v hv
  have hsq_pos : dist (c v) (faceIntersectionPos c_f n_f δ_f) ^ 2 = r v ^ 2 :=
    (powerDist_eq_zero_iff_sq _ _ _).mp hpos
  have hsq_neg : dist (c v) (faceIntersectionNeg c_f n_f δ_f) ^ 2 = r v ^ 2 :=
    (powerDist_eq_zero_iff_sq _ _ _).mp hneg
  have h1 : 0 ≤ dist (c v) (faceIntersectionPos c_f n_f δ_f) := dist_nonneg
  have h2 : 0 ≤ dist (c v) (faceIntersectionNeg c_f n_f δ_f) := dist_nonneg
  have hdist :
      dist (c v) (faceIntersectionPos c_f n_f δ_f) =
        dist (c v) (faceIntersectionNeg c_f n_f δ_f) := by
    nlinarith
  exact (dist_faceIntersection_eq_iff hδ hn (c v)).mp hdist

/-- Affine coplanarity corollary of `coplanar_of_powerDist_faceIntersection_eq_zero`: the image
`c '' (S : Set V)` is `Coplanar ℝ` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem coplanar_set_of_powerDist_faceIntersection_eq_zero {V : Type*} {S : Finset V}
    {c : V → EuclideanSpace ℝ (Fin 3)} {r : V → ℝ}
    {c_f n_f : EuclideanSpace ℝ (Fin 3)} {δ_f : ℝ}
    (hδ : δ_f ≠ 0) (hn : ‖n_f‖ = 1)
    (hzero : ∀ v ∈ S,
      powerDist (faceIntersectionPos c_f n_f δ_f) (c v) (r v) = 0 ∧
      powerDist (faceIntersectionNeg c_f n_f δ_f) (c v) (r v) = 0) :
    Coplanar ℝ (c '' (S : Set V)) := by
  have hcopl := coplanar_of_powerDist_faceIntersection_eq_zero hδ hn hzero
  rw [coplanar_iff_finrank_le_two]
  have hdim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hn_ne : n_f ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hsub : vectorSpan ℝ (c '' (S : Set V)) ≤ (ℝ ∙ n_f)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    change ⟪c v₁ - c v₂, n_f⟫ = 0
    have hdiff : c v₁ - c v₂ = (c v₁ - c_f) - (c v₂ - c_f) := (sub_sub_sub_cancel_right _ _ _).symm
    rw [hdiff, inner_sub_left, hcopl v₁ hv₁, hcopl v₂ hv₂, sub_zero]
  have hfin_orth : Module.finrank ℝ (ℝ ∙ n_f)ᗮ = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n_f)
    rw [finrank_span_singleton hn_ne, hdim.out] at hadd
    omega
  exact (Submodule.finrank_mono hsub).trans_eq hfin_orth

/-- Four non-coplanar vertices `(0,0,0)`, `(1,0,0)`, `(0,1,0)`, and `(0,0,1)` in `ℝ³`. -/
def quadVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

/-- Affine independence of `quadVertices`. -/
theorem affineIndependent_quadVertices : AffineIndependent ℝ quadVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ quadVertices 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  simp only [quadVertices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vec3_two, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, smul_eq_mul] at h0 h1 h2
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
  have hg3 : g ⟨3, by decide⟩ = 0 := by linarith
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact False.elim (hi rfl)
  · exact hg1
  · exact hg2
  · exact hg3

private lemma quadVertices_not_zero_intersectionLoss :
    ¬ ∃ (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) (r : Fin 4 → ℝ),
      ‖n_f‖ = 1 ∧ δ_f ≠ 0 ∧
        ∀ i : Fin 4,
          powerDist (faceIntersectionPos c_f n_f δ_f) (quadVertices i) (r i) = 0 ∧
          powerDist (faceIntersectionNeg c_f n_f δ_f) (quadVertices i) (r i) = 0 := by
  rintro ⟨c_f, n_f, δ_f, r, hn, hδ, hzero⟩
  have hcopl := coplanar_of_powerDist_faceIntersection_eq_zero (S := Finset.univ)
    hδ hn (fun i _ ↦ hzero i)
  have h0 : ⟪quadVertices 0 - c_f, n_f⟫ = 0 := hcopl 0 (Finset.mem_univ 0)
  have h1 : ⟪quadVertices 1 - c_f, n_f⟫ = 0 := hcopl 1 (Finset.mem_univ 1)
  have h2 : ⟪quadVertices 2 - c_f, n_f⟫ = 0 := hcopl 2 (Finset.mem_univ 2)
  have h3 : ⟪quadVertices 3 - c_f, n_f⟫ = 0 := hcopl 3 (Finset.mem_univ 3)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3
  simp only [quadVertices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vec3_two, PiLp.sub_apply, star_trivial] at h0 h1 h2 h3
  have hn_zero : n_f = 0 := by
    ext j
    fin_cases j
    · change n_f 0 = 0; linarith
    · change n_f 1 = 0; linarith
    · change n_f 2 = 0; linarith
  rw [hn_zero, norm_zero] at hn
  exact zero_ne_one hn

/-- **Non-planar quadrilateral infeasibility**: for the four non-coplanar vertices `quadVertices`,
there do not exist a face centroid `c_f`, unit normal `n_f`, nonzero offset `δ_f`, and radii
`r : Fin 4 → ℝ` making all eight face-intersection power distances vanish simultaneously. -/
theorem exists_noncoplanar_quad_no_zero_intersectionLoss :
    ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ v ∧
      ¬ ∃ (c_f n_f : EuclideanSpace ℝ (Fin 3)) (δ_f : ℝ) (r : Fin 4 → ℝ),
        ‖n_f‖ = 1 ∧ δ_f ≠ 0 ∧
          ∀ i : Fin 4,
            powerDist (faceIntersectionPos c_f n_f δ_f) (v i) (r i) = 0 ∧
            powerDist (faceIntersectionNeg c_f n_f δ_f) (v i) (r i) = 0 :=
  ⟨quadVertices, affineIndependent_quadVertices, quadVertices_not_zero_intersectionLoss⟩

/-- Strict positivity of `intersectionLoss` on any 1-face mesh whose single quadrilateral face
has the non-coplanar vertices `quadVertices`, a unit normal, and a nonzero offset. -/
theorem quadFaceMesh_intersectionLoss_pos (M : FaceSphereMesh (Fin 4) (Fin 1))
    (hverts : M.faceVerts 0 = Finset.univ) (hcenters : M.sphereCenter = quadVertices)
    (hn : ‖M.faceNormal 0‖ = 1) (hδ : M.faceOffset 0 ≠ 0) :
    0 < M.intersectionLoss := by
  have hpairs : 0 < M.intersectionPairsCount := by
    rw [FaceSphereMesh.intersectionPairsCount_def, Fin.sum_univ_one, hverts, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rcases lt_or_eq_of_le M.intersectionLoss_nonneg with hpos | heq
  · exact hpos
  · exfalso
    refine quadVertices_not_zero_intersectionLoss
      ⟨M.faceCentroid 0, M.faceNormal 0, M.faceOffset 0, M.sphereRadius, hn, hδ, ?_⟩
    have hall := (M.intersectionLoss_eq_zero_iff hpairs).mp heq.symm 0
    intro i
    have hi : i ∈ M.faceVerts 0 := hverts ▸ Finset.mem_univ i
    rw [← hcenters]
    exact ⟨M.intersectionPoint_zero 0 ▸ hall i hi 0, M.intersectionPoint_one 0 ▸ hall i hi 1⟩

/-- Centroid-based sub-triangle subdivision of an $n$-gon face with vertices `v : Fin n → ℝ³`
and centroid `c_f`: the `i`-th triangle connects `c_f`, `v i`, and `v (i + 1)` (cyclic mod `n`). -/
def subTriangleVertices {n : ℕ} [NeZero n]
    (c_f : EuclideanSpace ℝ (Fin 3)) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (i : Fin n) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![c_f, v i, v (i + 1)]

/-- Definitional unfolding of `subTriangleVertices`. -/
lemma subTriangleVertices_def {n : ℕ} [NeZero n]
    (c_f : EuclideanSpace ℝ (Fin 3)) (v : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    subTriangleVertices c_f v i = ![c_f, v i, v (i + 1)] := by
  rfl

/-- First vertex of `subTriangleVertices c_f v i` is the face centroid `c_f`. -/
@[simp, grind =]
lemma subTriangleVertices_zero {n : ℕ} [NeZero n]
    (c_f : EuclideanSpace ℝ (Fin 3)) (v : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    subTriangleVertices c_f v i 0 = c_f := by
  rfl

/-- Second vertex of `subTriangleVertices c_f v i` is `v i`. -/
@[simp, grind =]
lemma subTriangleVertices_one {n : ℕ} [NeZero n]
    (c_f : EuclideanSpace ℝ (Fin 3)) (v : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    subTriangleVertices c_f v i 1 = v i := by
  rfl

/-- Third vertex of `subTriangleVertices c_f v i` is `v (i + 1)`. -/
@[simp, grind =]
lemma subTriangleVertices_two {n : ℕ} [NeZero n]
    (c_f : EuclideanSpace ℝ (Fin 3)) (v : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    subTriangleVertices c_f v i 2 = v (i + 1) := by
  rfl

/-- Whenever `c_f ∈ affineSpan ℝ (Set.range v)`, all three vertices of every sub-triangle
`subTriangleVertices c_f v i` remain in `affineSpan ℝ (Set.range v)`. -/
theorem subTriangleVertices_mem_affineSpan {n : ℕ} [NeZero n]
    {c_f : EuclideanSpace ℝ (Fin 3)} {v : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hcf : c_f ∈ affineSpan ℝ (Set.range v)) (i : Fin n) (j : Fin 3) :
    subTriangleVertices c_f v i j ∈ affineSpan ℝ (Set.range v) := by
  fin_cases j
  · exact hcf
  · exact mem_affineSpan ℝ (Set.mem_range_self i)
  · exact mem_affineSpan ℝ (Set.mem_range_self (i + 1))

/-- Every vertex of the centroid-based sub-triangle
`subTriangleVertices (Finset.univ.centroid ℝ v) v i` lies in the affine span of `v`. -/
theorem subTriangleVertices_centroid_mem_affineSpan {n : ℕ} [NeZero n]
    (v : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (j : Fin 3) :
    subTriangleVertices (Finset.univ.centroid ℝ v) v i j ∈ affineSpan ℝ (Set.range v) :=
  subTriangleVertices_mem_affineSpan
    (centroid_mem_affineSpan_of_nonempty ℝ v Finset.univ_nonempty) i j

/-- **Three-sphere intersection bridge**: for three spheres $S_i = (\bm{c}_i, r_i)$
($i \in \mathrm{Fin}\,3$) in $\mathbb{R}^3$ with affinely independent centers and nonnegative
radii, when their radical-center power is strictly negative, the radical line intersects all three
spheres in the symmetric pair $\bm{p}_0 \pm \delta \bm{n}$ along any unit normal $\bm{n}$ to
the triangle plane, where $\bm{p}_0$ is their radical center and
$\delta = \sqrt{-g(\bm{p}_0, \bm{c}_0, r_0)}$. -/
theorem three_sphere_radicalLine_inter_eq_pair
    {c : Fin 3 → EuclideanSpace ℝ (Fin 3)} {r : Fin 3 → ℝ}
    (haff : AffineIndependent ℝ c) (hr : ∀ i : Fin 3, 0 ≤ r i)
    (hpow : powerDist
      (Sphere.radicalCenter ⟨c 0, r 0⟩ ⟨c 1, r 1⟩ ⟨c 2, r 2⟩) (c 0) (r 0) < 0)
    {n : EuclideanSpace ℝ (Fin 3)}
    (hn_mem : n ∈ (vectorSpan ℝ (Set.range c))ᗮ) (hn_norm : ‖n‖ = 1) :
    let s : Fin 3 → Sphere (EuclideanSpace ℝ (Fin 3)) := fun i ↦ ⟨c i, r i⟩
    let p₀ := (s 0).radicalCenter (s 1) (s 2)
    let δ := Real.sqrt (-powerDist p₀ (c 0) (r 0))
    0 < δ ∧
      faceIntersectionPos p₀ n δ ≠ faceIntersectionNeg p₀ n δ ∧
      midpoint ℝ (faceIntersectionPos p₀ n δ) (faceIntersectionNeg p₀ n δ) = p₀ ∧
      (∀ i : Fin 3,
        powerDist (faceIntersectionPos p₀ n δ) (c i) (r i) = 0 ∧
        powerDist (faceIntersectionNeg p₀ n δ) (c i) (r i) = 0) ∧
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, powerDist x (c i) (r i) = 0} =
        {faceIntersectionPos p₀ n δ, faceIntersectionNeg p₀ n δ} ∧
      (s 0).radicalLine (s 1) (s 2) =
        line[ℝ, faceIntersectionPos p₀ n δ, faceIntersectionNeg p₀ n δ] := by
  intro s p₀ δ
  have hdim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  have haff' : AffineIndependent ℝ ![(s 0).center, (s 1).center, (s 2).center] := by
    change AffineIndependent ℝ ![c 0, c 1, c 2]
    rwa [fin3_vec_eq]
  have hn_mem' : n ∈ (vectorSpan ℝ ({(s 0).center, (s 1).center, (s 2).center} :
      Set (EuclideanSpace ℝ (Fin 3))))ᗮ := by
    change n ∈ (vectorSpan ℝ ({c 0, c 1, c 2} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ
    rwa [← set_range_fin3]
  have hpow' : (s 0).power ((s 0).radicalCenter (s 1) (s 2)) < 0 := by
    rw [← powerDist_eq_sphere_power]
    exact hpow
  obtain ⟨hδ_pos, hne, hmid, -, hinter, hline⟩ :=
    PaperLib.EuclideanGeometry.Sphere.inter_three_spheres_eq_pair_of_power_neg
      haff' (hr 0) (hr 1) (hr 2) hpow' hn_mem' hn_norm
  have hpPos_eq :
      Real.sqrt (-(s 0).power ((s 0).radicalCenter (s 1) (s 2))) • n +ᵥ
        (s 0).radicalCenter (s 1) (s 2) = faceIntersectionPos p₀ n δ := by
    rw [← powerDist_eq_sphere_power, vadd_eq_add, add_comm]
    rfl
  have hpNeg_eq :
      (-Real.sqrt (-(s 0).power ((s 0).radicalCenter (s 1) (s 2)))) • n +ᵥ
        (s 0).radicalCenter (s 1) (s 2) = faceIntersectionNeg p₀ n δ := by
    rw [← powerDist_eq_sphere_power, vadd_eq_add, neg_smul, add_comm, ← sub_eq_add_neg]
    rfl
  rw [hpPos_eq, hpNeg_eq] at hne hmid hinter hline
  have hinter' : {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, powerDist x (c i) (r i) = 0} =
      {faceIntersectionPos p₀ n δ, faceIntersectionNeg p₀ n δ} := by
    rw [← hinter]
    ext x
    have hmem_iff : ∀ i : Fin 3, x ∈ s i ↔ (s i).power x = 0 := fun i ↦ by
      rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.Sphere.power, sub_eq_zero,
        sq_eq_sq₀ dist_nonneg (hr i)]
    simp only [Set.mem_ofPred_eq, powerDist_eq_sphere_power, hmem_iff]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have hboth : ∀ i : Fin 3,
      powerDist (faceIntersectionPos p₀ n δ) (c i) (r i) = 0 ∧
      powerDist (faceIntersectionNeg p₀ n δ) (c i) (r i) = 0 := by
    have hmem_pos : faceIntersectionPos p₀ n δ ∈
        {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, powerDist x (c i) (r i) = 0} := by
      rw [hinter']
      exact Set.mem_insert _ _
    have hmem_neg : faceIntersectionNeg p₀ n δ ∈
        {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, powerDist x (c i) (r i) = 0} := by
      rw [hinter']
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    intro i
    exact ⟨hmem_pos i, hmem_neg i⟩
  exact ⟨hδ_pos, hne, hmid, hboth, hinter', hline⟩

/-- **Universal triangle-face solvability**: for any three affinely independent triangle vertices
`v : Fin 3 → ℝ³`, any point `c_f ∈ affineSpan ℝ (Set.range v)` (for example
`Finset.univ.centroid ℝ v`), any unit normal `n_f` to the triangle plane, and any offset `δ_f : ℝ`,
setting `c i = v i` and `r i = √(dist (v i) c_f ^ 2 + δ_f ^ 2)` gives
`powerDist (faceIntersectionPos c_f n_f δ_f) (c i) (r i) = 0` and
`powerDist (faceIntersectionNeg c_f n_f δ_f) (c i) (r i) = 0` for all `i : Fin 3`, with `c_f`
coinciding with the radical center of the three spheres. -/
theorem exists_triangle_faceSphere_exact_solution
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (haff : AffineIndependent ℝ v)
    (c_f : EuclideanSpace ℝ (Fin 3)) (hcf : c_f ∈ affineSpan ℝ (Set.range v))
    (n_f : EuclideanSpace ℝ (Fin 3))
    (hn_mem : n_f ∈ (vectorSpan ℝ (Set.range v))ᗮ) (hn_norm : ‖n_f‖ = 1)
    (δ_f : ℝ) :
    let c := v
    let r : Fin 3 → ℝ := fun i ↦ Real.sqrt (dist (v i) c_f ^ 2 + δ_f ^ 2)
    (∀ i : Fin 3, 0 ≤ r i) ∧
      (∀ i : Fin 3,
        powerDist (faceIntersectionPos c_f n_f δ_f) (c i) (r i) = 0 ∧
        powerDist (faceIntersectionNeg c_f n_f δ_f) (c i) (r i) = 0) ∧
      c_f = Sphere.radicalCenter ⟨c 0, r 0⟩ ⟨c 1, r 1⟩ ⟨c 2, r 2⟩ := by
  intro c r
  have hr_nonneg : ∀ i : Fin 3, 0 ≤ r i := fun i ↦ Real.sqrt_nonneg _
  have horth : ∀ i : Fin 3, ⟪c_f - v i, n_f⟫ = 0 := by
    intro i
    have hdir : c_f - v i ∈ vectorSpan ℝ (Set.range v) := by
      rw [← direction_affineSpan, ← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hcf (mem_affineSpan ℝ (Set.mem_range_self i))
    exact (Submodule.mem_orthogonal _ _).mp hn_mem _ hdir
  have hboth : ∀ i : Fin 3,
      powerDist (faceIntersectionPos c_f n_f δ_f) (c i) (r i) = 0 ∧
      powerDist (faceIntersectionNeg c_f n_f δ_f) (c i) (r i) = 0 := by
    intro i
    have hrad_sq : r i ^ 2 = dist (v i) c_f ^ 2 + δ_f ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hdist_sq : dist (v i) c_f ^ 2 = ‖c_f - v i‖ ^ 2 := by
      rw [dist_comm, dist_eq_norm]
    constructor
    · rw [powerDist_def, faceIntersectionPos_def]
      have hsub : c_f + δ_f • n_f - v i = (c_f - v i) + δ_f • n_f := add_sub_right_comm _ _ _
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn_norm, mul_one, sq_abs,
        real_inner_smul_right, horth i, mul_zero, mul_zero, add_zero, hrad_sq, hdist_sq, sub_self]
    · rw [powerDist_def, faceIntersectionNeg_def]
      have hsub : c_f - δ_f • n_f - v i = (c_f - v i) - δ_f • n_f := sub_right_comm _ _ _
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn_norm, mul_one, sq_abs,
        real_inner_smul_right, horth i, mul_zero, mul_zero, sub_zero, hrad_sq, hdist_sq, sub_self]
  have hrad : c_f = Sphere.radicalCenter ⟨c 0, r 0⟩ ⟨c 1, r 1⟩ ⟨c 2, r 2⟩ := by
    let s : Fin 3 → Sphere (EuclideanSpace ℝ (Fin 3)) := fun i ↦ ⟨c i, r i⟩
    have haff' : AffineIndependent ℝ ![(s 0).center, (s 1).center, (s 2).center] := by
      change AffineIndependent ℝ ![v 0, v 1, v 2]
      rwa [fin3_vec_eq]
    have hpow_eq : ∀ i : Fin 3, (s i).power c_f = -δ_f ^ 2 := by
      intro i
      rw [← powerDist_eq_sphere_power, powerDist_def, ← dist_eq_norm,
        Real.sq_sqrt (by positivity)]
      change dist c_f (v i) ^ 2 - (dist (v i) c_f ^ 2 + δ_f ^ 2) = -δ_f ^ 2
      rw [dist_comm]
      ring
    have hmem_rad : c_f ∈ (s 0).radicalLine (s 1) (s 2) :=
      PaperLib.EuclideanGeometry.Sphere.mem_radicalLine_iff.mpr
        ⟨(hpow_eq 0).trans (hpow_eq 1).symm, (hpow_eq 1).trans (hpow_eq 2).symm⟩
    have hmem_span : c_f ∈ affineSpan ℝ ({(s 0).center, (s 1).center, (s 2).center} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
      change c_f ∈ affineSpan ℝ ({v 0, v 1, v 2} : Set (EuclideanSpace ℝ (Fin 3)))
      rwa [← set_range_fin3]
    exact PaperLib.EuclideanGeometry.Sphere.eq_radicalCenter_of_mem haff' hmem_rad hmem_span
  exact ⟨hr_nonneg, hboth, hrad⟩

/-- Centroid specialization of `exists_triangle_faceSphere_exact_solution`: for any three
affinely independent triangle vertices `v : Fin 3 → ℝ³` and offset `δ_f : ℝ`, letting
`c_f = Finset.univ.centroid ℝ v`, there exists a unit normal `n_f` such that setting
`c i = v i` and `r i = √(dist (v i) c_f ^ 2 + δ_f ^ 2)` solves all six face-intersection
power-distance equations. -/
theorem exists_triangle_centroid_faceSphere_exact_solution
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (haff : AffineIndependent ℝ v) (δ_f : ℝ) :
    let c_f := Finset.univ.centroid ℝ v
    let c := v
    let r : Fin 3 → ℝ := fun i ↦ Real.sqrt (dist (v i) c_f ^ 2 + δ_f ^ 2)
    ∃ n_f : EuclideanSpace ℝ (Fin 3), ‖n_f‖ = 1 ∧
      (∀ i : Fin 3,
        powerDist (faceIntersectionPos c_f n_f δ_f) (c i) (r i) = 0 ∧
        powerDist (faceIntersectionNeg c_f n_f δ_f) (c i) (r i) = 0) := by
  intro c_f c r
  have hdim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  have haff' : AffineIndependent ℝ ![v 0, v 1, v 2] := by rwa [fin3_vec_eq]
  obtain ⟨n_f, hn_norm, hn_span⟩ :=
    PaperLib.EuclideanGeometry.exists_unitNormal_vectorSpan_triple haff'
  have hn_mem : n_f ∈ (vectorSpan ℝ (Set.range v))ᗮ := by
    rw [set_range_fin3]
    exact hn_span ▸ Submodule.subset_span (Set.mem_singleton n_f)
  have hcf : c_f ∈ affineSpan ℝ (Set.range v) :=
    centroid_mem_affineSpan_of_nonempty ℝ v Finset.univ_nonempty
  obtain ⟨-, hboth, -⟩ :=
    exists_triangle_faceSphere_exact_solution v haff c_f hcf n_f hn_mem hn_norm δ_f
  exact ⟨n_f, hn_norm, hboth⟩

/-- Non-vacuity witness for Stage II zero sphere loss and Voronoi surface reconstruction:
an explicit 1-triangle, 4-vertex mesh (3 incident triangle vertices plus 1 distant non-incident
vertex) achieving `M.intersectionLoss = 0`, `M.exclusionLoss defaultExclusionMargin = 0`, and
`M.sphereLoss defaultExclusionMargin = 0` with `0 < M.intersectionPairsCount`. -/
theorem triangleFaceMesh_sphereLoss_eq_zero_witness :
    ∃ M : FaceSphereMesh (Fin 4) (Fin 1),
      0 < M.intersectionPairsCount ∧
      (M.faceVerts 0).Nonempty ∧
      M.faceOffset 0 ≠ 0 ∧
      ‖M.faceNormal 0‖ = 1 ∧
      M.intersectionLoss = 0 ∧
      M.exclusionLoss defaultExclusionMargin = 0 ∧
      M.sphereLoss defaultExclusionMargin = 0 := by
  let vTri : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
  let c_f : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 / 3 : ℝ), (1 / 3 : ℝ), 0]
  let n_f : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let rTri : Fin 3 → ℝ := fun i ↦ Real.sqrt (dist (vTri i) c_f ^ 2 + 1 ^ 2)
  let cAll : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![vTri 0, vTri 1, vTri 2, WithLp.toLp 2 ![0, 0, 10]]
  let rAll : Fin 4 → ℝ := ![rTri 0, rTri 1, rTri 2, 0]
  let verts0 : Finset (Fin 4) := {0, 1, 2}
  let M : FaceSphereMesh (Fin 4) (Fin 1) :=
    { faceVerts := fun _ ↦ verts0
      faceCentroid := fun _ ↦ c_f
      faceNormal := fun _ ↦ n_f
      faceOffset := fun _ ↦ 1
      sphereCenter := cAll
      sphereRadius := rAll }
  have hpairs : 0 < M.intersectionPairsCount := by
    rw [FaceSphereMesh.intersectionPairsCount_def, Fin.sum_univ_one]
    have hcard : verts0.card = 3 := by decide
    dsimp only [M]
    omega
  have hne : (M.faceVerts 0).Nonempty := ⟨0, by decide⟩
  have hδ : M.faceOffset 0 ≠ 0 := one_ne_zero
  have hn_norm : ‖n_f‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    simp only [n_f, vec3_zero, vec3_one, vec3_two, star_trivial]
    norm_num
  have haffTri : AffineIndependent ℝ vTri := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ vTri 0, Fintype.linearIndependent_iff]
    intro g hg i
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hg
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hg
    simp only [vTri, Matrix.cons_val_zero, Matrix.cons_val_one,
      vec3_two, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, smul_eq_mul] at h0 h1
    have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
    have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact False.elim (hi rfl)
    · exact hg1
    · exact hg2
  have hcf_mem : c_f ∈ affineSpan ℝ (Set.range vTri) := by
    have hv0 : vTri 0 ∈ affineSpan ℝ (Set.range vTri) :=
      mem_affineSpan ℝ (Set.mem_range_self 0)
    have hv1 : vTri 1 ∈ affineSpan ℝ (Set.range vTri) :=
      mem_affineSpan ℝ (Set.mem_range_self 1)
    have hv2 : vTri 2 ∈ affineSpan ℝ (Set.range vTri) :=
      mem_affineSpan ℝ (Set.mem_range_self 2)
    have hdir1 : vTri 1 -ᵥ vTri 0 ∈ (affineSpan ℝ (Set.range vTri)).direction :=
      AffineSubspace.vsub_mem_direction hv1 hv0
    have hdir2 : vTri 2 -ᵥ vTri 0 ∈ (affineSpan ℝ (Set.range vTri)).direction :=
      AffineSubspace.vsub_mem_direction hv2 hv0
    have hcomb : ((1 / 3 : ℝ) • (vTri 1 -ᵥ vTri 0) +
        (1 / 3 : ℝ) • (vTri 2 -ᵥ vTri 0)) +ᵥ vTri 0 = c_f := by
      ext j
      fin_cases j <;> simp [vTri, c_f, vadd_eq_add, vsub_eq_sub]
    rw [← hcomb]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hdir1) (Submodule.smul_mem _ _ hdir2)) hv0
  have hn_mem : n_f ∈ (vectorSpan ℝ (Set.range vTri))ᗮ := by
    rw [vectorSpan_def, Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [vTri, n_f, vsub_eq_sub]
    | zero => exact inner_zero_left n_f
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [real_inner_smul_left, hx, mul_zero]
  obtain ⟨-, htri, -⟩ :=
    exists_triangle_faceSphere_exact_solution vTri haffTri c_f hcf_mem n_f hn_mem hn_norm 1
  have hint : M.intersectionLoss = 0 := by
    rw [M.intersectionLoss_eq_zero_iff hpairs]
    intro f v hv k
    obtain rfl : f = 0 := Subsingleton.elim f 0
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [M, verts0] using hv
    rcases hv' with rfl | rfl | rfl
    · fin_cases k
      · exact (htri 0).1
      · exact (htri 0).2
    · fin_cases k
      · exact (htri 1).1
      · exact (htri 1).2
    · fin_cases k
      · exact (htri 2).1
      · exact (htri 2).2
  have hexcl : M.exclusionLoss defaultExclusionMargin = 0 := by
    rw [M.exclusionLoss_eq_zero_iff]
    intro f v hv k
    obtain rfl : f = 0 := Subsingleton.elim f 0
    have hv3 : v = 3 := by fin_cases v <;> simp_all [M, verts0]
    subst hv3
    rw [defaultExclusionMargin_def]
    have hpos_ge : (1 : ℝ) ≤
        powerDist (M.intersectionPoint 0 0) (M.sphereCenter 3) (M.sphereRadius 3) := by
      rw [powerDist_def, M.intersectionPoint_zero, faceIntersectionPos_def,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [M, c_f, n_f, cAll, rAll, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, vec3_zero, vec3_one,
        vec3_two]
      norm_num
    have hneg_ge : (1 : ℝ) ≤
        powerDist (M.intersectionPoint 0 1) (M.sphereCenter 3) (M.sphereRadius 3) := by
      rw [powerDist_def, M.intersectionPoint_one, faceIntersectionNeg_def,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [M, c_f, n_f, cAll, rAll, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, vec3_zero, vec3_one, vec3_two]
      norm_num
    have hpow_ge : (1 : ℝ) ≤
        powerDist (M.intersectionPoint 0 k) (M.sphereCenter 3) (M.sphereRadius 3) := by
      fin_cases k
      · exact hpos_ge
      · exact hneg_ge
    have hm_le : (10 : ℝ) ^ (-13 : ℤ) ≤ 1 := by norm_num
    linarith
  have hsphere : M.sphereLoss defaultExclusionMargin = 0 := by
    rw [M.sphereLoss_def, hint, hexcl, add_zero]
  exact ⟨M, hpairs, hne, hδ, hn_norm, hint, hexcl, hsphere⟩

end PolygonRigidityAndTriangles

end Papers.arxiv_2512_12984
