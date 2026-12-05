module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Fodor, Florian Grundbacher, "On the
   minimal area of quadrangles circumscribed about planar convex bodies", arXiv:2506.05185,
   https://arxiv.org/abs/2506.05185, DOI: https://doi.org/10.1016/j.disc.2026.115087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Planar Maximum-Norm Unit Square, Symmetries, and Affine Volume Scaling

Foundational definitions and geometric identities in `EuclideanSpace ℝ (Fin 2)` for the
minimum-area circumscribed quadrangle problem around planar convex bodies (`arXiv:2506.05185`):

* **Planar maximum norm and unit ball**: `lInfNorm` ($\|\cdot\|_\infty$) and `lInfBall`
  ($\mathbb{B}_\infty^2$), with polygonal realization via `lInfSquarePolygon`, convex-body status,
  extreme-point set, and real Lebesgue area $4$.
* **Coordinate symmetries and planar affine volume scaling**: involutive linear isometries
  `reflectX`, `reflectY`, and `swapXY` preserving `lInfBall`, isometric measure invariance
  `volumeReal_image_linearIsometryEquiv`, and affine determinant scaling
  `volumeReal_image_affineEquiv`.

## Main declarations

* `Papers.arxiv_2506_05185.lInfNorm`, `lInfNorm_def`, `lInfNorm_eq_max`, `lInfNorm_zero`,
  `lInfNorm_neg`, `lInfNorm_nonneg`, `lInfNorm_smul`, `lInfNorm_add_le`, `lInfNorm_sub_rev`,
  `lInfNorm_le_iff`.
* `Papers.arxiv_2506_05185.lInfBall`, `lInfBall_def`, `mem_lInfBall_iff`,
  `mem_lInfBall_iff_lInfNorm_le`, `zero_mem_lInfBall`, `mem_smul_lInfBall_iff`,
  `zero_mem_interior_lInfBall`, `neg_lInfBall`, `lInfSquarePolygon`,
  `isStrictlyPosConvex_lInfSquarePolygon`, `hull_lInfSquarePolygon`, `isConvexBody_lInfBall`,
  `extremePoints_lInfBall`, `volumeReal_lInfBall`, `volumeReal_vadd`, `volumeReal_smul_lInfBall`.
* `Papers.arxiv_2506_05185.reflectX`, `reflectY`, `swapXY`,
  `volumeReal_image_linearIsometryEquiv`, `volumeReal_image_affineEquiv`.

## Source correspondence

Corresponds to `MinimumAreaCircumscribedQuadrangles.tex`
(`arXiv:2506.05185`):
* Section 1 & Section 2 (lines 77–167): planar convex bodies, Lebesgue
  area, Minkowski operations, maximum norm $\|\cdot\|_\infty$, and unit square ball
  $\mathbb{B}_\infty^2$.
* Section 3 & Section 4 (lines 321–322, 618–621):
  coordinate reflections and extreme points of $\mathbb{B}_\infty^2$.
-/

@[expose] public section

namespace Papers.arxiv_2506_05185

open MeasureTheory Set Convex Polygon EuclideanGeometry
open scoped ENNReal EuclideanGeometry Pointwise Topology

/-! ### 1. Maximum Norm and Unit Square Ball on `EuclideanSpace ℝ (Fin 2)` -/

/-- The planar maximum norm $\|x\|_\infty = \max(|x_0|, |x_1|)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def lInfNorm (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max |x 0| |x 1|

/-- Definitional unfolding of `lInfNorm`. -/
theorem lInfNorm_def (x : EuclideanSpace ℝ (Fin 2)) :
    lInfNorm x = max |x 0| |x 1| :=
  rfl

/-- Explicit `max` formula for `lInfNorm`. -/
@[grind =]
theorem lInfNorm_eq_max (x : EuclideanSpace ℝ (Fin 2)) :
    lInfNorm x = max |x 0| |x 1| :=
  rfl

@[simp, grind =]
theorem lInfNorm_zero : lInfNorm 0 = 0 := by
  simp [lInfNorm_def]

@[simp, grind =]
theorem lInfNorm_neg (x : EuclideanSpace ℝ (Fin 2)) : lInfNorm (-x) = lInfNorm x := by
  simp [lInfNorm_def]

/-- `lInfNorm` is nonnegative at every point. -/
theorem lInfNorm_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ lInfNorm x :=
  le_max_of_le_left (abs_nonneg _)

/-- Positive homogeneity of `lInfNorm` under scalar multiplication. -/
theorem lInfNorm_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lInfNorm (r • x) = |r| * lInfNorm x := by
  simp only [lInfNorm_def, PiLp.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_max_of_nonneg (|x 0|) (|x 1|) (abs_nonneg r)).symm

/-- Triangle inequality for `lInfNorm`. -/
theorem lInfNorm_add_le (x y : EuclideanSpace ℝ (Fin 2)) :
    lInfNorm (x + y) ≤ lInfNorm x + lInfNorm y := by
  rw [lInfNorm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · calc |(x + y) 0| = |x 0 + y 0| := rfl
      _ ≤ |x 0| + |y 0| := abs_add_le _ _
      _ ≤ lInfNorm x + lInfNorm y := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc |(x + y) 1| = |x 1 + y 1| := rfl
      _ ≤ |x 1| + |y 1| := abs_add_le _ _
      _ ≤ lInfNorm x + lInfNorm y := add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Symmetry of `lInfNorm` on differences. -/
theorem lInfNorm_sub_rev (x y : EuclideanSpace ℝ (Fin 2)) :
    lInfNorm (x - y) = lInfNorm (y - x) := by
  rw [← neg_sub, lInfNorm_neg]

/-- Coordinate bound characterization of `lInfNorm x ≤ r`. -/
@[grind =]
theorem lInfNorm_le_iff {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    lInfNorm x ≤ r ↔ |x 0| ≤ r ∧ |x 1| ≤ r :=
  max_le_iff

/-- The planar maximum-norm unit ball
$\mathbb{B}_\infty^2 = \{x \in \mathbb{R}^2 : \|x\|_\infty \le 1\}$. -/
def lInfBall : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | lInfNorm x ≤ 1}

/-- Definitional unfolding of `lInfBall`. -/
theorem lInfBall_def : lInfBall = {x : EuclideanSpace ℝ (Fin 2) | lInfNorm x ≤ 1} :=
  rfl

/-- Coordinate characterization of membership in `lInfBall`. -/
@[simp, grind =]
theorem mem_lInfBall_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lInfBall ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 :=
  lInfNorm_le_iff

/-- Norm characterization of membership in `lInfBall`. -/
theorem mem_lInfBall_iff_lInfNorm_le {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lInfBall ↔ lInfNorm x ≤ 1 :=
  Iff.rfl

/-- The origin belongs to `lInfBall`. -/
theorem zero_mem_lInfBall : (0 : EuclideanSpace ℝ (Fin 2)) ∈ lInfBall := by
  simp

/-- For `r > 0`, membership in `r • lInfBall` is equivalent to `lInfNorm x ≤ r`. -/
theorem mem_smul_lInfBall_iff {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ r • lInfBall ↔ lInfNorm x ≤ r := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_lInfBall_iff_lInfNorm_le, lInfNorm_smul,
    abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]

/-- The origin lies in the topological interior of `lInfBall`. -/
theorem zero_mem_interior_lInfBall : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior lInfBall := by
  refine mem_interior.mpr ⟨Metric.ball 0 1, fun x hx ↦ mem_lInfBall_iff.mpr ?_,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hnorm : ‖x‖ < 1 := by simpa using hx
  exact ⟨(Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hnorm.le,
    (Real.norm_eq_abs (x 1) ▸ PiLp.norm_apply_le x 1).trans hnorm.le⟩

/-- `lInfBall` is centrally symmetric with respect to the origin. -/
@[simp, grind =]
theorem neg_lInfBall : -lInfBall = lInfBall := by
  ext x; simp

/-- Counterclockwise vertex polygon $((1, 1), (-1, 1), (-1, -1), (1, -1))$ of `lInfBall`. -/
noncomputable def lInfSquarePolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]⟩

/-- Definitional unfolding of `lInfSquarePolygon`. -/
theorem lInfSquarePolygon_def :
    lInfSquarePolygon = ⟨![!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]⟩ :=
  rfl

@[simp, grind =]
theorem lInfSquarePolygon_zero : lInfSquarePolygon 0 = !₂[1, 1] := rfl

@[simp, grind =]
theorem lInfSquarePolygon_one : lInfSquarePolygon 1 = !₂[-1, 1] := rfl

@[simp, grind =]
theorem lInfSquarePolygon_two : lInfSquarePolygon 2 = !₂[-1, -1] := rfl

@[simp, grind =]
theorem lInfSquarePolygon_three : lInfSquarePolygon 3 = !₂[1, -1] := rfl

private lemma forall_fin_four {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma exists_fin_four {p : Fin 4 → Prop} :
    (∃ i : Fin 4, p i) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
    fun h ↦ by rcases h with h | h | h | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]⟩

private lemma isStrictlyPosConvex_four_of_areaForm_pos
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  rw [isStrictlyPosConvex_iff]
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | assumption

/-- `lInfSquarePolygon` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_lInfSquarePolygon :
    lInfSquarePolygon.IsStrictlyPosConvex stdPlaneOrientation := by
  refine isStrictlyPosConvex_four_of_areaForm_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [lInfSquarePolygon_zero, lInfSquarePolygon_one, lInfSquarePolygon_two,
        lInfSquarePolygon_three, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

/-- The convex hull of `lInfSquarePolygon` equals `lInfBall`. -/
theorem hull_lInfSquarePolygon : lInfSquarePolygon.hull ℝ = lInfBall := by
  rw [isStrictlyPosConvex_lInfSquarePolygon.hull_eq_iInter_closedEdgeHalfPlane]
  ext x
  rw [Set.mem_iInter, mem_lInfBall_iff, abs_le, abs_le, forall_fin_four]
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
    lInfSquarePolygon_zero, lInfSquarePolygon_one, lInfSquarePolygon_two, lInfSquarePolygon_three,
    vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- `lInfBall` is a full-dimensional planar convex body. -/
theorem isConvexBody_lInfBall : IsConvexBody lInfBall :=
  isConvexBody_iff.mpr ⟨hull_lInfSquarePolygon ▸ lInfSquarePolygon.convex_hull ℝ,
    hull_lInfSquarePolygon ▸ lInfSquarePolygon.isCompact_hull,
    ⟨0, zero_mem_interior_lInfBall⟩⟩

/-- The extreme points of `lInfBall` are the four corners `(±1, ±1)`. -/
theorem extremePoints_lInfBall :
    lInfBall.extremePoints ℝ = {!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]} := by
  rw [← hull_lInfSquarePolygon, isStrictlyPosConvex_lInfSquarePolygon.extremePoints_hull]
  ext x
  simp only [mem_vertexSet_iff, exists_fin_four, lInfSquarePolygon_zero, lInfSquarePolygon_one,
    lInfSquarePolygon_two, lInfSquarePolygon_three, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by rcases h with h | h | h | h <;> simp [← h],
    fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp⟩

/-- The real Lebesgue area of `lInfBall` equals `4`. -/
@[simp, grind =]
theorem volumeReal_lInfBall : volume.real lInfBall = 4 := by
  rw [← hull_lInfSquarePolygon,
    isStrictlyPosConvex_lInfSquarePolygon.measureReal_hull_eq_signedArea, signedArea_four_eq_diag]
  simp
  norm_num

/-- Real Lebesgue area in `EuclideanSpace ℝ (Fin 2)` is translation-invariant. -/
@[scoped simp, scoped grind =]
theorem volumeReal_vadd (v : EuclideanSpace ℝ (Fin 2)) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (v +ᵥ s) = volume.real s := by
  rw [measureReal_def, measure_vadd, measureReal_def]

/-- For every `r : ℝ`, `r • lInfBall` has real Lebesgue area `4 * r ^ 2`. -/
theorem volumeReal_smul_lInfBall (r : ℝ) : volume.real (r • lInfBall) = 4 * r ^ 2 := by
  rw [measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_nonneg (sq_nonneg r), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
    ← measureReal_def, volumeReal_lInfBall, mul_comm]

/-! ### 2. Coordinate Symmetries and Planar Affine Volume Scaling -/

private lemma norm_sq_plane (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Reflection across the vertical axis `(x₀, x₁) ↦ (-x₀, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    ⟨⟨⟨fun x ↦ !₂[-x 0, x 1], fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]⟩,
      fun r x ↦ by ext i; fin_cases i <;> simp⟩,
      fun x ↦ !₂[-x 0, x 1],
      fun y ↦ by ext i; fin_cases i <;> simp,
      fun y ↦ by ext i; fin_cases i <;> simp⟩
  norm_map' y := by
    change ‖(!₂[-y 0, y 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖y‖
    have h : ‖(!₂[-y 0, y 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_plane, norm_sq_plane]; simp
    nlinarith [norm_nonneg (!₂[-y 0, y 1] : EuclideanSpace ℝ (Fin 2)), norm_nonneg y]

/-- Explicit vector formula for `reflectX`. -/
theorem reflectX_apply (x : EuclideanSpace ℝ (Fin 2)) : reflectX x = !₂[-x 0, x 1] := rfl

@[simp, grind =]
theorem reflectX_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : (reflectX x) 0 = -x 0 := rfl

@[simp, grind =]
theorem reflectX_apply_one (x : EuclideanSpace ℝ (Fin 2)) : (reflectX x) 1 = x 1 := rfl

@[simp, grind =]
theorem reflectX_symm : reflectX.symm = reflectX := rfl

@[simp, grind =]
theorem reflectX_reflectX (x : EuclideanSpace ℝ (Fin 2)) : reflectX (reflectX x) = x := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem reflectX_image_lInfBall : reflectX '' lInfBall = lInfBall := by
  ext x
  simp only [Set.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa using hy,
    fun hx ↦ ⟨reflectX x, by simpa using hx, reflectX_reflectX x⟩⟩

/-- Reflection across the horizontal axis `(x₀, x₁) ↦ (x₀, -x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflectY : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    ⟨⟨⟨fun x ↦ !₂[x 0, -x 1], fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]⟩,
      fun r x ↦ by ext i; fin_cases i <;> simp⟩,
      fun x ↦ !₂[x 0, -x 1],
      fun y ↦ by ext i; fin_cases i <;> simp,
      fun y ↦ by ext i; fin_cases i <;> simp⟩
  norm_map' y := by
    change ‖(!₂[y 0, -y 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖y‖
    have h : ‖(!₂[y 0, -y 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_plane, norm_sq_plane]; simp
    nlinarith [norm_nonneg (!₂[y 0, -y 1] : EuclideanSpace ℝ (Fin 2)), norm_nonneg y]

/-- Explicit vector formula for `reflectY`. -/
theorem reflectY_apply (x : EuclideanSpace ℝ (Fin 2)) : reflectY x = !₂[x 0, -x 1] := rfl

@[simp, grind =]
theorem reflectY_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : (reflectY x) 0 = x 0 := rfl

@[simp, grind =]
theorem reflectY_apply_one (x : EuclideanSpace ℝ (Fin 2)) : (reflectY x) 1 = -x 1 := rfl

@[simp, grind =]
theorem reflectY_symm : reflectY.symm = reflectY := rfl

@[simp, grind =]
theorem reflectY_reflectY (x : EuclideanSpace ℝ (Fin 2)) : reflectY (reflectY x) = x := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem reflectY_image_lInfBall : reflectY '' lInfBall = lInfBall := by
  ext x
  simp only [Set.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa using hy,
    fun hx ↦ ⟨reflectY x, by simpa using hx, reflectY_reflectY x⟩⟩

/-- Coordinate transposition `(x₀, x₁) ↦ (x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def swapXY : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    ⟨⟨⟨fun x ↦ !₂[x 1, x 0], fun x y ↦ by ext i; fin_cases i <;> simp⟩,
      fun r x ↦ by ext i; fin_cases i <;> simp⟩,
      fun x ↦ !₂[x 1, x 0],
      fun y ↦ by ext i; fin_cases i <;> simp,
      fun y ↦ by ext i; fin_cases i <;> simp⟩
  norm_map' y := by
    change ‖(!₂[y 1, y 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖y‖
    have h : ‖(!₂[y 1, y 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_plane, norm_sq_plane]; simp [add_comm]
    nlinarith [norm_nonneg (!₂[y 1, y 0] : EuclideanSpace ℝ (Fin 2)), norm_nonneg y]

/-- Explicit vector formula for `swapXY`. -/
theorem swapXY_apply (x : EuclideanSpace ℝ (Fin 2)) : swapXY x = !₂[x 1, x 0] := rfl

@[simp, grind =]
theorem swapXY_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : (swapXY x) 0 = x 1 := rfl

@[simp, grind =]
theorem swapXY_apply_one (x : EuclideanSpace ℝ (Fin 2)) : (swapXY x) 1 = x 0 := rfl

@[simp, grind =]
theorem swapXY_symm : swapXY.symm = swapXY := rfl

@[simp, grind =]
theorem swapXY_swapXY (x : EuclideanSpace ℝ (Fin 2)) : swapXY (swapXY x) = x := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem swapXY_image_lInfBall : swapXY '' lInfBall = lInfBall := by
  ext x
  simp only [Set.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa [and_comm] using hy,
    fun hx ↦ ⟨swapXY x, by simpa [and_comm] using hx, swapXY_swapXY x⟩⟩

@[simp, grind =]
theorem lInfNorm_reflectX (x : EuclideanSpace ℝ (Fin 2)) : lInfNorm (reflectX x) = lInfNorm x := by
  simp [lInfNorm_def]

@[simp, grind =]
theorem lInfNorm_reflectY (x : EuclideanSpace ℝ (Fin 2)) : lInfNorm (reflectY x) = lInfNorm x := by
  simp [lInfNorm_def]

@[simp, grind =]
theorem lInfNorm_swapXY (x : EuclideanSpace ℝ (Fin 2)) : lInfNorm (swapXY x) = lInfNorm x := by
  simp [lInfNorm_def, max_comm]

/-- Every linear isometric equivalence of a finite-dimensional real inner product space preserves
real Lebesgue volume. -/
@[scoped simp, scoped grind =]
theorem volumeReal_image_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : E ≃ₗᵢ[ℝ] E) (s : Set E) :
    volume.real (φ '' s) = volume.real s := by
  have himg : (φ : E → E) '' s = φ.toLinearEquiv.toLinearMap '' s := rfl
  have hdet : |LinearMap.det φ.toLinearEquiv.toLinearMap| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact φ.toLinearIsometry.normDet_eq_one
  rw [himg, measureReal_def, Measure.addHaar_image_linearMap, hdet, ENNReal.ofReal_one, one_mul,
    ← measureReal_def]

/-- Every affine equivalence `e` of `EuclideanSpace ℝ (Fin 2)` scales real Lebesgue area by
`|LinearMap.det e.linear.toLinearMap|`. -/
theorem volumeReal_image_affineEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (e '' s) = |LinearMap.det e.linear.toLinearMap| * volume.real s := by
  have he (x : EuclideanSpace ℝ (Fin 2)) : e x = e 0 + e.linear x := by
    have h0 : e (x +ᵥ (0 : EuclideanSpace ℝ (Fin 2))) = e.linear x +ᵥ e 0 := e.map_vadd 0 x
    simpa [vadd_eq_add, add_comm] using h0
  have himg : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' s =
      e 0 +ᵥ (e.linear.toLinearMap '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩, (he x).symm.trans hxy⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, (he x).trans hxy⟩⟩
  rw [himg, volumeReal_vadd, measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]

end Papers.arxiv_2506_05185
