module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gert Heckman, "Exercises on the Kepler
   ellipses through a fixed point in space, after Otto Laporte", arXiv:2502.21222 (v1,
   2025-02-28), https://arxiv.org/abs/2502.21222v1. Copyright (c) 2025 Gert Heckman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Ellipse
public import Mathlib.Geometry.Euclidean.Projection

import PaperLib.Geometry.Euclidean.CircleProjection
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Ray

/-!
# Bifocal Conics, Planar Area, and Director-Circle Envelope

Euclidean conic-section geometry for Sections 3 and 4 of Gert Heckman, *Exercises on the Kepler
ellipses through a fixed point in space, after Otto Laporte* (`arXiv:2502.21222v1`): bifocal
ellipses, disks, and interiors (topology, convexity, circle $e = 0$ and segment $e = 1$ cases);
perihelion/aphelion vertices and unique polar-ray intersections; affine alignment isometries and
exact planar Lebesgue area $\pi a \sqrt{a^2 - (d(f_1, f_2)/2)^2}$ on `EuclideanSpace ℝ (Fin 2)`
and 2D submodules; director-circle perpendicular-bisector tangency, hyperplane reflection bridge,
unique converse director-circle point, and unswept complement/frontier theorems; focus-directrix
characterizations via `Metric.infDist` and `Submodule.starProjection`; and $(3, 4, 5)$ benchmarks.

## Main declarations

* `EuclideanGeometry.bifocalEllipse`, `EuclideanGeometry.bifocalDisk`,
  `EuclideanGeometry.bifocalInterior`, `EuclideanGeometry.convex_bifocalDisk`,
  `EuclideanGeometry.convex_bifocalInterior`, `EuclideanGeometry.bifocalEllipse_self_eq_sphere`,
  `EuclideanGeometry.bifocalDisk_self_eq_closedBall`,
  `EuclideanGeometry.bifocalEllipse_eq_segment_of_dist_eq`.
* `EuclideanGeometry.sub_half_dist_le_dist_of_mem_bifocalEllipse`,
  `EuclideanGeometry.dist_le_add_half_dist_of_mem_bifocalEllipse`,
  `EuclideanGeometry.bifocalPerihelion`, `EuclideanGeometry.bifocalAphelion`,
  `EuclideanGeometry.dist_eq_sub_half_dist_iff_of_mem_bifocalEllipse`,
  `EuclideanGeometry.dist_eq_add_half_dist_iff_of_mem_bifocalEllipse`,
  `EuclideanGeometry.polarFocalRadius`, `EuclideanGeometry.pos_smul_mem_bifocalEllipse_iff`.
* `EuclideanGeometry.bifocalAlignmentIsometry`,
  `EuclideanGeometry.image_axisEllipse_bifocalAlignmentIsometry`,
  `EuclideanGeometry.image_axisEllipseBoundary_bifocalAlignmentIsometry`,
  `EuclideanGeometry.measureReal_bifocalDisk_fin_two`,
  `EuclideanGeometry.measureReal_subtype_bifocalDisk`.
* `EuclideanGeometry.IsPlanarTangentLine`,
  `EuclideanGeometry.isPlanarTangentLine_perpBisector_inf_of_mem_sphere`,
  `EuclideanGeometry.perpBisector_self_reflection_mk'_orthogonal`,
  `EuclideanGeometry.isPlanarTangentLine_mk'_orthogonal_inf_of_reflection_mem_sphere`,
  `EuclideanGeometry.existsUnique_mem_sphere_perpBisector_of_isPlanarTangentLine`,
  `EuclideanGeometry.compl_biUnion_perpBisector_eq_bifocalInterior`,
  `EuclideanGeometry.frontier_subtype_bifocalInterior`.
* `EuclideanGeometry.infDist_mk'_orthogonal`,
  `EuclideanGeometry.norm_sub_starProjection_orthogonal`,
  `EuclideanGeometry.mem_bifocalEllipse_iff_focus_directrix`,
  `EuclideanGeometry.mem_bifocalEllipse_iff_focus_directrix_starProjection`.
* `EuclideanGeometry.benchmarkFocusLeft`, `EuclideanGeometry.benchmarkFocusRight`,
  `EuclideanGeometry.measureReal_bifocalDisk_benchmark`,
  `EuclideanGeometry.isPlanarTangentLine_benchmark`.

## Source correspondence

* Section 3 (, lines 188–320 of `arXiv:2502.21222v1`):
  * Lines 191–200: `bifocalEllipse`, `bifocalDisk`, `bifocalInterior`,
    `bifocalEllipse_self_eq_sphere`, `bifocalDisk_self_eq_closedBall`,
    `bifocalEllipse_eq_segment_of_dist_eq`.
  * Lines 260–272: `two_mul_le_dist_add_dist_of_mem_perpBisector`,
    `isPlanarTangentLine_perpBisector_inf_of_mem_sphere`.
  * Lines 307–308: `measureReal_bifocalDisk_fin_two`, `measureReal_subtype_bifocalDisk`.
* Section 4 (, lines 321–437 of
  `arXiv:2502.21222v1`):
  * Lines 339–344: `sub_half_dist_le_dist_of_mem_bifocalEllipse`,
    `dist_le_add_half_dist_of_mem_bifocalEllipse`, `bifocalPerihelion`, `bifocalAphelion`,
    `dist_eq_sub_half_dist_iff_of_mem_bifocalEllipse`,
    `dist_eq_add_half_dist_iff_of_mem_bifocalEllipse`, `pos_smul_mem_bifocalEllipse_iff`.
  * Lines 369–376 & 428–437: `infDist_mk'_orthogonal`, `norm_sub_starProjection_orthogonal`,
    `mem_bifocalEllipse_iff_focus_directrix`,
    `mem_bifocalEllipse_iff_focus_directrix_starProjection`.
  * Lines 384–426: `IsPlanarTangentLine`, `perpBisector_self_reflection_mk'_orthogonal`,
    `isPlanarTangentLine_mk'_orthogonal_inf_of_reflection_mem_sphere`,
    `existsUnique_mem_sphere_perpBisector_of_isPlanarTangentLine`,
    `compl_biUnion_perpBisector_eq_bifocalInterior`, `frontier_subtype_bifocalInterior`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_21222

open AffineSubspace MeasureTheory Set
open scoped InnerProductSpace

namespace EuclideanGeometry

open _root_.EuclideanGeometry

/-! ### Bifocal Ellipse, Disk, and Interior -/

section MetricBifocal

variable {E : Type*} [MetricSpace E]

/-- The bifocal ellipse `{q | dist q f₁ + dist q f₂ = 2 * a}`. -/
def bifocalEllipse (f₁ f₂ : E) (a : ℝ) : Set E := {q | dist q f₁ + dist q f₂ = 2 * a}

theorem bifocalEllipse_def (f₁ f₂ : E) (a : ℝ) :
    bifocalEllipse f₁ f₂ a = {q | dist q f₁ + dist q f₂ = 2 * a} := rfl

@[simp, grind =] theorem mem_bifocalEllipse_iff {f₁ f₂ q : E} {a : ℝ} :
    q ∈ bifocalEllipse f₁ f₂ a ↔ dist q f₁ + dist q f₂ = 2 * a := Iff.rfl

/-- Symmetry of `bifocalEllipse` in its two foci. -/
theorem bifocalEllipse_comm (f₁ f₂ : E) (a : ℝ) :
    bifocalEllipse f₁ f₂ a = bifocalEllipse f₂ f₁ a := by ext q; simp [add_comm]

/-- The closed bifocal disk `{q | dist q f₁ + dist q f₂ ≤ 2 * a}`. -/
def bifocalDisk (f₁ f₂ : E) (a : ℝ) : Set E := {q | dist q f₁ + dist q f₂ ≤ 2 * a}

theorem bifocalDisk_def (f₁ f₂ : E) (a : ℝ) :
    bifocalDisk f₁ f₂ a = {q | dist q f₁ + dist q f₂ ≤ 2 * a} := rfl

@[simp, grind =] theorem mem_bifocalDisk_iff {f₁ f₂ q : E} {a : ℝ} :
    q ∈ bifocalDisk f₁ f₂ a ↔ dist q f₁ + dist q f₂ ≤ 2 * a := Iff.rfl

/-- Symmetry of `bifocalDisk` in its two foci. -/
theorem bifocalDisk_comm (f₁ f₂ : E) (a : ℝ) :
    bifocalDisk f₁ f₂ a = bifocalDisk f₂ f₁ a := by ext q; simp [add_comm]

/-- Every bifocal ellipse is contained in the corresponding closed bifocal disk. -/
theorem bifocalEllipse_subset_bifocalDisk (f₁ f₂ : E) (a : ℝ) :
    bifocalEllipse f₁ f₂ a ⊆ bifocalDisk f₁ f₂ a :=
  fun _ h ↦ mem_bifocalDisk_iff.mpr (mem_bifocalEllipse_iff.mp h).le

/-- The open bifocal interior `{q | dist q f₁ + dist q f₂ < 2 * a}`. -/
def bifocalInterior (f₁ f₂ : E) (a : ℝ) : Set E := {q | dist q f₁ + dist q f₂ < 2 * a}

theorem bifocalInterior_def (f₁ f₂ : E) (a : ℝ) :
    bifocalInterior f₁ f₂ a = {q | dist q f₁ + dist q f₂ < 2 * a} := rfl

@[simp, grind =] theorem mem_bifocalInterior_iff {f₁ f₂ q : E} {a : ℝ} :
    q ∈ bifocalInterior f₁ f₂ a ↔ dist q f₁ + dist q f₂ < 2 * a := Iff.rfl

/-- Symmetry of `bifocalInterior` in its two foci. -/
theorem bifocalInterior_comm (f₁ f₂ : E) (a : ℝ) :
    bifocalInterior f₁ f₂ a = bifocalInterior f₂ f₁ a := by ext q; simp [add_comm]

/-- Every open bifocal interior is contained in the corresponding closed bifocal disk. -/
theorem bifocalInterior_subset_bifocalDisk (f₁ f₂ : E) (a : ℝ) :
    bifocalInterior f₁ f₂ a ⊆ bifocalDisk f₁ f₂ a :=
  fun _ h ↦ mem_bifocalDisk_iff.mpr (mem_bifocalInterior_iff.mp h).le

/-- Every bifocal ellipse is closed. -/
theorem isClosed_bifocalEllipse (f₁ f₂ : E) (a : ℝ) : IsClosed (bifocalEllipse f₁ f₂ a) :=
  isClosed_eq ((continuous_id.dist continuous_const).add (continuous_id.dist continuous_const))
    continuous_const

/-- Every closed bifocal disk is closed. -/
theorem isClosed_bifocalDisk (f₁ f₂ : E) (a : ℝ) : IsClosed (bifocalDisk f₁ f₂ a) :=
  isClosed_le ((continuous_id.dist continuous_const).add (continuous_id.dist continuous_const))
    continuous_const

/-- Every open bifocal interior is open. -/
theorem isOpen_bifocalInterior (f₁ f₂ : E) (a : ℝ) : IsOpen (bifocalInterior f₁ f₂ a) :=
  isOpen_lt ((continuous_id.dist continuous_const).add (continuous_id.dist continuous_const))
    continuous_const

private lemma bifocalDisk_subset_closedBall_left (f₁ f₂ : E) (a : ℝ) :
    bifocalDisk f₁ f₂ a ⊆ Metric.closedBall f₁ (2 * a) := fun q hq ↦ by
  rw [Metric.mem_closedBall]; linarith [mem_bifocalDisk_iff.mp hq, dist_nonneg (x := q) (y := f₂)]

/-- Every closed bifocal disk is metrically bounded. -/
theorem isBounded_bifocalDisk (f₁ f₂ : E) (a : ℝ) : Bornology.IsBounded (bifocalDisk f₁ f₂ a) :=
  Metric.isBounded_closedBall.subset (bifocalDisk_subset_closedBall_left f₁ f₂ a)

/-- Every open bifocal interior is metrically bounded. -/
theorem isBounded_bifocalInterior (f₁ f₂ : E) (a : ℝ) :
    Bornology.IsBounded (bifocalInterior f₁ f₂ a) :=
  (isBounded_bifocalDisk f₁ f₂ a).subset (bifocalInterior_subset_bifocalDisk f₁ f₂ a)

/-- In a proper metric space, every closed bifocal disk is compact. -/
theorem isCompact_bifocalDisk [ProperSpace E] (f₁ f₂ : E) (a : ℝ) :
    IsCompact (bifocalDisk f₁ f₂ a) :=
  (isCompact_closedBall f₁ (2 * a)).of_isClosed_subset (isClosed_bifocalDisk f₁ f₂ a)
    (bifocalDisk_subset_closedBall_left f₁ f₂ a)

/-- In a proper metric space, every bifocal ellipse is compact. -/
theorem isCompact_bifocalEllipse [ProperSpace E] (f₁ f₂ : E) (a : ℝ) :
    IsCompact (bifocalEllipse f₁ f₂ a) :=
  (isCompact_bifocalDisk f₁ f₂ a).of_isClosed_subset (isClosed_bifocalEllipse f₁ f₂ a)
    (bifocalEllipse_subset_bifocalDisk f₁ f₂ a)

/-- Circle specialization ($e = 0$): `bifocalEllipse f f a = Metric.sphere f a`. -/
theorem bifocalEllipse_self_eq_sphere (f : E) (a : ℝ) :
    bifocalEllipse f f a = Metric.sphere f a := by
  ext q; simp only [mem_bifocalEllipse_iff, Metric.mem_sphere]; constructor <;> intro h <;> linarith

/-- Closed-ball specialization ($e = 0$): `bifocalDisk f f a = Metric.closedBall f a`. -/
theorem bifocalDisk_self_eq_closedBall (f : E) (a : ℝ) :
    bifocalDisk f f a = Metric.closedBall f a := by
  ext q; simp only [mem_bifocalDisk_iff, Metric.mem_closedBall]
  constructor <;> intro h <;> linarith

/-- Perihelion focal-distance lower bound: `a - dist f₁ f₂ / 2 ≤ dist q f₁` on `bifocalEllipse`. -/
theorem sub_half_dist_le_dist_of_mem_bifocalEllipse {f₁ f₂ q : E} {a : ℝ}
    (hq : q ∈ bifocalEllipse f₁ f₂ a) : a - dist f₁ f₂ / 2 ≤ dist q f₁ := by
  linarith [mem_bifocalEllipse_iff.mp hq, dist_triangle q f₁ f₂]

/-- Aphelion focal-distance upper bound: `dist q f₁ ≤ a + dist f₁ f₂ / 2` on `bifocalEllipse`. -/
theorem dist_le_add_half_dist_of_mem_bifocalEllipse {f₁ f₂ q : E} {a : ℝ}
    (hq : q ∈ bifocalEllipse f₁ f₂ a) : dist q f₁ ≤ a + dist f₁ f₂ / 2 := by
  have htri : dist q f₁ ≤ dist q f₂ + dist f₁ f₂ := by
    simpa [dist_comm f₂ f₁] using dist_triangle q f₂ f₁
  linarith [mem_bifocalEllipse_iff.mp hq]

end MetricBifocal

section NormedGroupBifocal

variable {E : Type*} [NormedAddCommGroup E]

/-- Norm characterization of `bifocalEllipse` in a normed additive group. -/
theorem mem_bifocalEllipse_iff_norm {f₁ f₂ q : E} {a : ℝ} :
    q ∈ bifocalEllipse f₁ f₂ a ↔ ‖q - f₁‖ + ‖q - f₂‖ = 2 * a := by simp [dist_eq_norm]

/-- Norm characterization of `bifocalDisk` in a normed additive group. -/
theorem mem_bifocalDisk_iff_norm {f₁ f₂ q : E} {a : ℝ} :
    q ∈ bifocalDisk f₁ f₂ a ↔ ‖q - f₁‖ + ‖q - f₂‖ ≤ 2 * a := by simp [dist_eq_norm]

/-- Norm characterization of `bifocalInterior` in a normed additive group. -/
theorem mem_bifocalInterior_iff_norm {f₁ f₂ q : E} {a : ℝ} :
    q ∈ bifocalInterior f₁ f₂ a ↔ ‖q - f₁‖ + ‖q - f₂‖ < 2 * a := by simp [dist_eq_norm]

end NormedGroupBifocal

section NormedSpaceBifocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_combo_sub_le (x y f : E) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) : ‖(u • x + v • y) - f‖ ≤ u * ‖x - f‖ + v * ‖y - f‖ := by
  have hsub : (u • x + v • y) - f = u • (x - f) + v • (y - f) := by
    calc
      (u • x + v • y) - f = (u • x + v • y) - (u + v) • f := by rw [huv, one_smul]
      _ = u • (x - f) + v • (y - f) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]
  exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg hu, norm_smul_of_nonneg hv])

/-- Every closed bifocal disk in a real normed space is convex. -/
theorem convex_bifocalDisk (f₁ f₂ : E) (a : ℝ) : Convex ℝ (bifocalDisk f₁ f₂ a) := by
  intro x hx y hy u v hu hv huv
  rw [mem_bifocalDisk_iff_norm] at hx hy ⊢
  have h1 := norm_combo_sub_le x y f₁ hu hv huv
  have h2 := norm_combo_sub_le x y f₂ hu hv huv
  have hux := mul_le_mul_of_nonneg_left hx hu
  have hvy := mul_le_mul_of_nonneg_left hy hv
  have h2a : u * (2 * a) + v * (2 * a) = 2 * a := by rw [← add_mul, huv, one_mul]
  linarith

/-- Every open bifocal interior in a real normed space is convex. -/
theorem convex_bifocalInterior (f₁ f₂ : E) (a : ℝ) : Convex ℝ (bifocalInterior f₁ f₂ a) := by
  intro x hx y hy u v hu hv huv
  rw [mem_bifocalInterior_iff_norm] at hx hy ⊢
  have h1 := norm_combo_sub_le x y f₁ hu hv huv
  have h2 := norm_combo_sub_le x y f₂ hu hv huv
  have h2a : u * (2 * a) + v * (2 * a) = 2 * a := by rw [← add_mul, huv, one_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simp only [zero_mul, zero_add, one_mul] at h1 h2; linarith
  · have hux := mul_lt_mul_of_pos_left hx hu_pos
    have hvy := mul_le_mul_of_nonneg_left hy.le hv
    linarith

end NormedSpaceBifocal

/-! ### Segment Degeneration, Perihelion/Aphelion, and Unique Polar-Ray Intersection -/

section FocalExtrema

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Degenerate line-segment specialization ($e = 1$): if `dist f₁ f₂ = 2 * a`, then
`bifocalEllipse f₁ f₂ a = segment ℝ f₁ f₂`. -/
theorem bifocalEllipse_eq_segment_of_dist_eq {f₁ f₂ : E} {a : ℝ} (h : dist f₁ f₂ = 2 * a) :
    bifocalEllipse f₁ f₂ a = segment ℝ f₁ f₂ := by
  ext q
  rw [mem_bifocalEllipse_iff, ← h, dist_eq_norm, dist_comm q f₂, dist_eq_norm,
    dist_comm f₁ f₂, dist_eq_norm, show f₂ - f₁ = (q - f₁) + (f₂ - q) by abel,
    eq_comm, norm_add_eq_iff_real, mem_segment_iff_sameRay, sameRay_iff_norm_smul_eq, eq_comm]

/-- The perihelion vertex of `bifocalEllipse f₁ f₂ a` with respect to primary focus `f₁`. -/
noncomputable def bifocalPerihelion (f₁ f₂ : E) (a : ℝ) : E :=
  f₁ - ((a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁)

theorem bifocalPerihelion_def (f₁ f₂ : E) (a : ℝ) :
    bifocalPerihelion f₁ f₂ a = f₁ - ((a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) := rfl

/-- The aphelion vertex of `bifocalEllipse f₁ f₂ a` with respect to primary focus `f₁`. -/
noncomputable def bifocalAphelion (f₁ f₂ : E) (a : ℝ) : E :=
  f₁ + ((a + dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁)

theorem bifocalAphelion_def (f₁ f₂ : E) (a : ℝ) :
    bifocalAphelion f₁ f₂ a = f₁ + ((a + dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) := rfl

/-- For `f₁ ≠ f₂` and `dist f₁ f₂ ≤ 2 * a`, `bifocalPerihelion f₁ f₂ a` lies at distance
`a - dist f₁ f₂ / 2` from `f₁`. -/
theorem dist_bifocalPerihelion_left {f₁ f₂ : E} {a : ℝ} (hne : f₁ ≠ f₂)
    (ha : dist f₁ f₂ ≤ 2 * a) :
    dist (bifocalPerihelion f₁ f₂ a) f₁ = a - dist f₁ f₂ / 2 := by
  have hd : 0 < dist f₁ f₂ := dist_pos.mpr hne
  rw [bifocalPerihelion_def, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, ← dist_eq_norm, dist_comm f₂ f₁,
    abs_of_nonneg (div_nonneg (by linarith) hd.le), div_mul_cancel₀ _ hd.ne']

/-- For `f₁ ≠ f₂` and `dist f₁ f₂ ≤ 2 * a`, `bifocalPerihelion f₁ f₂ a` belongs to
`bifocalEllipse f₁ f₂ a`. -/
theorem bifocalPerihelion_mem_bifocalEllipse {f₁ f₂ : E} {a : ℝ} (hne : f₁ ≠ f₂)
    (ha : dist f₁ f₂ ≤ 2 * a) :
    bifocalPerihelion f₁ f₂ a ∈ bifocalEllipse f₁ f₂ a := by
  have hd : 0 < dist f₁ f₂ := dist_pos.mpr hne
  have hsub : bifocalPerihelion f₁ f₂ a - f₂ =
      -((a + dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) := by
    rw [bifocalPerihelion_def, show f₁ - ((a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) - f₂ =
      (-1 - (a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) by rw [sub_smul, neg_one_smul]; abel]
    congr 1; field_simp [hd.ne']; ring
  have hd2 : dist (bifocalPerihelion f₁ f₂ a) f₂ = a + dist f₁ f₂ / 2 := by
    rw [dist_eq_norm, hsub, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
      dist_comm f₂ f₁, abs_of_pos (div_pos (by linarith) hd), div_mul_cancel₀ _ hd.ne']
  rw [mem_bifocalEllipse_iff, dist_bifocalPerihelion_left hne ha, hd2]; ring

/-- Unique perihelion characterization on `bifocalEllipse f₁ f₂ a`. -/
theorem dist_eq_sub_half_dist_iff_of_mem_bifocalEllipse {f₁ f₂ q : E} {a : ℝ}
    (hne : f₁ ≠ f₂) (ha : dist f₁ f₂ < 2 * a) (hq : q ∈ bifocalEllipse f₁ f₂ a) :
    dist q f₁ = a - dist f₁ f₂ / 2 ↔ q = bifocalPerihelion f₁ f₂ a := by
  refine ⟨fun hdist ↦ ?_, fun hq_eq ↦ hq_eq ▸ dist_bifocalPerihelion_left hne ha.le⟩
  have hd : 0 < dist f₁ f₂ := dist_pos.mpr hne
  have hq1 : ‖q - f₁‖ = a - dist f₁ f₂ / 2 := by rwa [← dist_eq_norm]
  have hq2 : ‖q - f₂‖ = a + dist f₁ f₂ / 2 := by
    rw [← dist_eq_norm]; linarith [mem_bifocalEllipse_iff.mp hq]
  have hf : ‖f₁ - f₂‖ = dist f₁ f₂ := (dist_eq_norm f₁ f₂).symm
  have hsmul := norm_add_eq_iff_real.mp (show ‖(q - f₁) + (f₁ - f₂)‖ = ‖q - f₁‖ + ‖f₁ - f₂‖ by
    rw [sub_add_sub_cancel, hq2, hq1, hf]; ring)
  rw [hf, hq1, show f₁ - f₂ = -(f₂ - f₁) by abel, smul_neg] at hsmul
  have hqf : q - f₁ = -(((a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁)) := by
    apply smul_right_injective E hd.ne'; dsimp only
    rw [hsmul, smul_neg, smul_smul, mul_div_cancel₀ _ hd.ne']
  rw [bifocalPerihelion_def, sub_eq_iff_eq_add.mp hqf]; abel

/-- For `f₁ ≠ f₂` and `dist f₁ f₂ ≤ 2 * a`, `bifocalAphelion f₁ f₂ a` lies at distance
`a + dist f₁ f₂ / 2` from `f₁`. -/
theorem dist_bifocalAphelion_left {f₁ f₂ : E} {a : ℝ} (hne : f₁ ≠ f₂)
    (ha : dist f₁ f₂ ≤ 2 * a) :
    dist (bifocalAphelion f₁ f₂ a) f₁ = a + dist f₁ f₂ / 2 := by
  have hd : 0 < dist f₁ f₂ := dist_pos.mpr hne
  rw [bifocalAphelion_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    ← dist_eq_norm, dist_comm f₂ f₁, abs_of_pos (div_pos (by linarith) hd),
    div_mul_cancel₀ _ hd.ne']

/-- For `f₁ ≠ f₂` and `dist f₁ f₂ ≤ 2 * a`, `bifocalAphelion f₁ f₂ a` belongs to
`bifocalEllipse f₁ f₂ a`. -/
theorem bifocalAphelion_mem_bifocalEllipse {f₁ f₂ : E} {a : ℝ} (hne : f₁ ≠ f₂)
    (ha : dist f₁ f₂ ≤ 2 * a) :
    bifocalAphelion f₁ f₂ a ∈ bifocalEllipse f₁ f₂ a := by
  have hd : 0 < dist f₁ f₂ := dist_pos.mpr hne
  have hsub : bifocalAphelion f₁ f₂ a - f₂ =
      ((a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) := by
    rw [bifocalAphelion_def, show f₁ + ((a + dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) - f₂ =
      (-1 + (a + dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) by rw [add_smul, neg_one_smul]; abel]
    congr 1; field_simp [hd.ne']; ring
  have hd2 : dist (bifocalAphelion f₁ f₂ a) f₂ = a - dist f₁ f₂ / 2 := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm f₂ f₁,
      abs_of_nonneg (div_nonneg (by linarith) hd.le), div_mul_cancel₀ _ hd.ne']
  rw [mem_bifocalEllipse_iff, dist_bifocalAphelion_left hne ha, hd2]; ring

/-- Unique aphelion characterization on `bifocalEllipse f₁ f₂ a`. -/
theorem dist_eq_add_half_dist_iff_of_mem_bifocalEllipse {f₁ f₂ q : E} {a : ℝ}
    (hne : f₁ ≠ f₂) (ha : dist f₁ f₂ < 2 * a) (hq : q ∈ bifocalEllipse f₁ f₂ a) :
    dist q f₁ = a + dist f₁ f₂ / 2 ↔ q = bifocalAphelion f₁ f₂ a := by
  refine ⟨fun hdist ↦ ?_, fun hq_eq ↦ hq_eq ▸ dist_bifocalAphelion_left hne ha.le⟩
  have hd : 0 < dist f₁ f₂ := dist_pos.mpr hne
  have hq1 : ‖q - f₁‖ = a + dist f₁ f₂ / 2 := by rwa [← dist_eq_norm]
  have hq2 : ‖q - f₂‖ = a - dist f₁ f₂ / 2 := by
    rw [← dist_eq_norm]; linarith [mem_bifocalEllipse_iff.mp hq]
  have hf : ‖f₂ - f₁‖ = dist f₁ f₂ := by rw [← dist_eq_norm, dist_comm]
  have hsmul := norm_add_eq_iff_real.mp (show ‖(q - f₂) + (f₂ - f₁)‖ = ‖q - f₂‖ + ‖f₂ - f₁‖ by
    rw [sub_add_sub_cancel, hq1, hq2, hf]; ring)
  rw [hf, hq2] at hsmul
  have hqf2 : q - f₂ = ((a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) := by
    apply smul_right_injective E hd.ne'; dsimp only
    rw [hsmul, smul_smul, mul_div_cancel₀ _ hd.ne']
  rw [sub_eq_iff_eq_add.mp hqf2, bifocalAphelion_def,
    show ((a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) + f₂ =
      f₁ + (1 + (a - dist f₁ f₂ / 2) / dist f₁ f₂) • (f₂ - f₁) by rw [add_smul, one_smul]; abel]
  congr 2; field_simp [hd.ne']; ring

/-- Polar focal radius `(4 * a ^ 2 - ‖f₂ - f₁‖ ^ 2) / (4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ)`. -/
noncomputable def polarFocalRadius (f₁ f₂ u : E) (a : ℝ) : ℝ :=
  (4 * a ^ 2 - ‖f₂ - f₁‖ ^ 2) / (4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ)

theorem polarFocalRadius_def (f₁ f₂ u : E) (a : ℝ) :
    polarFocalRadius f₁ f₂ u a =
      (4 * a ^ 2 - ‖f₂ - f₁‖ ^ 2) / (4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ) := rfl

/-- Unique positive polar-ray intersection with `bifocalEllipse f₁ f₂ a` for `dist f₁ f₂ < 2 * a`
and any unit vector `u` (`‖u‖ = 1`). -/
theorem pos_smul_mem_bifocalEllipse_iff {f₁ f₂ u : E} {a : ℝ}
    (ha : dist f₁ f₂ < 2 * a) (hu : ‖u‖ = 1) :
    0 < 4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ ∧
    0 < (4 * a ^ 2 - ‖f₂ - f₁‖ ^ 2) / (4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ) ∧
    (4 * a ^ 2 - ‖f₂ - f₁‖ ^ 2) / (4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ) < 2 * a ∧
    f₁ + ((4 * a ^ 2 - ‖f₂ - f₁‖ ^ 2) / (4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ)) • u ∈
      bifocalEllipse f₁ f₂ a ∧
    ∀ r : ℝ, (0 < r ∧ f₁ + r • u ∈ bifocalEllipse f₁ f₂ a) ↔
      r = (4 * a ^ 2 - ‖f₂ - f₁‖ ^ 2) / (4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ) := by
  have hnorm_lt : ‖f₂ - f₁‖ < 2 * a := by rwa [← dist_eq_norm, dist_comm]
  have hinner_le : ⟪u, f₂ - f₁⟫_ℝ ≤ ‖f₂ - f₁‖ :=
    (abs_le.mp (by simpa [hu] using abs_real_inner_le_norm u (f₂ - f₁))).2
  set D : ℝ := 4 * a - 2 * ⟪u, f₂ - f₁⟫_ℝ
  set N : ℝ := 4 * a ^ 2 - ‖f₂ - f₁‖ ^ 2
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hN_pos : 0 < N := by dsimp [N]; nlinarith [norm_nonneg (f₂ - f₁)]
  set ρ : ℝ := N / D
  have hρ_pos : 0 < ρ := div_pos hN_pos hD_pos
  have hρ_lt : ρ < 2 * a := by
    rw [div_lt_iff₀ hD_pos]; dsimp [N, D]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hnorm_lt), norm_nonneg (f₂ - f₁)]
  have hchar : ∀ r : ℝ, (0 < r ∧ f₁ + r • u ∈ bifocalEllipse f₁ f₂ a) ↔ r = ρ := fun r ↦ by
    rw [mem_bifocalEllipse_iff_norm, add_sub_cancel_left]
    constructor
    · rintro ⟨hr, hsum⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one] at hsum
      have hsq : ‖r • u - (f₂ - f₁)‖ ^ 2 = (2 * a - r) ^ 2 := by
        rw [show r • u - (f₂ - f₁) = f₁ + r • u - f₂ by abel]; congr 1; linarith
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one,
        real_inner_smul_left] at hsq
      exact (eq_div_iff hD_pos.ne').mpr (by dsimp [D, N]; linarith)
    · rintro rfl
      refine ⟨hρ_pos, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hu, mul_one,
        show f₁ + ρ • u - f₂ = ρ • u - (f₂ - f₁) by abel]
      have hlin : ρ * D = N := div_mul_cancel₀ N hD_pos.ne'
      have hsq : ‖ρ • u - (f₂ - f₁)‖ ^ 2 = (2 * a - ρ) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hu, mul_one,
          real_inner_smul_left]
        dsimp [D, N] at hlin; linarith
      have hnorm_eq : ‖ρ • u - (f₂ - f₁)‖ = 2 * a - ρ :=
        (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp hsq
      linarith
  exact ⟨hD_pos, hρ_pos, hρ_lt, ((hchar ρ).mpr rfl).2, hchar⟩

end FocalExtrema

/-! ### Exact 2D Planar Area of `bifocalDisk` -/

section PlanarArea

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

/-- Planar rotation linear isometry `(x₀, x₁) ↦ (c x₀ - s x₁, s x₀ + c x₁)` for `c^2 + s^2 = 1`. -/
noncomputable def planarRotation (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1]
  invFun y := WithLp.toLp 2 ![c * y 0 + s * y 1, -s * y 0 + c * y 1]
  left_inv x := by
    ext i; fin_cases i
    · change c * (c * x 0 - s * x 1) + s * (s * x 0 + c * x 1) = x 0; linear_combination x 0 * hcs
    · change -s * (c * x 0 - s * x 1) + c * (s * x 0 + c * x 1) = x 1; linear_combination x 1 * hcs
  right_inv y := by
    ext i; fin_cases i
    · change c * (c * y 0 + s * y 1) - s * (-s * y 0 + c * y 1) = y 0; linear_combination y 0 * hcs
    · change s * (c * y 0 + s * y 1) + c * (-s * y 0 + c * y 1) = y 1; linear_combination y 1 * hcs
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    change ‖(WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1] :
      EuclideanSpace ℝ (Fin 2))‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_fin2, norm_sq_fin2]
    change (c * x 0 - s * x 1) ^ 2 + (s * x 0 + c * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs

/-- Linear isometry on `EuclideanSpace ℝ (Fin 2)` aligning axis `0` with `f₂ - f₁`. -/
noncomputable def bifocalLinearIsometry (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if h : f₂ - f₁ = 0 then
    LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  else
    planarRotation ((f₂ 0 - f₁ 0) / ‖f₂ - f₁‖) ((f₂ 1 - f₁ 1) / ‖f₂ - f₁‖) (by
      have hn : ‖f₂ - f₁‖ ≠ 0 := norm_ne_zero_iff.mpr h
      have hsq : ‖f₂ - f₁‖ ^ 2 = (f₂ 0 - f₁ 0) ^ 2 + (f₂ 1 - f₁ 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      field_simp [hn]; linarith)

private lemma bifocalLinearIsometry_pos_focus (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    bifocalLinearIsometry f₁ f₂ (WithLp.toLp 2 ![dist f₁ f₂ / 2, 0]) =
      (1 / 2 : ℝ) • (f₂ - f₁) := by
  dsimp [bifocalLinearIsometry]
  split_ifs with h
  · have hdist : dist f₁ f₂ = 0 := by rw [dist_comm, dist_eq_norm, h, norm_zero]
    ext i; fin_cases i <;> simp [h, hdist]
  · have hn_eq : ‖f₂ - f₁‖ = dist f₁ f₂ := by rw [← dist_eq_norm, dist_comm]
    have hd : dist f₁ f₂ ≠ 0 := by rw [← hn_eq]; exact norm_ne_zero_iff.mpr h
    ext i; fin_cases i <;> simp [planarRotation, hn_eq] <;> field_simp [hd]

/-- Affine isometry on `EuclideanSpace ℝ (Fin 2)` mapping `(±dist f₁ f₂ / 2, 0)` to `f₁, f₂`. -/
noncomputable def bifocalAlignmentIsometry (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (bifocalLinearIsometry f₁ f₂).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ ((1 / 2 : ℝ) • (f₁ + f₂)))

theorem bifocalAlignmentIsometry_apply (f₁ f₂ x : EuclideanSpace ℝ (Fin 2)) :
    bifocalAlignmentIsometry f₁ f₂ x =
      bifocalLinearIsometry f₁ f₂ x + (1 / 2 : ℝ) • (f₁ + f₂) := rfl

private lemma bifocalAlignmentIsometry_foci (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    bifocalAlignmentIsometry f₁ f₂ (WithLp.toLp 2 ![-(dist f₁ f₂ / 2), 0]) = f₁ ∧
    bifocalAlignmentIsometry f₁ f₂ (WithLp.toLp 2 ![dist f₁ f₂ / 2, 0]) = f₂ := by
  have hneg : (WithLp.toLp 2 ![-(dist f₁ f₂ / 2), 0] : EuclideanSpace ℝ (Fin 2)) =
      -(WithLp.toLp 2 ![dist f₁ f₂ / 2, 0]) := by ext i; fin_cases i <;> simp
  refine ⟨?_, ?_⟩
  · rw [bifocalAlignmentIsometry_apply, hneg, map_neg, bifocalLinearIsometry_pos_focus]
    ext i; simp; ring
  · rw [bifocalAlignmentIsometry_apply, bifocalLinearIsometry_pos_focus]; ext i; simp; ring

private lemma centered_bifocal_compare {a c : ℝ} (hc : 0 ≤ c) (hca : c < a)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / Real.sqrt (a ^ 2 - c ^ 2) ^ 2 ≤ 1 ↔
      dist p (WithLp.toLp 2 ![-c, 0]) + dist p (WithLp.toLp 2 ![c, 0]) ≤ 2 * a) ∧
    (p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / Real.sqrt (a ^ 2 - c ^ 2) ^ 2 = 1 ↔
      dist p (WithLp.toLp 2 ![-c, 0]) + dist p (WithLp.toLp 2 ![c, 0]) = 2 * a) := by
  have ha : 0 < a := by linarith
  have hb2_pos : 0 < a ^ 2 - c ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hc ha.le).mpr hca)
  have hb_sq : Real.sqrt (a ^ 2 - c ^ 2) ^ 2 = a ^ 2 - c ^ 2 := Real.sq_sqrt hb2_pos.le
  have hb : 0 < Real.sqrt (a ^ 2 - c ^ 2) := Real.sqrt_pos.mpr hb2_pos
  set b : ℝ := Real.sqrt (a ^ 2 - c ^ 2)
  set x : ℝ := p 0; set y : ℝ := p 1
  set d₁ : ℝ := dist p (WithLp.toLp 2 ![-c, 0]); set d₂ : ℝ := dist p (WithLp.toLp 2 ![c, 0])
  have hd₁0 : 0 ≤ d₁ := dist_nonneg
  have hd₂0 : 0 ≤ d₂ := dist_nonneg
  have hd₁_sq : d₁ ^ 2 = (x + c) ^ 2 + y ^ 2 := by
    dsimp [d₁]; rw [dist_eq_norm, norm_sq_fin2]; simp [x, y]
  have hd₂_sq : d₂ ^ 2 = (x - c) ^ 2 + y ^ 2 := by
    dsimp [d₂]; rw [dist_eq_norm, norm_sq_fin2]; simp [x, y]
  have hid₁ :
      (a ^ 2 + c * x) ^ 2 - (a * d₁) ^ 2 = a ^ 2 * b ^ 2 - (b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2) := by
    rw [mul_pow, hd₁_sq, hb_sq]; ring
  have hid₂ :
      (a ^ 2 - c * x) ^ 2 - (a * d₂) ^ 2 = a ^ 2 * b ^ 2 - (b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2) := by
    rw [mul_pow, hd₂_sq, hb_sq]; ring
  have hdiff : d₁ ^ 2 - d₂ ^ 2 = 4 * c * x := by rw [hd₁_sq, hd₂_sq]; ring
  have hab_pos : 0 < a ^ 2 * b ^ 2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have hmul : (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2) * (a ^ 2 * b ^ 2) = b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 :=
    by field_simp [ha.ne', hb.ne']
  have hfrac_le : x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 ≤ 1 ↔
      b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 ≤ a ^ 2 * b ^ 2 := by
    rw [← mul_le_mul_iff_left₀ hab_pos, one_mul, hmul]
  have hfrac_eq : x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1 ↔
      b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
    rw [← mul_left_inj' hab_pos.ne', one_mul, hmul]
  have hcx_nonneg : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 ≤ a ^ 2 * b ^ 2 →
      0 ≤ a ^ 2 + c * x ∧ 0 ≤ a ^ 2 - c * x := fun hle ↦ by
    have hay : 0 ≤ a ^ 2 * y ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg y)
    have hbx : b ^ 2 * x ^ 2 ≤ b ^ 2 * a ^ 2 := by linarith
    have hx_sq : x ^ 2 ≤ a ^ 2 := le_of_mul_le_mul_left hbx (sq_pos_of_pos hb)
    have habs : |x| ≤ a := by have h1 := sq_le_sq.mp hx_sq; rwa [abs_of_pos ha] at h1
    obtain ⟨hx_ge, hx_le⟩ := abs_le.mp habs
    have hca_mul : c * a ≤ a * a := mul_le_mul_of_nonneg_right hca.le ha.le
    have hc1 : c * (-a) ≤ c * x := mul_le_mul_of_nonneg_left hx_ge hc
    have hc2 : c * x ≤ c * a := mul_le_mul_of_nonneg_left hx_le hc
    exact ⟨by ring_nf at hca_mul hc1 ⊢; linarith, by ring_nf at hca_mul hc2 ⊢; linarith⟩
  have hle_iff : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 ≤ a ^ 2 * b ^ 2 ↔ d₁ + d₂ ≤ 2 * a := by
    constructor
    · intro hle
      obtain ⟨hcx1, hcx2⟩ := hcx_nonneg hle
      have had1 : a * d₁ ≤ a ^ 2 + c * x :=
        (sq_le_sq₀ (mul_nonneg ha.le hd₁0) hcx1).mp (by linarith)
      have had2 : a * d₂ ≤ a ^ 2 - c * x :=
        (sq_le_sq₀ (mul_nonneg ha.le hd₂0) hcx2).mp (by linarith)
      have hsum_a : a * (d₁ + d₂) ≤ a * (2 * a) := by linarith
      exact le_of_mul_le_mul_left hsum_a ha
    · intro hsum
      have h2ad : d₂ ≤ 2 * a - d₁ := by linarith
      have hd₂_sq_le : d₂ ^ 2 ≤ (2 * a - d₁) ^ 2 :=
        (sq_le_sq₀ hd₂0 (by linarith)).mpr h2ad
      have had1 : a * d₁ ≤ a ^ 2 + c * x := by
        have hexpand : (2 * a - d₁) ^ 2 = 4 * a ^ 2 - 4 * a * d₁ + d₁ ^ 2 := by ring
        linarith
      have hcx1 : 0 ≤ a ^ 2 + c * x := le_trans (mul_nonneg ha.le hd₁0) had1
      have hsq : (a * d₁) ^ 2 ≤ (a ^ 2 + c * x) ^ 2 :=
        (sq_le_sq₀ (mul_nonneg ha.le hd₁0) hcx1).mpr had1
      linarith
  refine ⟨hfrac_le.trans hle_iff, hfrac_eq.trans ⟨fun heq ↦ ?_, fun hsum ↦ ?_⟩⟩
  · obtain ⟨hcx1, hcx2⟩ := hcx_nonneg heq.le
    have had1 : a * d₁ = a ^ 2 + c * x :=
      (sq_eq_sq₀ (mul_nonneg ha.le hd₁0) hcx1).mp (by linarith)
    have had2 : a * d₂ = a ^ 2 - c * x :=
      (sq_eq_sq₀ (mul_nonneg ha.le hd₂0) hcx2).mp (by linarith)
    have hsum_a : a * (d₁ + d₂) = a * (2 * a) := by linarith
    exact mul_left_cancel₀ ha.ne' hsum_a
  · have h2ad : d₂ ^ 2 = (2 * a - d₁) ^ 2 := by rw [show d₂ = 2 * a - d₁ by linarith]
    have had1 : a * d₁ = a ^ 2 + c * x := by
      have hexpand : (2 * a - d₁) ^ 2 = 4 * a ^ 2 - 4 * a * d₁ + d₁ ^ 2 := by ring
      linarith
    have hsq : (a * d₁) ^ 2 = (a ^ 2 + c * x) ^ 2 := by rw [had1]
    linarith

private lemma dist_sum_bifocalAlignmentIsometry_symm (f₁ f₂ q : EuclideanSpace ℝ (Fin 2)) :
    dist ((bifocalAlignmentIsometry f₁ f₂).symm q) (WithLp.toLp 2 ![-(dist f₁ f₂ / 2), 0]) +
      dist ((bifocalAlignmentIsometry f₁ f₂).symm q) (WithLp.toLp 2 ![dist f₁ f₂ / 2, 0]) =
      dist q f₁ + dist q f₂ := by
  obtain ⟨hf₁, hf₂⟩ := bifocalAlignmentIsometry_foci f₁ f₂
  let Φ := bifocalAlignmentIsometry f₁ f₂
  have h1 : dist (Φ.symm q) (WithLp.toLp 2 ![-(dist f₁ f₂ / 2), 0]) = dist q f₁ := by
    rw [← Φ.dist_map, Φ.apply_symm_apply, hf₁]
  have h2 : dist (Φ.symm q) (WithLp.toLp 2 ![dist f₁ f₂ / 2, 0]) = dist q f₂ := by
    rw [← Φ.dist_map, Φ.apply_symm_apply, hf₂]
  rw [h1, h2]

/-- For `dist f₁ f₂ < 2 * a` in `EuclideanSpace ℝ (Fin 2)`, `bifocalAlignmentIsometry f₁ f₂` maps
`axisEllipse 0 a √(a^2 - (dist f₁ f₂ / 2)^2)` onto `bifocalDisk f₁ f₂ a`. -/
theorem image_axisEllipse_bifocalAlignmentIsometry {f₁ f₂ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    (ha : dist f₁ f₂ < 2 * a) :
    bifocalAlignmentIsometry f₁ f₂ ''
        axisEllipse 0 a (Real.sqrt (a ^ 2 - (dist f₁ f₂ / 2) ^ 2)) =
      bifocalDisk f₁ f₂ a := by
  have hc : 0 ≤ dist f₁ f₂ / 2 := div_nonneg dist_nonneg (by norm_num)
  have hca : dist f₁ f₂ / 2 < a := by linarith
  let Φ := bifocalAlignmentIsometry f₁ f₂
  ext q
  have hmem : q ∈ Φ '' axisEllipse 0 a (Real.sqrt (a ^ 2 - (dist f₁ f₂ / 2) ^ 2)) ↔
      Φ.symm q ∈ axisEllipse 0 a (Real.sqrt (a ^ 2 - (dist f₁ f₂ / 2) ^ 2)) :=
    ⟨fun ⟨p, hp, hpq⟩ ↦ by rwa [← hpq, Φ.symm_apply_apply],
      fun h ↦ ⟨Φ.symm q, h, Φ.apply_symm_apply q⟩⟩
  rw [hmem, mem_axisEllipse_iff, mem_bifocalDisk_iff]
  simp only [PiLp.zero_apply, sub_zero]
  rw [(centered_bifocal_compare hc hca (Φ.symm q)).1, dist_sum_bifocalAlignmentIsometry_symm]

/-- For `dist f₁ f₂ < 2 * a` in `EuclideanSpace ℝ (Fin 2)`, `bifocalAlignmentIsometry f₁ f₂` maps
`axisEllipseBoundary 0 a √(a^2 - (dist f₁ f₂ / 2)^2)` onto `bifocalEllipse f₁ f₂ a`. -/
theorem image_axisEllipseBoundary_bifocalAlignmentIsometry {f₁ f₂ : EuclideanSpace ℝ (Fin 2)}
    {a : ℝ} (ha : dist f₁ f₂ < 2 * a) :
    bifocalAlignmentIsometry f₁ f₂ ''
        axisEllipseBoundary 0 a (Real.sqrt (a ^ 2 - (dist f₁ f₂ / 2) ^ 2)) =
      bifocalEllipse f₁ f₂ a := by
  have hc : 0 ≤ dist f₁ f₂ / 2 := div_nonneg dist_nonneg (by norm_num)
  have hca : dist f₁ f₂ / 2 < a := by linarith
  let Φ := bifocalAlignmentIsometry f₁ f₂
  ext q
  have hmem : q ∈ Φ '' axisEllipseBoundary 0 a (Real.sqrt (a ^ 2 - (dist f₁ f₂ / 2) ^ 2)) ↔
      Φ.symm q ∈ axisEllipseBoundary 0 a (Real.sqrt (a ^ 2 - (dist f₁ f₂ / 2) ^ 2)) :=
    ⟨fun ⟨p, hp, hpq⟩ ↦ by rwa [← hpq, Φ.symm_apply_apply],
      fun h ↦ ⟨Φ.symm q, h, Φ.apply_symm_apply q⟩⟩
  rw [hmem, mem_axisEllipseBoundary_iff, mem_bifocalEllipse_iff]
  simp only [PiLp.zero_apply, sub_zero]
  rw [(centered_bifocal_compare hc hca (Φ.symm q)).2, dist_sum_bifocalAlignmentIsometry_symm]

/-- Exact planar Lebesgue measure of `bifocalDisk f₁ f₂ a` on `EuclideanSpace ℝ (Fin 2)` for
`dist f₁ f₂ < 2 * a`: area equals `π * a * √(a^2 - (dist f₁ f₂ / 2)^2)`. -/
theorem measureReal_bifocalDisk_fin_two {f₁ f₂ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    (ha : dist f₁ f₂ < 2 * a) :
    volume.real (bifocalDisk f₁ f₂ a) =
      Real.pi * a * Real.sqrt (a ^ 2 - (dist f₁ f₂ / 2) ^ 2) := by
  set c : ℝ := dist f₁ f₂ / 2
  set b : ℝ := Real.sqrt (a ^ 2 - c ^ 2)
  have hc0 : 0 ≤ c := div_nonneg dist_nonneg (by norm_num)
  have hca : c < a := by dsimp [c]; linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_sq₀ hc0 ha_pos.le).mpr hca))
  rw [← image_axisEllipse_bifocalAlignmentIsometry ha]
  let R := bifocalLinearIsometry f₁ f₂
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (f₁ + f₂)
  have himg : bifocalAlignmentIsometry f₁ f₂ '' axisEllipse 0 a b =
      (m + ·) '' (R '' axisEllipse 0 a b) := by
    ext q
    simp only [mem_image, bifocalAlignmentIsometry_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨R x, ⟨x, hx, rfl⟩, add_comm m (R x)⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, add_comm (R x) m⟩
  have hpre : R '' axisEllipse 0 a b = R.symm ⁻¹' axisEllipse 0 a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨R.symm y, hy, R.apply_symm_apply y⟩
  rw [measureReal_def, himg, Set.image_add_left, measure_preimage_add, hpre,
    R.symm.measurePreserving.measure_preimage (measurableSet_axisEllipse 0 a b).nullMeasurableSet,
    ← measureReal_def]
  exact measureReal_axisEllipse 0 ha_pos hb_pos

/-- Exact planar Haar/Lebesgue measure of `{q : P | (q : E) ∈ bifocalDisk f₁ f₂ a}` on any
two-dimensional submodule `P` containing `f₁` and `f₂` with `dist f₁ f₂ < 2 * a`. -/
theorem measureReal_subtype_bifocalDisk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Submodule ℝ E) (hP : Module.finrank ℝ P = 2)
    {f₁ f₂ : E} {a : ℝ} (hf₁ : f₁ ∈ P) (hf₂ : f₂ ∈ P) (ha : dist f₁ f₂ < 2 * a) :
    volume.real {q : P | (q : E) ∈ bifocalDisk f₁ f₂ a} =
      Real.pi * a * Real.sqrt (a ^ 2 - (dist f₁ f₂ / 2) ^ 2) := by
  let bP : OrthonormalBasis (Fin 2) ℝ P :=
    (stdOrthonormalBasis ℝ P).reindex (Fintype.equivFinOfCardEq (by simp [hP]))
  let f₁' : EuclideanSpace ℝ (Fin 2) := bP.repr ⟨f₁, hf₁⟩
  let f₂' : EuclideanSpace ℝ (Fin 2) := bP.repr ⟨f₂, hf₂⟩
  have hdist_f : dist f₁' f₂' = dist f₁ f₂ := bP.repr.dist_map (⟨f₁, hf₁⟩ : P) ⟨f₂, hf₂⟩
  have ha' : dist f₁' f₂' < 2 * a := by rwa [hdist_f]
  have hpre : {q : P | (q : E) ∈ bifocalDisk f₁ f₂ a} = bP.repr ⁻¹' bifocalDisk f₁' f₂' a := by
    ext q
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_bifocalDisk_iff]
    have h1 : dist (bP.repr q) f₁' = dist (q : E) f₁ := bP.repr.dist_map q ⟨f₁, hf₁⟩
    have h2 : dist (bP.repr q) f₂' = dist (q : E) f₂ := bP.repr.dist_map q ⟨f₂, hf₂⟩
    rw [h1, h2]
  rw [measureReal_def, hpre,
    bP.measurePreserving_repr.measure_preimage
      (isClosed_bifocalDisk f₁' f₂' a).measurableSet.nullMeasurableSet,
    ← measureReal_def, measureReal_bifocalDisk_fin_two ha', hdist_f]

end PlanarArea

/-! ### Director-Circle / Perpendicular-Bisector Envelope, Tangency, and Swept Boundary -/

section DirectorEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction of `AffineSubspace.mk' p K` inherits `HasOrthogonalProjection` from `K`. -/
instance instHasOrthogonalProjectionDirectionMk' {K : Submodule ℝ E}
    [K.HasOrthogonalProjection] (p : E) :
    (AffineSubspace.mk' p K).direction.HasOrthogonalProjection := by
  rw [AffineSubspace.direction_mk']; infer_instance

/-- Predicate expressing that an affine subspace `L` is a tangent line in the plane `P` to `S`:
`L ≤ P.toAffineSubspace`, `Module.finrank ℝ L.direction = 1`, and `L` meets `S` in a unique
point. -/
def IsPlanarTangentLine (P : Submodule ℝ E) (L : AffineSubspace ℝ E) (S : Set E) : Prop :=
  L ≤ P.toAffineSubspace ∧ Module.finrank ℝ L.direction = 1 ∧ ∃! q : E, q ∈ L ∧ q ∈ S

theorem isPlanarTangentLine_def (P : Submodule ℝ E) (L : AffineSubspace ℝ E) (S : Set E) :
    IsPlanarTangentLine P L S =
      (L ≤ P.toAffineSubspace ∧ Module.finrank ℝ L.direction = 1 ∧ ∃! q : E, q ∈ L ∧ q ∈ S) := rfl

@[simp, grind =]
theorem isPlanarTangentLine_iff {P : Submodule ℝ E} {L : AffineSubspace ℝ E} {S : Set E} :
    IsPlanarTangentLine P L S ↔
      L ≤ P.toAffineSubspace ∧ Module.finrank ℝ L.direction = 1 ∧ ∃! q : E, q ∈ L ∧ q ∈ S :=
  Iff.rfl

private lemma direction_toAffineSubspace_eq (P : Submodule ℝ E) :
    P.toAffineSubspace.direction = P := by
  ext x
  rw [AffineSubspace.mem_direction_iff_eq_vsub_right
    (Submodule.mem_toAffineSubspace.mpr P.zero_mem)]
  simp [Submodule.mem_toAffineSubspace]

/-- Supporting inequality on a director-circle perpendicular bisector: if `dist v f₁ = 2 * A`,
then `2 * A ≤ dist q f₁ + dist q f₂` for every `q ∈ perpBisector f₂ v`. -/
theorem two_mul_le_dist_add_dist_of_mem_perpBisector {f₁ f₂ v q : E} {A : ℝ}
    (hv : dist v f₁ = 2 * A) (hq : q ∈ perpBisector f₂ v) :
    2 * A ≤ dist q f₁ + dist q f₂ := by
  have hqv : dist q f₂ = dist q v := mem_perpBisector_iff_dist_eq.mp hq
  have htri : dist v f₁ ≤ dist q v + dist q f₁ := by
    simpa [dist_comm v q] using dist_triangle v q f₁
  linarith

private lemma finrank_direction_perpBisector_inf (P : Submodule ℝ E) (hP : Module.finrank ℝ P = 2)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    Module.finrank ℝ (perpBisector x y ⊓ P.toAffineSubspace).direction = 1 := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_pos (by omega)
  have hm_P : midpoint ℝ x y ∈ P.toAffineSubspace := by
    rw [Submodule.mem_toAffineSubspace, midpoint_eq_smul_add]
    exact P.smul_mem _ (P.add_mem hx hy)
  rw [AffineSubspace.direction_inf_of_mem (midpoint_mem_perpBisector x y) hm_P,
    direction_perpBisector, direction_toAffineSubspace_eq]
  set w : P := ⟨y - x, P.sub_mem hy hx⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
  let e : ((ℝ ∙ w : Submodule ℝ P)ᗮ) ≃ₗ[ℝ] ↥((ℝ ∙ (y -ᵥ x))ᗮ ⊓ P) :=
    { toFun := fun z ↦
        have hz : ⟪w, z.1⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2
        ⟨z.1.1, ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz, z.1.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦
        have hz : ⟪y -ᵥ x, z.1⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2.1
        ⟨⟨z.1, z.2.2⟩, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.finrank_eq]
  have h1 : Module.finrank ℝ (ℝ ∙ w : Submodule ℝ P) = 1 := finrank_span_singleton hw_ne
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w : Submodule ℝ P)
  omega

/-- For `P` of dimension `2` containing `f₁`, `f₂`, and `v` with `dist f₁ f₂ < 2 * A` and
`dist v f₁ = 2 * A`, `perpBisector f₂ v ⊓ P.toAffineSubspace` is a planar tangent line to
`(P : Set E) ∩ bifocalEllipse f₁ f₂ A`. -/
theorem isPlanarTangentLine_perpBisector_inf_of_mem_sphere (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = 2) {f₁ f₂ v : E} {A : ℝ}
    (hf₁ : f₁ ∈ P) (hf₂ : f₂ ∈ P) (ha : dist f₁ f₂ < 2 * A)
    (hvP : v ∈ P) (hv : dist v f₁ = 2 * A) :
    IsPlanarTangentLine P (perpBisector f₂ v ⊓ P.toAffineSubspace)
      ((P : Set E) ∩ bifocalEllipse f₁ f₂ A) := by
  have h2A_pos : 0 < 2 * A := by linarith [dist_nonneg (x := f₁) (y := f₂)]
  have hA_ne : A ≠ 0 := by linarith
  have hf₂v : f₂ ≠ v := fun heq ↦ by subst heq; rw [dist_comm] at hv; linarith
  refine ⟨inf_le_right, finrank_direction_perpBisector_inf P hP hf₂ hvP hf₂v, ?_⟩
  have hvf1_norm : ‖v - f₁‖ = 2 * A := by rwa [← dist_eq_norm]
  set u : E := (1 / (2 * A)) • (v - f₁)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr h2A_pos), hvf1_norm,
      one_div_mul_cancel h2A_pos.ne']
  have huP : u ∈ P := P.smul_mem _ (P.sub_mem hvP hf₁)
  have hv_eq : v = f₁ + (2 * A) • u := by
    dsimp [u]; rw [smul_smul, mul_one_div_cancel h2A_pos.ne', one_smul, add_sub_cancel]
  obtain ⟨_, hρ_pos, hρ_lt, hq₀_ell, hchar⟩ := pos_smul_mem_bifocalEllipse_iff ha hu_norm
  set ρ : ℝ := (4 * A ^ 2 - ‖f₂ - f₁‖ ^ 2) / (4 * A - 2 * ⟪u, f₂ - f₁⟫_ℝ)
  set q₀ : E := f₁ + ρ • u
  have hq₀P : q₀ ∈ P := P.add_mem hf₁ (P.smul_mem _ huP)
  have hq₀_perp : q₀ ∈ perpBisector f₂ v := by
    rw [mem_perpBisector_iff_dist_eq]
    have hd1 : dist q₀ f₁ = ρ := by
      dsimp [q₀]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
        hu_norm, mul_one]
    have hdv : dist q₀ v = 2 * A - ρ := by
      rw [dist_eq_norm, show q₀ - v = (ρ - 2 * A) • u by dsimp [q₀]; rw [hv_eq, sub_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), hu_norm, mul_one, neg_sub]
    linarith [mem_bifocalEllipse_iff.mp hq₀_ell]
  refine ⟨q₀, ⟨⟨hq₀_perp, Submodule.mem_toAffineSubspace.mpr hq₀P⟩, hq₀P, hq₀_ell⟩, ?_⟩
  rintro q ⟨⟨hq_perp, _⟩, _, hq_ell⟩
  have hqv : dist q f₂ = dist q v := mem_perpBisector_iff_dist_eq.mp hq_perp
  have hq_sum : ‖q - f₁‖ + ‖v - q‖ = 2 * A := by
    have hs := mem_bifocalEllipse_iff.mp hq_ell
    rwa [hqv, dist_eq_norm, dist_comm q v, dist_eq_norm] at hs
  have hsmul := norm_add_eq_iff_real.mp (show ‖(q - f₁) + (v - q)‖ = ‖q - f₁‖ + ‖v - q‖ by
    rw [show (q - f₁) + (v - q) = v - f₁ by abel, hvf1_norm, hq_sum])
  set rq : ℝ := ‖q - f₁‖
  have hqf1 : q - f₁ = rq • u := by
    apply smul_right_injective E h2A_pos.ne'
    dsimp only [u]
    calc
      (2 * A) • (q - f₁) = (rq + ‖v - q‖) • (q - f₁) := by rw [hq_sum]
      _ = rq • (q - f₁) + rq • (v - q) := by rw [add_smul, hsmul]
      _ = rq • (v - f₁) := by rw [← smul_add, show (q - f₁) + (v - q) = v - f₁ by abel]
      _ = (2 * A) • rq • (1 / (2 * A)) • (v - f₁) := by
          rw [smul_smul, smul_smul]; congr 1; field_simp [hA_ne]
  have hq_ray : q = f₁ + rq • u := by rw [sub_eq_iff_eq_add.mp hqf1, add_comm]
  have hq_ne_f₁ : q ≠ f₁ := fun heq ↦ by
    subst heq; rw [mem_bifocalEllipse_iff, dist_self, zero_add] at hq_ell; linarith
  have hr_pos : 0 < rq := norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne_f₁)
  have hr_eq : rq = ρ := (hchar rq).mp ⟨hr_pos, by rwa [← hq_ray]⟩
  rw [hq_ray, hr_eq]

/-- Hyperplane reflection bridge: for `x ∉ AffineSubspace.mk' d (ℝ ∙ u)ᗮ`,
`perpBisector x (reflection (AffineSubspace.mk' d (ℝ ∙ u)ᗮ) x) = AffineSubspace.mk' d (ℝ ∙ u)ᗮ`. -/
theorem perpBisector_self_reflection_mk'_orthogonal {d u x : E}
    (hx : x ∉ AffineSubspace.mk' d (ℝ ∙ u)ᗮ) :
    perpBisector x (reflection (AffineSubspace.mk' d (ℝ ∙ u)ᗮ) x) =
      AffineSubspace.mk' d (ℝ ∙ u)ᗮ := by
  set H : AffineSubspace ℝ E := AffineSubspace.mk' d (ℝ ∙ u)ᗮ
  set y : E := reflection H x
  have hdH : d ∈ H := self_mem_mk' d (ℝ ∙ u)ᗮ
  have hle : H ≤ perpBisector x y := le_perpBisector_self_reflection H x
  rw [AffineSubspace.eq_iff_direction_eq_of_mem (hle hdH) hdH, direction_perpBisector,
    direction_mk']
  have hyx_ne : y - x ≠ 0 := fun h0 ↦ hx ((reflection_eq_self_iff x).mp (sub_eq_zero.mp h0))
  have hdir_le : (ℝ ∙ u : Submodule ℝ E)ᗮ ≤ (ℝ ∙ (y -ᵥ x))ᗮ := by
    have h := AffineSubspace.direction_le hle
    rwa [direction_mk', direction_perpBisector] at h
  have hyx_mem : y - x ∈ ℝ ∙ u := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ u)]
    exact Submodule.orthogonal_le hdir_le
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (y -ᵥ x)))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hyx_mem
  have hc_ne : c ≠ 0 := fun hc0 ↦ by subst hc0; simp at hc; exact hyx_ne hc.symm
  have hspan_eq : (ℝ ∙ (y -ᵥ x)) = (ℝ ∙ u) := by
    apply le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr hyx_mem)
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨c⁻¹, by change c⁻¹ • (y - x) = u; rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
  rw [hspan_eq]

/-- If the reflection of `f₂` in `AffineSubspace.mk' d (ℝ ∙ u)ᗮ` lies in `P` at distance `2 * A`
from `f₁` (`dist f₁ f₂ < 2 * A`), then `(AffineSubspace.mk' d (ℝ ∙ u)ᗮ) ⊓ P.toAffineSubspace` is
a planar tangent line in `P` to `(P : Set E) ∩ bifocalEllipse f₁ f₂ A`. -/
theorem isPlanarTangentLine_mk'_orthogonal_inf_of_reflection_mem_sphere (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = 2) {f₁ f₂ d u : E} {A : ℝ}
    (hf₁ : f₁ ∈ P) (hf₂ : f₂ ∈ P) (ha : dist f₁ f₂ < 2 * A)
    (hvP : reflection (AffineSubspace.mk' d (ℝ ∙ u)ᗮ) f₂ ∈ P)
    (hv : dist (reflection (AffineSubspace.mk' d (ℝ ∙ u)ᗮ) f₂) f₁ = 2 * A) :
    IsPlanarTangentLine P ((AffineSubspace.mk' d (ℝ ∙ u)ᗮ) ⊓ P.toAffineSubspace)
      ((P : Set E) ∩ bifocalEllipse f₁ f₂ A) := by
  have hf₂_notMem : f₂ ∉ AffineSubspace.mk' d (ℝ ∙ u)ᗮ := fun hf₂H ↦ by
    have heq : reflection (AffineSubspace.mk' d (ℝ ∙ u)ᗮ) f₂ = f₂ :=
      (reflection_eq_self_iff f₂).mpr hf₂H
    rw [heq, dist_comm] at hv; linarith
  rw [← perpBisector_self_reflection_mk'_orthogonal hf₂_notMem]
  exact isPlanarTangentLine_perpBisector_inf_of_mem_sphere P hP hf₁ hf₂ ha hvP hv

private lemma inner_fin2_eq (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp; ring

private lemma exists_ortho_unit_mem_of_finrank_two (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = 2) {w : E} (hwP : w ∈ P) (hw_norm : ‖w‖ = 1) :
    ∃ n : E, n ∈ P ∧ ‖n‖ = 1 ∧ ⟪w, n⟫_ℝ = 0 ∧
      ∀ z ∈ P, z = ⟪z, w⟫_ℝ • w + ⟪z, n⟫_ℝ • n := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_pos (by omega)
  let b : OrthonormalBasis (Fin 2) ℝ P :=
    (stdOrthonormalBasis ℝ P).reindex (Fintype.equivFinOfCardEq (by simp [hP]))
  let wP : P := ⟨w, hwP⟩
  let x : EuclideanSpace ℝ (Fin 2) := b.repr wP
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have hn : ‖x‖ = 1 := by simpa [x, wP] using hw_norm
    rw [← norm_sq_fin2, hn, one_pow]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x 1, x 0]
  let nP : P := b.repr.symm y
  have hy_norm : ‖y‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp ?_
    rw [norm_sq_fin2]; change (-x 1) ^ 2 + x 0 ^ 2 = 1 ^ 2; linarith
  have hn_norm : ‖(nP : E)‖ = 1 := by change ‖nP‖ = 1; simpa [nP] using hy_norm
  have hwn : ⟪w, (nP : E)⟫_ℝ = 0 := by
    change ⟪wP, nP⟫_ℝ = 0
    rw [← b.repr.inner_map_map wP nP, b.repr.apply_symm_apply y, inner_fin2_eq]
    change x 0 * (-x 1) + x 1 * x 0 = 0; ring
  refine ⟨nP.1, nP.2, hn_norm, hwn, fun z hzP ↦ ?_⟩
  let zP : P := ⟨z, hzP⟩
  let u : EuclideanSpace ℝ (Fin 2) := b.repr zP
  have hzw : ⟪z, w⟫_ℝ = u 0 * x 0 + u 1 * x 1 := by
    change ⟪zP, wP⟫_ℝ = _
    rw [← b.repr.inner_map_map zP wP, inner_fin2_eq]
  have hzn : ⟪z, (nP : E)⟫_ℝ = -u 0 * x 1 + u 1 * x 0 := by
    change ⟪zP, nP⟫_ℝ = _
    rw [← b.repr.inner_map_map zP nP, b.repr.apply_symm_apply y, inner_fin2_eq]
    change u 0 * (-x 1) + u 1 * x 0 = _; ring
  have hu_eq : u = ⟪z, w⟫_ℝ • x + ⟪z, (nP : E)⟫_ℝ • y := by
    ext i; fin_cases i
    · change u 0 = ⟪z, w⟫_ℝ * x 0 + ⟪z, (nP : E)⟫_ℝ * (-x 1)
      rw [hzw, hzn]; linear_combination -(u 0) * hx_sq
    · change u 1 = ⟪z, w⟫_ℝ * x 1 + ⟪z, (nP : E)⟫_ℝ * x 0
      rw [hzw, hzn]; linear_combination -(u 1) * hx_sq
  have hzP_eq : zP = ⟪z, w⟫_ℝ • wP + ⟪z, (nP : E)⟫_ℝ • nP := by
    apply b.repr.injective
    rw [map_add, map_smul, map_smul, b.repr.apply_symm_apply]
    exact hu_eq
  exact congrArg Subtype.val hzP_eq

private lemma exists_unit_mem_of_finrank_one {K : Submodule ℝ E}
    (hK : Module.finrank ℝ K = 1) : ∃ w : E, w ∈ K ∧ ‖w‖ = 1 := by
  have : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) (M := K) (by omega)
  obtain ⟨wK, hwK_ne⟩ := exists_ne (0 : K)
  have hw_pos : 0 < ‖(wK : E)‖ := norm_pos_iff.mpr (by simpa using hwK_ne)
  refine ⟨(1 / ‖(wK : E)‖) • (wK : E), K.smul_mem _ wK.2, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw_pos),
    one_div_mul_cancel hw_pos.ne']

private lemma two_mul_le_dist_add_dist_of_isPlanarTangentLine (P : Submodule ℝ E)
    {L : AffineSubspace ℝ E} {f₁ f₂ : E} {A : ℝ}
    (hL : IsPlanarTangentLine P L ((P : Set E) ∩ bifocalEllipse f₁ f₂ A)) :
    ∀ p ∈ L, 2 * A ≤ dist p f₁ + dist p f₂ := by
  rcases hL with ⟨hLP, hfin, q₀, _, huniq⟩
  intro p hpL
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw_mem, hw_norm⟩ := exists_unit_mem_of_finrank_one hfin
  set g : ℝ → ℝ := fun t ↦ dist (p + t • w) f₁ + dist (p + t • w) f₂
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  set T : ℝ := |2 * A| + dist p f₁ + 1
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hg_ray : ∀ s : ℝ, |s| = T → 2 * A ≤ g s := by
    intro s hs
    dsimp [g]
    have htw : dist (p + s • w) p = T := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs, hw_norm, mul_one]
    have htri : dist (p + s • w) p ≤ dist (p + s • w) f₁ + dist p f₁ := by
      simpa [dist_comm f₁ p] using dist_triangle (p + s • w) f₁ p
    have h2A : 2 * A ≤ |2 * A| := le_abs_self (2 * A)
    linarith [dist_nonneg (x := p + s • w) (y := f₂)]
  have hg0 : g 0 < 2 * A := by simpa [g] using hlt
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc hT_pos.le hg_cont.continuousOn
    ⟨hg0.le, hg_ray T (abs_of_pos hT_pos)⟩
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc' (by linarith : -T ≤ 0)
    hg_cont.continuousOn ⟨hg0.le, hg_ray (-T) (by rw [abs_neg, abs_of_pos hT_pos])⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (fun h ↦ by subst h; linarith)
  have ht₂_neg : t₂ < 0 := lt_of_le_of_ne ht₂_mem.2 (fun h ↦ by subst h; linarith)
  have hmem_pt : ∀ t : ℝ, g t = 2 * A →
      p + t • w ∈ L ∧ p + t • w ∈ (P : Set E) ∩ bifocalEllipse f₁ f₂ A := fun t hgt ↦ by
    have hp_t : p + t • w ∈ L := by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem t hw_mem) hpL
    exact ⟨hp_t, ⟨Submodule.mem_toAffineSubspace.mp (hLP hp_t), hgt⟩⟩
  have heq : (t₁ - t₂) • w = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (add_left_cancel ((huniq _ (hmem_pt t₁ ht₁_eq)).trans
      (huniq _ (hmem_pt t₂ ht₂_eq)).symm))
  have hnorm0 : |t₁ - t₂| = 0 := by simpa [norm_smul, hw_norm] using congrArg norm heq
  linarith [abs_eq_zero.mp hnorm0]

private lemma reflection_dist_eq_two_mul_of_isPlanarTangentLine (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = 2) {f₁ f₂ : E} {A : ℝ}
    (hf₁ : f₁ ∈ P) (hf₂ : f₂ ∈ P) (ha : dist f₁ f₂ < 2 * A) {L : AffineSubspace ℝ E}
    (hLP : L ≤ P.toAffineSubspace) (hfin : Module.finrank ℝ L.direction = 1)
    {q₀ : E} (hq₀L : q₀ ∈ L) (hq₀P : q₀ ∈ P) (hq₀_ell : q₀ ∈ bifocalEllipse f₁ f₂ A)
    (hsup : ∀ p ∈ L, 2 * A ≤ dist p f₁ + dist p f₂) [Nonempty L]
    [L.direction.HasOrthogonalProjection] :
    dist (reflection L f₂) f₁ = 2 * A := by
  set v : E := reflection L f₂
  have hvP : v ∈ P := Submodule.mem_toAffineSubspace.mp
    (reflection_mem_of_le_of_mem hLP (Submodule.mem_toAffineSubspace.mpr hf₂))
  obtain ⟨w, hw_dir, hw_norm⟩ := exists_unit_mem_of_finrank_one hfin
  have hwP : w ∈ P := direction_toAffineSubspace_eq P ▸ AffineSubspace.direction_le hLP hw_dir
  have hL_dir_span : L.direction = ℝ ∙ w := by
    have : FiniteDimensional ℝ L.direction := Module.finite_of_finrank_pos (by omega)
    symm; refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_dir) ?_
    rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hw_norm), hfin]
  obtain ⟨n, _, hn_norm, hwn, hdecomp⟩ := exists_ortho_unit_mem_of_finrank_two P hP hwP hw_norm
  have hq₀_ne_f₁ : q₀ ≠ f₁ := fun h ↦ by
    subst h; rw [mem_bifocalEllipse_iff, dist_self, zero_add] at hq₀_ell; linarith
  have hq₀_ne_f₂ : q₀ ≠ f₂ := fun h ↦ by
    subst h; rw [mem_bifocalEllipse_iff, dist_self, add_zero, dist_comm] at hq₀_ell; linarith
  have hq₀_dv : dist q₀ v = dist q₀ f₂ := dist_reflection_eq_of_mem L hq₀L f₂
  have hq₀_ne_v : q₀ ≠ v := fun h ↦ hq₀_ne_f₂ <| dist_eq_zero.mp (by rw [← hq₀_dv, h, dist_self])
  have hderiv0 : ⟪(1 / ‖q₀ - f₁‖) • (q₀ - f₁) + (1 / ‖q₀ - v‖) • (q₀ - v), w⟫_ℝ = 0 := by
    have hmin : IsLocalMin (fun s : ℝ ↦ dist (q₀ + s • w) f₁ + dist (q₀ + s • w) v) 0 := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      have hsL : q₀ + s • w ∈ L := by
        rw [add_comm]
        exact AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem s hw_dir) hq₀L
      dsimp only
      rw [dist_reflection_eq_of_mem L hsL f₂, zero_smul, add_zero, hq₀_dv,
        mem_bifocalEllipse_iff.mp hq₀_ell]
      exact hsup (q₀ + s • w) hsL
    exact (hasDerivAt_dist_add_dist hq₀_ne_f₁ hq₀_ne_v w).deriv.symm.trans hmin.deriv_eq_zero
  set e₁ : E := (1 / ‖q₀ - f₁‖) • (q₀ - f₁)
  set e₂ : E := (1 / ‖q₀ - v‖) • (q₀ - v)
  set e₂' : E := (1 / ‖q₀ - f₂‖) • (q₀ - f₂)
  have he₁P : e₁ ∈ P := P.smul_mem _ (P.sub_mem hq₀P hf₁)
  have he₂P : e₂ ∈ P := P.smul_mem _ (P.sub_mem hq₀P hvP)
  have he₂'P : e₂' ∈ P := P.smul_mem _ (P.sub_mem hq₀P hf₂)
  have hn1 : 0 < ‖q₀ - f₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq₀_ne_f₁)
  have hn2 : 0 < ‖q₀ - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq₀_ne_v)
  have hn2_eq : ‖q₀ - v‖ = ‖q₀ - f₂‖ := by rwa [← dist_eq_norm, ← dist_eq_norm]
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn1),
      one_div_mul_cancel hn1.ne']
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn2),
      one_div_mul_cancel hn2.ne']
  have hpyth : ∀ z ∈ P, ‖z‖ ^ 2 = ⟪z, w⟫_ℝ ^ 2 + ⟪z, n⟫_ℝ ^ 2 := fun z hz ↦ by
    conv_lhs => rw [hdecomp z hz]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hw_norm,
      hn_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hwn]
    ring
  have he₂_e₂' : e₂ = L.direction.reflection e₂' := by
    have hv_apply : v = L.direction.reflection (f₂ - q₀) + q₀ := reflection_apply_of_mem L f₂ hq₀L
    have hrefl_vec : q₀ - v = L.direction.reflection (q₀ - f₂) := by
      have hneg_sub : q₀ - v = -L.direction.reflection (f₂ - q₀) := by rw [hv_apply]; abel
      rw [hneg_sub, ← map_neg, neg_sub]
    dsimp [e₂, e₂']; rw [hn2_eq, map_smul, ← hrefl_vec]
  have hw_fix : L.direction.reflection w = w := (Submodule.reflection_eq_self_iff w).mpr hw_dir
  have hn_neg : L.direction.reflection n = -n :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (hL_dir_span ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hwn)
  have he₂_w : ⟪e₂, w⟫_ℝ = ⟪e₂', w⟫_ℝ := by
    calc
      ⟪e₂, w⟫_ℝ = ⟪L.direction.reflection e₂', L.direction.reflection w⟫_ℝ := by
        rw [he₂_e₂', hw_fix]
      _ = ⟪e₂', w⟫_ℝ := LinearIsometryEquiv.inner_map_map _ _ _
  have he₂_n : ⟪e₂, n⟫_ℝ = -⟪e₂', n⟫_ℝ := by
    calc ⟪e₂, n⟫_ℝ = ⟪L.direction.reflection e₂', -L.direction.reflection n⟫_ℝ := by
          rw [he₂_e₂', hn_neg, neg_neg]
      _ = -⟪e₂', n⟫_ℝ := by rw [inner_neg_right, LinearIsometryEquiv.inner_map_map]
  have hα : ⟪e₂, w⟫_ℝ = -⟪e₁, w⟫_ℝ := by rw [inner_add_left] at hderiv0; linarith
  have hβ_sq : ⟪e₂, n⟫_ℝ ^ 2 = ⟪e₁, n⟫_ℝ ^ 2 := by
    have h1 := hpyth e₁ he₁P; have h2 := hpyth e₂ he₂P
    rw [he₁_norm] at h1; rw [he₂_norm, hα] at h2; linarith
  have hA0 : 0 ≤ 2 * A := by linarith [dist_nonneg (x := f₁) (y := f₂)]
  have hunit_col : ∀ x : E, q₀ ≠ x → (1 / ‖q₀ - x‖) • (q₀ - x) = -e₁ →
      x - q₀ = ‖q₀ - x‖ • e₁ := fun x hne_x heq_x ↦ by
    set rx : ℝ := ‖q₀ - x‖
    have hrx_ne : ‖q₀ - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_x)
    have hqx : q₀ - x = rx • ((1 / ‖q₀ - x‖) • (q₀ - x)) := by
      dsimp [rx]; rw [smul_smul, mul_one_div_cancel hrx_ne, one_smul]
    calc x - q₀ = -(q₀ - x) := (neg_sub q₀ x).symm
      _ = -(rx • (-e₁)) := by rw [hqx, heq_x]
      _ = rx • e₁ := by rw [smul_neg, neg_neg]
  have hq₀f₁ : q₀ - f₁ = ‖q₀ - f₁‖ • e₁ := by
    dsimp [e₁]; rw [smul_smul, mul_one_div_cancel hn1.ne', one_smul]
  have hβ : ⟪e₂, n⟫_ℝ = -⟪e₁, n⟫_ℝ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ_sq with hpos | hneg
    · exfalso
      have he₂'_eq : e₂' = -e₁ := by
        rw [hdecomp e₂' he₂'P, hdecomp e₁ he₁P, show ⟪e₂', w⟫_ℝ = -⟪e₁, w⟫_ℝ by linarith,
          show ⟪e₂', n⟫_ℝ = -⟪e₁, n⟫_ℝ by linarith, neg_smul, neg_smul, ← neg_add]
      have hf₂f₁ : f₂ - f₁ = (2 * A) • e₁ := by
        rw [show f₂ - f₁ = (f₂ - q₀) + (q₀ - f₁) by abel, hunit_col f₂ hq₀_ne_f₂ he₂'_eq,
          hq₀f₁, ← add_smul, add_comm, mem_bifocalEllipse_iff_norm.mp hq₀_ell]
      have hdist_eq : dist f₁ f₂ = 2 * A := by
        rw [dist_comm, dist_eq_norm, hf₂f₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg hA0,
          he₁_norm, mul_one]
      linarith
    · exact hneg
  have he₂_eq : e₂ = -e₁ := by
    rw [hdecomp e₂ he₂P, hdecomp e₁ he₁P, hα, hβ, neg_smul, neg_smul, ← neg_add]
  have hvf₁ : v - f₁ = (2 * A) • e₁ := by
    rw [show v - f₁ = (v - q₀) + (q₀ - f₁) by abel, hunit_col v hq₀_ne_v he₂_eq, hq₀f₁,
      ← add_smul, hn2_eq, add_comm, mem_bifocalEllipse_iff_norm.mp hq₀_ell]
  rw [dist_eq_norm, hvf₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg hA0, he₁_norm, mul_one]

/-- Converse director-circle characterization: for every planar tangent line `L` in `P` to
`(P : Set E) ∩ bifocalEllipse f₁ f₂ A` (`Module.finrank ℝ P = 2`, `f₁, f₂ ∈ P`,
`dist f₁ f₂ < 2 * A`), there exists a unique `v : E` with `v ∈ P`, `dist v f₁ = 2 * A`, and
`L = perpBisector f₂ v ⊓ P.toAffineSubspace`. -/
theorem existsUnique_mem_sphere_perpBisector_of_isPlanarTangentLine (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = 2) {f₁ f₂ : E} {A : ℝ}
    (hf₁ : f₁ ∈ P) (hf₂ : f₂ ∈ P) (ha : dist f₁ f₂ < 2 * A) {L : AffineSubspace ℝ E}
    (hL : IsPlanarTangentLine P L ((P : Set E) ∩ bifocalEllipse f₁ f₂ A)) :
    ∃! v : E, v ∈ P ∧ dist v f₁ = 2 * A ∧ L = perpBisector f₂ v ⊓ P.toAffineSubspace := by
  have hsup := two_mul_le_dist_add_dist_of_isPlanarTangentLine P hL
  rcases hL with ⟨hLP, hfin, q₀, ⟨hq₀L, hq₀P, hq₀_ell⟩, _⟩
  have : Nonempty L := ⟨⟨q₀, hq₀L⟩⟩
  have : FiniteDimensional ℝ L.direction := Module.finite_of_finrank_pos (by omega)
  set v : E := reflection L f₂
  have hvP : v ∈ P := Submodule.mem_toAffineSubspace.mp
    (reflection_mem_of_le_of_mem hLP (Submodule.mem_toAffineSubspace.mpr hf₂))
  have hf₂_notMem : f₂ ∉ L := fun hf₂L ↦ by
    have hge := hsup f₂ hf₂L; rw [dist_self, add_zero, dist_comm] at hge; linarith
  have hv_ne_f₂ : f₂ ≠ v := fun heq ↦ hf₂_notMem ((reflection_eq_self_iff f₂).mp heq.symm)
  have hL_le_inf : L ≤ perpBisector f₂ v ⊓ P.toAffineSubspace :=
    le_inf (le_perpBisector_self_reflection L f₂) hLP
  have hfin_inf : Module.finrank ℝ (perpBisector f₂ v ⊓ P.toAffineSubspace).direction = 1 :=
    finrank_direction_perpBisector_inf P hP hf₂ hvP hv_ne_f₂
  have : FiniteDimensional ℝ (perpBisector f₂ v ⊓ P.toAffineSubspace).direction :=
    Module.finite_of_finrank_pos (by omega)
  have hL_eq : L = perpBisector f₂ v ⊓ P.toAffineSubspace := by
    rw [AffineSubspace.eq_iff_direction_eq_of_mem hq₀L (hL_le_inf hq₀L)]
    exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hL_le_inf)
      (hfin.trans hfin_inf.symm)
  have hv_dist : dist v f₁ = 2 * A :=
    reflection_dist_eq_two_mul_of_isPlanarTangentLine P hP hf₁ hf₂ ha hLP hfin hq₀L hq₀P hq₀_ell
      hsup
  refine ⟨v, ⟨hvP, hv_dist, hL_eq⟩, ?_⟩
  rintro v' ⟨hv'P, _, hL_eq'⟩
  set m' : E := midpoint ℝ f₂ v'
  have hm'L : m' ∈ L := by
    rw [hL_eq']; refine ⟨midpoint_mem_perpBisector f₂ v', ?_⟩
    change m' ∈ P.toAffineSubspace; dsimp [m']
    rw [Submodule.mem_toAffineSubspace, midpoint_eq_smul_add]
    exact P.smul_mem _ (P.add_mem hf₂ hv'P)
  have hv'_orth : -(1 / 2 : ℝ) • (v' - f₂) ∈ L.directionᗮ := by
    apply Submodule.smul_mem
    have hdir_le : L.direction ≤ (ℝ ∙ (v' -ᵥ f₂))ᗮ :=
      direction_perpBisector f₂ v' ▸ AffineSubspace.direction_le (hL_eq'.le.trans inf_le_left)
    exact Submodule.orthogonal_le hdir_le
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _))
  have hf₂_decomp : f₂ = (-(1 / 2 : ℝ) • (v' - f₂)) +ᵥ m' := by
    rw [vadd_eq_add]; dsimp [m']; rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]; module
  have hrefl_v' : reflection L f₂ = v' := by
    rw [hf₂_decomp, reflection_orthogonal_vadd hm'L hv'_orth, vadd_eq_add]
    dsimp [m']; rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]; module
  exact hrefl_v'.symm

/-- Unswept complement theorem: in a `2`-dimensional submodule `P` containing `f₁` with
`dist f₁ f₂ < 2 * A`, the set of points in `P` lying on no `perpBisector f₂ v` (`v ∈ P`,
`dist v f₁ = 2 * A`) equals `{q : P | (q : E) ∈ bifocalInterior f₁ f₂ A}`. -/
theorem compl_biUnion_perpBisector_eq_bifocalInterior (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = 2) {f₁ f₂ : E} {A : ℝ}
    (hf₁ : f₁ ∈ P) (ha : dist f₁ f₂ < 2 * A) :
    {q : P | ∀ v : E, v ∈ P → dist v f₁ = 2 * A → (q : E) ∉ perpBisector f₂ v} =
      {q : P | (q : E) ∈ bifocalInterior f₁ f₂ A} := by
  have hA_pos : 0 < A := by linarith [dist_nonneg (x := f₁) (y := f₂)]
  ext q; simp only [Set.mem_ofPred_eq, mem_bifocalInterior_iff]
  constructor
  · intro hnot
    by_contra hge; push Not at hge
    have hq_ne_f₁ : (q : E) ≠ f₁ := fun h ↦ by rw [h, dist_self, zero_add] at hge; linarith
    set d₁ : ℝ := dist (q : E) f₁; set d₂ : ℝ := dist (q : E) f₂
    have hd₁_pos : 0 < d₁ := dist_pos.mpr hq_ne_f₁
    set u : E := (1 / d₁) • ((q : E) - f₁)
    have huP : u ∈ P := P.smul_mem _ (P.sub_mem q.2 hf₁)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd₁_pos), ← dist_eq_norm,
        one_div_mul_cancel hd₁_pos.ne']
    obtain ⟨n, hnP, hn_norm, hun, _⟩ := exists_ortho_unit_mem_of_finrank_two P hP huP hu_norm
    set γ : ℝ → E := fun θ ↦ f₁ + (2 * A * Real.cos θ) • u + (2 * A * Real.sin θ) • n
    have hγP : ∀ θ : ℝ, γ θ ∈ P := fun θ ↦
      P.add_mem (P.add_mem hf₁ (P.smul_mem _ huP)) (P.smul_mem _ hnP)
    have hγ_sphere : ∀ θ : ℝ, dist (γ θ) f₁ = 2 * A := fun θ ↦ by
      have hsq : ‖γ θ - f₁‖ ^ 2 = (2 * A) ^ 2 := by
        have hsub : γ θ - f₁ = (2 * A * Real.cos θ) • u + (2 * A * Real.sin θ) • n := by
          dsimp only [γ]; abel
        rw [hsub, norm_add_sq_real, norm_smul, hu_norm, norm_smul, hn_norm, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, hun]
        linear_combination (4 * A ^ 2) * Real.cos_sq_add_sin_sq θ
      rw [dist_eq_norm]; exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hqf₁_eq : (q : E) - f₁ = d₁ • u := by
      dsimp only [u]; rw [smul_smul, mul_one_div_cancel hd₁_pos.ne', one_smul]
    have hγ0 : dist (q : E) (γ 0) ≤ d₂ := by
      have hsub0 : (q : E) - γ 0 = (d₁ - 2 * A) • u := by
        dsimp only [γ]
        rw [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_smul, add_zero,
          show (q : E) - (f₁ + (2 * A) • u) = ((q : E) - f₁) - (2 * A) • u by abel,
          hqf₁_eq, ← sub_smul]
      rw [dist_eq_norm, hsub0, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_le]
      have htri : d₁ ≤ d₂ + dist f₁ f₂ := by
        simpa [dist_comm f₂ f₁] using dist_triangle (q : E) f₂ f₁
      exact ⟨by linarith, by linarith⟩
    have hγpi : d₂ ≤ dist (q : E) (γ Real.pi) := by
      have hsubpi : (q : E) - γ Real.pi = (d₁ + 2 * A) • u := by
        dsimp only [γ]
        rw [Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, zero_smul, add_zero,
          show (q : E) - (f₁ + -(2 * A) • u) = ((q : E) - f₁) + (2 * A) • u by rw [neg_smul]; abel,
          hqf₁_eq, ← add_smul]
      rw [dist_eq_norm, hsubpi, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
        abs_of_pos (by linarith)]
      linarith [dist_triangle (q : E) f₁ f₂]
    have hcont : Continuous (fun θ : ℝ ↦ dist (q : E) (γ θ)) := by dsimp only [γ]; fun_prop
    obtain ⟨θ₀, _, hθ₀⟩ := intermediate_value_Icc Real.pi_pos.le hcont.continuousOn ⟨hγ0, hγpi⟩
    exact hnot (γ θ₀) (hγP θ₀) (hγ_sphere θ₀) (mem_perpBisector_iff_dist_eq.mpr hθ₀.symm)
  · intro hlt v _ hv hmem
    linarith [two_mul_le_dist_add_dist_of_mem_perpBisector hv hmem]

/-- In any submodule `P` containing `f₁` with `dist f₁ f₂ < 2 * A`, the closure of
`{q : P | (q : E) ∈ bifocalInterior f₁ f₂ A}` equals `{q : P | (q : E) ∈ bifocalDisk f₁ f₂ A}`. -/
theorem closure_subtype_bifocalInterior (P : Submodule ℝ E)
    {f₁ f₂ : E} {A : ℝ} (hf₁ : f₁ ∈ P) (ha : dist f₁ f₂ < 2 * A) :
    closure {q : P | (q : E) ∈ bifocalInterior f₁ f₂ A} =
      {q : P | (q : E) ∈ bifocalDisk f₁ f₂ A} := by
  apply Subset.antisymm
  · exact ((isClosed_bifocalDisk f₁ f₂ A).preimage continuous_subtype_val).closure_subset_iff.mpr
      (fun _ h ↦ bifocalInterior_subset_bifocalDisk f₁ f₂ A h)
  · intro q hq
    rw [Metric.mem_closure_iff]
    intro ε hε
    let p₀ : P := ⟨f₁, hf₁⟩
    set t : ℝ := min (1 / 2) (ε / (dist q p₀ + 1))
    have hd_pos : 0 < dist q p₀ + 1 := by linarith [dist_nonneg (x := q) (y := p₀)]
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hd_pos)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsum1 : (1 - t) + t = 1 := sub_add_cancel 1 t
    let q' : P := (1 - t) • q + t • p₀
    refine ⟨q', ?_, ?_⟩
    · change ((1 - t) • (q : E) + t • f₁) ∈ bifocalInterior f₁ f₂ A
      rw [mem_bifocalInterior_iff_norm]
      have h1 := norm_combo_sub_le (q : E) f₁ f₁ (sub_nonneg.mpr ht_lt1.le) ht_pos.le hsum1
      have h2 := norm_combo_sub_le (q : E) f₁ f₂ (sub_nonneg.mpr ht_lt1.le) ht_pos.le hsum1
      have hq_norm := mem_bifocalDisk_iff_norm.mp hq
      have hf_norm : ‖f₁ - f₁‖ + ‖f₁ - f₂‖ < 2 * A := by
        simpa [sub_self, norm_zero, zero_add, ← dist_eq_norm] using ha
      have hmul1 := mul_le_mul_of_nonneg_left hq_norm (sub_nonneg.mpr ht_lt1.le)
      have hmul2 := mul_lt_mul_of_pos_left hf_norm ht_pos
      have hsum_2A : (1 - t) * (2 * A) + t * (2 * A) = 2 * A := by
        rw [← add_mul, hsum1, one_mul]
      linarith
    · have hsub : q - q' = t • (q - p₀) := by dsimp [q']; rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm]
      have hmul : t * (dist q p₀ + 1) ≤ ε := (le_div_iff₀ hd_pos).mp (min_le_right _ _)
      linarith [ht_pos]

/-- Frontier theorem: in any submodule `P` containing `f₁` with `dist f₁ f₂ < 2 * A`, the
frontier of `{q : P | (q : E) ∈ bifocalInterior f₁ f₂ A}` equals
`{q : P | (q : E) ∈ bifocalEllipse f₁ f₂ A}`. -/
theorem frontier_subtype_bifocalInterior (P : Submodule ℝ E)
    {f₁ f₂ : E} {A : ℝ} (hf₁ : f₁ ∈ P) (ha : dist f₁ f₂ < 2 * A) :
    frontier {q : P | (q : E) ∈ bifocalInterior f₁ f₂ A} =
      {q : P | (q : E) ∈ bifocalEllipse f₁ f₂ A} := by
  have hopen : IsOpen {q : P | (q : E) ∈ bifocalInterior f₁ f₂ A} :=
    (isOpen_bifocalInterior f₁ f₂ A).preimage continuous_subtype_val
  rw [hopen.frontier_eq, closure_subtype_bifocalInterior P hf₁ ha]
  ext q
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_bifocalDisk_iff, mem_bifocalInterior_iff,
    mem_bifocalEllipse_iff, not_lt]
  exact le_antisymm_iff.symm

end DirectorEnvelope

/-! ### Focus-Directrix Characterization -/

section FocusDirectrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hyperplane_foot_mem_and_norm {d u : E} (hu : u ≠ 0) (q : E) :
    q - (⟪q - d, u⟫_ℝ / ‖u‖ ^ 2) • u - d ∈ (ℝ ∙ u)ᗮ ∧
    ‖(⟪q - d, u⟫_ℝ / ‖u‖ ^ 2) • u‖ = |⟪q - d, u⟫_ℝ| / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨?_, ?_⟩
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, sub_right_comm, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm u (q - d),
      div_mul_cancel₀ _ (sq_pos_of_pos hu_pos).ne', sub_self]
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
    field_simp [hu_pos.ne']

/-- Norm of the orthogonal residual of `q` onto `d + (ℝ ∙ u)ᗮ` (`u ≠ 0`) via
`Submodule.starProjection`: equals `|⟪q - d, u⟫_ℝ| / ‖u‖`. -/
theorem norm_sub_starProjection_orthogonal {d u : E} (hu : u ≠ 0) (q : E) :
    ‖q - (d + ((ℝ ∙ u)ᗮ).starProjection (q - d))‖ = |⟪q - d, u⟫_ℝ| / ‖u‖ := by
  obtain ⟨hmem, hnorm⟩ := hyperplane_foot_mem_and_norm hu q
  set v : E := (q - d) - (⟪q - d, u⟫_ℝ / ‖u‖ ^ 2) • u
  have hv_mem : v ∈ (ℝ ∙ u)ᗮ := by simpa [v, sub_right_comm] using hmem
  have hvo : (q - d) - v ∈ ((ℝ ∙ u)ᗮ)ᗮ := Submodule.le_orthogonal_orthogonal _ <| by
    rw [show (q - d) - v = (⟪q - d, u⟫_ℝ / ‖u‖ ^ 2) • u by dsimp [v]; abel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  rw [Submodule.eq_starProjection_of_mem_orthogonal hv_mem hvo,
    show q - (d + v) = (⟪q - d, u⟫_ℝ / ‖u‖ ^ 2) • u by dsimp [v]; abel, hnorm]

/-- Metric distance `Metric.infDist` from `q` to the orthogonal hyperplane
`AffineSubspace.mk' d (ℝ ∙ u)ᗮ` (`u ≠ 0`) equals `|⟪q - d, u⟫_ℝ| / ‖u‖`. -/
theorem infDist_mk'_orthogonal {d u : E} (hu : u ≠ 0) (q : E) :
    Metric.infDist q (AffineSubspace.mk' d (ℝ ∙ u)ᗮ) = |⟪q - d, u⟫_ℝ| / ‖u‖ := by
  obtain ⟨hp'_orth, hnorm⟩ := hyperplane_foot_mem_and_norm hu q
  let p' : E := q - (⟪q - d, u⟫_ℝ / ‖u‖ ^ 2) • u
  have hp'_mem : p' ∈ AffineSubspace.mk' d (ℝ ∙ u)ᗮ := hp'_orth
  have hdist_p' : dist q p' = |⟪q - d, u⟫_ℝ| / ‖u‖ := by
    rw [dist_eq_norm, show q - p' = (⟪q - d, u⟫_ℝ / ‖u‖ ^ 2) • u by dsimp [p']; abel, hnorm]
  rw [← hdist_p']
  refine le_antisymm (Metric.infDist_le_dist_of_mem hp'_mem)
    ((Metric.le_infDist (mk'_nonempty d (ℝ ∙ u)ᗮ)).mpr fun p hp ↦ ?_)
  have hp'p : p' - p ∈ (ℝ ∙ u)ᗮ := by
    rw [show p' - p = (p' - d) - (p - d) by abel]; exact Submodule.sub_mem _ hp'_mem hp
  have horth : ⟪q - p', p' - p⟫_ℝ = 0 := by
    rw [show q - p' = (⟪q - d, u⟫_ℝ / ‖u‖ ^ 2) • u by dsimp [p']; abel, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hp'p, mul_zero]
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, show q - p = (q - p') + (p' - p) by abel,
    norm_add_sq_real, horth]
  linarith [sq_nonneg ‖p' - p‖]

/-- Focus-directrix characterization of a nondegenerate bifocal ellipse (`f₁ ≠ f₂`,
`dist f₁ f₂ < 2 * A`) via `Metric.infDist` to the directrix hyperplane `D₁`. -/
theorem mem_bifocalEllipse_iff_focus_directrix {f₁ f₂ : E} {A : ℝ}
    (hne : f₁ ≠ f₂) (ha : dist f₁ f₂ < 2 * A) (q : E) :
    let c := dist f₁ f₂ / 2
    let e := c / A
    let d₁ := f₁ - ((A ^ 2 - c ^ 2) / (2 * c ^ 2)) • (f₂ - f₁)
    let D₁ := AffineSubspace.mk' d₁ (ℝ ∙ (f₂ - f₁))ᗮ
    q ∈ bifocalEllipse f₁ f₂ A ↔ dist q f₁ = e * Metric.infDist q D₁ := by
  intro c e d₁ D₁
  set u : E := f₂ - f₁
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne.symm
  have hu_norm : ‖u‖ = 2 * c := by dsimp [u, c]; rw [← dist_eq_norm, dist_comm]; ring
  have hc_pos : 0 < c := by dsimp [c]; linarith [dist_pos.mpr hne]
  have hcA : c < A := by dsimp [c]; linarith
  have hA_pos : 0 < A := lt_trans hc_pos hcA
  rw [mem_bifocalEllipse_iff_norm, dist_eq_norm, infDist_mk'_orthogonal hu_ne q, hu_norm]
  set x : E := q - f₁
  have hqd₁ : ⟪q - d₁, u⟫_ℝ = ⟪x, u⟫_ℝ + 2 * (A ^ 2 - c ^ 2) := by
    rw [show q - d₁ = x + ((A ^ 2 - c ^ 2) / (2 * c ^ 2)) • u by dsimp [x, d₁, u]; abel,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
    field_simp [hc_pos.ne']
  rw [hqd₁, show q - f₂ = x - u by dsimp [x, u]; abel]
  have hrhs : (‖x‖ = e * (|⟪x, u⟫_ℝ + 2 * (A ^ 2 - c ^ 2)| / (2 * c))) ↔
      2 * A * ‖x‖ = |⟪x, u⟫_ℝ + 2 * (A ^ 2 - c ^ 2)| := by
    dsimp [e]
    refine ⟨fun h ↦ ?_, fun h ↦ by field_simp [hA_pos.ne', hc_pos.ne']; linarith⟩
    have hmul := congrArg (fun t ↦ 2 * A * t) h
    field_simp [hA_pos.ne', hc_pos.ne'] at hmul ⊢; linarith
  rw [hrhs]
  have hcs : |⟪x, u⟫_ℝ| ≤ 2 * c * ‖x‖ := by
    have h := abs_real_inner_le_norm x u; rw [hu_norm, mul_comm] at h; exact h
  have hsub_sq : ‖x - u‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, u⟫_ℝ + 4 * c ^ 2 := by
    rw [norm_sub_sq_real, hu_norm]; ring
  constructor
  · intro hsum
    have hsq : ‖x - u‖ ^ 2 = (2 * A - ‖x‖) ^ 2 := by rw [show ‖x - u‖ = 2 * A - ‖x‖ by linarith]
    rw [hsub_sq] at hsq
    rw [show ⟪x, u⟫_ℝ + 2 * (A ^ 2 - c ^ 2) = 2 * A * ‖x‖ by linarith,
      abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg x))]
  · intro habs
    obtain ⟨hge, hle⟩ := abs_le.mp hcs
    have hpos : 0 < ⟪x, u⟫_ℝ + 2 * (A ^ 2 - c ^ 2) := by
      by_contra hnp; push Not at hnp; rw [abs_of_nonpos hnp] at habs
      have hac_sq : 0 < A ^ 2 - c ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hc_pos.le hA_pos.le).mpr hcA)
      linarith [mul_nonneg (by linarith : 0 ≤ A - c) (norm_nonneg x)]
    rw [abs_of_pos hpos] at habs
    have hx_le : ‖x‖ ≤ A + c := le_of_mul_le_mul_left
      (show (A - c) * ‖x‖ ≤ (A - c) * (A + c) by
        linarith [show 2 * ((A - c) * (A + c)) = 2 * (A ^ 2 - c ^ 2) by ring]) (by linarith)
    have hsq : ‖x - u‖ ^ 2 = (2 * A - ‖x‖) ^ 2 := by rw [hsub_sq]; linarith
    linarith [(sq_eq_sq₀ (norm_nonneg (x - u)) (by linarith)).mp hsq]

/-- Focus-directrix characterization via `Submodule.starProjection` onto the directrix direction
`(ℝ ∙ (f₂ - f₁))ᗮ`. -/
theorem mem_bifocalEllipse_iff_focus_directrix_starProjection {f₁ f₂ : E} {A : ℝ}
    (hne : f₁ ≠ f₂) (ha : dist f₁ f₂ < 2 * A) (q : E) :
    let c := dist f₁ f₂ / 2
    let e := c / A
    let d₁ := f₁ - ((A ^ 2 - c ^ 2) / (2 * c ^ 2)) • (f₂ - f₁)
    q ∈ bifocalEllipse f₁ f₂ A ↔
      dist q f₁ = e * ‖q - (d₁ + ((ℝ ∙ (f₂ - f₁))ᗮ).starProjection (q - d₁))‖ := by
  intro c e d₁
  have hu_ne : f₂ - f₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hfd : q ∈ bifocalEllipse f₁ f₂ A ↔
      dist q f₁ = e * Metric.infDist q (AffineSubspace.mk' d₁ (ℝ ∙ (f₂ - f₁))ᗮ) :=
    mem_bifocalEllipse_iff_focus_directrix hne ha q
  rw [hfd, infDist_mk'_orthogonal hu_ne q, norm_sub_starProjection_orthogonal hu_ne q]

end FocusDirectrix

/-! ### Concrete Non-Vacuity Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section BenchmarkWitnesses

/-- Left focus `(-3, 0)` of the canonical `(3, 4, 5)` benchmark ellipse in `ℝ²`. -/
noncomputable def benchmarkFocusLeft : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 0]

theorem benchmarkFocusLeft_def : benchmarkFocusLeft = WithLp.toLp 2 ![-3, 0] := rfl

/-- Right focus `(3, 0)` of the canonical `(3, 4, 5)` benchmark ellipse in `ℝ²`. -/
noncomputable def benchmarkFocusRight : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]

theorem benchmarkFocusRight_def : benchmarkFocusRight = WithLp.toLp 2 ![3, 0] := rfl

/-- The focal distance between `(-3, 0)` and `(3, 0)` equals `6`. -/
theorem dist_benchmarkFoci : dist benchmarkFocusLeft benchmarkFocusRight = 6 := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_eq_norm, norm_sq_fin2]; simp [benchmarkFocusLeft, benchmarkFocusRight]; norm_num

/-- Co-vertex `(0, 4)` lies on the `(3, 4, 5)` benchmark ellipse, `(0, 0)` lies in its open
interior, and `(0, 5)` lies outside its closed disk. -/
theorem mem_and_notMem_benchmark_bifocal :
    WithLp.toLp 2 ![0, 4] ∈ bifocalEllipse benchmarkFocusLeft benchmarkFocusRight 5 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ bifocalInterior benchmarkFocusLeft benchmarkFocusRight 5 ∧
    WithLp.toLp 2 ![0, 5] ∉ bifocalDisk benchmarkFocusLeft benchmarkFocusRight 5 := by
  have hd_eq : ∀ x y a b : ℝ,
      dist (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a, b]) =
        Real.sqrt ((x - a) ^ 2 + (y - b) ^ 2) := fun x y a b ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_fin2]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_bifocalEllipse_iff, benchmarkFocusLeft_def, benchmarkFocusRight_def, hd_eq, hd_eq]
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h25]
  · rw [mem_bifocalInterior_iff, benchmarkFocusLeft_def, benchmarkFocusRight_def,
      show (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] by ext i; fin_cases i <;> simp,
      hd_eq, hd_eq]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h9]
  · rw [mem_bifocalDisk_iff, benchmarkFocusLeft_def, benchmarkFocusRight_def, hd_eq, hd_eq, not_le]
    have hgt : (5 : ℝ) < Real.sqrt 34 := by
      rw [show (5 : ℝ) = Real.sqrt 25 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : ((0 : ℝ) - -3) ^ 2 + (5 - 0) ^ 2 = 34 := by norm_num
    have h2 : ((0 : ℝ) - 3) ^ 2 + (5 - 0) ^ 2 = 34 := by norm_num
    rw [h1, h2]; linarith

/-- Exact area benchmark: the filled `(3, 4, 5)` bifocal ellipse has Lebesgue area `20 * π`. -/
theorem measureReal_bifocalDisk_benchmark :
    volume.real (bifocalDisk benchmarkFocusLeft benchmarkFocusRight 5) = 20 * Real.pi := by
  have ha : dist benchmarkFocusLeft benchmarkFocusRight < 2 * 5 := by
    rw [dist_benchmarkFoci]; norm_num
  rw [measureReal_bifocalDisk_fin_two ha, dist_benchmarkFoci,
    show Real.sqrt (5 ^ 2 - (6 / 2 : ℝ) ^ 2) = 4 by
      rw [show (5 ^ 2 - (6 / 2 : ℝ) ^ 2) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- Concrete director-circle tangency benchmark: for `(3, 8)` at distance `10 = 2 * 5` from
`(-3, 0)`, the perpendicular bisector `y = 4` of `(3, 0)` and `(3, 8)` is tangent to the
`(3, 4, 5)` bifocal ellipse in `ℝ²`. -/
theorem isPlanarTangentLine_benchmark :
    IsPlanarTangentLine (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (perpBisector benchmarkFocusRight (WithLp.toLp 2 ![3, 8]) ⊓
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).toAffineSubspace)
      (((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        bifocalEllipse benchmarkFocusLeft benchmarkFocusRight 5) := by
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have ha : dist benchmarkFocusLeft benchmarkFocusRight < 2 * 5 := by
    rw [dist_benchmarkFoci]; norm_num
  have hv : dist (WithLp.toLp 2 ![3, 8] : EuclideanSpace ℝ (Fin 2)) benchmarkFocusLeft = 2 * 5 := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_eq_norm, norm_sq_fin2, benchmarkFocusLeft_def]; simp; norm_num
  exact isPlanarTangentLine_perpBisector_inf_of_mem_sphere ⊤ htop Submodule.mem_top
    Submodule.mem_top ha Submodule.mem_top hv

end BenchmarkWitnesses

end EuclideanGeometry

end Papers.arxiv_2502_21222
