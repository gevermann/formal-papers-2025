module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phapaengmuang Sukkasem, Supanut Chaidee,
   Watit Khokthong, "An Algorithm for Illuminating $n$ Nonoverlapping Circular Discs' Boundaries
   on the Plane with Application to Tree Stem Illumination Problem", arXiv:2503.20440,
   https://arxiv.org/abs/2503.20440, DOI:
   https://doi.org/10.2306/scienceasia1513-1874.2025.s018. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Power

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Planar Circular Disc Illumination (`arXiv:2503.20440`)

This module defines the Euclidean plane, circular discs with positive radius, nonoverlapping
conditions, point visibility/illumination, tangent lines and outer half-planes, slabs between
pairs of circular discs (Definition 1, `main.tex:204-205`), objective arcs (`main.tex:219`),
feasible regions of triples of discs (Definition 2, `main.tex:233-234`), and the Laguerre power
distance, Laguerre Voronoi diagram, and 3D paraboloid lifting (`main.tex:168-170`), reusing
`EuclideanGeometry.Sphere` and `EuclideanGeometry.Sphere.power` from `Mathlib`.

## Main definitions

* `Papers.arxiv_2503_20440.Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2503_20440.CircularDisc`: a circular disc in `Plane` extending
  `EuclideanGeometry.Sphere Plane` with strictly positive radius.
* `Papers.arxiv_2503_20440.Nonoverlapping`: two circular discs whose closed discs are disjoint.
* `Papers.arxiv_2503_20440.Illuminates` and `Papers.arxiv_2503_20440.IlluminatesAmong`:
  visibility of a boundary point from an illuminating point, unobstructed by the disc or by a
  collection of discs.
* `Papers.arxiv_2503_20440.tangentLine`, `Papers.arxiv_2503_20440.outerHalfPlane`,
  `Papers.arxiv_2503_20440.segmentIntersectionPoint`, `Papers.arxiv_2503_20440.slab`,
  `Papers.arxiv_2503_20440.slabMiddleLine`, `Papers.arxiv_2503_20440.objectiveArc`,
  `Papers.arxiv_2503_20440.feasibleRegion`.
* `Papers.arxiv_2503_20440.laguerreDistance`, `Papers.arxiv_2503_20440.laguerreVoronoiCell`,
  `Papers.arxiv_2503_20440.laguerreLift`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_20440

noncomputable section

/-- The two-dimensional Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean space $\mathbb{R}^3$, used for the Laguerre paraboloid lift. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a point `(x, y)` in `Plane`. -/
def mkPlane (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := by rfl

@[simp]
theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := by rfl

/-- Construct a point `(x, y, z)` in `Space3`. -/
def mkSpace3 (x y z : ℝ) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp]
theorem mkSpace3_apply_zero (x y z : ℝ) : mkSpace3 x y z 0 = x := by rfl

@[simp]
theorem mkSpace3_apply_one (x y z : ℝ) : mkSpace3 x y z 1 = y := by rfl

@[simp]
theorem mkSpace3_apply_two (x y z : ℝ) : mkSpace3 x y z 2 = z := by rfl

/-- Standard inner product formula in `Plane` in terms of coordinates. -/
theorem inner_plane_eq (u v : Plane) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Squared Euclidean norm formula in `Plane` in terms of coordinates. -/
theorem norm_sq_plane_eq (u : Plane) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane_eq]
  ring

/-- Squared Euclidean distance formula in `Plane` in terms of coordinates. -/
theorem dist_sq_plane_eq (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_eq]
  rfl

/-- Quarter-turn counterclockwise rotation $(x, y) \mapsto (-y, x)$ in `Plane`. -/
def rot90 (v : Plane) : Plane :=
  mkPlane (-v 1) (v 0)

@[simp]
theorem rot90_apply_zero (v : Plane) : rot90 v 0 = -v 1 := by rfl

@[simp]
theorem rot90_apply_one (v : Plane) : rot90 v 1 = v 0 := by rfl

/-- `rot90 v` is orthogonal to `v`. -/
@[simp]
theorem inner_rot90_left (v : Plane) : ⟪rot90 v, v⟫ = 0 := by
  rw [inner_plane_eq, rot90_apply_zero, rot90_apply_one]
  ring

/-- `v` is orthogonal to `rot90 v`. -/
@[simp]
theorem inner_rot90_right (v : Plane) : ⟪v, rot90 v⟫ = 0 := by
  rw [real_inner_comm, inner_rot90_left]

/-- `rot90` preserves Euclidean norm. -/
@[simp]
theorem norm_rot90 (v : Plane) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_plane_eq, norm_sq_plane_eq, rot90_apply_zero, rot90_apply_one]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

/-- `rot90 v` is nonzero iff `v` is nonzero. -/
theorem rot90_ne_zero {v : Plane} (hv : v ≠ 0) : rot90 v ≠ 0 := by
  intro h
  apply hv
  rw [← norm_eq_zero, ← norm_rot90, h, norm_zero]

/-- A planar circular disc with center `center : Plane` and strictly positive radius `radius`. -/
@[ext]
structure CircularDisc extends EuclideanGeometry.Sphere Plane where
  /-- Positivity of the disc radius. -/
  radius_pos : 0 < radius

namespace CircularDisc

/-- The closed circular disc $\overline{B}(c, r)$. -/
def closedDisc (C : CircularDisc) : Set Plane :=
  Metric.closedBall C.center C.radius

/-- The open interior disc $B(c, r)$. -/
def openDisc (C : CircularDisc) : Set Plane :=
  Metric.ball C.center C.radius

/-- The boundary circle (circumference) $\partial C = S(c, r)$. -/
def boundary (C : CircularDisc) : Set Plane :=
  Metric.sphere C.center C.radius

theorem mem_closedDisc_iff {C : CircularDisc} {x : Plane} :
    x ∈ C.closedDisc ↔ dist x C.center ≤ C.radius := by rfl

theorem mem_openDisc_iff {C : CircularDisc} {x : Plane} :
    x ∈ C.openDisc ↔ dist x C.center < C.radius := by rfl

theorem mem_boundary_iff {C : CircularDisc} {x : Plane} :
    x ∈ C.boundary ↔ dist x C.center = C.radius := by rfl

theorem openDisc_subset_closedDisc (C : CircularDisc) : C.openDisc ⊆ C.closedDisc :=
  Metric.ball_subset_closedBall

theorem boundary_subset_closedDisc (C : CircularDisc) : C.boundary ⊆ C.closedDisc :=
  Metric.sphere_subset_closedBall

theorem radius_nonneg (C : CircularDisc) : 0 ≤ C.radius :=
  C.radius_pos.le

theorem radius_ne_zero (C : CircularDisc) : C.radius ≠ 0 :=
  C.radius_pos.ne'

theorem sub_center_ne_zero_of_mem_boundary {C : CircularDisc} {p : Plane} (hp : p ∈ C.boundary) :
    p - C.center ≠ 0 := by
  intro h
  have hdist : dist p C.center = 0 := by
    rw [dist_eq_norm, h, norm_zero]
  linarith [mem_boundary_iff.mp hp, C.radius_pos]

theorem norm_sub_center_of_mem_boundary {C : CircularDisc} {p : Plane} (hp : p ∈ C.boundary) :
    ‖p - C.center‖ = C.radius := by
  simpa [dist_eq_norm] using mem_boundary_iff.mp hp

end CircularDisc

/-- Two circular discs are nonoverlapping when their closed discs are disjoint. -/
def Nonoverlapping (C₁ C₂ : CircularDisc) : Prop :=
  Disjoint C₁.closedDisc C₂.closedDisc

theorem Nonoverlapping.symm {C₁ C₂ : CircularDisc} (h : Nonoverlapping C₁ C₂) :
    Nonoverlapping C₂ C₁ :=
  Disjoint.symm h

/-- Two circular discs are nonoverlapping iff the sum of their radii is strictly less than the
distance between their centers. -/
theorem nonoverlapping_iff_radius_add_lt_dist {C₁ C₂ : CircularDisc} :
    Nonoverlapping C₁ C₂ ↔ C₁.radius + C₂.radius < dist C₁.center C₂.center := by
  constructor
  · intro hdisj
    by_contra hle
    push Not at hle
    by_cases heq : C₁.center = C₂.center
    · have hmem : C₁.center ∈ C₁.closedDisc ∩ C₂.closedDisc := by
        refine ⟨?_, ?_⟩
        · simp [CircularDisc.mem_closedDisc_iff, C₁.radius_nonneg]
        · simp [CircularDisc.mem_closedDisc_iff, heq, C₂.radius_nonneg]
      exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
    · have hdpos : 0 < dist C₁.center C₂.center := dist_pos.mpr heq
      by_cases h1 : dist C₁.center C₂.center ≤ C₁.radius
      · have hmem : C₂.center ∈ C₁.closedDisc ∩ C₂.closedDisc := by
          refine ⟨?_, ?_⟩
          · rw [CircularDisc.mem_closedDisc_iff, dist_comm]
            exact h1
          · simp [CircularDisc.mem_closedDisc_iff, C₂.radius_nonneg]
        exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
      · push Not at h1
        set d := dist C₁.center C₂.center
        set t := C₁.radius / d
        have ht0 : 0 ≤ t := div_nonneg C₁.radius_nonneg hdpos.le
        have ht1 : t ≤ 1 := (div_le_one hdpos).mpr h1.le
        set x : Plane := C₁.center + t • (C₂.center - C₁.center)
        have hx1 : dist x C₁.center = C₁.radius := by
          rw [dist_eq_norm]
          have hsub : x - C₁.center = t • (C₂.center - C₁.center) := by simp [x]
          rw [hsub, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm]
          exact div_mul_cancel₀ C₁.radius hdpos.ne'
        have hx2 : dist x C₂.center ≤ C₂.radius := by
          rw [dist_eq_norm]
          have hsub : x - C₂.center = (t - 1) • (C₂.center - C₁.center) := by
            simp only [x]
            module
          rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr ht1), ← dist_eq_norm, dist_comm]
          have hval : -(t - 1) * d = d - C₁.radius := by
            have : t * d = C₁.radius := div_mul_cancel₀ C₁.radius hdpos.ne'
            linarith
          linarith
        exact Set.disjoint_left.mp hdisj
          (CircularDisc.mem_closedDisc_iff.mpr hx1.le)
          (CircularDisc.mem_closedDisc_iff.mpr hx2)
  · intro hlt
    rw [Nonoverlapping, Set.disjoint_left]
    intro x hx1 hx2
    have htri : dist C₁.center C₂.center ≤ dist C₁.center x + dist x C₂.center :=
      dist_triangle _ _ _
    rw [dist_comm C₁.center x] at htri
    linarith [CircularDisc.mem_closedDisc_iff.mp hx1, CircularDisc.mem_closedDisc_iff.mp hx2]

theorem Nonoverlapping.radius_add_lt_dist {C₁ C₂ : CircularDisc} (h : Nonoverlapping C₁ C₂) :
    C₁.radius + C₂.radius < dist C₁.center C₂.center :=
  nonoverlapping_iff_radius_add_lt_dist.mp h

theorem Nonoverlapping.dist_pos {C₁ C₂ : CircularDisc} (h : Nonoverlapping C₁ C₂) :
    0 < dist C₁.center C₂.center := by
  linarith [h.radius_add_lt_dist, C₁.radius_pos, C₂.radius_pos]

theorem Nonoverlapping.center_ne {C₁ C₂ : CircularDisc} (h : Nonoverlapping C₁ C₂) :
    C₁.center ≠ C₂.center :=
  _root_.dist_pos.mp h.dist_pos

/-- A point `p` on `C.boundary` is illuminated by `q` (relative to `C`) if the closed segment
`[p, q]` does not enter the open interior `C.openDisc` (cf. `main.tex:162, 184-190`). -/
def Illuminates (C : CircularDisc) (p q : Plane) : Prop :=
  p ∈ C.boundary ∧ Disjoint (segment ℝ p q) C.openDisc

/-- A point `p` on `C.boundary` is illuminated by `q` among a collection `S` of circular discs if
the closed segment `[p, q]` avoids the open interior of every disc in `S`. -/
def IlluminatesAmong (S : Set CircularDisc) (C : CircularDisc) (p q : Plane) : Prop :=
  p ∈ C.boundary ∧ ∀ D ∈ S, Disjoint (segment ℝ p q) D.openDisc

theorem IlluminatesAmong.illuminates {S : Set CircularDisc} {C : CircularDisc} {p q : Plane}
    (h : IlluminatesAmong S C p q) (hC : C ∈ S) : Illuminates C p q :=
  ⟨h.1, h.2 C hC⟩

theorem illuminates_iff {C : CircularDisc} {p q : Plane} :
    Illuminates C p q ↔ p ∈ C.boundary ∧ Disjoint (segment ℝ p q) C.openDisc := by rfl

theorem illuminatesAmong_iff {S : Set CircularDisc} {C : CircularDisc} {p q : Plane} :
    IlluminatesAmong S C p q ↔
      p ∈ C.boundary ∧ ∀ D ∈ S, Disjoint (segment ℝ p q) D.openDisc := by rfl

/-- The tangent line $l_p$ to the circular disc `C` at boundary point `p` (`main.tex:185`). -/
def tangentLine (C : CircularDisc) (p : Plane) : Set Plane :=
  {x | ⟪x - p, p - C.center⟫ = 0}

/-- The closed outer half-plane bounded by the tangent line $l_p$ to `C` at `p` on the side that
does not contain the open disc `C.openDisc` (`main.tex:185`). -/
def outerHalfPlane (C : CircularDisc) (p : Plane) : Set Plane :=
  {x | 0 ≤ ⟪x - p, p - C.center⟫}

/-- The open outer half-plane bounded by the tangent line $l_p$ to `C` at `p`. -/
def openOuterHalfPlane (C : CircularDisc) (p : Plane) : Set Plane :=
  {x | 0 < ⟪x - p, p - C.center⟫}

theorem mem_tangentLine_iff {C : CircularDisc} {p x : Plane} :
    x ∈ tangentLine C p ↔ ⟪x - p, p - C.center⟫ = 0 := by rfl

theorem mem_outerHalfPlane_iff {C : CircularDisc} {p x : Plane} :
    x ∈ outerHalfPlane C p ↔ 0 ≤ ⟪x - p, p - C.center⟫ := by rfl

theorem mem_openOuterHalfPlane_iff {C : CircularDisc} {p x : Plane} :
    x ∈ openOuterHalfPlane C p ↔ 0 < ⟪x - p, p - C.center⟫ := by rfl

theorem openOuterHalfPlane_subset_outerHalfPlane (C : CircularDisc) (p : Plane) :
    openOuterHalfPlane C p ⊆ outerHalfPlane C p :=
  fun _ hx ↦ le_of_lt (mem_openOuterHalfPlane_iff.mp hx)

theorem self_mem_outerHalfPlane (C : CircularDisc) (p : Plane) : p ∈ outerHalfPlane C p := by
  simp [mem_outerHalfPlane_iff]

/-- Every closed outer half-plane is convex. -/
theorem convex_outerHalfPlane (C : CircularDisc) (p : Plane) : Convex ℝ (outerHalfPlane C p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_outerHalfPlane_iff] at hx hy ⊢
  have hsub : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    calc a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
      _ = a • (x - p) + b • (y - p) := by module
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- Every closed outer half-plane is closed. -/
theorem isClosed_outerHalfPlane (C : CircularDisc) (p : Plane) :
    IsClosed (outerHalfPlane C p) :=
  isClosed_le continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)

/-- Every open outer half-plane is open. -/
theorem isOpen_openOuterHalfPlane (C : CircularDisc) (p : Plane) :
    IsOpen (openOuterHalfPlane C p) :=
  isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)

/-- The outer half-plane at `p ∈ C.boundary` is disjoint from the open disc `C.openDisc`. -/
theorem disjoint_outerHalfPlane_openDisc {C : CircularDisc} {p : Plane} (hp : p ∈ C.boundary) :
    Disjoint (outerHalfPlane C p) C.openDisc := by
  rw [Set.disjoint_left]
  intro x hx hball
  have hnorm : ‖p - C.center‖ = C.radius := C.norm_sub_center_of_mem_boundary hp
  have hinner : 0 ≤ ⟪x - p, p - C.center⟫ := mem_outerHalfPlane_iff.mp hx
  have hexp : ‖x - C.center‖ ^ 2 =
      C.radius ^ 2 + 2 * ⟪x - p, p - C.center⟫ + ‖x - p‖ ^ 2 := by
    have hsplit : x - C.center = (p - C.center) + (x - p) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm, hnorm]
  have hlt : ‖x - C.center‖ < C.radius := by
    simpa [CircularDisc.mem_openDisc_iff, dist_eq_norm] using hball
  have hsq : ‖x - C.center‖ ^ 2 < C.radius ^ 2 := by nlinarith [norm_nonneg (x - C.center)]
  nlinarith [sq_nonneg ‖x - p‖]

/-- Unit direction vector from `a` to `b` in `Plane`. -/
def unitDir (a b : Plane) : Plane :=
  (dist a b)⁻¹ • (b - a)

theorem norm_unitDir {a b : Plane} (hab : a ≠ b) : ‖unitDir a b‖ = 1 := by
  have hd : 0 < dist a b := dist_pos.mpr hab
  rw [unitDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
    dist_comm b a, inv_mul_cancel₀ hd.ne']

theorem unitDir_ne_zero {a b : Plane} (hab : a ≠ b) : unitDir a b ≠ 0 := by
  intro h
  have := norm_unitDir hab
  rw [h, norm_zero] at this
  norm_num at this

theorem unitDir_symm (a b : Plane) : unitDir b a = -unitDir a b := by
  rw [unitDir, unitDir, dist_comm]
  have hsub : a - b = -(b - a) := by abel
  rw [hsub, smul_neg]

theorem dist_smul_unitDir {a b : Plane} (hab : a ≠ b) :
    dist a b • unitDir a b = b - a := by
  have hd : dist a b ≠ 0 := (dist_pos.mpr hab).ne'
  rw [unitDir, smul_smul, mul_inv_cancel₀ hd, one_smul]

theorem inner_self_unitDir {a b : Plane} (hab : a ≠ b) :
    ⟪unitDir a b, unitDir a b⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitDir hab, one_pow]

/-- The intersection point $p_{1,2}$ of the center-joining segment $[c_1, c_2]$ with the boundary
of `C₁` (`main.tex:204-205`). -/
def segmentIntersectionPoint (C₁ C₂ : CircularDisc) : Plane :=
  C₁.center + C₁.radius • unitDir C₁.center C₂.center

theorem segmentIntersectionPoint_sub_center (C₁ C₂ : CircularDisc) :
    segmentIntersectionPoint C₁ C₂ - C₁.center = C₁.radius • unitDir C₁.center C₂.center := by
  simp [segmentIntersectionPoint]

theorem segmentIntersectionPoint_mem_boundary {C₁ C₂ : CircularDisc}
    (hne : C₁.center ≠ C₂.center) :
    segmentIntersectionPoint C₁ C₂ ∈ C₁.boundary := by
  rw [CircularDisc.mem_boundary_iff, dist_eq_norm, segmentIntersectionPoint_sub_center,
    norm_smul, Real.norm_of_nonneg C₁.radius_nonneg, norm_unitDir hne, mul_one]

theorem segmentIntersectionPoint_mem_segment {C₁ C₂ : CircularDisc}
    (h : Nonoverlapping C₁ C₂) :
    segmentIntersectionPoint C₁ C₂ ∈ segment ℝ C₁.center C₂.center := by
  have hd : 0 < dist C₁.center C₂.center := h.dist_pos
  have hrlt : C₁.radius < dist C₁.center C₂.center := by
    linarith [h.radius_add_lt_dist, C₂.radius_pos]
  set t := C₁.radius / dist C₁.center C₂.center
  refine ⟨1 - t, t, ?_, ?_, ?_, ?_⟩
  · have : t ≤ 1 := (div_le_one hd).mpr hrlt.le
    linarith
  · exact div_nonneg C₁.radius_nonneg hd.le
  · ring
  · rw [segmentIntersectionPoint, unitDir, smul_smul]
    have ht : C₁.radius * (dist C₁.center C₂.center)⁻¹ = t := by
      simp only [t, div_eq_mul_inv]
    rw [ht]
    module

/-- For nonoverlapping discs `C₁, C₂`, `segmentIntersectionPoint C₁ C₂` is the unique point in the
intersection of the center segment `[C₁.center, C₂.center]` with `C₁.boundary`. -/
theorem eq_segmentIntersectionPoint_of_mem_segment_boundary {C₁ C₂ : CircularDisc}
    (h : Nonoverlapping C₁ C₂) {p : Plane}
    (hseg : p ∈ segment ℝ C₁.center C₂.center) (hbnd : p ∈ C₁.boundary) :
    p = segmentIntersectionPoint C₁ C₂ := by
  rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
  have hsub : a • C₁.center + b • C₂.center - C₁.center = b • (C₂.center - C₁.center) := by
    calc a • C₁.center + b • C₂.center - C₁.center
        = a • C₁.center + b • C₂.center - (a + b) • C₁.center := by rw [hab, one_smul]
      _ = b • (C₂.center - C₁.center) := by module
  have hnorm : b * dist C₁.center C₂.center = C₁.radius := by
    have h1 : ‖a • C₁.center + b • C₂.center - C₁.center‖ = C₁.radius :=
      C₁.norm_sub_center_of_mem_boundary hbnd
    rw [hsub, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm, dist_comm] at h1
    exact h1
  have hb_eq : b = C₁.radius * (dist C₁.center C₂.center)⁻¹ := by
    have hd : dist C₁.center C₂.center ≠ 0 := h.dist_pos.ne'
    calc b = b * dist C₁.center C₂.center * (dist C₁.center C₂.center)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
      _ = C₁.radius * (dist C₁.center C₂.center)⁻¹ := by rw [hnorm]
  have hp_eq : a • C₁.center + b • C₂.center = C₁.center + b • (C₂.center - C₁.center) := by
    calc a • C₁.center + b • C₂.center
        = C₁.center + (a • C₁.center + b • C₂.center - C₁.center) := by abel
      _ = C₁.center + b • (C₂.center - C₁.center) := by rw [hsub]
  rw [hp_eq, segmentIntersectionPoint, unitDir, smul_smul, hb_eq]

/-- **Definition 1** (`main.tex:204-205`): the slab $S_{i,j}$ of two circular discs `C₁` and `C₂`,
defined as the intersection of the two outer closed half-planes at the segment-boundary
intersection points `p₁ = segmentIntersectionPoint C₁ C₂` and
`p₂ = segmentIntersectionPoint C₂ C₁`. -/
def slab (C₁ C₂ : CircularDisc) : Set Plane :=
  outerHalfPlane C₁ (segmentIntersectionPoint C₁ C₂) ∩
    outerHalfPlane C₂ (segmentIntersectionPoint C₂ C₁)

/-- Symmetry of the slab: $S_{i,j} = S_{j,i}$. -/
theorem slab_comm (C₁ C₂ : CircularDisc) : slab C₁ C₂ = slab C₂ C₁ :=
  Set.inter_comm _ _

theorem mem_slab_outerHalfPlane_iff {C₁ C₂ : CircularDisc} {q : Plane} :
    q ∈ slab C₁ C₂ ↔
      q ∈ outerHalfPlane C₁ (segmentIntersectionPoint C₁ C₂) ∧
        q ∈ outerHalfPlane C₂ (segmentIntersectionPoint C₂ C₁) := by rfl

/-- Every slab is convex. -/
theorem convex_slab (C₁ C₂ : CircularDisc) : Convex ℝ (slab C₁ C₂) :=
  (convex_outerHalfPlane _ _).inter (convex_outerHalfPlane _ _)

/-- Every slab is closed. -/
theorem isClosed_slab (C₁ C₂ : CircularDisc) : IsClosed (slab C₁ C₂) :=
  (isClosed_outerHalfPlane _ _).inter (isClosed_outerHalfPlane _ _)

/-- Characterization of `outerHalfPlane C₁ (segmentIntersectionPoint C₁ C₂)` in terms of the unit
direction vector `unitDir C₁.center C₂.center`. -/
theorem mem_outerHalfPlane_segmentIntersectionPoint_iff {C₁ C₂ : CircularDisc}
    (hne : C₁.center ≠ C₂.center) {q : Plane} :
    q ∈ outerHalfPlane C₁ (segmentIntersectionPoint C₁ C₂) ↔
      C₁.radius ≤ ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ := by
  rw [mem_outerHalfPlane_iff, segmentIntersectionPoint_sub_center, inner_smul_right]
  have hsub : q - segmentIntersectionPoint C₁ C₂ =
      (q - C₁.center) - C₁.radius • unitDir C₁.center C₂.center := by
    simp only [segmentIntersectionPoint]
    abel
  rw [hsub, inner_sub_left, real_inner_smul_left, inner_self_unitDir hne, mul_one]
  constructor
  · intro h
    have h0 : 0 ≤ ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ - C₁.radius :=
      nonneg_of_mul_nonneg_right h C₁.radius_pos
    linarith
  · intro h
    exact mul_nonneg C₁.radius_nonneg (sub_nonneg.mpr h)

/-- Characterization of `outerHalfPlane C₂ (segmentIntersectionPoint C₂ C₁)` in terms of the unit
direction vector `unitDir C₁.center C₂.center`. -/
theorem mem_outerHalfPlane_segmentIntersectionPoint_symm_iff {C₁ C₂ : CircularDisc}
    (hne : C₁.center ≠ C₂.center) {q : Plane} :
    q ∈ outerHalfPlane C₂ (segmentIntersectionPoint C₂ C₁) ↔
      ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ ≤
        dist C₁.center C₂.center - C₂.radius := by
  rw [mem_outerHalfPlane_segmentIntersectionPoint_iff hne.symm, unitDir_symm, inner_neg_right]
  have hsub : q - C₂.center = (q - C₁.center) - (C₂.center - C₁.center) := by abel
  rw [hsub, inner_sub_left, ← dist_smul_unitDir hne, real_inner_smul_left,
    inner_self_unitDir hne, mul_one]
  constructor <;> intro h <;> linarith

/-- Explicit coordinate-free projection characterization of membership in `slab C₁ C₂`:
$q \in S_{1,2} \iff r_1 \le \langle q - c_1, u_{12} \rangle \le d(c_1, c_2) - r_2$. -/
theorem mem_slab_iff {C₁ C₂ : CircularDisc} (hne : C₁.center ≠ C₂.center) {q : Plane} :
    q ∈ slab C₁ C₂ ↔
      C₁.radius ≤ ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ ∧
        ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ ≤
          dist C₁.center C₂.center - C₂.radius := by
  rw [slab, Set.mem_inter_iff, mem_outerHalfPlane_segmentIntersectionPoint_iff hne,
    mem_outerHalfPlane_segmentIntersectionPoint_symm_iff hne]

/-- Characterization of membership in `slab C₁ C₂` in terms of `⟪q, u⟫` directly. -/
theorem mem_slab_inner_iff {C₁ C₂ : CircularDisc} (hne : C₁.center ≠ C₂.center) {q : Plane} :
    q ∈ slab C₁ C₂ ↔
      ⟪C₁.center, unitDir C₁.center C₂.center⟫ + C₁.radius ≤
          ⟪q, unitDir C₁.center C₂.center⟫ ∧
        ⟪q, unitDir C₁.center C₂.center⟫ ≤
          ⟪C₂.center, unitDir C₁.center C₂.center⟫ - C₂.radius := by
  rw [mem_slab_iff hne, inner_sub_left]
  have hd : ⟪C₂.center, unitDir C₁.center C₂.center⟫ -
      ⟪C₁.center, unitDir C₁.center C₂.center⟫ = dist C₁.center C₂.center := by
    rw [← inner_sub_left, ← dist_smul_unitDir hne, real_inner_smul_left,
      inner_self_unitDir hne, mul_one]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The middle line of `slab C₁ C₂` (`main.tex:283`), halfway between its two parallel boundary
tangent lines. -/
def slabMiddleLine (C₁ C₂ : CircularDisc) : Set Plane :=
  {q | ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ =
    (C₁.radius + (dist C₁.center C₂.center - C₂.radius)) / 2}

theorem mem_slabMiddleLine_iff {C₁ C₂ : CircularDisc} {q : Plane} :
    q ∈ slabMiddleLine C₁ C₂ ↔
      ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ =
        (C₁.radius + (dist C₁.center C₂.center - C₂.radius)) / 2 := by rfl

/-- The **objective arc** (`main.tex:219`) on `C₁` associated with the triangle `(C₁, C₂, C₃)`:
the closed minor circular arc on `C₁.boundary` between `segmentIntersectionPoint C₁ C₂` and
`segmentIntersectionPoint C₁ C₃`, consisting of boundary points whose radial direction lies in
the nonnegative cone spanned by the two intersection-point radial directions. -/
def objectiveArc (C₁ C₂ C₃ : CircularDisc) : Set Plane :=
  {p ∈ C₁.boundary | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    p - C₁.center =
      a • (segmentIntersectionPoint C₁ C₂ - C₁.center) +
        b • (segmentIntersectionPoint C₁ C₃ - C₁.center)}

theorem mem_objectiveArc_iff {C₁ C₂ C₃ : CircularDisc} {p : Plane} :
    p ∈ objectiveArc C₁ C₂ C₃ ↔
      p ∈ C₁.boundary ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        p - C₁.center =
          a • (segmentIntersectionPoint C₁ C₂ - C₁.center) +
            b • (segmentIntersectionPoint C₁ C₃ - C₁.center) := by rfl

theorem objectiveArc_subset_boundary (C₁ C₂ C₃ : CircularDisc) :
    objectiveArc C₁ C₂ C₃ ⊆ C₁.boundary :=
  fun _ hp ↦ hp.1

theorem objectiveArc_comm (C₁ C₂ C₃ : CircularDisc) :
    objectiveArc C₁ C₂ C₃ = objectiveArc C₁ C₃ C₂ := by
  ext p
  simp only [objectiveArc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, a, b, ha, hb, heq⟩
    exact ⟨hp, b, a, hb, ha, by rw [heq, add_comm]⟩
  · rintro ⟨hp, a, b, ha, hb, heq⟩
    exact ⟨hp, b, a, hb, ha, by rw [heq, add_comm]⟩

theorem segmentIntersectionPoint_mem_objectiveArc_left {C₁ C₂ C₃ : CircularDisc}
    (hne : C₁.center ≠ C₂.center) :
    segmentIntersectionPoint C₁ C₂ ∈ objectiveArc C₁ C₂ C₃ :=
  ⟨segmentIntersectionPoint_mem_boundary hne, 1, 0, zero_le_one, le_rfl, by simp⟩

theorem segmentIntersectionPoint_mem_objectiveArc_right {C₁ C₂ C₃ : CircularDisc}
    (hne : C₁.center ≠ C₃.center) :
    segmentIntersectionPoint C₁ C₃ ∈ objectiveArc C₁ C₂ C₃ := by
  rw [objectiveArc_comm]
  exact segmentIntersectionPoint_mem_objectiveArc_left hne

/-- **Definition 2** (`main.tex:233-234`): the **feasible region** of three circular discs
`C₁, C₂, C₃`, defined as the intersection $S_{1,2} \cap S_{2,3} \cap S_{1,3}$ of their three
pairwise slabs. -/
def feasibleRegion (C₁ C₂ C₃ : CircularDisc) : Set Plane :=
  slab C₁ C₂ ∩ slab C₂ C₃ ∩ slab C₁ C₃

theorem mem_feasibleRegion_iff {C₁ C₂ C₃ : CircularDisc} {q : Plane} :
    q ∈ feasibleRegion C₁ C₂ C₃ ↔
      q ∈ slab C₁ C₂ ∧ q ∈ slab C₂ C₃ ∧ q ∈ slab C₁ C₃ := by
  simp [feasibleRegion, and_assoc]

theorem feasibleRegion_comm₁₂ (C₁ C₂ C₃ : CircularDisc) :
    feasibleRegion C₁ C₂ C₃ = feasibleRegion C₂ C₁ C₃ := by
  ext q
  simp only [mem_feasibleRegion_iff, slab_comm C₁ C₂, slab_comm C₂ C₃, slab_comm C₁ C₃]
  tauto

theorem feasibleRegion_comm₂₃ (C₁ C₂ C₃ : CircularDisc) :
    feasibleRegion C₁ C₂ C₃ = feasibleRegion C₁ C₃ C₂ := by
  ext q
  simp only [mem_feasibleRegion_iff, slab_comm C₂ C₃]
  tauto

theorem feasibleRegion_cycle (C₁ C₂ C₃ : CircularDisc) :
    feasibleRegion C₁ C₂ C₃ = feasibleRegion C₂ C₃ C₁ := by
  rw [feasibleRegion_comm₁₂, feasibleRegion_comm₂₃]

/-- Every feasible region is convex. -/
theorem convex_feasibleRegion (C₁ C₂ C₃ : CircularDisc) :
    Convex ℝ (feasibleRegion C₁ C₂ C₃) :=
  ((convex_slab C₁ C₂).inter (convex_slab C₂ C₃)).inter (convex_slab C₁ C₃)

/-- Every feasible region is closed. -/
theorem isClosed_feasibleRegion (C₁ C₂ C₃ : CircularDisc) :
    IsClosed (feasibleRegion C₁ C₂ C₃) :=
  ((isClosed_slab C₁ C₂).inter (isClosed_slab C₂ C₃)).inter (isClosed_slab C₁ C₃)

/-! ### Laguerre Power Distance, Laguerre Voronoi Diagram, and 3D Paraboloid Lift -/

/-- The Laguerre power distance $d_L(p, C) = d(p, c)^2 - r^2$ (`main.tex:168`), defined directly
via `EuclideanGeometry.Sphere.power` from `Mathlib.Geometry.Euclidean.Sphere.Power`. -/
abbrev laguerreDistance (p : Plane) (C : CircularDisc) : ℝ :=
  C.toSphere.power p

theorem laguerreDistance_eq (p : Plane) (C : CircularDisc) :
    laguerreDistance p C = dist p C.center ^ 2 - C.radius ^ 2 := by rfl

/-- The open Laguerre Voronoi (power) cell $V_L(G, C_i)$ (`main.tex:168`): points whose Laguerre
power to `G i` is strictly smaller than to every other disc `G j` (`j ≠ i`). -/
def laguerreVoronoiCell {ι : Type*} (G : ι → CircularDisc) (i : ι) : Set Plane :=
  {p | ∀ j : ι, j ≠ i → laguerreDistance p (G i) < laguerreDistance p (G j)}

/-- The closed Laguerre Voronoi (power) cell of `G i`: points minimizing Laguerre power at `i`. -/
def closedLaguerreVoronoiCell {ι : Type*} (G : ι → CircularDisc) (i : ι) : Set Plane :=
  {p | ∀ j : ι, laguerreDistance p (G i) ≤ laguerreDistance p (G j)}

theorem mem_laguerreVoronoiCell_iff {ι : Type*} {G : ι → CircularDisc} {i : ι} {p : Plane} :
    p ∈ laguerreVoronoiCell G i ↔
      ∀ j : ι, j ≠ i → laguerreDistance p (G i) < laguerreDistance p (G j) := by rfl

theorem mem_closedLaguerreVoronoiCell_iff {ι : Type*} {G : ι → CircularDisc} {i : ι}
    {p : Plane} :
    p ∈ closedLaguerreVoronoiCell G i ↔
      ∀ j : ι, laguerreDistance p (G i) ≤ laguerreDistance p (G j) := by rfl

/-- The closed Voronoi cell of a generator `s i` among `s : ι → Plane` (`main.tex:164`). -/
def voronoiCell {ι : Type*} (s : ι → Plane) (i : ι) : Set Plane :=
  {p | ∀ j : ι, dist p (s i) ≤ dist p (s j)}

theorem mem_voronoiCell_iff {ι : Type*} {s : ι → Plane} {i : ι} {p : Plane} :
    p ∈ voronoiCell s i ↔ ∀ j : ι, dist p (s i) ≤ dist p (s j) := by rfl

/-- When all discs share the same radius, the closed Laguerre Voronoi cell coincides with the
ordinary Euclidean Voronoi cell (`main.tex:168, 283`). -/
theorem closedLaguerreVoronoiCell_eq_voronoiCell_of_const_radius {ι : Type*}
    {G : ι → CircularDisc} {r : ℝ} (hr : ∀ j : ι, (G j).radius = r) (i : ι) :
    closedLaguerreVoronoiCell G i = voronoiCell (fun j ↦ (G j).center) i := by
  ext p
  simp only [mem_closedLaguerreVoronoiCell_iff, mem_voronoiCell_iff, laguerreDistance_eq, hr,
    sub_le_sub_iff_right, sq_le_sq₀ dist_nonneg dist_nonneg]

/-- The 3D paraboloid lifting map $C_i^* = (x_i, y_i, x_i^2 + y_i^2 - r_i^2)$ (`main.tex:170`) used
to construct the Laguerre Delaunay diagram via the lower 3D convex hull. -/
def laguerreLift (C : CircularDisc) : Space3 :=
  mkSpace3 (C.center 0) (C.center 1) (C.center 0 ^ 2 + C.center 1 ^ 2 - C.radius ^ 2)

@[simp]
theorem laguerreLift_apply_zero (C : CircularDisc) : laguerreLift C 0 = C.center 0 := by rfl

@[simp]
theorem laguerreLift_apply_one (C : CircularDisc) : laguerreLift C 1 = C.center 1 := by rfl

@[simp]
theorem laguerreLift_apply_two (C : CircularDisc) :
    laguerreLift C 2 = C.center 0 ^ 2 + C.center 1 ^ 2 - C.radius ^ 2 := by rfl

/-- Exact identity relating the 3D lifted height to the Laguerre power distance:
$z(C^*) - 2\langle p, c\rangle + \|p\|^2 = d_L(p, C)$. -/
theorem laguerreLift_height_eq (p : Plane) (C : CircularDisc) :
    laguerreLift C 2 - 2 * ⟪p, C.center⟫ + ‖p‖ ^ 2 = laguerreDistance p C := by
  rw [laguerreDistance_eq, dist_sq_plane_eq, inner_plane_eq, norm_sq_plane_eq]
  simp only [laguerreLift, mkSpace3_apply_two]
  ring

end

end Papers.arxiv_2503_20440
