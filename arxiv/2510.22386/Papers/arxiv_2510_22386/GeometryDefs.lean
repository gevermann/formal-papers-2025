module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nivasch, "On the complexity of the
   free space of a translating box in R^3", arXiv:2510.22386, https://arxiv.org/abs/2510.22386.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22386.Envelopes
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core 3D Geometry, Polyhedral Obstacles, and Free Space

This module formalizes the 3D Euclidean geometry primitives, polyhedral obstacles, obstacle scenes,
Minkowski-sum free space characterization (`main.tex:111–118`), and affine push-forwards of
obstacle features for Gabriel Nivasch, *"On the complexity of the free space of a translating box
in R^3"* (`arXiv:2510.22386`).

## Main definitions

* `Papers.arxiv_2510_22386.Point3`, `Papers.arxiv_2510_22386.det2`,
  `Papers.arxiv_2510_22386.cross3`, `Papers.arxiv_2510_22386.det3`.
* `Papers.arxiv_2510_22386.ObstacleEdge`, `Papers.arxiv_2510_22386.ObstacleTriangle`,
  `Papers.arxiv_2510_22386.PolyhedralObstacle`, `Papers.arxiv_2510_22386.ObstacleScene`.
* `Papers.arxiv_2510_22386.IsFreePlacement`, `Papers.arxiv_2510_22386.freeSpace`,
  `Papers.arxiv_2510_22386.minkowskiSum`.

## Main results

* `Papers.arxiv_2510_22386.freeSpace_eq_compl_iUnion_minkowski`: Lozano-Pérez & Wesley
  Minkowski-sum characterization of free space (`main.tex:113–117`).
* `Papers.arxiv_2510_22386.disjoint_translate_interior_affineEquiv_iff`: affine invariance of
  collision-free placements (`main.tex:70`).
-/

public section

namespace Papers.arxiv_2510_22386

open Set Finset

/-- Euclidean 3-space `ℝ³` modeled via `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Point3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a point in `Point3` from its `(x, y, z)` coordinates. -/
noncomputable def mkPoint3 (x y z : ℝ) : Point3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
theorem mkPoint3_zero (x y z : ℝ) : mkPoint3 x y z 0 = x := by
  simp [mkPoint3]

@[simp]
theorem mkPoint3_one (x y z : ℝ) : mkPoint3 x y z 1 = y := by
  simp [mkPoint3]

@[simp]
theorem mkPoint3_two (x y z : ℝ) : mkPoint3 x y z 2 = z := by
  simp [mkPoint3]

theorem point3_ext {p q : Point3} (hx : p 0 = q 0) (hy : p 1 = q 1) (hz : p 2 = q 2) :
    p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- Coordinate formula for the Euclidean inner product on `Point3`. -/
theorem inner_point3 (u v : Point3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- Squared Euclidean norm on `Point3`. -/
theorem norm_sq_point3 (u : Point3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_point3]
  ring

/-- 2D determinant (oriented area) of two vectors in `Point2`. -/
@[expose] def det2 (u v : Point2) : ℝ :=
  u 0 * v 1 - u 1 * v 0

theorem det2_eq_coords (u v : Point2) : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- 3D cross product of two vectors in `Point3`. -/
@[expose] noncomputable def cross3 (u v : Point3) : Point3 :=
  mkPoint3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

@[simp] theorem cross3_zero (u v : Point3) : (cross3 u v) 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3]

@[simp] theorem cross3_one (u v : Point3) : (cross3 u v) 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3]

@[simp] theorem cross3_two (u v : Point3) : (cross3 u v) 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3]

/-- 3D scalar triple product (determinant) of three vectors in `Point3`. -/
@[expose] noncomputable def det3 (u v w : Point3) : ℝ :=
  inner ℝ (cross3 u v) w

theorem det3_eq_inner (u v w : Point3) : det3 u v w = inner ℝ (cross3 u v) w := rfl

theorem inner_cross3_left (u v : Point3) : inner ℝ (cross3 u v) u = 0 := by
  simp only [inner_point3, cross3, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
  ring

theorem inner_cross3_right (u v : Point3) : inner ℝ (cross3 u v) v = 0 := by
  simp only [inner_point3, cross3, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
  ring

theorem cross3_anticomm (u v : Point3) : cross3 u v = -cross3 v u := by
  apply point3_ext <;>
    simp only [cross3, PiLp.neg_apply, mkPoint3_zero, mkPoint3_one, mkPoint3_two] <;> ring

theorem det3_eq_coords (u v w : Point3) :
    det3 u v w = (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
      (u 0 * v 1 - u 1 * v 0) * w 2 := by
  simp only [det3, inner_point3, cross3, mkPoint3_zero, mkPoint3_one, mkPoint3_two]

theorem det3_self_cross3 (u v : Point3) : det3 u v (cross3 u v) = ‖cross3 u v‖ ^ 2 := by
  rw [det3, real_inner_self_eq_norm_sq]

/-- Explicit Cramer's rule in `Point3`: when `det3 u v w ≠ 0`, every vector `r : Point3` is a
unique linear combination `α • u + β • v + γ • w`. -/
theorem cramer3_eq {u v w r : Point3} (hdet : det3 u v w ≠ 0) :
    (det3 r v w / det3 u v w) • u +
    (det3 u r w / det3 u v w) • v +
    (det3 u v r / det3 u v w) • w = r := by
  apply point3_ext <;>
  · apply mul_left_cancel₀ hdet
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add]
    have hmul : ∀ a b : ℝ, det3 u v w * (a / det3 u v w * b) = a * b := fun a b => by
      rw [← mul_assoc, mul_div_cancel₀ a hdet]
    rw [hmul, hmul, hmul]
    simp only [det3_eq_coords]
    ring

/-- Uniqueness of coordinates in `Point3` when `det3 u v w ≠ 0`. -/
theorem cramer3_unique {u v w : Point3} (hdet : det3 u v w ≠ 0)
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (h : α₁ • u + β₁ • v + γ₁ • w = α₂ • u + β₂ • v + γ₂ • w) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
  have h0 := congrArg (fun p : Point3 => p 0) h
  have h1 := congrArg (fun p : Point3 => p 1) h
  have h2 := congrArg (fun p : Point3 => p 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
  have hα : (α₁ - α₂) * det3 u v w = 0 := by
    rw [det3_eq_coords]; linear_combination
      (v 1 * w 2 - v 2 * w 1) * h0 + (v 2 * w 0 - v 0 * w 2) * h1 +
      (v 0 * w 1 - v 1 * w 0) * h2
  have hβ : (β₁ - β₂) * det3 u v w = 0 := by
    rw [det3_eq_coords]; linear_combination
      (w 1 * u 2 - w 2 * u 1) * h0 + (w 2 * u 0 - w 0 * u 2) * h1 +
      (w 0 * u 1 - w 1 * u 0) * h2
  have hγ : (γ₁ - γ₂) * det3 u v w = 0 := by
    rw [det3_eq_coords]; linear_combination
      (u 1 * v 2 - u 2 * v 1) * h0 + (u 2 * v 0 - u 0 * v 2) * h1 +
      (u 0 * v 1 - u 1 * v 0) * h2
  refine ⟨?_, ?_, ?_⟩
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hα).resolve_right hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hβ).resolve_right hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hγ).resolve_right hdet)

/-- Two nonzero vectors in `Point3` are parallel iff their cross product vanishes. -/
@[expose] def AreParallel3 (u v : Point3) : Prop :=
  cross3 u v = 0

theorem areParallel3_iff (u v : Point3) : AreParallel3 u v ↔ cross3 u v = 0 := Iff.rfl

/-- A non-degenerate closed line segment (edge) of an obstacle in `Point3`. -/
@[ext]
structure ObstacleEdge where
  /-- First endpoint of the edge. -/
  a : Point3
  /-- Second endpoint of the edge. -/
  b : Point3
  /-- Non-degeneracy: endpoints are distinct. -/
  hne : a ≠ b

namespace ObstacleEdge

/-- Direction vector `b - a` of the obstacle edge. -/
@[expose] def dir (e : ObstacleEdge) : Point3 := e.b - e.a

theorem dir_eq_sub (e : ObstacleEdge) : e.dir = e.b - e.a := rfl

/-- Closed segment point set `[a, b]` in `Point3`. -/
@[expose] def toSet (e : ObstacleEdge) : Set Point3 := segment ℝ e.a e.b

theorem toSet_eq_segment (e : ObstacleEdge) : e.toSet = segment ℝ e.a e.b := rfl

/-- Open segment point set `(a, b)` in `Point3`. -/
@[expose] def openSet (e : ObstacleEdge) : Set Point3 := openSegment ℝ e.a e.b

theorem openSet_eq_openSegment (e : ObstacleEdge) : e.openSet = openSegment ℝ e.a e.b := rfl

theorem openSet_subset_toSet (e : ObstacleEdge) : e.openSet ⊆ e.toSet :=
  openSegment_subset_segment ℝ e.a e.b

theorem dir_ne_zero (e : ObstacleEdge) : e.dir ≠ 0 :=
  sub_ne_zero.mpr e.hne.symm

end ObstacleEdge

/-- A non-degenerate triangular face of a polyhedral obstacle in `Point3`. -/
@[ext]
structure ObstacleTriangle where
  /-- First vertex. -/
  a : Point3
  /-- Second vertex. -/
  b : Point3
  /-- Third vertex. -/
  c : Point3
  /-- Non-collinearity: `(b - a) × (c - a) ≠ 0`. -/
  hnoncol : cross3 (b - a) (c - a) ≠ 0

namespace ObstacleTriangle

/-- Normal vector `(b - a) × (c - a)` of the triangular face. -/
@[expose] noncomputable def normal (T : ObstacleTriangle) : Point3 :=
  cross3 (T.b - T.a) (T.c - T.a)

theorem normal_eq_cross3 (T : ObstacleTriangle) :
    T.normal = cross3 (T.b - T.a) (T.c - T.a) := rfl

theorem normal_ne_zero (T : ObstacleTriangle) : T.normal ≠ 0 := T.hnoncol

/-- Supporting affine plane `{p | ⟪T.normal, p - T.a⟫ = 0}`. -/
@[expose] def plane (T : ObstacleTriangle) : Set Point3 :=
  {p | inner ℝ T.normal (p - T.a) = 0}

theorem mem_plane_iff (T : ObstacleTriangle) {p : Point3} :
    p ∈ T.plane ↔ inner ℝ T.normal (p - T.a) = 0 := Iff.rfl

/-- Closed triangle `convexHull ℝ {a, b, c}` in `Point3`. -/
@[expose] def toSet (T : ObstacleTriangle) : Set Point3 :=
  convexHull ℝ ({T.a, T.b, T.c} : Set Point3)

/-- Relative interior of the triangle (strictly positive barycentric coordinates). -/
@[expose] def relint (T : ObstacleTriangle) : Set Point3 :=
  {p | ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
    p = u • T.a + v • T.b + w • T.c}

theorem mem_relint_iff (T : ObstacleTriangle) {p : Point3} :
    p ∈ T.relint ↔
      ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
        p = u • T.a + v • T.b + w • T.c := Iff.rfl

theorem mem_toSet_iff_barycentric (T : ObstacleTriangle) {p : Point3} :
    p ∈ T.toSet ↔ ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      p = u • T.a + v • T.b + w • T.c := by
  constructor
  · intro hp
    let S : Set Point3 :=
      {q | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
        q = u • T.a + v • T.b + w • T.c}
    have hcvxS : Convex ℝ S := by
      rintro _ ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hs₁, rfl⟩ _ ⟨u₂, v₂, w₂, hu₂, hv₂, hw₂, hs₂, rfl⟩
        a b ha hb hab
      refine ⟨a * u₁ + b * u₂, a * v₁ + b * v₂, a * w₁ + b * w₂, by nlinarith, by nlinarith,
        by nlinarith, by linear_combination a * hs₁ + b * hs₂ + hab, ?_⟩
      module
    have hsubS : ({T.a, T.b, T.c} : Set Point3) ⊆ S := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by module⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by module⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by module⟩
    exact convexHull_min hsubS hcvxS hp
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    have hcvx : Convex ℝ T.toSet := convex_convexHull ℝ _
    have ha : T.a ∈ T.toSet := subset_convexHull ℝ _ (by simp)
    have hb : T.b ∈ T.toSet := subset_convexHull ℝ _ (by simp)
    have hc : T.c ∈ T.toSet := subset_convexHull ℝ _ (by simp)
    by_cases hvw : v + w = 0
    · have hv0 : v = 0 := by linarith
      have hw0 : w = 0 := by linarith
      have hu1 : u = 1 := by linarith
      simpa [hv0, hw0, hu1] using ha
    · have hpos : 0 < v + w := lt_of_le_of_ne (by linarith) (Ne.symm hvw)
      have hbc : (v / (v + w)) • T.b + (w / (v + w)) • T.c ∈ T.toSet :=
        hcvx hb hc (div_nonneg hv hpos.le) (div_nonneg hw hpos.le) (by field_simp [hpos.ne'])
      have hcomb := hcvx ha hbc hu hpos.le (by linarith)
      convert hcomb using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne',
        add_assoc]

theorem relint_subset_toSet (T : ObstacleTriangle) : T.relint ⊆ T.toSet := by
  rintro p ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  exact T.mem_toSet_iff_barycentric.mpr ⟨u, v, w, hu.le, hv.le, hw.le, hsum, rfl⟩

theorem toSet_subset_plane (T : ObstacleTriangle) : T.toSet ⊆ T.plane := by
  intro p hp
  rcases T.mem_toSet_iff_barycentric.mp hp with ⟨u, v, w, _, _, _, hsum, rfl⟩
  have hsub : u • T.a + v • T.b + w • T.c - T.a = v • (T.b - T.a) + w • (T.c - T.a) := by
    have hu : u = 1 - v - w := by linarith
    subst hu
    module
  rw [plane, mem_ofPred_eq, hsub, inner_add_right, inner_smul_right, inner_smul_right,
    normal, inner_cross3_left, inner_cross3_right, mul_zero, mul_zero, add_zero]

/-- The relative interior of `T` is open inside `T.plane`. -/
theorem relint_open_in_plane (T : ObstacleTriangle) {p : Point3} (hp : p ∈ T.relint) :
    ∃ ε > 0, ∀ q ∈ T.plane, ‖q - p‖ < ε → q ∈ T.relint := by
  rcases hp with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  set e₁ := T.b - T.a
  set e₂ := T.c - T.a
  set n := T.normal
  have hnorm_pos : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr T.normal_ne_zero)
  have hdet_eq : det3 e₁ e₂ n = ‖n‖ ^ 2 := by
    change det3 e₁ e₂ (cross3 e₁ e₂) = ‖cross3 e₁ e₂‖ ^ 2
    exact det3_self_cross3 e₁ e₂
  have hdet : det3 e₁ e₂ n ≠ 0 := by
    rw [hdet_eq]
    exact hnorm_pos.ne'
  -- Bound the linear functionals `r ↦ det3 r e₂ n / ‖n‖²` and `r ↦ det3 e₁ r n / ‖n‖²`.
  let M : ℝ := (‖cross3 e₂ n‖ + ‖cross3 n e₁‖ + 1) / ‖n‖ ^ 2
  have hMpos : 0 < M := by positivity
  let m : ℝ := min u (min v w)
  have hmpos : 0 < m := lt_min hu (lt_min hv hw)
  refine ⟨m / (2 * M), by positivity, fun q hq hdist => ?_⟩
  set δ := q - (u • T.a + v • T.b + w • T.c)
  have hδplane : inner ℝ n δ = 0 := by
    have hp_plane : inner ℝ n (u • T.a + v • T.b + w • T.c - T.a) = 0 :=
      T.toSet_subset_plane (T.relint_subset_toSet ⟨u, v, w, hu, hv, hw, hsum, rfl⟩)
    have hq_plane : inner ℝ n (q - T.a) = 0 := hq
    have : δ = (q - T.a) - (u • T.a + v • T.b + w • T.c - T.a) := by simp only [δ]; abel
    rw [this, inner_sub_right, hq_plane, hp_plane, sub_self]
  let dv : ℝ := det3 δ e₂ n / det3 e₁ e₂ n
  let dw : ℝ := det3 e₁ δ n / det3 e₁ e₂ n
  have hdn : det3 e₁ e₂ δ = 0 := by
    rw [det3]
    exact hδplane
  have hδeq : dv • e₁ + dw • e₂ = δ := by
    have hc := cramer3_eq (r := δ) hdet
    simp only [hdn, zero_div, zero_smul, add_zero] at hc
    exact hc
  have hdv_abs : |dv| ≤ ‖cross3 e₂ n‖ * ‖δ‖ / ‖n‖ ^ 2 := by
    have hcyc : det3 δ e₂ n = inner ℝ (cross3 e₂ n) δ := by
      simp only [det3_eq_coords, inner_point3, cross3, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
      ring
    rw [show dv = inner ℝ (cross3 e₂ n) δ / ‖n‖ ^ 2 by dsimp only [dv]; rw [hcyc, hdet_eq],
      abs_div, abs_of_pos hnorm_pos]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hnorm_pos.le
  have hdw_abs : |dw| ≤ ‖cross3 n e₁‖ * ‖δ‖ / ‖n‖ ^ 2 := by
    have hcyc : det3 e₁ δ n = inner ℝ (cross3 n e₁) δ := by
      simp only [det3_eq_coords, inner_point3, cross3, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
      ring
    rw [show dw = inner ℝ (cross3 n e₁) δ / ‖n‖ ^ 2 by dsimp only [dw]; rw [hcyc, hdet_eq],
      abs_div, abs_of_pos hnorm_pos]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hnorm_pos.le
  have hsum_abs : |dv| + |dw| < m / 2 := by
    have hle1 : |dv| + |dw| ≤ M * ‖δ‖ := by
      have : 0 ≤ ‖δ‖ := norm_nonneg δ
      calc |dv| + |dw|
          ≤ ‖cross3 e₂ n‖ * ‖δ‖ / ‖n‖ ^ 2 + ‖cross3 n e₁‖ * ‖δ‖ / ‖n‖ ^ 2 :=
            add_le_add hdv_abs hdw_abs
        _ = (‖cross3 e₂ n‖ + ‖cross3 n e₁‖) / ‖n‖ ^ 2 * ‖δ‖ := by ring
        _ ≤ M * ‖δ‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg δ)
            exact div_le_div_of_nonneg_right (by linarith) hnorm_pos.le
    have hlt2 : M * ‖δ‖ < m / 2 := by
      have h1 : M * ‖δ‖ < M * (m / (2 * M)) := mul_lt_mul_of_pos_left hdist hMpos
      have h2 : M * (m / (2 * M)) = m / 2 := by field_simp [hMpos.ne']
      linarith
    linarith
  have hm_u : m ≤ u := min_le_left _ _
  have hm_v : m ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hm_w : m ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  have hdv_b : -m / 2 < dv ∧ dv < m / 2 := by
    have : |dv| < m / 2 := by linarith [abs_nonneg dw]
    exact ⟨by linarith [(abs_lt.mp this).1], (abs_lt.mp this).2⟩
  have hdw_b : -m / 2 < dw ∧ dw < m / 2 := by
    have : |dw| < m / 2 := by linarith [abs_nonneg dv]
    exact ⟨by linarith [(abs_lt.mp this).1], (abs_lt.mp this).2⟩
  refine ⟨u - dv - dw, v + dv, w + dw, ?_, ?_, ?_, by linarith, ?_⟩
  · have : dv + dw < m / 2 := by linarith [le_abs_self dv, le_abs_self dw]
    linarith
  · linarith
  · linarith
  · have hq_eq : q = (u • T.a + v • T.b + w • T.c) + (dv • e₁ + dw • e₂) := by
      rw [hδeq]; simp only [δ]; abel
    rw [hq_eq]
    simp only [e₁, e₂]
    module

end ObstacleTriangle

/-- A compact solid polyhedral obstacle in `ℝ³` with triangulated boundary. -/
structure PolyhedralObstacle where
  /-- The closed solid obstacle body `C ⊂ ℝ³`. -/
  body : Set Point3
  /-- Compactness of `C`. -/
  isCompact : IsCompact body
  /-- Regular closedness: `C` is the closure of its interior (no dangling lower-dim fins). -/
  isRegularClosed : closure (interior body) = body
  /-- Finite set of vertices of `C`. -/
  vertices : Finset Point3
  /-- Finite set of edges of `C`. -/
  edges : Finset ObstacleEdge
  /-- Finite set of triangular faces of `C`. -/
  faces : Finset ObstacleTriangle
  /-- Every vertex lies on the boundary `∂C`. -/
  vertices_subset : ∀ v ∈ vertices, v ∈ frontier body
  /-- Every edge lies on the boundary `∂C`. -/
  edges_subset : ∀ e ∈ edges, e.toSet ⊆ frontier body
  /-- Every triangular face lies on the boundary `∂C`. -/
  faces_subset : ∀ T ∈ faces, T.toSet ⊆ frontier body
  /-- The boundary `∂C` is covered by the triangular faces. -/
  frontier_eq_biUnion_faces : frontier body = ⋃ T ∈ faces, T.toSet
  /-- Distinct triangular faces have disjoint relative interiors. -/
  faces_relint_disjoint : ∀ T₁ ∈ faces, ∀ T₂ ∈ faces, T₁ ≠ T₂ → Disjoint T₁.relint T₂.relint
  /-- Distinct edges have disjoint open interiors. -/
  edges_openSet_disjoint : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → Disjoint e₁.openSet e₂.openSet
  /-- Endpoints of edges belong to `vertices`. -/
  edge_verts_mem : ∀ e ∈ edges, e.a ∈ vertices ∧ e.b ∈ vertices
  /-- Vertices of faces belong to `vertices`. -/
  face_verts_mem : ∀ T ∈ faces, T.a ∈ vertices ∧ T.b ∈ vertices ∧ T.c ∈ vertices
  /-- Every interior point of a boundary face `T` bounds `interior body` on one side of `T`. -/
  face_inward_halfBall : ∀ T ∈ faces, ∀ q ∈ T.relint,
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ ε > 0,
      ∀ x : Point3, ‖x - q‖ < ε → 0 < s * inner ℝ T.normal (x - q) → x ∈ interior body
  /-- Every interior point of a boundary edge `e` bounds an open inward wedge of `interior body`. -/
  edge_inward_wedge : ∀ e ∈ edges, ∀ q ∈ e.openSet,
    ∃ (w : Point3) (ε : ℝ), 0 < ε ∧
      ∀ s t : ℝ, |s| < ε → 0 < t → t < ε → q + s • e.dir + t • w ∈ interior body
  /-- The boundary of each triangular face is covered by the obstacle's edges. -/
  face_edges_mem : ∀ T ∈ faces, T.toSet \ T.relint ⊆ ⋃ e ∈ edges, e.toSet
  /-- Local translation invariance of `interior body` parallel to a face near `T.relint`. -/
  face_local_shift : ∀ T ∈ faces, ∀ q ∈ T.relint,
    ∃ r > 0, ∀ x u : Point3, ‖x - q‖ < r → inner ℝ T.normal u = 0 → ‖u‖ < r →
      x ∈ interior body → x + u ∈ interior body
  /-- Local translation invariance of `interior body` along an edge near `e.openSet`. -/
  edge_local_shift : ∀ e ∈ edges, ∀ q ∈ e.openSet,
    ∃ r > 0, ∀ x : Point3, ∀ s : ℝ, ‖x - q‖ < r → |s| < r →
      x ∈ interior body → x + s • e.dir ∈ interior body

/-- A finite scene `𝒞 = {C₁, ..., C_k}` of pairwise-disjoint polyhedral obstacles in `ℝ³`. -/
structure ObstacleScene where
  /-- Number of obstacles in the scene. -/
  numObstacles : ℕ
  /-- The pairwise-disjoint polyhedral obstacles. -/
  obstacles : Fin numObstacles → PolyhedralObstacle
  /-- Pairwise disjointness of distinct obstacles. -/
  pairwiseDisjoint : ∀ i j, i ≠ j → Disjoint (obstacles i).body (obstacles j).body

namespace ObstacleScene

/-- All obstacle vertices across the scene. -/
@[expose] def allVertices (scene : ObstacleScene) : Set Point3 :=
  ⋃ i, ((scene.obstacles i).vertices : Set Point3)

theorem mem_allVertices_iff (scene : ObstacleScene) {q : Point3} :
    q ∈ scene.allVertices ↔ ∃ i, q ∈ (scene.obstacles i).vertices := by
  simp [allVertices]

/-- All obstacle edges across the scene. -/
@[expose] def allEdges (scene : ObstacleScene) : Set ObstacleEdge :=
  ⋃ i, ((scene.obstacles i).edges : Set ObstacleEdge)

theorem mem_allEdges_iff (scene : ObstacleScene) {e : ObstacleEdge} :
    e ∈ scene.allEdges ↔ ∃ i, e ∈ (scene.obstacles i).edges := by
  simp [allEdges]

/-- All triangular obstacle faces across the scene. -/
@[expose] def allFaces (scene : ObstacleScene) : Set ObstacleTriangle :=
  ⋃ i, ((scene.obstacles i).faces : Set ObstacleTriangle)

theorem mem_allFaces_iff (scene : ObstacleScene) {T : ObstacleTriangle} :
    T ∈ scene.allFaces ↔ ∃ i, T ∈ (scene.obstacles i).faces := by
  simp [allFaces]

theorem finite_allVertices (scene : ObstacleScene) : scene.allVertices.Finite :=
  Set.finite_iUnion fun i => (scene.obstacles i).vertices.finite_toSet

theorem finite_allEdges (scene : ObstacleScene) : scene.allEdges.Finite :=
  Set.finite_iUnion fun i => (scene.obstacles i).edges.finite_toSet

theorem finite_allFaces (scene : ObstacleScene) : scene.allFaces.Finite :=
  Set.finite_iUnion fun i => (scene.obstacles i).faces.finite_toSet

/-- Total number of obstacle vertices `n`. -/
@[expose] noncomputable def vertexCount (scene : ObstacleScene) : ℕ :=
  scene.allVertices.ncard

theorem vertexCount_eq_ncard (scene : ObstacleScene) :
    scene.vertexCount = scene.allVertices.ncard := rfl

/-- Total number of obstacle edges. -/
@[expose] noncomputable def edgeCount (scene : ObstacleScene) : ℕ :=
  scene.allEdges.ncard

theorem edgeCount_eq_ncard (scene : ObstacleScene) :
    scene.edgeCount = scene.allEdges.ncard := rfl

/-- Total number of triangular obstacle faces. -/
@[expose] noncomputable def faceCount (scene : ObstacleScene) : ℕ :=
  scene.allFaces.ncard

theorem faceCount_eq_ncard (scene : ObstacleScene) :
    scene.faceCount = scene.allFaces.ncard := rfl

/-- Standing linear-complexity hypothesis from `main.tex:53`: the numbers of obstacle edges and
triangular faces are `O(n)` in the total number of obstacle vertices `n` (e.g., `cE = 3, cF = 2`
by Euler's formula for genus-0 / convex polyhedral obstacles). -/
@[expose] def HasLinearFeatureComplexity (scene : ObstacleScene) (cE cF : ℕ) : Prop :=
  scene.edgeCount ≤ cE * scene.vertexCount ∧ scene.faceCount ≤ cF * scene.vertexCount

theorem hasLinearFeatureComplexity_iff (scene : ObstacleScene) (cE cF : ℕ) :
    scene.HasLinearFeatureComplexity cE cF ↔
      scene.edgeCount ≤ cE * scene.vertexCount ∧ scene.faceCount ≤ cF * scene.vertexCount :=
  Iff.rfl

/-- Distinct obstacle faces across the entire scene have disjoint relative interiors. -/
theorem allFaces_relint_disjoint (scene : ObstacleScene) {T₁ T₂ : ObstacleTriangle}
    (h₁ : T₁ ∈ scene.allFaces) (h₂ : T₂ ∈ scene.allFaces) (hne : T₁ ≠ T₂) :
    Disjoint T₁.relint T₂.relint := by
  rcases Set.mem_iUnion.mp h₁ with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp h₂ with ⟨j, hj⟩
  by_cases hij : i = j
  · subst hij
    exact (scene.obstacles i).faces_relint_disjoint T₁ hi T₂ hj hne
  · have hsub₁ : T₁.relint ⊆ (scene.obstacles i).body :=
      T₁.relint_subset_toSet.trans (((scene.obstacles i).faces_subset T₁ hi).trans
        (scene.obstacles i).isCompact.isClosed.frontier_subset)
    have hsub₂ : T₂.relint ⊆ (scene.obstacles j).body :=
      T₂.relint_subset_toSet.trans (((scene.obstacles j).faces_subset T₂ hj).trans
        (scene.obstacles j).isCompact.isClosed.frontier_subset)
    exact (scene.pairwiseDisjoint i j hij).mono hsub₁ hsub₂

/-- Distinct obstacle edges across the entire scene have disjoint open interiors. -/
theorem allEdges_openSet_disjoint (scene : ObstacleScene) {e₁ e₂ : ObstacleEdge}
    (h₁ : e₁ ∈ scene.allEdges) (h₂ : e₂ ∈ scene.allEdges) (hne : e₁ ≠ e₂) :
    Disjoint e₁.openSet e₂.openSet := by
  rcases Set.mem_iUnion.mp h₁ with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp h₂ with ⟨j, hj⟩
  by_cases hij : i = j
  · subst hij
    exact (scene.obstacles i).edges_openSet_disjoint e₁ hi e₂ hj hne
  · have hsub₁ : e₁.openSet ⊆ (scene.obstacles i).body :=
      e₁.openSet_subset_toSet.trans (((scene.obstacles i).edges_subset e₁ hi).trans
        (scene.obstacles i).isCompact.isClosed.frontier_subset)
    have hsub₂ : e₂.openSet ⊆ (scene.obstacles j).body :=
      e₂.openSet_subset_toSet.trans (((scene.obstacles j).edges_subset e₂ hj).trans
        (scene.obstacles j).isCompact.isClosed.frontier_subset)
    exact (scene.pairwiseDisjoint i j hij).mono hsub₁ hsub₂

/-- Any open 3D subset of `B + v` intersecting an obstacle body contradicts freeness. -/
theorem mem_obstacle_body_of_face {scene : ObstacleScene} {T : ObstacleTriangle}
    (hT : T ∈ scene.allFaces) :
    ∃ i, T.toSet ⊆ (scene.obstacles i).body ∧ T ∈ (scene.obstacles i).faces := by
  rcases Set.mem_iUnion.mp hT with ⟨i, hi⟩
  exact ⟨i, ((scene.obstacles i).faces_subset T hi).trans
    (scene.obstacles i).isCompact.isClosed.frontier_subset, hi⟩

theorem mem_obstacle_body_of_edge {scene : ObstacleScene} {e : ObstacleEdge}
    (he : e ∈ scene.allEdges) :
    ∃ i, e.toSet ⊆ (scene.obstacles i).body ∧ e ∈ (scene.obstacles i).edges := by
  rcases Set.mem_iUnion.mp he with ⟨i, hi⟩
  exact ⟨i, ((scene.obstacles i).edges_subset e hi).trans
    (scene.obstacles i).isCompact.isClosed.frontier_subset, hi⟩

end ObstacleScene

section FreeSpace

/-- Minkowski sum `X ⊕ Y = {x + y | x ∈ X, y ∈ Y}` in `Point3`. -/
@[expose] def minkowskiSum (X Y : Set Point3) : Set Point3 :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, z = x + y}

/-- A placement `v ∈ ℝ³` is **free** (legal) for robot `B` amidst `scene` if `B + v` is disjoint
from the interior of every obstacle in `scene` (`main.tex:111`). -/
@[expose] def IsFreePlacement (B : Set Point3) (scene : ObstacleScene) (v : Point3) : Prop :=
  ∀ i : Fin scene.numObstacles, Disjoint ((· + v) '' B) (interior (scene.obstacles i).body)

theorem isFreePlacement_iff (B : Set Point3) (scene : ObstacleScene) (v : Point3) :
    IsFreePlacement B scene v ↔
      ∀ i : Fin scene.numObstacles, Disjoint ((· + v) '' B) (interior (scene.obstacles i).body) :=
  Iff.rfl

/-- The **free space** `ℱ ⊂ ℝ³` of a translating robot `B` amidst `scene` (`main.tex:111`). -/
@[expose] def freeSpace (B : Set Point3) (scene : ObstacleScene) : Set Point3 :=
  {v | IsFreePlacement B scene v}

theorem mem_freeSpace_iff (B : Set Point3) (scene : ObstacleScene) {v : Point3} :
    v ∈ freeSpace B scene ↔ IsFreePlacement B scene v := Iff.rfl

/-- **Lozano-Pérez & Wesley (1979) Minkowski-sum characterization** (`main.tex:113–117`):
`ℱ = ℝ³ \ ⋃_{C ∈ 𝒞} (int(C) ⊕ (-B))`. -/
theorem freeSpace_eq_compl_iUnion_minkowski (B : Set Point3) (scene : ObstacleScene) :
    freeSpace B scene =
      (⋃ i : Fin scene.numObstacles,
        minkowskiSum (interior (scene.obstacles i).body) (Neg.neg '' B))ᶜ := by
  ext v
  simp only [freeSpace, IsFreePlacement, mem_ofPred_eq, mem_compl_iff, mem_iUnion,
    minkowskiSum, mem_image, Set.disjoint_left]
  constructor
  · rintro h ⟨i, x, hx, y, ⟨b, hb, rfl⟩, hv⟩
    have hbv : b + v = x := by rw [hv]; abel
    exact h i ⟨b, hb, hbv⟩ hx
  · rintro h i z ⟨b, hb, hbz⟩ hz
    exact h ⟨i, z, hz, -b, ⟨b, hb, rfl⟩, by rw [← hbz]; abel⟩

/-- Monotonicity of free placements with respect to robot subsets (used in Corollary 8):
if `B' ⊆ B`, every free placement of `B` is also a free placement of `B'`. -/
theorem IsFreePlacement.mono {B' B : Set Point3} {scene : ObstacleScene} {v : Point3}
    (hsub : B' ⊆ B) (hfree : IsFreePlacement B scene v) : IsFreePlacement B' scene v :=
  fun i => (hfree i).mono_left (Set.image_mono hsub)

/-- If a point `q` of an obstacle `C` lies in an open 3D subset `U ⊆ B + v`, then `v` is not a
free placement (since `C = closure (interior C)`). -/
theorem not_isFreePlacement_of_mem_open_inter_body {B : Set Point3} {scene : ObstacleScene}
    {v : Point3} {i : Fin scene.numObstacles} {U : Set Point3} {q : Point3}
    (hUopen : IsOpen U) (hUsub : U ⊆ (· + v) '' B) (hqU : q ∈ U)
    (hqC : q ∈ (scene.obstacles i).body) : ¬ IsFreePlacement B scene v := by
  intro hfree
  rw [← (scene.obstacles i).isRegularClosed] at hqC
  rcases mem_closure_iff.mp hqC U hUopen hqU with ⟨x, hxU, hxint⟩
  exact Set.disjoint_left.mp (hfree i) (hUsub hxU) hxint

/-- If a segment `[p₁, p₂] ⊆ B + v` crosses an obstacle face `T` transversely at `q ∈ T.relint`,
then `v` is not a free placement. -/
theorem not_isFreePlacement_of_segment_crosses_face {B : Set Point3} {scene : ObstacleScene}
    {v : Point3} {i : Fin scene.numObstacles} {T : ObstacleTriangle}
    (hT : T ∈ (scene.obstacles i).faces) {p₁ p₂ q : Point3}
    (hseg : segment ℝ p₁ p₂ ⊆ (· + v) '' B) (hq : q ∈ T.relint)
    (hqseg : q ∈ openSegment ℝ p₁ p₂)
    (hcross : inner ℝ T.normal (p₂ - p₁) ≠ 0) : ¬ IsFreePlacement B scene v := by
  intro hfree
  rcases (scene.obstacles i).face_inward_halfBall T hT q hq with ⟨s, hs, ε, hε, hball⟩
  rw [openSegment_eq_image] at hqseg
  rcases hqseg with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
  have hqeq : q = p₁ + θ • (p₂ - p₁) := by
    rw [← hθeq]; module
  have hnorm_pos : 0 < ‖p₂ - p₁‖ := by
    apply norm_pos_iff.mpr
    intro h0
    rw [h0, inner_zero_right] at hcross
    exact hcross rfl
  -- Choose `δ` tiny with the sign of `s * inner ℝ T.normal (p₂ - p₁)`.
  let c : ℝ := s * inner ℝ T.normal (p₂ - p₁)
  have hcne : c ≠ 0 := by
    rcases hs with rfl | rfl <;> simp [c, hcross]
  let σ : ℝ := if 0 < c then 1 else -1
  have hσc : 0 < σ * c := by
    dsimp only [σ]
    split_ifs with h
    · linarith
    · have : c < 0 := lt_of_le_of_ne (not_lt.mp h) hcne
      linarith
  let t : ℝ := min (min θ (1 - θ) / 2) (ε / (2 * ‖p₂ - p₁‖))
  have htpos : 0 < t := by
    apply lt_min
    · have : 0 < min θ (1 - θ) := lt_min hθ0 (by linarith)
      linarith
    · positivity
  let x : Point3 := q + (σ * t) • (p₂ - p₁)
  have hx_seg : x ∈ segment ℝ p₁ p₂ := by
    rw [segment_eq_image']
    refine ⟨θ + σ * t, ⟨?_, ?_⟩, ?_⟩
    · have ht1 : t ≤ θ / 2 := (min_le_left _ _).trans (by linarith [min_le_left θ (1 - θ)])
      dsimp only [σ]; split_ifs <;> linarith
    · have ht2 : t ≤ (1 - θ) / 2 := (min_le_left _ _).trans (by linarith [min_le_right θ (1 - θ)])
      dsimp only [σ]; split_ifs <;> linarith
    · simp only [x, hqeq]; module
  have hx_norm : ‖x - q‖ < ε := by
    have hsub : x - q = (σ * t) • (p₂ - p₁) := by simp [x]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul]
    have hσ1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
    rw [hσ1, one_mul, abs_of_pos htpos]
    have ht3 : t ≤ ε / (2 * ‖p₂ - p₁‖) := min_le_right _ _
    have hmul : t * ‖p₂ - p₁‖ ≤ ε / (2 * ‖p₂ - p₁‖) * ‖p₂ - p₁‖ :=
      mul_le_mul_of_nonneg_right ht3 hnorm_pos.le
    have hsimp : ε / (2 * ‖p₂ - p₁‖) * ‖p₂ - p₁‖ = ε / 2 := by field_simp [hnorm_pos.ne']
    linarith
  have hx_side : 0 < s * inner ℝ T.normal (x - q) := by
    have hsub : x - q = (σ * t) • (p₂ - p₁) := by simp [x]
    rw [hsub, inner_smul_right]
    have : s * (σ * t * inner ℝ T.normal (p₂ - p₁)) = t * (σ * c) := by dsimp only [c]; ring
    rw [this]
    exact mul_pos htpos hσc
  exact Set.disjoint_left.mp (hfree i) (hseg hx_seg) (hball x hx_norm hx_side)

end FreeSpace

section AffineInvariance

/-- Difference formula for an affine equivalence on `Point3`. -/
theorem affineEquiv_sub (φ : Point3 ≃ᵃ[ℝ] Point3) (x y : Point3) :
    φ x - φ y = φ.linear (x - y) := by
  have h := φ.map_vadd y (x - y)
  simp only [vadd_eq_add, sub_add_cancel] at h
  rw [h]; abel

/-- Every affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3` is a homeomorphism of `Point3`. -/
noncomputable def affineEquivHomeomorph (φ : Point3 ≃ᵃ[ℝ] Point3) : Point3 ≃ₜ Point3 where
  toEquiv := φ.toEquiv
  continuous_toFun := by
    have hlin : Continuous φ.linear :=
      LinearMap.continuous_of_finiteDimensional φ.linear.toLinearMap
    have heq : (φ : Point3 → Point3) = fun x => φ.linear x + φ 0 := funext fun x => by
      have := φ.map_vadd 0 x
      simpa [vadd_eq_add] using this
    change Continuous (φ : Point3 → Point3)
    rw [heq]
    exact hlin.add continuous_const
  continuous_invFun := by
    have hlin : Continuous φ.symm.linear :=
      LinearMap.continuous_of_finiteDimensional φ.symm.linear.toLinearMap
    have heq : (φ.symm : Point3 → Point3) = fun x => φ.symm.linear x + φ.symm 0 :=
      funext fun x => by
        have := φ.symm.map_vadd 0 x
        simpa [vadd_eq_add] using this
    change Continuous (φ.symm : Point3 → Point3)
    rw [heq]
    exact hlin.add continuous_const

@[simp]
theorem affineEquivHomeomorph_apply (φ : Point3 ≃ᵃ[ℝ] Point3) (x : Point3) :
    affineEquivHomeomorph φ x = φ x := by
  simp [affineEquivHomeomorph]

@[simp]
theorem affineEquivHomeomorph_symm_apply (φ : Point3 ≃ᵃ[ℝ] Point3) (x : Point3) :
    (affineEquivHomeomorph φ).symm x = φ.symm x := by
  simp [affineEquivHomeomorph]

/-- Translate-equivariance of an affine equivalence: `φ '' (B + v) = (φ '' B) + φ.linear v`. -/
theorem image_affineEquiv_translate (φ : Point3 ≃ᵃ[ℝ] Point3) (B : Set Point3) (v : Point3) :
    φ '' ((· + v) '' B) = (· + φ.linear v) '' (φ '' B) := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨φ b, ⟨b, hb, rfl⟩, ?_⟩
    have := φ.map_vadd b v
    simpa [vadd_eq_add, add_comm] using this.symm
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨b + v, ⟨b, hb, rfl⟩, ?_⟩
    have := φ.map_vadd b v
    simpa [vadd_eq_add, add_comm] using this

/-- Push an `ObstacleEdge` forward by an affine equivalence. -/
noncomputable def ObstacleEdge.mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (e : ObstacleEdge) :
    ObstacleEdge where
  a := φ e.a
  b := φ e.b
  hne := fun h => e.hne (φ.injective h)

@[simp]
theorem ObstacleEdge.mapAffine_a (φ : Point3 ≃ᵃ[ℝ] Point3) (e : ObstacleEdge) :
    (e.mapAffine φ).a = φ e.a := by
  simp [ObstacleEdge.mapAffine]

@[simp]
theorem ObstacleEdge.mapAffine_b (φ : Point3 ≃ᵃ[ℝ] Point3) (e : ObstacleEdge) :
    (e.mapAffine φ).b = φ e.b := by
  simp [ObstacleEdge.mapAffine]

/-- Helper: an invertible linear map preserves non-collinearity of two vectors in `Point3`. -/
private lemma cross3_linearEquiv_ne_zero (L : Point3 ≃ₗ[ℝ] Point3) {u v : Point3}
    (h : cross3 u v ≠ 0) : cross3 (L u) (L v) ≠ 0 := by
  intro h0
  -- If `cross3 (L u) (L v) = 0`, then `L u` and `L v` are linearly dependent, hence so are `u, v`.
  have hdep : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α • L u + β • L v = 0 := by
    by_cases hLu : L u = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hLu]⟩
    · have hc : ∃ i : Fin 3, L u i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hLu (point3_ext (hall 0) (hall 1) (hall 2))
      rcases hc with ⟨i, hi⟩
      refine ⟨L v i, -(L u i), Or.inr (neg_ne_zero.mpr hi), ?_⟩
      have h0x := congrArg (fun p : Point3 => p 0) h0
      have h0y := congrArg (fun p : Point3 => p 1) h0
      have h0z := congrArg (fun p : Point3 => p 2) h0
      simp only [cross3, mkPoint3_zero, mkPoint3_one, mkPoint3_two, PiLp.zero_apply] at h0x h0y h0z
      fin_cases i <;>
        (apply point3_ext <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> linarith)
  rcases hdep with ⟨α, β, hab, hlin⟩
  have hpre : α • u + β • v = 0 := L.injective (by simp [map_add, map_smul, hlin])
  have hx := congrArg (fun p : Point3 => p 0) hpre
  have hy := congrArg (fun p : Point3 => p 1) hpre
  have hz := congrArg (fun p : Point3 => p 2) hpre
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hx hy hz
  apply h
  rcases hab with hα | hβ
  · apply point3_ext <;> simp only [cross3, mkPoint3_zero, mkPoint3_one, mkPoint3_two,
      PiLp.zero_apply]
    · have : α * (u 1 * v 2 - u 2 * v 1) = 0 := by linear_combination v 2 * hy - v 1 * hz
      exact (mul_eq_zero.mp this).resolve_left hα
    · have : α * (u 2 * v 0 - u 0 * v 2) = 0 := by linear_combination v 0 * hz - v 2 * hx
      exact (mul_eq_zero.mp this).resolve_left hα
    · have : α * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * hx - v 0 * hy
      exact (mul_eq_zero.mp this).resolve_left hα
  · apply point3_ext <;> simp only [cross3, mkPoint3_zero, mkPoint3_one, mkPoint3_two,
      PiLp.zero_apply]
    · have : β * (u 1 * v 2 - u 2 * v 1) = 0 := by linear_combination u 1 * hz - u 2 * hy
      exact (mul_eq_zero.mp this).resolve_left hβ
    · have : β * (u 2 * v 0 - u 0 * v 2) = 0 := by linear_combination u 2 * hx - u 0 * hz
      exact (mul_eq_zero.mp this).resolve_left hβ
    · have : β * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * hy - u 1 * hx
      exact (mul_eq_zero.mp this).resolve_left hβ

/-- Push an `ObstacleTriangle` forward by an affine equivalence. -/
noncomputable def ObstacleTriangle.mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (T : ObstacleTriangle) :
    ObstacleTriangle where
  a := φ T.a
  b := φ T.b
  c := φ T.c
  hnoncol := by
    rw [affineEquiv_sub, affineEquiv_sub]
    exact cross3_linearEquiv_ne_zero φ.linear T.hnoncol

@[simp]
theorem ObstacleTriangle.mapAffine_a (φ : Point3 ≃ᵃ[ℝ] Point3) (T : ObstacleTriangle) :
    (T.mapAffine φ).a = φ T.a := by
  simp [ObstacleTriangle.mapAffine]

@[simp]
theorem ObstacleTriangle.mapAffine_b (φ : Point3 ≃ᵃ[ℝ] Point3) (T : ObstacleTriangle) :
    (T.mapAffine φ).b = φ T.b := by
  simp [ObstacleTriangle.mapAffine]

@[simp]
theorem ObstacleTriangle.mapAffine_c (φ : Point3 ≃ᵃ[ℝ] Point3) (T : ObstacleTriangle) :
    (T.mapAffine φ).c = φ T.c := by
  simp [ObstacleTriangle.mapAffine]

/-- Free-placement equivalence under an invertible affine transformation (`main.tex:70`):
for any robot `B` and obstacle bodies, `v` is free iff `φ.linear v` is free after applying `φ`. -/
theorem disjoint_translate_interior_affineEquiv_iff (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B C : Set Point3) (v : Point3) :
    Disjoint ((· + v) '' B) (interior C) ↔
      Disjoint ((· + φ.linear v) '' (φ '' B)) (interior (φ '' C)) := by
  let h := affineEquivHomeomorph φ
  have hint : interior (φ '' C) = φ '' interior C := by
    simpa [h, affineEquivHomeomorph] using (h.image_interior C).symm
  rw [hint, ← image_affineEquiv_translate]
  exact (Set.disjoint_image_iff φ.injective).symm

end AffineInvariance

end Papers.arxiv_2510_22386
