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

public import Papers.arxiv_2510_22386.GeometryDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyhedral Robots, Contact Specifications, and Standing General Position

This module formalizes robot carriers (`ConvexPolyhedralRobot`, `TriangularRobot`,
`FullyParallelPolygon`), contact specifications (`GenericContactSpec`, `SinglyDegenerateSpec`,
`DoublyDegenerateSpec`, `RealizesStrictContact`, `RealizesClosedContact`), and the standing
general-position predicate `InGeneralPosition` for Gabriel Nivasch, *"On the complexity of the
free space of a translating box in R^3"* (`arXiv:2510.22386`).

## Main definitions

* `Papers.arxiv_2510_22386.RobotEdge`, `Papers.arxiv_2510_22386.RobotFace`,
  `Papers.arxiv_2510_22386.ConvexPolyhedralRobot`, `Papers.arxiv_2510_22386.TriangularRobot`,
  `Papers.arxiv_2510_22386.FullyParallelPolygon`.
* `Papers.arxiv_2510_22386.GenericContactSpec`,
  `Papers.arxiv_2510_22386.RealizesStrictContact`,
  `Papers.arxiv_2510_22386.RealizesClosedContact`,
  `Papers.arxiv_2510_22386.InvolvesThreeNonparallelEdges`,
  `Papers.arxiv_2510_22386.InGeneralPosition`.

## Main results

* `Papers.arxiv_2510_22386.FullyParallelPolygon.slice_length_ge`: convexity lower bound on
  parallel slice lengths of a fully-parallel convex polygon (`main.tex:338`).
-/

public section

namespace Papers.arxiv_2510_22386

open Set Finset

section Robots

/-- An edge of a polyhedral robot in `Point3`. -/
@[ext]
structure RobotEdge where
  /-- First endpoint of the robot edge. -/
  a : Point3
  /-- Second endpoint of the robot edge. -/
  b : Point3
  /-- Non-degeneracy: endpoints are distinct. -/
  hne : a ≠ b

namespace RobotEdge

/-- Direction vector `b - a`. -/
@[expose] def dir (e : RobotEdge) : Point3 := e.b - e.a

theorem dir_eq_sub (e : RobotEdge) : e.dir = e.b - e.a := rfl

/-- Closed segment point set `[a, b]`. -/
@[expose] def toSet (e : RobotEdge) : Set Point3 := segment ℝ e.a e.b

theorem toSet_eq_segment (e : RobotEdge) : e.toSet = segment ℝ e.a e.b := rfl

/-- Open segment point set `(a, b)`. -/
@[expose] def openSet (e : RobotEdge) : Set Point3 := openSegment ℝ e.a e.b

theorem openSet_eq_openSegment (e : RobotEdge) : e.openSet = openSegment ℝ e.a e.b := rfl

theorem openSet_subset_toSet (e : RobotEdge) : e.openSet ⊆ e.toSet :=
  openSegment_subset_segment ℝ e.a e.b

theorem dir_ne_zero (e : RobotEdge) : e.dir ≠ 0 :=
  sub_ne_zero.mpr e.hne.symm

end RobotEdge

/-- A planar face of a polyhedral robot in `Point3`. -/
structure RobotFace where
  /-- Closed point set of the face. -/
  toSet : Set Point3
  /-- Relative interior of the face in its supporting plane. -/
  relint : Set Point3
  /-- Nonzero normal vector to the supporting plane of the face. -/
  normal : Point3
  /-- Non-degeneracy of the normal vector. -/
  hnormal : normal ≠ 0
  /-- Reference point on the face's supporting plane. -/
  origin : Point3
  /-- The face lies in the affine plane through `origin` with normal `normal`. -/
  subset_plane : ∀ x ∈ toSet, inner ℝ normal (x - origin) = 0
  /-- The relative interior is contained in the closed face. -/
  relint_subset : relint ⊆ toSet
  /-- The relative interior is open inside the supporting plane. -/
  relint_open : ∀ p ∈ relint, ∃ ε > 0,
    ∀ q : Point3, inner ℝ normal (q - origin) = 0 → ‖q - p‖ < ε → q ∈ relint
  /-- Compactness of the closed face. -/
  isCompact : IsCompact toSet
  /-- Convexity of the relative interior of the face. -/
  convex_relint : Convex ℝ relint

/-- A compact convex polyhedral robot `B ⊂ ℝ³` (either a flat convex polygon or a 3D convex
polyhedron, `main.tex:53`). -/
structure ConvexPolyhedralRobot where
  /-- The closed convex body `B ⊂ ℝ³`. -/
  body : Set Point3
  /-- Compactness of `B`. -/
  isCompact : IsCompact body
  /-- Convexity of `B`. -/
  convex : Convex ℝ body
  /-- Finite set of vertices (extreme points) of `B`. -/
  vertices : Finset Point3
  /-- Finite set of edges of `B`. -/
  edges : Finset RobotEdge
  /-- Finite set of faces of `B`. -/
  faces : Finset RobotFace
  /-- `B` is the convex hull of its vertices. -/
  body_eq_convexHull : body = convexHull ℝ (vertices : Set Point3)
  /-- Every vertex of `B` is an extreme point of `B`. -/
  vertices_extreme : ∀ p ∈ vertices, p ∈ body.extremePoints ℝ
  /-- Every edge of `B` is contained in `B`. -/
  edges_subset : ∀ e ∈ edges, e.toSet ⊆ body
  /-- Every face of `B` is contained in `B`. -/
  faces_subset : ∀ F ∈ faces, F.toSet ⊆ body
  /-- Endpoints of robot edges belong to `vertices`. -/
  edge_verts_mem : ∀ e ∈ edges, e.a ∈ vertices ∧ e.b ∈ vertices
  /-- The relative boundary of each robot face is covered by robot edges. -/
  face_frontier_subset_edges : ∀ F ∈ faces, F.toSet \ F.relint ⊆ ⋃ e ∈ edges, e.toSet
  /-- The topological boundary of `B` is covered by vertices, open edges, and open faces. -/
  frontier_subset_features :
    frontier body ⊆ (vertices : Set Point3) ∪ (⋃ e ∈ edges, e.openSet) ∪ (⋃ F ∈ faces, F.relint)
  /-- Local translation invariance of `B` parallel to a face near `F.relint`. -/
  face_local_shift : ∀ F ∈ faces, ∀ b₀ ∈ F.relint,
    ∃ r > 0, ∀ b u : Point3, b ∈ body → ‖b - b₀‖ < r → inner ℝ F.normal u = 0 → ‖u‖ < r →
      b + u ∈ body
  /-- Local translation invariance of `B` along an edge near `e.openSet`. -/
  edge_local_shift : ∀ e ∈ edges, ∀ b₀ ∈ e.openSet,
    ∃ r > 0, ∀ b : Point3, ∀ s : ℝ, b ∈ body → ‖b - b₀‖ < r → |s| < r →
      b + s • e.dir ∈ body

/-- Three distinct extreme points of a convex set in `Point3` are non-collinear. -/
theorem cross3_ne_zero_of_extremePoints {B : Set Point3}
    {p₁ p₂ p₃ : Point3}
    (hp₁ : p₁ ∈ B.extremePoints ℝ) (hp₂ : p₂ ∈ B.extremePoints ℝ) (hp₃ : p₃ ∈ B.extremePoints ℝ)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 := by
  intro h0
  have h12' : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hc : ∃ i : Fin 3, (p₂ - p₁) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h12' (point3_ext (hall 0) (hall 1) (hall 2))
  rcases hc with ⟨i, hi⟩
  let t : ℝ := (p₃ - p₁) i / (p₂ - p₁) i
  have hcol : p₃ - p₁ = t • (p₂ - p₁) := by
    have h0x := congrArg (fun p : Point3 => p 0) h0
    have h0y := congrArg (fun p : Point3 => p 1) h0
    have h0z := congrArg (fun p : Point3 => p 2) h0
    simp only [cross3_zero, cross3_one, cross3_two, PiLp.zero_apply] at h0x h0y h0z
    fin_cases i <;>
      (apply point3_ext <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        PiLp.smul_apply, smul_eq_mul, t] at hi ⊢ <;> field_simp [hi] <;> linarith)
  have ht0 : t ≠ 0 := by
    intro ht
    rw [ht, zero_smul] at hcol
    exact h13 (sub_eq_zero.mp hcol).symm
  have ht1 : t ≠ 1 := by
    intro ht
    rw [ht, one_smul] at hcol
    exact h23 (by
      have : p₃ = p₂ := by rw [← sub_add_cancel p₃ p₁, hcol]; abel
      exact this.symm)
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · -- `t < 0`: `p₁ ∈ openSegment ℝ p₃ p₂`!
    have hmem : p₁ ∈ openSegment ℝ p₃ p₂ := by
      rw [openSegment_eq_image]
      refine ⟨(-t) / (1 - t), ⟨div_pos (by linarith) (by linarith), ?_⟩, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · have h1t : (1 - t : ℝ) ≠ 0 := by linarith
        ext k
        have hk := congrArg (fun p : Point3 => p k) hcol
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hk ⊢
        field_simp [h1t]
        linear_combination hk
    exact h13 (hp₁.2 hp₃.1 hp₂.1 hmem).symm
  · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
    · -- `0 < t < 1`: `p₃ ∈ openSegment ℝ p₁ p₂`!
      have hmem : p₃ ∈ openSegment ℝ p₁ p₂ := by
        rw [openSegment_eq_image']
        refine ⟨t, ⟨hpos, hlt1⟩, ?_⟩
        dsimp only
        rw [← hcol]; abel
      exact h13 (hp₃.2 hp₁.1 hp₂.1 hmem)
    · -- `t > 1`: `p₂ ∈ openSegment ℝ p₁ p₃`!
      have hmem : p₂ ∈ openSegment ℝ p₁ p₃ := by
        rw [openSegment_eq_image']
        refine ⟨1 / t, ⟨by positivity, (div_lt_one hpos).mpr hgt1⟩, ?_⟩
        dsimp only
        rw [hcol, smul_smul, one_div_mul_cancel ht0, one_smul]
        abel
      exact h12 (hp₂.2 hp₁.1 hp₃.1 hmem)

/-- A flat triangular robot `B = conv{p₀, p₁, p₂}` in `Point3` (`main.tex:187`). -/
@[ext]
structure TriangularRobot where
  /-- First vertex of the triangle. -/
  p₀ : Point3
  /-- Second vertex of the triangle. -/
  p₁ : Point3
  /-- Third vertex of the triangle. -/
  p₂ : Point3
  /-- Non-collinearity of the three vertices. -/
  hnoncol : cross3 (p₁ - p₀) (p₂ - p₀) ≠ 0

namespace TriangularRobot

/-- Underlying closed triangular body `conv{p₀, p₁, p₂}`. -/
@[expose] def body (B : TriangularRobot) : Set Point3 :=
  convexHull ℝ ({B.p₀, B.p₁, B.p₂} : Set Point3)

theorem body_eq_convexHull (B : TriangularRobot) :
    B.body = convexHull ℝ ({B.p₀, B.p₁, B.p₂} : Set Point3) := rfl

/-- Normal vector `(p₁ - p₀) × (p₂ - p₀)` to the plane of `B`. -/
@[expose] noncomputable def normal (B : TriangularRobot) : Point3 :=
  cross3 (B.p₁ - B.p₀) (B.p₂ - B.p₀)

theorem normal_eq_cross3 (B : TriangularRobot) :
    B.normal = cross3 (B.p₁ - B.p₀) (B.p₂ - B.p₀) := rfl

/-- Predicate asserting that `B` is horizontal (lies in a plane `z = c`). -/
@[expose] def IsHorizontal (B : TriangularRobot) : Prop :=
  B.p₀ 2 = B.p₁ 2 ∧ B.p₀ 2 = B.p₂ 2

end TriangularRobot

/-- The canonical flat unit square `[0, 1] × {0} × [0, 1]` in the `xz`-plane (`main.tex:284`). -/
@[expose] def unitSquareBody : Set Point3 :=
  {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 = 0 ∧ p 2 ∈ Icc (0 : ℝ) 1}

theorem mem_unitSquareBody_iff {p : Point3} :
    p ∈ unitSquareBody ↔ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 = 0 ∧ p 2 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- The canonical unit cube `[0, 1]³` in `Point3` (`main.tex:344`). -/
@[expose] def unitCubeBody : Set Point3 :=
  {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1 ∧ p 2 ∈ Icc (0 : ℝ) 1}

theorem mem_unitCubeBody_iff {p : Point3} :
    p ∈ unitCubeBody ↔ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1 ∧ p 2 ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Embed a 2D point `(x, z) ∈ Point2` into the `xz`-plane `{y = 0}` of `Point3`. -/
@[expose] noncomputable def embedXZ (p : Point2) : Point3 :=
  mkPoint3 (p 0) 0 (p 1)

@[simp] theorem embedXZ_apply_zero (p : Point2) : embedXZ p 0 = p 0 := by simp [embedXZ]
@[simp] theorem embedXZ_apply_one (p : Point2) : embedXZ p 1 = 0 := by simp [embedXZ]
@[simp] theorem embedXZ_apply_two (p : Point2) : embedXZ p 2 = p 1 := by simp [embedXZ]

/-- A **fully-parallel convex polygon** (`main.tex:87`): a convex `2k`-gon (`k ≥ 2`) in the
`xz`-plane whose edges come in `k` parallel opposite pairs (not necessarily of equal length). -/
structure FullyParallelPolygon where
  /-- Half the number of edges (`2k` edges total). -/
  halfSides : ℕ
  /-- At least 4 sides (`k ≥ 2`). -/
  hk : 2 ≤ halfSides
  /-- The `2k` vertices in cyclic counterclockwise order in `Point2` (the `xz`-plane). -/
  verts : Fin (2 * halfSides) → Point2
  /-- Non-zero edge lengths and strict convexity: each consecutive edge pair turns strictly left. -/
  strictConvex : ∀ i : Fin (2 * halfSides),
    0 < det2 (verts ⟨(i.val + 1) % (2 * halfSides), Nat.mod_lt _ (by omega)⟩ - verts i)
             (verts ⟨(i.val + 2) % (2 * halfSides), Nat.mod_lt _ (by omega)⟩ -
              verts ⟨(i.val + 1) % (2 * halfSides), Nat.mod_lt _ (by omega)⟩)
  /-- Supporting half-plane convexity: all vertices lie on the left side of every directed edge. -/
  leftOfEdge : ∀ i j : Fin (2 * halfSides),
    0 ≤ det2 (verts ⟨(i.val + 1) % (2 * halfSides), Nat.mod_lt _ (by omega)⟩ - verts i)
             (verts j - verts i)
  /-- Strictly inside the half-plane for non-incident vertices (each edge is a genuine 1-face). -/
  strictLeftOfEdge : ∀ i j : Fin (2 * halfSides),
    j ≠ i → j.val ≠ (i.val + 1) % (2 * halfSides) →
    0 < det2 (verts ⟨(i.val + 1) % (2 * halfSides), Nat.mod_lt _ (by omega)⟩ - verts i)
             (verts j - verts i)
  /-- Opposite edges `(i, i + k)` are strictly anti-parallel (parallel with opposite
  orientation). -/
  oppositeParallel : ∀ i : Fin (2 * halfSides),
    ∃ c : ℝ, 0 < c ∧
      verts ⟨(i.val + halfSides + 1) % (2 * halfSides), Nat.mod_lt _ (by omega)⟩ -
        verts ⟨(i.val + halfSides) % (2 * halfSides), Nat.mod_lt _ (by omega)⟩ =
      (-c) • (verts ⟨(i.val + 1) % (2 * halfSides), Nat.mod_lt _ (by omega)⟩ - verts i)

namespace FullyParallelPolygon

/-- Cyclic next vertex index `i + 1 (mod 2k)`. -/
@[expose] def nextIdx (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    Fin (2 * P.halfSides) :=
  ⟨(i.val + 1) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩

theorem nextIdx_val (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    (P.nextIdx i).val = (i.val + 1) % (2 * P.halfSides) := rfl

theorem nextIdx_eq (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.nextIdx i = ⟨(i.val + 1) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩ := rfl

/-- Opposite edge index `i + k (mod 2k)`. -/
@[expose] def oppIdx (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    Fin (2 * P.halfSides) :=
  ⟨(i.val + P.halfSides) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩

theorem oppIdx_val (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    (P.oppIdx i).val = (i.val + P.halfSides) % (2 * P.halfSides) := rfl

theorem oppIdx_eq (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.oppIdx i =
      ⟨(i.val + P.halfSides) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩ := rfl

/-- Edge vector `v(i+1) - v(i)` in `Point2`. -/
@[expose] def edgeVec (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) : Point2 :=
  P.verts (P.nextIdx i) - P.verts i

theorem edgeVec_eq_sub (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.edgeVec i = P.verts (P.nextIdx i) - P.verts i := rfl

/-- The 2D convex polygon body `conv{verts}` in `Point2`. -/
@[expose] def body2D (P : FullyParallelPolygon) : Set Point2 :=
  convexHull ℝ (Set.range P.verts)

/-- The flat 3D polygon body embedded in the `xz`-plane `{y = 0}` of `Point3`. -/
@[expose] noncomputable def body3D (P : FullyParallelPolygon) : Set Point3 :=
  embedXZ '' P.body2D

theorem body3D_eq_image (P : FullyParallelPolygon) : P.body3D = embedXZ '' P.body2D := rfl

theorem edgeVec_ne_zero (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.edgeVec i ≠ 0 := by
  intro h0
  have h := P.strictConvex i
  have hEq : P.verts ⟨(i.val + 1) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩ -
      P.verts i = 0 := h0
  rw [hEq] at h
  simp only [det2_eq_coords, PiLp.zero_apply, zero_mul, sub_self] at h
  exact lt_irrefl 0 h

/-- Length of the `i`-th edge of `P`. -/
@[expose] noncomputable def edgeLen (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) : ℝ :=
  ‖P.edgeVec i‖

theorem edgeLen_eq_norm (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.edgeLen i = ‖P.edgeVec i‖ := rfl

theorem edgeLen_pos (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    0 < P.edgeLen i :=
  norm_pos_iff.mpr (P.edgeVec_ne_zero i)

/-- Minimum length of an edge `i` and its parallel opposite edge `i + k` (`d` in `main.tex:338`). -/
@[expose] noncomputable def minOppEdgeLen (P : FullyParallelPolygon)
    (i : Fin (2 * P.halfSides)) : ℝ :=
  min (P.edgeLen i) (P.edgeLen (P.oppIdx i))

theorem minOppEdgeLen_eq_min (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.minOppEdgeLen i = min (P.edgeLen i) (P.edgeLen (P.oppIdx i)) := rfl

theorem minOppEdgeLen_pos (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    0 < P.minOppEdgeLen i :=
  lt_min (P.edgeLen_pos i) (P.edgeLen_pos (P.oppIdx i))

/-- Key geometric lemma for Section 6 (`main.tex:338`): along the unit direction `u` of edge `i`,
every slice of `P.body2D` passing through any point `p ∈ P.body2D` contains a segment parallel to
`u` of length at least `P.minOppEdgeLen i`. Specifically, there exist points `qBot, qTop ∈ P.body2D`
on the same `u`-line as `p` with `qTop - qBot = L • u` and `L ≥ P.minOppEdgeLen i`. -/
theorem slice_length_ge (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides))
    {p : Point2} (hp : p ∈ P.body2D) :
    let u : Point2 := (P.edgeLen i)⁻¹ • P.edgeVec i
    ∃ (qBot qTop : Point2) (L : ℝ),
      qBot ∈ P.body2D ∧ qTop ∈ P.body2D ∧
      P.minOppEdgeLen i ≤ L ∧
      det2 u (qBot - p) = 0 ∧
      qTop - qBot = L • u := by
  intro u
  set A := P.verts i
  set B := P.verts (P.nextIdx i)
  set j := P.oppIdx i
  set C := P.verts j
  set D := P.verts (P.nextIdx j)
  have hnextj :
      (j.val + 1) % (2 * P.halfSides) = (i.val + P.halfSides + 1) % (2 * P.halfSides) := by
    simp only [j, oppIdx, Nat.mod_add_mod]
  have hopp_raw := P.oppositeParallel i
  rcases hopp_raw with ⟨c, hcpos, hcEq⟩
  have hDC : D - C = (-c) • (B - A) := by
    have hD : D = P.verts ⟨(i.val + P.halfSides + 1) % (2 * P.halfSides),
        Nat.mod_lt _ (by have := P.hk; omega)⟩ := by
      dsimp only [D, nextIdx]; congr 1; exact Fin.ext hnextj
    rw [hD]
    exact hcEq
  have hCD : C - D = c • (B - A) := by
    have : C - D = -(D - C) := by abel
    rw [this, hDC, neg_smul, neg_neg]
  have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
  have hlen_j : P.edgeLen j = c * P.edgeLen i := by
    have h1 : P.edgeVec j = D - C := rfl
    rw [edgeLen, h1, hDC, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hcpos]
    rfl
  -- Define linear height functional `ψ(x) = det2 (B - A) (x - A)`.
  -- For every vertex `v`, `ψ(v) ≥ 0`, and `ψ(C) = ψ(D) > 0` is the maximum value of `ψ` on `P`.
  have hψ_nonneg : ∀ x ∈ P.body2D, 0 ≤ det2 (B - A) (x - A) := by
    have hcvx_hs : Convex ℝ {x : Point2 | 0 ≤ det2 (B - A) (x - A)} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul] at hx hy ⊢
      have hlin : (B 0 - A 0) * (a * x 1 + b * y 1 - A 1) -
          (B 1 - A 1) * (a * x 0 + b * y 0 - A 0) =
          a * ((B 0 - A 0) * (x 1 - A 1) - (B 1 - A 1) * (x 0 - A 0)) +
          b * ((B 0 - A 0) * (y 1 - A 1) - (B 1 - A 1) * (y 0 - A 0)) := by
        linear_combination ((B 0 - A 0) * A 1 - (B 1 - A 1) * A 0) * hab
      rw [hlin]
      nlinarith
    have hsub : Set.range P.verts ⊆ {x : Point2 | 0 ≤ det2 (B - A) (x - A)} := by
      rintro _ ⟨r, rfl⟩
      exact P.leftOfEdge i r
    exact convexHull_min hsub hcvx_hs
  have hψ_le_C : ∀ x ∈ P.body2D, det2 (B - A) (x - A) ≤ det2 (B - A) (C - A) := by
    have hcvx_hs : Convex ℝ {x : Point2 | det2 (B - A) (x - A) ≤ det2 (B - A) (C - A)} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul] at hx hy ⊢
      have hlin : (B 0 - A 0) * (a * x 1 + b * y 1 - A 1) -
          (B 1 - A 1) * (a * x 0 + b * y 0 - A 0) =
          a * ((B 0 - A 0) * (x 1 - A 1) - (B 1 - A 1) * (x 0 - A 0)) +
          b * ((B 0 - A 0) * (y 1 - A 1) - (B 1 - A 1) * (y 0 - A 0)) := by
        linear_combination ((B 0 - A 0) * A 1 - (B 1 - A 1) * A 0) * hab
      rw [hlin]
      set Wc := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
      have hWc : a * Wc + b * Wc = Wc := by linear_combination Wc * hab
      nlinarith
    have hsub : Set.range P.verts ⊆
        {x : Point2 | det2 (B - A) (x - A) ≤ det2 (B - A) (C - A)} := by
      rintro _ ⟨r, rfl⟩
      have hle := P.leftOfEdge j r
      have heq : det2 (D - C) (P.verts r - C) =
          (-c) * (det2 (B - A) (P.verts r - A) - det2 (B - A) (C - A)) := by
        have hDC0 := congrArg (fun q : Point2 => q 0) hDC
        have hDC1 := congrArg (fun q : Point2 => q 1) hDC
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hDC0 hDC1
        simp only [det2_eq_coords, PiLp.sub_apply]
        rw [hDC0, hDC1]
        ring
      have hge0 : 0 ≤ (-c) * (det2 (B - A) (P.verts r - A) - det2 (B - A) (C - A)) := by
        rw [← heq]; exact hle
      change det2 (B - A) (P.verts r - A) ≤ det2 (B - A) (C - A)
      nlinarith
    exact convexHull_min hsub hcvx_hs
  have hWpos : 0 < det2 (B - A) (C - A) := by
    have hk := P.hk
    have hi := i.isLt
    have hj_val : j.val = if i.val < P.halfSides then i.val + P.halfSides
        else i.val - P.halfSides := by
      simp only [j, oppIdx]
      split_ifs with h
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show i.val + P.halfSides = (i.val - P.halfSides) + 2 * P.halfSides by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hnext_val : (i.val + 1) % (2 * P.halfSides) =
        if i.val + 1 < 2 * P.halfSides then i.val + 1 else 0 := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show i.val + 1 = 2 * P.halfSides by omega, Nat.mod_self]
    have hji : j ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      rw [hj_val] at hv
      split_ifs at hv <;> omega
    have hjni : j.val ≠ (i.val + 1) % (2 * P.halfSides) := by
      rw [hj_val, hnext_val]
      split_ifs <;> omega
    exact P.strictLeftOfEdge i j hji hjni
  have hψD : det2 (B - A) (D - A) = det2 (B - A) (C - A) := by
    have hDC0 := congrArg (fun q : Point2 => q 0) hDC
    have hDC1 := congrArg (fun q : Point2 => q 1) hDC
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hDC0 hDC1
    simp only [det2_eq_coords, PiLp.sub_apply]
    linear_combination (B 0 - A 0) * hDC1 - (B 1 - A 1) * hDC0
  let W : ℝ := det2 (B - A) (C - A)
  let lam : ℝ := det2 (B - A) (p - A) / W
  have hlam0 : 0 ≤ lam := div_nonneg (hψ_nonneg p hp) hWpos.le
  have hlam1 : lam ≤ 1 := (div_le_one hWpos).mpr (hψ_le_C p hp)
  let qBot : Point2 := (1 - lam) • A + lam • D
  let qTop : Point2 := (1 - lam) • B + lam • C
  have hcvxP : Convex ℝ P.body2D := convex_convexHull ℝ _
  have hA : A ∈ P.body2D := subset_convexHull ℝ _ ⟨i, rfl⟩
  have hB : B ∈ P.body2D := subset_convexHull ℝ _ ⟨P.nextIdx i, rfl⟩
  have hC : C ∈ P.body2D := subset_convexHull ℝ _ ⟨j, rfl⟩
  have hD : D ∈ P.body2D := subset_convexHull ℝ _ ⟨P.nextIdx j, rfl⟩
  have hqBot : qBot ∈ P.body2D := hcvxP hA hD (by linarith) hlam0 (by ring)
  have hqTop : qTop ∈ P.body2D := hcvxP hB hC (by linarith) hlam0 (by ring)
  let L : ℝ := ((1 - lam) + lam * c) * P.edgeLen i
  refine ⟨qBot, qTop, L, hqBot, hqTop, ?_, ?_, ?_⟩
  · have h1 : P.minOppEdgeLen i ≤ P.edgeLen i := min_le_left _ _
    have h2 : P.minOppEdgeLen i ≤ c * P.edgeLen i := hlen_j ▸ min_le_right _ _
    dsimp only [L]
    nlinarith
  · -- `det2 u (qBot - p) = 0`, because `det2 (B - A) (qBot - A) = lam * W = det2 (B - A) (p - A)`.
    have hdet_qBot : det2 (B - A) (qBot - A) = det2 (B - A) (p - A) := by
      have h1 : det2 (B - A) (qBot - A) = lam * det2 (B - A) (D - A) := by
        simp only [qBot, det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        ring
      rw [h1, hψD]
      dsimp only [lam, W]
      exact div_mul_cancel₀ _ hWpos.ne'
    have hdet_diff : det2 (B - A) (qBot - p) = 0 := by
      have : det2 (B - A) (qBot - p) = det2 (B - A) (qBot - A) - det2 (B - A) (p - A) := by
        simp only [det2_eq_coords, PiLp.sub_apply]
        ring
      rw [this, hdet_qBot, sub_self]
    have hu_eq : det2 u (qBot - p) = (P.edgeLen i)⁻¹ * det2 (B - A) (qBot - p) := by
      simp only [u, edgeVec, det2_eq_coords, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hu_eq, hdet_diff, mul_zero]
  · have hsub : qTop - qBot = (1 - lam) • (B - A) + lam • (C - D) := by
      simp only [qTop, qBot]; module
    rw [hsub, hCD, smul_smul, ← add_smul]
    simp only [u, edgeVec, L, smul_smul]
    congr 1
    field_simp [hlen_pos.ne']

end FullyParallelPolygon

end Robots

section ContactsAndGeneralPosition

/-- A generic contact specification `O = (f, g)` (`dim f + dim g = 2`, `main.tex:121–123`) between
a convex polyhedral robot `B` and an obstacle scene `scene`. -/
inductive GenericContactSpec (B : ConvexPolyhedralRobot) (scene : ObstacleScene) where
  /-- Vertex contact: robot vertex `p` meets obstacle triangular face `T`. -/
  | vertex (p : Point3) (hp : p ∈ B.vertices) (T : ObstacleTriangle) (hT : T ∈ scene.allFaces)
  /-- Edge contact: robot edge `eB` meets obstacle edge `eC`. -/
  | edge (eB : RobotEdge) (heB : eB ∈ B.edges) (eC : ObstacleEdge) (heC : eC ∈ scene.allEdges)
  /-- Face contact: robot face `F` meets obstacle vertex `q`. -/
  | face (F : RobotFace) (hF : F ∈ B.faces) (q : Point3) (hq : q ∈ scene.allVertices)

/-- A singly-degenerate contact specification (`dim f + dim g = 1`, `main.tex:123`). -/
inductive SinglyDegenerateSpec (B : ConvexPolyhedralRobot) (scene : ObstacleScene) where
  /-- Robot vertex meets obstacle edge. -/
  | vertexEdge (p : Point3) (hp : p ∈ B.vertices) (eC : ObstacleEdge) (heC : eC ∈ scene.allEdges)
  /-- Robot edge meets obstacle vertex. -/
  | edgeVertex (eB : RobotEdge) (heB : eB ∈ B.edges) (q : Point3) (hq : q ∈ scene.allVertices)

/-- A doubly-degenerate contact specification (`dim f + dim g = 0`, `main.tex:123`). -/
structure DoublyDegenerateSpec (B : ConvexPolyhedralRobot) (scene : ObstacleScene) where
  /-- Robot vertex. -/
  p : Point3
  /-- Membership of `p` in `B.vertices`. -/
  hp : p ∈ B.vertices
  /-- Obstacle vertex. -/
  q : Point3
  /-- Membership of `q` in `scene.allVertices`. -/
  hq : q ∈ scene.allVertices

/-- Closed realization of a generic contact specification at placement `v` (`main.tex:121`). -/
@[expose] def RealizesClosedContact {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (O : GenericContactSpec B scene) (v : Point3) : Prop :=
  match O with
  | .vertex p _ T _ => p + v ∈ T.toSet
  | .edge eB _ eC _ => (((· + v) '' eB.toSet) ∩ eC.toSet).Nonempty
  | .face F _ q _ => q ∈ (· + v) '' F.toSet

theorem realizesClosedContact_vertex {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {p : Point3} {hp : p ∈ B.vertices} {T : ObstacleTriangle} {hT : T ∈ scene.allFaces}
    {v : Point3} : RealizesClosedContact (.vertex p hp T hT) v ↔ p + v ∈ T.toSet := Iff.rfl

theorem realizesClosedContact_edge {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {eB : RobotEdge} {heB : eB ∈ B.edges} {eC : ObstacleEdge} {heC : eC ∈ scene.allEdges}
    {v : Point3} :
    RealizesClosedContact (.edge eB heB eC heC) v ↔
      (((· + v) '' eB.toSet) ∩ eC.toSet).Nonempty := Iff.rfl

theorem realizesClosedContact_face {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {F : RobotFace} {hF : F ∈ B.faces} {q : Point3} {hq : q ∈ scene.allVertices}
    {v : Point3} :
    RealizesClosedContact (.face F hF q hq) v ↔ q ∈ (· + v) '' F.toSet := Iff.rfl

/-- Strictly generic (non-degenerate) realization of a generic contact specification at placement
`v`: the relative interiors of the robot feature and obstacle feature intersect. -/
@[expose] def RealizesStrictContact {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (O : GenericContactSpec B scene) (v : Point3) : Prop :=
  match O with
  | .vertex p _ T _ => p + v ∈ T.relint
  | .edge eB _ eC _ => (((· + v) '' eB.openSet) ∩ eC.openSet).Nonempty
  | .face F _ q _ => q ∈ (· + v) '' F.relint

theorem realizesStrictContact_vertex {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {p : Point3} {hp : p ∈ B.vertices} {T : ObstacleTriangle} {hT : T ∈ scene.allFaces}
    {v : Point3} : RealizesStrictContact (.vertex p hp T hT) v ↔ p + v ∈ T.relint := Iff.rfl

theorem realizesStrictContact_edge {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {eB : RobotEdge} {heB : eB ∈ B.edges} {eC : ObstacleEdge} {heC : eC ∈ scene.allEdges}
    {v : Point3} :
    RealizesStrictContact (.edge eB heB eC heC) v ↔
      (((· + v) '' eB.openSet) ∩ eC.openSet).Nonempty := Iff.rfl

theorem realizesStrictContact_face {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {F : RobotFace} {hF : F ∈ B.faces} {q : Point3} {hq : q ∈ scene.allVertices}
    {v : Point3} :
    RealizesStrictContact (.face F hF q hq) v ↔ q ∈ (· + v) '' F.relint := Iff.rfl

theorem RealizesStrictContact.toClosed {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {O : GenericContactSpec B scene} {v : Point3} (h : RealizesStrictContact O v) :
    RealizesClosedContact O v := by
  cases O with
  | vertex p hp T hT => exact T.relint_subset_toSet h
  | edge eB heB eC heC =>
      rcases h with ⟨x, hx1, hx2⟩
      exact ⟨x, Set.image_mono eB.openSet_subset_toSet hx1, eC.openSet_subset_toSet hx2⟩
  | face F hF q hq => exact Set.image_mono F.relint_subset h

/-- Closed realization of a singly-degenerate contact specification at placement `v`. -/
@[expose] def RealizesClosedSinglyDeg {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (D : SinglyDegenerateSpec B scene) (v : Point3) : Prop :=
  match D with
  | .vertexEdge p _ eC _ => p + v ∈ eC.toSet
  | .edgeVertex eB _ q _ => q ∈ (· + v) '' eB.toSet

theorem realizesClosedSinglyDeg_vertexEdge {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {p : Point3} {hp : p ∈ B.vertices} {eC : ObstacleEdge} {heC : eC ∈ scene.allEdges}
    {v : Point3} : RealizesClosedSinglyDeg (.vertexEdge p hp eC heC) v ↔ p + v ∈ eC.toSet :=
  Iff.rfl

theorem realizesClosedSinglyDeg_edgeVertex {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {eB : RobotEdge} {heB : eB ∈ B.edges} {q : Point3} {hq : q ∈ scene.allVertices}
    {v : Point3} :
    RealizesClosedSinglyDeg (.edgeVertex eB heB q hq) v ↔ q ∈ (· + v) '' eB.toSet := Iff.rfl

/-- Strict (open-edge) realization of a singly-degenerate contact specification at placement `v`. -/
@[expose] def RealizesStrictSinglyDeg {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (D : SinglyDegenerateSpec B scene) (v : Point3) : Prop :=
  match D with
  | .vertexEdge p _ eC _ => p + v ∈ eC.openSet
  | .edgeVertex eB _ q _ => q ∈ (· + v) '' eB.openSet

theorem realizesStrictSinglyDeg_vertexEdge {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {p : Point3} {hp : p ∈ B.vertices} {eC : ObstacleEdge} {heC : eC ∈ scene.allEdges}
    {v : Point3} : RealizesStrictSinglyDeg (.vertexEdge p hp eC heC) v ↔ p + v ∈ eC.openSet :=
  Iff.rfl

theorem realizesStrictSinglyDeg_edgeVertex {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {eB : RobotEdge} {heB : eB ∈ B.edges} {q : Point3} {hq : q ∈ scene.allVertices}
    {v : Point3} :
    RealizesStrictSinglyDeg (.edgeVertex eB heB q hq) v ↔ q ∈ (· + v) '' eB.openSet := Iff.rfl

theorem RealizesStrictSinglyDeg.toClosed {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {D : SinglyDegenerateSpec B scene} {v : Point3} (h : RealizesStrictSinglyDeg D v) :
    RealizesClosedSinglyDeg D v := by
  cases D with
  | vertexEdge p hp eC heC => exact eC.openSet_subset_toSet h
  | edgeVertex eB heB q hq => exact Set.image_mono eB.openSet_subset_toSet h

/-- Realization of a doubly-degenerate contact specification at placement `v`. -/
@[expose] def RealizesDoublyDeg {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (D : DoublyDegenerateSpec B scene) (v : Point3) : Prop :=
  D.p + v = D.q

theorem realizesDoublyDeg_iff {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (D : DoublyDegenerateSpec B scene) (v : Point3) :
    RealizesDoublyDeg D v ↔ D.p + v = D.q := Iff.rfl

/-- Predicate asserting that three generic contact specifications consist of three edge contacts
involving three mutually non-parallel edges of the robot `B` (`main.tex:98, 106`). -/
@[expose] def InvolvesThreeNonparallelEdges {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (O₁ O₂ O₃ : GenericContactSpec B scene) : Prop :=
  match O₁, O₂, O₃ with
  | .edge e₁ _ _ _, .edge e₂ _ _ _, .edge e₃ _ _ _ =>
      ¬ AreParallel3 e₁.dir e₂.dir ∧ ¬ AreParallel3 e₁.dir e₃.dir ∧ ¬ AreParallel3 e₂.dir e₃.dir
  | _, _, _ => False

theorem involvesThreeNonparallelEdges_edge {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {e₁ e₂ e₃ : RobotEdge} {he₁ : e₁ ∈ B.edges} {he₂ : e₂ ∈ B.edges} {he₃ : e₃ ∈ B.edges}
    {eC₁ eC₂ eC₃ : ObstacleEdge} {heC₁ : eC₁ ∈ scene.allEdges} {heC₂ : eC₂ ∈ scene.allEdges}
    {heC₃ : eC₃ ∈ scene.allEdges} :
    InvolvesThreeNonparallelEdges (.edge e₁ he₁ eC₁ heC₁) (.edge e₂ he₂ eC₂ heC₂)
        (.edge e₃ he₃ eC₃ heC₃) ↔
      ¬ AreParallel3 e₁.dir e₂.dir ∧ ¬ AreParallel3 e₁.dir e₃.dir ∧
        ¬ AreParallel3 e₂.dir e₃.dir := Iff.rfl

theorem involvesThreeNonparallelEdges_iff {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {O₁ O₂ O₃ : GenericContactSpec B scene} :
    InvolvesThreeNonparallelEdges O₁ O₂ O₃ ↔
      ∃ e₁ he₁ eC₁ heC₁ e₂ he₂ eC₂ heC₂ e₃ he₃ eC₃ heC₃,
        O₁ = .edge e₁ he₁ eC₁ heC₁ ∧ O₂ = .edge e₂ he₂ eC₂ heC₂ ∧
        O₃ = .edge e₃ he₃ eC₃ heC₃ ∧ ¬ AreParallel3 e₁.dir e₂.dir ∧
        ¬ AreParallel3 e₁.dir e₃.dir ∧ ¬ AreParallel3 e₂.dir e₃.dir := by
  cases O₁ <;> cases O₂ <;> cases O₃ <;> simp [InvolvesThreeNonparallelEdges, *]

/-- Free placements realizing three pairwise-distinct generic contact specifications
(`main.tex:129, 288`). -/
@[expose] def TripleContactPlacements (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ O₁ O₂ O₃ : GenericContactSpec B scene,
      O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
      RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧ RealizesStrictContact O₃ v}

theorem mem_tripleContactPlacements_iff (B : ConvexPolyhedralRobot) (scene : ObstacleScene)
    {v : Point3} :
    v ∈ TripleContactPlacements B scene ↔
      IsFreePlacement B.body scene v ∧
        ∃ O₁ O₂ O₃ : GenericContactSpec B scene, O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
          RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
          RealizesStrictContact O₃ v := Iff.rfl

/-- Free placements realizing three pairwise-distinct generic contact specifications *not*
involving three mutually non-parallel edges of `B` (`main.tex:98, 106`). -/
@[expose] def TripleContactPlacementsWoThreeNonparallelEdges
    (B : ConvexPolyhedralRobot) (scene : ObstacleScene) : Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ O₁ O₂ O₃ : GenericContactSpec B scene,
      O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
      ¬ InvolvesThreeNonparallelEdges O₁ O₂ O₃ ∧
      RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧ RealizesStrictContact O₃ v}

theorem mem_tripleContactPlacementsWoThreeNonparallelEdges_iff (B : ConvexPolyhedralRobot)
    (scene : ObstacleScene) {v : Point3} :
    v ∈ TripleContactPlacementsWoThreeNonparallelEdges B scene ↔
      IsFreePlacement B.body scene v ∧
        ∃ O₁ O₂ O₃ : GenericContactSpec B scene, O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
          ¬ InvolvesThreeNonparallelEdges O₁ O₂ O₃ ∧
          RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
          RealizesStrictContact O₃ v := Iff.rfl

/-- Free placements realizing three distinct vertex contacts of a robot `B`
(`main.tex:188, 274`). -/
@[expose] def TripleVertexContactPlacements (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ (p₁ p₂ p₃ : Point3) (_ : p₁ ∈ B.vertices) (_ : p₂ ∈ B.vertices) (_ : p₃ ∈ B.vertices)
      (T₁ T₂ T₃ : ObstacleTriangle) (_ : T₁ ∈ scene.allFaces) (_ : T₂ ∈ scene.allFaces)
      (_ : T₃ ∈ scene.allFaces),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃ ∧
      p₁ + v ∈ T₁.relint ∧ p₂ + v ∈ T₂.relint ∧ p₃ + v ∈ T₃.relint}

/-- Standing **general position** assumption between robot `B` and obstacle scene `scene`
(`main.tex:119, 198, 295, 350`). Every field is a standard codimension-`≥ 1` affine
non-degeneracy condition. -/
structure InGeneralPosition (B : ConvexPolyhedralRobot) (scene : ObstacleScene) : Prop where
  /-- No obstacle face is parallel to a robot edge (`main.tex:119`). -/
  face_not_parallel_robotEdge : ∀ T ∈ scene.allFaces, ∀ e ∈ B.edges,
    inner ℝ T.normal e.dir ≠ 0
  /-- No obstacle edge is parallel to a robot edge (`main.tex:119`). -/
  edge_not_parallel_robotEdge : ∀ eC ∈ scene.allEdges, ∀ eB ∈ B.edges,
    cross3 eC.dir eB.dir ≠ 0
  /-- No obstacle edge is parallel to a robot face (`main.tex:119`). -/
  edge_not_parallel_robotFace : ∀ e ∈ scene.allEdges, ∀ F ∈ B.faces,
    inner ℝ F.normal e.dir ≠ 0
  /-- No obstacle face is parallel to a robot face (`main.tex:119`). -/
  face_not_parallel_robotFace : ∀ T ∈ scene.allFaces, ∀ F ∈ B.faces,
    cross3 T.normal F.normal ≠ 0
  /-- No obstacle face is parallel to any vertex chord of `B`. -/
  chord_not_parallel_face : ∀ p₁ ∈ B.vertices, ∀ p₂ ∈ B.vertices, p₁ ≠ p₂ →
    ∀ T ∈ scene.allFaces, inner ℝ T.normal (p₂ - p₁) ≠ 0
  /-- Distinct obstacle faces have non-parallel slices in planes parallel to any robot face. -/
  distinct_face_slices_nonparallel : ∀ F ∈ B.faces, ∀ T₁ ∈ scene.allFaces, ∀ T₂ ∈ scene.allFaces,
    T₁ ≠ T₂ → det3 T₁.normal T₂.normal F.normal ≠ 0
  /-- Vertices of each obstacle triangle have distinct heights relative to each robot face
  (`main.tex:198`). -/
  face_verts_distinct_height : ∀ F ∈ B.faces, ∀ T ∈ scene.allFaces,
    inner ℝ F.normal T.a ≠ inner ℝ F.normal T.b ∧
    inner ℝ F.normal T.a ≠ inner ℝ F.normal T.c ∧
    inner ℝ F.normal T.b ≠ inner ℝ F.normal T.c
  /-- General position of obstacle faces relative to every 3-vertex triangle of `B`
  (`main.tex:198, 276`). -/
  three_vertex_plane_gp : ∀ p₀ ∈ B.vertices, ∀ p₁ ∈ B.vertices, ∀ p₂ ∈ B.vertices,
    p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
    let nB := cross3 (p₁ - p₀) (p₂ - p₀)
    (∀ T ∈ scene.allFaces, cross3 T.normal nB ≠ 0) ∧
    (∀ T₁ ∈ scene.allFaces, ∀ T₂ ∈ scene.allFaces, T₁ ≠ T₂ → det3 T₁.normal T₂.normal nB ≠ 0) ∧
    (∀ T ∈ scene.allFaces,
      inner ℝ nB T.a ≠ inner ℝ nB T.b ∧
      inner ℝ nB T.a ≠ inner ℝ nB T.c ∧
      inner ℝ nB T.b ≠ inner ℝ nB T.c)
  /-- Distinct obstacle edges have non-parallel projections orthogonal to any robot edge. -/
  edge_proj_nonparallel : ∀ eB ∈ B.edges, ∀ e₁ ∈ scene.allEdges, ∀ e₂ ∈ scene.allEdges,
    e₁ ≠ e₂ → det3 e₁.dir e₂.dir eB.dir ≠ 0
  /-- Distinct obstacle vertices cannot simultaneously realize parallel face contacts
  (`main.tex:295, 350`). -/
  distinct_verts_distinct_face_plane : ∀ F₁ ∈ B.faces, ∀ F₂ ∈ B.faces,
    AreParallel3 F₁.normal F₂.normal →
    ∀ q₁ ∈ scene.allVertices, ∀ q₂ ∈ scene.allVertices, q₁ ≠ q₂ →
      inner ℝ F₁.normal (q₁ - F₁.origin) ≠ inner ℝ F₁.normal (q₂ - F₂.origin)
  /-- Any three distinct robot vertices touching three distinct obstacle faces determine at most
  one placement. -/
  three_vertex_unique : ∀ p₀ ∈ B.vertices, ∀ p₁ ∈ B.vertices, ∀ p₂ ∈ B.vertices,
    p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
    ∀ T₀ ∈ scene.allFaces, ∀ T₁ ∈ scene.allFaces, ∀ T₂ ∈ scene.allFaces,
      T₀ ≠ T₁ → T₀ ≠ T₂ → T₁ ≠ T₂ →
      {v : Point3 | p₀ + v ∈ T₀.toSet ∧ p₁ + v ∈ T₁.toSet ∧ p₂ + v ∈ T₂.toSet}.Subsingleton
  /-- Any three distinct strict generic contact specifications determine at most one placement. -/
  three_strict_generic_unique : ∀ O₁ O₂ O₃ : GenericContactSpec B scene,
    O₁ ≠ O₂ → O₁ ≠ O₃ → O₂ ≠ O₃ →
      {v : Point3 | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
        RealizesStrictContact O₃ v}.Subsingleton
  /-- No free placement realizes a singly-degenerate contact and a strict generic contact in a
  1D family. -/
  singly_deg_generic_unique : ∀ (D : SinglyDegenerateSpec B scene)
    (O : GenericContactSpec B scene),
    {v : Point3 | IsFreePlacement B.body scene v ∧
      RealizesClosedSinglyDeg D v ∧ RealizesStrictContact O v}.Subsingleton
  /-- No placement simultaneously realizes four pairwise-distinct strict generic contacts. -/
  no_four_strict_generic : ∀ (v : Point3) (O₁ O₂ O₃ O₄ : GenericContactSpec B scene),
    O₁ ≠ O₂ → O₁ ≠ O₃ → O₁ ≠ O₄ → O₂ ≠ O₃ → O₂ ≠ O₄ → O₃ ≠ O₄ →
    ¬ (RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
       RealizesStrictContact O₃ v ∧ RealizesStrictContact O₄ v)
  /-- No obstacle edge lies in the plane spanned by two distinct parallel robot edges. -/
  parallel_edges_not_same_obstacle_edge : ∀ e₁ ∈ B.edges, ∀ e₂ ∈ B.edges,
    e₁ ≠ e₂ → AreParallel3 e₁.dir e₂.dir → ∀ eC ∈ scene.allEdges,
      det3 (e₂.a - e₁.a) e₁.dir eC.dir ≠ 0
  /-- Contact planes of two edge contacts involving non-parallel robot edges are non-parallel. -/
  nonparallel_edges_contact_planes_nonparallel : ∀ eB₁ ∈ B.edges, ∀ eB₂ ∈ B.edges,
    ¬ AreParallel3 eB₁.dir eB₂.dir → ∀ eC₁ ∈ scene.allEdges, ∀ eC₂ ∈ scene.allEdges,
      cross3 (cross3 eC₁.dir eB₁.dir) (cross3 eC₂.dir eB₂.dir) ≠ 0
  /-- No free placement simultaneously realizes two distinct strict singly-degenerate contacts. -/
  no_two_distinct_singly_deg : ∀ (D₁ D₂ : SinglyDegenerateSpec B scene), D₁ ≠ D₂ →
    ∀ v : Point3, IsFreePlacement B.body scene v →
      RealizesStrictSinglyDeg D₁ v → RealizesStrictSinglyDeg D₂ v → False

end ContactsAndGeneralPosition

end Papers.arxiv_2510_22386
