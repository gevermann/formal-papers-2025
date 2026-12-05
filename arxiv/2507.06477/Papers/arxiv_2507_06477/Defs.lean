module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Greg Aloupis, Ahmad
   Biniaz, Prosenjit Bose, Jean-Lou De Carufel, Cyril Gavoille, John Iacono, Linda Kleist,
   Michiel Smid, Diane Souvaine, Leonidas Theocharous, "An Improved Bound for Plane Covering
   Paths", arXiv:2507.06477, https://arxiv.org/abs/2507.06477. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plane Covering Paths: Core Definitions and Path Operations

Core definitions for the formalization of *An Improved Bound for Plane Covering Paths*
(Akitaya et al., `arXiv:2507.06477`, Section 1–2): polygonal paths in `EuclideanSpace ℝ (Fin 2)`,
non-crossing (plane) polygonal paths, covering predicates, the extremal function `π(n)`
(`planeCoveringNumber`), path concatenation, reversal, affine-equivalence transport, and slab
concatenation.

## Main definitions

- `Papers.arxiv_2507_06477.SegmentsNoncrossing`: two closed segments in `ℝ²` intersect only at
  common endpoints.
- `Papers.arxiv_2507_06477.PolygonalPath`: a finite polygonal path in `ℝ²` specified by a
  nonempty list of vertices `[v₀, v₁, …, v_k]` with `numSegments = k`.
- `Papers.arxiv_2507_06477.PolygonalPath.support`: the union of all straight-line segments of a
  polygonal path.
- `Papers.arxiv_2507_06477.PolygonalPath.Covers`: every point of a finite set `P` lies on some
  segment of the path.
- `Papers.arxiv_2507_06477.PolygonalPath.IsNoncrossing`: pairwise distinct vertices (`Nodup`) and
  pairwise `SegmentsNoncrossing` segments.
- `Papers.arxiv_2507_06477.planeCoveringNumber`: the minimum `k` such that every `n`-point set
  in the plane admits a non-crossing covering path with at most `k` segments (`π(n)`).
- `Papers.arxiv_2507_06477.PolygonalPath.concat`, `reverse`, `mapAffine`: path combinators.

## Main results

- `PolygonalPath.isNoncrossing_mapAffine`, `PolygonalPath.covers_mapAffine`: affine equivalences
  preserve non-crossing covering paths.
- `PolygonalPath.isNoncrossing_reverse`, `PolygonalPath.covers_reverse`: path reversal preserves
  non-crossing covering paths.
- `PolygonalPath.isNoncrossing_concat_of_slab`: concatenating a path strictly left of `x = l' 0`
  (ending at `l'`) with a slab path strictly right of `x = l' 0` (starting at `l'`) preserves
  non-crossing.
-/

public section

namespace Papers.arxiv_2507_06477

open EuclideanGeometry

/-- Two points in `EuclideanSpace ℝ (Fin 2)` are equal iff both coordinates match. -/
theorem point2_ext_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Two planar line segments `segment ℝ u₁ v₁` and `segment ℝ u₂ v₂` are non-crossing if every
point in their intersection is a common endpoint of both segments. -/
def SegmentsNoncrossing (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ {u₁, v₁} ∩ {u₂, v₂}

/-- Characterization of `SegmentsNoncrossing`. -/
theorem segmentsNoncrossing_iff {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ ↔
      segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ {u₁, v₁} ∩ {u₂, v₂} := by
  rfl

/-- `SegmentsNoncrossing` is symmetric in the two segments. -/
theorem SegmentsNoncrossing.symm {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing u₂ v₂ u₁ v₁ := by
  rw [segmentsNoncrossing_iff, Set.inter_comm, Set.inter_comm {u₂, v₂}]
  exact h

/-- Reversing the endpoints of the first segment preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.swap_left {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing v₁ u₁ u₂ v₂ := by
  have hpair : ({v₁, u₁} : Set (EuclideanSpace ℝ (Fin 2))) = {u₁, v₁} := by
    ext x; simp [or_comm]
  rw [segmentsNoncrossing_iff, segment_symm, hpair]
  exact h

/-- Reversing the endpoints of the second segment preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.swap_right {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing u₁ v₁ v₂ u₂ :=
  h.symm.swap_left.symm

/-- Two disjoint segments are non-crossing. -/
theorem segmentsNoncrossing_of_disjoint {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : Disjoint (segment ℝ u₁ v₁) (segment ℝ u₂ v₂)) :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  intro p hp
  exact False.elim (Set.disjoint_left.mp h hp.1 hp.2)

/-- Linear functional bounds along a closed segment. -/
theorem linearFunctional_mem_segment_bounds
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    {u v p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ segment ℝ u v) :
    min (f u) (f v) ≤ f p ∧ f p ≤ max (f u) (f v) := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  constructor
  · have h1 : a * min (f u) (f v) ≤ a * f u := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    have h2 : b * min (f u) (f v) ≤ b * f v := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
    have h3 : (a + b) * min (f u) (f v) = min (f u) (f v) := by rw [hab, one_mul]
    linarith [add_mul a b (min (f u) (f v))]
  · have h1 : a * f u ≤ a * max (f u) (f v) := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * f v ≤ b * max (f u) (f v) := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    have h3 : (a + b) * max (f u) (f v) = max (f u) (f v) := by rw [hab, one_mul]
    linarith [add_mul a b (max (f u) (f v))]

/-- Two segments strictly separated by a real linear functional are disjoint and non-crossing. -/
theorem segmentsNoncrossing_of_linearFunctional_lt
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (h : max (f u₁) (f v₁) < min (f u₂) (f v₂)) :
    Disjoint (segment ℝ u₁ v₁) (segment ℝ u₂ v₂) ∧ SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  have hdisj : Disjoint (segment ℝ u₁ v₁) (segment ℝ u₂ v₂) := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (linearFunctional_mem_segment_bounds f hp₁).2
    have h2 := (linearFunctional_mem_segment_bounds f hp₂).1
    linarith
  exact ⟨hdisj, segmentsNoncrossing_of_disjoint hdisj⟩

/-- Two segments sharing an endpoint `u₁` on opposite sides of a linear functional level set
intersect only at `{u₁}` and are non-crossing. -/
theorem segmentsNoncrossing_of_linearFunctional_lt_shared
    {u₁ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hv₁ : f v₁ < f u₁) (hv₂ : f u₁ < f v₂) :
    segment ℝ u₁ v₁ ∩ segment ℝ u₁ v₂ = {u₁} ∧ SegmentsNoncrossing u₁ v₁ u₁ v₂ := by
  have heq : segment ℝ u₁ v₁ ∩ segment ℝ u₁ v₂ = {u₁} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a₁, b₁, _, _, hab₁, rfl⟩, ⟨a₂, b₂, _, _, hab₂, hp₂⟩⟩
      have hf₁ : f (a₁ • u₁ + b₁ • v₁) = f u₁ - b₁ * (f u₁ - f v₁) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          show a₁ = 1 - b₁ by linarith]; ring
      have hf₂ : f (a₂ • u₁ + b₂ • v₂) = f u₁ + b₂ * (f v₂ - f u₁) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          show a₂ = 1 - b₂ by linarith]; ring
      have hfeq : f (a₁ • u₁ + b₁ • v₁) = f (a₂ • u₁ + b₂ • v₂) := congrArg f hp₂.symm
      have hb₁_zero : b₁ = 0 := by
        have hmul : b₁ * (f u₁ - f v₁) = 0 := by nlinarith [sub_pos.mpr hv₁, sub_pos.mpr hv₂]
        exact (mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hv₁).ne'
      rw [show a₁ = 1 by linarith, hb₁_zero, one_smul, zero_smul, add_zero]
    · intro hp; rw [hp]
      exact ⟨left_mem_segment ℝ u₁ v₁, left_mem_segment ℝ u₁ v₂⟩
  refine ⟨heq, fun p hp ↦ ?_⟩
  have hpu : p = u₁ := by simpa [heq] using hp
  simp [hpu]

/-- Two segments sharing an endpoint `u` whose endpoints have nonzero `planarCross` intersect only
at `{u}` and are non-crossing. -/
theorem segmentsNoncrossing_of_planarCross_shared
    {u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hcross : planarCross (v₁ - u) (v₂ - u) ≠ 0) :
    segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} ∧ SegmentsNoncrossing u v₁ u v₂ := by
  have heq : segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a₁, b₁, _, _, hab₁, rfl⟩, ⟨a₂, b₂, _, _, hab₂, hp₂⟩⟩
      have hv : b₁ • (v₁ - u) = b₂ • (v₂ - u) := by
        rw [show a₁ = 1 - b₁ by linarith, show a₂ = 1 - b₂ by linarith] at hp₂
        have hdiff : ((1 - b₁) • u + b₁ • v₁) - u = ((1 - b₂) • u + b₂ • v₂) - u :=
          congrArg (· - u) hp₂.symm
        calc
          b₁ • (v₁ - u) = ((1 - b₁) • u + b₁ • v₁) - u := by module
          _ = ((1 - b₂) • u + b₂ • v₂) - u := hdiff
          _ = b₂ • (v₂ - u) := by module
      have hc := congrArg (fun z ↦ planarCross z (v₂ - u)) hv
      rw [planarCross_smul_left, planarCross_smul_left, planarCross_self, mul_zero] at hc
      have hb₁ : b₁ = 0 := (mul_eq_zero.mp hc).resolve_right hcross
      rw [show a₁ = 1 by linarith, hb₁, one_smul, zero_smul, add_zero]
    · intro hp; rw [hp]
      exact ⟨left_mem_segment ℝ u v₁, left_mem_segment ℝ u v₂⟩
  refine ⟨heq, fun p hp ↦ ?_⟩
  have hpu : p = u := by simpa [heq] using hp
  simp [hpu]

/-- A finite polygonal path in the Euclidean plane `ℝ²`, represented by its nonempty ordered list of
vertices `[v₀, v₁, …, v_k]` and `k = verts.length - 1` consecutive straight-line segments. -/
@[ext]
structure PolygonalPath where
  /-- The ordered list of vertices `[v₀, v₁, …, v_k]` of the path. -/
  verts : List (EuclideanSpace ℝ (Fin 2))
  /-- A polygonal path has at least one vertex. -/
  verts_nonempty : verts ≠ []

namespace PolygonalPath

/-- Number of straight-line segments (links) of the polygonal path. -/
def numSegments (γ : PolygonalPath) : ℕ :=
  γ.verts.length - 1

@[simp]
theorem numSegments_mk (vs : List (EuclideanSpace ℝ (Fin 2))) (hne : vs ≠ []) :
    (PolygonalPath.mk vs hne).numSegments = vs.length - 1 := by rfl

/-- The number of vertices equals `numSegments + 1`. -/
theorem length_verts (γ : PolygonalPath) : γ.verts.length = γ.numSegments + 1 := by
  have hpos : 0 < γ.verts.length := List.length_pos_of_ne_nil γ.verts_nonempty
  simp only [numSegments]; omega

/-- Access vertex `i` (`i < γ.verts.length`). -/
def vertexAt (γ : PolygonalPath) (i : ℕ) (hi : i < γ.verts.length) : EuclideanSpace ℝ (Fin 2) :=
  γ.verts[i]

/-- The starting vertex `v₀` of a polygonal path. -/
def firstVertex (γ : PolygonalPath) : EuclideanSpace ℝ (Fin 2) :=
  γ.verts.head γ.verts_nonempty

@[simp]
theorem firstVertex_mk (vs : List (EuclideanSpace ℝ (Fin 2))) (hne : vs ≠ []) :
    (PolygonalPath.mk vs hne).firstVertex = vs.head hne := by rfl

/-- The ending vertex `v_k` of a polygonal path. -/
def lastVertex (γ : PolygonalPath) : EuclideanSpace ℝ (Fin 2) :=
  γ.verts.getLast γ.verts_nonempty

@[simp]
theorem lastVertex_mk (vs : List (EuclideanSpace ℝ (Fin 2))) (hne : vs ≠ []) :
    (PolygonalPath.mk vs hne).lastVertex = vs.getLast hne := by rfl

theorem firstVertex_eq_getElem (γ : PolygonalPath) :
    γ.firstVertex = γ.verts[0]'(List.length_pos_of_ne_nil γ.verts_nonempty) := by
  simp [firstVertex, List.head_eq_getElem]

theorem lastVertex_eq_getElem (γ : PolygonalPath) :
    γ.lastVertex = γ.verts[γ.numSegments]'(by have := γ.length_verts; omega) := by
  simp [lastVertex, List.getLast_eq_getElem, numSegments]

/-- The `i`-th closed straight-line segment of a polygonal path (for `i < γ.numSegments`). -/
def segmentAt (γ : PolygonalPath) (i : ℕ) (hi : i < γ.numSegments) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (γ.verts[i]'(by have := γ.length_verts; omega))
    (γ.verts[i + 1]'(by have := γ.length_verts; omega))

/-- The geometric support of a polygonal path: the union of its closed straight-line segments. -/
def support (γ : PolygonalPath) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | ∃ (i : ℕ) (hi : i < γ.numSegments), p ∈ γ.segmentAt i hi }

/-- Membership in `γ.support` means membership in one of its segments. -/
theorem mem_support_iff {γ : PolygonalPath} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ γ.support ↔
      ∃ (i : ℕ) (hi : i < γ.numSegments),
        p ∈ segment ℝ (γ.verts[i]'(by have := γ.length_verts; omega))
          (γ.verts[i + 1]'(by have := γ.length_verts; omega)) := by
  rfl

/-- A polygonal path covers a finite set `P` of points in the plane if every point of `P` lies on
some straight-line segment of the path. -/
def Covers (γ : PolygonalPath) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ P, p ∈ γ.support

/-- Characterization of `PolygonalPath.Covers`. -/
theorem covers_iff {γ : PolygonalPath} {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    γ.Covers P ↔ ∀ p ∈ P, p ∈ γ.support := by
  rfl

/-- A polygonal path is plane (non-crossing) if its vertices are pairwise distinct (`Nodup`) and
every pair of distinct segments intersects only at a common endpoint. In particular, every segment
is non-degenerate, consecutive segments meet only at their shared vertex, and non-consecutive
segments are disjoint. -/
def IsNoncrossing (γ : PolygonalPath) : Prop :=
  γ.verts.Nodup ∧
    ∀ (i j : ℕ) (hi : i < γ.numSegments) (hj : j < γ.numSegments), i ≠ j →
      SegmentsNoncrossing
        (γ.verts[i]'(by have := γ.length_verts; omega))
        (γ.verts[i + 1]'(by have := γ.length_verts; omega))
        (γ.verts[j]'(by have := γ.length_verts; omega))
        (γ.verts[j + 1]'(by have := γ.length_verts; omega))

/-- Characterization of `PolygonalPath.IsNoncrossing`. -/
theorem isNoncrossing_iff {γ : PolygonalPath} :
    γ.IsNoncrossing ↔
      γ.verts.Nodup ∧
      ∀ (i j : ℕ) (hi : i < γ.numSegments) (hj : j < γ.numSegments), i ≠ j →
        SegmentsNoncrossing
          (γ.verts[i]'(by have := γ.length_verts; omega))
          (γ.verts[i + 1]'(by have := γ.length_verts; omega))
          (γ.verts[j]'(by have := γ.length_verts; omega))
          (γ.verts[j + 1]'(by have := γ.length_verts; omega)) := by
  rfl

/-- A 0-segment polygonal path consisting of a single vertex `p`. -/
def single (p : EuclideanSpace ℝ (Fin 2)) : PolygonalPath where
  verts := [p]
  verts_nonempty := List.cons_ne_nil _ _

@[simp]
theorem verts_single (p : EuclideanSpace ℝ (Fin 2)) : (single p).verts = [p] := by rfl

@[simp]
theorem numSegments_single (p : EuclideanSpace ℝ (Fin 2)) : (single p).numSegments = 0 := by
  simp [numSegments, single]

@[simp]
theorem firstVertex_single (p : EuclideanSpace ℝ (Fin 2)) : (single p).firstVertex = p := by
  simp [firstVertex, single]

@[simp]
theorem lastVertex_single (p : EuclideanSpace ℝ (Fin 2)) : (single p).lastVertex = p := by
  simp [lastVertex, single]

/-- Every 0-segment path is non-crossing. -/
theorem isNoncrossing_single (p : EuclideanSpace ℝ (Fin 2)) : (single p).IsNoncrossing := by
  refine ⟨by simp [single], fun i _ hi _ _ ↦ ?_⟩
  simp [numSegments, single] at hi

/-- A 1-segment polygonal path from `a` to `b`. -/
def ofSegment (a b : EuclideanSpace ℝ (Fin 2)) : PolygonalPath where
  verts := [a, b]
  verts_nonempty := List.cons_ne_nil _ _

@[simp]
theorem verts_ofSegment (a b : EuclideanSpace ℝ (Fin 2)) : (ofSegment a b).verts = [a, b] := by rfl

@[simp]
theorem numSegments_ofSegment (a b : EuclideanSpace ℝ (Fin 2)) :
    (ofSegment a b).numSegments = 1 := by
  simp [numSegments, ofSegment]

@[simp]
theorem firstVertex_ofSegment (a b : EuclideanSpace ℝ (Fin 2)) :
    (ofSegment a b).firstVertex = a := by
  simp [firstVertex, ofSegment]

@[simp]
theorem lastVertex_ofSegment (a b : EuclideanSpace ℝ (Fin 2)) :
    (ofSegment a b).lastVertex = b := by
  simp [lastVertex, ofSegment]

/-- A 1-segment path with distinct endpoints is non-crossing. -/
theorem isNoncrossing_ofSegment {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (ofSegment a b).IsNoncrossing := by
  refine ⟨by simp [ofSegment, hab], fun i j hi hj hij ↦ ?_⟩
  simp only [numSegments_ofSegment] at hi hj
  omega

/-- A point on `segment ℝ a b` lies in the support of `ofSegment a b`. -/
theorem mem_support_ofSegment {a b p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ segment ℝ a b) :
    p ∈ (ofSegment a b).support := by
  rw [mem_support_iff]
  exact ⟨0, by simp, hp⟩

/-- Every vertex of a path with at least one segment belongs to its support. -/
theorem vertex_mem_support {γ : PolygonalPath} (hpos : 0 < γ.numSegments)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ γ.verts) : p ∈ γ.support := by
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨k, hk, rfl⟩
  rw [mem_support_iff]
  have hlen := γ.length_verts
  by_cases hlt : k < γ.numSegments
  · exact ⟨k, hlt, left_mem_segment ℝ _ _⟩
  · have hkeq : k = γ.numSegments := by omega
    refine ⟨γ.numSegments - 1, by omega, ?_⟩
    have hidx : γ.numSegments - 1 + 1 = k := by omega
    simpa [hidx] using right_mem_segment ℝ
      (γ.verts[γ.numSegments - 1]'(by omega)) (γ.verts[k]'hk)

/-- Apply an affine equivalence of the plane to every vertex of a polygonal path. -/
def mapAffine (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (γ : PolygonalPath) : PolygonalPath where
  verts := γ.verts.map f
  verts_nonempty := by simp [γ.verts_nonempty]

@[simp]
theorem verts_mapAffine (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (γ : PolygonalPath) : (γ.mapAffine f).verts = γ.verts.map f := by rfl

@[simp]
theorem numSegments_mapAffine (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (γ : PolygonalPath) : (γ.mapAffine f).numSegments = γ.numSegments := by
  simp [numSegments, mapAffine]

@[simp]
theorem firstVertex_mapAffine (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (γ : PolygonalPath) : (γ.mapAffine f).firstVertex = f γ.firstVertex := by
  simp [firstVertex, mapAffine, List.head_map]

@[simp]
theorem lastVertex_mapAffine (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (γ : PolygonalPath) : (γ.mapAffine f).lastVertex = f γ.lastVertex := by
  simp [lastVertex, mapAffine, List.getLast_map]

/-- An affine equivalence maps `segment ℝ a b` onto `segment ℝ (f a) (f b)`. -/
theorem image_segment_affineEquiv
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b : EuclideanSpace ℝ (Fin 2)) :
    f '' segment ℝ a b = segment ℝ (f a) (f b) := by
  ext y
  constructor
  · rintro ⟨x, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have hmap := AffineMap.apply_lineMap (f.toAffineMap) a b t
    have hs' : s = 1 - t := by linarith
    subst hs'
    simpa [AffineMap.lineMap_apply_module] using hmap.symm
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
    have hmap := AffineMap.apply_lineMap (f.toAffineMap) a b t
    have hs' : s = 1 - t := by linarith
    subst hs'
    simpa [AffineMap.lineMap_apply_module] using hmap

/-- `p ∈ segment ℝ a b` iff `f p ∈ segment ℝ (f a) (f b)` for an affine equivalence `f`. -/
theorem mem_segment_affineEquiv_iff
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {a b p : EuclideanSpace ℝ (Fin 2)} :
    f p ∈ segment ℝ (f a) (f b) ↔ p ∈ segment ℝ a b := by
  rw [← image_segment_affineEquiv]
  exact f.injective.mem_set_image

/-- Support of `γ.mapAffine f` is the image of `γ.support` under `f`. -/
theorem mem_support_mapAffine_iff
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {γ : PolygonalPath} {p : EuclideanSpace ℝ (Fin 2)} :
    f p ∈ (γ.mapAffine f).support ↔ p ∈ γ.support := by
  simp only [mem_support_iff, numSegments_mapAffine, verts_mapAffine, List.getElem_map,
    mem_segment_affineEquiv_iff]

/-- An affine equivalence preserves `SegmentsNoncrossing`. -/
theorem segmentsNoncrossing_mapAffine
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) :
    SegmentsNoncrossing (f u₁) (f v₁) (f u₂) (f v₂) := by
  rw [segmentsNoncrossing_iff] at h ⊢
  intro y ⟨hy₁, hy₂⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  have hx₁ : x ∈ segment ℝ u₁ v₁ := (mem_segment_affineEquiv_iff f).mp hy₁
  have hx₂ : x ∈ segment ℝ u₂ v₂ := (mem_segment_affineEquiv_iff f).mp hy₂
  have hx := h ⟨hx₁, hx₂⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  constructor
  · rcases hx.1 with rfl | rfl <;> simp
  · rcases hx.2 with rfl | rfl <;> simp

/-- Affine equivalences preserve non-crossing polygonal paths. -/
theorem isNoncrossing_mapAffine
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {γ : PolygonalPath} (hγ : γ.IsNoncrossing) :
    (γ.mapAffine f).IsNoncrossing := by
  refine ⟨hγ.1.map f.injective, fun i j hi hj hij ↦ ?_⟩
  simp only [verts_mapAffine, List.getElem_map]
  exact segmentsNoncrossing_mapAffine f
    (hγ.2 i j (by simpa using hi) (by simpa using hj) hij)

/-- Affine equivalences preserve covering of finite point sets (under `Finset.image`). -/
theorem covers_mapAffine
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {γ : PolygonalPath} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : γ.Covers P) :
    (γ.mapAffine f).Covers (P.image f) := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  exact (mem_support_mapAffine_iff f).mpr (hcov p hp)

/-- Reverse the vertex order of a polygonal path. -/
def reverse (γ : PolygonalPath) : PolygonalPath where
  verts := γ.verts.reverse
  verts_nonempty := by simp [γ.verts_nonempty]

@[simp]
theorem verts_reverse (γ : PolygonalPath) : γ.reverse.verts = γ.verts.reverse := by rfl

@[simp]
theorem numSegments_reverse (γ : PolygonalPath) : γ.reverse.numSegments = γ.numSegments := by
  simp [numSegments, reverse]

@[simp]
theorem firstVertex_reverse (γ : PolygonalPath) : γ.reverse.firstVertex = γ.lastVertex := by
  simp [firstVertex, lastVertex, reverse]

@[simp]
theorem lastVertex_reverse (γ : PolygonalPath) : γ.reverse.lastVertex = γ.firstVertex := by
  simp [firstVertex, lastVertex, reverse]

/-- Reversing a polygonal path preserves its geometric support. -/
theorem support_reverse (γ : PolygonalPath) : γ.reverse.support = γ.support := by
  ext p
  simp only [mem_support_iff, numSegments_reverse, verts_reverse, List.getElem_reverse]
  have hlen := γ.length_verts
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨γ.numSegments - 1 - i, by omega, ?_⟩
    have h1 : γ.verts.length - 1 - i = γ.numSegments - 1 - i + 1 := by omega
    have h2 : γ.verts.length - 1 - (i + 1) = γ.numSegments - 1 - i := by omega
    rw [segment_symm] at hp
    simpa only [h1, h2] using hp
  · rintro ⟨i, hi, hp⟩
    refine ⟨γ.numSegments - 1 - i, by omega, ?_⟩
    have h1 : γ.verts.length - 1 - (γ.numSegments - 1 - i) = i + 1 := by omega
    have h2 : γ.verts.length - 1 - (γ.numSegments - 1 - i + 1) = i := by omega
    rw [segment_symm]
    simpa only [h1, h2] using hp

/-- Reversing a polygonal path preserves `Covers`. -/
theorem covers_reverse {γ : PolygonalPath} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : γ.Covers P) : γ.reverse.Covers P := by
  intro p hp
  rw [support_reverse]
  exact hcov p hp

/-- Reversing a polygonal path preserves `IsNoncrossing`. -/
theorem isNoncrossing_reverse {γ : PolygonalPath} (hγ : γ.IsNoncrossing) :
    γ.reverse.IsNoncrossing := by
  have hlen := γ.length_verts
  refine ⟨List.nodup_reverse.mpr hγ.1, fun i j hi hj hij ↦ ?_⟩
  simp only [numSegments_reverse] at hi hj
  simp only [verts_reverse, List.getElem_reverse]
  have h1 : γ.verts.length - 1 - i = γ.numSegments - 1 - i + 1 := by omega
  have h2 : γ.verts.length - 1 - (i + 1) = γ.numSegments - 1 - i := by omega
  have h3 : γ.verts.length - 1 - j = γ.numSegments - 1 - j + 1 := by omega
  have h4 : γ.verts.length - 1 - (j + 1) = γ.numSegments - 1 - j := by omega
  simpa only [h1, h2, h3, h4] using
    (hγ.2 (γ.numSegments - 1 - i) (γ.numSegments - 1 - j) (by omega) (by omega)
      (by omega)).swap_left.swap_right

/-- Concatenate two polygonal paths `δ` and `γ` along their shared join vertex (`δ.lastVertex`
identified with `γ.firstVertex`). The result has `δ.numSegments + γ.numSegments` segments. -/
def concat (δ γ : PolygonalPath) : PolygonalPath where
  verts := δ.verts ++ γ.verts.tail
  verts_nonempty := by simp [δ.verts_nonempty]

@[simp]
theorem verts_concat (δ γ : PolygonalPath) : (δ.concat γ).verts = δ.verts ++ γ.verts.tail := by
  rfl

@[simp]
theorem numSegments_concat (δ γ : PolygonalPath) :
    (δ.concat γ).numSegments = δ.numSegments + γ.numSegments := by
  have hδ := δ.length_verts
  have hγ := γ.length_verts
  simp only [numSegments, concat, List.length_append, List.length_tail]
  omega

@[simp]
theorem firstVertex_concat (δ γ : PolygonalPath) :
    (δ.concat γ).firstVertex = δ.firstVertex := by
  simp [firstVertex, concat, List.head_append_of_ne_nil δ.verts_nonempty]

/-- The final vertex of `δ.concat γ` equals `γ.lastVertex` when `δ.lastVertex = γ.firstVertex`. -/
theorem lastVertex_concat {δ γ : PolygonalPath} (hjoin : δ.lastVertex = γ.firstVertex) :
    (δ.concat γ).lastVertex = γ.lastVertex := by
  cases hγ : γ.verts with
  | nil => exact (γ.verts_nonempty hγ).elim
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [lastVertex, firstVertex, hγ, List.head_cons, List.getLast_singleton] at hjoin ⊢
      simpa [concat, hγ] using hjoin
    | cons y ys =>
      simp only [lastVertex, concat, hγ, List.tail_cons]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp

/-- Indexing into `(δ.concat γ).verts` on the prefix `i ≤ δ.numSegments`. -/
theorem getElem_concat_left (δ γ : PolygonalPath) {i : ℕ} (hi : i ≤ δ.numSegments) :
    (δ.concat γ).verts[i]'(by
      have h1 := δ.length_verts
      have h2 := (δ.concat γ).length_verts
      rw [numSegments_concat] at h2
      omega) =
      δ.verts[i]'(by have := δ.length_verts; omega) := by
  have hδ := δ.length_verts
  simp only [verts_concat]
  exact List.getElem_append_left (by omega)

/-- Indexing into `(δ.concat γ).verts` on the suffix `δ.numSegments ≤ i` when the join matches. -/
theorem getElem_concat_right {δ γ : PolygonalPath} (hjoin : δ.lastVertex = γ.firstVertex)
    {i : ℕ} (hi : δ.numSegments ≤ i) (hlt : i < (δ.concat γ).verts.length) :
    (δ.concat γ).verts[i]'hlt = γ.verts[i - δ.numSegments]'(by
      have h1 := δ.length_verts; have h2 := γ.length_verts
      have h3 := (δ.concat γ).length_verts; rw [numSegments_concat] at h3; omega) := by
  have hδ := δ.length_verts
  have hγ := γ.length_verts
  by_cases heq : i = δ.numSegments
  · subst heq
    rw [getElem_concat_left δ γ le_rfl]
    have hlast : δ.verts[δ.numSegments]'(by omega) = δ.lastVertex :=
      δ.lastVertex_eq_getElem.symm
    have hfirst : γ.verts[0]'(by omega) = γ.firstVertex :=
      γ.firstVertex_eq_getElem.symm
    simpa [Nat.sub_self, hlast, hfirst] using hjoin
  · simp only [verts_concat]
    rw [List.getElem_append_right (by omega)]
    rw [List.getElem_tail]
    congr 1; omega

/-- The support of `δ.concat γ` is the union of the supports of `δ` and `γ`. -/
theorem support_concat {δ γ : PolygonalPath} (hjoin : δ.lastVertex = γ.firstVertex) :
    (δ.concat γ).support = δ.support ∪ γ.support := by
  ext p
  simp only [mem_support_iff, numSegments_concat, Set.mem_union]
  have hδ := δ.length_verts
  have hγ := γ.length_verts
  have hc := (δ.concat γ).length_verts
  rw [numSegments_concat] at hc
  constructor
  · rintro ⟨i, hi, hp⟩
    by_cases hlt : i < δ.numSegments
    · left
      refine ⟨i, hlt, ?_⟩
      rwa [getElem_concat_left δ γ (by omega), getElem_concat_left δ γ (by omega)] at hp
    · right
      refine ⟨i - δ.numSegments, by omega, ?_⟩
      rw [getElem_concat_right hjoin (by omega) (by omega),
        getElem_concat_right hjoin (by omega) (by omega)] at hp
      have hidx : i + 1 - δ.numSegments = i - δ.numSegments + 1 := by omega
      simpa only [hidx] using hp
  · rintro (⟨i, hi, hp⟩ | ⟨j, hj, hp⟩)
    · refine ⟨i, by omega, ?_⟩
      rw [getElem_concat_left δ γ (by omega), getElem_concat_left δ γ (by omega)]
      exact hp
    · refine ⟨δ.numSegments + j, by omega, ?_⟩
      rw [getElem_concat_right hjoin (by omega) (by omega),
        getElem_concat_right hjoin (by omega) (by omega)]
      have h1 : δ.numSegments + j - δ.numSegments = j := by omega
      have h2 : δ.numSegments + j + 1 - δ.numSegments = j + 1 := by omega
      simpa only [h1, h2] using hp

/-- The `x`-coordinate linear functional on `EuclideanSpace ℝ (Fin 2)`. -/
def xCoordLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := p 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem xCoordLin_apply (p : EuclideanSpace ℝ (Fin 2)) : xCoordLin p = p 0 := by rfl

/-- Slab concatenation lemma: if `δ` is non-crossing with all non-final vertices strictly left of
`l' 0` and `lastVertex = l'`, and `γ` is non-crossing with `firstVertex = l'` and all non-initial
vertices strictly right of `l' 0`, then `δ.concat γ` is non-crossing. -/
theorem isNoncrossing_concat_of_slab {δ γ : PolygonalPath}
    {l' : EuclideanSpace ℝ (Fin 2)}
    (hδ : δ.IsNoncrossing) (hγ : γ.IsNoncrossing)
    (hδ_last : δ.lastVertex = l') (hγ_first : γ.firstVertex = l')
    (hδ_left : ∀ (i : ℕ) (hi : i < δ.numSegments),
      (δ.verts[i]'(by have := δ.length_verts; omega)) 0 < l' 0)
    (hγ_right : ∀ (j : ℕ), 0 < j → ∀ (hjl : j < γ.verts.length),
      l' 0 < (γ.verts[j]'hjl) 0) :
    (δ.concat γ).IsNoncrossing := by
  have hjoin : δ.lastVertex = γ.firstVertex := hδ_last.trans hγ_first.symm
  have hδl := δ.length_verts
  have hγl := γ.length_verts
  have hcl := (δ.concat γ).length_verts
  rw [numSegments_concat] at hcl
  refine ⟨?_, ?_⟩
  · -- `Nodup` of `δ.verts ++ γ.verts.tail`
    rw [verts_concat, List.nodup_append]
    refine ⟨hδ.1, hγ.1.sublist (List.tail_sublist _), fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_iff_getElem] at ha hb
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb with ⟨j, hj, rfl⟩
    have ha_le : (δ.verts[i]'hi) 0 ≤ l' 0 := by
      by_cases hlt : i < δ.numSegments
      · exact (hδ_left i hlt).le
      · have heq : i = δ.numSegments := by omega
        subst heq
        rw [← δ.lastVertex_eq_getElem, hδ_last]
    have hb_gt : l' 0 < (γ.verts.tail[j]'hj) 0 := by
      rw [List.getElem_tail]
      exact hγ_right (j + 1) (by omega) (by rw [List.length_tail] at hj; omega)
    linarith [congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hab]
  · -- Pairwise segment non-crossing
    have hcross : ∀ (i j : ℕ) (hi : i < δ.numSegments)
        (hj : δ.numSegments ≤ j) (hjl : j < δ.numSegments + γ.numSegments),
        SegmentsNoncrossing
          ((δ.concat γ).verts[i]'(by omega))
          ((δ.concat γ).verts[i + 1]'(by omega))
          ((δ.concat γ).verts[j]'(by omega))
          ((δ.concat γ).verts[j + 1]'(by omega)) := by
      intro i j hi hj hjl
      rw [getElem_concat_left δ γ (by omega), getElem_concat_left δ γ (by omega),
        getElem_concat_right hjoin (by omega) (by omega),
        getElem_concat_right hjoin (by omega) (by omega)]
      by_cases hi_last : i + 1 < δ.numSegments
      · have h1 := hδ_left i hi
        have h2 := hδ_left (i + 1) hi_last
        have h3 : l' 0 ≤ (γ.verts[j - δ.numSegments]'(by omega)) 0 := by
          by_cases h0 : j = δ.numSegments
          · subst h0
            simp only [Nat.sub_self]
            rw [← γ.firstVertex_eq_getElem, hγ_first]
          · exact (hγ_right (j - δ.numSegments) (by omega) (by omega)).le
        have h4 := hγ_right (j + 1 - δ.numSegments) (by omega) (by omega)
        exact (segmentsNoncrossing_of_linearFunctional_lt xCoordLin (by
          simp only [xCoordLin_apply, max_lt_iff, lt_min_iff]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).2
      · by_cases hj_first : j = δ.numSegments
        · have hi_eq : i + 1 = δ.numSegments := by omega
          have hj_eq : j - δ.numSegments = 0 := by omega
          have hlast : δ.verts[i + 1]'(by omega) = l' := by
            simp only [hi_eq]; rw [← δ.lastVertex_eq_getElem, hδ_last]
          have hfirst : γ.verts[j - δ.numSegments]'(by omega) = l' := by
            simp only [hj_eq]; rw [← γ.firstVertex_eq_getElem, hγ_first]
          rw [hlast, hfirst]
          exact ((segmentsNoncrossing_of_linearFunctional_lt_shared xCoordLin
            (hδ_left i hi) (hγ_right (j + 1 - δ.numSegments) (by omega) (by omega))).2).swap_left
        · have h1 := hδ_left i hi
          have h2 : (δ.verts[i + 1]'(by omega)) 0 ≤ l' 0 := by
            have hi_eq : i + 1 = δ.numSegments := by omega
            simp only [hi_eq]; rw [← δ.lastVertex_eq_getElem, hδ_last]
          have h3 := hγ_right (j - δ.numSegments) (by omega) (by omega)
          have h4 := hγ_right (j + 1 - δ.numSegments) (by omega) (by omega)
          exact (segmentsNoncrossing_of_linearFunctional_lt xCoordLin (by
            simp only [xCoordLin_apply, max_lt_iff, lt_min_iff]
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).2
    intro i j hi hj hij
    rw [numSegments_concat] at hi hj
    by_cases hi' : i < δ.numSegments <;> by_cases hj' : j < δ.numSegments
    · rw [getElem_concat_left δ γ (by omega), getElem_concat_left δ γ (by omega),
        getElem_concat_left δ γ (by omega), getElem_concat_left δ γ (by omega)]
      exact hδ.2 i j hi' hj' hij
    · exact hcross i j hi' (by omega) hj
    · exact (hcross j i hj' (by omega) hi).symm
    · rw [getElem_concat_right hjoin (by omega) (by omega),
        getElem_concat_right hjoin (by omega) (by omega),
        getElem_concat_right hjoin (by omega) (by omega),
        getElem_concat_right hjoin (by omega) (by omega)]
      have hi1 : i + 1 - δ.numSegments = i - δ.numSegments + 1 := by omega
      have hj1 : j + 1 - δ.numSegments = j - δ.numSegments + 1 := by omega
      simpa only [hi1, hj1] using
        hγ.2 (i - δ.numSegments) (j - δ.numSegments) (by omega) (by omega) (by omega)

end PolygonalPath

/-- The extremal plane covering path number `π(n)` (`main.tex:159`): the minimum `k : ℕ` such that
every set of `n` points in `ℝ²` can be covered by a non-crossing polygonal path with at most `k`
straight-line segments. -/
noncomputable def planeCoveringNumber (n : ℕ) : ℕ :=
  sInf { k : ℕ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
    ∃ γ : PolygonalPath, γ.IsNoncrossing ∧ γ.Covers P ∧ γ.numSegments ≤ k }

/-- Upper bound criterion for `planeCoveringNumber n`. -/
theorem planeCoveringNumber_le_of_forall {n k : ℕ}
    (h : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
      ∃ γ : PolygonalPath, γ.IsNoncrossing ∧ γ.Covers P ∧ γ.numSegments ≤ k) :
    planeCoveringNumber n ≤ k :=
  Nat.sInf_le h

/-- Lower bound criterion for `planeCoveringNumber n`: if some `n`-point set requires at least `k`
segments for any non-crossing covering path, then `k ≤ planeCoveringNumber n`. -/
theorem le_planeCoveringNumber_of_exists {n k : ℕ}
    (hne : { m : ℕ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
      ∃ γ : PolygonalPath, γ.IsNoncrossing ∧ γ.Covers P ∧ γ.numSegments ≤ m }.Nonempty)
    (h : ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧
      ∀ γ : PolygonalPath, γ.IsNoncrossing → γ.Covers P → k ≤ γ.numSegments) :
    k ≤ planeCoveringNumber n := by
  refine le_csInf hne fun m hm ↦ ?_
  rcases h with ⟨P, hcard, hlb⟩
  rcases hm P hcard with ⟨γ, hnc, hcov, hle⟩
  exact (hlb γ hnc hcov).trans hle

private noncomputable def reflectXLinear :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := planarPoint (-p 0) (p 1)
  map_add' a b := point2_ext_iff.mpr ⟨by simp; ring, by simp⟩
  map_smul' c a := point2_ext_iff.mpr ⟨by simp, by simp⟩

private theorem reflectXLinear_comp : reflectXLinear.comp reflectXLinear = LinearMap.id :=
  LinearMap.ext fun p ↦ point2_ext_iff.mpr ⟨by simp [reflectXLinear], by simp [reflectXLinear]⟩

/-- Horizontal reflection `(x, y) ↦ (-x, y)` as an affine equivalence of `ℝ²`. -/
noncomputable def reflectXEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap reflectXLinear reflectXLinear
    reflectXLinear_comp reflectXLinear_comp).toAffineEquiv

@[simp]
theorem reflectXEquiv_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXEquiv p 0 = -p 0 := by
  simp [reflectXEquiv, reflectXLinear]

@[simp]
theorem reflectXEquiv_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXEquiv p 1 = p 1 := by
  simp [reflectXEquiv, reflectXLinear]

@[simp]
theorem reflectXEquiv_invol (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXEquiv (reflectXEquiv p) = p :=
  point2_ext_iff.mpr ⟨by simp, by simp⟩

@[simp]
theorem reflectXEquiv_symm : reflectXEquiv.symm = reflectXEquiv := by
  refine AffineEquiv.ext fun p ↦ ?_
  exact reflectXEquiv.injective (by simp)

private noncomputable def reflectYLinear :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := planarPoint (p 0) (-p 1)
  map_add' a b := point2_ext_iff.mpr ⟨by simp, by simp; ring⟩
  map_smul' c a := point2_ext_iff.mpr ⟨by simp, by simp⟩

private theorem reflectYLinear_comp : reflectYLinear.comp reflectYLinear = LinearMap.id :=
  LinearMap.ext fun p ↦ point2_ext_iff.mpr ⟨by simp [reflectYLinear], by simp [reflectYLinear]⟩

/-- Vertical reflection `(x, y) ↦ (x, -y)` as an affine equivalence of `ℝ²`. -/
noncomputable def reflectYEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap reflectYLinear reflectYLinear
    reflectYLinear_comp reflectYLinear_comp).toAffineEquiv

@[simp]
theorem reflectYEquiv_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    reflectYEquiv p 0 = p 0 := by
  simp [reflectYEquiv, reflectYLinear]

@[simp]
theorem reflectYEquiv_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    reflectYEquiv p 1 = -p 1 := by
  simp [reflectYEquiv, reflectYLinear]

@[simp]
theorem reflectYEquiv_invol (p : EuclideanSpace ℝ (Fin 2)) :
    reflectYEquiv (reflectYEquiv p) = p :=
  point2_ext_iff.mpr ⟨by simp, by simp⟩

@[simp]
theorem reflectYEquiv_symm : reflectYEquiv.symm = reflectYEquiv := by
  refine AffineEquiv.ext fun p ↦ ?_
  exact reflectYEquiv.injective (by simp)

end Papers.arxiv_2507_06477
