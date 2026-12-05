module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Koopman, Jordy Aaldering, Bernard
   van Gastel, Sven-Bodo Scholz, "VQhull: a Fast Planar Quickhull", arXiv:2510.09417,
   https://arxiv.org/abs/2510.09417. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Geometry Foundations for VQhull (`arXiv:2510.09417`)

This module formalizes the Euclidean planar geometry primitives used in Section 2.1
(`\label{sec:preliminaries}`, `main.tex:108-181`) and Section 6 (`main.tex:799-831`) of
Koopman, Aaldering, van Gastel, and Scholz, *VQhull: a Fast Planar Quickhull*
(`arXiv:2510.09417`), all proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_09417.Point`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2510_09417.mkPoint`: planar point constructor `(x, y) ↦ (x, y) ∈ ℝ²`.
* `Papers.arxiv_2510_09417.orient`: orientation determinant
  `(p_x - u_x)(q_y - u_y) - (p_y - u_y)(q_x - u_x)` (`main.tex:170, 803`).
* `Papers.arxiv_2510_09417.LeftOf`, `Papers.arxiv_2510_09417.RightOf`: strict half-plane
  membership tests relative to a directed segment `p → q` (`main.tex:167-171`).
* `Papers.arxiv_2510_09417.lineOf`, `Papers.arxiv_2510_09417.distToLine`: canonical affine
  line and Euclidean point-to-line distance via `Metric.infDist`.
* `Papers.arxiv_2510_09417.lexLE`: lexicographic order on planar coordinates.

## Main results

* `Papers.arxiv_2510_09417.distToLine_eq`: exact distance formula
  `d(u, pq) = |orient p u q| / dist p q` for `p ≠ q`.
* `Papers.arxiv_2510_09417.distToLine_gt_iff`: equivalence with the paper's distance comparison
  test `(q_y - p_y)(u_x - u'_x) < (q_x - p_x)(u_y - u'_y)` (`main.tex:172-175`).
* `Papers.arxiv_2510_09417.disjoint_leftOf_of_orient_le`: disjointness of recursive subsets
  `S₁` and `S₂` when `r` maximizes signed distance to `p → q`.
* `Papers.arxiv_2510_09417.mem_convexHull_triangle_of_not_leftOf`: points discarded by
  Quickhull lie in the closed triangle `convexHull ℝ {p, r, q}` (`main.tex:116-120`).
* `Papers.arxiv_2510_09417.triangle_discard_not_mem_extremePoints`: discarded interior/edge
  points are not convex hull vertices (`main.tex:116-118`).
* `Papers.arxiv_2510_09417.mem_extremePoints_convexHull_of_lex_max`: general two-functional
  extreme-point criterion yielding leftmost/rightmost (`main.tex:122-123`) and farthest-point
  (`main.tex:126-127`) hull membership.
-/

public section

namespace Papers.arxiv_2510_09417

open Set

/-- The Euclidean plane `ℝ²` modeled canonically via `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def mkPoint (x y : ℝ) : Point :=
  WithLp.toLp 2 ![x, y]

/-- First (`x`) coordinate of `mkPoint x y`. -/
@[simp]
theorem mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := by rfl

/-- Second (`y`) coordinate of `mkPoint x y`. -/
@[simp]
theorem mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := by rfl

/-- Coordinate extensionality for planar points. -/
theorem point_ext_iff {p q : Point} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Eta reconstruction of a planar point from its coordinates. -/
@[simp]
theorem mkPoint_eta (p : Point) : mkPoint (p 0) (p 1) = p :=
  point_ext_iff.mpr ⟨rfl, rfl⟩

/-- Injectivity of `mkPoint`. -/
theorem mkPoint_inj {x₁ y₁ x₂ y₂ : ℝ} : mkPoint x₁ y₁ = mkPoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simp [point_ext_iff]

/-- Squared Euclidean distance between planar points in coordinates. -/
theorem dist_sq_eq (p q : Point) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Euclidean distance between planar points in coordinates. -/
theorem dist_eq_sqrt (p q : Point) : dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Euclidean norm squared of a planar vector in coordinates. -/
theorem norm_sq_eq (p : Point) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simpa using dist_sq_eq p 0

/-- Real inner product on `Point` in coordinates. -/
theorem inner_eq (p q : Point) : @inner ℝ Point _ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-! ### Planar Orientation and Half-Plane Predicates (`main.tex:167-175, 803`) -/

/-- Planar orientation determinant `(p_x - u_x)(q_y - u_y) - (p_y - u_y)(q_x - u_x)`, positive iff
`u` lies strictly to the left of the directed line `p → q` (`main.tex:170, 803`). -/
def orient (p u q : Point) : ℝ :=
  (p 0 - u 0) * (q 1 - u 1) - (p 1 - u 1) * (q 0 - u 0)

/-- Equivalent cross-product form `(q_x - p_x)(u_y - p_y) - (q_y - p_y)(u_x - p_x)` of `orient`. -/
theorem orient_eq_cross (p u q : Point) :
    orient p u q = (q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0) := by
  unfold orient
  ring

/-- Cyclic invariance of `orient`: `orient p u q = orient u q p`. -/
theorem orient_cyclic (p u q : Point) : orient p u q = orient u q p := by
  unfold orient
  ring

/-- Swapping the outer endpoints negates `orient`. -/
theorem orient_swap_outer (p u q : Point) : orient q u p = -orient p u q := by
  unfold orient
  ring

/-- Swapping the first two arguments negates `orient`. -/
theorem orient_swap_left (p u q : Point) : orient u p q = -orient p u q := by
  unfold orient
  ring

/-- Swapping the last two arguments negates `orient`. -/
theorem orient_swap_right (p u q : Point) : orient p q u = -orient p u q := by
  unfold orient
  ring

@[simp]
theorem orient_self_left (p q : Point) : orient p p q = 0 := by
  unfold orient; ring

@[simp]
theorem orient_self_right (p q : Point) : orient p q q = 0 := by
  unfold orient; ring

@[simp]
theorem orient_self_outer (p u : Point) : orient p u p = 0 := by
  unfold orient; ring

/-- Linearity of `orient p · q` with respect to affine combinations. -/
theorem orient_affine_comb (p q u v : Point) (a b : ℝ) (hab : a + b = 1) :
    orient p (a • u + b • v) q = a * orient p u q + b * orient p v q := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Fundamental Quickhull triangle identity:
`orient p u r + orient r u q = orient p u q - orient p r q`. -/
theorem orient_add_orient (p r q u : Point) :
    orient p u r + orient r u q = orient p u q - orient p r q := by
  unfold orient
  ring

/-- Barycentric sum identity for a planar triangle `(p, r, q)` and point `u`. -/
theorem orient_barycentric_sum (p r q u : Point) :
    orient q u r + orient p u q + orient r u p = orient p r q := by
  unfold orient
  ring

/-- Cramer's rule barycentric representation of `u` relative to `(p, r, q)`. -/
theorem orient_barycentric_smul (p r q u : Point) :
    orient q u r • p + orient p u q • r + orient r u p • q = orient p r q • u := by
  apply point_ext_iff.mpr
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

/-- The linear functional `v ↦ (q_x - p_x) v_y - (q_y - p_y) v_x` representing the linear part of
`orient p · q`. -/
def orientLinear (p q : Point) : Point →ₗ[ℝ] ℝ where
  toFun v := (q 0 - p 0) * v 1 - (q 1 - p 1) * v 0
  map_add' v w := by simp only [PiLp.add_apply]; ring
  map_smul' c v := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Relation between `orient p u q` and the linear functional `orientLinear p q`. -/
theorem orient_eq_orientLinear_sub (p q u : Point) :
    orient p u q = orientLinear p q u - orientLinear p q p := by
  simp only [orient_eq_cross, orientLinear, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Difference of two orientation values via `orientLinear`. -/
theorem orient_sub_orient (p q u u' : Point) :
    orient p u q - orient p u' q = (q 0 - p 0) * (u 1 - u' 1) - (q 1 - p 1) * (u 0 - u' 0) := by
  simp only [orient_eq_cross]
  ring

/-- Point `u` lies strictly to the left of the directed line `p → q` (`main.tex:167-171`). -/
def LeftOf (p q u : Point) : Prop :=
  (p 0 - u 0) * (q 1 - u 1) > (p 1 - u 1) * (q 0 - u 0)

/-- Point `u` lies strictly to the right of the directed line `p → q` (`main.tex:144`). -/
def RightOf (p q u : Point) : Prop :=
  LeftOf q p u

/-- `RightOf p q u` is equivalent to `LeftOf q p u`. -/
theorem rightOf_iff_leftOf_swap {p q u : Point} : RightOf p q u ↔ LeftOf q p u := Iff.rfl

/-- `LeftOf p q u` holds iff `orient p u q > 0`. -/
theorem leftOf_iff_orient_pos {p q u : Point} : LeftOf p q u ↔ 0 < orient p u q := by
  unfold LeftOf orient
  constructor <;> intro h <;> linarith

/-- `RightOf p q u` holds iff `orient p u q < 0`. -/
theorem rightOf_iff_orient_neg {p q u : Point} : RightOf p q u ↔ orient p u q < 0 := by
  rw [RightOf, leftOf_iff_orient_pos, orient_swap_outer]
  constructor <;> intro h <;> linarith

/-- `LeftOf` and `RightOf` are mutually exclusive. -/
theorem not_leftOf_and_rightOf (p q u : Point) : ¬ (LeftOf p q u ∧ RightOf p q u) := by
  rw [leftOf_iff_orient_pos, rightOf_iff_orient_neg]
  rintro ⟨h1, h2⟩
  linarith

/-- Neither endpoint lies strictly to the left of `p → q`. -/
theorem not_leftOf_self_left (p q : Point) : ¬ LeftOf p q p := by
  rw [leftOf_iff_orient_pos, orient_self_left]; exact lt_irrefl _

/-- Neither endpoint lies strictly to the left of `p → q`. -/
theorem not_leftOf_self_right (p q : Point) : ¬ LeftOf p q q := by
  rw [leftOf_iff_orient_pos, orient_self_right]; exact lt_irrefl _

/-! ### Distance to a Line and Comparison Test (`main.tex:172-175`) -/

/-- The affine line through `p` and `q` in `ℝ²`. -/
noncomputable def lineOf (p q : Point) : Set Point :=
  (affineSpan ℝ ({p, q} : Set Point) : Set Point)

/-- Canonical Euclidean distance from `u` to the affine line through `p` and `q`. -/
noncomputable def distToLine (p q u : Point) : ℝ :=
  Metric.infDist u (lineOf p q)

/-- Parametric membership characterization of `lineOf p q`. -/
theorem mem_lineOf_iff {p q z : Point} :
    z ∈ lineOf p q ↔ ∃ t : ℝ, z = p + t • (q - p) := by
  have hz : z = (z - p) +ᵥ p := by simp [vadd_eq_add]
  unfold lineOf
  conv_lhs => rw [hz]
  change (z - p) +ᵥ p ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, z = p + t • (q - p)
  rw [vadd_left_mem_affineSpan_pair]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [vsub_eq_sub] at ht
    calc z = p + (z - p) := by abel
      _ = p + t • (q - p) := by rw [← ht]
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp [vsub_eq_sub]⟩

/-- Every point on `lineOf p q` has zero orientation determinant with `p` and `q`. -/
theorem orient_eq_zero_of_mem_lineOf {p q z : Point} (hz : z ∈ lineOf p q) :
    orient p z q = 0 := by
  rcases mem_lineOf_iff.mp hz with ⟨t, rfl⟩
  simp only [orient_eq_cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Exact Euclidean distance from `u` to the line through distinct points `p` and `q`:
`distToLine p q u = |orient p u q| / dist p q`. -/
theorem distToLine_eq {p q : Point} (hpq : p ≠ q) (u : Point) :
    distToLine p q u = |orient p u q| / dist p q := by
  have hdist_pos : 0 < dist p q := dist_pos.mpr hpq
  have hdist_sq_pos : 0 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [← dist_sq_eq]
    positivity
  have hne : (lineOf p q).Nonempty := ⟨p, mem_lineOf_iff.mpr ⟨0, by simp⟩⟩
  let n : Point := mkPoint (-(q 1 - p 1)) (q 0 - p 0)
  have hn_norm : ‖n‖ = dist p q := by
    have hsq : ‖n‖ ^ 2 = dist p q ^ 2 := by
      rw [norm_sq_eq, dist_sq_eq]
      simp only [n, mkPoint_zero, mkPoint_one]
      ring
    nlinarith [norm_nonneg n, dist_nonneg (x := p) (y := q)]
  apply le_antisymm
  · let t₀ : ℝ := ((u 0 - p 0) * (q 0 - p 0) + (u 1 - p 1) * (q 1 - p 1)) / dist p q ^ 2
    let z₀ : Point := p + t₀ • (q - p)
    have hz₀ : z₀ ∈ lineOf p q := mem_lineOf_iff.mpr ⟨t₀, rfl⟩
    have hdist_z₀ : dist u z₀ = |orient p u q| / dist p q := by
      have hsq : dist u z₀ ^ 2 = (|orient p u q| / dist p q) ^ 2 := by
        rw [dist_sq_eq, div_pow, sq_abs]
        have hd2 : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := dist_sq_eq p q
        have hne2 : dist p q ^ 2 ≠ 0 := by positivity
        simp only [z₀, t₀, orient_eq_cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        field_simp [hne2]
        rw [hd2]
        ring
      have hnonneg : 0 ≤ |orient p u q| / dist p q := by positivity
      nlinarith [dist_nonneg (x := u) (y := z₀)]
    exact hdist_z₀ ▸ Metric.infDist_le_dist_of_mem hz₀
  · unfold distToLine
    rw [Metric.le_infDist hne]
    intro z hz
    rcases mem_lineOf_iff.mp hz with ⟨t, rfl⟩
    have hinner : @inner ℝ Point _ n (u - (p + t • (q - p))) = orient p u q := by
      rw [inner_eq, orient_eq_cross]
      simp only [n, mkPoint_zero, mkPoint_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have hcs : |orient p u q| ≤ dist p q * dist u (p + t • (q - p)) := by
      calc |orient p u q|
          = |@inner ℝ Point _ n (u - (p + t • (q - p)))| := by rw [hinner]
        _ ≤ ‖n‖ * ‖u - (p + t • (q - p))‖ := abs_real_inner_le_norm _ _
        _ = dist p q * dist u (p + t • (q - p)) := by rw [hn_norm, ← dist_eq_norm]
    exact (div_le_iff₀' hdist_pos).mpr hcs

/-- The paper's distance comparison inequality (`main.tex:172-175`): for `u, u'` on the left
closed half-plane of `p → q` (`p ≠ q`), `u` is strictly farther from `p → q` than `u'` iff
`(q_y - p_y)(u_x - u'_x) < (q_x - p_x)(u_y - u'_y)`. -/
theorem distToLine_gt_iff {p q u u' : Point} (hpq : p ≠ q)
    (hu : 0 ≤ orient p u q) (hu' : 0 ≤ orient p u' q) :
    distToLine p q u > distToLine p q u' ↔
      (q 1 - p 1) * (u 0 - u' 0) < (q 0 - p 0) * (u 1 - u' 1) := by
  have hdist_pos : 0 < dist p q := dist_pos.mpr hpq
  rw [distToLine_eq hpq, distToLine_eq hpq, abs_of_nonneg hu, abs_of_nonneg hu', gt_iff_lt,
    div_lt_div_iff_of_pos_right hdist_pos, ← sub_pos, orient_sub_orient]
  constructor <;> intro h <;> linarith

/-- Signed-distance comparison: `orient p u q > orient p u' q` iff
`(q_y - p_y)(u_x - u'_x) < (q_x - p_x)(u_y - u'_y)` (`main.tex:172-175`). -/
theorem orient_gt_iff {p q u u' : Point} :
    orient p u q > orient p u' q ↔
      (q 1 - p 1) * (u 0 - u' 0) < (q 0 - p 0) * (u 1 - u' 1) := by
  rw [gt_iff_lt, ← sub_pos, orient_sub_orient]
  constructor <;> intro h <;> linarith

/-! ### Quickhull Geometric Properties (`main.tex:116-128`) -/

/-- Disjointness of Quickhull's recursive subsets `S₁` and `S₂`: if `u` has signed distance at most
that of `r` from `p → q`, then `u` cannot lie strictly to the left of both `p → r` and `r → q`. -/
theorem disjoint_leftOf_of_orient_le {p r q u : Point} (hmax : orient p u q ≤ orient p r q) :
    ¬ (LeftOf p r u ∧ LeftOf r q u) := by
  rw [leftOf_iff_orient_pos, leftOf_iff_orient_pos]
  rintro ⟨h1, h2⟩
  have hsum := orient_add_orient p r q u
  linarith

/-- Any point on the left closed half-plane of `p → q` that lies neither strictly to the left of
`p → r` nor strictly to the left of `r → q` (with `r` strictly left of `p → q`) belongs to the
closed triangle `convexHull ℝ {p, r, q}` (`main.tex:116-120`). -/
theorem mem_convexHull_triangle_of_not_leftOf {p r q u : Point}
    (hr : LeftOf p q r) (hu : 0 ≤ orient p u q)
    (h1 : ¬ LeftOf p r u) (h2 : ¬ LeftOf r q u) :
    u ∈ convexHull ℝ ({p, r, q} : Set Point) := by
  have hdet : 0 < orient p r q := leftOf_iff_orient_pos.mp hr
  have hpr : orient p u r ≤ 0 := not_lt.mp (fun h ↦ h1 (leftOf_iff_orient_pos.mpr h))
  have hrq : orient r u q ≤ 0 := not_lt.mp (fun h ↦ h2 (leftOf_iff_orient_pos.mpr h))
  have hqur : 0 ≤ orient q u r := by rw [orient_swap_outer]; linarith
  have hrup : 0 ≤ orient r u p := by rw [orient_swap_outer]; linarith
  let d : ℝ := orient p r q
  let w : Fin 3 → ℝ := ![orient q u r / d, orient p u q / d, orient r u p / d]
  let z : Fin 3 → Point := ![p, r, q]
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨Fin 3, inferInstance, w, z, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact div_nonneg hqur hdet.le
    · exact div_nonneg hu hdet.le
    · exact div_nonneg hrup hdet.le
  · simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← add_div, ← add_div, orient_barycentric_sum]
    exact div_self hdet.ne'
  · intro i
    fin_cases i <;> simp [z]
  · simp only [Fin.sum_univ_three, w, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsmul :
        (orient q u r / d) • p + (orient p u q / d) • r + (orient r u p / d) • q =
          d⁻¹ • (orient q u r • p + orient p u q • r + orient r u p • q) := by
      simp only [div_eq_inv_mul, smul_add, mul_smul]
    rw [hsmul, orient_barycentric_smul, inv_smul_smul₀ hdet.ne']

/-- Any point in the convex hull of a subset `T ⊆ convexHull ℝ S` that is not itself in `T`
cannot be an extreme point (vertex) of `convexHull ℝ S`. -/
theorem not_mem_extremePoints_of_mem_convexHull_subset {S T : Set Point} {u : Point}
    (hT : T ⊆ convexHull ℝ S) (huT : u ∈ convexHull ℝ T) (hunot : u ∉ T) :
    u ∉ (convexHull ℝ S).extremePoints ℝ := by
  rw [(convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff]
  intro ⟨_, hnot⟩
  have hsub : T ⊆ convexHull ℝ S \ {u} := fun x hx ↦ ⟨hT hx, fun hxu ↦ hunot (hxu ▸ hx)⟩
  exact hnot (convexHull_mono hsub huT)

/-- Triangle elimination principle of Quickhull (`main.tex:116-120`): if `p, r, q ∈ S` with `r`
strictly to the left of `p → q`, then any point `u ≠ p, r, q` on the left side of `p → q` that is
discarded (neither left of `p → r` nor left of `r → q`) is not a convex hull vertex of `S`. -/
theorem triangle_discard_not_mem_extremePoints {S : Set Point} {p r q u : Point}
    (hp : p ∈ S) (hrS : r ∈ S) (hq : q ∈ S)
    (hr : LeftOf p q r) (hu : 0 ≤ orient p u q)
    (h1 : ¬ LeftOf p r u) (h2 : ¬ LeftOf r q u)
    (hup : u ≠ p) (hur : u ≠ r) (huq : u ≠ q) :
    u ∉ (convexHull ℝ S).extremePoints ℝ := by
  have hT : ({p, r, q} : Set Point) ⊆ convexHull ℝ S := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> exact subset_convexHull ℝ S ‹_›
  have huT : u ∈ convexHull ℝ ({p, r, q} : Set Point) :=
    mem_convexHull_triangle_of_not_leftOf hr hu h1 h2
  have hunot : u ∉ ({p, r, q} : Set Point) := by
    rintro (rfl | rfl | rfl) <;> contradiction
  exact not_mem_extremePoints_of_mem_convexHull_subset hT huT hunot

/-- General two-functional lexicographic maximization criterion for extreme points: if `x ∈ P`
maximizes a linear functional `f₁` on a finite set `P` and uniquely maximizes a second linear
functional `f₂` among the `f₁`-maximizers in `P`, then `x` is an extreme point of
`convexHull ℝ P`. -/
theorem mem_extremePoints_convexHull_of_lex_max {P : Finset Point} {x : Point} (hxP : x ∈ P)
    (f₁ f₂ : Point →ₗ[ℝ] ℝ)
    (hf₁ : ∀ y ∈ P, f₁ y ≤ f₁ x)
    (hf₂ : ∀ y ∈ P, f₁ y = f₁ x → f₂ y ≤ f₂ x)
    (huniq : ∀ y ∈ P, f₁ y = f₁ x → f₂ y = f₂ x → y = x) :
    x ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  have hle₁ : ∀ z ∈ convexHull ℝ (P : Set Point), f₁ z ≤ f₁ x := by
    intro z hz
    have hconv : Convex ℝ {w : Point | f₁ w ≤ f₁ x} := by
      intro u hu v hv a b ha hb hab
      change f₁ u ≤ f₁ x at hu
      change f₁ v ≤ f₁ x at hv
      change f₁ (a • u + b • v) ≤ f₁ x
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hu ha
      have h2 := mul_le_mul_of_nonneg_left hv hb
      have h3 : a * f₁ x + b * f₁ x = f₁ x := by rw [← add_mul, hab, one_mul]
      linarith
    exact convexHull_min (fun y hy ↦ hf₁ y hy) hconv hz
  have hF₁ : ∀ z ∈ convexHull ℝ (P : Set Point), f₁ z = f₁ x →
      f₂ z ≤ f₂ x ∧ (f₂ z = f₂ x → z = x) := by
    intro z hz hfz₁
    rw [mem_convexHull_iff_exists_fintype] at hz
    rcases hz with ⟨ι, _, w, g, hw, hwsum, hgP, hcomb⟩
    have hpos_eq₁ : ∀ i : ι, 0 < w i → f₁ (g i) = f₁ x := by
      intro i hwi
      by_contra hne
      have hlt : f₁ (g i) < f₁ x := lt_of_le_of_ne (hf₁ (g i) (hgP i)) hne
      have hsum_lt : ∑ j : ι, w j * f₁ (g j) < ∑ j : ι, w j * f₁ x := by
        apply Finset.sum_lt_sum
        · intro j _
          exact mul_le_mul_of_nonneg_left (hf₁ (g j) (hgP j)) (hw j)
        · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hwi⟩
      have hfeq : ∑ j : ι, w j * f₁ (g j) = f₁ x := by
        have := congrArg f₁ hcomb
        simp only [map_sum, map_smul, smul_eq_mul] at this
        linarith
      rw [← Finset.sum_mul, hwsum, one_mul] at hsum_lt
      linarith
    have hle₂ : f₂ z ≤ f₂ x := by
      rw [← hcomb, map_sum]
      calc ∑ j : ι, f₂ (w j • g j)
          = ∑ j : ι, w j * f₂ (g j) := by simp [map_smul]
        _ ≤ ∑ j : ι, w j * f₂ x := by
            apply Finset.sum_le_sum
            intro j _
            rcases eq_or_lt_of_le (hw j) with hj0 | hjpos
            · simp [← hj0]
            · exact mul_le_mul_of_nonneg_left (hf₂ (g j) (hgP j) (hpos_eq₁ j hjpos)) (hw j)
        _ = f₂ x := by rw [← Finset.sum_mul, hwsum, one_mul]
    refine ⟨hle₂, fun hfz₂ ↦ ?_⟩
    have hpos_eqx : ∀ i : ι, 0 < w i → g i = x := by
      intro i hwi
      have hi₁ := hpos_eq₁ i hwi
      have hi₂ : f₂ (g i) = f₂ x := by
        by_contra hne
        have hlt : f₂ (g i) < f₂ x := lt_of_le_of_ne (hf₂ (g i) (hgP i) hi₁) hne
        have hsum_lt : ∑ j : ι, w j * f₂ (g j) < ∑ j : ι, w j * f₂ x := by
          apply Finset.sum_lt_sum
          · intro j _
            rcases eq_or_lt_of_le (hw j) with hj0 | hjpos
            · simp [← hj0]
            · exact mul_le_mul_of_nonneg_left (hf₂ (g j) (hgP j) (hpos_eq₁ j hjpos)) (hw j)
          · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hwi⟩
        have hfeq : ∑ j : ι, w j * f₂ (g j) = f₂ x := by
          have := congrArg f₂ hcomb
          simp only [map_sum, map_smul, smul_eq_mul] at this
          linarith
        rw [← Finset.sum_mul, hwsum, one_mul] at hsum_lt
        linarith
      exact huniq (g i) (hgP i) hi₁ hi₂
    rw [← hcomb]
    calc ∑ j : ι, w j • g j
        = ∑ j : ι, w j • x := by
          apply Finset.sum_congr rfl
          intro j _
          rcases eq_or_lt_of_le (hw j) with hj0 | hjpos
          · simp [← hj0]
          · rw [hpos_eqx j hjpos]
      _ = (∑ j : ι, w j) • x := Finset.sum_smul.symm
      _ = x := by rw [hwsum, one_smul]
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ (P : Set Point) hxP, ?_⟩
  intro z₁ hz₁ z₂ hz₂ hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hz₁le := hle₁ z₁ hz₁
  have hz₂le := hle₁ z₂ hz₂
  have hlin₁ : a * f₁ z₁ + b * f₁ z₂ = f₁ x := by
    have := congrArg f₁ hcomb
    simp only [map_add, map_smul, smul_eq_mul] at this
    exact this
  have hsum1 : a * f₁ x + b * f₁ x = f₁ x := by rw [← add_mul, hab, one_mul]
  have hfz₁ : f₁ z₁ = f₁ x := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hz₁le hne) ha
    have hle := mul_le_mul_of_nonneg_left hz₂le hb.le
    linarith
  have hfz₂ : f₁ z₂ = f₁ x := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hz₂le hne) hb
    have hle := mul_le_mul_of_nonneg_left hz₁le ha.le
    linarith
  have ⟨h2₁, hu₁⟩ := hF₁ z₁ hz₁ hfz₁
  have ⟨h2₂, hu₂⟩ := hF₁ z₂ hz₂ hfz₂
  have hlin₂ : a * f₂ z₁ + b * f₂ z₂ = f₂ x := by
    have := congrArg f₂ hcomb
    simp only [map_add, map_smul, smul_eq_mul] at this
    exact this
  have hsum2 : a * f₂ x + b * f₂ x = f₂ x := by rw [← add_mul, hab, one_mul]
  have hfz₂_1 : f₂ z₁ = f₂ x := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne h2₁ hne) ha
    have hle := mul_le_mul_of_nonneg_left h2₂ hb.le
    linarith
  have hfz₂_2 : f₂ z₂ = f₂ x := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne h2₂ hne) hb
    have hle := mul_le_mul_of_nonneg_left h2₁ ha.le
    linarith
  exact ⟨hu₁ hfz₂_1, hu₂ hfz₂_2⟩

/-- Lexicographic order on planar points (`x`-coordinate first, then `y`-coordinate). -/
def lexLE (p q : Point) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1)

/-- Coordinate characterization of `lexLE`. -/
theorem lexLE_iff {p q : Point} : lexLE p q ↔ p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1) := Iff.rfl

/-- Reflexivity of `lexLE`. -/
theorem lexLE_refl (p : Point) : lexLE p p :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Transitivity of `lexLE`. -/
theorem lexLE_trans {p q r : Point} (h1 : lexLE p q) (h2 : lexLE q r) : lexLE p r := by
  rcases h1 with h1 | ⟨h1x, h1y⟩ <;> rcases h2 with h2 | ⟨h2x, h2y⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2x ▸ h1)
  · exact Or.inl (h1x.symm ▸ h2)
  · exact Or.inr ⟨h1x.trans h2x, h1y.trans h2y⟩

/-- Antisymmetry of `lexLE`. -/
theorem lexLE_antisymm {p q : Point} (h1 : lexLE p q) (h2 : lexLE q p) : p = q := by
  apply point_ext_iff.mpr
  rcases h1 with h1 | ⟨h1x, h1y⟩ <;> rcases h2 with h2 | ⟨h2x, h2y⟩
  · linarith
  · linarith
  · linarith
  · exact ⟨h1x, le_antisymm h1y h2y⟩

/-- Totality of `lexLE`. -/
theorem lexLE_total (p q : Point) : lexLE p q ∨ lexLE q p := by
  rcases lt_trichotomy (p 0) (q 0) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (p 1) (q 1) with hy | hy
    · exact Or.inl (Or.inr ⟨h, hy⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hy⟩)
  · exact Or.inr (Or.inl h)

/-- The lexicographically leftmost point of a finite planar point set is a convex hull vertex
(`main.tex:122-123`). -/
theorem leftmost_mem_extremePoints {P : Finset Point} {p : Point}
    (hpP : p ∈ P) (hmin : ∀ u ∈ P, lexLE p u) :
    p ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  let f₁ : Point →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ -v 0
      map_add' := fun v w ↦ by simp [PiLp.add_apply]; ring
      map_smul' := fun c v ↦ by simp [PiLp.smul_apply] }
  let f₂ : Point →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ -v 1
      map_add' := fun v w ↦ by simp [PiLp.add_apply]; ring
      map_smul' := fun c v ↦ by simp [PiLp.smul_apply] }
  refine mem_extremePoints_convexHull_of_lex_max hpP f₁ f₂ ?_ ?_ ?_
  · intro y hy
    rcases hmin y hy with h | ⟨hx, _⟩
    · change -y 0 ≤ -p 0; linarith
    · change -y 0 ≤ -p 0; linarith
  · intro y hy hfx
    change -y 0 = -p 0 at hfx
    rcases hmin y hy with h | ⟨_, hy'⟩
    · linarith
    · change -y 1 ≤ -p 1; linarith
  · intro y hy hfx hfy
    change -y 0 = -p 0 at hfx
    change -y 1 = -p 1 at hfy
    exact point_ext_iff.mpr ⟨by linarith, by linarith⟩

/-- The lexicographically rightmost point of a finite planar point set is a convex hull vertex
(`main.tex:122-123`). -/
theorem rightmost_mem_extremePoints {P : Finset Point} {q : Point}
    (hqP : q ∈ P) (hmax : ∀ u ∈ P, lexLE u q) :
    q ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  let f₁ : Point →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 0
      map_add' := fun v w ↦ by simp [PiLp.add_apply]
      map_smul' := fun c v ↦ by simp [PiLp.smul_apply] }
  let f₂ : Point →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 1
      map_add' := fun v w ↦ by simp [PiLp.add_apply]
      map_smul' := fun c v ↦ by simp [PiLp.smul_apply] }
  refine mem_extremePoints_convexHull_of_lex_max hqP f₁ f₂ ?_ ?_ ?_
  · intro y hy
    rcases hmax y hy with h | ⟨hx, _⟩
    · exact h.le
    · exact hx.le
  · intro y hy hfx
    change y 0 = q 0 at hfx
    rcases hmax y hy with h | ⟨_, hy'⟩
    · linarith
    · exact hy'
  · intro y hy hfx hfy
    exact point_ext_iff.mpr ⟨hfx, hfy⟩

/-- Farthest-point extreme-vertex theorem (`main.tex:126-127`): if `r ∈ P` maximizes `orient p · q`
over `P` (with `p ≠ q`) and breaks ties by minimizing `⟪·, q - p⟫`, then `r` is an extreme point
(vertex) of `convexHull ℝ P`. -/
theorem farthest_mem_extremePoints {P : Finset Point} {p q r : Point}
    (hpq : p ≠ q) (hrP : r ∈ P)
    (hmax : ∀ u ∈ P, orient p u q ≤ orient p r q)
    (htie : ∀ u ∈ P, orient p u q = orient p r q →
      @inner ℝ Point _ r (q - p) ≤ @inner ℝ Point _ u (q - p)) :
    r ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  let f₁ : Point →ₗ[ℝ] ℝ := orientLinear p q
  let f₂ : Point →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ -((q 0 - p 0) * v 0 + (q 1 - p 1) * v 1)
      map_add' := fun v w ↦ by simp [PiLp.add_apply]; ring
      map_smul' := fun c v ↦ by simp [PiLp.smul_apply]; ring }
  refine mem_extremePoints_convexHull_of_lex_max hrP f₁ f₂ ?_ ?_ ?_
  · intro y hy
    have := hmax y hy
    rw [orient_eq_orientLinear_sub, orient_eq_orientLinear_sub] at this
    change orientLinear p q y ≤ orientLinear p q r
    linarith
  · intro y hy hfx
    have ho : orient p y q = orient p r q := by
      rw [orient_eq_orientLinear_sub, orient_eq_orientLinear_sub]
      change orientLinear p q y = orientLinear p q r at hfx
      linarith
    have hti := htie y hy ho
    rw [inner_eq, inner_eq] at hti
    simp only [PiLp.sub_apply] at hti
    change -((q 0 - p 0) * y 0 + (q 1 - p 1) * y 1) ≤
      -((q 0 - p 0) * r 0 + (q 1 - p 1) * r 1)
    linarith
  · intro y hy hfx hfy
    change (q 0 - p 0) * y 1 - (q 1 - p 1) * y 0 =
      (q 0 - p 0) * r 1 - (q 1 - p 1) * r 0 at hfx
    change -((q 0 - p 0) * y 0 + (q 1 - p 1) * y 1) =
      -((q 0 - p 0) * r 0 + (q 1 - p 1) * r 1) at hfy
    have hd2 : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
      intro h0
      apply hpq
      apply point_ext_iff.mpr
      constructor <;> nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have hx0 : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (y 0 - r 0) = 0 := by
      linear_combination -(q 0 - p 0) * hfy - (q 1 - p 1) * hfx
    have hy0 : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (y 1 - r 1) = 0 := by
      linear_combination -(q 1 - p 1) * hfy + (q 0 - p 0) * hfx
    have hdx : y 0 - r 0 = 0 := (mul_eq_zero.mp hx0).resolve_left hd2
    have hdy : y 1 - r 1 = 0 := (mul_eq_zero.mp hy0).resolve_left hd2
    exact point_ext_iff.mpr ⟨by linarith, by linarith⟩

/-- Any maximizer `r ∈ P` of `orient p · q` over `P` (without tie-breaking) is a convex hull
vertex whenever `P` has no three collinear points (`main.tex:126-127`). -/
theorem farthest_mem_extremePoints_of_no_three_collinear {P : Finset Point} {p q r : Point}
    (hpq : p ≠ q) (hrP : r ∈ P)
    (hmax : ∀ u ∈ P, orient p u q ≤ orient p r q)
    (huniq : ∀ u ∈ P, u ≠ r → orient p u q < orient p r q) :
    r ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  refine farthest_mem_extremePoints hpq hrP hmax ?_
  intro u hu heq
  by_contra hlt
  have hne : u ≠ r := fun h ↦ hlt (h ▸ le_rfl)
  linarith [huniq u hu hne]

end Papers.arxiv_2510_09417
