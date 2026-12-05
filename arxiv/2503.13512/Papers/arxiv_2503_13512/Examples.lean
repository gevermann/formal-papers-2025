module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Schicho, Ayush Kumar Tewari, Audie
   Warren, "Positivity sets of hinge functions", arXiv:2503.13512 (v1),
   https://arxiv.org/abs/2503.13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13512.LocalGradient
public import Papers.arxiv_2503_13512.SectorFan
public import Papers.arxiv_2503_13512.Converse2D
public import Mathlib.Topology.Connected.Clopen

import PaperLib.Topology.PL.Algebra
import PaperLib.Topology.PL.Lattice
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Hinge Function Examples and Counterexamples

This module formalizes the concrete planar and three-dimensional examples and counterexamples
from the paper: the introductory hinge function (`fig:hingeandpositive`), the open square
example, the five-hinge triangle construction (`fig:triangle`), the four-component fan
(`fig:4-fan`), the non-realisable 3-fan (`fig:3fan`), the three-dimensional symmetric
piecewise-linear function failing to be a hinge function (`fig:nonexamplehinge`), and an
asymmetric 2D polytopal cone witness for the main characterization, formalized in Lean with
standard axioms.

## Main declarations

* `pt2`, `pt2_def`, `pt2_apply_zero`, `pt2_apply_one`: planar coordinate constructor in
  `EuclideanSpace ℝ (Fin 2)`.
* `introHinge`: the introductory hinge function $h(x, y) = x - 1 + |x - 1| + |y| - |y - x|$, with
  `isHingeFunction_introHinge` and `mem_positivitySet_introHinge_iff`.
* `squareHinge`: the open square hinge function $1 - |x| - |y|$, with
  `isHingeFunction_squareHinge`, `positivitySet_squareHinge`, and `isPositivitySet_openSquare`.
* `triangleHinge`: the five-hinge representation of the open triangle with vertices $(0,0)$,
  $(2,0)$, and $(0,2)$, with `isHingeFunction_triangleHinge`, `positivitySet_triangleHinge`,
  `isPositivitySet_openTriangle`, and `not_positivitySet_triangleHinge_subset_convexHull_00_20`.
* `fourFanHinge`, `fourFanComp1`, `fourFanComp2`, `fourFanComp3`, `fourFanComp4`: the hinge
  function $|x| + |y| + |y - 2x| + |2y - x| - |y - 3x| - |3y - x| - 1$, with
  `isHingeFunction_fourFanHinge`, `positivitySet_fourFanHinge`, and
  `fourFanHinge_connectedComponents` proving it has exactly four connected components.
* `threeFanCone`: the open 3-fan bounded by $y = 0$, $y = x$, and $y = -x$, with
  `isPolytopalCone_threeFanCone` and `not_isPositivitySet_threeFanCone`.
* `firstQuadrantCone`: asymmetric open quadrant witness satisfying the conditions of
  `\label{lem:boundaryGempty}` and `\label{thm:main}`, with `isPositivitySet_firstQuadrantCone`.
* `symMax3`, `pullbackSymMax3`: the 3D function $f(x, y, z) = \max\{x, y, z, -x, -y, -z, 0\}$
  satisfying `isPiecewiseAffineOn_symMax3`, `even_symMax3`, and
  `isPositivelyHomogeneous_symMax3`, together with its planar slice
  $g(x, y) = f(x, y, 1 + x + y)$, `not_isHingeFunction_pullbackSymMax3`, and
  `not_isHingeFunction_symMax3`.

## Source correspondence

Read against `hinges.tex` (`arXiv:2503.13512v1`):

* §1 (`\label{fig:hingeandpositive}`, lines 105–112): `introHinge`, `isHingeFunction_introHinge`,
  `mem_positivitySet_introHinge_iff`.
* §3 (square example, line 182): `squareHinge`, `isHingeFunction_squareHinge`,
  `positivitySet_squareHinge`, `isPositivitySet_openSquare`.
* §3 (`\label{fig:triangle}`, lines 182–196): `triangleHinge`, `isHingeFunction_triangleHinge`,
  `positivitySet_triangleHinge`, `isPositivitySet_openTriangle`,
  `not_positivitySet_triangleHinge_subset_convexHull_00_20`.
* §3 (`\label{fig:4-fan}`, lines 198–208): `fourFanHinge`, `isHingeFunction_fourFanHinge`,
  `fourFanHinge_pos_witnesses`, `fourFanHinge_neg_on_separating_lines`, `fourFanComp1`,
  `fourFanComp2`, `fourFanComp3`, `fourFanComp4`, `positivitySet_fourFanHinge`,
  `fourFanHinge_connectedComponents`.
* §4 (`\label{fig:3fan}`, lines 232–239): `threeFanCone`, `isPolytopalCone_threeFanCone`,
  `not_isPositivitySet_threeFanCone`.
* §2.1 & §5.4.2 (asymmetric non-vacuity witness for `\label{thm:main}` and
  `\label{lem:boundaryGempty}`): `firstQuadrantCone`, `isPositivitySet_firstQuadrantCone`.
* §5 (`\label{fig:nonexamplehinge}`, lines 311–318): `symMax3`,
  `isPiecewiseAffineOn_symMax3`, `even_symMax3`, `isPositivelyHomogeneous_symMax3`,
  `pullbackSymMax3`, `not_isHingeFunction_pullbackSymMax3`, `not_isHingeFunction_symMax3`.

## Formalization Notes

* In `hinges.tex` (`arXiv:2503.13512v1`, §3, line 184), the text
  lists the triangle vertices as "$(0,0)$, $(2,0)$, and $(2,0)$" (repeating $(2,0)$ instead of
  $(0,2)$); the subsequent linear forms $L_1, \dots, L_5$, formula for $h(x, y)$ on line 187, and
  `trianglefromhinge.pdf` describe the non-degenerate open triangle with vertices $(0,0)$,
  $(2,0)$, and $(0,2)$, formalized in `positivitySet_triangleHinge` and contrasted with the
  degenerate convex hull in `not_positivitySet_triangleHinge_subset_convexHull_00_20`.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2503_13512

section CoordinateHelpers

private noncomputable def lin2 (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  (a • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 +
    b • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

@[simp]
private theorem lin2_apply (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lin2 a b c p = a * p 0 + b * p 1 + c := by
  simp [lin2, smul_eq_mul]

/-- The point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `pt2`. -/
theorem pt2_def (x y : ℝ) : pt2 x y = WithLp.toLp 2 ![x, y] := by rw [pt2]

/-- First coordinate of `pt2 x y`. -/
@[simp]
theorem pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := by simp [pt2]

/-- Second coordinate of `pt2 x y`. -/
@[simp]
theorem pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := by simp [pt2]

private theorem pt2_neg (x y : ℝ) : -pt2 x y = pt2 (-x) (-y) := by
  ext i; fin_cases i <;> simp [pt2]

private theorem dist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, pt2_apply_zero, pt2_apply_one, Real.dist_eq, abs_mul_abs_self, sq]

private theorem dist_pt2_y_lt {x y₁ y₂ ε : ℝ} (h : |y₁ - y₂| < ε) :
    dist (pt2 x y₁) (pt2 x y₂) < ε := by
  rwa [dist_pt2, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

end CoordinateHelpers

section IntroductoryExample

/-- The introductory hinge function $h(x, y) = x - 1 + |x - 1| + |y| - |y - x|$. -/
noncomputable def introHinge (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 - 1 + |p 0 - 1| + |p 1| - |p 1 - p 0|

/-- `introHinge` is a hinge function. -/
theorem isHingeFunction_introHinge : IsHingeFunction introHinge := by
  rw [isHingeFunction_iff_hingeRepr]
  refine ⟨⟨lin2 1 0 (-1), [lin2 1 0 (-1), lin2 0 1 0], [lin2 (-1) 1 0]⟩, ?_⟩
  ext p
  simp only [HingeRepr.eval_mk, lin2_apply, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, introHinge]
  ring_nf

private theorem abs_sub_abs_sub_pos_iff (x y : ℝ) :
    0 < |y| - |y - x| ↔ (x < 0 ∧ 2 * y < x) ∨ (0 < x ∧ x < 2 * y) := by
  rcases le_or_gt y 0 with hy | hy <;> rcases le_or_gt (y - x) 0 with hyx | hyx
  · rw [abs_of_nonpos hy, abs_of_nonpos hyx]
    exact ⟨fun h => Or.inl ⟨by linarith, by linarith⟩,
      by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith⟩
  · rw [abs_of_nonpos hy, abs_of_pos hyx]
    exact ⟨fun h => Or.inl ⟨by linarith, by linarith⟩,
      by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith⟩
  · rw [abs_of_pos hy, abs_of_nonpos hyx]
    exact ⟨fun h => Or.inr ⟨by linarith, by linarith⟩,
      by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith⟩
  · rw [abs_of_pos hy, abs_of_pos hyx]
    exact ⟨fun h => Or.inr ⟨by linarith, by linarith⟩,
      by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith⟩

private theorem two_sub_abs_add_abs_pos_iff {x y : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    0 < 2 * x - 2 + |y| - |y - x| ↔ 2 < x + 2 * y := by
  rcases le_or_gt y 0 with hy | hy <;> rcases le_or_gt (y - x) 0 with hyx | hyx
  · rw [abs_of_nonpos hy, abs_of_nonpos hyx]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [abs_of_nonpos hy, abs_of_pos hyx]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [abs_of_pos hy, abs_of_nonpos hyx]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [abs_of_pos hy, abs_of_pos hyx]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Explicit piecewise-linear characterization of the positivity set of `introHinge`. -/
theorem mem_positivitySet_introHinge_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ positivitySet introHinge ↔
      (p 0 < 0 ∧ 2 * p 1 < p 0) ∨
      (0 < p 0 ∧ p 0 < 1 ∧ p 0 < 2 * p 1) ∨
      (1 ≤ p 0 ∧ p 0 ≤ 2 ∧ 2 < p 0 + 2 * p 1) ∨
      (2 < p 0) := by
  rw [mem_positivitySet_iff, introHinge]
  rcases lt_or_ge (p 0) 1 with hx1 | hx1
  · have hlin : p 0 - 1 + |p 0 - 1| + |p 1| - |p 1 - p 0| = |p 1| - |p 1 - p 0| := by
      rw [abs_of_neg (by linarith : p 0 - 1 < 0)]; ring
    rw [hlin, abs_sub_abs_sub_pos_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, hx1, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1', _, _⟩ | h2')
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · linarith
      · linarith
  · have hlin : p 0 - 1 + |p 0 - 1| + |p 1| - |p 1 - p 0| =
        2 * p 0 - 2 + |p 1| - |p 1 - p 0| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ p 0 - 1)]; ring
    rw [hlin]
    rcases le_or_gt (p 0) 2 with hx2 | hx2
    · rw [two_sub_abs_add_abs_pos_iff hx1 hx2]
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inl ⟨hx1, hx2, h⟩))
      · rintro (⟨h0, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | h2')
        · linarith
        · linarith
        · exact h2
        · linarith
    · have habs : |p 1 - p 0| - |p 1| ≤ p 0 := by
        have htri := abs_sub_abs_le_abs_sub (p 1 - p 0) (p 1)
        have hsub : (p 1 - p 0) - p 1 = -p 0 := by ring
        rw [hsub, abs_neg, abs_of_pos (by linarith : 0 < p 0)] at htri
        linarith
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr hx2)), fun _ => by linarith⟩

end IntroductoryExample

section SquareExample

/-- The open square hinge function $h(x, y) = 1 - |x| - |y|$. -/
noncomputable def squareHinge (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - |p 0| - |p 1|

/-- `squareHinge` is a hinge function. -/
theorem isHingeFunction_squareHinge : IsHingeFunction squareHinge := by
  rw [isHingeFunction_iff_hingeRepr]
  refine ⟨⟨lin2 0 0 1, [], [lin2 1 0 0, lin2 0 1 0]⟩, ?_⟩
  ext p
  simp only [HingeRepr.eval_mk, lin2_apply, List.map_nil, List.sum_nil, add_zero,
    List.map_cons, List.sum_cons, squareHinge]
  ring_nf

/-- The positivity set of `squareHinge` is the open diamond `{p | |p 0| + |p 1| < 1}`. -/
theorem positivitySet_squareHinge :
    positivitySet squareHinge = {p : EuclideanSpace ℝ (Fin 2) | |p 0| + |p 1| < 1} := by
  ext p
  simp only [mem_positivitySet_iff, squareHinge, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- The open square `{p | |p 0| + |p 1| < 1}` is a positivity set. -/
theorem isPositivitySet_openSquare :
    IsPositivitySet {p : EuclideanSpace ℝ (Fin 2) | |p 0| + |p 1| < 1} := by
  rw [isPositivitySet_iff]
  exact ⟨squareHinge, isHingeFunction_squareHinge, positivitySet_squareHinge⟩

end SquareExample

section TriangleExample

/-- The five-hinge function realising the open triangle with vertices `(0, 0)`, `(2, 0)`,
and `(0, 2)`:
`h(x, y) = x + y - 2|x - y| - |x + 2y - 2| - |2x + y - 2| + 2|x - 1| + 2|y - 1|`. -/
noncomputable def triangleHinge (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 + p 1 - 2 * |p 0 - p 1| - |p 0 + 2 * p 1 - 2| - |2 * p 0 + p 1 - 2| +
    2 * |p 0 - 1| + 2 * |p 1 - 1|

/-- `triangleHinge` is a hinge function. -/
theorem isHingeFunction_triangleHinge : IsHingeFunction triangleHinge := by
  rw [isHingeFunction_iff_hingeRepr]
  refine ⟨⟨lin2 1 1 0,
    [lin2 1 0 (-1), lin2 1 0 (-1), lin2 0 1 (-1), lin2 0 1 (-1)],
    [lin2 1 (-1) 0, lin2 1 (-1) 0, lin2 1 2 (-2), lin2 2 1 (-2)]⟩, ?_⟩
  ext p
  simp only [HingeRepr.eval_mk, lin2_apply, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, triangleHinge]
  ring_nf

private theorem triangleHinge_eq_of_le {x y : ℝ} (hxy : x ≤ y) :
    triangleHinge (pt2 x y) =
      x + y - 2 * (y - x) - |x + 2 * y - 2| - |2 * x + y - 2| + 2 * |x - 1| + 2 * |y - 1| := by
  simp only [triangleHinge, pt2_apply_zero, pt2_apply_one,
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]

private theorem triangleHinge_swap (x y : ℝ) :
    triangleHinge (pt2 x y) = triangleHinge (pt2 y x) := by
  have h1 : x + 2 * y - 2 = 2 * y + x - 2 := by ring
  have h2 : 2 * x + y - 2 = y + 2 * x - 2 := by ring
  simp only [triangleHinge, pt2_apply_zero, pt2_apply_one, abs_sub_comm x y]
  rw [h1, h2]
  ring

private theorem triangleHinge_pos_iff_of_le {x y : ℝ} (hxy : x ≤ y) :
    0 < triangleHinge (pt2 x y) ↔ 0 < x ∧ 0 < y ∧ x + y < 2 := by
  rw [triangleHinge_eq_of_le hxy]
  rcases le_or_gt (x - 1) 0 with hx1 | hx1
  · rw [abs_of_nonpos hx1]
    rcases le_or_gt (y - 1) 0 with hy1 | hy1 <;>
      rcases le_or_gt (x + 2 * y - 2) 0 with ha | ha <;>
      rcases le_or_gt (2 * x + y - 2) 0 with hb | hb <;>
      (try rw [abs_of_nonpos hy1]) <;> (try rw [abs_of_pos hy1]) <;>
      (try rw [abs_of_nonpos ha]) <;> (try rw [abs_of_pos ha]) <;>
      (try rw [abs_of_nonpos hb]) <;> (try rw [abs_of_pos hb]) <;>
      exact ⟨fun h => ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ => by linarith⟩
  · rw [abs_of_pos hx1, abs_of_pos (by linarith : 0 < y - 1),
      abs_of_pos (by linarith : 0 < x + 2 * y - 2), abs_of_pos (by linarith : 0 < 2 * x + y - 2)]
    exact ⟨fun h => ⟨by linarith, by linarith, by linarith⟩, fun ⟨h1, h2, h3⟩ => by linarith⟩

/-- The positivity set of `triangleHinge` is the open triangle
`{p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 2}` with vertices `(0, 0)`, `(2, 0)`, and `(0, 2)`. -/
theorem positivitySet_triangleHinge :
    positivitySet triangleHinge =
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 2} := by
  ext p
  have hp : p = pt2 (p 0) (p 1) := by
    ext i; fin_cases i <;> simp [pt2]
  rw [mem_positivitySet_iff, Set.mem_ofPred_eq]
  conv_lhs => rw [hp]
  rcases le_total (p 0) (p 1) with hxy | hyx
  · exact triangleHinge_pos_iff_of_le hxy
  · rw [triangleHinge_swap, triangleHinge_pos_iff_of_le hyx]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩

/-- The open triangle `{p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 2}` is a positivity set. -/
theorem isPositivitySet_openTriangle :
    IsPositivitySet {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 2} := by
  rw [isPositivitySet_iff]
  exact ⟨triangleHinge, isHingeFunction_triangleHinge, positivitySet_triangleHinge⟩

/-- Counterexample showing that `positivitySet triangleHinge` is not contained in the convex hull
of the repeated vertex list `{(0, 0), (2, 0), (2, 0)}` printed in `hinges.tex` line 184: the point
`(1 / 2, 1 / 2)` lies in `positivitySet triangleHinge`, whereas every point in
`convexHull ℝ {pt2 0 0, pt2 2 0, pt2 2 0}` has second coordinate `0`. -/
theorem not_positivitySet_triangleHinge_subset_convexHull_00_20 :
    ¬ (positivitySet triangleHinge ⊆
      convexHull ℝ ({pt2 0 0, pt2 2 0, pt2 2 0} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro hsub
  have hmem : pt2 (1 / 2) (1 / 2) ∈ positivitySet triangleHinge := by
    rw [positivitySet_triangleHinge, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]
    norm_num
  have hconv : pt2 (1 / 2) (1 / 2) ∈
      convexHull ℝ ({pt2 0 0, pt2 2 0, pt2 2 0} : Set (EuclideanSpace ℝ (Fin 2))) := hsub hmem
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  have hL_conv : Convex ℝ L := by
    refine (convex_singleton (0 : ℝ)).linear_preimage
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap
  have hL_sub : ({pt2 0 0, pt2 2 0, pt2 2 0} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ L := by
    intro p hp
    rcases hp with rfl | rfl | rfl <;> simp [L]
  have hy0 : (pt2 (1 / 2) (1 / 2)) 1 = 0 := convexHull_min hL_sub hL_conv hconv
  simp only [pt2_apply_one] at hy0
  norm_num at hy0

end TriangleExample

section FourFanExample

/-- The shifted 4-fan hinge function
`h(x, y) = |x| + |y| + |y - 2x| + |2y - x| - |y - 3x| - |3y - x| - 1`. -/
noncomputable def fourFanHinge (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |p 0| + |p 1| + |p 1 - 2 * p 0| + |2 * p 1 - p 0| - |p 1 - 3 * p 0| - |3 * p 1 - p 0| - 1

/-- `fourFanHinge` is a hinge function. -/
theorem isHingeFunction_fourFanHinge : IsHingeFunction fourFanHinge := by
  rw [isHingeFunction_iff_hingeRepr]
  refine ⟨⟨lin2 0 0 (-1),
    [lin2 1 0 0, lin2 0 1 0, lin2 (-2) 1 0, lin2 (-1) 2 0],
    [lin2 (-3) 1 0, lin2 (-1) 3 0]⟩, ?_⟩
  ext p
  simp only [HingeRepr.eval_mk, lin2_apply, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, fourFanHinge]
  ring_nf

/-- `fourFanHinge` is strictly positive at four points in the four separated open sectors. -/
theorem fourFanHinge_pos_witnesses :
    pt2 1 3 ∈ positivitySet fourFanHinge ∧
    pt2 3 1 ∈ positivitySet fourFanHinge ∧
    pt2 (-1) (-3) ∈ positivitySet fourFanHinge ∧
    pt2 (-3) (-1) ∈ positivitySet fourFanHinge := by
  simp only [mem_positivitySet_iff, fourFanHinge, pt2_apply_zero, pt2_apply_one]
  norm_num

/-- `fourFanHinge` is strictly negative (`= -1`) along the four separating lines `x = 0`, `y = 0`,
`y = x`, and `y = -x`, separating `positivitySet fourFanHinge` into four components. -/
theorem fourFanHinge_neg_on_separating_lines (p : EuclideanSpace ℝ (Fin 2))
    (hline : p 0 = 0 ∨ p 1 = 0 ∨ p 1 = p 0 ∨ p 1 = -p 0) :
    fourFanHinge p = -1 := by
  have habs : ∀ (c t : ℝ), 0 < c → |c * t| = c * |t| := fun c t hc => by
    rw [abs_mul, abs_of_pos hc]
  dsimp [fourFanHinge]
  rcases hline with hx | hy | hxy | hnxy
  · rw [hx]
    have s1 : p 1 - 2 * 0 = p 1 := by ring
    have s2 : 2 * p 1 - 0 = 2 * p 1 := by ring
    have s3 : p 1 - 3 * 0 = p 1 := by ring
    have s4 : 3 * p 1 - 0 = 3 * p 1 := by ring
    rw [abs_zero, s1, s2, s3, s4, habs 2 _ (by norm_num), habs 3 _ (by norm_num)]
    ring
  · rw [hy]
    have s1 : 0 - 2 * p 0 = -(2 * p 0) := by ring
    have s2 : 2 * 0 - p 0 = -p 0 := by ring
    have s3 : 0 - 3 * p 0 = -(3 * p 0) := by ring
    have s4 : 3 * 0 - p 0 = -p 0 := by ring
    rw [abs_zero, s1, s2, s3, s4]
    simp only [abs_neg, habs 2 _ (by norm_num), habs 3 _ (by norm_num)]
    ring
  · rw [hxy]
    have s1 : p 0 - 2 * p 0 = -p 0 := by ring
    have s2 : 2 * p 0 - p 0 = p 0 := by ring
    have s3 : p 0 - 3 * p 0 = -(2 * p 0) := by ring
    have s4 : 3 * p 0 - p 0 = 2 * p 0 := by ring
    rw [s1, s2, s3, s4]
    simp only [abs_neg, habs 2 _ (by norm_num)]
    ring
  · rw [hnxy]
    have s1 : -p 0 - 2 * p 0 = -(3 * p 0) := by ring
    have s2 : 2 * -p 0 - p 0 = -(3 * p 0) := by ring
    have s3 : -p 0 - 3 * p 0 = -(4 * p 0) := by ring
    have s4 : 3 * -p 0 - p 0 = -(4 * p 0) := by ring
    rw [s1, s2, s3, s4]
    simp only [abs_neg, habs 3 _ (by norm_num), habs 4 _ (by norm_num)]
    ring

/-- First open sector component of `positivitySet fourFanHinge`:
`{p | 1 / 2 < p 0 ∧ 4 * p 0 + 1 < 2 * p 1}`. -/
def fourFanComp1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 1 / 2 < p 0 ∧ 4 * p 0 + 1 < 2 * p 1}

/-- Second open sector component of `positivitySet fourFanHinge`:
`{p | 1 / 2 < p 1 ∧ 4 * p 1 + 1 < 2 * p 0}`. -/
def fourFanComp2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 1 / 2 < p 1 ∧ 4 * p 1 + 1 < 2 * p 0}

/-- Third open sector component of `positivitySet fourFanHinge`:
`{p | p 0 < -1 / 2 ∧ 2 * p 1 < 4 * p 0 - 1}`. -/
def fourFanComp3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 < -1 / 2 ∧ 2 * p 1 < 4 * p 0 - 1}

/-- Fourth open sector component of `positivitySet fourFanHinge`:
`{p | p 1 < -1 / 2 ∧ 2 * p 0 < 4 * p 1 - 1}`. -/
def fourFanComp4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 < -1 / 2 ∧ 2 * p 0 < 4 * p 1 - 1}

private theorem fourFanHinge_swap (x y : ℝ) :
    fourFanHinge (pt2 x y) = fourFanHinge (pt2 y x) := by
  simp only [fourFanHinge, pt2_apply_zero, pt2_apply_one,
    abs_sub_comm x (2 * y), abs_sub_comm y (2 * x),
    abs_sub_comm x (3 * y), abs_sub_comm y (3 * x)]
  ring

private theorem fourFanHinge_neg (p : EuclideanSpace ℝ (Fin 2)) :
    fourFanHinge (-p) = fourFanHinge p := by
  have h1 : -p 1 - 2 * -p 0 = -(p 1 - 2 * p 0) := by ring
  have h2 : 2 * -p 1 - -p 0 = -(2 * p 1 - p 0) := by ring
  have h3 : -p 1 - 3 * -p 0 = -(p 1 - 3 * p 0) := by ring
  have h4 : 3 * -p 1 - -p 0 = -(3 * p 1 - p 0) := by ring
  simp only [fourFanHinge, PiLp.neg_apply, h1, h2, h3, h4, abs_neg]

private theorem fourFanHinge_eq_neg_one_of_nonneg_nonpos {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    fourFanHinge (pt2 x y) = -1 := by
  simp only [fourFanHinge, pt2_apply_zero, pt2_apply_one]
  rw [abs_of_nonneg hx, abs_of_nonpos hy,
    abs_of_nonpos (by linarith : y - 2 * x ≤ 0),
    abs_of_nonpos (by linarith : 2 * y - x ≤ 0),
    abs_of_nonpos (by linarith : y - 3 * x ≤ 0),
    abs_of_nonpos (by linarith : 3 * y - x ≤ 0)]
  ring

private theorem fourFanHinge_pos_iff_of_nonneg_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 < fourFanHinge (pt2 x y) ↔ 1 / 2 < x ∧ 4 * x + 1 < 2 * y := by
  simp only [fourFanHinge, pt2_apply_zero, pt2_apply_one]
  rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ y),
    abs_of_nonneg (by linarith : 0 ≤ 2 * y - x),
    abs_of_nonneg (by linarith : 0 ≤ 3 * y - x)]
  rcases le_or_gt y (2 * x) with h2 | h2
  · rw [abs_of_nonpos (by linarith : y - 2 * x ≤ 0),
      abs_of_nonpos (by linarith : y - 3 * x ≤ 0)]
    exact ⟨fun h => by linarith, fun ⟨_, _⟩ => by linarith⟩
  · rw [abs_of_pos (by linarith : 0 < y - 2 * x)]
    rcases le_or_gt y (3 * x) with h3 | h3
    · rw [abs_of_nonpos (by linarith : y - 3 * x ≤ 0)]
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨_, h⟩ => by linarith⟩
    · rw [abs_of_pos (by linarith : 0 < y - 3 * x)]
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h, _⟩ => by linarith⟩

/-- Exact characterization of the positivity set of `fourFanHinge` as the union of four disjoint
open sector components. -/
theorem positivitySet_fourFanHinge :
    positivitySet fourFanHinge =
      fourFanComp1 ∪ fourFanComp2 ∪ fourFanComp3 ∪ fourFanComp4 := by
  ext p
  have hp : p = pt2 (p 0) (p 1) := by ext i; fin_cases i <;> simp [pt2]
  have hnp : -p = pt2 (-p 0) (-p 1) := by ext i; fin_cases i <;> simp [pt2]
  rw [mem_positivitySet_iff]
  simp only [Set.mem_union, fourFanComp1, fourFanComp2, fourFanComp3, fourFanComp4,
    Set.mem_ofPred_eq]
  constructor
  · intro hpos
    rcases lt_trichotomy (p 0) 0 with hx0 | hx0 | hx0 <;>
      rcases lt_trichotomy (p 1) 0 with hy0 | hy0 | hy0
    · have hpos' : 0 < fourFanHinge (-p) := by rwa [fourFanHinge_neg]
      rw [hnp] at hpos'
      rcases le_total (-p 0) (-p 1) with hle | hle
      · obtain ⟨h1, h2⟩ := (fourFanHinge_pos_iff_of_nonneg_le (by linarith) hle).mp hpos'
        exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      · rw [fourFanHinge_swap] at hpos'
        obtain ⟨h1, h2⟩ := (fourFanHinge_pos_iff_of_nonneg_le (by linarith) hle).mp hpos'
        exact Or.inr ⟨by linarith, by linarith⟩
    · rw [hp, fourFanHinge_swap, fourFanHinge_eq_neg_one_of_nonneg_nonpos hy0.ge hx0.le] at hpos
      linarith
    · rw [hp, fourFanHinge_swap, fourFanHinge_eq_neg_one_of_nonneg_nonpos hy0.le hx0.le] at hpos
      linarith
    · rw [fourFanHinge_neg_on_separating_lines p (Or.inl hx0)] at hpos; linarith
    · rw [fourFanHinge_neg_on_separating_lines p (Or.inl hx0)] at hpos; linarith
    · rw [fourFanHinge_neg_on_separating_lines p (Or.inl hx0)] at hpos; linarith
    · rw [hp, fourFanHinge_eq_neg_one_of_nonneg_nonpos hx0.le hy0.le] at hpos; linarith
    · rw [fourFanHinge_neg_on_separating_lines p (Or.inr (Or.inl hy0))] at hpos; linarith
    · rw [hp] at hpos
      rcases le_total (p 0) (p 1) with hle | hle
      · exact Or.inl (Or.inl (Or.inl
          ((fourFanHinge_pos_iff_of_nonneg_le hx0.le hle).mp hpos)))
      · rw [fourFanHinge_swap] at hpos
        exact Or.inl (Or.inl (Or.inr
          ((fourFanHinge_pos_iff_of_nonneg_le hy0.le hle).mp hpos)))
  · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · rw [hp]
      exact (fourFanHinge_pos_iff_of_nonneg_le (by linarith) (by linarith)).mpr ⟨h1, h2⟩
    · rw [hp, fourFanHinge_swap]
      exact (fourFanHinge_pos_iff_of_nonneg_le (by linarith) (by linarith)).mpr ⟨h1, h2⟩
    · rw [← fourFanHinge_neg, hnp]
      exact (fourFanHinge_pos_iff_of_nonneg_le (by linarith) (by linarith)).mpr
        ⟨by linarith, by linarith⟩
    · rw [← fourFanHinge_neg, hnp, fourFanHinge_swap]
      exact (fourFanHinge_pos_iff_of_nonneg_le (by linarith) (by linarith)).mpr
        ⟨by linarith, by linarith⟩

/-- The union of the four open sector components `fourFanComp1 ∪ fourFanComp2 ∪ fourFanComp3 ∪
fourFanComp4` is a positivity set. -/
theorem isPositivitySet_fourFan :
    IsPositivitySet (fourFanComp1 ∪ fourFanComp2 ∪ fourFanComp3 ∪ fourFanComp4) := by
  rw [isPositivitySet_iff]
  exact ⟨fourFanHinge, isHingeFunction_fourFanHinge, positivitySet_fourFanHinge⟩

private theorem isOpen_and_convex_inter_lin2 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | lin2 a₁ b₁ c₁ p < 0 ∧ lin2 a₂ b₂ c₂ p < 0} ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | lin2 a₁ b₁ c₁ p < 0 ∧ lin2 a₂ b₂ c₂ p < 0} := by
  have heq :
      {p : EuclideanSpace ℝ (Fin 2) | lin2 a₁ b₁ c₁ p < 0 ∧ lin2 a₂ b₂ c₂ p < 0} =
        (lin2 a₁ b₁ c₁ ⁻¹' Set.Iio 0) ∩ (lin2 a₂ b₂ c₂ ⁻¹' Set.Iio 0) := by
    ext p; simp
  rw [heq]
  exact ⟨(isOpen_lt (lin2 a₁ b₁ c₁).continuous continuous_const).inter
      (isOpen_lt (lin2 a₂ b₂ c₂).continuous continuous_const),
    ((convex_Iio (0 : ℝ)).affine_preimage (lin2 a₁ b₁ c₁).toAffineMap).inter
      ((convex_Iio (0 : ℝ)).affine_preimage (lin2 a₂ b₂ c₂).toAffineMap)⟩

private theorem isOpen_and_convex_of_eq_lin2 {S : Set (EuclideanSpace ℝ (Fin 2))}
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hS : ∀ p, p ∈ S ↔ lin2 a₁ b₁ c₁ p < 0 ∧ lin2 a₂ b₂ c₂ p < 0) :
    IsOpen S ∧ Convex ℝ S := by
  have heq : S = {p | lin2 a₁ b₁ c₁ p < 0 ∧ lin2 a₂ b₂ c₂ p < 0} := Set.ext hS
  rw [heq]
  exact isOpen_and_convex_inter_lin2 a₁ b₁ c₁ a₂ b₂ c₂

/-- `positivitySet fourFanHinge` has exactly four connected components, corresponding to
`fourFanComp1`, `fourFanComp2`, `fourFanComp3`, and `fourFanComp4`. -/
theorem fourFanHinge_connectedComponents :
    Nonempty (ConnectedComponents (positivitySet fourFanHinge) ≃ Fin 4) := by
  let C : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => fourFanComp1
    | 1 => fourFanComp2
    | 2 => fourFanComp3
    | 3 => fourFanComp4
  have hC_sub : ∀ i, C i ⊆ positivitySet fourFanHinge := fun i => by
    rw [positivitySet_fourFanHinge]
    fin_cases i <;> intro p hp <;> dsimp only [C] at hp <;>
      simp only [Set.mem_union] <;> tauto
  have hC_ne : ∀ i, (C i).Nonempty := fun i => by
    fin_cases i
    · refine ⟨pt2 1 3, ?_⟩
      simp only [C, fourFanComp1, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]; norm_num
    · refine ⟨pt2 3 1, ?_⟩
      simp only [C, fourFanComp2, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]; norm_num
    · refine ⟨pt2 (-1) (-3), ?_⟩
      simp only [C, fourFanComp3, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]; norm_num
    · refine ⟨pt2 (-3) (-1), ?_⟩
      simp only [C, fourFanComp4, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]; norm_num
  have hC_oc : ∀ i, IsOpen (C i) ∧ Convex ℝ (C i) := fun i => by
    fin_cases i
    · refine isOpen_and_convex_of_eq_lin2 (-1) 0 (1 / 2) 4 (-2) 1 fun p => ?_
      dsimp only [C]; rw [fourFanComp1, Set.mem_ofPred_eq, lin2_apply, lin2_apply]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    · refine isOpen_and_convex_of_eq_lin2 0 (-1) (1 / 2) (-2) 4 1 fun p => ?_
      dsimp only [C]; rw [fourFanComp2, Set.mem_ofPred_eq, lin2_apply, lin2_apply]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    · refine isOpen_and_convex_of_eq_lin2 1 0 (1 / 2) (-4) 2 1 fun p => ?_
      dsimp only [C]; rw [fourFanComp3, Set.mem_ofPred_eq, lin2_apply, lin2_apply]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    · refine isOpen_and_convex_of_eq_lin2 0 1 (1 / 2) 2 (-4) 1 fun p => ?_
      dsimp only [C]; rw [fourFanComp4, Set.mem_ofPred_eq, lin2_apply, lin2_apply]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (dsimp only [C] at hpi hpj
         rcases hpi with ⟨h1, h2⟩
         rcases hpj with ⟨h3, h4⟩
         linarith)
  let U : Fin 4 → Set (positivitySet fourFanHinge) := fun i => Subtype.val ⁻¹' C i
  have hU_open : ∀ i, IsOpen (U i) := fun i => (hC_oc i).1.preimage continuous_subtype_val
  have hU_union : (⋃ i, U i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x.1 ∈ fourFanComp1 ∪ fourFanComp2 ∪ fourFanComp3 ∪ fourFanComp4 :=
      positivitySet_fourFanHinge ▸ x.2
    rcases hx with ((h1 | h2) | h3) | h4
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
    · exact ⟨2, h3⟩
    · exact ⟨3, h4⟩
  have hU_disj : Pairwise (Function.onFun Disjoint U) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hC_disj hij) hxi hxj
  have hU_clopen : ∀ i, IsClopen (U i) := fun i => by
    have hcompl : (U i)ᶜ = ⋃ j : {j : Fin 4 // j ≠ i}, U j.1 := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hxi
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU_union ▸ Set.mem_univ x)
        exact ⟨j, fun hij => hxi (hij ▸ hj), hj⟩
      · rintro ⟨j, hij, hxj⟩ hxi
        exact Set.disjoint_left.mp (hU_disj hij.symm) hxi hxj
    have hclosed : IsClosed (U i) := isOpen_compl_iff.mp (by
      rw [hcompl]; exact isOpen_iUnion fun j => hU_open j.1)
    exact ⟨hclosed, hU_open i⟩
  have hU_conn : ∀ i, IsConnected (U i) := fun i => by
    obtain ⟨p, hp⟩ := hC_ne i
    refine ⟨⟨⟨p, hC_sub i hp⟩, hp⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_val,
      Set.inter_eq_right.mpr (hC_sub i)]
    exact (hC_oc i).2.isPreconnected
  exact ⟨ConnectedComponents.equivOfIsClopenOfIsConnected hU_clopen hU_disj hU_union hU_conn⟩

end FourFanExample

section ThreeFanCounterexample

/-- The open 3-fan in $\mathbb{R}^2$ bounded by the three lines $y = 0$, $y = x$, and $y = -x$. -/
def threeFanCone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 1 ∧ p 1 < p 0} ∪ {p | 0 < p 1 ∧ p 1 < -p 0} ∪ {p | p 1 < p 0 ∧ p 1 < -p 0}

/-- `threeFanCone` is a polytopal cone. -/
theorem isPolytopalCone_threeFanCone : IsPolytopalCone threeFanCone := by
  rw [isPolytopalCone_iff]
  refine ⟨?_, ?_⟩
  · refine isPolytopalSet_union (isPolytopalSet_union ?_ ?_) ?_
    · rw [isPolytopalSet_def]
      refine ⟨1, fun _ => {p | 0 < p 1 ∧ p 1 < p 0}, fun _ => ?_, (Set.iUnion_const _).symm⟩
      rw [isOpenPolyhedron_def]
      refine ⟨2, ![lin2 0 (-1) 0, lin2 (-1) 1 0], ?_⟩
      ext p; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, lin2_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rw [isPolytopalSet_def]
      refine ⟨1, fun _ => {p | 0 < p 1 ∧ p 1 < -p 0}, fun _ => ?_, (Set.iUnion_const _).symm⟩
      rw [isOpenPolyhedron_def]
      refine ⟨2, ![lin2 0 (-1) 0, lin2 1 1 0], ?_⟩
      ext p; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, lin2_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rw [isPolytopalSet_def]
      refine ⟨1, fun _ => {p | p 1 < p 0 ∧ p 1 < -p 0}, fun _ => ?_, (Set.iUnion_const _).symm⟩
      rw [isOpenPolyhedron_def]
      refine ⟨2, ![lin2 (-1) 1 0, lin2 1 1 0], ?_⟩
      ext p; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, lin2_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · rw [isCone_def]
    intro p hp r hr
    simp only [threeFanCone, Set.mem_union, Set.mem_ofPred_eq, PiLp.smul_apply,
      smul_eq_mul] at hp ⊢
    rcases hp with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · left; left; exact ⟨mul_pos hr h1, mul_lt_mul_of_pos_left h2 hr⟩
    · left; right; exact ⟨mul_pos hr h1, by nlinarith⟩
    · right; exact ⟨mul_lt_mul_of_pos_left h1 hr, by nlinarith⟩

/-- Every point `p ∈ threeFanCone` satisfies `-p ∉ threeFanCone`,
so `asymSet threeFanCone = threeFanCone`. -/
theorem asymSet_threeFanCone : asymSet threeFanCone = threeFanCone := by
  ext p
  simp only [mem_asymSet_iff, threeFanCone, Set.mem_union, Set.mem_ofPred_eq, PiLp.neg_apply,
    and_iff_left_iff_imp]
  rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) ((⟨g1, g2⟩ | ⟨g1, g2⟩) | ⟨g1, g2⟩) <;> linarith

private theorem pt2_mem_frontier_threeFanCone {x y : ℝ}
    (hmem : ∀ ε > 0, ∃ z ∈ threeFanCone, dist z (pt2 x y) < ε)
    (hnot : pt2 x y ∉ threeFanCone) : pt2 x y ∈ frontier threeFanCone := by
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, ?_⟩
  · obtain ⟨z, hz, hdist⟩ := hmem ε hε
    exact ⟨z, hz, by rwa [dist_comm]⟩
  · rwa [isPolytopalCone_threeFanCone.isOpen.interior_eq]

/-- The six boundary rays along $y = 0$, $y = x$, and $y = -x$ lie in `symBoundary threeFanCone`,
so `Submodule.span ℝ (symBoundary threeFanCone) = ⊤`. -/
theorem span_symBoundary_threeFanCone :
    Submodule.span ℝ (symBoundary threeFanCone) = ⊤ := by
  have h10 : pt2 1 0 ∈ symBoundary threeFanCone := by
    rw [mem_symBoundary_iff]
    refine ⟨pt2_mem_frontier_threeFanCone (fun ε hε => ?_) (by simp [threeFanCone]), ?_⟩
    · refine ⟨pt2 1 (min (ε / 2) (1 / 2)), ?_, ?_⟩
      · simp only [threeFanCone, Set.mem_union, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]
        left; left; exact ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      · refine dist_pt2_y_lt ?_
        rw [sub_zero, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · have hneg : -pt2 1 0 = pt2 (-1) 0 := by ext i; fin_cases i <;> simp [pt2]
      rw [hneg]
      refine pt2_mem_frontier_threeFanCone (fun ε hε => ?_) (by simp [threeFanCone])
      refine ⟨pt2 (-1) (min (ε / 2) (1 / 2)), ?_, ?_⟩
      · simp only [threeFanCone, Set.mem_union, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]
        left; right; exact ⟨by positivity, by linarith [min_le_right (ε / 2) (1 / 2)]⟩
      · refine dist_pt2_y_lt ?_
        rw [sub_zero, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h11 : pt2 1 1 ∈ symBoundary threeFanCone := by
    rw [mem_symBoundary_iff]
    refine ⟨pt2_mem_frontier_threeFanCone (fun ε hε => ?_) (by simp [threeFanCone]), ?_⟩
    · refine ⟨pt2 1 (1 - min (ε / 2) (1 / 2)), ?_, ?_⟩
      · simp only [threeFanCone, Set.mem_union, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]
        left; left; refine ⟨?_, ?_⟩
        · linarith [min_le_right (ε / 2) (1 / 2)]
        · linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
      · refine dist_pt2_y_lt ?_
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · rw [pt2_neg]
      refine pt2_mem_frontier_threeFanCone (fun ε hε => ?_) (by simp [threeFanCone])
      refine ⟨pt2 (-1) (-1 - min (ε / 2) (1 / 2)), ?_, ?_⟩
      · simp only [threeFanCone, Set.mem_union, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]
        right; refine ⟨?_, ?_⟩
        · linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
        · linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
      · refine dist_pt2_y_lt ?_
        have hsub : -1 - min (ε / 2) (1 / 2) - -1 = -min (ε / 2) (1 / 2) := by ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  rw [eq_top_iff]
  intro x _
  have hx : x = (x 0 - x 1) • pt2 1 0 + x 1 • pt2 1 1 := by
    ext i; fin_cases i <;> simp [pt2]
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span h10))
    (Submodule.smul_mem _ _ (Submodule.subset_span h11))

/-- The open 3-fan `threeFanCone` fails the local necessary condition and is not a positivity
set. -/
theorem not_isPositivitySet_threeFanCone : ¬ IsPositivitySet threeFanCone := by
  have hwit : pt2 2 1 ∈ threeFanCone := by
    simp only [threeFanCone, Set.mem_union, Set.mem_ofPred_eq, pt2_apply_zero, pt2_apply_one]
    left; left; norm_num
  have hlocal : localCone threeFanCone 0 = threeFanCone :=
    isPolytopalCone_threeFanCone.isCone.localCone_zero_eq
  refine not_isPositivitySet_of_span_symBoundary_inter_convexHull_nonempty
    isPolytopalCone_threeFanCone.isPolytopalSet 0 ⟨pt2 2 1, ?_, ?_⟩
  · rw [hlocal, span_symBoundary_threeFanCone]; trivial
  · rw [hlocal, asymSet_threeFanCone]; exact subset_convexHull ℝ threeFanCone hwit

end ThreeFanCounterexample

section NonHinge3DCounterexample

/-- The symmetric piecewise-linear function $f(x, y, z) = \max\{x, y, z, -x, -y, -z, 0\}$
on $\mathbb{R}^3$. -/
noncomputable def symMax3 (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max |p 0| (max |p 1| |p 2|)

/-- `symMax3` is even (centrally symmetric). -/
theorem even_symMax3 : Function.Even symMax3 := by
  intro p
  simp [symMax3]

/-- `symMax3` is positively homogeneous of degree `1`. -/
theorem isPositivelyHomogeneous_symMax3 :
    MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) symMax3 := by
  intro r hr p
  simp only [symMax3, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, Real.rpow_one]
  rw [mul_max_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le]

/-- `symMax3` is globally piecewise affine on `EuclideanSpace ℝ (Fin 3)`, so it satisfies all
hypotheses of the 2D homogeneous hinge classification lemma except the ambient dimension `2`. -/
theorem isPiecewiseAffineOn_symMax3 : TauCeti.IsPiecewiseAffineOn symMax3 Set.univ := by
  have habs : ∀ j : Fin 3,
      TauCeti.IsPiecewiseAffineOn (fun p : EuclideanSpace ℝ (Fin 3) => |p j|) Set.univ :=
    fun j => by
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
      simpa [L] using (ContinuousLinearMap.isPiecewiseAffineOn L Set.univ).abs
  exact (habs 0).sup ((habs 1).sup (habs 2))

/-- The planar slice $g(x, y) = f(x, y, 1 + x + y)$ on $\mathbb{R}^2$. -/
noncomputable def pullbackSymMax3 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max |p 0| (max |p 1| |1 + p 0 + p 1|)

private noncomputable def liftAff3 :
    EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    p0.smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    p1.smulRight (EuclideanSpace.single 1 (1 : ℝ)) +
    (p0 + p1).smulRight (EuclideanSpace.single 2 (1 : ℝ))
  L.toContinuousAffineMap + ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace.single 2 (1 : ℝ))

private theorem symMax3_liftAff3 (p : EuclideanSpace ℝ (Fin 2)) :
    symMax3 (liftAff3 p) = pullbackSymMax3 p := by
  have h0 : liftAff3 p 0 = p 0 := by simp [liftAff3]
  have h1 : liftAff3 p 1 = p 1 := by simp [liftAff3]
  have h2 : liftAff3 p 2 = 1 + p 0 + p 1 := by
    simp only [liftAff3, ContinuousAffineMap.add_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply, add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
      PiLp.add_apply, PiLp.single_apply]
    norm_num; ring
  simp [symMax3, pullbackSymMax3, h0, h1, h2]

private theorem hasGradientAt_pullbackSymMax3_of_lin2
    (L₁ L₂ L₃ L₄ L₅ : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ)
    {q g : EuclideanSpace ℝ (Fin 2)} (c : ℝ)
    (h1 : L₁ q < 0) (h2 : L₂ q < 0) (h3 : L₃ q < 0) (h4 : L₄ q < 0) (h5 : L₅ q < 0)
    (heq : ∀ x, L₁ x < 0 → L₂ x < 0 → L₃ x < 0 → L₄ x < 0 → L₅ x < 0 →
      pullbackSymMax3 x = c + inner ℝ g x) :
    HasGradientAt pullbackSymMax3 g q := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) |
      L₁ x < 0 ∧ L₂ x < 0 ∧ L₃ x < 0 ∧ L₄ x < 0 ∧ L₅ x < 0} := by
    have hset : {x : EuclideanSpace ℝ (Fin 2) |
        L₁ x < 0 ∧ L₂ x < 0 ∧ L₃ x < 0 ∧ L₄ x < 0 ∧ L₅ x < 0} =
        {x | L₁ x < 0} ∩ ({x | L₂ x < 0} ∩ ({x | L₃ x < 0} ∩
          ({x | L₄ x < 0} ∩ {x | L₅ x < 0}))) := by
      ext x; simp
    rw [hset]
    exact (isOpen_lt L₁.continuous continuous_const).inter
      ((isOpen_lt L₂.continuous continuous_const).inter
        ((isOpen_lt L₃.continuous continuous_const).inter
          ((isOpen_lt L₄.continuous continuous_const).inter
            (isOpen_lt L₅.continuous continuous_const))))
  let A : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c +
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g).toContinuousAffineMap
  have hA : A.contLinear = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g := by
    simp [A]
  have hgrad : HasGradientAt (fun x => A x) g q := by
    have hf := A.hasFDerivAt (x := q)
    rw [hA] at hf
    simpa using hf.hasGradientAt
  refine hgrad.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds ⟨h1, h2, h3, h4, h5⟩] with x ⟨hx1, hx2, hx3, hx4, hx5⟩
  simpa [A, Function.const_apply] using heq x hx1 hx2 hx3 hx4 hx5

private theorem hasGradientAt_pullbackSymMax3_of_gt_zero
    {q : EuclideanSpace ℝ (Fin 2)} (hq0 : q 0 < 0) (hq1 : q 1 < 0)
    (h01 : q 0 < q 1) (hpos2 : 0 < 1 + q 0 + q 1) (h02 : 1 + q 0 + q 1 < -q 0) :
    HasGradientAt pullbackSymMax3 (pt2 (-1) 0) q := by
  refine hasGradientAt_pullbackSymMax3_of_lin2
    (lin2 1 0 0) (lin2 0 1 0) (lin2 1 (-1) 0) (lin2 (-1) (-1) (-1)) (lin2 2 1 1) 0
    (by simpa [lin2_apply] using hq0)
    (by simpa [lin2_apply] using hq1)
    (by simp only [lin2_apply]; linarith)
    (by simp only [lin2_apply]; linarith)
    (by simp only [lin2_apply]; linarith)
    fun x hx0 hx1 hx01 hxpos2 hx02 => ?_
  simp only [lin2_apply] at hx0 hx1 hx01 hxpos2 hx02
  have ha0 : |x 0| = -x 0 := abs_of_neg (by linarith)
  have ha1 : |x 1| = -x 1 := abs_of_neg (by linarith)
  have ha2 : |1 + x 0 + x 1| = 1 + x 0 + x 1 := abs_of_pos (by linarith)
  dsimp [pullbackSymMax3]
  rw [ha0, ha1, ha2, max_eq_left (max_le (by linarith) (by linarith)),
    PiLp.inner_apply, Fin.sum_univ_two]
  simp [pt2, RCLike.inner_apply]

private theorem hasGradientAt_pullbackSymMax3_of_gt_one
    {q : EuclideanSpace ℝ (Fin 2)} (hq0 : q 0 < 0) (hq1 : q 1 < 0)
    (h10 : q 1 < q 0) (hpos2 : 0 < 1 + q 0 + q 1) (h12 : 1 + q 0 + q 1 < -q 1) :
    HasGradientAt pullbackSymMax3 (pt2 0 (-1)) q := by
  refine hasGradientAt_pullbackSymMax3_of_lin2
    (lin2 1 0 0) (lin2 0 1 0) (lin2 (-1) 1 0) (lin2 (-1) (-1) (-1)) (lin2 1 2 1) 0
    (by simpa [lin2_apply] using hq0)
    (by simpa [lin2_apply] using hq1)
    (by simp only [lin2_apply]; linarith)
    (by simp only [lin2_apply]; linarith)
    (by simp only [lin2_apply]; linarith)
    fun x hx0 hx1 hx10 hxpos2 hx12 => ?_
  simp only [lin2_apply] at hx0 hx1 hx10 hxpos2 hx12
  have ha0 : |x 0| = -x 0 := abs_of_neg (by linarith)
  have ha1 : |x 1| = -x 1 := abs_of_neg (by linarith)
  have ha2 : |1 + x 0 + x 1| = 1 + x 0 + x 1 := abs_of_pos (by linarith)
  have hinner : max (-x 1) (1 + x 0 + x 1) = -x 1 := max_eq_left (by linarith)
  dsimp [pullbackSymMax3]
  rw [ha0, ha1, ha2, hinner, max_eq_right (by linarith),
    PiLp.inner_apply, Fin.sum_univ_two]
  simp [pt2, RCLike.inner_apply]

private theorem hasGradientAt_pullbackSymMax3_of_gt_two
    {q : EuclideanSpace ℝ (Fin 2)} (hq0 : q 0 < 0) (hq1 : q 1 < 0)
    (h20 : -q 0 < 1 + q 0 + q 1) (h21 : -q 1 < 1 + q 0 + q 1) :
    HasGradientAt pullbackSymMax3 (pt2 1 1) q := by
  refine hasGradientAt_pullbackSymMax3_of_lin2
    (lin2 1 0 0) (lin2 0 1 0) (lin2 (-2) (-1) (-1)) (lin2 (-1) (-2) (-1)) (lin2 0 1 0) 1
    (by simpa [lin2_apply] using hq0)
    (by simpa [lin2_apply] using hq1)
    (by simp only [lin2_apply]; linarith)
    (by simp only [lin2_apply]; linarith)
    (by simpa [lin2_apply] using hq1)
    fun x hx0 hx1 hx20 hx21 _ => ?_
  simp only [lin2_apply] at hx0 hx1 hx20 hx21
  have ha0 : |x 0| = -x 0 := abs_of_neg (by linarith)
  have ha1 : |x 1| = -x 1 := abs_of_neg (by linarith)
  have ha2 : |1 + x 0 + x 1| = 1 + x 0 + x 1 := abs_of_pos (by linarith)
  have hinner : max (-x 1) (1 + x 0 + x 1) = 1 + x 0 + x 1 := max_eq_right (by linarith)
  dsimp [pullbackSymMax3]
  rw [ha0, ha1, ha2, hinner, max_eq_right (by linarith),
    PiLp.inner_apply, Fin.sum_univ_two]
  simp [pt2, RCLike.inner_apply]; ring

private noncomputable def stripConstList :
    List (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) →
      (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) × List (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ)
  | [] => (0, [])
  | L :: Ls => by
    classical
    let res := stripConstList Ls
    exact if L.contLinear = 0 then
      (ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) |L 0| + res.1, res.2)
    else
      (res.1, L :: res.2)

private theorem stripConstList_eval (Ls : List (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (stripConstList Ls).1 x + ((stripConstList Ls).2.map fun L => |L x|).sum =
      (Ls.map fun L => |L x|).sum := by
  induction Ls with
  | nil => simp [stripConstList]
  | cons L Ls ih =>
    classical
    dsimp [stripConstList]
    split_ifs with hL
    · have hLx : L x = L 0 := by
        have hd := congrFun L.decomp x
        simpa [Pi.add_apply, Function.const_apply, hL] using hd
      simp only [ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const,
        Function.const_apply, List.map_cons, List.sum_cons, hLx]
      linarith
    · simp only [List.map_cons, List.sum_cons]
      linarith

private theorem stripConstList_contLinear_ne_zero
    (Ls : List (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ)) :
    ∀ L ∈ (stripConstList Ls).2, L.contLinear ≠ 0 := by
  induction Ls with
  | nil => simp [stripConstList]
  | cons L Ls ih =>
    classical
    dsimp [stripConstList]
    split_ifs with hL
    · exact ih
    · intro M hM
      rcases List.mem_cons.mp hM with rfl | hM
      · exact hL
      · exact ih M hM

/-- The planar slice `pullbackSymMax3` is not a hinge function, since its local gradient sums
around `(-1/3, -1/3)` take two distinct values `(0, 1)` and `(1, 0)`. -/
theorem not_isHingeFunction_pullbackSymMax3 : ¬ IsHingeFunction pullbackSymMax3 := by
  classical
  intro hh
  obtain ⟨r₀, hr₀_eq⟩ := (isHingeFunction_iff_hingeRepr pullbackSymMax3).mp hh
  let sv := stripConstList r₀.valleys
  let sm := stripConstList r₀.mountains
  let r : HingeRepr (EuclideanSpace ℝ (Fin 2)) := ⟨r₀.base + sv.1 - sm.1, sv.2, sm.2⟩
  have hr_eq : r.eval = pullbackSymMax3 := by
    rw [← hr₀_eq]
    ext x
    have hv := stripConstList_eval r₀.valleys x
    have hm := stripConstList_eval r₀.mountains x
    simp only [r, HingeRepr.eval_apply, ContinuousAffineMap.sub_apply,
      ContinuousAffineMap.add_apply]
    linarith
  let Ls := r.valleys ++ r.mountains
  have hr_lin_ne : ∀ L ∈ Ls, L.contLinear ≠ 0 := by
    intro L hL
    rcases List.mem_append.mp hL with hL | hL
    · exact stripConstList_contLinear_ne_zero r₀.valleys L hL
    · exact stripConstList_contLinear_ne_zero r₀.mountains L hL
  have hL_basis : ∀ L ∈ Ls, L.contLinear (pt2 1 0) ≠ 0 ∨ L.contLinear (pt2 0 1) ≠ 0 := by
    intro L hL
    by_contra hboth
    push Not at hboth
    apply hr_lin_ne L hL
    ext x
    have hx : x = x 0 • pt2 1 0 + x 1 • pt2 0 1 := by
      ext i; fin_cases i <;> simp [pt2]
    rw [hx, map_add, map_smul, map_smul, hboth.1, hboth.2]
    simp
  let badSlope1 : Finset ℝ :=
    (Ls.toFinset.filter (fun L => L.contLinear (pt2 0 1) ≠ 0)).image
      (fun L => -(2 * L.contLinear (pt2 1 0)) / L.contLinear (pt2 0 1))
  obtain ⟨s₁, hs₁_mem, hs₁_not⟩ :=
    ((Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 3 / 2)).sdiff badSlope1.finite_toSet).nonempty
  have hv₁_ne : ∀ L ∈ Ls, L.contLinear (pt2 2 s₁) ≠ 0 := by
    intro L hL hzero
    have hv1 : pt2 2 s₁ = (2 : ℝ) • pt2 1 0 + s₁ • pt2 0 1 := by
      ext i; fin_cases i <;> simp [pt2]
    rw [hv1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
    by_cases h01 : L.contLinear (pt2 0 1) = 0
    · rw [h01, mul_zero, add_zero] at hzero
      have h10 : L.contLinear (pt2 1 0) = 0 := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
      exact (hL_basis L hL).elim (fun h => h h10) (fun h => h h01)
    · apply hs₁_not
      simp only [badSlope1, Finset.coe_image, Finset.coe_filter, List.mem_toFinset, Set.mem_image,
        Set.mem_ofPred_eq]
      refine ⟨L, ⟨hL, h01⟩, ?_⟩
      rw [div_eq_iff h01]; linarith
  let badSlope2 : Finset ℝ :=
    (Ls.toFinset.filter (fun L => L.contLinear (pt2 1 0) ≠ 0)).image
      (fun L => -(2 * L.contLinear (pt2 0 1)) / L.contLinear (pt2 1 0))
  obtain ⟨s₂, hs₂_mem, hs₂_not⟩ :=
    ((Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 3 / 2)).sdiff badSlope2.finite_toSet).nonempty
  have hv₂_ne : ∀ L ∈ Ls, L.contLinear (pt2 s₂ 2) ≠ 0 := by
    intro L hL hzero
    have hv2 : pt2 s₂ 2 = s₂ • pt2 1 0 + (2 : ℝ) • pt2 0 1 := by
      ext i; fin_cases i <;> simp [pt2]
    rw [hv2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
    by_cases h10 : L.contLinear (pt2 1 0) = 0
    · rw [h10, mul_zero, zero_add] at hzero
      have h01 : L.contLinear (pt2 0 1) = 0 := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
      exact (hL_basis L hL).elim (fun h => h h10) (fun h => h h01)
    · apply hs₂_not
      simp only [badSlope2, Finset.coe_image, Finset.coe_filter, List.mem_toFinset, Set.mem_image,
        Set.mem_ofPred_eq]
      refine ⟨L, ⟨hL, h10⟩, ?_⟩
      rw [div_eq_iff h10]; linarith
  let p₀ : EuclideanSpace ℝ (Fin 2) := pt2 (-1 / 3) (-1 / 3)
  obtain ⟨ε, hε, hball⟩ := r.exists_ball_localGradient p₀
  obtain ⟨γ, hγ⟩ := r.localGradient p₀ hball
  have havoid : ∀ (v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 →
      (∀ L ∈ Ls, L.contLinear v ≠ 0) →
      ∃ t : ℝ, 0 < t ∧ t < 1 / 12 ∧ p₀ + t • v ∈ Metric.ball p₀ ε ∧
        ∀ L ∈ Ls, p₀ + t • v ∉ affineZeroSet L := by
    intro v hv0 hv
    let bad : Finset ℝ :=
      Ls.toFinset.image (fun L => -(L p₀) / L.contLinear v)
    let bound : ℝ := min (ε / (2 * ‖v‖)) (1 / 12)
    have hbound : 0 < bound :=
      lt_min (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hv0))) (by norm_num)
    obtain ⟨t, ht_mem, ht_not⟩ :=
      ((Set.Ioo_infinite hbound).sdiff bad.finite_toSet).nonempty
    refine ⟨t, ht_mem.1, lt_of_lt_of_le ht_mem.2 (min_le_right _ _), ?_, fun L hL hmem => ?_⟩
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_mem.1.le]
      have ht1 : t < ε / (2 * ‖v‖) := lt_of_lt_of_le ht_mem.2 (min_le_left _ _)
      have hpos_v : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      rw [lt_div_iff₀ (mul_pos two_pos hpos_v)] at ht1
      nlinarith
    · rw [mem_affineZeroSet_iff] at hmem
      have hd : L (p₀ + t • v) = L p₀ + t * L.contLinear v := by
        have h1 := congrFun L.decomp (p₀ + t • v)
        have h2 := congrFun L.decomp p₀
        simp only [Pi.add_apply, Function.const_apply, map_add, map_smul, smul_eq_mul] at h1 h2
        linarith
      rw [hd] at hmem
      apply ht_not
      simp only [bad, Finset.coe_image, Finset.mem_coe, List.mem_toFinset, Set.mem_image]
      refine ⟨L, hL, ?_⟩
      rw [div_eq_iff (hv L hL)]; linarith
  have hv₁0 : pt2 2 s₁ ≠ 0 := by
    intro h0; have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [pt2] at h
  have hv₂0 : pt2 s₂ 2 ≠ 0 := by
    intro h0; have h := congrFun (congrArg WithLp.ofLp h0) 1; simp [pt2] at h
  obtain ⟨t₁, ht₁_pos, ht₁_lt, hq₁_ball, hq₁_avoid⟩ := havoid (pt2 2 s₁) hv₁0 hv₁_ne
  obtain ⟨t₂, ht₂_pos, ht₂_lt, hq₂_ball, hq₂_avoid⟩ := havoid (pt2 s₂ 2) hv₂0 hv₂_ne
  let q₁ := p₀ + t₁ • pt2 2 s₁
  let q₁' := 2 • p₀ - q₁
  have hq₁'_eq : q₁' = p₀ - t₁ • pt2 2 s₁ := by
    dsimp [q₁', q₁]; rw [two_smul]; abel
  have hq₁_grad : gradient r.eval q₁ = pt2 1 1 := by
    rw [hr_eq]
    refine (hasGradientAt_pullbackSymMax3_of_gt_two ?_ ?_ ?_ ?_).gradient
    · simp only [q₁, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero]
      linarith
    · simp only [q₁, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]
      nlinarith [hs₁_mem.1, hs₁_mem.2]
    · simp only [q₁, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₁_mem.1]
    · simp only [q₁, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₁_mem.1]
  have hq₁'_grad : gradient r.eval q₁' = pt2 (-1) 0 := by
    rw [hr_eq]
    refine (hasGradientAt_pullbackSymMax3_of_gt_zero ?_ ?_ ?_ ?_ ?_).gradient
    · simp only [hq₁'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero]
      linarith
    · simp only [hq₁'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]
      nlinarith [hs₁_mem.1]
    · simp only [hq₁'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₁_mem.2]
    · simp only [hq₁'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₁_mem.2]
    · simp only [hq₁'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₁_mem.1]
  let q₂ := p₀ + t₂ • pt2 s₂ 2
  let q₂' := 2 • p₀ - q₂
  have hq₂'_eq : q₂' = p₀ - t₂ • pt2 s₂ 2 := by
    dsimp [q₂', q₂]; rw [two_smul]; abel
  have hq₂_grad : gradient r.eval q₂ = pt2 1 1 := by
    rw [hr_eq]
    refine (hasGradientAt_pullbackSymMax3_of_gt_two ?_ ?_ ?_ ?_).gradient
    · simp only [q₂, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero]
      nlinarith [hs₂_mem.1, hs₂_mem.2]
    · simp only [q₂, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]
      linarith
    · simp only [q₂, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₂_mem.1]
    · simp only [q₂, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₂_mem.1]
  have hq₂'_grad : gradient r.eval q₂' = pt2 0 (-1) := by
    rw [hr_eq]
    refine (hasGradientAt_pullbackSymMax3_of_gt_one ?_ ?_ ?_ ?_ ?_).gradient
    · simp only [hq₂'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero]
      nlinarith [hs₂_mem.1]
    · simp only [hq₂'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]
      linarith
    · simp only [hq₂'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₂_mem.2]
    · simp only [hq₂'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₂_mem.2]
    · simp only [hq₂'_eq, p₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
        pt2_apply_one]
      nlinarith [hs₂_mem.1]
  have hγ₁ := (hγ q₁ hq₁_ball hq₁_avoid).2.2
  have hγ₂ := (hγ q₂ hq₂_ball hq₂_avoid).2.2
  change gradient r.eval q₁ + gradient r.eval q₁' = γ at hγ₁
  change gradient r.eval q₂ + gradient r.eval q₂' = γ at hγ₂
  rw [hq₁_grad, hq₁'_grad] at hγ₁
  rw [hq₂_grad, hq₂'_grad] at hγ₂
  have heq : (pt2 1 1 + pt2 (-1) 0) 0 = (pt2 1 1 + pt2 0 (-1)) 0 := by
    rw [hγ₁, hγ₂]
  simp [pt2] at heq

/-- The three-dimensional symmetric piecewise-linear function
$f(x, y, z) = \max\{x, y, z, -x, -y, -z, 0\}$ is not a hinge function. -/
theorem not_isHingeFunction_symMax3 : ¬ IsHingeFunction symMax3 := by
  intro hf
  have hg : IsHingeFunction pullbackSymMax3 := by
    have hcomp := hf.comp_continuousAffineMap liftAff3
    have heq : symMax3 ∘ liftAff3 = pullbackSymMax3 := funext symMax3_liftAff3
    rwa [heq] at hcomp
  exact not_isHingeFunction_pullbackSymMax3 hg

end NonHinge3DCounterexample

section AsymmetricConeWitness

/-- The open first quadrant `{p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1}`, an
asymmetric polytopal cone witnessing `lem:boundaryGempty` and `thm:main` with nonempty
asymmetric part. -/
def firstQuadrantCone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ 0 < p 1}

/-- `firstQuadrantCone` is a polytopal cone. -/
theorem isPolytopalCone_firstQuadrantCone : IsPolytopalCone firstQuadrantCone := by
  rw [isPolytopalCone_iff]
  refine ⟨?_, ?_⟩
  · rw [isPolytopalSet_def]
    refine ⟨1, fun _ => firstQuadrantCone, fun _ => ?_, (Set.iUnion_const _).symm⟩
    rw [isOpenPolyhedron_def]
    refine ⟨2, ![lin2 (-1) 0 0, lin2 0 (-1) 0], ?_⟩
    ext p
    simp only [firstQuadrantCone, Set.mem_ofPred_eq, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, lin2_apply]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · rw [isCone_def]
    intro p hp r hr
    exact ⟨mul_pos hr hp.1, mul_pos hr hp.2⟩

/-- `firstQuadrantCone` is completely asymmetric:
`asymSet firstQuadrantCone = firstQuadrantCone`. -/
theorem asymSet_firstQuadrantCone : asymSet firstQuadrantCone = firstQuadrantCone := by
  ext p
  simp only [mem_asymSet_iff, firstQuadrantCone, Set.mem_ofPred_eq, PiLp.neg_apply,
    and_iff_left_iff_imp]
  intro ⟨h0, _⟩ ⟨hn0, _⟩
  linarith

/-- The symmetric boundary of `firstQuadrantCone` consists only of the origin. -/
theorem symBoundary_firstQuadrantCone_subset_zero :
    symBoundary firstQuadrantCone ⊆ {0} := by
  intro p hp
  have hcl : p ∈ closure firstQuadrantCone ∧ -p ∈ closure firstQuadrantCone :=
    ⟨((mem_symBoundary_iff _ _).mp hp).1.1, ((mem_symBoundary_iff _ _).mp hp).2.1⟩
  have hclosed0 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
    have heq0 : (fun x : EuclideanSpace ℝ (Fin 2) => x 0) = lin2 1 0 0 := by ext x; simp
    have heq1 : (fun x : EuclideanSpace ℝ (Fin 2) => x 1) = lin2 0 1 0 := by ext x; simp
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := by
      rw [heq0]; exact (lin2 1 0 0).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := by
      rw [heq1]; exact (lin2 0 1 0).continuous
    exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)
  have hsub : firstQuadrantCone ⊆ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} :=
    fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hp_ge := hclosed0.closure_subset_iff.mpr hsub hcl.1
  have hnp_ge := hclosed0.closure_subset_iff.mpr hsub hcl.2
  simp only [Set.mem_ofPred_eq, PiLp.neg_apply, Left.nonneg_neg_iff] at hnp_ge
  rw [Set.mem_singleton_iff]
  ext i
  fin_cases i
  · exact le_antisymm hnp_ge.1 hp_ge.1
  · exact le_antisymm hnp_ge.2 hp_ge.2

/-- Non-vacuity witness for `\label{lem:boundaryGempty}` and `\label{thm:main}`:
`firstQuadrantCone` has `asymSet` nonempty, `symBoundary ⊆ {0}`, disjoint span/convex hull,
and is therefore a positivity set. -/
theorem isPositivitySet_firstQuadrantCone :
    (asymSet firstQuadrantCone).Nonempty ∧
    (∃ e : EuclideanSpace ℝ (Fin 2),
      e ≠ 0 ∧ asymSet firstQuadrantCone ⊆ {x | 0 < inner ℝ e x} ∧
        perpLeft e ∉ frontier firstQuadrantCone ∧ -perpLeft e ∉ frontier firstQuadrantCone) ∧
    IsPositivitySet firstQuadrantCone := by
  have hR_ne : (asymSet firstQuadrantCone).Nonempty := by
    refine ⟨pt2 1 1, ?_⟩
    rw [asymSet_firstQuadrantCone]
    simp [firstQuadrantCone]
  have hconv_sub : convexHull ℝ (asymSet firstQuadrantCone) ⊆ firstQuadrantCone := by
    rw [asymSet_firstQuadrantCone]
    refine convexHull_min Subset.rfl ?_
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy1⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      exact ⟨by simpa using hy0, by simpa using hy1⟩
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        exact ⟨by simpa using hx0, by simpa using hx1⟩
      · exact ⟨add_pos (mul_pos ha_pos hx0) (mul_pos hb_pos hy0),
          add_pos (mul_pos ha_pos hx1) (mul_pos hb_pos hy1)⟩
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ convexHull ℝ (asymSet firstQuadrantCone) := by
    intro h0
    have := hconv_sub h0
    simp [firstQuadrantCone] at this
  have hdisj :
      (Submodule.span ℝ (symBoundary firstQuadrantCone) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (asymSet firstQuadrantCone) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x ⟨hx_span, hx_conv⟩
    have hbot : Submodule.span ℝ (symBoundary firstQuadrantCone) = ⊥ :=
      Submodule.span_eq_bot.mpr fun g hg => symBoundary_firstQuadrantCone_subset_zero hg
    rw [hbot, SetLike.mem_coe, Submodule.mem_bot] at hx_span
    exact h0_not (hx_span ▸ hx_conv)
  refine ⟨hR_ne,
    exists_halfPlane_avoiding_frontier_of_symBoundary_subset_zero
      isPolytopalCone_firstQuadrantCone symBoundary_firstQuadrantCone_subset_zero h0_not,
    (isPositivitySet_iff_span_symBoundary_inter_convexHull_eq_empty
      isPolytopalCone_firstQuadrantCone).mpr hdisj⟩

end AsymmetricConeWitness

end Papers.arxiv_2503_13512
