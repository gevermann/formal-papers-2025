module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoya Kise, Takesa Uehara, Takashi
   Shinzato, "Trigonometric Ratios Can Prove the Pythagorean Theorem", arXiv:2506.06304 (v1),
   https://arxiv.org/abs/2506.06304v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Euclidean Right-Triangle, Altitude-Foot, and Planar Coordinate Helpers

This module establishes the foundational right-triangle trigonometric-ratio equivalence,
elementary right-triangle angle and leg-hypotenuse inequalities derived without invoking
Mathlib's Pythagorean theorem, acute-base-angles altitude-foot strict betweenness via
`Submodule.starProjection` (`lineAltitudeFoot`), and planar coordinate helpers in
`EuclideanSpace ℝ (Fin 2)` for Kise, Uehara, and Shinzato, "Trigonometric Ratios Can Prove
the Pythagorean Theorem" (`arXiv:2506.06304v1`). All results use only standard Lean axioms.

## Main declarations

* `pythagorean_eq_iff_cos_sq_add_sin_sq`: Equivalence between $c^2 = a^2 + b^2$ and
  $1 = \cos^2 \theta + \sin^2 \theta$ in a right triangle.
* `not_collinear_of_angle_eq_pi_div_two`, `angle_add_angle_eq_pi_div_two_of_right`,
  `angle_pos_and_lt_pi_div_two_of_right`, `dist_lt_hypotenuse_of_right`: Elementary right-triangle
  properties avoiding Mathlib's Pythagorean theorem.
* `lineAltitudeFoot`, `lineAltitudeFoot_eq_simplex_altitudeFoot`, `lineAltitudeFoot_eq_lineMap`,
  `sbtw_orthogonalProjection_of_acute`: Strict betweenness and angle/length properties of the
  altitude foot from the apex onto the base of a triangle with acute base angles.
* `planarPt`, `dist_planarPt_eq`, `inner_vsub_planarPt`, `angle_planarPt_axes`,
  `exists_rightTriangle_with_leg_one_angle`: Planar 2D coordinate constructors and right-triangle
  existence with prescribed leg length $1$ and acute angle $\alpha$.

## Source correspondence

* `pythagorean_maa_eng.tex` (`arXiv:2506.06304v1`):
  - Section 1: `pythagorean_eq_iff_cos_sq_add_sin_sq`.
  - Geometric right-triangle and acute-altitude foundations for `\label{Fig1}`, and
    `\label{Fig6}`: `not_collinear_of_angle_eq_pi_div_two`,
    `angle_add_angle_eq_pi_div_two_of_right`, `angle_pos_and_lt_pi_div_two_of_right`,
    `dist_lt_hypotenuse_of_right`, `lineAltitudeFoot`, `sbtw_orthogonalProjection_of_acute`,
    `planarPt`, `exists_rightTriangle_with_leg_one_angle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06304

open AffineSubspace EuclideanGeometry InnerProductGeometry
open scoped EuclideanGeometry Real RealInnerProductSpace

section RightTriangles

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- In a triangle `ABC` right-angled at `C` with `A ≠ B`, let `c = dist A B`, `a = dist B C`,
`b = dist C A`, and `θ = ∠ A B C`. Then `sin θ = b / c`, `cos θ = a / c`, and
`c ^ 2 = a ^ 2 + b ^ 2` holds if and only if `1 = cos θ ^ 2 + sin θ ^ 2`. Proved algebraically
from right-triangle trigonometric ratios without invoking Pythagoras or `sin² + cos² = 1`. -/
theorem pythagorean_eq_iff_cos_sq_add_sin_sq {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAB : A ≠ B) :
    Real.sin (∠ A B C) = dist C A / dist A B ∧
      Real.cos (∠ A B C) = dist B C / dist A B ∧
      (dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2 ↔
        1 = Real.cos (∠ A B C) ^ 2 + Real.sin (∠ A B C) ^ 2) := by
  have h0 : A ≠ C ∨ B ≠ C := by
    by_contra! h
    exact hAB (h.1.trans h.2.symm)
  have hsin : Real.sin (∠ A B C) = dist C A / dist A B := by
    rw [EuclideanGeometry.angle_comm A B C, sin_angle_of_angle_eq_pi_div_two hC h0, dist_comm A C]
  have hcos : Real.cos (∠ A B C) = dist B C / dist A B := by
    rw [EuclideanGeometry.angle_comm A B C, cos_angle_of_angle_eq_pi_div_two hC]
  refine ⟨hsin, hcos, ?_⟩
  have hc : dist A B ≠ 0 := dist_ne_zero.mpr hAB
  rw [hcos, hsin, div_pow, div_pow, ← add_div, eq_div_iff (pow_ne_zero 2 hc), one_mul, eq_comm]

/-- A right-angled triangle with distinct legs (`A ≠ C` and `B ≠ C`) is noncollinear. -/
theorem not_collinear_of_angle_eq_pi_div_two {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C) :
    ¬Collinear ℝ ({A, B, C} : Set P) := by
  intro hcol
  rw [Set.pair_comm B C, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hcol
  rcases hcol with rfl | rfl | h0 | hpi
  · exact hAC rfl
  · exact hBC rfl
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

/-- In a right-angled triangle `ABC` with `∠ A C B = π / 2`, `A ≠ C`, and `B ≠ C`, the two acute
angles satisfy `∠ B A C + ∠ A B C = π / 2`. -/
theorem angle_add_angle_eq_pi_div_two_of_right {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∠ B A C + ∠ A B C = Real.pi / 2 := by
  have hnc := not_collinear_of_angle_eq_pi_div_two hC hAC hBC
  have hsum := angle_add_angle_add_angle_eq_pi B (ne₁₃_of_not_collinear hnc).symm
  rw [hC, EuclideanGeometry.angle_comm C B A] at hsum
  linarith

/-- In a nondegenerate right-angled triangle `ABC` with `∠ A C B = π / 2`, `A ≠ C`, and `B ≠ C`,
both angles `∠ B A C` and `∠ A B C` lie strictly in `(0, π / 2)`. -/
theorem angle_pos_and_lt_pi_div_two_of_right {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C) :
    0 < ∠ B A C ∧ ∠ B A C < Real.pi / 2 ∧ 0 < ∠ A B C ∧ ∠ A B C < Real.pi / 2 := by
  have hnc : ¬Collinear ℝ ({A, B, C} : Set P) :=
    not_collinear_of_angle_eq_pi_div_two hC hAC hBC
  have hnc' : ¬Collinear ℝ ({B, A, C} : Set P) := by
    rwa [Set.insert_comm]
  have hBAC_pos : 0 < ∠ B A C := angle_pos_of_not_collinear hnc'
  have hABC_pos : 0 < ∠ A B C := angle_pos_of_not_collinear hnc
  have hsum : ∠ B A C + ∠ A B C = Real.pi / 2 :=
    angle_add_angle_eq_pi_div_two_of_right hC hAC hBC
  exact ⟨hBAC_pos, by linarith, hABC_pos, by linarith⟩

/-- In a nondegenerate right-angled triangle `ABC` with `∠ A C B = π / 2`, `A ≠ C`, and `B ≠ C`,
both legs are strictly shorter than the hypotenuse (`dist C A < dist A B` and
`dist B C < dist A B`), proved from `cos θ = adjacent / hypotenuse` and `cos θ < 1` on
`(0, π / 2)` without invoking the Pythagorean theorem. -/
theorem dist_lt_hypotenuse_of_right {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C) :
    dist C A < dist A B ∧ dist B C < dist A B := by
  have hnc : ¬Collinear ℝ ({A, B, C} : Set P) :=
    not_collinear_of_angle_eq_pi_div_two hC hAC hBC
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hdist_pos : 0 < dist A B := dist_pos.mpr hAB
  obtain ⟨hBAC_pos, hBAC_lt, hABC_pos, hABC_lt⟩ :=
    angle_pos_and_lt_pi_div_two_of_right hC hAC hBC
  have hcos_lt : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → Real.cos θ < 1 := by
    intro θ hθ_pos hθ_lt
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
  have hCA : dist C A < dist A B := by
    have hC' : ∠ B C A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hC]
    have hcos := cos_angle_of_angle_eq_pi_div_two hC'
    rw [EuclideanGeometry.angle_comm C A B, dist_comm A C, dist_comm B A] at hcos
    have hlt : dist C A / dist A B < 1 := by
      rw [← hcos]
      exact hcos_lt hBAC_pos hBAC_lt
    exact (div_lt_one hdist_pos).mp hlt
  have hBC_lt : dist B C < dist A B := by
    have hcos := cos_angle_of_angle_eq_pi_div_two hC
    rw [EuclideanGeometry.angle_comm C B A] at hcos
    have hlt : dist B C / dist A B < 1 := by
      rw [← hcos]
      exact hcos_lt hABC_pos hABC_lt
    exact (div_lt_one hdist_pos).mp hlt
  exact ⟨hCA, hBC_lt⟩

end RightTriangles

section AltitudeBetweenness

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The orthogonal projection (altitude foot) of a point `B` onto the affine line spanned by `A`
and `D`, defined via `Submodule.starProjection`. -/
noncomputable def lineAltitudeFoot (A B D : P) : P :=
  (line[ℝ, A, D]).direction.starProjection (B -ᵥ A) +ᵥ A

/-- Definitional unfolding of `lineAltitudeFoot`. -/
theorem lineAltitudeFoot_def (A B D : P) :
    lineAltitudeFoot A B D = (line[ℝ, A, D]).direction.starProjection (B -ᵥ A) +ᵥ A := by
  rfl

/-- `lineAltitudeFoot A B D` lies on the affine line `line[ℝ, A, D]`. -/
theorem lineAltitudeFoot_mem_affineSpan_pair (A B D : P) :
    lineAltitudeFoot A B D ∈ line[ℝ, A, D] := by
  rw [lineAltitudeFoot_def]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.starProjection_apply_mem _ _) (left_mem_affineSpan_pair ℝ A D)

/-- The vector `B -ᵥ lineAltitudeFoot A B D` is orthogonal to the direction of `line[ℝ, A, D]`. -/
theorem vsub_lineAltitudeFoot_mem_direction_orthogonal (A B D : P) :
    B -ᵥ lineAltitudeFoot A B D ∈ (line[ℝ, A, D]).directionᗮ := by
  rw [lineAltitudeFoot_def, vsub_vadd_eq_vsub_sub]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- `lineAltitudeFoot A B D` agrees with the `Affine.Simplex` altitude foot from vertex `1` (`B`)
of a noncollinear triangle `![A, B, D]`. -/
theorem lineAltitudeFoot_eq_simplex_altitudeFoot {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) :
    let T : Affine.Triangle ℝ P := ⟨![A, B, D], affineIndependent_iff_not_collinear_set.mpr hnc⟩
    lineAltitudeFoot A B D = T.altitudeFoot 1 := by
  intro T
  have hface : Set.range (T.faceOpposite 1).points = ({A, D} : Set P) := by
    rw [Affine.Simplex.range_faceOpposite_points]
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact absurd rfl hi
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  symm
  rw [Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
    coe_orthogonalProjection_eq_iff_mem, hface]
  exact ⟨lineAltitudeFoot_mem_affineSpan_pair A B D,
    vsub_lineAltitudeFoot_mem_direction_orthogonal A B D⟩

/-- Explicit `AffineMap.lineMap` formula for `lineAltitudeFoot A B D` when `A ≠ D`. -/
theorem lineAltitudeFoot_eq_lineMap {A B D : P} (hAD : A ≠ D) :
    lineAltitudeFoot A B D = AffineMap.lineMap A D (⟪B -ᵥ A, D -ᵥ A⟫ / ‖D -ᵥ A‖ ^ 2) := by
  have hv_ne : D -ᵥ A ≠ (0 : V) := vsub_ne_zero.mpr hAD.symm
  have hv_norm_pos : 0 < ‖D -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let t : ℝ := ⟪B -ᵥ A, D -ᵥ A⟫ / ‖D -ᵥ A‖ ^ 2
  have hmem : t • (D -ᵥ A) ∈ (line[ℝ, A, D]).direction := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have horth : (B -ᵥ A) - t • (D -ᵥ A) ∈ (line[ℝ, A, D]).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal_singleton_iff_inner_left,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [t]
    rw [div_mul_cancel₀ _ hv_norm_pos.ne', sub_self]
  have hproj : (line[ℝ, A, D]).direction.starProjection (B -ᵥ A) = t • (D -ᵥ A) := by
    have hadd : B -ᵥ A = t • (D -ᵥ A) + ((B -ᵥ A) - t • (D -ᵥ A)) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hadd]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr horth, add_zero]
  rw [lineAltitudeFoot_def, hproj, AffineMap.lineMap_apply]

/-- The segment from `B` to `lineAltitudeFoot A B D` meets any point on `line[ℝ, A, D]` at angle
`π / 2`. -/
theorem angle_lineAltitudeFoot_eq_pi_div_two (A B D : P) {X : P} (hX : X ∈ line[ℝ, A, D]) :
    ∠ X (lineAltitudeFoot A B D) B = Real.pi / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  exact Submodule.inner_right_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction hX (lineAltitudeFoot_mem_affineSpan_pair A B D))
    (vsub_lineAltitudeFoot_mem_direction_orthogonal A B D)

/-- For a noncollinear triangle `ABD` whose base angles `∠ B A D` and `∠ A D B` are acute
(`< π / 2`), the foot `C = lineAltitudeFoot A B D` of the altitude dropped from `B` to the line
`AD` lies strictly between `A` and `D`. Moreover, `∠ A C B = ∠ B C D = π / 2`, the sub-triangles
`ABC` and `DBC` are noncollinear, `∠ B A C = ∠ B A D`, `∠ B D C = ∠ A D B`, and
`dist A C + dist C D = dist A D`. -/
theorem sbtw_orthogonalProjection_of_acute {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P))
    (hBAD : ∠ B A D < Real.pi / 2) (hADB : ∠ A D B < Real.pi / 2) :
    let C : P := lineAltitudeFoot A B D
    Sbtw ℝ A C D ∧
      ∠ A C B = Real.pi / 2 ∧
      ∠ B C D = Real.pi / 2 ∧
      A ≠ C ∧ C ≠ D ∧ B ≠ C ∧
      ¬Collinear ℝ ({A, B, C} : Set P) ∧
      ¬Collinear ℝ ({D, B, C} : Set P) ∧
      ∠ B A C = ∠ B A D ∧
      ∠ B D C = ∠ A D B ∧
      dist A C + dist C D = dist A D := by
  let C : P := lineAltitudeFoot A B D
  have hAD : A ≠ D := ne₁₃_of_not_collinear hnc
  have hv_ne : D -ᵥ A ≠ (0 : V) := vsub_ne_zero.mpr hAD.symm
  have hv_norm_pos : 0 < ‖D -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let t : ℝ := ⟪B -ᵥ A, D -ᵥ A⟫ / ‖D -ᵥ A‖ ^ 2
  have hC_eq : C = AffineMap.lineMap A D t := lineAltitudeFoot_eq_lineMap hAD
  have hinner_pos : 0 < ⟪B -ᵥ A, D -ᵥ A⟫ := by
    have hnot := (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle
      (x := B -ᵥ A) (y := D -ᵥ A)).not
    change ¬⟪B -ᵥ A, D -ᵥ A⟫ ≤ 0 ↔ ¬Real.pi / 2 ≤ ∠ B A D at hnot
    linarith [hnot.mpr (not_le_of_gt hBAD)]
  have ht_pos : 0 < t := div_pos hinner_pos hv_norm_pos
  have ht_lt : t < 1 := by
    have hinner_D : 0 < ⟪A -ᵥ D, B -ᵥ D⟫ := by
      have hnot := (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle
        (x := A -ᵥ D) (y := B -ᵥ D)).not
      change ¬⟪A -ᵥ D, B -ᵥ D⟫ ≤ 0 ↔ ¬Real.pi / 2 ≤ ∠ A D B at hnot
      linarith [hnot.mpr (not_le_of_gt hADB)]
    have hdiff : ⟪A -ᵥ D, B -ᵥ D⟫ = ‖D -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, D -ᵥ A⟫ := by
      rw [← neg_vsub_eq_vsub_rev D A, ← vsub_sub_vsub_cancel_right B D A, inner_neg_left,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (D -ᵥ A) (B -ᵥ A)]
      ring
    rw [hdiff] at hinner_D
    exact (div_lt_one hv_norm_pos).mpr (by linarith)
  have hSbtw : Sbtw ℝ A C D := by
    rw [hC_eq]
    exact sbtw_lineMap_iff.mpr ⟨hAD, ht_pos, ht_lt⟩
  have hACB : ∠ A C B = Real.pi / 2 :=
    angle_lineAltitudeFoot_eq_pi_div_two A B D (left_mem_affineSpan_pair ℝ A D)
  have hBCD : ∠ B C D = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact angle_lineAltitudeFoot_eq_pi_div_two A B D (right_mem_affineSpan_pair ℝ A D)
  have hAC : A ≠ C := hSbtw.left_ne
  have hCD : C ≠ D := hSbtw.ne_right
  have hBC : B ≠ C := by
    intro hB
    have hB_mem : B ∈ line[ℝ, A, D] := hB ▸ lineAltitudeFoot_mem_affineSpan_pair A B D
    have hcol : Collinear ℝ ({B, A, D} : Set P) := collinear_insert_of_mem_affineSpan_pair hB_mem
    rw [Set.insert_comm] at hcol
    exact hnc hcol
  have hnc_ABC : ¬Collinear ℝ ({A, B, C} : Set P) :=
    not_collinear_of_angle_eq_pi_div_two hACB hAC hBC
  have hnc_DBC : ¬Collinear ℝ ({D, B, C} : Set P) := by
    have hDCB : ∠ D C B = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hBCD]
    exact not_collinear_of_angle_eq_pi_div_two hDCB hCD.symm hBC
  have hBAC : ∠ B A C = ∠ B A D := hSbtw.angle_eq_right B
  have hBDC : ∠ B D C = ∠ A D B := by
    rw [hSbtw.symm.angle_eq_right B, EuclideanGeometry.angle_comm]
  have hdist : dist A C + dist C D = dist A D := by
    have hpi := dist_eq_add_dist_of_angle_eq_pi hSbtw.angle₁₂₃_eq_pi
    rw [dist_comm D] at hpi
    exact hpi.symm
  exact ⟨hSbtw, hACB, hBCD, hAC, hCD, hBC, hnc_ABC, hnc_DBC, hBAC, hBDC, hdist⟩

end AltitudeBetweenness

section PlanarHelpers

/-- A point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Definitional unfolding of `planarPt`. -/
theorem planarPt_def (x y : ℝ) :
    planarPt x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := by
  rfl

/-- Evaluation of `planarPt x y` at arbitrary coordinate `i : Fin 2`. -/
theorem planarPt_apply (x y : ℝ) (i : Fin 2) :
    planarPt x y i = ![x, y] i := by
  rfl

/-- First coordinate of `planarPt x y`. -/
@[simp]
theorem planarPt_apply_zero (x y : ℝ) : planarPt x y 0 = x := by
  rfl

/-- Second coordinate of `planarPt x y`. -/
@[simp]
theorem planarPt_apply_one (x y : ℝ) : planarPt x y 1 = y := by
  rfl

/-- Injectivity of `planarPt`. -/
@[simp]
theorem planarPt_inj {x₁ y₁ x₂ y₂ : ℝ} :
    planarPt x₁ y₁ = planarPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrArg (· 0) h, congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Difference of two `planarPt` points in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarPt_sub_planarPt (x₁ y₁ x₂ y₂ : ℝ) :
    planarPt x₁ y₁ - planarPt x₂ y₂ = planarPt (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp

/-- Euclidean distance formula between two points constructed via `planarPt`. -/
theorem dist_planarPt_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPt x₁ y₁) (planarPt x₂ y₂) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [planarPt_apply_zero, planarPt_apply_one, Real.dist_eq, sq_abs]

/-- Inner product of two difference vectors `planarPt x₁ y₁ -ᵥ planarPt x₂ y₂` and
`planarPt x₃ y₃ -ᵥ planarPt x₄ y₄` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_vsub_planarPt (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℝ) :
    ⟪planarPt x₁ y₁ -ᵥ planarPt x₂ y₂, planarPt x₃ y₃ -ᵥ planarPt x₄ y₄⟫ =
      (x₁ - x₂) * (x₃ - x₄) + (y₁ - y₂) * (y₃ - y₄) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [vsub_eq_sub, PiLp.sub_apply, planarPt_apply_zero, planarPt_apply_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- The angle between `(a, 0)`, `(0, 0)`, and `(0, b)` in the Euclidean plane is `π / 2`. -/
theorem angle_planarPt_axes (a b : ℝ) :
    ∠ (planarPt a 0) (planarPt 0 0) (planarPt 0 b) = Real.pi / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    inner_vsub_planarPt]
  ring

/-- For any acute angle `α ∈ (0, π / 2)`, there exists a right triangle `ABC` in
`EuclideanSpace ℝ (Fin 2)` with right angle at `C`, adjacent leg `dist B C = 1`, `∠ A B C = α`,
opposite leg `dist A C = Real.tan α`, and hypotenuse `dist A B = 1 / Real.cos α`. -/
theorem exists_rightTriangle_with_leg_one_angle {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2) :
    ∃ A B C : EuclideanSpace ℝ (Fin 2),
      ∠ A C B = Real.pi / 2 ∧
        dist B C = 1 ∧
        ∠ A B C = α ∧
        A ≠ C ∧
        B ≠ C ∧
        dist A C = Real.tan α ∧
        dist A B = 1 / Real.cos α := by
  refine ⟨planarPt (-Real.tan α) 0, planarPt 0 1, planarPt 0 0, ?_⟩
  have hACB : ∠ (planarPt (-Real.tan α) 0) (planarPt 0 0) (planarPt 0 1) = Real.pi / 2 :=
    angle_planarPt_axes (-Real.tan α) 1
  have hBC_dist : dist (planarPt 0 1) (planarPt 0 0) = 1 := by
    rw [dist_planarPt_eq]
    norm_num
  have htan_pos : 0 < Real.tan α :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hAC_ne : planarPt (-Real.tan α) 0 ≠ planarPt 0 0 := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h, -⟩
    linarith
  have hBC_ne : planarPt 0 1 ≠ planarPt 0 0 := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨-, h⟩
    norm_num at h
  have hAC_dist : dist (planarPt (-Real.tan α) 0) (planarPt 0 0) = Real.tan α := by
    rw [dist_planarPt_eq]
    simp [Real.sqrt_sq htan_pos.le]
  have hABC : ∠ (planarPt (-Real.tan α) 0) (planarPt 0 1) (planarPt 0 0) = α := by
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hACB hBC_ne,
      hAC_dist, hBC_dist, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hα_lt
  have hAB_dist : dist (planarPt (-Real.tan α) 0) (planarPt 0 1) = 1 / Real.cos α := by
    have hdiv := dist_div_cos_angle_of_angle_eq_pi_div_two hACB (Or.inr hBC_ne)
    rw [EuclideanGeometry.angle_comm, hABC, hBC_dist] at hdiv
    exact hdiv.symm
  exact ⟨hACB, hBC_dist, hABC, hAC_ne, hBC_ne, hAC_dist, hAB_dist⟩

end PlanarHelpers

end Papers.arxiv_2506_06304
