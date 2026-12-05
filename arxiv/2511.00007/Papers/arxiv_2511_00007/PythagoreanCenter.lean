module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Alfonso Arcos Álvarez, Emilio
   González Abril, María-Jesús Vázquez-Gallo, "Pythagorean conics and homothetic triangles",
   arXiv:2511.00007 (v1), https://arxiv.org/abs/2511.00007v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FocusDirectrixConic
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Right-Triangle Frame and Pythagorean Centre

Formalization under standard Lean axioms of the right-triangle frame, sagitta Pythagorean
relation, outward unit normals, altitude foot, and Pythagorean centre in `EuclideanSpace ℝ (Fin 2)`.

For a right triangle `T` with right angle at vertex `0` (`P₁` in the paper) and hypotenuse
between vertices `1` and `2` (`P₂`, `P₃`), `pythagoreanCenter T` is the midpoint of the
altitude from vertex `0` to the hypotenuse.

## Main declarations

* **Frame and outward unit normals**: `sideLength1`, `sideLength2`, `sideLength3`,
  `sideLength1_pos`, `sideLength2_pos`, `sideLength3_pos`, `pythagorean_rightTriangle`,
  `sagitta_pythagorean`, `legUnitVec3`, `legUnitVec2`, `norm_legUnitVec3`, `norm_legUnitVec2`,
  `inner_legUnitVec3_legUnitVec2`, `points_one_eq`, `points_two_eq`, `outwardNormal1`,
  `outwardNormal2`, `outwardNormal3`, `norm_outwardNormal1`, `norm_outwardNormal2`,
  `norm_outwardNormal3`, `inner_outwardNormal1_hypotenuse`, `inner_outwardNormal2_leg2`,
  `inner_outwardNormal3_leg3`.
* **Altitude foot, height, and Pythagorean centre**: `altitudeFoot_zero_eq`, `height_zero_eq`,
  `height_zero_pos`, `pythagoreanCenter`, `pythagoreanCenter_eq`,
  `dist_pythagoreanCenter_zero`, `dist_pythagoreanCenter_altitudeFoot`.
* **Concrete `(3, 4, 5)` witness**: `rightTriangle345` and explicit frame/centre evaluations.

## Source correspondence

* `arXiv:2511.00007v1` (`Pythagorean_conics_MJVG.tex`), Sections 2–3 (Figure 7):
  side lengths `(l₁, l₂, l₃)`, similar sagitta triple `(f₁, f₂, f₃)` with `fᵢ = lᵢ / k`
  (`sagitta_pythagorean`), outward unit normals `outwardNormal1`--`outwardNormal3`, altitude
  `h₁` (`height_zero_eq`), and Pythagorean centre `pythagoreanCenter` (midpoint of `h₁`).

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanGeometry Affine
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

section RightTriangleFrame

/-- Hypotenuse length `l₁ = dist (T.points 1) (T.points 2)` opposite vertex `0`. -/
noncomputable def sideLength1 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  dist (T.points 1) (T.points 2)

/-- Definitional unfolding of `sideLength1`. -/
theorem sideLength1_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    sideLength1 T = dist (T.points 1) (T.points 2) := rfl

/-- Leg length `l₂ = dist (T.points 2) (T.points 0)` opposite vertex `1`. -/
noncomputable def sideLength2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  dist (T.points 2) (T.points 0)

/-- Definitional unfolding of `sideLength2`. -/
theorem sideLength2_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    sideLength2 T = dist (T.points 2) (T.points 0) := rfl

/-- Leg length `l₃ = dist (T.points 0) (T.points 1)` opposite vertex `2`. -/
noncomputable def sideLength3 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  dist (T.points 0) (T.points 1)

/-- Definitional unfolding of `sideLength3`. -/
theorem sideLength3_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    sideLength3 T = dist (T.points 0) (T.points 1) := rfl

/-- The hypotenuse length `sideLength1 T` of a non-degenerate triangle is strictly positive. -/
theorem sideLength1_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : 0 < sideLength1 T :=
  dist_pos.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))

/-- The leg length `sideLength2 T` of a non-degenerate triangle is strictly positive. -/
theorem sideLength2_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : 0 < sideLength2 T :=
  dist_pos.mpr (T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))

/-- The leg length `sideLength3 T` of a non-degenerate triangle is strictly positive. -/
theorem sideLength3_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : 0 < sideLength3 T :=
  dist_pos.mpr (T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))

private lemma inner_legs_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    ⟪T.points 1 - T.points 0, T.points 2 - T.points 0⟫_ℝ = 0 := by
  rwa [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    at hright

/-- Pythagorean theorem for a triangle with right angle at vertex `0`. -/
theorem pythagorean_rightTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    sideLength1 T ^ 2 = sideLength2 T ^ 2 + sideLength3 T ^ 2 := by
  rw [sideLength1_def, sideLength2_def, sideLength3_def, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show T.points 1 - T.points 2 = (T.points 1 - T.points 0) - (T.points 2 - T.points 0) by abel,
    norm_sub_sq_real, inner_legs_eq_zero T hright, norm_sub_rev (T.points 0) (T.points 1)]
  ring

/-- Pythagorean relation `(l₁ / k)² = (l₂ / k)² + (l₃ / k)²` for the scaled sagitta lengths
`fᵢ = lᵢ / k` of a right triangle (`k : ℝ`). -/
theorem sagitta_pythagorean (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (k : ℝ) :
    (sideLength1 T / k) ^ 2 = (sideLength2 T / k) ^ 2 + (sideLength3 T / k) ^ 2 := by
  have hpyth := pythagorean_rightTriangle T hright
  calc (sideLength1 T / k) ^ 2 = sideLength1 T ^ 2 / k ^ 2 := div_pow _ _ _
    _ = (sideLength2 T ^ 2 + sideLength3 T ^ 2) / k ^ 2 := by rw [hpyth]
    _ = sideLength2 T ^ 2 / k ^ 2 + sideLength3 T ^ 2 / k ^ 2 := add_div _ _ _
    _ = (sideLength2 T / k) ^ 2 + (sideLength3 T / k) ^ 2 := by rw [← div_pow, ← div_pow]

/-- Unit vector `u₃` along leg `P₀ P₁` from vertex `0` toward vertex `1`. -/
noncomputable def legUnitVec3 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) := (sideLength3 T)⁻¹ • (T.points 1 - T.points 0)

/-- Definitional unfolding of `legUnitVec3`. -/
theorem legUnitVec3_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    legUnitVec3 T = (sideLength3 T)⁻¹ • (T.points 1 - T.points 0) := rfl

/-- Unit vector `u₂` along leg `P₀ P₂` from vertex `0` toward vertex `2`. -/
noncomputable def legUnitVec2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) := (sideLength2 T)⁻¹ • (T.points 2 - T.points 0)

/-- Definitional unfolding of `legUnitVec2`. -/
theorem legUnitVec2_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    legUnitVec2 T = (sideLength2 T)⁻¹ • (T.points 2 - T.points 0) := rfl

/-- `legUnitVec3 T` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_legUnitVec3 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ‖legUnitVec3 T‖ = 1 := by
  have hpos := sideLength3_pos T
  rw [legUnitVec3_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    norm_sub_rev, ← dist_eq_norm, ← sideLength3_def, inv_mul_cancel₀ hpos.ne']

/-- `legUnitVec2 T` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_legUnitVec2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ‖legUnitVec2 T‖ = 1 := by
  have hpos := sideLength2_pos T
  rw [legUnitVec2_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    ← dist_eq_norm, ← sideLength2_def, inv_mul_cancel₀ hpos.ne']

/-- When vertex `0` is right-angled, `legUnitVec3 T` and `legUnitVec2 T` are orthogonal. -/
theorem inner_legUnitVec3_legUnitVec2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    ⟪legUnitVec3 T, legUnitVec2 T⟫_ℝ = 0 := by
  rw [legUnitVec3_def, legUnitVec2_def, real_inner_smul_left, real_inner_smul_right,
    inner_legs_eq_zero T hright, mul_zero, mul_zero]

/-- Expression of vertex `1` in the leg frame rooted at vertex `0`. -/
theorem points_one_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.points 1 = T.points 0 + sideLength3 T • legUnitVec3 T := by
  rw [legUnitVec3_def, smul_smul, mul_inv_cancel₀ (sideLength3_pos T).ne', one_smul]; abel

/-- Expression of vertex `2` in the leg frame rooted at vertex `0`. -/
theorem points_two_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.points 2 = T.points 0 + sideLength2 T • legUnitVec2 T := by
  rw [legUnitVec2_def, smul_smul, mul_inv_cancel₀ (sideLength2_pos T).ne', one_smul]; abel

/-- Outward unit normal `n₁` to the hypotenuse `P₁ P₂`, pointing away from vertex `0`. -/
noncomputable def outwardNormal1 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  (sideLength2 T / sideLength1 T) • legUnitVec3 T +
    (sideLength3 T / sideLength1 T) • legUnitVec2 T

/-- Definitional unfolding of `outwardNormal1`. -/
theorem outwardNormal1_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    outwardNormal1 T = (sideLength2 T / sideLength1 T) • legUnitVec3 T +
      (sideLength3 T / sideLength1 T) • legUnitVec2 T := rfl

/-- Outward unit normal `n₂` to leg `P₂ P₀`, pointing away from vertex `1`. -/
noncomputable def outwardNormal2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) := -legUnitVec3 T

/-- Definitional unfolding of `outwardNormal2`. -/
theorem outwardNormal2_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    outwardNormal2 T = -legUnitVec3 T := rfl

/-- Outward unit normal `n₃` to leg `P₀ P₁`, pointing away from vertex `2`. -/
noncomputable def outwardNormal3 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) := -legUnitVec2 T

/-- Definitional unfolding of `outwardNormal3`. -/
theorem outwardNormal3_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    outwardNormal3 T = -legUnitVec2 T := rfl

/-- For a triangle right-angled at vertex `0`, `outwardNormal1 T` has Euclidean norm `1`. -/
theorem norm_outwardNormal1 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    ‖outwardNormal1 T‖ = 1 := by
  have hl1 := (sideLength1_pos T).ne'; have hpyth := pythagorean_rightTriangle T hright
  have hsq : ‖outwardNormal1 T‖ ^ 2 = 1 := by
    rw [outwardNormal1_def, norm_add_sq_real,
      show ⟪(sideLength2 T / sideLength1 T) • legUnitVec3 T,
          (sideLength3 T / sideLength1 T) • legUnitVec2 T⟫_ℝ = 0 by
        rw [real_inner_smul_left, real_inner_smul_right,
          inner_legUnitVec3_legUnitVec2 T hright, mul_zero, mul_zero],
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_legUnitVec3,
      norm_legUnitVec2, mul_one, mul_one, sq_abs, sq_abs]
    field_simp [hl1]; linarith
  nlinarith [norm_nonneg (outwardNormal1 T)]

/-- `outwardNormal2 T` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_outwardNormal2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ‖outwardNormal2 T‖ = 1 := by rw [outwardNormal2_def, norm_neg, norm_legUnitVec3]

/-- `outwardNormal3 T` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_outwardNormal3 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ‖outwardNormal3 T‖ = 1 := by rw [outwardNormal3_def, norm_neg, norm_legUnitVec2]

/-- `outwardNormal1 T` is orthogonal to the hypotenuse vector `T.points 2 - T.points 1`. -/
theorem inner_outwardNormal1_hypotenuse (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    ⟪outwardNormal1 T, T.points 2 - T.points 1⟫_ℝ = 0 := by
  have hu32 := inner_legUnitVec3_legUnitVec2 T hright
  have hu23 : ⟪legUnitVec2 T, legUnitVec3 T⟫_ℝ = 0 := by rw [real_inner_comm, hu32]
  rw [outwardNormal1_def, show T.points 2 - T.points 1 =
      sideLength2 T • legUnitVec2 T - sideLength3 T • legUnitVec3 T by
        rw [points_two_eq T, points_one_eq T]; abel,
    inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_legUnitVec3, norm_legUnitVec2,
    one_pow, hu32, hu23]
  ring

/-- `outwardNormal2 T` is orthogonal to the leg vector `T.points 0 - T.points 2`. -/
theorem inner_outwardNormal2_leg2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    ⟪outwardNormal2 T, T.points 0 - T.points 2⟫_ℝ = 0 := by
  rw [outwardNormal2_def, show T.points 0 - T.points 2 = -(sideLength2 T • legUnitVec2 T) by
      rw [points_two_eq T]; abel,
    inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right,
    inner_legUnitVec3_legUnitVec2 T hright, mul_zero]

/-- `outwardNormal3 T` is orthogonal to the leg vector `T.points 1 - T.points 0`. -/
theorem inner_outwardNormal3_leg3 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    ⟪outwardNormal3 T, T.points 1 - T.points 0⟫_ℝ = 0 := by
  rw [outwardNormal3_def, show T.points 1 - T.points 0 = sideLength3 T • legUnitVec3 T by
      rw [points_one_eq T]; abel,
    inner_neg_left, real_inner_smul_right, real_inner_comm,
    inner_legUnitVec3_legUnitVec2 T hright, mul_zero, neg_zero]

end RightTriangleFrame

section AltitudeAndCenter

private lemma range_faceOpposite_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set.range (T.faceOpposite 0).points = {T.points 1, T.points 2} := by
  rw [Simplex.range_faceOpposite_points]
  have hcompl : ({0}ᶜ : Set (Fin 3)) = {1, 2} := by ext i; fin_cases i <;> simp
  rw [hcompl, Set.image_pair]

/-- Closed-form expression for the altitude foot `T.altitudeFoot 0` on the hypotenuse of a
triangle right-angled at vertex `0`. -/
theorem altitudeFoot_zero_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    T.altitudeFoot 0 =
      T.points 0 + (sideLength2 T * sideLength3 T / sideLength1 T) • outwardNormal1 T := by
  set H := T.points 0 + (sideLength2 T * sideLength3 T / sideLength1 T) • outwardNormal1 T
  rw [Simplex.altitudeFoot, Simplex.orthogonalProjectionSpan, coe_orthogonalProjection_eq_iff_mem]
  have hl1 := (sideLength1_pos T).ne'; have hpyth := pythagorean_rightTriangle T hright
  have hH_lineMap : H =
      AffineMap.lineMap (T.points 1) (T.points 2) (sideLength3 T ^ 2 / sideLength1 T ^ 2) := by
    rw [AffineMap.lineMap_apply_module]; conv_rhs => rw [points_one_eq T, points_two_eq T]
    dsimp only [H]; rw [outwardNormal1_def, smul_add, smul_add, smul_smul, smul_smul]
    have h3 : (1 - sideLength3 T ^ 2 / sideLength1 T ^ 2) * sideLength3 T =
        (sideLength2 T * sideLength3 T / sideLength1 T) * (sideLength2 T / sideLength1 T) := by
      field_simp [hl1]; linear_combination sideLength3 T * hpyth
    have h2 : (sideLength3 T ^ 2 / sideLength1 T ^ 2) * sideLength2 T =
        (sideLength2 T * sideLength3 T / sideLength1 T) * (sideLength3 T / sideLength1 T) := by
      field_simp [hl1]
    rw [show (1 - sideLength3 T ^ 2 / sideLength1 T ^ 2) • T.points 0 +
          (1 - sideLength3 T ^ 2 / sideLength1 T ^ 2) • sideLength3 T • legUnitVec3 T +
          (sideLength3 T ^ 2 / sideLength1 T ^ 2) • (T.points 0 + sideLength2 T • legUnitVec2 T) =
        T.points 0 + ((1 - sideLength3 T ^ 2 / sideLength1 T ^ 2) * sideLength3 T) • legUnitVec3 T +
          ((sideLength3 T ^ 2 / sideLength1 T ^ 2) * sideLength2 T) • legUnitVec2 T by module,
      h3, h2]; abel
  refine ⟨?_, ?_⟩
  · rw [range_faceOpposite_zero, hH_lineMap]
    exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
  · rw [range_faceOpposite_zero, direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal]
    intro v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [show T.points 0 -ᵥ H = -(sideLength2 T * sideLength3 T / sideLength1 T) • outwardNormal1 T
        by rw [vsub_eq_sub]; dsimp only [H]; module,
      vsub_eq_sub, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
      inner_outwardNormal1_hypotenuse T hright, mul_zero, mul_zero]

/-- Closed-form expression `l₂ * l₃ / l₁` for the altitude height `T.height 0` onto the
hypotenuse of a triangle right-angled at vertex `0`. -/
theorem height_zero_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    T.height 0 = sideLength2 T * sideLength3 T / sideLength1 T := by
  have hnonneg : 0 ≤ sideLength2 T * sideLength3 T / sideLength1 T :=
    div_nonneg (mul_nonneg (sideLength2_pos T).le (sideLength3_pos T).le) (sideLength1_pos T).le
  rw [Simplex.height, altitudeFoot_zero_eq T hright, dist_eq_norm,
    show T.points 0 -
        (T.points 0 + (sideLength2 T * sideLength3 T / sideLength1 T) • outwardNormal1 T) =
      -(sideLength2 T * sideLength3 T / sideLength1 T) • outwardNormal1 T by module,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnonneg,
    norm_outwardNormal1 T hright, mul_one]

/-- The altitude height `T.height 0` of a triangle right-angled at vertex `0` is strictly
positive. -/
theorem height_zero_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) : 0 < T.height 0 := by
  rw [height_zero_eq T hright]
  exact div_pos (mul_pos (sideLength2_pos T) (sideLength3_pos T)) (sideLength1_pos T)

/-- The **Pythagorean centre** of `T`: the midpoint of the altitude from vertex `0` to the
hypotenuse `P₁ P₂`. -/
noncomputable def pythagoreanCenter (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) := midpoint ℝ (T.points 0) (T.altitudeFoot 0)

/-- Definitional unfolding of `pythagoreanCenter`. -/
theorem pythagoreanCenter_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    pythagoreanCenter T = midpoint ℝ (T.points 0) (T.altitudeFoot 0) := rfl

/-- Frame formula for the Pythagorean centre along `outwardNormal1 T`. -/
theorem pythagoreanCenter_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    pythagoreanCenter T = T.points 0 + (T.height 0 / 2) • outwardNormal1 T := by
  rw [pythagoreanCenter_def, midpoint_eq_smul_add, invOf_eq_inv, altitudeFoot_zero_eq T hright,
    height_zero_eq T hright]; module

/-- Distance from the Pythagorean centre to vertex `0` equals `T.height 0 / 2`. -/
theorem dist_pythagoreanCenter_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (pythagoreanCenter T) (T.points 0) = T.height 0 / 2 := by
  rw [pythagoreanCenter_def, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv,
    show (2⁻¹ : ℝ) • (T.points 0 + T.altitudeFoot 0) - T.points 0 =
      (2⁻¹ : ℝ) • (T.altitudeFoot 0 - T.points 0) by module,
    norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm,
    Simplex.height, inv_mul_eq_div]

/-- Distance from the Pythagorean centre to the altitude foot equals `T.height 0 / 2`. -/
theorem dist_pythagoreanCenter_altitudeFoot (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    dist (pythagoreanCenter T) (T.altitudeFoot 0) = T.height 0 / 2 := by
  rw [pythagoreanCenter_def, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv,
    show (2⁻¹ : ℝ) • (T.points 0 + T.altitudeFoot 0) - T.altitudeFoot 0 =
      (2⁻¹ : ℝ) • (T.points 0 - T.altitudeFoot 0) by module,
    norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, Simplex.height, inv_mul_eq_div]

end AltitudeAndCenter

section ConcreteWitness

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma fin2_eq_iff (x y : EuclideanSpace ℝ (Fin 2)) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i <;> assumption

/-- Canonical `(3, 4, 5)` right triangle in `EuclideanSpace ℝ (Fin 2)` with right angle at
`P₀ = (0, 0)` and legs to `P₁ = (3, 0)` and `P₂ = (0, 4)`. -/
noncomputable def rightTriangle345 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![!₂[0, 0], !₂[3, 0], !₂[0, 4]]
  independent := by rw [← planarCross_ne_zero_iff_affineIndependent]; simp [planarCross_def]

/-- Definitional unfolding of `rightTriangle345`. -/
theorem rightTriangle345_def :
    rightTriangle345 = ⟨![!₂[0, 0], !₂[3, 0], !₂[0, 4]], rightTriangle345.independent⟩ := rfl

/-- Vertex coordinates of `rightTriangle345`. -/
@[simp, grind =]
theorem rightTriangle345_points (i : Fin 3) :
    rightTriangle345.points i = ![!₂[0, 0], !₂[3, 0], !₂[0, 4]] i := rfl

/-- `rightTriangle345` has a right angle `π / 2` at vertex `0`. -/
theorem rightTriangle345_rightAngle :
    angle (rightTriangle345.points 1) (rightTriangle345.points 0) (rightTriangle345.points 2) =
      π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    fin2_inner_eq]; simp

/-- Hypotenuse length of `rightTriangle345` equals `5`. -/
theorem sideLength1_rightTriangle345 : sideLength1 rightTriangle345 = 5 :=
  (sq_eq_sq₀ (sideLength1_pos _).le (by norm_num)).mp
    (by rw [sideLength1_def, dist_eq_norm, fin2_norm_sq_eq]; simp; norm_num)

/-- Second leg length of `rightTriangle345` equals `4`. -/
theorem sideLength2_rightTriangle345 : sideLength2 rightTriangle345 = 4 :=
  (sq_eq_sq₀ (sideLength2_pos _).le (by norm_num)).mp
    (by rw [sideLength2_def, dist_eq_norm, fin2_norm_sq_eq]; simp)

/-- Third leg length of `rightTriangle345` equals `3`. -/
theorem sideLength3_rightTriangle345 : sideLength3 rightTriangle345 = 3 :=
  (sq_eq_sq₀ (sideLength3_pos _).le (by norm_num)).mp
    (by rw [sideLength3_def, dist_eq_norm, fin2_norm_sq_eq]; simp)

/-- Altitude height from vertex `0` onto the hypotenuse of `rightTriangle345` equals `12 / 5`. -/
theorem height_rightTriangle345 : rightTriangle345.height 0 = 12 / 5 := by
  rw [height_zero_eq _ rightTriangle345_rightAngle, sideLength1_rightTriangle345,
    sideLength2_rightTriangle345, sideLength3_rightTriangle345]; norm_num

/-- Outward unit normal `outwardNormal1 rightTriangle345` equals `(4 / 5, 3 / 5)`. -/
theorem outwardNormal1_rightTriangle345 : outwardNormal1 rightTriangle345 = !₂[4 / 5, 3 / 5] := by
  rw [outwardNormal1_def, legUnitVec3_def, legUnitVec2_def, sideLength1_rightTriangle345,
    sideLength2_rightTriangle345, sideLength3_rightTriangle345, fin2_eq_iff]; simp

/-- Altitude foot `rightTriangle345.altitudeFoot 0` equals `(48 / 25, 36 / 25)`. -/
theorem altitudeFoot_rightTriangle345 :
    rightTriangle345.altitudeFoot 0 = !₂[48 / 25, 36 / 25] := by
  rw [altitudeFoot_zero_eq _ rightTriangle345_rightAngle, sideLength1_rightTriangle345,
    sideLength2_rightTriangle345, sideLength3_rightTriangle345, outwardNormal1_rightTriangle345,
    fin2_eq_iff]; simp; norm_num

/-- Pythagorean centre `pythagoreanCenter rightTriangle345` equals `(24 / 25, 18 / 25)`. -/
theorem pythagoreanCenter_rightTriangle345 :
    pythagoreanCenter rightTriangle345 = !₂[24 / 25, 18 / 25] := by
  rw [pythagoreanCenter_eq _ rightTriangle345_rightAngle, height_rightTriangle345,
    outwardNormal1_rightTriangle345, fin2_eq_iff]; simp; norm_num

end ConcreteWitness

end Papers.arxiv_2511_00007
