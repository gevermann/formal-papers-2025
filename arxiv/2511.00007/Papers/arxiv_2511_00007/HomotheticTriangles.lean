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

public import Papers.arxiv_2511_00007.PythagoreanCenter

/-!
# Homothetic Enveloping Triangles

Formalization under standard Lean axioms of the homothetic enveloping triangle construction for
right triangles in `EuclideanSpace ℝ (Fin 2)`.

Given a right triangle `T` with right angle at vertex `0` (`P₁` in the paper), hypotenuse
between vertices `1` and `2` (`P₂`, `P₃`), and Pythagorean centre `pythagoreanCenter T`, for any
`k > 0` the exterior tangent lines parallel to the sides of `T` through the outward sagitta
endpoints (`fᵢ = lᵢ / k`) form a homothetic right triangle `envelopingTriangle T k hright hk`
centered at `pythagoreanCenter T` with scale `1 + 2 * (l₁ / k) / h₁`, preserving
`pythagoreanCenter` across all `k > 0`.

## Main declarations

* **Homothetic enveloping triangles**: `homothetyScale`, `homothetyScale_eq`,
  `one_lt_homothetyScale`, `envelopingVertex`, `envelopingTriangle`,
  `envelopingTriangle_points`, `envelopingLine1`, `envelopingLine2`, `envelopingLine3`,
  `envelopingVertex_zero_mem`, `envelopingVertex_one_mem`, `envelopingVertex_two_mem`,
  `affineSpan_envelopingVertex_one_two`, `affineSpan_envelopingVertex_two_zero`,
  `affineSpan_envelopingVertex_zero_one`, `envelopingTriangle_rightAngle`,
  `envelopingTriangle_sideLengths`, `envelopingVertex_zero_sub_points_zero`,
  `dist_envelopingVertex_zero_points_zero`, `dist_pythagoreanCenter_envelopingVertex_zero`,
  `infDist_pythagoreanCenter_envelopingLine1`, `envelopingTriangle_altitudeFoot_zero`,
  `pythagoreanCenter_envelopingTriangle`, `envelopingVertex_homothety`,
  `envelopingTriangle_homothety`.
* **Concrete `(3, 4, 5)` witnesses**: `envelopingVertex_rightTriangle345` and
  `envelopingVertex_rightTriangle345_homothety_witness`.

## Source correspondence

* `arXiv:2511.00007v1` (`Pythagorean_conics_MJVG.tex`), Section 2 (Figure 7):
  homothetic enveloping triangles `envelopingTriangle`, exterior tangent lines
  `envelopingLine1`--`envelopingLine3` and vertex incidences/spans, similarity and right-angle
  preservation (`envelopingTriangle_rightAngle`, `envelopingTriangle_sideLengths`), vertex
  displacement `envelopingVertex_zero_sub_points_zero`, constant distance
  `infDist_pythagoreanCenter_envelopingLine1`, common altitude midpoint
  `pythagoreanCenter_envelopingTriangle`, and transitive homothety `envelopingVertex_homothety`.

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanGeometry Affine
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

section HomotheticEnvelopingTriangles

/-- Homothety scale factor `1 + 2 * (l₁ / k) / h₁` centered at `pythagoreanCenter T` mapping
`T` onto the enveloping triangle for side-to-sagitta ratio `k`. -/
noncomputable def homothetyScale (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℝ) : ℝ := 1 + 2 * (sideLength1 T / k) / T.height 0

/-- Definitional unfolding of `homothetyScale`. -/
theorem homothetyScale_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℝ) :
    homothetyScale T k = 1 + 2 * (sideLength1 T / k) / T.height 0 := rfl

/-- Equivalent reciprocal expression `1 + 2 / (k * h₁ / l₁)` for `homothetyScale T k` when
`k ≠ 0`. -/
theorem homothetyScale_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℝ}
    (hk : k ≠ 0) : homothetyScale T k = 1 + 2 / (k * T.height 0 / sideLength1 T) := by
  rw [homothetyScale_def]; have hl1 := (sideLength1_pos T).ne'; field_simp [hk, hl1]

/-- For any positive ratio `k > 0`, `homothetyScale T k` strictly exceeds `1`. -/
theorem one_lt_homothetyScale (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℝ}
    (hk : 0 < k) : 1 < homothetyScale T k := by
  rw [homothetyScale_def]
  have hpos := div_pos (mul_pos zero_lt_two (div_pos (sideLength1_pos T) hk)) (T.height_pos 0)
  linarith

/-- Image of vertex `i` of `T` under the homothety centered at `pythagoreanCenter T` with
ratio `homothetyScale T k`. -/
noncomputable def envelopingVertex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  AffineMap.homothety (pythagoreanCenter T) (homothetyScale T k) (T.points i)

/-- Definitional unfolding of `envelopingVertex`. -/
theorem envelopingVertex_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℝ) (i : Fin 3) : envelopingVertex T k i =
      AffineMap.homothety (pythagoreanCenter T) (homothetyScale T k) (T.points i) := rfl

/-- The homothetic enveloping triangle `P₁' P₂' P₃'` for a right-angled triangle `T` and
positive side-to-sagitta ratio `k > 0`. -/
noncomputable def envelopingTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    (hk : 0 < k) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  T.map (AffineMap.homothety (pythagoreanCenter T) (homothetyScale T k))
    (AffineMap.homothety_injective _ (by
      have hh := height_zero_pos T hright; have h1 := sideLength1_pos T
      rw [homothetyScale_def]; positivity))

/-- Definitional unfolding of `envelopingTriangle`. -/
theorem envelopingTriangle_def
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (hk : 0 < k) :
    envelopingTriangle T k hright hk =
      T.map (AffineMap.homothety (pythagoreanCenter T) (homothetyScale T k))
        (AffineMap.homothety_injective _ (zero_lt_one.trans (one_lt_homothetyScale T hk)).ne') :=
  rfl

/-- The vertices of `envelopingTriangle T k hright hk` are `envelopingVertex T k`. -/
@[simp, grind =]
theorem envelopingTriangle_points
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    (hk : 0 < k) (i : Fin 3) :
    (envelopingTriangle T k hright hk).points i = envelopingVertex T k i := rfl

/-- Exterior tangent line parallel to the hypotenuse `P₁ P₂` through the outward sagitta
endpoint `midpoint ℝ (T.points 1) (T.points 2) + (l₁ / k) • n₁`. -/
noncomputable def envelopingLine1 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  perpLine (midpoint ℝ (T.points 1) (T.points 2) + (sideLength1 T / k) • outwardNormal1 T)
    (outwardNormal1 T)

/-- Definitional unfolding of `envelopingLine1`. -/
theorem envelopingLine1_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℝ) :
    envelopingLine1 T k =
      perpLine (midpoint ℝ (T.points 1) (T.points 2) + (sideLength1 T / k) • outwardNormal1 T)
        (outwardNormal1 T) := rfl

/-- Exterior tangent line parallel to leg `P₂ P₀` through the outward sagitta endpoint
`midpoint ℝ (T.points 2) (T.points 0) + (l₂ / k) • n₂`. -/
noncomputable def envelopingLine2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  perpLine (midpoint ℝ (T.points 2) (T.points 0) + (sideLength2 T / k) • outwardNormal2 T)
    (outwardNormal2 T)

/-- Definitional unfolding of `envelopingLine2`. -/
theorem envelopingLine2_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℝ) :
    envelopingLine2 T k =
      perpLine (midpoint ℝ (T.points 2) (T.points 0) + (sideLength2 T / k) • outwardNormal2 T)
        (outwardNormal2 T) := rfl

/-- Exterior tangent line parallel to leg `P₀ P₁` through the outward sagitta endpoint
`midpoint ℝ (T.points 0) (T.points 1) + (l₃ / k) • n₃`. -/
noncomputable def envelopingLine3 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  perpLine (midpoint ℝ (T.points 0) (T.points 1) + (sideLength3 T / k) • outwardNormal3 T)
    (outwardNormal3 T)

/-- Definitional unfolding of `envelopingLine3`. -/
theorem envelopingLine3_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℝ) :
    envelopingLine3 T k =
      perpLine (midpoint ℝ (T.points 0) (T.points 1) + (sideLength3 T / k) • outwardNormal3 T)
        (outwardNormal3 T) := rfl

/-- The displacement `envelopingVertex T k 0 - T.points 0` equals `-(sideLength1 T / k) •
outwardNormal1 T`, so segment `P₁ P₁'` is equal and parallel to the outward sagitta `f₁`. -/
theorem envelopingVertex_zero_sub_points_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (k : ℝ) :
    envelopingVertex T k 0 - T.points 0 = -(sideLength1 T / k) • outwardNormal1 T := by
  have hh := (height_zero_pos T hright).ne'
  rw [envelopingVertex_def, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    pythagoreanCenter_eq T hright, homothetyScale_def,
    show (1 + 2 * (sideLength1 T / k) / T.height 0) •
          (T.points 0 - (T.points 0 + (T.height 0 / 2) • outwardNormal1 T)) +
        (T.points 0 + (T.height 0 / 2) • outwardNormal1 T) - T.points 0 =
      (-(2 * (sideLength1 T / k) / T.height 0) * (T.height 0 / 2)) • outwardNormal1 T by module]
  congr 1; field_simp [hh]

/-- Distance between vertex `0` and its homothetic image `envelopingVertex T k 0` equals the
sagitta length `sideLength1 T / k` (`k > 0`). -/
theorem dist_envelopingVertex_zero_points_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    dist (envelopingVertex T k 0) (T.points 0) = sideLength1 T / k := by
  have hnonneg : 0 ≤ sideLength1 T / k := div_nonneg (sideLength1_pos T).le hk.le
  rw [dist_eq_norm, envelopingVertex_zero_sub_points_zero T hright k, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hnonneg, norm_outwardNormal1 T hright, mul_one]

private lemma envelopingVertex_zero_eq_add_normals
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (k : ℝ) :
    envelopingVertex T k 0 = T.points 0 + (sideLength2 T / k) • outwardNormal2 T +
      (sideLength3 T / k) • outwardNormal3 T := by
  have hl1 := (sideLength1_pos T).ne'
  have hsub := envelopingVertex_zero_sub_points_zero T hright k
  rw [outwardNormal1_def] at hsub; rw [outwardNormal2_def, outwardNormal3_def]
  have hrhs : -(sideLength1 T / k) •
      ((sideLength2 T / sideLength1 T) • legUnitVec3 T +
        (sideLength3 T / sideLength1 T) • legUnitVec2 T) =
      (sideLength2 T / k) • (-legUnitVec3 T) + (sideLength3 T / k) • (-legUnitVec2 T) := by
    rw [smul_add, smul_smul, smul_smul, smul_neg, smul_neg, ← neg_smul, ← neg_smul]
    congr 2 <;> field_simp [hl1]
  rw [hrhs] at hsub; rw [← sub_add_cancel (envelopingVertex T k 0) (T.points 0), hsub]; abel

/-- Vertex `0` of the enveloping triangle (`P₁'`) lies on both leg tangent lines
`envelopingLine2 T k` and `envelopingLine3 T k`. -/
theorem envelopingVertex_zero_mem
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (k : ℝ) :
    envelopingVertex T k 0 ∈ envelopingLine2 T k ∧
      envelopingVertex T k 0 ∈ envelopingLine3 T k := by
  have h0 := envelopingVertex_zero_eq_add_normals T hright k
  have hu32 := inner_legUnitVec3_legUnitVec2 T hright
  have hu23 : ⟪legUnitVec2 T, legUnitVec3 T⟫_ℝ = 0 := by rw [real_inner_comm, hu32]
  refine ⟨?_, ?_⟩
  · rw [envelopingLine2_def, mem_perpLine_iff, h0,
      show (T.points 0 + (sideLength2 T / k) • outwardNormal2 T +
            (sideLength3 T / k) • outwardNormal3 T) -
          (midpoint ℝ (T.points 2) (T.points 0) + (sideLength2 T / k) • outwardNormal2 T) =
        -(sideLength3 T / k + sideLength2 T / 2) • legUnitVec2 T by
          rw [midpoint_eq_smul_add, invOf_eq_inv, points_two_eq T, outwardNormal2_def,
            outwardNormal3_def]; module,
      outwardNormal2_def, inner_neg_left, real_inner_smul_right, hu32, mul_zero, neg_zero]
  · rw [envelopingLine3_def, mem_perpLine_iff, h0,
      show (T.points 0 + (sideLength2 T / k) • outwardNormal2 T +
            (sideLength3 T / k) • outwardNormal3 T) -
          (midpoint ℝ (T.points 0) (T.points 1) + (sideLength3 T / k) • outwardNormal3 T) =
        -(sideLength2 T / k + sideLength3 T / 2) • legUnitVec3 T by
          rw [midpoint_eq_smul_add, invOf_eq_inv, points_one_eq T, outwardNormal2_def,
            outwardNormal3_def]; module,
      outwardNormal3_def, inner_neg_left, real_inner_smul_right, hu23, mul_zero, neg_zero]

private lemma inner_outwardNormal1_sub_center_one
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    ⟪outwardNormal1 T, T.points 1 - pythagoreanCenter T⟫_ℝ = T.height 0 / 2 := by
  have hu23 : ⟪legUnitVec2 T, legUnitVec3 T⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_legUnitVec3_legUnitVec2 T hright]
  rw [pythagoreanCenter_eq T hright,
    show T.points 1 - (T.points 0 + (T.height 0 / 2) • outwardNormal1 T) =
      sideLength3 T • legUnitVec3 T - (T.height 0 / 2) • outwardNormal1 T by
        rw [points_one_eq T]; abel,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_outwardNormal1 T hright, one_pow, mul_one,
    outwardNormal1_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_legUnitVec3, one_pow, hu23,
    mul_one, mul_zero, add_zero, height_zero_eq T hright]
  ring

private lemma inner_outwardNormal1_sub_center_two
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    ⟪outwardNormal1 T, T.points 2 - pythagoreanCenter T⟫_ℝ = T.height 0 / 2 := by
  rw [show T.points 2 - pythagoreanCenter T =
      (T.points 1 - pythagoreanCenter T) + (T.points 2 - T.points 1) by abel,
    inner_add_right, inner_outwardNormal1_sub_center_one T hright,
    inner_outwardNormal1_hypotenuse T hright, add_zero]

private lemma inner_outwardNormal1_sagitta1_sub_center
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (k : ℝ) :
    ⟪outwardNormal1 T,
      (midpoint ℝ (T.points 1) (T.points 2) + (sideLength1 T / k) • outwardNormal1 T) -
        pythagoreanCenter T⟫_ℝ = T.height 0 / 2 + sideLength1 T / k := by
  rw [show (midpoint ℝ (T.points 1) (T.points 2) + (sideLength1 T / k) • outwardNormal1 T) -
        pythagoreanCenter T =
      (1 / 2 : ℝ) • (T.points 1 - pythagoreanCenter T) +
        (1 / 2 : ℝ) • (T.points 2 - pythagoreanCenter T) +
        (sideLength1 T / k) • outwardNormal1 T by
          rw [midpoint_eq_smul_add, invOf_eq_inv]; module,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, inner_outwardNormal1_sub_center_one T hright,
    inner_outwardNormal1_sub_center_two T hright, real_inner_self_eq_norm_sq,
    norm_outwardNormal1 T hright, one_pow]
  ring

private lemma envelopingVertex_mem_envelopingLine1
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (k : ℝ) {i : Fin 3}
    (hi : ⟪outwardNormal1 T, T.points i - pythagoreanCenter T⟫_ℝ = T.height 0 / 2) :
    envelopingVertex T k i ∈ envelopingLine1 T k := by
  have hh := (height_zero_pos T hright).ne'
  set S₁ := midpoint ℝ (T.points 1) (T.points 2) + (sideLength1 T / k) • outwardNormal1 T
  rw [envelopingLine1_def, mem_perpLine_iff,
    show envelopingVertex T k i - S₁ =
      homothetyScale T k • (T.points i - pythagoreanCenter T) - (S₁ - pythagoreanCenter T) by
        simp only [envelopingVertex_def, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; abel,
    inner_sub_right, real_inner_smul_right, hi,
    inner_outwardNormal1_sagitta1_sub_center T hright k, homothetyScale_def]
  field_simp [hh]; ring

private lemma envelopingVertex_mem_perpLine_of_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {S : EuclideanSpace ℝ (Fin 2)} {n u : EuclideanSpace ℝ (Fin 2)} (k l : ℝ) {i : Fin 3}
    (h0 : envelopingVertex T k 0 ∈ perpLine S n)
    (hi : T.points i = T.points 0 + l • u) (hnu : ⟪n, u⟫_ℝ = 0) :
    envelopingVertex T k i ∈ perpLine S n := by
  have hdiff : envelopingVertex T k i - envelopingVertex T k 0 = (homothetyScale T k * l) • u := by
    simp only [envelopingVertex_def, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    rw [hi]; module
  rw [mem_perpLine_iff] at h0 ⊢
  rw [show envelopingVertex T k i - S =
      (envelopingVertex T k 0 - S) + (homothetyScale T k * l) • u by rw [← hdiff]; abel,
    inner_add_right, h0, zero_add, real_inner_smul_right, hnu, mul_zero]

/-- Vertex `1` of the enveloping triangle (`P₂'`) lies on both leg tangent line
`envelopingLine3 T k` and hypotenuse tangent line `envelopingLine1 T k`. -/
theorem envelopingVertex_one_mem
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (k : ℝ) :
    envelopingVertex T k 1 ∈ envelopingLine3 T k ∧
      envelopingVertex T k 1 ∈ envelopingLine1 T k := by
  refine ⟨?_, envelopingVertex_mem_envelopingLine1 T hright k
    (inner_outwardNormal1_sub_center_one T hright)⟩
  rw [envelopingLine3_def]
  exact envelopingVertex_mem_perpLine_of_zero T k (sideLength3 T)
    (by simpa only [envelopingLine3_def] using (envelopingVertex_zero_mem T hright k).2)
    (points_one_eq T)
    (by rw [outwardNormal3_def, inner_neg_left, real_inner_comm,
          inner_legUnitVec3_legUnitVec2 T hright, neg_zero])

/-- Vertex `2` of the enveloping triangle (`P₃'`) lies on both hypotenuse tangent line
`envelopingLine1 T k` and leg tangent line `envelopingLine2 T k`. -/
theorem envelopingVertex_two_mem
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) (k : ℝ) :
    envelopingVertex T k 2 ∈ envelopingLine1 T k ∧
      envelopingVertex T k 2 ∈ envelopingLine2 T k := by
  refine ⟨envelopingVertex_mem_envelopingLine1 T hright k
    (inner_outwardNormal1_sub_center_two T hright), ?_⟩
  rw [envelopingLine2_def]
  exact envelopingVertex_mem_perpLine_of_zero T k (sideLength2 T)
    (by simpa only [envelopingLine2_def] using (envelopingVertex_zero_mem T hright k).1)
    (points_two_eq T)
    (by rw [outwardNormal2_def, inner_neg_left, inner_legUnitVec3_legUnitVec2 T hright, neg_zero])

private lemma envelopingVertex_sub (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℝ) (i j : Fin 3) :
    envelopingVertex T k i - envelopingVertex T k j =
      homothetyScale T k • (T.points i - T.points j) := by
  simp only [envelopingVertex_def, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  module

private lemma affineSpan_envelopingVertex_eq_perpLine
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℝ} (hk : 0 < k) {i j : Fin 3} (hij : i ≠ j)
    {S n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0)
    (hi : envelopingVertex T k i ∈ perpLine S n)
    (hj : envelopingVertex T k j ∈ perpLine S n) :
    line[ℝ, envelopingVertex T k i, envelopingVertex T k j] = perpLine S n := by
  refine AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le
      (affineSpan_le.mpr (Set.pair_subset_iff.mpr ⟨hi, hj⟩))) ?_)
    ⟨envelopingVertex T k i, left_mem_affineSpan_pair ℝ _ _, hi⟩
  have hscale_ne := (zero_lt_one.trans (one_lt_homothetyScale T hk)).ne'
  have hdiff_ne : envelopingVertex T k j -ᵥ envelopingVertex T k i ≠ 0 := by
    rw [vsub_eq_sub, envelopingVertex_sub]
    exact smul_ne_zero hscale_ne (sub_ne_zero.mpr (T.independent.injective.ne hij.symm))
  have hdir1 :
      Module.finrank ℝ
        (line[ℝ, envelopingVertex T k i, envelopingVertex T k j]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton (K := ℝ) hdiff_ne
  have hdir2 : Module.finrank ℝ (perpLine S n).direction = 1 := by
    rw [perpLine_def, AffineSubspace.direction_mk']
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    rw [finrank_span_singleton (K := ℝ) hn, finrank_euclideanSpace_fin] at hsum; omega
  rw [hdir1, hdir2]

/-- The enveloping vertices `envelopingVertex T k 1` and `envelopingVertex T k 2` span the
exterior hypotenuse tangent line `envelopingLine1 T k`. -/
theorem affineSpan_envelopingVertex_one_two
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    line[ℝ, envelopingVertex T k 1, envelopingVertex T k 2] = envelopingLine1 T k := by
  have hn1 : outwardNormal1 T ≠ 0 := fun h ↦
    (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [h] using norm_outwardNormal1 T hright)
  exact affineSpan_envelopingVertex_eq_perpLine T hk (by decide) hn1
    (envelopingVertex_one_mem T hright k).2 (envelopingVertex_two_mem T hright k).1

/-- The enveloping vertices `envelopingVertex T k 2` and `envelopingVertex T k 0` span the
exterior leg tangent line `envelopingLine2 T k`. -/
theorem affineSpan_envelopingVertex_two_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    line[ℝ, envelopingVertex T k 2, envelopingVertex T k 0] = envelopingLine2 T k := by
  have hn2 : outwardNormal2 T ≠ 0 := fun h ↦
    (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [h] using norm_outwardNormal2 T)
  exact affineSpan_envelopingVertex_eq_perpLine T hk (by decide) hn2
    (envelopingVertex_two_mem T hright k).2 (envelopingVertex_zero_mem T hright k).1

/-- The enveloping vertices `envelopingVertex T k 0` and `envelopingVertex T k 1` span the
exterior leg tangent line `envelopingLine3 T k`. -/
theorem affineSpan_envelopingVertex_zero_one
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    line[ℝ, envelopingVertex T k 0, envelopingVertex T k 1] = envelopingLine3 T k := by
  have hn3 : outwardNormal3 T ≠ 0 := fun h ↦
    (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [h] using norm_outwardNormal3 T)
  exact affineSpan_envelopingVertex_eq_perpLine T hk (by decide) hn3
    (envelopingVertex_zero_mem T hright k).2 (envelopingVertex_one_mem T hright k).1

/-- The enveloping triangle `envelopingTriangle T k hright hk` is right-angled at vertex `0`. -/
theorem envelopingTriangle_rightAngle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    angle ((envelopingTriangle T k hright hk).points 1)
      ((envelopingTriangle T k hright hk).points 0)
      ((envelopingTriangle T k hright hk).points 2) = π / 2 := by
  have hinner : ⟪T.points 1 - T.points 0, T.points 2 - T.points 0⟫_ℝ = 0 := by
    rwa [EuclideanGeometry.angle,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hright
  rw [envelopingTriangle_points, envelopingTriangle_points, envelopingTriangle_points,
    EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub, envelopingVertex_sub, envelopingVertex_sub,
    real_inner_smul_left, real_inner_smul_right, hinner, mul_zero, mul_zero]

/-- The side lengths of `envelopingTriangle T k hright hk` scale those of `T` by the uniform
factor `homothetyScale T k`, establishing similarity of the enveloping and original triangles. -/
theorem envelopingTriangle_sideLengths
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    sideLength1 (envelopingTriangle T k hright hk) = homothetyScale T k * sideLength1 T ∧
      sideLength2 (envelopingTriangle T k hright hk) = homothetyScale T k * sideLength2 T ∧
      sideLength3 (envelopingTriangle T k hright hk) = homothetyScale T k * sideLength3 T := by
  have hpos := zero_lt_one.trans (one_lt_homothetyScale T hk)
  have hdist : ∀ i j : Fin 3,
      dist (envelopingVertex T k i) (envelopingVertex T k j) =
        homothetyScale T k * dist (T.points i) (T.points j) := fun i j ↦ by
    rw [dist_eq_norm, dist_eq_norm, envelopingVertex_sub, norm_smul,
      Real.norm_of_nonneg hpos.le]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sideLength1_def, envelopingTriangle_points] using hdist 1 2
  · simpa only [sideLength2_def, envelopingTriangle_points] using hdist 2 0
  · simpa only [sideLength3_def, envelopingTriangle_points] using hdist 0 1

/-- Distance from the Pythagorean centre to `envelopingVertex T k 0` equals `h₁ / 2 + l₁ / k`. -/
theorem dist_pythagoreanCenter_envelopingVertex_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    dist (pythagoreanCenter T) (envelopingVertex T k 0) = T.height 0 / 2 + sideLength1 T / k := by
  have hpos : 0 ≤ T.height 0 / 2 + sideLength1 T / k :=
    add_nonneg (div_nonneg (height_zero_pos T hright).le zero_le_two)
      (div_nonneg (sideLength1_pos T).le hk.le)
  rw [dist_eq_norm, show pythagoreanCenter T - envelopingVertex T k 0 =
      (T.height 0 / 2 + sideLength1 T / k) • outwardNormal1 T by
        rw [show pythagoreanCenter T - envelopingVertex T k 0 =
            (pythagoreanCenter T - T.points 0) - (envelopingVertex T k 0 - T.points 0) by abel,
          pythagoreanCenter_eq T hright, envelopingVertex_zero_sub_points_zero T hright k]; module,
    norm_smul, Real.norm_of_nonneg hpos, norm_outwardNormal1 T hright, mul_one]

/-- Euclidean distance from the Pythagorean centre to the exterior hypotenuse tangent line
`envelopingLine1 T k` equals `h₁ / 2 + l₁ / k`. -/
theorem infDist_pythagoreanCenter_envelopingLine1
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    Metric.infDist (pythagoreanCenter T) (envelopingLine1 T k) =
      T.height 0 / 2 + sideLength1 T / k := by
  have hpos : 0 ≤ T.height 0 / 2 + sideLength1 T / k :=
    add_nonneg (div_nonneg (height_zero_pos T hright).le zero_le_two)
      (div_nonneg (sideLength1_pos T).le hk.le)
  rw [envelopingLine1_def, infDist_perpLine_eq (norm_outwardNormal1 T hright),
    ← abs_neg, ← inner_neg_right, neg_sub,
    inner_outwardNormal1_sagitta1_sub_center T hright k, abs_of_nonneg hpos]

private lemma altitudeFoot_map_homothety
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≠ 0) (i : Fin 3) :
    (T.map (AffineMap.homothety c r) (AffineMap.homothety_injective c hr)).altitudeFoot i =
      AffineMap.homothety c r (T.altitudeFoot i) := by
  set f := AffineMap.homothety c r; have hf := AffineMap.homothety_injective c hr
  rw [Simplex.altitudeFoot, Simplex.orthogonalProjectionSpan, coe_orthogonalProjection_eq_iff_mem]
  have hspan : affineSpan ℝ (Set.range ((T.map f hf).faceOpposite i).points) =
      (affineSpan ℝ (Set.range (T.faceOpposite i).points)).map f := by
    rw [Simplex.faceOpposite_map, Simplex.map_points, Set.range_comp, AffineSubspace.map_span]
  refine ⟨?_, ?_⟩
  · rw [hspan]; exact AffineSubspace.mem_map_of_mem f (T.altitudeFoot_mem_affineSpan_faceOpposite i)
  · rw [hspan, AffineSubspace.map_direction, Submodule.mem_orthogonal]
    intro w hw; obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    have hmem := vsub_orthogonalProjection_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (T.faceOpposite i).points)) (T.points i)
    rw [Submodule.mem_orthogonal] at hmem
    have horth : ⟪v, T.points i -ᵥ T.altitudeFoot i⟫_ℝ = 0 := hmem v hv
    rw [show (T.map f hf).points i -ᵥ f (T.altitudeFoot i) = r • (T.points i -ᵥ T.altitudeFoot i)
        by rw [Simplex.map_points, Function.comp_apply, ← f.linear_apply_vsub,
          AffineMap.homothety_linear]; rfl,
      show f.linear v = r • v by rw [AffineMap.homothety_linear]; rfl,
      real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]

/-- Altitude foot of `envelopingTriangle T k hright hk` from vertex `0` onto its hypotenuse. -/
theorem envelopingTriangle_altitudeFoot_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    (envelopingTriangle T k hright hk).altitudeFoot 0 =
      (envelopingTriangle T k hright hk).points 0 +
        (T.height 0 + 2 * (sideLength1 T / k)) • outwardNormal1 T := by
  have hh := (height_zero_pos T hright).ne'; have hl1 := (sideLength1_pos T).ne'
  have hl2 := (sideLength2_pos T).ne'; have hl3 := (sideLength3_pos T).ne'
  have hscale_ne := (zero_lt_one.trans (one_lt_homothetyScale T hk)).ne'
  refine eq_add_of_sub_eq' ?_
  rw [envelopingTriangle_def, altitudeFoot_map_homothety T (pythagoreanCenter T) hscale_ne 0,
    ← envelopingTriangle_def T k hright hk, envelopingTriangle_points, envelopingVertex_def,
    ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, AffineMap.homothety_linear]
  change homothetyScale T k • (T.altitudeFoot 0 - T.points 0) = _
  rw [altitudeFoot_zero_eq T hright,
    show T.points 0 + (sideLength2 T * sideLength3 T / sideLength1 T) • outwardNormal1 T -
        T.points 0 =
      (sideLength2 T * sideLength3 T / sideLength1 T) • outwardNormal1 T by module,
    smul_smul, homothetyScale_def, height_zero_eq T hright]
  congr 1; field_simp [hh, hl1, hl2, hl3]

/-- Invariance of the Pythagorean centre: `pythagoreanCenter T` is the midpoint of the altitude
from vertex `0` of every generated enveloping triangle `envelopingTriangle T k hright hk`. -/
@[simp, grind =]
theorem pythagoreanCenter_envelopingTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k : ℝ} (hk : 0 < k) :
    pythagoreanCenter (envelopingTriangle T k hright hk) = pythagoreanCenter T := by
  rw [pythagoreanCenter_def, envelopingTriangle_points, envelopingVertex_def,
    envelopingTriangle_def, altitudeFoot_map_homothety T (pythagoreanCenter T)
      (zero_lt_one.trans (one_lt_homothetyScale T hk)).ne' 0,
    ← AffineMap.map_midpoint, ← pythagoreanCenter_def, AffineMap.homothety_apply_same]

/-- Transitive homothety between any two enveloping vertex configurations: for `k₁ > 0` and
`k₂ : ℝ`, `envelopingVertex T k₂ i` is the image of `envelopingVertex T k₁ i` under the
homothety centered at `pythagoreanCenter T` with scale
`homothetyScale T k₂ / homothetyScale T k₁`. -/
theorem envelopingVertex_homothety
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k₁ : ℝ} (hk₁ : 0 < k₁) (k₂ : ℝ) (i : Fin 3) :
    envelopingVertex T k₂ i =
      AffineMap.homothety (pythagoreanCenter T) (homothetyScale T k₂ / homothetyScale T k₁)
        (envelopingVertex T k₁ i) := by
  rw [envelopingVertex_def, envelopingVertex_def, ← AffineMap.homothety_mul_apply,
    div_mul_cancel₀ _ (zero_lt_one.trans (one_lt_homothetyScale T hk₁)).ne']

/-- Transitive homothety between any two enveloping triangles
`envelopingTriangle T k₁ hright hk₁` and `envelopingTriangle T k₂ hright hk₂`. -/
theorem envelopingTriangle_homothety
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (i : Fin 3) :
    (envelopingTriangle T k₂ hright hk₂).points i =
      AffineMap.homothety (pythagoreanCenter T) (homothetyScale T k₂ / homothetyScale T k₁)
        ((envelopingTriangle T k₁ hright hk₁).points i) := by
  simpa only [envelopingTriangle_points] using envelopingVertex_homothety T hk₁ k₂ i

end HomotheticEnvelopingTriangles

section ConcreteWitness

private lemma fin2_eq_iff (x y : EuclideanSpace ℝ (Fin 2)) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i <;> assumption

private lemma homothetyScale_rightTriangle345 (k : ℝ) :
    homothetyScale rightTriangle345 k = 1 + 25 / (6 * k) := by
  rw [homothetyScale_def, sideLength1_rightTriangle345, height_rightTriangle345]; ring

/-- Closed-form vertex coordinates of `envelopingVertex rightTriangle345 k i` for `k ≠ 0`. -/
theorem envelopingVertex_rightTriangle345 {k : ℝ} (hk : k ≠ 0) :
    envelopingVertex rightTriangle345 k 0 = !₂[-(4 / k), -(3 / k)] ∧
      envelopingVertex rightTriangle345 k 1 = !₂[3 + 17 / (2 * k), -(3 / k)] ∧
      envelopingVertex rightTriangle345 k 2 = !₂[-(4 / k), 4 + 41 / (3 * k)] := by
  have hp2 : rightTriangle345.points 2 = !₂[0, 4] := rfl
  rw [envelopingVertex_def, envelopingVertex_def, envelopingVertex_def, hp2,
    pythagoreanCenter_rightTriangle345, homothetyScale_rightTriangle345]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [fin2_eq_iff]
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, rightTriangle345_points,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> · field_simp [hk]; ring

/-- Concrete homothety witness on `rightTriangle345` relating `k₁ = 5` and `k₂ = 10` across all
three vertices `i : Fin 3`. -/
theorem envelopingVertex_rightTriangle345_homothety_witness (i : Fin 3) :
    envelopingVertex rightTriangle345 10 i =
      AffineMap.homothety (pythagoreanCenter rightTriangle345) ((17 : ℝ) / 22)
        (envelopingVertex rightTriangle345 5 i) := by
  have hratio :
      homothetyScale rightTriangle345 10 / homothetyScale rightTriangle345 5 = 17 / 22 := by
    rw [homothetyScale_rightTriangle345, homothetyScale_rightTriangle345]; norm_num
  have h := envelopingVertex_homothety rightTriangle345 (by norm_num : (0 : ℝ) < 5) 10 i
  rwa [hratio] at h

end ConcreteWitness

end Papers.arxiv_2511_00007
