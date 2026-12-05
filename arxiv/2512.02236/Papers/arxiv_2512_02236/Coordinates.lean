module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold and Jaewoo Park,
   "Snell meets Fagnano. Path optimization through an imperfect mirror.", arXiv:2512.02236,
   https://arxiv.org/abs/2512.02236. Original paper copyright (c) 2025 Maxim Arnold and
   Jaewoo Park, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.BarycentricLine
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Triangle

import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Planar Triangle Coordinate Systems: Barycentric, Trilinear, and Tripolar Coordinates

Formalization of the planar triangle coordinate parametrizations (`\label{def: coord}` in
Section 2) from Maxim Arnold and Jaewoo Park,
*Snell meets Fagnano. Path optimization through an imperfect mirror.* (`arXiv:2512.02236`,
`OBSOLETE.tex`).

## Main declarations

* `EuclideanGeometry.baryPoint_orthBaryCoord_eq`,
  `EuclideanGeometry.orthBaryCoord_zero_eq_planarCross`,
  `EuclideanGeometry.orthBaryCoord_one_eq_planarCross`,
  `EuclideanGeometry.orthBaryCoord_two_eq_planarCross`,
  `EuclideanGeometry.affineCombination_orthBaryCoord_eq`,
  `EuclideanGeometry.mem_interior_iff_orthBaryCoord_pos`,
  `EuclideanGeometry.mem_closedInterior_iff_orthBaryCoord_nonneg`: signed-area formulas for
  normalized barycentric coordinates and interior / closed-interior positivity criteria.
* `EuclideanGeometry.trilinearCoords`,
  `EuclideanGeometry.signedInfDist_eq_orthBaryCoord_mul_height`,
  `EuclideanGeometry.orthBaryCoord_eq_dist_mul_signedInfDist_div_two_volume`,
  `EuclideanGeometry.orthBaryCoord_eq_dist_mul_trilinearCoords_div_two_volume`,
  `EuclideanGeometry.mem_interior_iff_trilinearCoords_pos`: signed-distance trilinear coordinates
  and exact conversion $(\rho_a, \rho_b, \rho_c) = \frac{1}{2|\triangle ABC|}(a l_a, b l_b, c l_c)$.
* `EuclideanGeometry.HasTripolarCoords`, `EuclideanGeometry.hasTripolarCoords_smul`,
  `EuclideanGeometry.exists_tripolarCoords_empty`,
  `EuclideanGeometry.exists_tripolarCoords_unique`,
  `EuclideanGeometry.exists_tripolarCoords_two_distinct`: homogeneous tripolar coordinates,
  positive scaling invariance, and explicit planar witnesses attaining $0$, $1$, or $2$ points.

## Source correspondence

* `OBSOLETE.tex` (Section 2).
-/

@[expose] public section

open scoped Affine EuclideanGeometry EuclideanSpace Real

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

/-! ### Private coordinate helpers -/

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]; simp

private lemma affineSpan_triangle_eq_top {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
  (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-! ### Section 1: Barycentric, Trilinear, and Tripolar Parametrizations -/

section Coordinates

/-- Every point `P : EuclideanSpace ℝ (Fin 2)` equals the `baryPoint` formed from its own
orthogonal barycentric coordinates relative to any affinely independent triangle `(A, B, C)`. -/
theorem baryPoint_orthBaryCoord_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    baryPoint A B C (orthBaryCoord h 0 P) (orthBaryCoord h 1 P) (orthBaryCoord h 2 P) = P := by
  rw [baryPoint_orthBaryCoord h P,
    triangleOrthProj_of_mem_affineSpan A B C
      ((affineSpan_triangle_eq_top h) ▸ AffineSubspace.mem_top ℝ _ P)]

private lemma orthBaryCoord_eq_planarCross_triple {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    orthBaryCoord h 0 P = planarCross (B - P) (C - P) / planarCross (B - A) (C - A) ∧
      orthBaryCoord h 1 P = planarCross (C - P) (A - P) / planarCross (B - A) (C - A) ∧
      orthBaryCoord h 2 P = planarCross (A - P) (B - P) / planarCross (B - A) (C - A) := by
  set D := planarCross (B - A) (C - A)
  have hD : D ≠ 0 := (planarCross_ne_zero_iff_affineIndependent A B C).mpr h
  set x := planarCross (B - P) (C - P) / D
  set y := planarCross (C - P) (A - P) / D
  set z := planarCross (A - P) (B - P) / D
  have hsumD : planarCross (B - P) (C - P) + planarCross (C - P) (A - P) +
      planarCross (A - P) (B - P) = D := by
    simp only [D, planarCross_def, PiLp.sub_apply]; ring
  have hsum : x + y + z = 1 := by
    simp only [x, y, z]; rw [← add_div, ← add_div, hsumD, div_self hD]
  have hsum_ne : x + y + z ≠ 0 := by rw [hsum]; exact one_ne_zero
  have hcomb : x • A + y • B + z • C = P := by
    ext i; fin_cases i
    · have h0 : planarCross (B - P) (C - P) * A 0 + planarCross (C - P) (A - P) * B 0 +
          planarCross (A - P) (B - P) * C 0 = D * P 0 := by
        simp only [D, planarCross_def, PiLp.sub_apply]; ring
      simp only [x, y, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hD]
      exact h0
    · have h1 : planarCross (B - P) (C - P) * A 1 + planarCross (C - P) (A - P) * B 1 +
          planarCross (A - P) (B - P) * C 1 = D * P 1 := by
        simp only [D, planarCross_def, PiLp.sub_apply]; ring
      simp only [x, y, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hD]
      exact h1
  have hP : baryPoint A B C x y z = P := by
    rw [baryPoint_eq_linear_combination A B C hsum_ne, hsum, inv_one, one_mul, one_mul, one_mul]
    exact hcomb
  have h0 := orthBaryCoord_baryPoint h hsum_ne 0
  have h1 := orthBaryCoord_baryPoint h hsum_ne 1
  have h2 := orthBaryCoord_baryPoint h hsum_ne 2
  rw [hP] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, baryWeights_zero, hsum, inv_one, one_mul]
  · rw [h1, baryWeights_one, hsum, inv_one, one_mul]
  · rw [h2, baryWeights_two, hsum, inv_one, one_mul]

/-- First normalized barycentric coordinate expressed as the signed-area ratio
`planarCross (B - P) (C - P) / planarCross (B - A) (C - A)`. -/
theorem orthBaryCoord_zero_eq_planarCross {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    orthBaryCoord h 0 P = planarCross (B - P) (C - P) / planarCross (B - A) (C - A) :=
  (orthBaryCoord_eq_planarCross_triple h P).1

/-- Second normalized barycentric coordinate expressed as the signed-area ratio
`planarCross (C - P) (A - P) / planarCross (B - A) (C - A)`. -/
theorem orthBaryCoord_one_eq_planarCross {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    orthBaryCoord h 1 P = planarCross (C - P) (A - P) / planarCross (B - A) (C - A) :=
  (orthBaryCoord_eq_planarCross_triple h P).2.1

/-- Third normalized barycentric coordinate expressed as the signed-area ratio
`planarCross (A - P) (B - P) / planarCross (B - A) (C - A)`. -/
theorem orthBaryCoord_two_eq_planarCross {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    orthBaryCoord h 2 P = planarCross (A - P) (B - P) / planarCross (B - A) (C - A) :=
  (orthBaryCoord_eq_planarCross_triple h P).2.2

/-- A point `P : EuclideanSpace ℝ (Fin 2)` equals the affine combination of the vertices of `T`
with weights given by `orthBaryCoord (triangle_affineIndependent T) · P`. -/
theorem affineCombination_orthBaryCoord_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) :
    Finset.univ.affineCombination ℝ T.points
      (fun i ↦ orthBaryCoord (triangle_affineIndependent T) i P) = P := by
  have h := triangle_affineIndependent T
  have hsum : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P = 1 := by
    simpa [Fin.sum_univ_three] using sum_orthBaryCoord h P
  have hsum_ne : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P ≠ 0 := by
    rw [hsum]; exact one_ne_zero
  have hb := baryPoint_orthBaryCoord_eq h P
  rw [baryPoint_eq_linear_combination _ _ _ hsum_ne, hsum, inv_one, one_mul, one_mul, one_mul] at hb
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    (by simpa [Fin.sum_univ_three] using hsum), Fin.sum_univ_three]
  exact hb

/-- A planar point lies in the open interior `T.interior` of a triangle `T` if and only if all
three of its normalized barycentric coordinates are strictly positive. -/
theorem mem_interior_iff_orthBaryCoord_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ T.interior ↔
      0 < orthBaryCoord (triangle_affineIndependent T) 0 P ∧
      0 < orthBaryCoord (triangle_affineIndependent T) 1 P ∧
      0 < orthBaryCoord (triangle_affineIndependent T) 2 P := by
  have h := triangle_affineIndependent T
  have hsum : (∑ i : Fin 3, orthBaryCoord h i P) = 1 := sum_orthBaryCoord h P
  have hsum3 : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P = 1 := by
    simpa [Fin.sum_univ_three] using hsum
  have hcomb := affineCombination_orthBaryCoord_eq T P
  constructor
  · intro hp
    rw [← hcomb, T.affineCombination_mem_interior_iff hsum] at hp
    exact ⟨(hp 0).1, (hp 1).1, (hp 2).1⟩
  · rintro ⟨h0, h1, h2⟩
    rw [← hcomb, T.affineCombination_mem_interior_iff hsum]
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · exact ⟨h0, by linarith⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨h2, by linarith⟩

/-- A planar point lies in the closed interior `T.closedInterior` of a triangle `T` if and only if
all three of its normalized barycentric coordinates are nonnegative. -/
theorem mem_closedInterior_iff_orthBaryCoord_nonneg
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ T.closedInterior ↔
      0 ≤ orthBaryCoord (triangle_affineIndependent T) 0 P ∧
      0 ≤ orthBaryCoord (triangle_affineIndependent T) 1 P ∧
      0 ≤ orthBaryCoord (triangle_affineIndependent T) 2 P := by
  have h := triangle_affineIndependent T
  have hsum : (∑ i : Fin 3, orthBaryCoord h i P) = 1 := sum_orthBaryCoord h P
  have hsum3 : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P = 1 := by
    simpa [Fin.sum_univ_three] using hsum
  have hcomb := affineCombination_orthBaryCoord_eq T P
  constructor
  · intro hp
    rw [← hcomb, T.affineCombination_mem_closedInterior_iff hsum] at hp
    exact ⟨(hp 0).1, (hp 1).1, (hp 2).1⟩
  · rintro ⟨h0, h1, h2⟩
    rw [← hcomb, T.affineCombination_mem_closedInterior_iff hsum]
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · exact ⟨h0, by linarith⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨h2, by linarith⟩

/-- The signed trilinear coordinates of `P` relative to a planar triangle `T`, given by the
signed distances `T.signedInfDist i P` from `P` to each sideline. -/
noncomputable def trilinearCoords (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  fun i ↦ T.signedInfDist i P

/-- Definitional unfolding of `EuclideanGeometry.trilinearCoords`. -/
theorem trilinearCoords_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) :
    trilinearCoords T P = fun i ↦ T.signedInfDist i P :=
  rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.trilinearCoords`. -/
@[simp, grind =]
theorem trilinearCoords_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    trilinearCoords T P i = T.signedInfDist i P :=
  rfl

/-- Signed distance identity `T.signedInfDist i P = orthBaryCoord h i P * T.height i`. -/
theorem signedInfDist_eq_orthBaryCoord_mul_height
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P : EuclideanSpace ℝ (Fin 2))
    (i : Fin 3) :
    T.signedInfDist i P = orthBaryCoord (triangle_affineIndependent T) i P * T.height i := by
  have hsum : (∑ j : Fin 3, orthBaryCoord (triangle_affineIndependent T) j P) = 1 :=
    sum_orthBaryCoord (triangle_affineIndependent T) P
  conv_lhs => rw [← affineCombination_orthBaryCoord_eq T P]
  rw [T.signedInfDist_affineCombination i hsum, Affine.Simplex.height,
    Affine.Simplex.altitudeFoot, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]

/-- Exact conversion between normalized barycentric coordinates and signed trilinear distances:
$(\rho_a, \rho_b, \rho_c) = \frac{1}{2|\triangle ABC|}(a l_a, b l_b, c l_c)$. -/
theorem orthBaryCoord_eq_dist_mul_signedInfDist_div_two_volume
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P : EuclideanSpace ℝ (Fin 2)) :
    (orthBaryCoord (triangle_affineIndependent T) 0 P,
      orthBaryCoord (triangle_affineIndependent T) 1 P,
      orthBaryCoord (triangle_affineIndependent T) 2 P) =
    (dist (T.points 1) (T.points 2) * T.signedInfDist 0 P / (2 * T.volume),
      dist (T.points 2) (T.points 0) * T.signedInfDist 1 P / (2 * T.volume),
      dist (T.points 0) (T.points 1) * T.signedInfDist 2 P / (2 * T.volume)) := by
  have hvol0 : 2 * T.volume = dist (T.points 1) (T.points 2) * T.height 0 := by
    have hv := T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
    linarith
  have hvol1 : 2 * T.volume = dist (T.points 2) (T.points 0) * T.height 1 := by
    have hv := T.volume_eq_height_mul (i₁ := 1) (i₂ := 2) (i₃ := 0)
      (by decide) (by decide) (by decide)
    linarith
  have hvol2 : 2 * T.volume = dist (T.points 0) (T.points 1) * T.height 2 := by
    have hv := T.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1)
      (by decide) (by decide) (by decide)
    linarith
  have ha : dist (T.points 1) (T.points 2) ≠ 0 :=
    (dist_pos.mpr (T.independent.injective.ne (by decide))).ne'
  have hb : dist (T.points 2) (T.points 0) ≠ 0 :=
    (dist_pos.mpr (T.independent.injective.ne (by decide))).ne'
  have hc : dist (T.points 0) (T.points 1) ≠ 0 :=
    (dist_pos.mpr (T.independent.injective.ne (by decide))).ne'
  have hh0 : T.height 0 ≠ 0 := (T.height_pos 0).ne'
  have hh1 : T.height 1 ≠ 0 := (T.height_pos 1).ne'
  have hh2 : T.height 2 ≠ 0 := (T.height_pos 2).ne'
  simp only [signedInfDist_eq_orthBaryCoord_mul_height]
  ext
  · rw [hvol0]; field_simp [ha, hh0]
  · rw [hvol1]; field_simp [hb, hh1]
  · rw [hvol2]; field_simp [hc, hh2]

/-- Coordinatewise trilinear-to-barycentric conversion in terms of `trilinearCoords`. -/
theorem orthBaryCoord_eq_dist_mul_trilinearCoords_div_two_volume
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P : EuclideanSpace ℝ (Fin 2)) :
    orthBaryCoord (triangle_affineIndependent T) 0 P =
        dist (T.points 1) (T.points 2) * trilinearCoords T P 0 / (2 * T.volume) ∧
      orthBaryCoord (triangle_affineIndependent T) 1 P =
        dist (T.points 2) (T.points 0) * trilinearCoords T P 1 / (2 * T.volume) ∧
      orthBaryCoord (triangle_affineIndependent T) 2 P =
        dist (T.points 0) (T.points 1) * trilinearCoords T P 2 / (2 * T.volume) := by
  have h := orthBaryCoord_eq_dist_mul_signedInfDist_div_two_volume T P
  simp only [Prod.mk.injEq, trilinearCoords_apply] at h ⊢
  exact h

/-- A planar point lies in `T.interior` if and only if all three of its trilinear coordinates are
strictly positive. -/
theorem mem_interior_iff_trilinearCoords_pos
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ T.interior ↔
      0 < trilinearCoords T P 0 ∧ 0 < trilinearCoords T P 1 ∧ 0 < trilinearCoords T P 2 := by
  rw [mem_interior_iff_orthBaryCoord_pos, trilinearCoords_apply, trilinearCoords_apply,
    trilinearCoords_apply, signedInfDist_eq_orthBaryCoord_mul_height,
    signedInfDist_eq_orthBaryCoord_mul_height, signedInfDist_eq_orthBaryCoord_mul_height]
  simp only [mul_pos_iff_of_pos_right (T.height_pos _)]

/-- Homogeneous tripolar coordinates relative to reference vertices `(A, B, C)` in `ℝ²`:
`dist A P = s * rA`, `dist B P = s * rB`, `dist C P = s * rC` for some positive scale `s > 0`. -/
def HasTripolarCoords (A B C P : EuclideanSpace ℝ (Fin 2)) (rA rB rC : ℝ) : Prop :=
  ∃ s > 0, dist A P = s * rA ∧ dist B P = s * rB ∧ dist C P = s * rC

/-- Definitional unfolding of `EuclideanGeometry.HasTripolarCoords`. -/
theorem hasTripolarCoords_def (A B C P : EuclideanSpace ℝ (Fin 2)) (rA rB rC : ℝ) :
    HasTripolarCoords A B C P rA rB rC =
      (∃ s > 0, dist A P = s * rA ∧ dist B P = s * rB ∧ dist C P = s * rC) :=
  rfl

/-- Evaluation equivalence for `EuclideanGeometry.HasTripolarCoords`. -/
@[simp, grind =]
theorem hasTripolarCoords_iff (A B C P : EuclideanSpace ℝ (Fin 2)) (rA rB rC : ℝ) :
    HasTripolarCoords A B C P rA rB rC ↔
      ∃ s > 0, dist A P = s * rA ∧ dist B P = s * rB ∧ dist C P = s * rC :=
  Iff.rfl

/-- Positive scaling invariance of homogeneous tripolar coordinates. -/
theorem hasTripolarCoords_smul {A B C P : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hk : 0 < k)
    (rA rB rC : ℝ) :
    HasTripolarCoords A B C P (k * rA) (k * rB) (k * rC) ↔
      HasTripolarCoords A B C P rA rB rC := by
  refine ⟨fun ⟨s, hs, hA, hB, hC⟩ ↦ ⟨s * k, mul_pos hs hk, ?_, ?_, ?_⟩,
    fun ⟨s, hs, hA, hB, hC⟩ ↦ ⟨s / k, div_pos hs hk, ?_, ?_, ?_⟩⟩
  · rw [hA]; ring
  · rw [hB]; ring
  · rw [hC]; ring
  · rw [hA]; field_simp [hk.ne']
  · rw [hB]; field_simp [hk.ne']
  · rw [hC]; field_simp [hk.ne']

private lemma affineIndependent_tripolarWitness :
    AffineIndependent ℝ ![!₂[(0 : ℝ), 0], !₂[8, 0], !₂[0, 3]] := by
  rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]
  norm_num

/-- Concrete planar witness of a non-degenerate triangle and a strictly positive tripolar triple
`(1, 1, 10)` satisfied by zero points in `ℝ²`. -/
theorem exists_tripolarCoords_empty :
    ∃ (A B C : EuclideanSpace ℝ (Fin 2)) (rA rB rC : ℝ),
      AffineIndependent ℝ ![A, B, C] ∧ 0 < rA ∧ 0 < rB ∧ 0 < rC ∧
        ¬ ∃ P, HasTripolarCoords A B C P rA rB rC := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[8, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
  refine ⟨A, B, C, 1, 1, 10, affineIndependent_tripolarWitness, by norm_num, by norm_num,
    by norm_num, fun ⟨P, s, hs, hA, hB, hC⟩ ↦ ?_⟩
  have hAB : dist A B = 8 := by
    have hsq : dist A B ^ 2 = 8 ^ 2 := by rw [fin2_dist_sq_eq]; norm_num [A, B]
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hCA : dist C A = 3 := by
    have hsq : dist C A ^ 2 = 3 ^ 2 := by rw [fin2_dist_sq_eq]; norm_num [C, A]
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have htri1 : dist A B ≤ dist A P + dist P B := dist_triangle A P B
  have htri2 : dist C P ≤ dist C A + dist A P := dist_triangle C A P
  rw [dist_comm P B] at htri1
  linarith

/-- Concrete planar witness of a non-degenerate triangle and a strictly positive tripolar triple
`(1, 1, 1)` satisfied by a unique point in `ℝ²` (the circumcenter). -/
theorem exists_tripolarCoords_unique :
    ∃ (A B C : EuclideanSpace ℝ (Fin 2)) (rA rB rC : ℝ),
      AffineIndependent ℝ ![A, B, C] ∧ 0 < rA ∧ 0 < rB ∧ 0 < rC ∧
        ∃! P, HasTripolarCoords A B C P rA rB rC := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[8, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
  let P₀ : EuclideanSpace ℝ (Fin 2) := !₂[4, 3 / 2]
  refine ⟨A, B, C, 1, 1, 1, affineIndependent_tripolarWitness, by norm_num, by norm_num,
    by norm_num, P₀, ?_, ?_⟩
  · refine ⟨dist A P₀, ?_, (mul_one _).symm, ?_, ?_⟩
    · exact dist_pos.mpr (fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        norm_num [A, P₀] at h0)
    · have hsq : dist B P₀ ^ 2 = dist A P₀ ^ 2 := by
        rw [fin2_dist_sq_eq, fin2_dist_sq_eq]; norm_num [A, B, P₀]
      have hd : dist B P₀ = dist A P₀ := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
      linarith
    · have hsq : dist C P₀ ^ 2 = dist A P₀ ^ 2 := by
        rw [fin2_dist_sq_eq, fin2_dist_sq_eq]; norm_num [A, C, P₀]
      have hd : dist C P₀ = dist A P₀ := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
      linarith
  · rintro P ⟨s, hs, hA, hB, hC⟩
    have hAB : dist A P ^ 2 = dist B P ^ 2 := by rw [hA, hB]
    have hAC : dist A P ^ 2 = dist C P ^ 2 := by rw [hA, hC]
    rw [fin2_dist_sq_eq, fin2_dist_sq_eq] at hAB hAC
    simp only [A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq] at hAB hAC
    ext i; fin_cases i
    · change P 0 = 4; linarith
    · change P 1 = 3 / 2; linarith

/-- Concrete planar witness of a non-degenerate triangle and a strictly positive tripolar triple
`(4, 4, 5)` satisfied by exactly two distinct points in `ℝ²`. -/
theorem exists_tripolarCoords_two_distinct :
    ∃ (A B C : EuclideanSpace ℝ (Fin 2)) (rA rB rC : ℝ),
      AffineIndependent ℝ ![A, B, C] ∧ 0 < rA ∧ 0 < rB ∧ 0 < rC ∧
        ∃ P₁ P₂, P₁ ≠ P₂ ∧ {P | HasTripolarCoords A B C P rA rB rC} = {P₁, P₂} := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[8, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
  let P₁ : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let P₂ : EuclideanSpace ℝ (Fin 2) := !₂[4, -32 / 3]
  refine ⟨A, B, C, 4, 4, 5, affineIndependent_tripolarWitness, by norm_num, by norm_num,
    by norm_num, P₁, P₂, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [P₁, P₂] at h1
  · ext P
    simp only [Set.mem_ofPred_eq, hasTripolarCoords_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, hA, hB, hC⟩
      have hAB : dist A P ^ 2 = dist B P ^ 2 := by rw [hA, hB]
      have hAC : 25 * dist A P ^ 2 = 16 * dist C P ^ 2 := by rw [hA, hC]; ring
      rw [fin2_dist_sq_eq, fin2_dist_sq_eq] at hAB hAC
      simp only [A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq] at hAB hAC
      have hp0 : P 0 = 4 := by linarith
      rw [hp0] at hAC
      have hp1 : P 1 * (9 * P 1 + 96) = 0 := by linarith
      rcases mul_eq_zero.mp hp1 with hp1_0 | hp1_2
      · left; ext i; fin_cases i <;> simp [P₁, hp0, hp1_0]
      · right; ext i; fin_cases i <;> simp [P₂, hp0]; linarith
    · rintro (rfl | rfl)
      · refine ⟨1, by norm_num, ?_, ?_, ?_⟩
        · have hsq : dist A P₁ ^ 2 = (1 * 4) ^ 2 := by rw [fin2_dist_sq_eq]; norm_num [A, P₁]
          exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
        · have hsq : dist B P₁ ^ 2 = (1 * 4) ^ 2 := by rw [fin2_dist_sq_eq]; norm_num [B, P₁]
          exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
        · have hsq : dist C P₁ ^ 2 = (1 * 5) ^ 2 := by rw [fin2_dist_sq_eq]; norm_num [C, P₁]
          exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
      · refine ⟨Real.sqrt 73 / 3, by positivity, ?_, ?_, ?_⟩
        · have h3 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
          have hsq : dist A P₂ ^ 2 = (Real.sqrt 73 / 3 * 4) ^ 2 := by
            rw [fin2_dist_sq_eq]; simp only [A, P₂, Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith [h3]
          exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
        · have h3 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
          have hsq : dist B P₂ ^ 2 = (Real.sqrt 73 / 3 * 4) ^ 2 := by
            rw [fin2_dist_sq_eq]; simp only [B, P₂, Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith [h3]
          exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
        · have h3 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
          have hsq : dist C P₂ ^ 2 = (Real.sqrt 73 / 3 * 5) ^ 2 := by
            rw [fin2_dist_sq_eq]; simp only [C, P₂, Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith [h3]
          exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

end Coordinates

end Papers.arxiv_2512_02236
