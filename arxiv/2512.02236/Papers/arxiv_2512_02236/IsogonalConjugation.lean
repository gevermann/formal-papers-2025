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

public import Papers.arxiv_2512_02236.Coordinates

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Geometric Isogonal Conjugation on the Euclidean Plane

Formalization of geometric isogonal conjugation (`Definition 2` and the bijection, interior,
exterior, and trilinear inversion properties in Section 2) from
Maxim Arnold and Jaewoo Park, *Snell meets Fagnano. Path optimization through an imperfect mirror.*
(`arXiv:2512.02236`, `OBSOLETE.tex`).

## Main declarations

* `EuclideanGeometry.NotOnSidelines`,
  `EuclideanGeometry.notOnSidelines_iff_orthBaryCoord_ne_zero`,
  `EuclideanGeometry.not_mem_circumsphere_iff_orthBaryCoord`,
  `EuclideanGeometry.notOnSidelines_and_not_mem_circumsphere_of_mem_interior`: sideline and
  circumcircle exclusion characterizations.
* `EuclideanGeometry.IsogonalReflectedLines`,
  `EuclideanGeometry.planarCross_sub_mul_inner_isogonalConjugate_A`,
  `EuclideanGeometry.planarCross_sub_mul_inner_isogonalConjugate_B`,
  `EuclideanGeometry.planarCross_sub_mul_inner_isogonalConjugate_C`,
  `EuclideanGeometry.isogonalReflectedLines_isogonalConjugate`,
  `EuclideanGeometry.two_zsmul_oangle_isogonalConjugate`,
  `EuclideanGeometry.sin_angle_isogonalConjugate`,
  `EuclideanGeometry.existsUnique_isogonalConjugate`,
  `EuclideanGeometry.existsUnique_isogonalConjugate_unrestricted`: cross-dot reflection identities,
  double oriented angle reflection, sine equality, and unique intersection characterization away
  from the sidelines and circumcircle, plus the circumcircle parallel-ray counterexample
  `EuclideanGeometry.exists_notOnSidelines_mem_circumsphere_no_inter`.
* `EuclideanGeometry.isogonalConjugate_mem_interior`,
  `EuclideanGeometry.bijOn_isogonalConjugate_interior`,
  `EuclideanGeometry.angle_isogonalConjugate_of_mem_interior`,
  `EuclideanGeometry.bijOn_isogonalConjugate_compl_closedInterior`,
  `EuclideanGeometry.bijOn_isogonalConjugate`,
  `EuclideanGeometry.trilinearCoords_isogonalConjugate`,
  `EuclideanGeometry.trilinearCoords_isogonalConjugate_of_mem_interior`: interior/exterior
  bijectivity, exact unoriented interior angle reflection, global bijection off sidelines and
  circumcircle, and trilinear inversion
  $(l_a : l_b : l_c) \mapsto (l_a^{-1} : l_b^{-1} : l_c^{-1})$.

## Source correspondence

* `OBSOLETE.tex` (Section 2,
  Definition 2 and lines 388–393).

## Formalization Notes

* In `\label{sec:nomenclature}` (between Definition 2 and `\label{lm:isogonalFagnano}`), the text
  states that isogonal conjugation is a bijection on
  $\mathbb{R}^2 \setminus (AB \cup BC \cup CA)$. In $\mathbb{R}^2$, points on the circumcircle
  of $ABC$ off the sidelines produce parallel reflected rays with no affine intersection
  (`exists_notOnSidelines_mem_circumsphere_no_inter`); the bijection on $\mathbb{R}^2$ holds on
  $\mathbb{R}^2 \setminus (AB \cup BC \cup CA \cup \bigcirc ABC)$ (`bijOn_isogonalConjugate`).
-/

@[expose] public section

open scoped Affine EuclideanGeometry EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

/-! ### Private coordinate and cyclic-permutation helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]; simp

private lemma affineSpan_triangle_eq_top {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
  (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin])

private lemma triangle_vertices_ne {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : B ≠ A ∧ C ≠ A ∧ C ≠ B :=
  ⟨h.injective.ne (by decide : (1 : Fin 3) ≠ 0),
    h.injective.ne (by decide : (2 : Fin 3) ≠ 0),
    h.injective.ne (by decide : (2 : Fin 3) ≠ 1)⟩

private def rotCycleEquiv : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma affineIndependent_rotCycle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : AffineIndependent ℝ ![B, C, A] := by
  have h1 : AffineIndependent ℝ (![A, B, C] ∘ rotCycleEquiv) :=
    (affineIndependent_equiv rotCycleEquiv).mpr h
  convert h1 using 1
  ext i; fin_cases i <;> rfl

private lemma orthBaryCoord_rotCycle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    orthBaryCoord (affineIndependent_rotCycle h) 0 P = orthBaryCoord h 1 P ∧
      orthBaryCoord (affineIndependent_rotCycle h) 1 P = orthBaryCoord h 2 P ∧
      orthBaryCoord (affineIndependent_rotCycle h) 2 P = orthBaryCoord h 0 P := by
  have hP : baryPoint A B C (orthBaryCoord h 0 P) (orthBaryCoord h 1 P) (orthBaryCoord h 2 P) =
      P := by
    rw [baryPoint_orthBaryCoord h P,
      triangleOrthProj_of_mem_affineSpan A B C
        ((affineSpan_triangle_eq_top h) ▸ AffineSubspace.mem_top ℝ _ P)]
  have hsum : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P = 1 := by
    simpa [Fin.sum_univ_three] using sum_orthBaryCoord h P
  have hsum_ne : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P ≠ 0 := by
    rw [hsum]; exact one_ne_zero
  have hsum' : orthBaryCoord h 1 P + orthBaryCoord h 2 P + orthBaryCoord h 0 P ≠ 0 := by
    rw [show orthBaryCoord h 1 P + orthBaryCoord h 2 P + orthBaryCoord h 0 P = 1 by linarith]
    exact one_ne_zero
  have hP' : baryPoint B C A (orthBaryCoord h 1 P) (orthBaryCoord h 2 P) (orthBaryCoord h 0 P) =
      P := by
    conv_rhs => rw [← hP]
    rw [baryPoint_eq_linear_combination A B C hsum_ne,
      baryPoint_eq_linear_combination B C A hsum', hsum,
      show orthBaryCoord h 1 P + orthBaryCoord h 2 P + orthBaryCoord h 0 P = 1 by linarith]
    module
  have h0 := orthBaryCoord_baryPoint (affineIndependent_rotCycle h) hsum' 0
  have h1 := orthBaryCoord_baryPoint (affineIndependent_rotCycle h) hsum' 1
  have h2 := orthBaryCoord_baryPoint (affineIndependent_rotCycle h) hsum' 2
  rw [hP'] at h0 h1 h2
  have hsum1 : orthBaryCoord h 1 P + orthBaryCoord h 2 P + orthBaryCoord h 0 P = 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, baryWeights_zero, hsum1, inv_one, one_mul]
  · rw [h1, baryWeights_one, hsum1, inv_one, one_mul]
  · rw [h2, baryWeights_two, hsum1, inv_one, one_mul]

private lemma isogonalConjugate_rotCycle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    isogonalConjugate (affineIndependent_rotCycle h) P = isogonalConjugate h P := by
  obtain ⟨h0, h1, h2⟩ := orthBaryCoord_rotCycle h P
  rw [isogonalConjugate_def, isogonalConjugate_def,
    paramIsogonalPoint_def, paramIsogonalPoint_def, h0, h1, h2]
  set x := orthBaryCoord h 0 P
  set y := orthBaryCoord h 1 P
  set z := orthBaryCoord h 2 P
  set a2 := ‖B -ᵥ C‖ ^ 2
  set b2 := ‖C -ᵥ A‖ ^ 2
  set c2 := ‖A -ᵥ B‖ ^ 2
  change baryPoint B C A (‖C -ᵥ A‖ ^ 2 * z * x) (‖A -ᵥ B‖ ^ 2 * y * x) (‖B -ᵥ C‖ ^ 2 * y * z) =
    baryPoint A B C (a2 * y * z) (b2 * x * z) (c2 * x * y)
  have hb2' : ‖C -ᵥ A‖ ^ 2 = b2 := rfl
  have hc2' : ‖A -ᵥ B‖ ^ 2 = c2 := rfl
  have ha2' : ‖B -ᵥ C‖ ^ 2 = a2 := rfl
  rw [hb2', hc2', ha2']
  by_cases hsum : a2 * y * z + b2 * x * z + c2 * x * y = 0
  · have hsum' : b2 * z * x + c2 * y * x + a2 * y * z = 0 := by linarith
    have hw1 : baryWeights (b2 * z * x) (c2 * y * x) (a2 * y * z) = 0 := by
      ext i; fin_cases i
      · simp [baryWeights_zero, hsum']
      · simp [baryWeights_one, hsum']
      · simp [baryWeights_two, hsum']
    have hw2 : baryWeights (a2 * y * z) (b2 * x * z) (c2 * x * y) = 0 := by
      ext i; fin_cases i
      · simp [baryWeights_zero, hsum]
      · simp [baryWeights_one, hsum]
      · simp [baryWeights_two, hsum]
    rw [baryPoint_def, baryPoint_def, hw1, hw2,
      Finset.affineCombination_apply, Finset.affineCombination_apply]
    simp [Finset.weightedVSubOfPoint_apply]
  · have hsum' : b2 * z * x + c2 * y * x + a2 * y * z ≠ 0 := by
      intro hz; exact hsum (by linarith)
    rw [baryPoint_eq_linear_combination B C A hsum', baryPoint_eq_linear_combination A B C hsum]
    have heq : b2 * z * x + c2 * y * x + a2 * y * z = a2 * y * z + b2 * x * z + c2 * x * y := by
      ring
    rw [heq]
    module

private lemma planarCross_rotCycle (u v w : EuclideanSpace ℝ (Fin 2)) :
    planarCross (v - u) (w - u) = planarCross (w - v) (u - v) := by
  simp only [planarCross_def, PiLp.sub_apply]; ring

/-! ### Section 2: Geometric Isogonal Conjugation -/

section IsogonalConjugation

/-- Predicate stating that `P : EuclideanSpace ℝ (Fin 2)` lies off all three extended sidelines
`BC`, `CA`, `AB` of the triangle `(A, B, C)`. -/
def NotOnSidelines (A B C P : EuclideanSpace ℝ (Fin 2)) : Prop :=
  P ∉ line[ℝ, B, C] ∧ P ∉ line[ℝ, C, A] ∧ P ∉ line[ℝ, A, B]

/-- Definitional unfolding of `EuclideanGeometry.NotOnSidelines`. -/
theorem notOnSidelines_def (A B C P : EuclideanSpace ℝ (Fin 2)) :
    NotOnSidelines A B C P = (P ∉ line[ℝ, B, C] ∧ P ∉ line[ℝ, C, A] ∧ P ∉ line[ℝ, A, B]) :=
  rfl

/-- Equivalence characterization of `EuclideanGeometry.NotOnSidelines`. -/
@[simp, grind =]
theorem notOnSidelines_iff (A B C P : EuclideanSpace ℝ (Fin 2)) :
    NotOnSidelines A B C P ↔ P ∉ line[ℝ, B, C] ∧ P ∉ line[ℝ, C, A] ∧ P ∉ line[ℝ, A, B] :=
  Iff.rfl

private lemma mem_line_pair_iff_orthBaryCoord_eq_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    (P ∈ line[ℝ, B, C] ↔ orthBaryCoord h 0 P = 0) ∧
      (P ∈ line[ℝ, C, A] ↔ orthBaryCoord h 1 P = 0) ∧
      (P ∈ line[ℝ, A, B] ↔ orthBaryCoord h 2 P = 0) := by
  have ⟨hBA, hCA, hCB⟩ := triangle_vertices_ne h
  have hP := baryPoint_orthBaryCoord_eq h P
  have hsum : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P ≠ 0 := by
    have hs := sum_orthBaryCoord h P; rw [Fin.sum_univ_three] at hs
    rw [hs]; exact one_ne_zero
  have hBC_line : line[ℝ, B, C] = baryLine h 1 0 0 := by
    have h0 := baryLine_baryCross_eq_line h (x₁ := 0) (y₁ := 1) (z₁ := 0)
      (x₂ := 0) (y₂ := 0) (z₂ := 1) (by norm_num) (by norm_num)
      (by simpa [baryPoint_zero_one_zero, baryPoint_zero_zero_one] using hCB.symm)
    simpa [baryPoint_zero_one_zero, baryPoint_zero_zero_one, baryCross_fst, baryCross_snd_fst,
      baryCross_snd_snd] using h0.symm
  have hCA_line : line[ℝ, C, A] = baryLine h 0 1 0 := by
    have h0 := baryLine_baryCross_eq_line h (x₁ := 0) (y₁ := 0) (z₁ := 1)
      (x₂ := 1) (y₂ := 0) (z₂ := 0) (by norm_num) (by norm_num)
      (by simpa [baryPoint_zero_zero_one, baryPoint_one_zero_zero] using hCA)
    simpa [baryPoint_zero_zero_one, baryPoint_one_zero_zero, baryCross_fst, baryCross_snd_fst,
      baryCross_snd_snd] using h0.symm
  have hAB_line : line[ℝ, A, B] = baryLine h 0 0 1 := by
    have h0 := baryLine_baryCross_eq_line h (x₁ := 1) (y₁ := 0) (z₁ := 0)
      (x₂ := 0) (y₂ := 1) (z₂ := 0) (by norm_num) (by norm_num)
      (by simpa [baryPoint_one_zero_zero, baryPoint_zero_one_zero] using hBA.symm)
    simpa [baryPoint_one_zero_zero, baryPoint_zero_one_zero, baryCross_fst, baryCross_snd_fst,
      baryCross_snd_snd] using h0.symm
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hBC_line, ← hP, baryPoint_mem_baryLine_iff h hsum]
    simp
  · conv_lhs => rw [hCA_line, ← hP, baryPoint_mem_baryLine_iff h hsum]
    simp
  · conv_lhs => rw [hAB_line, ← hP, baryPoint_mem_baryLine_iff h hsum]
    simp

/-- A point `P` lies off the sidelines `(BC, CA, AB)` if and only if all three of its normalized
barycentric coordinates are nonzero. -/
theorem notOnSidelines_iff_orthBaryCoord_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (P : EuclideanSpace ℝ (Fin 2)) :
    NotOnSidelines A B C P ↔
      orthBaryCoord h 0 P ≠ 0 ∧ orthBaryCoord h 1 P ≠ 0 ∧ orthBaryCoord h 2 P ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := mem_line_pair_iff_orthBaryCoord_eq_zero h P
  simp only [notOnSidelines_iff, h0, h1, h2]

/-- Any point off all three sidelines of `(A, B, C)` is distinct from the three vertices. -/
theorem ne_vertices_of_notOnSidelines {A B C P : EuclideanSpace ℝ (Fin 2)}
    (hP : NotOnSidelines A B C P) : P ≠ A ∧ P ≠ B ∧ P ≠ C := by
  rcases hP with ⟨hBC, hCA, hAB⟩
  refine ⟨fun h ↦ hAB (h ▸ left_mem_affineSpan_pair ℝ A B),
    fun h ↦ hBC (h ▸ left_mem_affineSpan_pair ℝ B C),
    fun h ↦ hCA (h ▸ left_mem_affineSpan_pair ℝ C A)⟩

/-- Any point off all three sidelines is non-collinear with every pair of distinct vertices. -/
theorem not_collinear_of_notOnSidelines {A B C P : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (hP : NotOnSidelines A B C P) :
    ¬ Collinear ℝ ({P, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Collinear ℝ ({P, C, A} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Collinear ℝ ({P, A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have ⟨hBA, hCA, hCB⟩ := triangle_vertices_ne h
  rcases hP with ⟨hBC, hCAm, hAB⟩
  refine ⟨fun hc ↦ hBC ?_, fun hc ↦ hCAm ?_, fun hc ↦ hAB ?_⟩
  · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCB.symm
  · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCA
  · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBA.symm

/-- Non-membership of `P` in `T.circumsphere` characterized by nonvanishing of
$a^2 y z + b^2 x z + c^2 x y$ in normalized barycentric coordinates `(x, y, z)`. -/
theorem not_mem_circumsphere_iff_orthBaryCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P : EuclideanSpace ℝ (Fin 2)) :
    P ∉ T.circumsphere ↔
      dist (T.points 1) (T.points 2) ^ 2 * orthBaryCoord (triangle_affineIndependent T) 1 P *
          orthBaryCoord (triangle_affineIndependent T) 2 P +
        dist (T.points 2) (T.points 0) ^ 2 * orthBaryCoord (triangle_affineIndependent T) 0 P *
          orthBaryCoord (triangle_affineIndependent T) 2 P +
        dist (T.points 0) (T.points 1) ^ 2 * orthBaryCoord (triangle_affineIndependent T) 0 P *
          orthBaryCoord (triangle_affineIndependent T) 1 P ≠ 0 := by
  have h := triangle_affineIndependent T
  have hP := baryPoint_orthBaryCoord_eq h P
  have hsum : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P ≠ 0 := by
    have hs := sum_orthBaryCoord h P; rw [Fin.sum_univ_three] at hs
    rw [hs]; exact one_ne_zero
  rw [not_iff_not, ← baryPoint_mem_circumsphere_iff T hsum, hP]

/-- Every point in the open interior `T.interior` lies off all sidelines and off
`T.circumsphere`. -/
theorem notOnSidelines_and_not_mem_circumsphere_of_mem_interior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ T.interior) :
    NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P ∧ P ∉ T.circumsphere := by
  have h := triangle_affineIndependent T
  obtain ⟨hx, hy, hz⟩ := (mem_interior_iff_orthBaryCoord_pos T P).mp hP
  refine ⟨(notOnSidelines_iff_orthBaryCoord_ne_zero h P).mpr ⟨hx.ne', hy.ne', hz.ne'⟩, ?_⟩
  rw [not_mem_circumsphere_iff_orthBaryCoord T P]
  have ha := dist_sq_BC_pos h
  have hb := dist_sq_CA_pos h
  have hc := dist_sq_AB_pos h
  have hpos : 0 < dist (T.points 1) (T.points 2) ^ 2 * orthBaryCoord h 1 P *
      orthBaryCoord h 2 P +
      dist (T.points 2) (T.points 0) ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 2 P +
      dist (T.points 0) (T.points 1) ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 1 P := by
    positivity
  exact hpos.ne'

private lemma orthBaryCoord_isogonalConjugate_triple
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hcirc : P ∉ T.circumsphere) :
    let h := triangle_affineIndependent T
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let x := orthBaryCoord h 0 P
    let y := orthBaryCoord h 1 P
    let z := orthBaryCoord h 2 P
    let D := dist B C ^ 2 * y * z + dist C A ^ 2 * x * z + dist A B ^ 2 * x * y
    D ≠ 0 ∧
      orthBaryCoord h 0 (isogonalConjugate h P) = dist B C ^ 2 * y * z / D ∧
      orthBaryCoord h 1 (isogonalConjugate h P) = dist C A ^ 2 * x * z / D ∧
      orthBaryCoord h 2 (isogonalConjugate h P) = dist A B ^ 2 * x * y / D := by
  have h := triangle_affineIndependent T
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set x := orthBaryCoord h 0 P
  set y := orthBaryCoord h 1 P
  set z := orthBaryCoord h 2 P
  set D := dist B C ^ 2 * y * z + dist C A ^ 2 * x * z + dist A B ^ 2 * x * y
  have hD : D ≠ 0 := (not_mem_circumsphere_iff_orthBaryCoord T P).mp hcirc
  have hconj : isogonalConjugate h P =
      baryPoint A B C (dist B C ^ 2 * y * z) (dist C A ^ 2 * x * z) (dist A B ^ 2 * x * y) := by
    rw [isogonalConjugate_def, paramIsogonalPoint_def]
    simp only [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]
    rfl
  have hw0 := orthBaryCoord_baryPoint h hD 0
  have hw1 := orthBaryCoord_baryPoint h hD 1
  have hw2 := orthBaryCoord_baryPoint h hD 2
  rw [← hconj] at hw0 hw1 hw2
  simp only [baryWeights_zero, baryWeights_one, baryWeights_two] at hw0 hw1 hw2
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [hw0, div_eq_inv_mul]
  · rw [hw1, div_eq_inv_mul]
  · rw [hw2, div_eq_inv_mul]

/-- If `P` lies off all sidelines and off `T.circumsphere`, then `isogonalConjugate h P` also lies
off all sidelines. -/
theorem notOnSidelines_isogonalConjugate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere) :
    NotOnSidelines (T.points 0) (T.points 1) (T.points 2)
      (isogonalConjugate (triangle_affineIndependent T) P) := by
  have h := triangle_affineIndependent T
  obtain ⟨hx, hy, hz⟩ := (notOnSidelines_iff_orthBaryCoord_ne_zero h P).mp hside
  obtain ⟨hD, h0, h1, h2⟩ := orthBaryCoord_isogonalConjugate_triple T hcirc
  have ha : dist (T.points 1) (T.points 2) ^ 2 ≠ 0 := (dist_sq_BC_pos h).ne'
  have hb : dist (T.points 2) (T.points 0) ^ 2 ≠ 0 := (dist_sq_CA_pos h).ne'
  have hc : dist (T.points 0) (T.points 1) ^ 2 ≠ 0 := (dist_sq_AB_pos h).ne'
  rw [notOnSidelines_iff_orthBaryCoord_ne_zero h, h0, h1, h2]
  exact ⟨div_ne_zero (mul_ne_zero (mul_ne_zero ha hy) hz) hD,
    div_ne_zero (mul_ne_zero (mul_ne_zero hb hx) hz) hD,
    div_ne_zero (mul_ne_zero (mul_ne_zero hc hx) hy) hD⟩

/-- If `P` lies off all sidelines and off `T.circumsphere`, then `isogonalConjugate h P` also lies
off `T.circumsphere`. -/
theorem not_mem_circumsphere_isogonalConjugate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere) :
    isogonalConjugate (triangle_affineIndependent T) P ∉ T.circumsphere := by
  have h := triangle_affineIndependent T
  obtain ⟨hx, hy, hz⟩ := (notOnSidelines_iff_orthBaryCoord_ne_zero h P).mp hside
  obtain ⟨hD, h0, h1, h2⟩ := orthBaryCoord_isogonalConjugate_triple T hcirc
  have hsum : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P = 1 := by
    simpa [Fin.sum_univ_three] using sum_orthBaryCoord h P
  have ha : dist (T.points 1) (T.points 2) ^ 2 ≠ 0 := (dist_sq_BC_pos h).ne'
  have hb : dist (T.points 2) (T.points 0) ^ 2 ≠ 0 := (dist_sq_CA_pos h).ne'
  have hc : dist (T.points 0) (T.points 1) ^ 2 ≠ 0 := (dist_sq_AB_pos h).ne'
  rw [not_mem_circumsphere_iff_orthBaryCoord T, h0, h1, h2]
  set a2 := dist (T.points 1) (T.points 2) ^ 2
  set b2 := dist (T.points 2) (T.points 0) ^ 2
  set c2 := dist (T.points 0) (T.points 1) ^ 2
  set x := orthBaryCoord h 0 P
  set y := orthBaryCoord h 1 P
  set z := orthBaryCoord h 2 P
  set D := a2 * y * z + b2 * x * z + c2 * x * y
  have hid : a2 * (b2 * x * z / D) * (c2 * x * y / D) +
      b2 * (a2 * y * z / D) * (c2 * x * y / D) +
      c2 * (a2 * y * z / D) * (b2 * x * z / D) =
      (a2 * b2 * c2 * x * y * z) * (x + y + z) / D ^ 2 := by
    field_simp [hD]
  rw [hid, hsum, mul_one]
  have hnum : a2 * b2 * c2 * x * y * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hx) hy) hz
  exact div_ne_zero hnum (pow_ne_zero 2 hD)

/-- Involutivity of `isogonalConjugate` off the sidelines and circumsphere of `T`. -/
theorem isogonalConjugate_isogonalConjugate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere) :
    isogonalConjugate (triangle_affineIndependent T)
      (isogonalConjugate (triangle_affineIndependent T) P) = P := by
  have h := triangle_affineIndependent T
  obtain ⟨hx, hy, hz⟩ := (notOnSidelines_iff_orthBaryCoord_ne_zero h P).mp hside
  have hD := (not_mem_circumsphere_iff_orthBaryCoord T P).mp hcirc
  have hsum : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P ≠ 0 := by
    have hs := sum_orthBaryCoord h P; rw [Fin.sum_univ_three] at hs
    rw [hs]; exact one_ne_zero
  have hD' : ‖T.points 1 -ᵥ T.points 2‖ ^ 2 * orthBaryCoord h 1 P * orthBaryCoord h 2 P +
      ‖T.points 2 -ᵥ T.points 0‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 2 P +
      ‖T.points 0 -ᵥ T.points 1‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 1 P ≠ 0 := by
    simpa only [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))] using hD
  have hinv := isogonalConjugate_involutive h hx hy hz hsum hD'
  rwa [baryPoint_orthBaryCoord_eq h P] at hinv

/-- Algebraic characterization that `Q` lies on the lines obtained by reflecting `AP, BP, CP` across
the angle bisectors of `(A, B, C)` at vertices `A, B, C` respectively. -/
def IsogonalReflectedLines (A B C P Q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  planarCross (B - A) (Q - A) * ⟪P - A, C - A⟫ =
      ⟪B - A, Q - A⟫ * planarCross (P - A) (C - A) ∧
    planarCross (C - B) (Q - B) * ⟪P - B, A - B⟫ =
      ⟪C - B, Q - B⟫ * planarCross (P - B) (A - B) ∧
    planarCross (A - C) (Q - C) * ⟪P - C, B - C⟫ =
      ⟪A - C, Q - C⟫ * planarCross (P - C) (B - C)

/-- Definitional unfolding of `EuclideanGeometry.IsogonalReflectedLines`. -/
theorem isogonalReflectedLines_def (A B C P Q : EuclideanSpace ℝ (Fin 2)) :
    IsogonalReflectedLines A B C P Q =
      (planarCross (B - A) (Q - A) * ⟪P - A, C - A⟫ =
          ⟪B - A, Q - A⟫ * planarCross (P - A) (C - A) ∧
        planarCross (C - B) (Q - B) * ⟪P - B, A - B⟫ =
          ⟪C - B, Q - B⟫ * planarCross (P - B) (A - B) ∧
        planarCross (A - C) (Q - C) * ⟪P - C, B - C⟫ =
          ⟪A - C, Q - C⟫ * planarCross (P - C) (B - C)) :=
  rfl

/-- Evaluation equivalence for `EuclideanGeometry.IsogonalReflectedLines`. -/
@[simp, grind =]
theorem isogonalReflectedLines_iff (A B C P Q : EuclideanSpace ℝ (Fin 2)) :
    IsogonalReflectedLines A B C P Q ↔
      planarCross (B - A) (Q - A) * ⟪P - A, C - A⟫ =
          ⟪B - A, Q - A⟫ * planarCross (P - A) (C - A) ∧
        planarCross (C - B) (Q - B) * ⟪P - B, A - B⟫ =
          ⟪C - B, Q - B⟫ * planarCross (P - B) (A - B) ∧
        planarCross (A - C) (Q - C) * ⟪P - C, B - C⟫ =
          ⟪A - C, Q - C⟫ * planarCross (P - C) (B - C) :=
  Iff.rfl

private lemma planarCross_sub_mul_inner_isogonalConjugate_aux
    {A B C : EuclideanSpace ℝ (Fin 2)} (h : AffineIndependent ℝ ![A, B, C])
    {P : EuclideanSpace ℝ (Fin 2)}
    (hcirc : ‖B -ᵥ C‖ ^ 2 * orthBaryCoord h 1 P * orthBaryCoord h 2 P +
      ‖C -ᵥ A‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 2 P +
      ‖A -ᵥ B‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 1 P ≠ 0) :
    planarCross (B - A) (isogonalConjugate h P - A) * ⟪P - A, C - A⟫ =
      ⟪B - A, isogonalConjugate h P - A⟫ * planarCross (P - A) (C - A) := by
  set x := orthBaryCoord h 0 P
  set y := orthBaryCoord h 1 P
  set z := orthBaryCoord h 2 P
  set u := B - A
  set v := C - A
  have hsumP : x + y + z = 1 := by
    simpa [Fin.sum_univ_three] using sum_orthBaryCoord h P
  have hsumP_ne : x + y + z ≠ 0 := by rw [hsumP]; exact one_ne_zero
  have hP_sub : P - A = y • u + z • v := by
    have hb := baryPoint_orthBaryCoord_eq h P
    have hv := baryPoint_vsub_right A B C A hsumP_ne
    rw [hb, hsumP, inv_one, one_mul, one_mul, one_mul, vsub_self, smul_zero, zero_add] at hv
    exact hv
  have hconj : isogonalConjugate h P =
      baryPoint A B C (‖B -ᵥ C‖ ^ 2 * y * z) (‖C -ᵥ A‖ ^ 2 * x * z) (‖A -ᵥ B‖ ^ 2 * x * y) := by
    rw [isogonalConjugate_def, paramIsogonalPoint_def]
  set D := ‖B -ᵥ C‖ ^ 2 * y * z + ‖C -ᵥ A‖ ^ 2 * x * z + ‖A -ᵥ B‖ ^ 2 * x * y
  have hQ_sub : isogonalConjugate h P - A =
      (D⁻¹ * (‖C -ᵥ A‖ ^ 2 * x * z)) • u + (D⁻¹ * (‖A -ᵥ B‖ ^ 2 * x * y)) • v := by
    have hv := baryPoint_vsub_right A B C A hcirc
    rw [← hconj] at hv
    simpa [vsub_eq_sub, u, v, D] using hv
  have hnorm_v : ‖C -ᵥ A‖ ^ 2 = ‖v‖ ^ 2 := by rw [vsub_eq_sub]
  have hnorm_u : ‖A -ᵥ B‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [vsub_eq_sub, ← neg_sub B A, norm_neg]
  rw [hQ_sub, hP_sub, hnorm_v, hnorm_u,
    planarCross_add_right, planarCross_smul_right, planarCross_smul_right, planarCross_self,
    mul_zero, zero_add,
    planarCross_add_left, planarCross_smul_left, planarCross_smul_left, planarCross_self,
    mul_zero, add_zero,
    inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Cross-dot algebraic reflection identity at vertex `A` for `isogonalConjugate`:
`planarCross (B - A) (P* - A) * ⟪P - A, C - A⟫ = ⟪B - A, P* - A⟫ * planarCross (P - A) (C - A)`. -/
theorem planarCross_sub_mul_inner_isogonalConjugate_A
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hcirc : P ∉ T.circumsphere) :
    planarCross (T.points 1 - T.points 0)
        (isogonalConjugate (triangle_affineIndependent T) P - T.points 0) *
        ⟪P - T.points 0, T.points 2 - T.points 0⟫ =
      ⟪T.points 1 - T.points 0,
          isogonalConjugate (triangle_affineIndependent T) P - T.points 0⟫ *
        planarCross (P - T.points 0) (T.points 2 - T.points 0) := by
  have h := triangle_affineIndependent T
  have hD := (not_mem_circumsphere_iff_orthBaryCoord T P).mp hcirc
  have hD' : ‖T.points 1 -ᵥ T.points 2‖ ^ 2 * orthBaryCoord h 1 P * orthBaryCoord h 2 P +
      ‖T.points 2 -ᵥ T.points 0‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 2 P +
      ‖T.points 0 -ᵥ T.points 1‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 1 P ≠ 0 := by
    simpa only [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))] using hD
  exact planarCross_sub_mul_inner_isogonalConjugate_aux h hD'

/-- Cross-dot algebraic reflection identity at vertex `B` for `isogonalConjugate`:
`planarCross (C - B) (P* - B) * ⟪P - B, A - B⟫ = ⟪C - B, P* - B⟫ * planarCross (P - B) (A - B)`. -/
theorem planarCross_sub_mul_inner_isogonalConjugate_B
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hcirc : P ∉ T.circumsphere) :
    planarCross (T.points 2 - T.points 1)
        (isogonalConjugate (triangle_affineIndependent T) P - T.points 1) *
        ⟪P - T.points 1, T.points 0 - T.points 1⟫ =
      ⟪T.points 2 - T.points 1,
          isogonalConjugate (triangle_affineIndependent T) P - T.points 1⟫ *
        planarCross (P - T.points 1) (T.points 0 - T.points 1) := by
  have h := triangle_affineIndependent T
  have hD := (not_mem_circumsphere_iff_orthBaryCoord T P).mp hcirc
  obtain ⟨h0, h1, h2⟩ := orthBaryCoord_rotCycle h P
  have hD' : ‖T.points 2 -ᵥ T.points 0‖ ^ 2 *
        orthBaryCoord (affineIndependent_rotCycle h) 1 P *
        orthBaryCoord (affineIndependent_rotCycle h) 2 P +
      ‖T.points 0 -ᵥ T.points 1‖ ^ 2 *
        orthBaryCoord (affineIndependent_rotCycle h) 0 P *
        orthBaryCoord (affineIndependent_rotCycle h) 2 P +
      ‖T.points 1 -ᵥ T.points 2‖ ^ 2 *
        orthBaryCoord (affineIndependent_rotCycle h) 0 P *
        orthBaryCoord (affineIndependent_rotCycle h) 1 P ≠ 0 := by
    rw [h0, h1, h2]
    have hD1 : ‖T.points 1 -ᵥ T.points 2‖ ^ 2 * orthBaryCoord h 1 P * orthBaryCoord h 2 P +
        ‖T.points 2 -ᵥ T.points 0‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 2 P +
        ‖T.points 0 -ᵥ T.points 1‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 1 P ≠ 0 := by
      simpa only [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))] using hD
    intro hz; apply hD1; linarith
  have hid := planarCross_sub_mul_inner_isogonalConjugate_aux (affineIndependent_rotCycle h) hD'
  rwa [isogonalConjugate_rotCycle h P] at hid

/-- Cross-dot algebraic reflection identity at vertex `C` for `isogonalConjugate`:
`planarCross (A - C) (P* - C) * ⟪P - C, B - C⟫ = ⟪A - C, P* - C⟫ * planarCross (P - C) (B - C)`. -/
theorem planarCross_sub_mul_inner_isogonalConjugate_C
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hcirc : P ∉ T.circumsphere) :
    planarCross (T.points 0 - T.points 2)
        (isogonalConjugate (triangle_affineIndependent T) P - T.points 2) *
        ⟪P - T.points 2, T.points 1 - T.points 2⟫ =
      ⟪T.points 0 - T.points 2,
          isogonalConjugate (triangle_affineIndependent T) P - T.points 2⟫ *
        planarCross (P - T.points 2) (T.points 1 - T.points 2) := by
  have h := triangle_affineIndependent T
  have hD := (not_mem_circumsphere_iff_orthBaryCoord T P).mp hcirc
  have h' := affineIndependent_rotCycle h
  obtain ⟨h0, h1, h2⟩ := orthBaryCoord_rotCycle h P
  obtain ⟨h0', h1', h2'⟩ := orthBaryCoord_rotCycle h' P
  have hD' : ‖T.points 0 -ᵥ T.points 1‖ ^ 2 *
        orthBaryCoord (affineIndependent_rotCycle h') 1 P *
        orthBaryCoord (affineIndependent_rotCycle h') 2 P +
      ‖T.points 1 -ᵥ T.points 2‖ ^ 2 *
        orthBaryCoord (affineIndependent_rotCycle h') 0 P *
        orthBaryCoord (affineIndependent_rotCycle h') 2 P +
      ‖T.points 2 -ᵥ T.points 0‖ ^ 2 *
        orthBaryCoord (affineIndependent_rotCycle h') 0 P *
        orthBaryCoord (affineIndependent_rotCycle h') 1 P ≠ 0 := by
    rw [h0', h1', h2', h0, h1, h2]
    have hD1 : ‖T.points 1 -ᵥ T.points 2‖ ^ 2 * orthBaryCoord h 1 P * orthBaryCoord h 2 P +
        ‖T.points 2 -ᵥ T.points 0‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 2 P +
        ‖T.points 0 -ᵥ T.points 1‖ ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 1 P ≠ 0 := by
      simpa only [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))] using hD
    intro hz; apply hD1; linarith
  have hid := planarCross_sub_mul_inner_isogonalConjugate_aux (affineIndependent_rotCycle h') hD'
  rwa [isogonalConjugate_rotCycle h' P, isogonalConjugate_rotCycle h P] at hid

/-- Every point `P ∉ T.circumsphere` has `isogonalConjugate (triangle_affineIndependent T) P`
satisfying `IsogonalReflectedLines`. -/
theorem isogonalReflectedLines_isogonalConjugate
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hcirc : P ∉ T.circumsphere) :
    IsogonalReflectedLines (T.points 0) (T.points 1) (T.points 2) P
      (isogonalConjugate (triangle_affineIndependent T) P) :=
  ⟨planarCross_sub_mul_inner_isogonalConjugate_A T hcirc,
    planarCross_sub_mul_inner_isogonalConjugate_B T hcirc,
    planarCross_sub_mul_inner_isogonalConjugate_C T hcirc⟩

private lemma two_zsmul_oangle_eq_iff_planarCross_mul_inner_eq
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    {u w z v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0) :
    (2 : ℤ) • o.oangle u w = (2 : ℤ) • o.oangle z v ↔
      planarCross u w * ⟪z, v⟫ = ⟪u, w⟫ * planarCross z v := by
  have hor := o.eq_or_eq_neg stdPlanarOrientation
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hstd : (2 : ℤ) • stdPlanarOrientation.oangle u w =
      (2 : ℤ) • stdPlanarOrientation.oangle z v ↔
      planarCross u w * ⟪z, v⟫ = ⟪u, w⟫ * planarCross z v := by
    have h1 : stdPlanarOrientation.kahler u w =
        (⟪u, w⟫ : ℂ) + (planarCross u w : ℂ) * Complex.I := by
      rw [Orientation.kahler_apply_apply, stdPlanarOrientation_areaForm, Complex.real_smul]
    have h2 : stdPlanarOrientation.kahler z v =
        (⟪z, v⟫ : ℂ) + (planarCross z v : ℂ) * Complex.I := by
      rw [Orientation.kahler_apply_apply, stdPlanarOrientation_areaForm, Complex.real_smul]
    have hk1 : stdPlanarOrientation.kahler u w ≠ 0 := stdPlanarOrientation.kahler_ne_zero hu hw
    have hk2 : stdPlanarOrientation.kahler z v ≠ 0 := stdPlanarOrientation.kahler_ne_zero hz hv
    have him : (stdPlanarOrientation.kahler u w *
          starRingEnd ℂ (stdPlanarOrientation.kahler z v)).im =
        planarCross u w * ⟪z, v⟫ - ⟪u, w⟫ * planarCross z v := by
      rw [h1, h2]
      simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I, mul_neg,
        Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hmul_ne :
        stdPlanarOrientation.kahler u w * starRingEnd ℂ (stdPlanarOrientation.kahler z v) ≠ 0 :=
      mul_ne_zero hk1 (star_ne_zero.mpr hk2)
    have harg : (Complex.arg
        (stdPlanarOrientation.kahler u w * starRingEnd ℂ (stdPlanarOrientation.kahler z v)) :
          Real.Angle) =
        stdPlanarOrientation.oangle u w - stdPlanarOrientation.oangle z v := by
      have hc : (starRingEnd ℂ (stdPlanarOrientation.kahler z v)).arg =
          (-((stdPlanarOrientation.kahler z v).arg : ℝ) : Real.Angle) :=
        Complex.arg_conj_coe_angle _
      have hmul_arg : (Complex.arg (stdPlanarOrientation.kahler u w *
            starRingEnd ℂ (stdPlanarOrientation.kahler z v)) : Real.Angle) =
          (Complex.arg (stdPlanarOrientation.kahler u w) : Real.Angle) +
            (Complex.arg (starRingEnd ℂ (stdPlanarOrientation.kahler z v)) : Real.Angle) :=
        Complex.arg_mul_coe_angle hk1 (star_ne_zero.mpr hk2)
      rw [hmul_arg, hc]
      rw [Orientation.oangle, Orientation.oangle, sub_eq_add_neg]
    constructor
    · intro h2z
      have hd : stdPlanarOrientation.oangle u w - stdPlanarOrientation.oangle z v = 0 ∨
          stdPlanarOrientation.oangle u w - stdPlanarOrientation.oangle z v = π := by
        have h' : (2 : ℤ) • (stdPlanarOrientation.oangle u w -
            stdPlanarOrientation.oangle z v) = 0 := by
          rw [smul_sub, h2z, sub_self]
        exact Real.Angle.two_zsmul_eq_zero_iff.mp h'
      rw [← harg] at hd
      have harg_im : (stdPlanarOrientation.kahler u w *
          starRingEnd ℂ (stdPlanarOrientation.kahler z v)).im = 0 := by
        rcases hd with h0 | hpi
        · have hre : Complex.arg (stdPlanarOrientation.kahler u w *
              starRingEnd ℂ (stdPlanarOrientation.kahler z v)) = 0 := by
            rw [← Real.Angle.toReal_coe_eq_self_iff.mpr
                ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩,
              h0, Real.Angle.toReal_zero]
          exact (Complex.arg_eq_zero_iff.mp hre).2
        · have hre : Complex.arg (stdPlanarOrientation.kahler u w *
              starRingEnd ℂ (stdPlanarOrientation.kahler z v)) = π := by
            rw [← Real.Angle.toReal_coe_eq_self_iff.mpr
                ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩,
              hpi, Real.Angle.toReal_pi]
          exact (Complex.arg_eq_pi_iff.mp hre).2
      rw [him] at harg_im
      exact sub_eq_zero.mp harg_im
    · intro heq
      have him0 : (stdPlanarOrientation.kahler u w *
          starRingEnd ℂ (stdPlanarOrientation.kahler z v)).im = 0 := by
        rw [him, heq, sub_self]
      have hre0 : (stdPlanarOrientation.kahler u w *
          starRingEnd ℂ (stdPlanarOrientation.kahler z v)).re ≠ 0 := by
        intro hre
        apply hmul_ne
        exact Complex.ext hre him0
      rcases lt_or_gt_of_ne hre0 with hneg | hpos
      · have hpi : Complex.arg (stdPlanarOrientation.kahler u w *
            starRingEnd ℂ (stdPlanarOrientation.kahler z v)) = π :=
          Complex.arg_eq_pi_iff.mpr ⟨hneg, him0⟩
        have hcoe : stdPlanarOrientation.oangle u w - stdPlanarOrientation.oangle z v = π := by
          rw [← harg, hpi]
        rw [← sub_eq_zero, ← smul_sub, hcoe, Real.Angle.two_zsmul_coe_pi]
      · have h0 : Complex.arg (stdPlanarOrientation.kahler u w *
            starRingEnd ℂ (stdPlanarOrientation.kahler z v)) = 0 :=
          Complex.arg_eq_zero_iff.mpr ⟨hpos.le, him0⟩
        have hcoe : stdPlanarOrientation.oangle u w - stdPlanarOrientation.oangle z v = 0 := by
          rw [← harg, h0, Real.Angle.coe_zero]
        rw [← sub_eq_zero, ← smul_sub, hcoe, smul_zero]
  rcases hor with rfl | rfl
  · exact hstd
  · simpa only [Orientation.oangle_neg_orientation_eq_neg, smul_neg, neg_inj] using hstd

/-- Equivalence between `IsogonalReflectedLines` and the three double oriented angle reflection
equations (for any planar orientation `o`) for points `P, Q` distinct from `(A, B, C)`. -/
theorem isogonalReflectedLines_iff_two_zsmul_oangle
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    {A B C P Q : EuclideanSpace ℝ (Fin 2)} (h : AffineIndependent ℝ ![A, B, C])
    (hPA : P ≠ A) (hPB : P ≠ B) (hPC : P ≠ C)
    (hQA : Q ≠ A) (hQB : Q ≠ B) (hQC : Q ≠ C) :
    IsogonalReflectedLines A B C P Q ↔
      (2 : ℤ) • o.oangle (B - A) (Q - A) = (2 : ℤ) • o.oangle (P - A) (C - A) ∧
        (2 : ℤ) • o.oangle (C - B) (Q - B) = (2 : ℤ) • o.oangle (P - B) (A - B) ∧
        (2 : ℤ) • o.oangle (A - C) (Q - C) = (2 : ℤ) • o.oangle (P - C) (B - C) := by
  have ⟨hBA, hCA, hCB⟩ := triangle_vertices_ne h
  have eA := two_zsmul_oangle_eq_iff_planarCross_mul_inner_eq o (sub_ne_zero.mpr hBA)
    (sub_ne_zero.mpr hQA) (sub_ne_zero.mpr hPA) (sub_ne_zero.mpr hCA)
  have eB := two_zsmul_oangle_eq_iff_planarCross_mul_inner_eq o (sub_ne_zero.mpr hCB)
    (sub_ne_zero.mpr hQB) (sub_ne_zero.mpr hPB) (sub_ne_zero.mpr hBA.symm)
  have eC := two_zsmul_oangle_eq_iff_planarCross_mul_inner_eq o (sub_ne_zero.mpr hCA.symm)
    (sub_ne_zero.mpr hQC) (sub_ne_zero.mpr hPC) (sub_ne_zero.mpr hCB.symm)
  rw [isogonalReflectedLines_iff, eA, eB, eC]

/-- Double oriented angle reflection property for `isogonalConjugate`: whenever `P` lies off the
sidelines and off `T.circumsphere`, `P* = isogonalConjugate h P` satisfies
`(2 : ℤ) • o.oangle (B - A) (P* - A) = (2 : ℤ) • o.oangle (P - A) (C - A)` and cyclically at
`B, C`, for every planar orientation `o`. -/
theorem two_zsmul_oangle_isogonalConjugate
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere) :
    let P' := isogonalConjugate (triangle_affineIndependent T) P
    (2 : ℤ) • o.oangle (T.points 1 - T.points 0) (P' - T.points 0) =
        (2 : ℤ) • o.oangle (P - T.points 0) (T.points 2 - T.points 0) ∧
      (2 : ℤ) • o.oangle (T.points 2 - T.points 1) (P' - T.points 1) =
        (2 : ℤ) • o.oangle (P - T.points 1) (T.points 0 - T.points 1) ∧
      (2 : ℤ) • o.oangle (T.points 0 - T.points 2) (P' - T.points 2) =
        (2 : ℤ) • o.oangle (P - T.points 2) (T.points 1 - T.points 2) := by
  have h := triangle_affineIndependent T
  have ⟨hPA, hPB, hPC⟩ := ne_vertices_of_notOnSidelines hside
  have hside' := notOnSidelines_isogonalConjugate T hside hcirc
  have ⟨hQA, hQB, hQC⟩ := ne_vertices_of_notOnSidelines hside'
  exact (isogonalReflectedLines_iff_two_zsmul_oangle o h hPA hPB hPC hQA hQB hQC).mp
    (isogonalReflectedLines_isogonalConjugate T hcirc)

private lemma sin_angle_eq_of_planarCross_mul_inner_eq {u w z v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0)
    (heq : planarCross u w * ⟪z, v⟫ = ⟪u, w⟫ * planarCross z v) :
    Real.sin (InnerProductGeometry.angle u w) = Real.sin (InnerProductGeometry.angle z v) := by
  have hsin1 : Real.sin (InnerProductGeometry.angle u w) = |planarCross u w| / (‖u‖ * ‖w‖) := by
    rw [InnerProductGeometry.sin_angle hu hw]
    have hlag := planarCross_sq_add_inner_sq u w
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show ‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫ * ⟪u, w⟫ = planarCross u w ^ 2 by linarith [sq ⟪u, w⟫],
      Real.sqrt_sq_eq_abs]
  have hsin2 : Real.sin (InnerProductGeometry.angle z v) = |planarCross z v| / (‖z‖ * ‖v‖) := by
    rw [InnerProductGeometry.sin_angle hz hv]
    have hlag := planarCross_sq_add_inner_sq z v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show ‖z‖ ^ 2 * ‖v‖ ^ 2 - ⟪z, v⟫ * ⟪z, v⟫ = planarCross z v ^ 2 by linarith [sq ⟪z, v⟫],
      Real.sqrt_sq_eq_abs]
  have hsq : (|planarCross u w| * (‖z‖ * ‖v‖)) ^ 2 = (|planarCross z v| * (‖u‖ * ‖w‖)) ^ 2 := by
    have h1 := planarCross_sq_add_inner_sq u w
    have h2 := planarCross_sq_add_inner_sq z v
    have hheq : planarCross u w ^ 2 * ⟪z, v⟫ ^ 2 = ⟪u, w⟫ ^ 2 * planarCross z v ^ 2 := by
      linear_combination (planarCross u w * ⟪z, v⟫ + ⟪u, w⟫ * planarCross z v) * heq
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    calc
      planarCross u w ^ 2 * (‖z‖ ^ 2 * ‖v‖ ^ 2)
        = planarCross u w ^ 2 * (planarCross z v ^ 2 + ⟪z, v⟫ ^ 2) := by rw [h2]
      _ = planarCross z v ^ 2 * (planarCross u w ^ 2 + ⟪u, w⟫ ^ 2) := by linarith [hheq]
      _ = planarCross z v ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) := by rw [h1]
  have hn1 : 0 < ‖u‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hw)
  have hn2 : 0 < ‖z‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hv)
  have hmul : |planarCross u w| * (‖z‖ * ‖v‖) = |planarCross z v| * (‖u‖ * ‖w‖) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rw [hsin1, hsin2]
  field_simp [hn1.ne', hn2.ne']
  calc
    |planarCross u w| * ‖z‖ * ‖v‖ = |planarCross u w| * (‖z‖ * ‖v‖) := by ring
    _ = |planarCross z v| * (‖u‖ * ‖w‖) := hmul
    _ = ‖u‖ * ‖w‖ * |planarCross z v| := by ring

/-- Sine equality for geometric isogonal conjugation: whenever `P` lies off the sidelines and off
`T.circumsphere`, `P* = isogonalConjugate h P` satisfies
`Real.sin (∠ B A P*) = Real.sin (∠ P A C)`, `Real.sin (∠ C B P*) = Real.sin (∠ P B A)`, and
`Real.sin (∠ A C P*) = Real.sin (∠ P C B)`. -/
theorem sin_angle_isogonalConjugate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere) :
    let P' := isogonalConjugate (triangle_affineIndependent T) P
    Real.sin (∠ (T.points 1) (T.points 0) P') = Real.sin (∠ P (T.points 0) (T.points 2)) ∧
      Real.sin (∠ (T.points 2) (T.points 1) P') = Real.sin (∠ P (T.points 1) (T.points 0)) ∧
      Real.sin (∠ (T.points 0) (T.points 2) P') = Real.sin (∠ P (T.points 2) (T.points 1)) := by
  have h := triangle_affineIndependent T
  have ⟨hBA, hCA, hCB⟩ := triangle_vertices_ne h
  have ⟨hPA, hPB, hPC⟩ := ne_vertices_of_notOnSidelines hside
  have hside' := notOnSidelines_isogonalConjugate T hside hcirc
  have ⟨hQA, hQB, hQC⟩ := ne_vertices_of_notOnSidelines hside'
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  refine ⟨?_, ?_, ?_⟩
  · exact sin_angle_eq_of_planarCross_mul_inner_eq (sub_ne_zero.mpr hBA) (sub_ne_zero.mpr hQA)
      (sub_ne_zero.mpr hPA) (sub_ne_zero.mpr hCA)
      (planarCross_sub_mul_inner_isogonalConjugate_A T hcirc)
  · exact sin_angle_eq_of_planarCross_mul_inner_eq (sub_ne_zero.mpr hCB) (sub_ne_zero.mpr hQB)
      (sub_ne_zero.mpr hPB) (sub_ne_zero.mpr hBA.symm)
      (planarCross_sub_mul_inner_isogonalConjugate_B T hcirc)
  · exact sin_angle_eq_of_planarCross_mul_inner_eq (sub_ne_zero.mpr hCA.symm) (sub_ne_zero.mpr hQC)
      (sub_ne_zero.mpr hPC) (sub_ne_zero.mpr hCB.symm)
      (planarCross_sub_mul_inner_isogonalConjugate_C T hcirc)

/-- Uniqueness of the intersection of the isogonally reflected lines: if `Q ≠ A, B` satisfies the
first two double oriented angle reflection equations for `P` (off sidelines and circumsphere), then
`Q = isogonalConjugate h P`. -/
theorem eq_isogonalConjugate_of_two_zsmul_oangle_eq
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P Q : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere)
    (hQA : Q ≠ T.points 0) (hQB : Q ≠ T.points 1)
    (hangA : (2 : ℤ) • o.oangle (T.points 1 - T.points 0) (Q - T.points 0) =
      (2 : ℤ) • o.oangle (P - T.points 0) (T.points 2 - T.points 0))
    (hangB : (2 : ℤ) • o.oangle (T.points 2 - T.points 1) (Q - T.points 1) =
      (2 : ℤ) • o.oangle (P - T.points 1) (T.points 0 - T.points 1)) :
    Q = isogonalConjugate (triangle_affineIndependent T) P := by
  have h := triangle_affineIndependent T
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  set P' := isogonalConjugate h P
  have ⟨hBA, _, hCB⟩ := triangle_vertices_ne h
  have hside' := notOnSidelines_isogonalConjugate T hside hcirc
  have ⟨hP'A, hP'B, _⟩ := ne_vertices_of_notOnSidelines hside'
  obtain ⟨hconjA, hconjB, _⟩ := two_zsmul_oangle_isogonalConjugate o T hside hcirc
  have hspanA : ℝ ∙ (Q - A) = ℝ ∙ (P' - A) :=
    o.span_eq_of_two_zsmul_oangle_right (sub_ne_zero.mpr hBA) (sub_ne_zero.mpr hQA)
      (sub_ne_zero.mpr hP'A) (hangA.trans hconjA.symm)
  have hspanB : ℝ ∙ (Q - B) = ℝ ∙ (P' - B) :=
    o.span_eq_of_two_zsmul_oangle_right (sub_ne_zero.mpr hCB) (sub_ne_zero.mpr hQB)
      (sub_ne_zero.mpr hP'B) (hangB.trans hconjB.symm)
  have hmA : Q - A ∈ ℝ ∙ (P' - A) := hspanA ▸ Submodule.mem_span_singleton_self (Q - A)
  have hmB : Q - B ∈ ℝ ∙ (P' - B) := hspanB ▸ Submodule.mem_span_singleton_self (Q - B)
  rcases Submodule.mem_span_singleton.mp hmA with ⟨r₁, hr₁⟩
  rcases Submodule.mem_span_singleton.mp hmB with ⟨r₂, hr₂⟩
  have hcomb : (r₁ - r₂) • (P' - A) + (r₂ - 1) • (B - A) = 0 := by
    have hdiff : (Q - A) - (Q - B) = B - A := by abel
    have hP'B_eq : P' - B = (P' - A) - (B - A) := by abel
    rw [← hr₁, ← hr₂, hP'B_eq] at hdiff
    calc
      (r₁ - r₂) • (P' - A) + (r₂ - 1) • (B - A)
        = (r₁ • (P' - A) - r₂ • ((P' - A) - (B - A))) - (B - A) := by module
      _ = 0 := by rw [hdiff, sub_self]
  have hnc : ¬ Collinear ℝ ({P', A, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (not_collinear_of_notOnSidelines h hside').2.2
  have hind : AffineIndependent ℝ ![A, B, P'] := by
    rw [affineIndependent_iff_not_collinear_set]
    have hset : ({A, B, P'} : Set (EuclideanSpace ℝ (Fin 2))) = {P', A, B} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hlin : LinearIndependent ℝ ![P' - A, B - A] := by
    have h1 := affineIndependent_fin_three_iff_linearIndependent_vsub.mp hind
    have h2 : ![B -ᵥ A, P' -ᵥ A] ∘ Equiv.swap (0 : Fin 2) 1 = ![P' - A, B - A] := by
      ext i; fin_cases i <;> simp [vsub_eq_sub]
    rw [← h2]
    exact (linearIndependent_equiv (Equiv.swap (0 : Fin 2) 1)).mpr h1
  have hzero := Fintype.linearIndependent_iff.mp hlin ![r₁ - r₂, r₂ - 1]
    (by simpa [Fin.sum_univ_two] using hcomb)
  have hr2 : r₂ = 1 := sub_eq_zero.mp (hzero 1)
  have hr1 : r₁ = 1 := by linarith [sub_eq_zero.mp (hzero 0)]
  rw [hr1, one_smul] at hr₁
  have hQP' : Q - P' = 0 := by rw [← sub_add_sub_cancel Q A P', ← hr₁]; abel
  exact sub_eq_zero.mp hQP'

/-- Unique intersection characterization: for every `P` off the sidelines and off
`T.circumsphere`, `isogonalConjugate (triangle_affineIndependent T) P` is the unique point
`Q ≠ A, B, C` whose rays `QA, QB, QC` satisfy the three double oriented angle reflection laws. -/
theorem existsUnique_isogonalConjugate
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere) :
    ∃! Q : EuclideanSpace ℝ (Fin 2),
      Q ≠ T.points 0 ∧ Q ≠ T.points 1 ∧ Q ≠ T.points 2 ∧
        (2 : ℤ) • o.oangle (T.points 1 - T.points 0) (Q - T.points 0) =
          (2 : ℤ) • o.oangle (P - T.points 0) (T.points 2 - T.points 0) ∧
        (2 : ℤ) • o.oangle (T.points 2 - T.points 1) (Q - T.points 1) =
          (2 : ℤ) • o.oangle (P - T.points 1) (T.points 0 - T.points 1) ∧
        (2 : ℤ) • o.oangle (T.points 0 - T.points 2) (Q - T.points 2) =
          (2 : ℤ) • o.oangle (P - T.points 2) (T.points 1 - T.points 2) := by
  have hside' := notOnSidelines_isogonalConjugate T hside hcirc
  have ⟨hQA, hQB, hQC⟩ := ne_vertices_of_notOnSidelines hside'
  obtain ⟨ha, hb, hc⟩ := two_zsmul_oangle_isogonalConjugate o T hside hcirc
  refine ⟨isogonalConjugate (triangle_affineIndependent T) P, ⟨hQA, hQB, hQC, ha, hb, hc⟩, ?_⟩
  rintro Q ⟨hQ0, hQ1, _, hA, hB, _⟩
  exact eq_isogonalConjugate_of_two_zsmul_oangle_eq o T hside hcirc hQ0 hQ1 hA hB

/-- Stronger uniqueness without vertex-exclusion hypotheses: `NotOnSidelines A B C P` already rules
out `Q = A, B, C` in the three double oriented angle reflection equations. -/
theorem existsUnique_isogonalConjugate_unrestricted
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere) :
    ∃! Q : EuclideanSpace ℝ (Fin 2),
      (2 : ℤ) • o.oangle (T.points 1 - T.points 0) (Q - T.points 0) =
          (2 : ℤ) • o.oangle (P - T.points 0) (T.points 2 - T.points 0) ∧
        (2 : ℤ) • o.oangle (T.points 2 - T.points 1) (Q - T.points 1) =
          (2 : ℤ) • o.oangle (P - T.points 1) (T.points 0 - T.points 1) ∧
        (2 : ℤ) • o.oangle (T.points 0 - T.points 2) (Q - T.points 2) =
          (2 : ℤ) • o.oangle (P - T.points 2) (T.points 1 - T.points 2) := by
  have h := triangle_affineIndependent T
  have ⟨_, hncCA, hncAB⟩ := not_collinear_of_notOnSidelines h hside
  obtain ⟨ha, hb, hc⟩ := two_zsmul_oangle_isogonalConjugate o T hside hcirc
  refine ⟨isogonalConjugate h P, ⟨ha, hb, hc⟩, fun Q ⟨hA, hB, _⟩ ↦ ?_⟩
  have hQ0 : Q ≠ T.points 0 := by
    rintro rfl
    simp only [sub_self, Orientation.oangle_zero_right, smul_zero] at hA
    have hli : LinearIndependent ℝ ![P - T.points 0, T.points 2 - T.points 0] := by
      have hind : AffineIndependent ℝ ![T.points 0, P, T.points 2] := by
        rw [affineIndependent_iff_not_collinear_set]
        have hset : ({T.points 0, P, T.points 2} : Set (EuclideanSpace ℝ (Fin 2))) =
            {P, T.points 2, T.points 0} := by
          ext x; simp [or_comm, or_left_comm]
        rwa [hset]
      have h1 := affineIndependent_fin_three_iff_linearIndependent_vsub.mp hind
      simpa [vsub_eq_sub] using h1
    have hne := o.oangle_ne_zero_and_ne_pi_iff_linearIndependent.mpr hli
    exact (Real.Angle.two_zsmul_ne_zero_iff.mpr hne) hA.symm
  have hQ1 : Q ≠ T.points 1 := by
    rintro rfl
    simp only [sub_self, Orientation.oangle_zero_right, smul_zero] at hB
    have hli : LinearIndependent ℝ ![P - T.points 1, T.points 0 - T.points 1] := by
      have hind : AffineIndependent ℝ ![T.points 1, P, T.points 0] := by
        rw [affineIndependent_iff_not_collinear_set]
        have hset : ({T.points 1, P, T.points 0} : Set (EuclideanSpace ℝ (Fin 2))) =
            {P, T.points 0, T.points 1} := by
          ext x; simp [or_comm, or_left_comm]
        rwa [hset]
      have h1 := affineIndependent_fin_three_iff_linearIndependent_vsub.mp hind
      simpa [vsub_eq_sub] using h1
    have hne := o.oangle_ne_zero_and_ne_pi_iff_linearIndependent.mpr hli
    exact (Real.Angle.two_zsmul_ne_zero_iff.mpr hne) hB.symm
  exact eq_isogonalConjugate_of_two_zsmul_oangle_eq o T hside hcirc hQ0 hQ1 hA hB

/-- On `T.interior`, `isogonalConjugate` maps interior points into `T.interior`. -/
theorem isogonalConjugate_mem_interior (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∈ T.interior) :
    isogonalConjugate (triangle_affineIndependent T) P ∈ T.interior := by
  have h := triangle_affineIndependent T
  obtain ⟨hx, hy, hz⟩ := (mem_interior_iff_orthBaryCoord_pos T P).mp hP
  have hcirc := (notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hP).2
  obtain ⟨_, h0, h1, h2⟩ := orthBaryCoord_isogonalConjugate_triple T hcirc
  have ha := dist_sq_BC_pos h
  have hb := dist_sq_CA_pos h
  have hc := dist_sq_AB_pos h
  have hD_pos : 0 < dist (T.points 1) (T.points 2) ^ 2 * orthBaryCoord h 1 P * orthBaryCoord h 2 P +
      dist (T.points 2) (T.points 0) ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 2 P +
      dist (T.points 0) (T.points 1) ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 1 P := by
    positivity
  rw [mem_interior_iff_orthBaryCoord_pos T, h0, h1, h2]
  exact ⟨div_pos (mul_pos (mul_pos ha hy) hz) hD_pos,
    div_pos (mul_pos (mul_pos hb hx) hz) hD_pos,
    div_pos (mul_pos (mul_pos hc hx) hy) hD_pos⟩

/-- Geometric isogonal conjugation restricts to a bijection of `T.interior` onto `T.interior`. -/
theorem bijOn_isogonalConjugate_interior (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set.BijOn (isogonalConjugate (triangle_affineIndependent T)) T.interior T.interior := by
  refine ⟨fun P hP ↦ isogonalConjugate_mem_interior T hP,
    fun P₁ hP₁ P₂ hP₂ heq ↦ ?_, fun Q hQ ↦ ?_⟩
  · have ⟨hs1, hc1⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hP₁
    have ⟨hs2, hc2⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hP₂
    have h1 := isogonalConjugate_isogonalConjugate T hs1 hc1
    have h2 := isogonalConjugate_isogonalConjugate T hs2 hc2
    rw [heq] at h1
    exact h1.symm.trans h2
  · refine ⟨isogonalConjugate (triangle_affineIndependent T) Q,
      isogonalConjugate_mem_interior T hQ, ?_⟩
    have ⟨hsQ, hcQ⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hQ
    exact isogonalConjugate_isogonalConjugate T hsQ hcQ

private lemma angle_eq_of_planarCross_mul_inner_eq_of_pos
    {u w z v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0)
    {c₁ c₂ D : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hD : D ≠ 0)
    (hcross1 : planarCross u w = c₁ * D) (hcross2 : planarCross z v = c₂ * D)
    (heq : planarCross u w * ⟪z, v⟫ = ⟪u, w⟫ * planarCross z v) :
    InnerProductGeometry.angle u w = InnerProductGeometry.angle z v := by
  have hinner : c₁ * ⟪z, v⟫ = c₂ * ⟪u, w⟫ := by
    rw [hcross1, hcross2] at heq
    have hd : (c₁ * ⟪z, v⟫ - c₂ * ⟪u, w⟫) * D = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hD)
  have h1 := planarCross_sq_add_inner_sq u w
  have h2 := planarCross_sq_add_inner_sq z v
  rw [hcross1] at h1
  rw [hcross2] at h2
  have hnorm_sq : (c₂ * (‖u‖ * ‖w‖)) ^ 2 = (c₁ * (‖z‖ * ‖v‖)) ^ 2 := by
    have hinner_sq : c₁ ^ 2 * ⟪z, v⟫ ^ 2 = c₂ ^ 2 * ⟪u, w⟫ ^ 2 := by
      linear_combination (c₁ * ⟪z, v⟫ + c₂ * ⟪u, w⟫) * hinner
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    calc
      c₂ ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2)
        = c₂ ^ 2 * ((c₁ * D) ^ 2 + ⟪u, w⟫ ^ 2) := by rw [h1]
      _ = c₁ ^ 2 * ((c₂ * D) ^ 2 + ⟪z, v⟫ ^ 2) := by linarith [hinner_sq]
      _ = c₁ ^ 2 * (‖z‖ ^ 2 * ‖v‖ ^ 2) := by rw [h2]
  have hn1 : 0 < ‖u‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hw)
  have hn2 : 0 < ‖z‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hv)
  have hnorm : c₂ * (‖u‖ * ‖w‖) = c₁ * (‖z‖ * ‖v‖) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hnorm_sq
  have hcos : Real.cos (InnerProductGeometry.angle u w) =
      Real.cos (InnerProductGeometry.angle z v) := by
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
    field_simp [hn1.ne', hn2.ne']
    have h0 : c₁ * (⟪u, w⟫ * ‖z‖ * ‖v‖) = c₁ * (‖u‖ * ‖w‖ * ⟪z, v⟫) := by
      calc
        c₁ * (⟪u, w⟫ * ‖z‖ * ‖v‖) = ⟪u, w⟫ * (c₁ * (‖z‖ * ‖v‖)) := by ring
        _ = ⟪u, w⟫ * (c₂ * (‖u‖ * ‖w‖)) := by rw [hnorm]
        _ = (c₂ * ⟪u, w⟫) * (‖u‖ * ‖w‖) := by ring
        _ = (c₁ * ⟪z, v⟫) * (‖u‖ * ‖w‖) := by rw [hinner]
        _ = c₁ * (‖u‖ * ‖w‖ * ⟪z, v⟫) := by ring
    exact mul_left_cancel₀ hc₁.ne' h0
  exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg u w, InnerProductGeometry.angle_le_pi u w⟩
    ⟨InnerProductGeometry.angle_nonneg z v, InnerProductGeometry.angle_le_pi z v⟩ hcos

private lemma planarCross_sub_vertex_eq {A B C P : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    planarCross (B - A) (P - A) = orthBaryCoord h 2 P * planarCross (B - A) (C - A) ∧
      planarCross (P - A) (C - A) = orthBaryCoord h 1 P * planarCross (B - A) (C - A) := by
  have hsum : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P = 1 := by
    simpa [Fin.sum_univ_three] using sum_orthBaryCoord h P
  have hsum_ne : orthBaryCoord h 0 P + orthBaryCoord h 1 P + orthBaryCoord h 2 P ≠ 0 := by
    rw [hsum]; exact one_ne_zero
  have hP_sub : P - A = orthBaryCoord h 1 P • (B - A) + orthBaryCoord h 2 P • (C - A) := by
    have hb := baryPoint_orthBaryCoord_eq h P
    have hv := baryPoint_vsub_right A B C A hsum_ne
    rw [hb, hsum, inv_one, one_mul, one_mul, one_mul, vsub_self, smul_zero, zero_add] at hv
    exact hv
  rw [hP_sub, planarCross_add_right, planarCross_smul_right, planarCross_smul_right,
    planarCross_self, mul_zero, zero_add, planarCross_add_left, planarCross_smul_left,
    planarCross_smul_left, planarCross_self, mul_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- On the open interior `T.interior`, geometric isogonal conjugation preserves exact unoriented
ray angles: `∠ B A P* = ∠ P A C`, `∠ C B P* = ∠ P B A`, and `∠ A C P* = ∠ P C B`. -/
theorem angle_isogonalConjugate_of_mem_interior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ T.interior) :
    let P' := isogonalConjugate (triangle_affineIndependent T) P
    ∠ (T.points 1) (T.points 0) P' = ∠ P (T.points 0) (T.points 2) ∧
      ∠ (T.points 2) (T.points 1) P' = ∠ P (T.points 1) (T.points 0) ∧
      ∠ (T.points 0) (T.points 2) P' = ∠ P (T.points 2) (T.points 1) := by
  have h := triangle_affineIndependent T
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  set P' := isogonalConjugate h P
  have hP' : P' ∈ T.interior := isogonalConjugate_mem_interior T hP
  have ⟨hside, hcirc⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hP
  have ⟨hside', _⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hP'
  have ⟨hBA, hCA, hCB⟩ := triangle_vertices_ne h
  have ⟨hPA, hPB, hPC⟩ := ne_vertices_of_notOnSidelines hside
  have ⟨hP'A, hP'B, hP'C⟩ := ne_vertices_of_notOnSidelines hside'
  obtain ⟨hx, hy, hz⟩ := (mem_interior_iff_orthBaryCoord_pos T P).mp hP
  obtain ⟨hx', hy', hz'⟩ := (mem_interior_iff_orthBaryCoord_pos T P').mp hP'
  have hD : planarCross (B - A) (C - A) ≠ 0 :=
    (planarCross_ne_zero_iff_affineIndependent A B C).mpr h
  have hD_BC : planarCross (C - B) (A - B) ≠ 0 := by
    rwa [← planarCross_rotCycle A B C]
  have hD_CA : planarCross (A - C) (B - C) ≠ 0 := by
    rwa [← planarCross_rotCycle B C A, ← planarCross_rotCycle A B C]
  obtain ⟨hcA', _⟩ := planarCross_sub_vertex_eq (P := P') h
  obtain ⟨_, hcA⟩ := planarCross_sub_vertex_eq (P := P) h
  have h' := affineIndependent_rotCycle h
  have h'' := affineIndependent_rotCycle h'
  obtain ⟨h0r, h1r, h2r⟩ := orthBaryCoord_rotCycle h P
  obtain ⟨h0r', h1r', h2r'⟩ := orthBaryCoord_rotCycle h P'
  obtain ⟨hcB', _⟩ := planarCross_sub_vertex_eq (P := P') h'
  obtain ⟨_, hcB⟩ := planarCross_sub_vertex_eq (P := P) h'
  rw [h2r'] at hcB'; rw [h1r] at hcB
  obtain ⟨h0rr, h1rr, h2rr⟩ := orthBaryCoord_rotCycle h' P
  obtain ⟨h0rr', h1rr', h2rr'⟩ := orthBaryCoord_rotCycle h' P'
  obtain ⟨hcC', _⟩ := planarCross_sub_vertex_eq (P := P') h''
  obtain ⟨_, hcC⟩ := planarCross_sub_vertex_eq (P := P) h''
  rw [h2rr', h0r'] at hcC'; rw [h1rr, h2r] at hcC
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  refine ⟨?_, ?_, ?_⟩
  · exact angle_eq_of_planarCross_mul_inner_eq_of_pos (sub_ne_zero.mpr hBA)
      (sub_ne_zero.mpr hP'A) (sub_ne_zero.mpr hPA) (sub_ne_zero.mpr hCA) hz' hy hD hcA' hcA
      (planarCross_sub_mul_inner_isogonalConjugate_A T hcirc)
  · exact angle_eq_of_planarCross_mul_inner_eq_of_pos (sub_ne_zero.mpr hCB)
      (sub_ne_zero.mpr hP'B) (sub_ne_zero.mpr hPB) (sub_ne_zero.mpr hBA.symm) hx' hz hD_BC
      hcB' hcB (planarCross_sub_mul_inner_isogonalConjugate_B T hcirc)
  · exact angle_eq_of_planarCross_mul_inner_eq_of_pos (sub_ne_zero.mpr hCA.symm)
      (sub_ne_zero.mpr hP'C) (sub_ne_zero.mpr hPC) (sub_ne_zero.mpr hCB.symm) hy' hx hD_CA
      hcC' hcC (planarCross_sub_mul_inner_isogonalConjugate_C T hcirc)

/-- Exterior preservation: `isogonalConjugate` maps `(T.closedInterior)ᶜ ∩`
`({P | NotOnSidelines ... P} ∩ (T.circumsphere : Set _)ᶜ)` into (and bijectively onto) itself. -/
theorem bijOn_isogonalConjugate_compl_closedInterior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      (T.closedInterior)ᶜ ∩
        ({P | NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P} ∩
          (T.circumsphere : Set (EuclideanSpace ℝ (Fin 2)))ᶜ)
    Set.BijOn (isogonalConjugate (triangle_affineIndependent T)) S S := by
  have h := triangle_affineIndependent T
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (T.closedInterior)ᶜ ∩
      ({P | NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P} ∩
        (T.circumsphere : Set (EuclideanSpace ℝ (Fin 2)))ᶜ)
  have hmaps : Set.MapsTo (isogonalConjugate h) S S := by
    intro P ⟨hP_ext, hP_side, hP_circ⟩
    have hP'_side := notOnSidelines_isogonalConjugate T hP_side hP_circ
    have hP'_circ := not_mem_circumsphere_isogonalConjugate T hP_side hP_circ
    refine ⟨fun hP'_in ↦ hP_ext ?_, hP'_side, hP'_circ⟩
    obtain ⟨hx', hy', hz'⟩ := (mem_closedInterior_iff_orthBaryCoord_nonneg T _).mp hP'_in
    obtain ⟨hx0, hy0, hz0⟩ := (notOnSidelines_iff_orthBaryCoord_ne_zero h _).mp hP'_side
    have hP'_int : isogonalConjugate h P ∈ T.interior :=
      (mem_interior_iff_orthBaryCoord_pos T _).mpr
        ⟨lt_of_le_of_ne hx' hx0.symm, lt_of_le_of_ne hy' hy0.symm, lt_of_le_of_ne hz' hz0.symm⟩
    have hback := isogonalConjugate_mem_interior T hP'_int
    rw [isogonalConjugate_isogonalConjugate T hP_side hP_circ] at hback
    exact T.interior_subset_closedInterior hback
  refine ⟨hmaps, fun P₁ hP₁ P₂ hP₂ heq ↦ ?_, fun Q hQ ↦ ?_⟩
  · have h1 := isogonalConjugate_isogonalConjugate T hP₁.2.1 hP₁.2.2
    have h2 := isogonalConjugate_isogonalConjugate T hP₂.2.1 hP₂.2.2
    rw [heq] at h1
    exact h1.symm.trans h2
  · exact ⟨isogonalConjugate h Q, hmaps hQ, isogonalConjugate_isogonalConjugate T hQ.2.1 hQ.2.2⟩

/-- Injectivity of `isogonalConjugate` on the complement of the sidelines and circumsphere. -/
theorem injOn_isogonalConjugate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set.InjOn (isogonalConjugate (triangle_affineIndependent T))
      ({P | NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P} ∩
        (T.circumsphere : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) := by
  intro P₁ hP₁ P₂ hP₂ heq
  have h1 := isogonalConjugate_isogonalConjugate T hP₁.1 hP₁.2
  have h2 := isogonalConjugate_isogonalConjugate T hP₂.1 hP₂.2
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Bijectivity of `isogonalConjugate` on the complement of the sidelines and circumsphere. -/
theorem bijOn_isogonalConjugate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {P | NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P} ∩
        (T.circumsphere : Set (EuclideanSpace ℝ (Fin 2)))ᶜ
    Set.BijOn (isogonalConjugate (triangle_affineIndependent T)) S S := by
  refine ⟨fun P ⟨hs, hc⟩ ↦
      ⟨notOnSidelines_isogonalConjugate T hs hc, not_mem_circumsphere_isogonalConjugate T hs hc⟩,
    injOn_isogonalConjugate T, fun Q ⟨hs, hc⟩ ↦ ?_⟩
  exact ⟨isogonalConjugate (triangle_affineIndependent T) Q,
    ⟨notOnSidelines_isogonalConjugate T hs hc, not_mem_circumsphere_isogonalConjugate T hs hc⟩,
    isogonalConjugate_isogonalConjugate T hs hc⟩

/-- Trilinear inversion formula: off the sidelines and circumsphere of `T`, there exists `k ≠ 0`
such that `trilinearCoords T (isogonalConjugate h P) i = k * (trilinearCoords T P i)⁻¹` for every
`i : Fin 3`. -/
theorem trilinearCoords_isogonalConjugate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)}
    (hside : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P)
    (hcirc : P ∉ T.circumsphere) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ i : Fin 3,
      trilinearCoords T (isogonalConjugate (triangle_affineIndependent T) P) i =
        k * (trilinearCoords T P i)⁻¹ := by
  have h := triangle_affineIndependent T
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  set a := dist B C; set b := dist C A; set c := dist A B
  set Δ := 2 * T.volume
  have ha_pos : 0 < a := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hb_pos : 0 < b := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hc_pos : 0 < c := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hΔ_eq : Δ = a * T.height 0 := by
    have hv := T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
    dsimp only [Δ, a]
    linarith
  have hΔ_pos : 0 < Δ := hΔ_eq ▸ mul_pos ha_pos (T.height_pos 0)
  obtain ⟨hc0, hc1, hc2⟩ := orthBaryCoord_eq_dist_mul_trilinearCoords_div_two_volume T P
  obtain ⟨hc'0, hc'1, hc'2⟩ :=
    orthBaryCoord_eq_dist_mul_trilinearCoords_div_two_volume T (isogonalConjugate h P)
  obtain ⟨hD, hb0, hb1, hb2⟩ := orthBaryCoord_isogonalConjugate_triple T hcirc
  obtain ⟨hx0, hy0, hz0⟩ := (notOnSidelines_iff_orthBaryCoord_ne_zero h P).mp hside
  set l₀ := trilinearCoords T P 0
  set l₁ := trilinearCoords T P 1
  set l₂ := trilinearCoords T P 2
  have hl0 : l₀ ≠ 0 := fun hz ↦ hx0 (by rw [hc0, hz, mul_zero, zero_div])
  have hl1 : l₁ ≠ 0 := fun hz ↦ hy0 (by rw [hc1, hz, mul_zero, zero_div])
  have hl2 : l₂ ≠ 0 := fun hz ↦ hz0 (by rw [hc2, hz, mul_zero, zero_div])
  set D := a ^ 2 * orthBaryCoord h 1 P * orthBaryCoord h 2 P +
    b ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 2 P +
    c ^ 2 * orthBaryCoord h 0 P * orthBaryCoord h 1 P
  refine ⟨a * b * c * l₀ * l₁ * l₂ / (Δ * D), ?_, fun i ↦ ?_⟩
  · exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_pos.ne' hb_pos.ne')
        hc_pos.ne') hl0) hl1) hl2) (mul_ne_zero hΔ_pos.ne' hD)
  · fin_cases i
    · have hid : a * trilinearCoords T (isogonalConjugate h P) 0 / Δ =
          a ^ 2 * (b * l₁ / Δ) * (c * l₂ / Δ) / D := by
        rw [← hc'0, hb0, hc1, hc2]
      change trilinearCoords T (isogonalConjugate h P) 0 =
        a * b * c * l₀ * l₁ * l₂ / (Δ * D) * l₀⁻¹
      field_simp [ha_pos.ne', hΔ_pos.ne', hD, hl0] at hid ⊢
      linarith
    · have hid : b * trilinearCoords T (isogonalConjugate h P) 1 / Δ =
          b ^ 2 * (a * l₀ / Δ) * (c * l₂ / Δ) / D := by
        rw [← hc'1, hb1, hc0, hc2]
      change trilinearCoords T (isogonalConjugate h P) 1 =
        a * b * c * l₀ * l₁ * l₂ / (Δ * D) * l₁⁻¹
      field_simp [hb_pos.ne', hΔ_pos.ne', hD, hl1] at hid ⊢
      linarith
    · have hid : c * trilinearCoords T (isogonalConjugate h P) 2 / Δ =
          c ^ 2 * (a * l₀ / Δ) * (b * l₁ / Δ) / D := by
        rw [← hc'2, hb2, hc0, hc1]
      change trilinearCoords T (isogonalConjugate h P) 2 =
        a * b * c * l₀ * l₁ * l₂ / (Δ * D) * l₂⁻¹
      field_simp [hc_pos.ne', hΔ_pos.ne', hD, hl2] at hid ⊢
      linarith

/-- On `T.interior`, the trilinear inversion factor `k` is strictly positive. -/
theorem trilinearCoords_isogonalConjugate_of_mem_interior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ T.interior) :
    ∃ k : ℝ, 0 < k ∧ ∀ i : Fin 3,
      trilinearCoords T (isogonalConjugate (triangle_affineIndependent T) P) i =
        k * (trilinearCoords T P i)⁻¹ := by
  have ⟨hs, hc⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hP
  obtain ⟨k, hk0, hk⟩ := trilinearCoords_isogonalConjugate T hs hc
  have hl0 := (mem_interior_iff_trilinearCoords_pos T P).mp hP |>.1
  have hl'0 := (mem_interior_iff_trilinearCoords_pos T _).mp
    (isogonalConjugate_mem_interior T hP) |>.1
  have h0 := hk 0
  have hk_pos : 0 < k := by
    have hmul : 0 < trilinearCoords T (isogonalConjugate (triangle_affineIndependent T) P) 0 *
        trilinearCoords T P 0 := mul_pos hl'0 hl0
    rw [h0, mul_assoc, inv_mul_cancel₀ hl0.ne', mul_one] at hmul
    exact hmul
  exact ⟨k, hk_pos, hk⟩

/-- Concrete witness showing why `T.circumsphere` must be excluded in `ℝ²`: on the right
triangle `((0, 0), (1, 0), (0, 1))`, `P = (1, 1)` lies off all sidelines yet on `T.circumsphere`,
and its three reflected rays are parallel with no common intersection in `ℝ²`. -/
theorem exists_notOnSidelines_mem_circumsphere_no_inter
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P : EuclideanSpace ℝ (Fin 2)),
      NotOnSidelines (T.points 0) (T.points 1) (T.points 2) P ∧
      P ∈ T.circumsphere ∧
      ¬ ∃ Q : EuclideanSpace ℝ (Fin 2),
        (2 : ℤ) • o.oangle (T.points 1 - T.points 0) (Q - T.points 0) =
          (2 : ℤ) • o.oangle (P - T.points 0) (T.points 2 - T.points 0) ∧
        (2 : ℤ) • o.oangle (T.points 2 - T.points 1) (Q - T.points 1) =
          (2 : ℤ) • o.oangle (P - T.points 1) (T.points 0 - T.points 1) := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]; norm_num [A, B, C]
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![A, B, C], hind⟩
  let P : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hP_side : NotOnSidelines A B C P := by
    rw [notOnSidelines_iff_orthBaryCoord_ne_zero hind P,
      orthBaryCoord_zero_eq_planarCross, orthBaryCoord_one_eq_planarCross,
      orthBaryCoord_two_eq_planarCross]
    simp only [planarCross_def, PiLp.sub_apply, A, B, C, P, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hP_circ : P ∈ T.circumsphere := by
    have hsum : orthBaryCoord hind 0 P + orthBaryCoord hind 1 P + orthBaryCoord hind 2 P ≠ 0 := by
      have hs := sum_orthBaryCoord hind P; rw [Fin.sum_univ_three] at hs
      rw [hs]; exact one_ne_zero
    have hb := baryPoint_orthBaryCoord_eq hind P
    rw [← hb]
    change baryPoint (T.points 0) (T.points 1) (T.points 2)
      (orthBaryCoord hind 0 P) (orthBaryCoord hind 1 P) (orthBaryCoord hind 2 P) ∈ T.circumsphere
    rw [baryPoint_mem_circumsphere_iff T hsum]
    change dist B C ^ 2 * orthBaryCoord hind 1 P * orthBaryCoord hind 2 P +
      dist C A ^ 2 * orthBaryCoord hind 0 P * orthBaryCoord hind 2 P +
      dist A B ^ 2 * orthBaryCoord hind 0 P * orthBaryCoord hind 1 P = 0
    have hBC2 : dist B C ^ 2 = 2 := by rw [fin2_dist_sq_eq]; norm_num [B, C]
    have hCA2 : dist C A ^ 2 = 1 := by rw [fin2_dist_sq_eq]; norm_num [C, A]
    have hAB2 : dist A B ^ 2 = 1 := by rw [fin2_dist_sq_eq]; norm_num [A, B]
    rw [hBC2, hCA2, hAB2, orthBaryCoord_zero_eq_planarCross, orthBaryCoord_one_eq_planarCross,
      orthBaryCoord_two_eq_planarCross]
    simp only [planarCross_def, PiLp.sub_apply, A, B, C, P, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hT0 : T.points 0 = A := rfl
  have hT1 : T.points 1 = B := rfl
  have hT2 : T.points 2 = C := rfl
  refine ⟨T, P, hP_side, hP_circ, fun ⟨Q, hA, hB⟩ ↦ ?_⟩
  rw [hT0, hT1, hT2] at hA hB
  have hQ0 : Q ≠ A := by
    rintro rfl
    rw [sub_self, Orientation.oangle_zero_right, smul_zero] at hA
    have hli : LinearIndependent ℝ ![P - A, C - A] := by
      have hind_PAC : AffineIndependent ℝ ![A, P, C] := by
        rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]; norm_num [A, C, P]
      simpa [vsub_eq_sub] using
        affineIndependent_fin_three_iff_linearIndependent_vsub.mp hind_PAC
    exact (Real.Angle.two_zsmul_ne_zero_iff.mpr
      (o.oangle_ne_zero_and_ne_pi_iff_linearIndependent.mpr hli)) hA.symm
  have hQ1 : Q ≠ B := by
    rintro rfl
    rw [sub_self, Orientation.oangle_zero_right, smul_zero] at hB
    have hli : LinearIndependent ℝ ![P - B, A - B] := by
      have hind_PBA : AffineIndependent ℝ ![B, P, A] := by
        rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]; norm_num [A, B, P]
      simpa [vsub_eq_sub] using
        affineIndependent_fin_three_iff_linearIndependent_vsub.mp hind_PBA
    exact (Real.Angle.two_zsmul_ne_zero_iff.mpr
      (o.oangle_ne_zero_and_ne_pi_iff_linearIndependent.mpr hli)) hB.symm
  have ⟨hBA, hCA, hCB⟩ := triangle_vertices_ne hind
  have ⟨hPA, hPB, _⟩ := ne_vertices_of_notOnSidelines hP_side
  have eA := (two_zsmul_oangle_eq_iff_planarCross_mul_inner_eq o (sub_ne_zero.mpr hBA)
    (sub_ne_zero.mpr hQ0) (sub_ne_zero.mpr hPA) (sub_ne_zero.mpr hCA)).mp hA
  have eB := (two_zsmul_oangle_eq_iff_planarCross_mul_inner_eq o (sub_ne_zero.mpr hCB)
    (sub_ne_zero.mpr hQ1) (sub_ne_zero.mpr hPB) (sub_ne_zero.mpr hBA.symm)).mp hB
  simp only [planarCross_def, fin2_inner_eq, PiLp.sub_apply, A, B, C, P,
    Matrix.cons_val_zero, Matrix.cons_val_one] at eA eB
  linarith

end IsogonalConjugation

end Papers.arxiv_2512_02236
