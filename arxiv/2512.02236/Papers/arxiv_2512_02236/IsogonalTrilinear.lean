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
public import Papers.arxiv_2512_02236.IsogonalConjugation

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Isogonal Conjugate and Tripolar Coordinates of the Snell–Fagnano Point

Formalization of Lemma `\label{lm:isogonalFagnano}` (`\eqref{eq:SF*}`) in Section 2 from Maxim
Arnold and Jaewoo Park,
*Snell meets Fagnano. Path optimization through an imperfect mirror.* (`arXiv:2512.02236`,
`OBSOLETE.tex`), re-exporting `Coordinates` and
`IsogonalConjugation` for downstream Section 2–4 modules.

## Main declarations

* `EuclideanGeometry.hasTripolarCoords_isogonalConjugate_of_sin_angle_div_eq`:
  forward direction linking Snell-billiard sine ratios at `F` (off sidelines and circumcircle)
  to tripolar coordinates $(\lambda_A : \lambda_B : \lambda_C)$ at `isogonalConjugate h F`.
* `EuclideanGeometry.hasTripolarCoords_isogonalConjugate_of_mem_interior`:
  interior specialization for `F ∈ T.interior`.
* `EuclideanGeometry.sin_angle_div_eq_of_hasTripolarCoords`:
  converse direction recovering the Snell-billiard sine ratios at `isogonalConjugate h Q`
  from tripolar coordinates $(\lambda_A : \lambda_B : \lambda_C)$ at `Q`.
* `EuclideanGeometry.hasTripolarCoords_isogonalConjugate_iff`:
  pointwise equivalence off the sidelines and circumcircle.
* `EuclideanGeometry.exists_mem_interior_sin_angle_div_eq_iff_tripolar`:
  interior existence equivalence between Snell–Fagnano points and interior tripolar points.
* `EuclideanGeometry.orthocenter_sin_angle_div_eq_one_acuteWitness`:
  explicit non-equilateral acute triangle witness (`T.orthocenter ≠ T.circumcenter`, both in
  `T.interior`) for weights `(1, 1, 1)`.

## Source correspondence

* `OBSOLETE.tex` (Section 2):
  - `\label{def: coord}`: `Papers.arxiv_2512_02236.Coordinates`.
  - Definition 2 & lines 388–393: `Papers.arxiv_2512_02236.IsogonalConjugation`.
  - `\label{lm:isogonalFagnano}`, `\eqref{eq:SF*}`:
    `hasTripolarCoords_isogonalConjugate_of_sin_angle_div_eq`,
    `hasTripolarCoords_isogonalConjugate_of_mem_interior`,
    `sin_angle_div_eq_of_hasTripolarCoords`,
    `hasTripolarCoords_isogonalConjugate_iff`,
    `exists_mem_interior_sin_angle_div_eq_iff_tripolar`.

## Formalization Notes

* See `Papers.arxiv_2512_02236.IsogonalConjugation` for the circumcircle exclusion erratum in
  Section 2 (`exists_notOnSidelines_mem_circumsphere_no_inter` and `bijOn_isogonalConjugate`).
-/

@[expose] public section

open scoped Affine EuclideanGeometry EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

/-! ### Section 3: Snell–Fagnano Tripolar Characterization -/

section IsogonalFagnano

/-- Forward direction of the Snell–Fagnano tripolar lemma: if `F` lies off all sidelines and off
`T.circumsphere` and satisfies the Snell-billiard sine ratios with positive weights
`(lamA, lamB, lamC)`, then `isogonalConjugate (triangle_affineIndependent T) F` has tripolar
coordinates `(lamA : lamB : lamC)`. -/
theorem hasTripolarCoords_isogonalConjugate_of_sin_angle_div_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {F : EuclideanSpace ℝ (Fin 2)}
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hF_side : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) F)
    (hF_circ : F ∉ T.circumsphere)
    (ha : Real.sin (∠ F (T.points 2) (T.points 0)) / Real.sin (∠ F (T.points 1) (T.points 0)) =
      lamB / lamC)
    (hb : Real.sin (∠ F (T.points 0) (T.points 1)) / Real.sin (∠ F (T.points 2) (T.points 1)) =
      lamC / lamA)
    (hc : Real.sin (∠ F (T.points 1) (T.points 2)) / Real.sin (∠ F (T.points 0) (T.points 2)) =
      lamA / lamB) :
    HasTripolarCoords (T.points 0) (T.points 1) (T.points 2)
      (isogonalConjugate (triangle_affineIndependent T) F) lamA lamB lamC := by
  have h := triangle_affineIndependent T
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  set F' := isogonalConjugate h F
  have hF'_side : NotOnSidelines A B C F' := notOnSidelines_isogonalConjugate T hF_side hF_circ
  have hF'_circ : F' ∉ T.circumsphere := not_mem_circumsphere_isogonalConjugate T hF_side hF_circ
  have hF'_inv : isogonalConjugate h F' = F := isogonalConjugate_isogonalConjugate T hF_side hF_circ
  have ⟨hF'A, hF'B, hF'C⟩ := ne_vertices_of_notOnSidelines hF'_side
  obtain ⟨hsinA_F, hsinB_F, hsinC_F⟩ := sin_angle_isogonalConjugate T hF_side hF_circ
  obtain ⟨hsinA_F', hsinB_F', hsinC_F'⟩ := sin_angle_isogonalConjugate T hF'_side hF'_circ
  rw [hF'_inv] at hsinA_F' hsinB_F' hsinC_F'
  have ⟨hncBC, hncCA, hncAB⟩ := not_collinear_of_notOnSidelines h hF_side
  have hs_FBA : Real.sin (∠ F B A) ≠ 0 :=
    (sin_pos_of_not_collinear <| by
      rwa [show ({F, B, A} : Set (EuclideanSpace ℝ (Fin 2))) = {F, A, B} by
        ext x; simp [or_comm]]).ne'
  have hs_FCB : Real.sin (∠ F C B) ≠ 0 :=
    (sin_pos_of_not_collinear <| by
      rwa [show ({F, C, B} : Set (EuclideanSpace ℝ (Fin 2))) = {F, B, C} by
        ext x; simp [or_comm]]).ne'
  have hs_FAC : Real.sin (∠ F A C) ≠ 0 :=
    (sin_pos_of_not_collinear <| by
      rwa [show ({F, A, C} : Set (EuclideanSpace ℝ (Fin 2))) = {F, C, A} by
        ext x; simp [or_comm]]).ne'
  have hlaw_AC : Real.sin (∠ A C F') * dist C F' = Real.sin (∠ F' A C) * dist F' A :=
    law_sin A C F'
  have hlaw_BC : Real.sin (∠ C B F') * dist B F' = Real.sin (∠ F' C B) * dist F' C :=
    law_sin C B F'
  have hlaw_AB : Real.sin (∠ A B F') * dist B F' = Real.sin (∠ F' A B) * dist F' A :=
    law_sin A B F'
  have heq_CB : dist B F' * lamC = dist C F' * lamB := by
    have h1 : Real.sin (∠ C B F') = Real.sin (∠ F B A) := hsinB_F
    have h2 : Real.sin (∠ F' C B) = Real.sin (∠ F C A) := by
      have h2' := hsinC_F'.symm
      rw [angle_comm (T.points 0) (T.points 2) F] at h2'
      exact h2'
    rw [h1, h2, dist_comm F' C] at hlaw_BC
    have hsin_ratio : Real.sin (∠ F C A) = (lamB / lamC) * Real.sin (∠ F B A) :=
      (div_eq_iff hs_FBA).mp ha
    rw [hsin_ratio] at hlaw_BC
    have hmul : Real.sin (∠ F B A) * (dist B F' * lamC) =
        Real.sin (∠ F B A) * (dist C F' * lamB) := by
      calc
        Real.sin (∠ F B A) * (dist B F' * lamC)
          = (Real.sin (∠ F B A) * dist B F') * lamC := by ring
        _ = (lamB / lamC * Real.sin (∠ F B A) * dist C F') * lamC := by rw [hlaw_BC]
        _ = Real.sin (∠ F B A) * (dist C F' * lamB) := by field_simp [hlamC.ne']
    exact mul_left_cancel₀ hs_FBA hmul
  have heq_CA : dist C F' * lamA = dist A F' * lamC := by
    have h1 : Real.sin (∠ A C F') = Real.sin (∠ F C B) := hsinC_F
    have h2 : Real.sin (∠ F' A C) = Real.sin (∠ F A B) := by
      have h2' := hsinA_F'.symm
      rw [angle_comm (T.points 1) (T.points 0) F] at h2'
      exact h2'
    rw [h1, h2, dist_comm F' A] at hlaw_AC
    have hsin_ratio : Real.sin (∠ F A B) = (lamC / lamA) * Real.sin (∠ F C B) :=
      (div_eq_iff hs_FCB).mp hb
    rw [hsin_ratio] at hlaw_AC
    have hmul : Real.sin (∠ F C B) * (dist C F' * lamA) =
        Real.sin (∠ F C B) * (dist A F' * lamC) := by
      calc
        Real.sin (∠ F C B) * (dist C F' * lamA)
          = (Real.sin (∠ F C B) * dist C F') * lamA := by ring
        _ = (lamC / lamA * Real.sin (∠ F C B) * dist A F') * lamA := by rw [hlaw_AC]
        _ = Real.sin (∠ F C B) * (dist A F' * lamC) := by field_simp [hlamA.ne']
    exact mul_left_cancel₀ hs_FCB hmul
  have heq_BA : dist B F' * lamA = dist A F' * lamB := by
    have h1 : Real.sin (∠ A B F') = Real.sin (∠ F B C) := by
      have h1' := hsinB_F'.symm
      rw [angle_comm (T.points 2) (T.points 1) F, angle_comm F' (T.points 1) (T.points 0)] at h1'
      exact h1'
    have h2 : Real.sin (∠ F' A B) = Real.sin (∠ F A C) := by
      have h2' := hsinA_F
      rw [angle_comm (T.points 1) (T.points 0) (isogonalConjugate h F)] at h2'
      exact h2'
    rw [h1, h2, dist_comm F' A] at hlaw_AB
    have hsin_ratio : Real.sin (∠ F B C) = (lamA / lamB) * Real.sin (∠ F A C) :=
      (div_eq_iff hs_FAC).mp hc
    rw [hsin_ratio] at hlaw_AB
    have hmul : Real.sin (∠ F A C) * (dist B F' * lamA) =
        Real.sin (∠ F A C) * (dist A F' * lamB) := by
      calc
        Real.sin (∠ F A C) * (dist B F' * lamA)
          = ((lamA / lamB * Real.sin (∠ F A C) * dist B F') / (lamA / lamB)) * lamA := by
              field_simp [hlamA.ne', hlamB.ne']
        _ = ((Real.sin (∠ F A C) * dist A F') / (lamA / lamB)) * lamA := by rw [hlaw_AB]
        _ = Real.sin (∠ F A C) * (dist A F' * lamB) := by field_simp [hlamA.ne', hlamB.ne']
    exact mul_left_cancel₀ hs_FAC hmul
  have hrAB : dist A F' / lamA = dist B F' / lamB := by
    rw [div_eq_div_iff hlamA.ne' hlamB.ne']; exact heq_BA.symm
  have hrBC : dist B F' / lamB = dist C F' / lamC := by
    rw [div_eq_div_iff hlamB.ne' hlamC.ne']; exact heq_CB
  have hrCA : dist C F' / lamC = dist A F' / lamA := by
    rw [div_eq_div_iff hlamC.ne' hlamA.ne']; exact heq_CA
  refine ⟨(dist A F' / lamA + dist B F' / lamB + dist C F' / lamC) / 3, by
      have dA : 0 < dist A F' := dist_pos.mpr hF'A.symm
      have dB : 0 < dist B F' := dist_pos.mpr hF'B.symm
      have dC : 0 < dist C F' := dist_pos.mpr hF'C.symm
      positivity, ?_, ?_, ?_⟩
  · change dist A F' = (dist A F' / lamA + dist B F' / lamB + dist C F' / lamC) / 3 * lamA
    rw [← hrAB, hrCA]; field_simp [hlamA.ne']; ring
  · change dist B F' = (dist A F' / lamA + dist B F' / lamB + dist C F' / lamC) / 3 * lamB
    rw [hrAB, ← hrBC]; field_simp [hlamB.ne']; ring
  · change dist C F' = (dist A F' / lamA + dist B F' / lamB + dist C F' / lamC) / 3 * lamC
    rw [← hrCA, hrBC]; field_simp [hlamC.ne']; ring

/-- Interior specialization of `hasTripolarCoords_isogonalConjugate_of_sin_angle_div_eq`. -/
theorem hasTripolarCoords_isogonalConjugate_of_mem_interior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {F : EuclideanSpace ℝ (Fin 2)}
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hF : F ∈ T.interior)
    (ha : Real.sin (∠ F (T.points 2) (T.points 0)) / Real.sin (∠ F (T.points 1) (T.points 0)) =
      lamB / lamC)
    (hb : Real.sin (∠ F (T.points 0) (T.points 1)) / Real.sin (∠ F (T.points 2) (T.points 1)) =
      lamC / lamA)
    (hc : Real.sin (∠ F (T.points 1) (T.points 2)) / Real.sin (∠ F (T.points 0) (T.points 2)) =
      lamA / lamB) :
    HasTripolarCoords (T.points 0) (T.points 1) (T.points 2)
      (isogonalConjugate (triangle_affineIndependent T) F) lamA lamB lamC := by
  have ⟨hs, hcirc⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hF
  exact hasTripolarCoords_isogonalConjugate_of_sin_angle_div_eq
    T hlamA hlamB hlamC hs hcirc ha hb hc

/-- Converse direction of the Snell–Fagnano tripolar lemma: if `Q` lies off all sidelines and off
`T.circumsphere` and has tripolar coordinates `(lamA : lamB : lamC)` (`lamA, lamB, lamC > 0`),
then `F = isogonalConjugate (triangle_affineIndependent T) Q` satisfies the three sine-ratio
laws. -/
theorem sin_angle_div_eq_of_hasTripolarCoords
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {Q : EuclideanSpace ℝ (Fin 2)}
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hQ_side : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) Q)
    (hQ_circ : Q ∉ T.circumsphere)
    (hQ : HasTripolarCoords (T.points 0) (T.points 1) (T.points 2) Q lamA lamB lamC) :
    let F := isogonalConjugate (triangle_affineIndependent T) Q
    Real.sin (∠ F (T.points 2) (T.points 0)) / Real.sin (∠ F (T.points 1) (T.points 0)) =
        lamB / lamC ∧
      Real.sin (∠ F (T.points 0) (T.points 1)) / Real.sin (∠ F (T.points 2) (T.points 1)) =
        lamC / lamA ∧
      Real.sin (∠ F (T.points 1) (T.points 2)) / Real.sin (∠ F (T.points 0) (T.points 2)) =
        lamA / lamB := by
  have h := triangle_affineIndependent T
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  set F := isogonalConjugate h Q
  obtain ⟨s, hs_pos, hQA, hQB, hQC⟩ := hQ
  have hF_side : NotOnSidelines A B C F := notOnSidelines_isogonalConjugate T hQ_side hQ_circ
  have hF_circ : F ∉ T.circumsphere := not_mem_circumsphere_isogonalConjugate T hQ_side hQ_circ
  have hF_inv : isogonalConjugate h F = Q := isogonalConjugate_isogonalConjugate T hQ_side hQ_circ
  obtain ⟨hsinA_Q, hsinB_Q, hsinC_Q⟩ := sin_angle_isogonalConjugate T hQ_side hQ_circ
  obtain ⟨hsinA_F, hsinB_F, hsinC_F⟩ := sin_angle_isogonalConjugate T hF_side hF_circ
  rw [hF_inv] at hsinA_F hsinB_F hsinC_F
  change Real.sin (∠ B A Q) = Real.sin (∠ F A C) at hsinA_F
  change Real.sin (∠ C B Q) = Real.sin (∠ F B A) at hsinB_F
  change Real.sin (∠ A C Q) = Real.sin (∠ F C B) at hsinC_F
  change Real.sin (∠ B A F) = Real.sin (∠ Q A C) at hsinA_Q
  change Real.sin (∠ C B F) = Real.sin (∠ Q B A) at hsinB_Q
  change Real.sin (∠ A C F) = Real.sin (∠ Q C B) at hsinC_Q
  have ⟨hncBC, hncCA, hncAB⟩ := not_collinear_of_notOnSidelines h hF_side
  have hs_FBA : Real.sin (∠ F B A) ≠ 0 :=
    (sin_pos_of_not_collinear <| by
      rwa [show ({F, B, A} : Set (EuclideanSpace ℝ (Fin 2))) = {F, A, B} by
        ext x; simp [or_comm]]).ne'
  have hs_FCB : Real.sin (∠ F C B) ≠ 0 :=
    (sin_pos_of_not_collinear <| by
      rwa [show ({F, C, B} : Set (EuclideanSpace ℝ (Fin 2))) = {F, B, C} by
        ext x; simp [or_comm]]).ne'
  have hs_FAC : Real.sin (∠ F A C) ≠ 0 :=
    (sin_pos_of_not_collinear <| by
      rwa [show ({F, A, C} : Set (EuclideanSpace ℝ (Fin 2))) = {F, C, A} by
        ext x; simp [or_comm]]).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hlaw := law_sin C B Q
    have h1 : Real.sin (∠ C B Q) = Real.sin (∠ F B A) := hsinB_F
    have h2 : Real.sin (∠ Q C B) = Real.sin (∠ F C A) := by
      rw [← hsinC_Q, angle_comm A C F]
    rw [h1, h2, hQB, dist_comm Q C, hQC] at hlaw
    have hmul : s * (Real.sin (∠ F C A) * lamC) = s * (Real.sin (∠ F B A) * lamB) := by
      calc
        s * (Real.sin (∠ F C A) * lamC)
          = Real.sin (∠ F C A) * (s * lamC) := by ring
        _ = Real.sin (∠ F B A) * (s * lamB) := hlaw.symm
        _ = s * (Real.sin (∠ F B A) * lamB) := by ring
    have heq := (mul_left_cancel₀ hs_pos.ne' hmul).symm
    change Real.sin (∠ F C A) / Real.sin (∠ F B A) = lamB / lamC
    rw [div_eq_div_iff hs_FBA hlamC.ne']
    linarith [heq]
  · have hlaw := law_sin A C Q
    have h1 : Real.sin (∠ A C Q) = Real.sin (∠ F C B) := hsinC_F
    have h2 : Real.sin (∠ Q A C) = Real.sin (∠ F A B) := by
      rw [← hsinA_Q, angle_comm B A F]
    rw [h1, h2, hQC, dist_comm Q A, hQA] at hlaw
    have hmul : s * (Real.sin (∠ F A B) * lamA) = s * (Real.sin (∠ F C B) * lamC) := by
      calc
        s * (Real.sin (∠ F A B) * lamA)
          = Real.sin (∠ F A B) * (s * lamA) := by ring
        _ = Real.sin (∠ F C B) * (s * lamC) := hlaw.symm
        _ = s * (Real.sin (∠ F C B) * lamC) := by ring
    have heq := (mul_left_cancel₀ hs_pos.ne' hmul).symm
    change Real.sin (∠ F A B) / Real.sin (∠ F C B) = lamC / lamA
    rw [div_eq_div_iff hs_FCB hlamA.ne']
    linarith [heq]
  · have hlaw := law_sin B A Q
    have h1 : Real.sin (∠ B A Q) = Real.sin (∠ F A C) := hsinA_F
    have h2 : Real.sin (∠ Q B A) = Real.sin (∠ F B C) := by
      rw [← hsinB_Q, angle_comm C B F]
    rw [h1, h2, hQA, dist_comm Q B, hQB] at hlaw
    have hmul : s * (Real.sin (∠ F B C) * lamB) = s * (Real.sin (∠ F A C) * lamA) := by
      calc
        s * (Real.sin (∠ F B C) * lamB)
          = Real.sin (∠ F B C) * (s * lamB) := by ring
        _ = Real.sin (∠ F A C) * (s * lamA) := hlaw.symm
        _ = s * (Real.sin (∠ F A C) * lamA) := by ring
    have heq := (mul_left_cancel₀ hs_pos.ne' hmul).symm
    change Real.sin (∠ F B C) / Real.sin (∠ F A C) = lamA / lamB
    rw [div_eq_div_iff hs_FAC hlamB.ne']
    linarith [heq]

/-- Pointwise equivalence off the sidelines and circumsphere between the Snell–Fagnano sine-ratio
laws at `F` and tripolar coordinates `(lamA : lamB : lamC)` at `isogonalConjugate h F`. -/
theorem hasTripolarCoords_isogonalConjugate_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {F : EuclideanSpace ℝ (Fin 2)}
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hF_side : NotOnSidelines (T.points 0) (T.points 1) (T.points 2) F)
    (hF_circ : F ∉ T.circumsphere) :
    HasTripolarCoords (T.points 0) (T.points 1) (T.points 2)
        (isogonalConjugate (triangle_affineIndependent T) F) lamA lamB lamC ↔
      (Real.sin (∠ F (T.points 2) (T.points 0)) / Real.sin (∠ F (T.points 1) (T.points 0)) =
          lamB / lamC ∧
        Real.sin (∠ F (T.points 0) (T.points 1)) / Real.sin (∠ F (T.points 2) (T.points 1)) =
          lamC / lamA ∧
        Real.sin (∠ F (T.points 1) (T.points 2)) / Real.sin (∠ F (T.points 0) (T.points 2)) =
          lamA / lamB) := by
  constructor
  · intro htri
    have hF'_side := notOnSidelines_isogonalConjugate T hF_side hF_circ
    have hF'_circ := not_mem_circumsphere_isogonalConjugate T hF_side hF_circ
    have hconv := sin_angle_div_eq_of_hasTripolarCoords T hlamA hlamB hlamC hF'_side hF'_circ htri
    rwa [isogonalConjugate_isogonalConjugate T hF_side hF_circ] at hconv
  · rintro ⟨ha, hb, hc⟩
    exact hasTripolarCoords_isogonalConjugate_of_sin_angle_div_eq T hlamA hlamB hlamC
      hF_side hF_circ ha hb hc

/-- Interior existence equivalence: for positive weights `(lamA, lamB, lamC)`, there exists an
interior point `F ∈ T.interior` satisfying the Snell–Fagnano sine-ratio laws if and only if there
exists an interior point `Q ∈ T.interior` with tripolar coordinates `(lamA : lamB : lamC)`. -/
theorem exists_mem_interior_sin_angle_div_eq_iff_tripolar
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC) :
    (∃ F ∈ T.interior,
        Real.sin (∠ F (T.points 2) (T.points 0)) / Real.sin (∠ F (T.points 1) (T.points 0)) =
            lamB / lamC ∧
          Real.sin (∠ F (T.points 0) (T.points 1)) / Real.sin (∠ F (T.points 2) (T.points 1)) =
            lamC / lamA ∧
          Real.sin (∠ F (T.points 1) (T.points 2)) / Real.sin (∠ F (T.points 0) (T.points 2)) =
            lamA / lamB) ↔
      ∃ Q ∈ T.interior, HasTripolarCoords (T.points 0) (T.points 1) (T.points 2) Q
        lamA lamB lamC := by
  constructor
  · rintro ⟨F, hF, ha, hb, hc⟩
    exact ⟨isogonalConjugate (triangle_affineIndependent T) F,
      isogonalConjugate_mem_interior T hF,
      hasTripolarCoords_isogonalConjugate_of_mem_interior T hlamA hlamB hlamC hF ha hb hc⟩
  · rintro ⟨Q, hQ, htri⟩
    have ⟨hsQ, hcQ⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hQ
    exact ⟨isogonalConjugate (triangle_affineIndependent T) Q,
      isogonalConjugate_mem_interior T hQ,
      sin_angle_div_eq_of_hasTripolarCoords T hlamA hlamB hlamC hsQ hcQ htri⟩

/-- Concrete non-equilateral acute-triangle witness for the Snell–Fagnano tripolar lemma at
equal weights `(1, 1, 1)`: on `((0, 0), (4, 0), (1, 3))`, both `T.circumcenter` and
`T.orthocenter` lie in `T.interior`, `isogonalConjugate h T.circumcenter = T.orthocenter`, and
`T.orthocenter` satisfies all three equal-weight sine-ratio laws (`= 1`). -/
theorem orthocenter_sin_angle_div_eq_one_acuteWitness :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      T.orthocenter ≠ T.circumcenter ∧
      T.orthocenter ∈ T.interior ∧ T.circumcenter ∈ T.interior ∧
      HasTripolarCoords (T.points 0) (T.points 1) (T.points 2) T.circumcenter 1 1 1 ∧
      Real.sin (∠ T.orthocenter (T.points 2) (T.points 0)) /
          Real.sin (∠ T.orthocenter (T.points 1) (T.points 0)) = 1 ∧
      Real.sin (∠ T.orthocenter (T.points 0) (T.points 1)) /
          Real.sin (∠ T.orthocenter (T.points 2) (T.points 1)) = 1 ∧
      Real.sin (∠ T.orthocenter (T.points 1) (T.points 2)) /
          Real.sin (∠ T.orthocenter (T.points 0) (T.points 2)) = 1 := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]; norm_num [A, B, C]
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![A, B, C], hind⟩
  have h := triangle_affineIndependent T
  have hsA : innerFactorA A B C = 4 := by
    rw [innerFactorA_apply, fin2_inner_eq]; norm_num [A, B, C]
  have hsB : innerFactorB A B C = 12 := by
    rw [innerFactorB_apply, fin2_inner_eq]; norm_num [A, B, C]
  have hsC : innerFactorC A B C = 6 := by
    rw [innerFactorC_apply, fin2_inner_eq]; norm_num [A, B, C]
  have ha2 : ‖B -ᵥ C‖ ^ 2 = 18 := by
    rw [vsub_eq_sub, fin2_norm_sq_eq]; norm_num [B, C]
  have hb2 : ‖C -ᵥ A‖ ^ 2 = 10 := by
    rw [vsub_eq_sub, fin2_norm_sq_eq]; norm_num [C, A]
  have hc2 : ‖A -ᵥ B‖ ^ 2 = 16 := by
    rw [vsub_eq_sub, fin2_norm_sq_eq]; norm_num [A, B]
  have hO_int : T.circumcenter ∈ T.interior := by
    rw [mem_interior_iff_orthBaryCoord_pos T, ← baryCircumcenter_eq_circumcenter T,
      baryCircumcenter_def]
    have hbO : baryPoint (T.points 0) (T.points 1) (T.points 2)
          (‖T.points 1 -ᵥ T.points 2‖ ^ 2 *
            innerFactorA (T.points 0) (T.points 1) (T.points 2))
          (‖T.points 2 -ᵥ T.points 0‖ ^ 2 *
            innerFactorB (T.points 0) (T.points 1) (T.points 2))
          (‖T.points 0 -ᵥ T.points 1‖ ^ 2 *
            innerFactorC (T.points 0) (T.points 1) (T.points 2)) =
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          (18 * 4) (10 * 12) (16 * 6) := by
      change baryPoint A B C (‖B -ᵥ C‖ ^ 2 * innerFactorA A B C)
          (‖C -ᵥ A‖ ^ 2 * innerFactorB A B C) (‖A -ᵥ B‖ ^ 2 * innerFactorC A B C) =
        baryPoint A B C (18 * 4) (10 * 12) (16 * 6)
      rw [ha2, hb2, hc2, hsA, hsB, hsC]
    rw [hbO, orthBaryCoord_baryPoint h (by norm_num),
      orthBaryCoord_baryPoint h (by norm_num),
      orthBaryCoord_baryPoint h (by norm_num)]
    simp only [baryWeights_zero, baryWeights_one, baryWeights_two]
    norm_num
  have hH_int : T.orthocenter ∈ T.interior := by
    rw [← isogonalConjugate_circumcenter T]
    exact isogonalConjugate_mem_interior T hO_int
  have hHO : T.orthocenter ≠ T.circumcenter := by
    intro heq
    have hH_b0 : orthBaryCoord h 0 T.orthocenter = 1 / 2 := by
      rw [← baryOrthocenter_eq_orthocenter T, baryOrthocenter_def]
      have hbH : baryPoint (T.points 0) (T.points 1) (T.points 2)
            (innerFactorB (T.points 0) (T.points 1) (T.points 2) *
              innerFactorC (T.points 0) (T.points 1) (T.points 2))
            (innerFactorC (T.points 0) (T.points 1) (T.points 2) *
              innerFactorA (T.points 0) (T.points 1) (T.points 2))
            (innerFactorA (T.points 0) (T.points 1) (T.points 2) *
              innerFactorB (T.points 0) (T.points 1) (T.points 2)) =
          baryPoint (T.points 0) (T.points 1) (T.points 2) (12 * 6) (6 * 4) (4 * 12) := by
        change baryPoint A B C (innerFactorB A B C * innerFactorC A B C)
            (innerFactorC A B C * innerFactorA A B C) (innerFactorA A B C * innerFactorB A B C) =
          baryPoint A B C (12 * 6) (6 * 4) (4 * 12)
        rw [hsA, hsB, hsC]
      rw [hbH, orthBaryCoord_baryPoint h (by norm_num)]
      simp only [baryWeights_zero]
      norm_num
    have hO_b0 : orthBaryCoord h 0 T.circumcenter = 1 / 4 := by
      rw [← baryCircumcenter_eq_circumcenter T, baryCircumcenter_def]
      have hbO : baryPoint (T.points 0) (T.points 1) (T.points 2)
            (‖T.points 1 -ᵥ T.points 2‖ ^ 2 *
              innerFactorA (T.points 0) (T.points 1) (T.points 2))
            (‖T.points 2 -ᵥ T.points 0‖ ^ 2 *
              innerFactorB (T.points 0) (T.points 1) (T.points 2))
            (‖T.points 0 -ᵥ T.points 1‖ ^ 2 *
              innerFactorC (T.points 0) (T.points 1) (T.points 2)) =
          baryPoint (T.points 0) (T.points 1) (T.points 2)
            (18 * 4) (10 * 12) (16 * 6) := by
        change baryPoint A B C (‖B -ᵥ C‖ ^ 2 * innerFactorA A B C)
            (‖C -ᵥ A‖ ^ 2 * innerFactorB A B C) (‖A -ᵥ B‖ ^ 2 * innerFactorC A B C) =
          baryPoint A B C (18 * 4) (10 * 12) (16 * 6)
        rw [ha2, hb2, hc2, hsA, hsB, hsC]
      rw [hbO, orthBaryCoord_baryPoint h (by norm_num)]
      simp only [baryWeights_zero]
      norm_num
    rw [heq] at hH_b0; linarith
  have hO_tri : HasTripolarCoords (T.points 0) (T.points 1) (T.points 2) T.circumcenter 1 1 1 := by
    refine ⟨T.circumradius, T.circumradius_pos, ?_, ?_, ?_⟩
    · rw [T.dist_circumcenter_eq_circumradius 0, mul_one]
    · rw [T.dist_circumcenter_eq_circumradius 1, mul_one]
    · rw [T.dist_circumcenter_eq_circumradius 2, mul_one]
  have ⟨hsO, hcO⟩ := notOnSidelines_and_not_mem_circumsphere_of_mem_interior T hO_int
  have hsins := sin_angle_div_eq_of_hasTripolarCoords T one_pos one_pos one_pos hsO hcO hO_tri
  rw [isogonalConjugate_circumcenter T, div_self one_ne_zero] at hsins
  exact ⟨T, hHO, hH_int, hO_int, hO_tri, hsins⟩

end IsogonalFagnano

end Papers.arxiv_2512_02236
