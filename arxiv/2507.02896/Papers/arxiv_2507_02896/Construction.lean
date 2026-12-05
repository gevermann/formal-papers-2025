module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nathanael Chang, "Dissecting Circles
   to Prove a Square: A Novel Geometric Proof of the Pythagorean Theorem Using Circular Segments
   and Area Decomposition", arXiv:2507.02896 (v1), https://arxiv.org/abs/2507.02896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Geometry.Euclidean.Triangle

import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Circle Construction, Angle Chase, Segment Lengths, and Similarity for `arXiv:2507.02896v1`

This module formalizes the Euclidean geometric construction for arbitrary points
`A B C : EuclideanSpace ℝ (Fin 2)` in Sections 2, 3, 4, and 7.2 ("Another Method") of
Luca Nathanael Chang's preprint `arXiv:2507.02896v1`.

## Main declarations

* `pointD`, `pointE`, `pointF`: midpoints of `AB`, `AC`, `BC`.
* `circleD`, `circleE`, `circleF`: diameter spheres on `AB`, `AC`, `BC`.
* `pointG`, `pointH`, `pointJ`: altitude foot `G` from `C` to line `AB`, and altitude feet
  `H`, `J` from `G` to lines `CA`, `CB`.
* `theta`: angle `∠ C A B`.
* Section 2 construction properties: `inner_A_C_B_eq_zero`, `dist_A_B_pos`,
  `not_collinear_ABC`, `affineIndependent_ABC`, `pointC_mem_circleD`, `pointG_mem_line_AB`,
  `pointG_param_eq`, `one_sub_pointG_param_eq`, `sbtw_A_pointG_B`, `pointG_ne_A`,
  `pointG_ne_B`, `pointG_ne_C`, `inner_C_sub_G_B_sub_A_eq_zero`, `angle_A_G_C_eq_pi_div_two`,
  `angle_B_G_C_eq_pi_div_two`, `pointG_mem_circleE`, `pointG_mem_circleF`,
  `thales_of_mem_circleE_circleF`, `mem_circleE_inter_circleF_iff`, and radius/distance
  identities.
* Section 3 angle chase: `theta_pos`, `theta_lt_pi_div_two`, `theta_le_pi_div_four`,
  `angle_E_A_G_eq_theta`, `angle_E_G_A_eq_theta`, `angle_C_B_G_eq`, `angle_F_B_G_eq`,
  `angle_F_G_B_eq`, `angle_B_F_G_eq_two_theta`, `angle_C_F_G_eq_pi_sub_two_theta`,
  `angle_A_E_G_eq_pi_sub_two_theta`, `angle_C_E_G_eq_two_theta`, `angle_C_D_B_eq_two_theta`,
  and `angle_C_D_A_eq_pi_sub_two_theta`.
* Section 4 trigonometric segment lengths: `cos_theta_eq`, `sin_theta_eq`, `sin_two_theta_eq`,
  `sbtw_C_pointH_A`, `sbtw_C_pointJ_B`, `inner_G_sub_H_A_sub_C_eq_zero`,
  `inner_G_sub_J_B_sub_C_eq_zero`, `dist_pointG_pointJ_eq_sin_two_theta_mul_dist`,
  `dist_pointG_pointJ_eq_trig`, `dist_pointG_pointH_eq_sin_two_theta_mul_dist`, and
  `dist_pointG_pointH_eq_trig`.
* Section 7.2 similarity method (without trigonometry): `triangle_AGC_similar_angles`,
  `triangle_CGB_similar_angles`, `dist_A_pointG_eq`, `dist_B_pointG_eq`, `dist_C_pointG_eq`,
  `dist_A_C_mul_dist_pointG_pointH_eq`, `dist_B_C_mul_dist_pointG_pointJ_eq`,
  `dist_pointG_pointH_eq_similarity`, `dist_pointG_pointJ_eq_similarity`, and the four triangle
  area formulas `area_CEG_eq`, `area_AEG_eq`, `area_CFG_eq`, `area_BFG_eq`.

## Source correspondence

* Section 2: construction of `pointD`, `pointE`, `pointF`,
  `circleD`, `circleE`, `circleF`, `pointG`, Thales' theorem, and radii.
* Section 3: angle chase for `theta`, triangles `AEG`, `BFG`, and central angles of `circleD`.
* Section 4: `cos θ`, `sin θ`, `sin (2 * θ)`, altitudes `pointH`, `pointJ`, and `GH`, `GJ`.
* Section 7.2: angle-angle similarity of `△ AGC`, `△ ACB`,
  `△ CGB`, non-trigonometric lengths `AG`, `BG`, `CG`, `GH`, `GJ`, and four triangle areas.

## Formalization Notes

None for the sections formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2507_02896

open EuclideanGeometry (Sphere planarCross)
open scoped EuclideanGeometry EuclideanSpace InnerProductSpace Real

/-! ### Core Construction Definitions (Section 2 & Section 4) -/

/-- Midpoint of the hypotenuse `AB`, center of `circleD A B`. -/
noncomputable def pointD (A B : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ A B

/-- Midpoint of leg `AC`, center of `circleE A C`. -/
noncomputable def pointE (A C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ A C

/-- Midpoint of leg `BC`, center of `circleF B C`. -/
noncomputable def pointF (B C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ B C

/-- Circle with diameter `AB`. -/
noncomputable def circleD (A B : EuclideanSpace ℝ (Fin 2)) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  Sphere.ofDiameter A B

/-- Circle with diameter `AC`. -/
noncomputable def circleE (A C : EuclideanSpace ℝ (Fin 2)) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  Sphere.ofDiameter A C

/-- Circle with diameter `BC`. -/
noncomputable def circleF (B C : EuclideanSpace ℝ (Fin 2)) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  Sphere.ofDiameter B C

/-- Foot of the altitude from `C` onto the line through `A` and `B`. -/
noncomputable def pointG (A B C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap A B (⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ)

/-- Foot of the altitude from `pointG A B C` onto the line through `C` and `A`. -/
noncomputable def pointH (A B C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap C A (⟪pointG A B C -ᵥ C, A -ᵥ C⟫_ℝ / ⟪A -ᵥ C, A -ᵥ C⟫_ℝ)

/-- Foot of the altitude from `pointG A B C` onto the line through `C` and `B`. -/
noncomputable def pointJ (A B C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap C B (⟪pointG A B C -ᵥ C, B -ᵥ C⟫_ℝ / ⟪B -ᵥ C, B -ᵥ C⟫_ℝ)

/-- Angle `∠ C A B` at vertex `A`. -/
noncomputable def theta (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∠ C A B

theorem pointD_def (A B : EuclideanSpace ℝ (Fin 2)) : pointD A B = midpoint ℝ A B := rfl

theorem pointE_def (A C : EuclideanSpace ℝ (Fin 2)) : pointE A C = midpoint ℝ A C := rfl

theorem pointF_def (B C : EuclideanSpace ℝ (Fin 2)) : pointF B C = midpoint ℝ B C := rfl

theorem circleD_def (A B : EuclideanSpace ℝ (Fin 2)) : circleD A B = Sphere.ofDiameter A B := rfl

theorem circleE_def (A C : EuclideanSpace ℝ (Fin 2)) : circleE A C = Sphere.ofDiameter A C := rfl

theorem circleF_def (B C : EuclideanSpace ℝ (Fin 2)) : circleF B C = Sphere.ofDiameter B C := rfl

theorem pointG_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    pointG A B C = AffineMap.lineMap A B (⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ) := rfl

theorem pointH_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    pointH A B C =
      AffineMap.lineMap C A (⟪pointG A B C -ᵥ C, A -ᵥ C⟫_ℝ / ⟪A -ᵥ C, A -ᵥ C⟫_ℝ) := rfl

theorem pointJ_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    pointJ A B C =
      AffineMap.lineMap C B (⟪pointG A B C -ᵥ C, B -ᵥ C⟫_ℝ / ⟪B -ᵥ C, B -ᵥ C⟫_ℝ) := rfl

theorem theta_def (A B C : EuclideanSpace ℝ (Fin 2)) : theta A B C = ∠ C A B := rfl

@[simp]
theorem circleD_center (A B : EuclideanSpace ℝ (Fin 2)) : (circleD A B).center = pointD A B := rfl

@[simp]
theorem circleD_radius (A B : EuclideanSpace ℝ (Fin 2)) : (circleD A B).radius = dist A B / 2 := rfl

@[simp]
theorem circleE_center (A C : EuclideanSpace ℝ (Fin 2)) : (circleE A C).center = pointE A C := rfl

@[simp]
theorem circleE_radius (A C : EuclideanSpace ℝ (Fin 2)) : (circleE A C).radius = dist A C / 2 := rfl

@[simp]
theorem circleF_center (B C : EuclideanSpace ℝ (Fin 2)) : (circleF B C).center = pointF B C := rfl

@[simp]
theorem circleF_radius (B C : EuclideanSpace ℝ (Fin 2)) : (circleF B C).radius = dist B C / 2 := rfl

/-! ### Private Algebraic & Geometric Helpers -/

private lemma inner_lineMap_perp (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    ⟪p₃ -ᵥ AffineMap.lineMap p₁ p₂ (⟪p₃ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ / ⟪p₂ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ),
      p₂ -ᵥ p₁⟫_ℝ = 0 := by
  rw [AffineMap.lineMap_apply]
  change ⟪p₃ - ((⟪p₃ - p₁, p₂ - p₁⟫_ℝ / ⟪p₂ - p₁, p₂ - p₁⟫_ℝ) • (p₂ - p₁) + p₁),
    p₂ - p₁⟫_ℝ = 0
  have hsub :
      p₃ - ((⟪p₃ - p₁, p₂ - p₁⟫_ℝ / ⟪p₂ - p₁, p₂ - p₁⟫_ℝ) • (p₂ - p₁) + p₁) =
        (p₃ - p₁) - (⟪p₃ - p₁, p₂ - p₁⟫_ℝ / ⟪p₂ - p₁, p₂ - p₁⟫_ℝ) • (p₂ - p₁) := by abel
  rw [hsub, inner_sub_left, real_inner_smul_left]
  by_cases h : ⟪p₂ - p₁, p₂ - p₁⟫_ℝ = 0
  · have hv : p₂ - p₁ = 0 := inner_self_eq_zero.mp h
    rw [hv, inner_zero_right, inner_zero_right, zero_div, zero_mul, sub_self]
  · rw [div_mul_cancel₀ _ h, sub_self]

private lemma angle_lineMap_perp_left (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    ∠ p₁ (AffineMap.lineMap p₁ p₂ (⟪p₃ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ / ⟪p₂ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ)) p₃ =
      π / 2 := by
  set t := ⟪p₃ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ / ⟪p₂ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ
  set q := AffineMap.lineMap p₁ p₂ t
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  have h1 : p₁ -ᵥ q = (-t) • (p₂ -ᵥ p₁) := by
    change p₁ - (t • (p₂ - p₁) + p₁) = (-t) • (p₂ - p₁)
    module
  have hperp : ⟪p₂ -ᵥ p₁, p₃ -ᵥ q⟫_ℝ = 0 :=
    (real_inner_comm (p₃ -ᵥ q) (p₂ -ᵥ p₁)).trans (inner_lineMap_perp p₁ p₂ p₃)
  rw [h1, real_inner_smul_left, hperp, mul_zero]

private lemma angle_lineMap_perp_right (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    ∠ p₂ (AffineMap.lineMap p₁ p₂ (⟪p₃ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ / ⟪p₂ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ)) p₃ =
      π / 2 := by
  set t := ⟪p₃ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ / ⟪p₂ -ᵥ p₁, p₂ -ᵥ p₁⟫_ℝ
  set q := AffineMap.lineMap p₁ p₂ t
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  have h2 : p₂ -ᵥ q = (1 - t) • (p₂ -ᵥ p₁) := by
    change p₂ - (t • (p₂ - p₁) + p₁) = (1 - t) • (p₂ - p₁)
    module
  have hperp : ⟪p₂ -ᵥ p₁, p₃ -ᵥ q⟫_ℝ = 0 :=
    (real_inner_comm (p₃ -ᵥ q) (p₂ -ᵥ p₁)).trans (inner_lineMap_perp p₁ p₂ p₃)
  rw [h2, real_inner_smul_left, hperp, mul_zero]

private lemma inner_self_eq_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x -ᵥ y, x -ᵥ y⟫_ℝ = dist y x ^ 2 := by
  rw [real_inner_self_eq_norm_sq, dist_eq_norm_vsub']

private lemma inner_leg_hyp_eq_dist_sq {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_perp : ⟪A -ᵥ C, B -ᵥ C⟫_ℝ = 0) :
    ⟪C -ᵥ A, B -ᵥ A⟫_ℝ = dist A C ^ 2 := by
  have hdiff : B -ᵥ A = (B -ᵥ C) - (A -ᵥ C) := by
    change B - A = (B - C) - (A - C); abel
  have hca : C -ᵥ A = -(A -ᵥ C) := by
    change C - A = -(A - C); abel
  rw [hdiff, hca, inner_neg_left, inner_sub_right, h_perp, zero_sub, neg_neg,
    inner_self_eq_dist_sq, dist_comm]

private lemma inner_hyp_sub_leg_eq_dist_sq {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_perp : ⟪A -ᵥ C, B -ᵥ C⟫_ℝ = 0) :
    ⟪B -ᵥ A, B -ᵥ A⟫_ℝ - ⟪C -ᵥ A, B -ᵥ A⟫_ℝ = dist B C ^ 2 := by
  have h1 : (B -ᵥ A) - (C -ᵥ A) = B -ᵥ C := by
    change (B - A) - (C - A) = B - C; abel
  have h2 : ⟪B -ᵥ C, B -ᵥ A⟫_ℝ = ⟪-(C -ᵥ B), -(A -ᵥ B)⟫_ℝ := by
    congr 1
    · change B - C = -(C - B); abel
    · change B - A = -(A - B); abel
  rw [← inner_sub_left, h1, h2, inner_neg_neg,
    inner_leg_hyp_eq_dist_sq ((real_inner_comm (A -ᵥ C) (B -ᵥ C)).trans h_perp), dist_comm]

private lemma abs_planarCross_of_inner_eq_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪u, v⟫_ℝ = 0) :
    |planarCross u v| = ‖u‖ * ‖v‖ := by
  have hsq : |planarCross u v| ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs]
    have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq u v
    rw [h] at hlag
    nlinarith [hlag]
  exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma dist_sub_lineMap_mul_dist {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h_perp : ⟪p₃ -ᵥ AffineMap.lineMap p₁ p₂ t, p₂ -ᵥ p₁⟫_ℝ = 0) :
    dist p₃ (AffineMap.lineMap p₁ p₂ t) * dist p₁ p₂ =
      |planarCross (p₃ -ᵥ p₁) (p₂ -ᵥ p₁)| := by
  set q := AffineMap.lineMap p₁ p₂ t
  have hq : p₃ -ᵥ q = (p₃ -ᵥ p₁) - t • (p₂ -ᵥ p₁) := by
    change p₃ - (t • (p₂ - p₁) + p₁) = (p₃ - p₁) - t • (p₂ - p₁); abel
  rw [dist_eq_norm_vsub _ p₃ q, dist_comm p₁ p₂, dist_eq_norm_vsub _ p₂ p₁,
    ← abs_planarCross_of_inner_eq_zero h_perp, hq,
    EuclideanGeometry.planarCross_sub_left, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_self, mul_zero, sub_zero]

private lemma dist_lineMap_of_nonneg (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    dist p₁ (AffineMap.lineMap p₁ p₂ t) = t * dist p₁ p₂ := by
  rw [AffineMap.lineMap_apply, dist_comm, dist_eq_norm_vsub _, vadd_vsub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ht, dist_comm, dist_eq_norm_vsub _ p₂ p₁]

private lemma sin_angle_midpoint_foot {A C G H E : EuclideanSpace ℝ (Fin 2)} {s theta2 : ℝ}
    (hE : E = midpoint ℝ C A) (hH : H = AffineMap.lineMap C A s)
    (hperp : ⟪G -ᵥ H, A -ᵥ C⟫_ℝ = 0)
    (h_ang_A : ∠ A E G = π - theta2) (h_ang_C : ∠ C E G = theta2)
    (h_sin_pos : Real.sin (π - theta2) = Real.sin theta2) :
    Real.sin (∠ H E G) = Real.sin theta2 := by
  have hE_def : E = (1 / 2 : ℝ) • (A - C) + C := by
    rw [hE, midpoint_eq_smul_add, smul_add]
    change (2 : ℝ)⁻¹ • C + (2 : ℝ)⁻¹ • A = (1 / 2 : ℝ) • (A - C) + C
    module
  have h_vec : H -ᵥ E = (s - 1 / 2) • (A -ᵥ C) := by
    rw [hH, AffineMap.lineMap_apply]
    change s • (A - C) + C - E = (s - 1 / 2) • (A - C)
    rw [hE_def]
    module
  have hCE : C -ᵥ E = (-(1 / 2 : ℝ)) • (A -ᵥ C) := by
    change C - E = (-(1 / 2 : ℝ)) • (A - C)
    rw [hE_def]
    module
  have hAE_vec : A -ᵥ E = (1 / 2 : ℝ) • (A -ᵥ C) := by
    change A - E = (1 / 2 : ℝ) • (A - C)
    rw [hE_def]
    module
  rcases lt_trichotomy s (1 / 2) with hs | rfl | hs
  · have h_ray : (2 * (1 / 2 - s)) • (C -ᵥ E) = H -ᵥ E := by
      rw [h_vec, hCE, smul_smul]
      congr 1
      ring
    rw [EuclideanGeometry.angle_comm,
      EuclideanGeometry.angle_smul_right_of_pos G (by linarith) h_ray,
      EuclideanGeometry.angle_comm, h_ang_C]
  · have hHE : H = E := eq_of_vsub_eq_zero (by rw [h_vec, sub_self, zero_smul])
    have hAEG : ∠ A E G = π / 2 := by
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      have hperp' : ⟪A -ᵥ C, G -ᵥ E⟫_ℝ = 0 := by
        rw [← hHE]
        exact (real_inner_comm (G -ᵥ H) (A -ᵥ C)).trans hperp
      rw [hAE_vec, real_inner_smul_left, hperp', mul_zero]
    have h_th : theta2 = π / 2 := by linarith [h_ang_A, hAEG]
    rw [hHE, EuclideanGeometry.angle_self_left, h_th]
  · have h_ray : (2 * (s - 1 / 2)) • (A -ᵥ E) = H -ᵥ E := by
      rw [h_vec, hAE_vec, smul_smul]
      congr 1
      ring
    rw [EuclideanGeometry.angle_comm,
      EuclideanGeometry.angle_smul_right_of_pos G (by linarith) h_ray,
      EuclideanGeometry.angle_comm, h_ang_A, h_sin_pos]

/-! ### Section 2: Construction, Orthogonality, Thales' Theorem, and Radii -/

/-- The legs `AC` and `BC` are orthogonal when `∠ A C B = π / 2`. -/
theorem inner_A_C_B_eq_zero {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    ⟪A -ᵥ C, B -ᵥ C⟫_ℝ = 0 :=
  (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr h_right

/-- The hypotenuse `AB` has positive length when `∠ A C B = π / 2` and `0 < dist B C`. -/
theorem dist_A_B_pos {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) :
    0 < dist A B := by
  refine dist_pos.mpr fun hAB ↦ ?_
  rw [hAB, EuclideanGeometry.angle_self_of_ne (dist_pos.mp h_a)] at h_right
  linarith [Real.pi_pos]

/-- The vertices `A`, `B`, `C` of a non-degenerate right triangle are not collinear. -/
theorem not_collinear_ABC {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, C, B} := by
    ext x; simp; tauto
  rw [hset, EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  push Not
  refine ⟨dist_pos.mp h_b, dist_pos.mp h_a, ?_, ?_⟩ <;>
    · rw [h_right]; linarith [Real.pi_pos]

/-- The vertices `A`, `B`, `C` of a non-degenerate right triangle are affinely independent. -/
theorem affineIndependent_ABC {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    AffineIndependent ℝ ![A, B, C] :=
  affineIndependent_iff_not_collinear_set.mpr (not_collinear_ABC h_right h_a h_b)

/-- By Thales' theorem, `C` lies on `circleD A B` when `∠ A C B = π / 2`. -/
theorem pointC_mem_circleD {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    C ∈ circleD A B :=
  Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mp h_right

/-- The altitude foot `pointG A B C` lies on the affine line through `A` and `B`. -/
theorem pointG_mem_line_AB (A B C : EuclideanSpace ℝ (Fin 2)) :
    pointG A B C ∈ line[ℝ, A, B] :=
  AffineMap.lineMap_mem_affineSpan_pair _ A B

/-- Explicit expression for the line parameter of `pointG A B C` along `AB`. -/
theorem pointG_param_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ = dist A C ^ 2 / dist A B ^ 2 := by
  rw [inner_leg_hyp_eq_dist_sq (inner_A_C_B_eq_zero h_right), inner_self_eq_dist_sq, dist_comm A B]

/-- Explicit expression for the complementary parameter `1 - t` of `pointG A B C` along `AB`. -/
theorem one_sub_pointG_param_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    1 - ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ = dist B C ^ 2 / dist A B ^ 2 := by
  have hcc : ⟪B -ᵥ A, B -ᵥ A⟫_ℝ ≠ 0 := by
    rw [inner_self_eq_dist_sq]
    exact pow_ne_zero 2 (dist_A_B_pos h_right h_a).ne'
  rw [one_sub_div hcc, inner_hyp_sub_leg_eq_dist_sq (inner_A_C_B_eq_zero h_right),
    inner_self_eq_dist_sq, dist_comm A B]

/-- The altitude foot `pointG A B C` lies strictly between `A` and `B`. -/
theorem sbtw_A_pointG_B {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    Sbtw ℝ A (pointG A B C) B := by
  rw [pointG_def, sbtw_lineMap_iff]
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  refine ⟨dist_ne_zero.mp hc.ne', ?_⟩
  rw [Set.mem_Ioo, pointG_param_eq h_right]
  refine ⟨by positivity, ?_⟩
  rw [← sub_pos, ← pointG_param_eq h_right, one_sub_pointG_param_eq h_right h_a]
  positivity

/-- In a non-degenerate right triangle, `pointG A B C ≠ A`. -/
theorem pointG_ne_A {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) : pointG A B C ≠ A :=
  (sbtw_A_pointG_B h_right h_a h_b).ne_left

/-- In a non-degenerate right triangle, `pointG A B C ≠ B`. -/
theorem pointG_ne_B {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) : pointG A B C ≠ B :=
  (sbtw_A_pointG_B h_right h_a h_b).ne_right

/-- In a non-degenerate right triangle, `pointG A B C ≠ C`. -/
theorem pointG_ne_C {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) : pointG A B C ≠ C := by
  intro hGC
  apply not_collinear_ABC h_right h_a h_b
  have hcol : Collinear ℝ ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [hGC] using (sbtw_A_pointG_B h_right h_a h_b).wbtw.collinear
  have hset : ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
    ext x; simp; tauto
  rwa [hset] at hcol

/-- The altitude vector `C -ᵥ pointG A B C` is orthogonal to `B -ᵥ A`. -/
theorem inner_C_sub_G_B_sub_A_eq_zero (A B C : EuclideanSpace ℝ (Fin 2)) :
    ⟪C -ᵥ pointG A B C, B -ᵥ A⟫_ℝ = 0 :=
  inner_lineMap_perp A B C

/-- The angle `∠ A (pointG A B C) C` is a right angle. -/
theorem angle_A_G_C_eq_pi_div_two (A B C
    : EuclideanSpace ℝ (Fin 2)) : ∠ A (pointG A B C) C = π / 2 :=
  angle_lineMap_perp_left A B C

/-- The angle `∠ B (pointG A B C) C` is a right angle. -/
theorem angle_B_G_C_eq_pi_div_two (A B C
    : EuclideanSpace ℝ (Fin 2)) : ∠ B (pointG A B C) C = π / 2 :=
  angle_lineMap_perp_right A B C

/-- By Thales' theorem, `pointG A B C` lies on `circleE A C`. -/
theorem pointG_mem_circleE (A B C : EuclideanSpace ℝ (Fin 2)) : pointG A B C ∈ circleE A C :=
  Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mp (angle_A_G_C_eq_pi_div_two A B C)

/-- By Thales' theorem, `pointG A B C` lies on `circleF B C`. -/
theorem pointG_mem_circleF (A B C : EuclideanSpace ℝ (Fin 2)) : pointG A B C ∈ circleF B C :=
  Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mp (angle_B_G_C_eq_pi_div_two A B C)

private lemma inner_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Any intersection `P ≠ C` of `circleE A C` and `circleF B C` satisfies the Thales right-angle
relations `∠ A P C = π / 2` and `∠ B P C = π / 2`, lies on line `AB`, has `CP ⊥ AB`, and
coincides with the altitude foot `pointG A B C`. -/
theorem thales_of_mem_circleE_circleF {A B C P : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C)
    (hPE : P ∈ circleE A C) (hPF : P ∈ circleF B C) (hPC : P ≠ C) :
    ∠ A P C = π / 2 ∧ ∠ B P C = π / 2 ∧ P ∈ line[ℝ, A, B] ∧
      ⟪C -ᵥ P, B -ᵥ A⟫_ℝ = 0 ∧ P = pointG A B C := by
  have hAPC : ∠ A P C = π / 2 :=
    Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mpr hPE
  have hBPC : ∠ B P C = π / 2 :=
    Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mpr hPF
  have h_inA : ⟪A -ᵥ P, C -ᵥ P⟫_ℝ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hAPC
  have h_inB : ⟪B -ᵥ P, C -ᵥ P⟫_ℝ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hBPC
  have h_perp : ⟪C -ᵥ P, B -ᵥ A⟫_ℝ = 0 := by
    have hBA : B -ᵥ A = (B -ᵥ P) - (A -ᵥ P) := by
      change B - A = (B - P) - (A - P); abel
    rw [hBA, inner_sub_right, real_inner_comm (B -ᵥ P) (C -ᵥ P),
      real_inner_comm (A -ᵥ P) (C -ᵥ P), h_inB, h_inA, sub_self]
  have h_inPA : ⟪P -ᵥ A, C -ᵥ P⟫_ℝ = 0 := by
    have hPA : P -ᵥ A = -(A -ᵥ P) := by change P - A = -(A - P); abel
    rw [hPA, inner_neg_left, h_inA, neg_zero]
  have h_inBA : ⟪B -ᵥ A, C -ᵥ P⟫_ℝ = 0 :=
    (real_inner_comm (C -ᵥ P) (B -ᵥ A)).trans h_perp
  have hBA_pos : 0 < ⟪B -ᵥ A, B -ᵥ A⟫_ℝ := by
    have h1 := inner_leg_hyp_eq_dist_sq (inner_A_C_B_eq_zero h_right)
    have h2 := inner_hyp_sub_leg_eq_dist_sq (inner_A_C_B_eq_zero h_right)
    have h3 : ⟪B -ᵥ A, B -ᵥ A⟫_ℝ = dist A C ^ 2 + dist B C ^ 2 := by linarith
    rw [h3]
    exact add_pos (sq_pos_of_pos h_b) (sq_pos_of_pos h_a)
  have h_det : planarCross (P -ᵥ A) (B -ᵥ A) = 0 := by
    set u := C -ᵥ P
    have hu_ne : u ≠ 0 := vsub_ne_zero.mpr hPC.symm
    have h1 : (P -ᵥ A) 0 * u 0 + (P -ᵥ A) 1 * u 1 = 0 := by rwa [← inner_fin2_eq]
    have h2 : (B -ᵥ A) 0 * u 0 + (B -ᵥ A) 1 * u 1 = 0 := by rwa [← inner_fin2_eq]
    have hcross0 : planarCross (P -ᵥ A) (B -ᵥ A) * u 0 = 0 := by
      rw [EuclideanGeometry.planarCross_def]
      linear_combination (B -ᵥ A) 1 * h1 - (P -ᵥ A) 1 * h2
    have hcross1 : planarCross (P -ᵥ A) (B -ᵥ A) * u 1 = 0 := by
      rw [EuclideanGeometry.planarCross_def]
      linear_combination (P -ᵥ A) 0 * h2 - (B -ᵥ A) 0 * h1
    by_contra hne
    apply hu_ne
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp hcross0).resolve_left hne
    · exact (mul_eq_zero.mp hcross1).resolve_left hne
  have hP_lineMap :
      P = AffineMap.lineMap A B (⟪P -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ) := by
    have hvw : P -ᵥ A = (⟪P -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ) • (B -ᵥ A) := by
      set v := P -ᵥ A
      set w := B -ᵥ A
      have hw_ne : ⟪w, w⟫_ℝ ≠ 0 := hBA_pos.ne'
      rw [EuclideanGeometry.planarCross_def] at h_det
      ext i
      fin_cases i
      · change v 0 = (⟪v, w⟫_ℝ / ⟪w, w⟫_ℝ) * w 0
        field_simp [hw_ne]
        rw [inner_fin2_eq v w, inner_fin2_eq w w]
        linear_combination w 1 * h_det
      · change v 1 = (⟪v, w⟫_ℝ / ⟪w, w⟫_ℝ) * w 1
        field_simp [hw_ne]
        rw [inner_fin2_eq v w, inner_fin2_eq w w]
        linear_combination -w 0 * h_det
    rw [AffineMap.lineMap_apply, ← hvw, vsub_vadd]
  have hP_line : P ∈ line[ℝ, A, B] := by
    rw [hP_lineMap]
    exact AffineMap.lineMap_mem_affineSpan_pair _ A B
  have hP_eq_G : P = pointG A B C := by
    have h_inner_eq : ⟪P -ᵥ A, B -ᵥ A⟫_ℝ = ⟪C -ᵥ A, B -ᵥ A⟫_ℝ := by
      have hCA : C -ᵥ A = (C -ᵥ P) + (P -ᵥ A) := by
        change C - A = (C - P) + (P - A); abel
      rw [hCA, inner_add_left, h_perp, zero_add]
    rw [pointG_def, ← h_inner_eq]
    exact hP_lineMap
  exact ⟨hAPC, hBPC, hP_line, h_perp, hP_eq_G⟩

/-- The two diameter circles `circleE A C` and `circleF B C` intersect at precisely `C` and
`pointG A B C`. -/
theorem mem_circleE_inter_circleF_iff {A B C P : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    P ∈ circleE A C ∧ P ∈ circleF B C ↔ P = C ∨ P = pointG A B C := by
  constructor
  · rintro ⟨hPE, hPF⟩
    by_cases hPC : P = C
    · exact Or.inl hPC
    · exact Or.inr (thales_of_mem_circleE_circleF h_right h_a h_b hPE hPF hPC).2.2.2.2
  · rintro (h | h)
    · rw [h]
      exact ⟨(Sphere.isDiameter_ofDiameter A C).right_mem,
        (Sphere.isDiameter_ofDiameter B C).right_mem⟩
    · rw [h]
      exact ⟨pointG_mem_circleE A B C, pointG_mem_circleF A B C⟩

/-- Distance from `pointE A C` to `A` equals the radius `dist A C / 2`. -/
theorem dist_E_A (A C : EuclideanSpace ℝ (Fin 2)) : dist (pointE A C) A = dist A C / 2 := by
  rw [pointE_def, dist_midpoint_left, Real.norm_two, div_eq_inv_mul]

/-- Distance from `pointE A C` to `C` equals the radius `dist A C / 2`. -/
theorem dist_E_C (A C : EuclideanSpace ℝ (Fin 2)) : dist (pointE A C) C = dist A C / 2 := by
  rw [pointE_def, dist_midpoint_right, Real.norm_two, div_eq_inv_mul]

/-- Distance from `pointE A C` to `pointG A B C` equals the radius `dist A C / 2`. -/
theorem dist_E_G (A B C
    : EuclideanSpace ℝ (Fin 2)) : dist (pointE A C) (pointG A B C) = dist A C / 2 :=
  EuclideanGeometry.mem_sphere'.mp (pointG_mem_circleE A B C)

/-- Distance from `pointF B C` to `B` equals the radius `dist B C / 2`. -/
theorem dist_F_B (B C : EuclideanSpace ℝ (Fin 2)) : dist (pointF B C) B = dist B C / 2 := by
  rw [pointF_def, dist_midpoint_left, Real.norm_two, div_eq_inv_mul]

/-- Distance from `pointF B C` to `C` equals the radius `dist B C / 2`. -/
theorem dist_F_C (B C : EuclideanSpace ℝ (Fin 2)) : dist (pointF B C) C = dist B C / 2 := by
  rw [pointF_def, dist_midpoint_right, Real.norm_two, div_eq_inv_mul]

/-- Distance from `pointF B C` to `pointG A B C` equals the radius `dist B C / 2`. -/
theorem dist_F_G (A B C
    : EuclideanSpace ℝ (Fin 2)) : dist (pointF B C) (pointG A B C) = dist B C / 2 :=
  EuclideanGeometry.mem_sphere'.mp (pointG_mem_circleF A B C)

/-- Distance from `pointD A B` to `A` equals the radius `dist A B / 2`. -/
theorem dist_D_A (A B : EuclideanSpace ℝ (Fin 2)) : dist (pointD A B) A = dist A B / 2 := by
  rw [pointD_def, dist_midpoint_left, Real.norm_two, div_eq_inv_mul]

/-- Distance from `pointD A B` to `B` equals the radius `dist A B / 2`. -/
theorem dist_D_B (A B : EuclideanSpace ℝ (Fin 2)) : dist (pointD A B) B = dist A B / 2 := by
  rw [pointD_def, dist_midpoint_right, Real.norm_two, div_eq_inv_mul]

/-- Distance from `pointD A B` to `C` equals the radius `dist A B / 2` when `∠ A C B = π / 2`. -/
theorem dist_D_C {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    dist (pointD A B) C = dist A B / 2 := by
  simpa [circleD_center, circleD_radius]
    using EuclideanGeometry.mem_sphere'.mp (pointC_mem_circleD h_right)

/-! ### Section 3: Angle Relationships -/

/-- The acute angle `theta A B C` is strictly positive. -/
theorem theta_pos {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) :
    0 < theta A B C := by
  rw [theta_def]
  exact EuclideanGeometry.angle_pos_of_angle_eq_pi_div_two
    ((EuclideanGeometry.angle_comm _ _ _).trans h_right) (Or.inl (dist_pos.mp h_a))

/-- The acute angle `theta A B C` is strictly less than `π / 2`. -/
theorem theta_lt_pi_div_two {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_b : 0 < dist A C) :
    theta A B C < π / 2 := by
  rw [theta_def]
  exact EuclideanGeometry.angle_lt_pi_div_two_of_angle_eq_pi_div_two
    ((EuclideanGeometry.angle_comm _ _ _).trans h_right) (dist_pos.mp h_b)

/-- When `dist B C ≤ dist A C`, `theta A B C ≤ π / 4`. -/
theorem theta_le_pi_div_four {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_le : dist B C ≤ dist A C) : theta A B C ≤ π / 4 := by
  have h_b : 0 < dist A C := h_a.trans_le h_le
  have hset : ({C, B, A} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
    ext x; simp; tauto
  have hnc : ¬Collinear ℝ ({C, B, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hset]; exact not_collinear_ABC h_right h_a h_b
  have h_ang_le : ∠ C A B ≤ ∠ C B A :=
    (EuclideanGeometry.angle_le_iff_dist_le hnc).mpr (by simpa [dist_comm] using h_le)
  have h_sum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi B (dist_pos.mp h_b)
  rw [theta_def]
  rw [EuclideanGeometry.angle_comm A B C, EuclideanGeometry.angle_comm B C A, h_right] at h_sum
  linarith

/-- Angle `∠ (pointE A C) A (pointG A B C)` equals `theta A B C`. -/
theorem angle_E_A_G_eq_theta {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ (pointE A C) A (pointG A B C) = theta A B C := by
  have hAEC : Sbtw ℝ A (pointE A C) C := sbtw_midpoint_of_ne ℝ (dist_pos.mp h_b)
  have hAGB : Sbtw ℝ A (pointG A B C) B := sbtw_A_pointG_B h_right h_a h_b
  rw [hAEC.angle_eq_left (pointG A B C), hAGB.angle_eq_right C, theta_def]

/-- In isosceles triangle `△ A E G`, `∠ (pointE A C) (pointG A B C) A = theta A B C`. -/
theorem angle_E_G_A_eq_theta {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ (pointE A C) (pointG A B C) A = theta A B C := by
  rw [← EuclideanGeometry.angle_eq_angle_of_dist_eq ((dist_E_A A C).trans (dist_E_G A B C).symm),
    angle_E_A_G_eq_theta h_right h_a h_b]

/-- Angle `∠ C B (pointG A B C)` equals `π / 2 - theta A B C`. -/
theorem angle_C_B_G_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ C B (pointG A B C) = π / 2 - theta A B C := by
  have hBGA : Sbtw ℝ B (pointG A B C) A := (sbtw_A_pointG_B h_right h_a h_b).symm
  have h_sum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi B (dist_pos.mp h_b)
  rw [hBGA.angle_eq_right C, theta_def]
  rw [EuclideanGeometry.angle_comm A B C, EuclideanGeometry.angle_comm B C A, h_right] at h_sum
  linarith

/-- Angle `∠ (pointF B C) B (pointG A B C)` equals `π / 2 - theta A B C`. -/
theorem angle_F_B_G_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ (pointF B C) B (pointG A B C) = π / 2 - theta A B C := by
  have hBFC : Sbtw ℝ B (pointF B C) C := sbtw_midpoint_of_ne ℝ (dist_pos.mp h_a)
  rw [hBFC.angle_eq_left (pointG A B C), angle_C_B_G_eq h_right h_a h_b]

/-- In isosceles triangle `△ B F G`, `∠ (pointF B C) (pointG A B C) B = π / 2 - theta A B C`. -/
theorem angle_F_G_B_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ (pointF B C) (pointG A B C) B = π / 2 - theta A B C := by
  rw [← EuclideanGeometry.angle_eq_angle_of_dist_eq ((dist_F_B B C).trans (dist_F_G A B C).symm),
    angle_F_B_G_eq h_right h_a h_b]

/-- Central angle `∠ B (pointF B C) (pointG A B C)` equals `2 * theta A B C`. -/
theorem angle_B_F_G_eq_two_theta {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ B (pointF B C) (pointG A B C) = 2 * theta A B C := by
  have hFB : pointF B C ≠ B := by
    rw [pointF_def, ne_eq, midpoint_eq_left_iff]
    exact dist_pos.mp h_a
  have h_sum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (pointG A B C) hFB
  rw [EuclideanGeometry.angle_comm (pointG A B C) B (pointF B C),
    angle_F_B_G_eq h_right h_a h_b, angle_F_G_B_eq h_right h_a h_b] at h_sum
  linarith

/-- Central angle `∠ C (pointF B C) (pointG A B C)` equals `π - 2 * theta A B C`. -/
theorem angle_C_F_G_eq_pi_sub_two_theta {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ C (pointF B C) (pointG A B C) = π - 2 * theta A B C := by
  have hBFC : ∠ B (pointF B C) C = π :=
    EuclideanGeometry.angle_midpoint_eq_pi B C (dist_pos.mp h_a)
  have h_lin := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (pointG A B C) hBFC
  rw [EuclideanGeometry.angle_comm (pointG A B C) (pointF B C) B,
    EuclideanGeometry.angle_comm (pointG A B C) (pointF B C) C,
    angle_B_F_G_eq_two_theta h_right h_a h_b] at h_lin
  linarith

/-- Central angle `∠ A (pointE A C) (pointG A B C)` equals `π - 2 * theta A B C`. -/
theorem angle_A_E_G_eq_pi_sub_two_theta {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ A (pointE A C) (pointG A B C) = π - 2 * theta A B C := by
  have hEA : pointE A C ≠ A := by
    rw [pointE_def, ne_eq, midpoint_eq_left_iff]
    exact dist_pos.mp h_b
  have h_sum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (pointG A B C) hEA
  rw [EuclideanGeometry.angle_comm (pointG A B C) A (pointE A C),
    angle_E_A_G_eq_theta h_right h_a h_b, angle_E_G_A_eq_theta h_right h_a h_b] at h_sum
  linarith

/-- Central angle `∠ C (pointE A C) (pointG A B C)` equals `2 * theta A B C`. -/
theorem angle_C_E_G_eq_two_theta {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ C (pointE A C) (pointG A B C) = 2 * theta A B C := by
  have hAEC : ∠ A (pointE A C) C = π :=
    EuclideanGeometry.angle_midpoint_eq_pi A C (dist_pos.mp h_b)
  have h_lin := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (pointG A B C) hAEC
  rw [EuclideanGeometry.angle_comm (pointG A B C) (pointE A C) A,
    EuclideanGeometry.angle_comm (pointG A B C) (pointE A C) C,
    angle_A_E_G_eq_pi_sub_two_theta h_right h_a h_b] at h_lin
  linarith

/-- Inscribed angle theorem on `circleD A B`: `∠ C (pointD A B) B = 2 * theta A B C`. -/
theorem angle_C_D_B_eq_two_theta {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ C (pointD A B) B = 2 * theta A B C := by
  have hd := Sphere.isDiameter_ofDiameter A B
  have hAC : A ≠ C := dist_pos.mp h_b
  have hAB : A ≠ B := dist_pos.mp (dist_A_B_pos h_right h_a)
  have h2le : 2 * ∠ C A B ≤ π := by
    have hlt := theta_lt_pi_div_two h_right h_b
    rw [theta_def] at hlt
    linarith
  have hcent := Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi
    (pointC_mem_circleD h_right) hd.left_mem hd.right_mem hAC hAB h2le
  simpa [circleD_center, theta_def] using hcent

/-- Central angle `∠ C (pointD A B) A` equals `π - 2 * theta A B C`. -/
theorem angle_C_D_A_eq_pi_sub_two_theta {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ C (pointD A B) A = π - 2 * theta A B C := by
  have hADB : ∠ A (pointD A B) B = π :=
    EuclideanGeometry.angle_midpoint_eq_pi A B (dist_pos.mp (dist_A_B_pos h_right h_a))
  have h_lin := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi C hADB
  rw [angle_C_D_B_eq_two_theta h_right h_a h_b] at h_lin
  linarith

/-! ### Section 4: Trigonometric Line Segment Lengths -/

/-- `Real.cos (theta A B C) = dist A C / dist A B` in right triangle `△ A C B`. -/
theorem cos_theta_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    Real.cos (theta A B C) = dist A C / dist A B := by
  rw [theta_def, dist_comm A B]
  exact EuclideanGeometry.cos_angle_of_angle_eq_pi_div_two
    ((EuclideanGeometry.angle_comm _ _ _).trans h_right)

/-- `Real.sin (theta A B C) = dist B C / dist A B` in right triangle `△ A C B`. -/
theorem sin_theta_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) :
    Real.sin (theta A B C) = dist B C / dist A B := by
  rw [theta_def, dist_comm A B]
  exact EuclideanGeometry.sin_angle_of_angle_eq_pi_div_two
    ((EuclideanGeometry.angle_comm _ _ _).trans h_right) (Or.inl (dist_pos.mp h_a))

/-- Double-angle sine formula `Real.sin (2 * theta A B C) = 2 * a * b / c ^ 2`. -/
theorem sin_two_theta_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) :
    Real.sin (2 * theta A B C) = 2 * dist B C * dist A C / dist A B ^ 2 := by
  rw [Real.sin_two_mul, sin_theta_eq h_right h_a, cos_theta_eq h_right]
  ring

/-- The altitude foot `pointH A B C` has parameter `dist B C ^ 2 / dist A B ^ 2` along `CA`. -/
theorem pointH_param_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ⟪pointG A B C -ᵥ C, A -ᵥ C⟫_ℝ / ⟪A -ᵥ C, A -ᵥ C⟫_ℝ = dist B C ^ 2 / dist A B ^ 2 := by
  set t := ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ
  have hGC : pointG A B C -ᵥ C = (1 - t) • (A -ᵥ C) + t • (B -ᵥ C) := by
    rw [pointG_def, AffineMap.lineMap_apply]
    change t • (B - A) + A - C = (1 - t) • (A - C) + t • (B - C)
    module
  have hbc : ⟪B -ᵥ C, A -ᵥ C⟫_ℝ = 0 :=
    (real_inner_comm (A -ᵥ C) (B -ᵥ C)).trans (inner_A_C_B_eq_zero h_right)
  have h_in : ⟪pointG A B C -ᵥ C, A -ᵥ C⟫_ℝ = (1 - t) * ⟪A -ᵥ C, A -ᵥ C⟫_ℝ := by
    rw [hGC, inner_add_left, real_inner_smul_left, real_inner_smul_left, hbc, mul_zero, add_zero]
  have haa : ⟪A -ᵥ C, A -ᵥ C⟫_ℝ ≠ 0 := by
    rw [inner_self_eq_dist_sq, dist_comm C A]
    exact pow_ne_zero 2 h_b.ne'
  rw [h_in, mul_div_cancel_right₀ _ haa, one_sub_pointG_param_eq h_right h_a]

/-- The altitude foot `pointJ A B C` has parameter `dist A C ^ 2 / dist A B ^ 2` along `CB`. -/
theorem pointJ_param_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) :
    ⟪pointG A B C -ᵥ C, B -ᵥ C⟫_ℝ / ⟪B -ᵥ C, B -ᵥ C⟫_ℝ = dist A C ^ 2 / dist A B ^ 2 := by
  set t := ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ
  have hGC : pointG A B C -ᵥ C = (1 - t) • (A -ᵥ C) + t • (B -ᵥ C) := by
    rw [pointG_def, AffineMap.lineMap_apply]
    change t • (B - A) + A - C = (1 - t) • (A - C) + t • (B - C)
    module
  have h_in : ⟪pointG A B C -ᵥ C, B -ᵥ C⟫_ℝ = t * ⟪B -ᵥ C, B -ᵥ C⟫_ℝ := by
    rw [hGC, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_A_C_B_eq_zero h_right, mul_zero, zero_add]
  have hbb : ⟪B -ᵥ C, B -ᵥ C⟫_ℝ ≠ 0 := by
    rw [inner_self_eq_dist_sq, dist_comm C B]
    exact pow_ne_zero 2 h_a.ne'
  rw [h_in, mul_div_cancel_right₀ _ hbb]
  dsimp only [t]
  exact pointG_param_eq h_right

/-- The altitude foot `pointH A B C` lies strictly between `C` and `A`. -/
theorem sbtw_C_pointH_A {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    Sbtw ℝ C (pointH A B C) A := by
  rw [pointH_def, sbtw_lineMap_iff, pointH_param_eq h_right h_a h_b]
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  refine ⟨(dist_pos.mp h_b).symm, Set.mem_Ioo.mpr ⟨by positivity, ?_⟩⟩
  rw [← sub_pos, ← one_sub_pointG_param_eq h_right h_a, sub_sub_cancel,
    pointG_param_eq h_right]
  positivity

/-- The altitude foot `pointJ A B C` lies strictly between `C` and `B`. -/
theorem sbtw_C_pointJ_B {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    Sbtw ℝ C (pointJ A B C) B := by
  rw [pointJ_def, sbtw_lineMap_iff, pointJ_param_eq h_right h_a]
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  refine ⟨(dist_pos.mp h_a).symm, Set.mem_Ioo.mpr ⟨by positivity, ?_⟩⟩
  rw [← sub_pos, ← pointG_param_eq h_right, one_sub_pointG_param_eq h_right h_a]
  positivity

/-- The altitude vector `pointG A B C -ᵥ pointH A B C` is orthogonal to `A -ᵥ C`. -/
theorem inner_G_sub_H_A_sub_C_eq_zero (A B C : EuclideanSpace ℝ (Fin 2)) :
    ⟪pointG A B C -ᵥ pointH A B C, A -ᵥ C⟫_ℝ = 0 :=
  inner_lineMap_perp C A (pointG A B C)

/-- The altitude vector `pointG A B C -ᵥ pointJ A B C` is orthogonal to `B -ᵥ C`. -/
theorem inner_G_sub_J_B_sub_C_eq_zero (A B C : EuclideanSpace ℝ (Fin 2)) :
    ⟪pointG A B C -ᵥ pointJ A B C, B -ᵥ C⟫_ℝ = 0 :=
  inner_lineMap_perp C B (pointG A B C)

/-- Trigonometric formula `dist G J = Real.sin (2 * theta A B C) * dist F G`. -/
theorem dist_pointG_pointJ_eq_sin_two_theta_mul_dist {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    dist (pointG A B C) (pointJ A B C) =
      Real.sin (2 * theta A B C) * dist (pointF B C) (pointG A B C) := by
  have hGJ_perp := inner_G_sub_J_B_sub_C_eq_zero A B C
  set s := ⟪pointG A B C -ᵥ C, B -ᵥ C⟫_ℝ / ⟪B -ᵥ C, B -ᵥ C⟫_ℝ
  have hFJ_perp : ∠ (pointG A B C) (pointJ A B C) (pointF B C) = π / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    have hFJ : pointF B C -ᵥ pointJ A B C = (1 / 2 - s) • (B -ᵥ C) := by
      rw [pointF_def, pointJ_def, midpoint_eq_smul_add, AffineMap.lineMap_apply]
      change (2 : ℝ)⁻¹ • (B + C) - (s • (B - C) + C) = (1 / 2 - s) • (B - C)
      module
    rw [hFJ, real_inner_smul_right, hGJ_perp, mul_zero]
  have h_sin_tri := EuclideanGeometry.sin_angle_mul_dist_of_angle_eq_pi_div_two hFJ_perp
  have h_sin_ang : Real.sin (∠ (pointJ A B C) (pointF B C) (pointG A B C)) =
      Real.sin (2 * theta A B C) :=
    (sin_angle_midpoint_foot (midpoint_comm B C) (pointJ_def A B C) hGJ_perp
      ((angle_B_F_G_eq_two_theta h_right h_a h_b).trans (by ring))
      (angle_C_F_G_eq_pi_sub_two_theta h_right h_a h_b)
      (Real.sin_pi_sub _)).trans (Real.sin_pi_sub _)
  rw [h_sin_ang, dist_comm (pointG A B C) (pointF B C)] at h_sin_tri
  exact h_sin_tri.symm

/-- Length of altitude `GJ`: `dist G J = a ^ 2 * b / c ^ 2` via `sin (2 * θ)`. -/
theorem dist_pointG_pointJ_eq_trig {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    dist (pointG A B C) (pointJ A B C) = dist B C ^ 2 * dist A C / dist A B ^ 2 := by
  rw [dist_pointG_pointJ_eq_sin_two_theta_mul_dist h_right h_a h_b,
    sin_two_theta_eq h_right h_a, dist_F_G A B C]
  ring

/-- Trigonometric formula `dist G H = Real.sin (2 * theta A B C) * dist E G`. -/
theorem dist_pointG_pointH_eq_sin_two_theta_mul_dist {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    dist (pointG A B C) (pointH A B C) =
      Real.sin (2 * theta A B C) * dist (pointE A C) (pointG A B C) := by
  have hGH_perp := inner_G_sub_H_A_sub_C_eq_zero A B C
  set s := ⟪pointG A B C -ᵥ C, A -ᵥ C⟫_ℝ / ⟪A -ᵥ C, A -ᵥ C⟫_ℝ
  have hEH_perp : ∠ (pointG A B C) (pointH A B C) (pointE A C) = π / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    have hEH : pointE A C -ᵥ pointH A B C = (1 / 2 - s) • (A -ᵥ C) := by
      rw [pointE_def, pointH_def, midpoint_eq_smul_add, AffineMap.lineMap_apply]
      change (2 : ℝ)⁻¹ • (A + C) - (s • (A - C) + C) = (1 / 2 - s) • (A - C)
      module
    rw [hEH, real_inner_smul_right, hGH_perp, mul_zero]
  have h_sin_tri := EuclideanGeometry.sin_angle_mul_dist_of_angle_eq_pi_div_two hEH_perp
  have h_sin_ang : Real.sin (∠ (pointH A B C) (pointE A C) (pointG A B C)) =
      Real.sin (2 * theta A B C) :=
    sin_angle_midpoint_foot (midpoint_comm A C) (pointH_def A B C) hGH_perp
      (angle_A_E_G_eq_pi_sub_two_theta h_right h_a h_b)
      (angle_C_E_G_eq_two_theta h_right h_a h_b)
      (Real.sin_pi_sub _)
  rw [h_sin_ang, dist_comm (pointG A B C) (pointE A C)] at h_sin_tri
  exact h_sin_tri.symm

/-- Length of altitude `GH`: `dist G H = a * b ^ 2 / c ^ 2` via `sin (2 * θ)`. -/
theorem dist_pointG_pointH_eq_trig {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    dist (pointG A B C) (pointH A B C) = dist B C * dist A C ^ 2 / dist A B ^ 2 := by
  rw [dist_pointG_pointH_eq_sin_two_theta_mul_dist h_right h_a h_b,
    sin_two_theta_eq h_right h_a, dist_E_G A B C]
  ring

/-! ### Section 7.2: Non-Trigonometric Similarity Method -/

/-- Angle-angle similarity between `△ A G C` and `△ A C B`. -/
theorem triangle_AGC_similar_angles {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ C A (pointG A B C) = ∠ C A B ∧
      ∠ A (pointG A B C) C = ∠ A C B ∧
      ∠ A C (pointG A B C) = ∠ A B C := by
  have hCAG : ∠ C A (pointG A B C) = ∠ C A B :=
    (sbtw_A_pointG_B h_right h_a h_b).angle_eq_right C
  have hAGC : ∠ A (pointG A B C) C = ∠ A C B :=
    (angle_A_G_C_eq_pi_div_two A B C).trans h_right.symm
  have h_sum1 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (pointG A B C) (dist_pos.mp h_b)
  have h_sum2 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi B (dist_pos.mp h_b)
  rw [EuclideanGeometry.angle_comm (pointG A B C) C A] at h_sum1
  rw [EuclideanGeometry.angle_comm B C A] at h_sum2
  exact ⟨hCAG, hAGC, by linarith⟩

/-- Angle-angle similarity between `△ C G B` and `△ A C B`. -/
theorem triangle_CGB_similar_angles {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ∠ C B (pointG A B C) = ∠ C B A ∧
      ∠ B (pointG A B C) C = ∠ B C A ∧
      ∠ B C (pointG A B C) = ∠ B A C := by
  have hCBG : ∠ C B (pointG A B C) = ∠ C B A :=
    (sbtw_A_pointG_B h_right h_a h_b).symm.angle_eq_right C
  have hBGC : ∠ B (pointG A B C) C = ∠ B C A := by
    rw [angle_B_G_C_eq_pi_div_two A B C, EuclideanGeometry.angle_comm B C A, h_right]
  have h_sum1 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (pointG A B C) (dist_pos.mp h_a)
  have h_sum2 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A (dist_pos.mp h_a)
  rw [EuclideanGeometry.angle_comm (pointG A B C) C B] at h_sum1
  rw [EuclideanGeometry.angle_comm A C B] at h_sum2
  exact ⟨hCBG, hBGC, by linarith⟩

/-- Non-trigonometric segment length `dist A (pointG A B C) = b ^ 2 / c`. -/
theorem dist_A_pointG_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    dist A (pointG A B C) = dist A C ^ 2 / dist A B := by
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  rw [pointG_def, pointG_param_eq h_right, dist_lineMap_of_nonneg A B (by positivity)]
  field_simp [hc]

/-- Non-trigonometric segment length `dist B (pointG A B C) = a ^ 2 / c`. -/
theorem dist_B_pointG_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    dist B (pointG A B C) = dist B C ^ 2 / dist A B := by
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  rw [pointG_def, ← AffineMap.lineMap_apply_one_sub B A, one_sub_pointG_param_eq h_right h_a,
    dist_lineMap_of_nonneg B A (by positivity), dist_comm B A]
  field_simp [hc]

/-- Non-trigonometric altitude length `dist C (pointG A B C) = a * b / c`. -/
theorem dist_C_pointG_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    dist C (pointG A B C) = dist B C * dist A C / dist A B := by
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  have h1 := dist_sub_lineMap_mul_dist (inner_C_sub_G_B_sub_A_eq_zero A B C)
  have hdet : planarCross (C -ᵥ A) (B -ᵥ A) = planarCross (C -ᵥ A) (B -ᵥ C) := by
    rw [show B -ᵥ A = (B -ᵥ C) + (C -ᵥ A) from (vsub_add_vsub_cancel B C A).symm,
      EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_self, add_zero]
  have horth : ⟪C -ᵥ A, B -ᵥ C⟫_ℝ = 0 := by
    have hca : C -ᵥ A = -(A -ᵥ C) := by change C - A = -(A - C); abel
    rw [hca, inner_neg_left, inner_A_C_B_eq_zero h_right, neg_zero]
  have h2 := abs_planarCross_of_inner_eq_zero horth
  rw [← pointG_def, hdet, h2, ← dist_eq_norm_vsub _ C A, ← dist_eq_norm_vsub _ B C,
    dist_comm C A] at h1
  exact (eq_div_iff hc).mpr (h1.trans (mul_comm _ _))

/-- Twice-area equality `dist A C * dist G H = dist A G * dist C G` without trigonometry. -/
theorem dist_A_C_mul_dist_pointG_pointH_eq (A B C : EuclideanSpace ℝ (Fin 2)) :
    dist A C * dist (pointG A B C) (pointH A B C) =
      dist A (pointG A B C) * dist C (pointG A B C) := by
  have h1 := dist_sub_lineMap_mul_dist (inner_G_sub_H_A_sub_C_eq_zero A B C)
  rw [← pointH_def, mul_comm, dist_comm C A] at h1
  have h_det :
      planarCross (pointG A B C -ᵥ C) (A -ᵥ C) =
        -planarCross (pointG A B C -ᵥ A) (C -ᵥ pointG A B C) := by
    have hGC : pointG A B C -ᵥ C = (pointG A B C -ᵥ A) - (C -ᵥ A) := by
      change pointG A B C - C = (pointG A B C - A) - (C - A); abel
    have hCA : C -ᵥ A = (C -ᵥ pointG A B C) + (pointG A B C -ᵥ A) := by
      change C - A = (C - pointG A B C) + (pointG A B C - A); abel
    rw [hGC, hCA]
    simp only [EuclideanGeometry.planarCross_def, vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply]
    ring
  have h_perp : ⟪pointG A B C -ᵥ A, C -ᵥ pointG A B C⟫_ℝ = 0 := by
    have h_ag : pointG A B C -ᵥ A =
        (⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ) • (B -ᵥ A) := by
      rw [pointG_def, AffineMap.lineMap_apply, vadd_vsub]
    have horth : ⟪B -ᵥ A, C -ᵥ pointG A B C⟫_ℝ = 0 :=
      (real_inner_comm (C -ᵥ pointG A B C) (B -ᵥ A)).trans
        (inner_C_sub_G_B_sub_A_eq_zero A B C)
    rw [h_ag, real_inner_smul_left, horth, mul_zero]
  have h2 := abs_planarCross_of_inner_eq_zero h_perp
  rw [← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) (pointG A B C) A, dist_comm (pointG A B C) A,
    ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) C (pointG A B C)] at h2
  exact h1.trans (by rw [h_det, abs_neg, h2])

/-- Twice-area equality `dist B C * dist G J = dist B G * dist C G` without trigonometry. -/
theorem dist_B_C_mul_dist_pointG_pointJ_eq (A B C : EuclideanSpace ℝ (Fin 2)) :
    dist B C * dist (pointG A B C) (pointJ A B C) =
      dist B (pointG A B C) * dist C (pointG A B C) := by
  have h1 := dist_sub_lineMap_mul_dist (inner_G_sub_J_B_sub_C_eq_zero A B C)
  rw [← pointJ_def, mul_comm, dist_comm C B] at h1
  have h_det :
      planarCross (pointG A B C -ᵥ C) (B -ᵥ C) =
        -planarCross (pointG A B C -ᵥ B) (C -ᵥ pointG A B C) := by
    have hGC : pointG A B C -ᵥ C = -(C -ᵥ pointG A B C) := by
      change pointG A B C - C = -(C - pointG A B C); abel
    have hBC : B -ᵥ C = (B -ᵥ pointG A B C) - (C -ᵥ pointG A B C) := by
      change B - C = (B - pointG A B C) - (C - pointG A B C); abel
    rw [hGC, hBC]
    simp only [EuclideanGeometry.planarCross_def, vsub_eq_sub, PiLp.sub_apply, PiLp.neg_apply]
    ring
  have h_perp : ⟪pointG A B C -ᵥ B, C -ᵥ pointG A B C⟫_ℝ = 0 := by
    set t := ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ
    have h_bg : pointG A B C -ᵥ B = (t - 1) • (B -ᵥ A) := by
      rw [pointG_def, AffineMap.lineMap_apply]
      change t • (B - A) + A - B = (t - 1) • (B - A)
      module
    have horth : ⟪B -ᵥ A, C -ᵥ pointG A B C⟫_ℝ = 0 :=
      (real_inner_comm (C -ᵥ pointG A B C) (B -ᵥ A)).trans
        (inner_C_sub_G_B_sub_A_eq_zero A B C)
    rw [h_bg, real_inner_smul_left, horth, mul_zero]
  have h2 := abs_planarCross_of_inner_eq_zero h_perp
  rw [← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) (pointG A B C) B, dist_comm (pointG A B C) B,
    ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) C (pointG A B C)] at h2
  exact h1.trans (by rw [h_det, abs_neg, h2])

/-- Non-trigonometric length of altitude `GH`: `dist G H = a * b ^ 2 / c ^ 2`. -/
theorem dist_pointG_pointH_eq_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    dist (pointG A B C) (pointH A B C) = dist B C * dist A C ^ 2 / dist A B ^ 2 := by
  have h_area := dist_A_C_mul_dist_pointG_pointH_eq A B C
  rw [dist_A_pointG_eq h_right h_a, dist_C_pointG_eq h_right h_a] at h_area
  have hc_ne : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  refine mul_left_cancel₀ h_b.ne' ?_
  rw [h_area]
  field_simp [hc_ne]

/-- Non-trigonometric length of altitude `GJ`: `dist G J = a ^ 2 * b / c ^ 2`. -/
theorem dist_pointG_pointJ_eq_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    dist (pointG A B C) (pointJ A B C) = dist B C ^ 2 * dist A C / dist A B ^ 2 := by
  have h_area := dist_B_C_mul_dist_pointG_pointJ_eq A B C
  rw [dist_B_pointG_eq h_right h_a, dist_C_pointG_eq h_right h_a] at h_area
  have hc_ne : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  field_simp [hc_ne] at h_area
  rw [eq_div_iff (pow_ne_zero 2 hc_ne)]
  linear_combination h_area

/-- Area formula for `△ C E G` (Equation (22)): `1/2 * EC * GH = 1/4 * a * b ^ 3 / c ^ 2`. -/
theorem area_CEG_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    2⁻¹ * dist (pointE A C) C * dist (pointG A B C) (pointH A B C) =
      4⁻¹ * dist B C * dist A C ^ 3 / dist A B ^ 2 := by
  rw [dist_E_C, dist_pointG_pointH_eq_similarity h_right h_a h_b]
  ring

/-- Area formula for `△ A E G` (Equation (23)): `1/2 * AE * GH = 1/4 * a * b ^ 3 / c ^ 2`. -/
theorem area_AEG_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    2⁻¹ * dist A (pointE A C) * dist (pointG A B C) (pointH A B C) =
      4⁻¹ * dist B C * dist A C ^ 3 / dist A B ^ 2 := by
  rw [dist_comm A (pointE A C), dist_E_A, dist_pointG_pointH_eq_similarity h_right h_a h_b]
  ring

/-- Area formula for `△ C F G` (Equation (24)): `1/2 * CF * GJ = 1/4 * a ^ 3 * b / c ^ 2`. -/
theorem area_CFG_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    2⁻¹ * dist C (pointF B C) * dist (pointG A B C) (pointJ A B C) =
      4⁻¹ * dist B C ^ 3 * dist A C / dist A B ^ 2 := by
  rw [dist_comm C (pointF B C), dist_F_C, dist_pointG_pointJ_eq_similarity h_right h_a]
  ring

/-- Area formula for `△ B F G` (Equation (25)): `1/2 * FB * GJ = 1/4 * a ^ 3 * b / c ^ 2`. -/
theorem area_BFG_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    2⁻¹ * dist (pointF B C) B * dist (pointG A B C) (pointJ A B C) =
      4⁻¹ * dist B C ^ 3 * dist A C / dist A B ^ 2 := by
  rw [dist_F_B, dist_pointG_pointJ_eq_similarity h_right h_a]
  ring

end Papers.arxiv_2507_02896
