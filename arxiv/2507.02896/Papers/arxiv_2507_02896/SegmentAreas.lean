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

public import Papers.arxiv_2507_02896.CircularSegment
public import Papers.arxiv_2507_02896.Construction

/-!
# Definitions and Lebesgue Areas of the Semicircles and Six Circular Segments (`arXiv:2507.02896v1`)

This module defines the three semicircles `semicircleC`, `semicircleA`, `semicircleB` over the
sides of a right triangle `△ A C B` (Figures 9 and 10) and the six circular segments
`regionA`–`regionF` (Section 5, Figures 3–8), and computes their exact planar Lebesgue areas
(`MeasureTheory.volume.real`) both trigonometrically and via non-trigonometric similarity.

## Main declarations

* `unitOutward`: unit normal vector to line `p q` pointing into the closed half-plane opposite `r`.
* `semicircleC`, `semicircleA`, `semicircleB`: closed semicircles over hypotenuse `AB` (containing
  `C`) and legs `BC`, `AC` (containing `A`, `B`, respectively).
* `regionA`, `regionB`, `regionC`, `regionD`, `regionE`, `regionF`: the six circular segments on
  `circleD A B`, `circleE A C`, and `circleF B C`.
* `measureReal_semicircleC`, `measureReal_semicircleA`, `measureReal_semicircleB`: exact areas
  `π * c ^ 2 / 8`, `π * a ^ 2 / 8`, `π * b ^ 2 / 8`.
* `measureReal_regionA`–`measureReal_regionF`: exact areas matching Equations (4)–(11)
  of `arXiv:2507.02896v1`.
* `measureReal_triangle_ABC`, `measureReal_triangle_AGC`, `measureReal_triangle_CGB`,
  `measureReal_triangle_DCA`, `measureReal_triangle_DCB`, `measureReal_triangle_EAG`,
  `measureReal_triangle_ECG`, `measureReal_triangle_FCG`, `measureReal_triangle_FBG`: exact
  non-trigonometric `convexHull` triangle areas (Sections 5 and 7.2).
* `measureReal_regionA_eq_sector_sub_triangle`–`measureReal_regionF_eq_sector_sub_triangle`:
  sector-minus-triangle area decompositions for Regions A–F.
* `measureReal_regionA_via_similarity`–`measureReal_regionF_via_similarity`: non-trigonometric
  similarity-based area formulas for Regions A–F (Section 7.2).

## Source correspondence

* Section 5 (`\label{fig:fig_a}`–`\label{fig:fig_f}`): definitions and area formulas for
  Regions A–F.
* Section 6: definitions and
  area formulas for `S_c`, `S_a`, and `S_b`.
* Section 7.2: non-trigonometric triangle areas and
  sector-minus-triangle region area derivations.

## Formalization Notes

None for the definitions and individual region areas formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2507_02896

open MeasureTheory Set
open scoped EuclideanGeometry InnerProductSpace Real

/-! ### Outward Unit Normals to Triangle Edges -/

/-- Unit normal vector to the line through `p` and `q` oriented away from `r`
(so `⟪unitOutward p q r, r - p⟫_ℝ ≤ 0` and `⟪unitOutward p q r, q - p⟫_ℝ = 0`). -/
noncomputable def unitOutward (p q r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let n : EuclideanSpace ℝ (Fin 2) :=
    if ⟪EuclideanGeometry.rot90 (q - p), r - p⟫_ℝ ≤ 0 then
      EuclideanGeometry.rot90 (q - p)
    else
      -EuclideanGeometry.rot90 (q - p)
  ‖n‖⁻¹ • n

theorem unitOutward_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    unitOutward p q r =
      let n : EuclideanSpace ℝ (Fin 2) :=
        if ⟪EuclideanGeometry.rot90 (q - p), r - p⟫_ℝ ≤ 0 then
          EuclideanGeometry.rot90 (q - p)
        else
          -EuclideanGeometry.rot90 (q - p)
      ‖n‖⁻¹ • n := rfl

/-- When `p`, `q`, `r` are not collinear, `unitOutward p q r` has Euclidean norm `1`. -/
theorem norm_unitOutward {p q r : EuclideanSpace ℝ (Fin 2)}
    (h_nc : ¬Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖unitOutward p q r‖ = 1 := by
  have hpq : q - p ≠ 0 := by
    intro h0
    have heq : p = q := (sub_eq_zero.mp h0).symm
    apply h_nc
    rw [heq]
    simpa using collinear_pair ℝ q r
  have hrot_ne : EuclideanGeometry.rot90 (q - p) ≠ 0 := by
    intro h0
    apply hpq
    have hnorm := EuclideanGeometry.norm_rot90 (q - p)
    rw [h0, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm.symm
  rw [unitOutward_def]
  dsimp only
  split_ifs with hle
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrot_ne)]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, norm_neg,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrot_ne)]

/-- `unitOutward p q r` is orthogonal to `q - p`. -/
theorem inner_unitOutward_edge (p q r : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitOutward p q r, q - p⟫_ℝ = 0 := by
  rw [unitOutward_def]
  dsimp only
  have horth : ⟪EuclideanGeometry.rot90 (q - p), q - p⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (EuclideanGeometry.inner_self_rot90 (q - p))
  split_ifs
  · rw [real_inner_smul_left, horth, mul_zero]
  · rw [real_inner_smul_left, inner_neg_left, horth, neg_zero, mul_zero]

/-- `unitOutward p q r` has non-positive inner product with `r - p`. -/
theorem inner_unitOutward_opp_nonpos (p q r : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitOutward p q r, r - p⟫_ℝ ≤ 0 := by
  rw [unitOutward_def]
  dsimp only
  split_ifs with hle
  · rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hle
  · rw [real_inner_smul_left, inner_neg_left]
    push Not at hle
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (by linarith)

/-- When `p`, `q`, `r` are not collinear, `⟪unitOutward p q r, r - p⟫_ℝ < 0`. -/
theorem inner_unitOutward_opp_neg {p q r : EuclideanSpace ℝ (Fin 2)}
    (h_nc : ¬Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ⟪unitOutward p q r, r - p⟫_ℝ < 0 := by
  refine lt_of_le_of_ne (inner_unitOutward_opp_nonpos p q r) fun h0 ↦ h_nc ?_
  have hu_norm : ‖unitOutward p q r‖ = 1 := norm_unitOutward h_nc
  have hu_edge : ⟪unitOutward p q r, q - p⟫_ℝ = 0 := inner_unitOutward_edge p q r
  have hq_eq : q - p = ⟪q - p, EuclideanGeometry.rot90 (unitOutward p q r)⟫_ℝ •
      EuclideanGeometry.rot90 (unitOutward p q r) := by
    have hd := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu_norm (q - p)
    have h1 : ⟪q - p, unitOutward p q r⟫_ℝ = 0 := (real_inner_comm _ _).trans hu_edge
    rw [h1, zero_smul, zero_add] at hd
    exact hd
  have hr_eq : r - p = ⟪r - p, EuclideanGeometry.rot90 (unitOutward p q r)⟫_ℝ •
      EuclideanGeometry.rot90 (unitOutward p q r) := by
    have hd := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu_norm (r - p)
    have h1 : ⟪r - p, unitOutward p q r⟫_ℝ = 0 := (real_inner_comm _ _).trans h0
    rw [h1, zero_smul, zero_add] at hd
    exact hd
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  refine ⟨EuclideanGeometry.rot90 (unitOutward p q r), fun x hx ↦ ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with hxp | hxq | hxr
  · exact ⟨0, by rw [hxp]; simp⟩
  · refine ⟨⟪q - p, EuclideanGeometry.rot90 (unitOutward p q r)⟫_ℝ, ?_⟩
    rw [hxq, vadd_eq_add, ← hq_eq, sub_add_cancel]
  · refine ⟨⟪r - p, EuclideanGeometry.rot90 (unitOutward p q r)⟫_ℝ, ?_⟩
    rw [hxr, vadd_eq_add, ← hr_eq, sub_add_cancel]

/-- Polar angle of a unit vector `u` in `ℝ²`. -/
noncomputable def dirAngle (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan2 (u 1) (u 0)

theorem unitDir_dirAngle_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    EuclideanGeometry.unitDir (dirAngle u) = u :=
  unitDir_arctan2_eq hu

/-! ### Semicircles `S_c`, `S_a`, `S_b` and Circular Segments `A`–`F` -/

/-- Closed semicircle `S_c` on hypotenuse `AB` (center `pointD A B`, radius `dist A B / 2`)
lying on the side of `AB` containing `C` (Figure 9). -/
noncomputable def semicircleC (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  semicircle (pointD A B) (dist A B / 2) (dirAngle (-unitOutward A B C))

theorem semicircleC_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    semicircleC A B C = semicircle (pointD A B) (dist A B / 2) (dirAngle (-unitOutward A B C)) :=
  rfl

/-- Closed semicircle `S_a` on leg `BC` (center `pointF B C`, radius `dist B C / 2`)
lying on the side of `BC` containing `A` (Figure 10). -/
noncomputable def semicircleA (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  semicircle (pointF B C) (dist B C / 2) (dirAngle (-unitOutward B C A))

theorem semicircleA_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    semicircleA A B C = semicircle (pointF B C) (dist B C / 2) (dirAngle (-unitOutward B C A)) :=
  rfl

/-- Closed semicircle `S_b` on leg `AC` (center `pointE A C`, radius `dist A C / 2`)
lying on the side of `AC` containing `B` (Figure 10). -/
noncomputable def semicircleB (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  semicircle (pointE A C) (dist A C / 2) (dirAngle (-unitOutward A C B))

theorem semicircleB_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    semicircleB A B C = semicircle (pointE A C) (dist A C / 2) (dirAngle (-unitOutward A C B)) :=
  rfl

/-- Region A (Figure 3): circular segment of `circleD A B` bounded by chord `AC` on the side
opposite `B`, with central angle `∠ C (pointD A B) A = π - 2 * theta A B C`. -/
noncomputable def regionA (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  circularSegment (pointD A B) (dist A B / 2)
    (dirAngle (unitOutward A C B)) (∠ C (pointD A B) A)

theorem regionA_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    regionA A B C = circularSegment (pointD A B) (dist A B / 2)
      (dirAngle (unitOutward A C B)) (∠ C (pointD A B) A) := rfl

/-- Region B (Figure 4): circular segment of `circleD A B` bounded by chord `BC` on the side
opposite `A`, with central angle `∠ C (pointD A B) B = 2 * theta A B C`. -/
noncomputable def regionB (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  circularSegment (pointD A B) (dist A B / 2)
    (dirAngle (unitOutward B C A)) (∠ C (pointD A B) B)

theorem regionB_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    regionB A B C = circularSegment (pointD A B) (dist A B / 2)
      (dirAngle (unitOutward B C A)) (∠ C (pointD A B) B) := rfl

/-- Region C (Figure 5): circular segment of `circleE A C` bounded by chord `AG` on the side
opposite `C`, with central angle `∠ A (pointE A C) (pointG A B C) = π - 2 * theta A B C`. -/
noncomputable def regionC (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  circularSegment (pointE A C) (dist A C / 2)
    (dirAngle (unitOutward A (pointG A B C) C)) (∠ A (pointE A C) (pointG A B C))

theorem regionC_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    regionC A B C = circularSegment (pointE A C) (dist A C / 2)
      (dirAngle (unitOutward A (pointG A B C) C)) (∠ A (pointE A C) (pointG A B C)) := rfl

/-- Region D (Figure 6): circular segment of `circleE A C` bounded by chord `CG` on the side
opposite `A`, with central angle `∠ C (pointE A C) (pointG A B C) = 2 * theta A B C`. -/
noncomputable def regionD (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  circularSegment (pointE A C) (dist A C / 2)
    (dirAngle (unitOutward C (pointG A B C) A)) (∠ C (pointE A C) (pointG A B C))

theorem regionD_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    regionD A B C = circularSegment (pointE A C) (dist A C / 2)
      (dirAngle (unitOutward C (pointG A B C) A)) (∠ C (pointE A C) (pointG A B C)) := rfl

/-- Region E (Figure 7): circular segment of `circleF B C` bounded by chord `CG` on the side
opposite `B`, with central angle `∠ C (pointF B C) (pointG A B C) = π - 2 * theta A B C`. -/
noncomputable def regionE (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  circularSegment (pointF B C) (dist B C / 2)
    (dirAngle (unitOutward C (pointG A B C) B)) (∠ C (pointF B C) (pointG A B C))

theorem regionE_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    regionE A B C = circularSegment (pointF B C) (dist B C / 2)
      (dirAngle (unitOutward C (pointG A B C) B)) (∠ C (pointF B C) (pointG A B C)) := rfl

/-- Region F (Figure 8): circular segment of `circleF B C` bounded by chord `BG` on the side
opposite `C`, with central angle `∠ B (pointF B C) (pointG A B C) = 2 * theta A B C`. -/
noncomputable def regionF (A B C : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  circularSegment (pointF B C) (dist B C / 2)
    (dirAngle (unitOutward B (pointG A B C) C)) (∠ B (pointF B C) (pointG A B C))

theorem regionF_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    regionF A B C = circularSegment (pointF B C) (dist B C / 2)
      (dirAngle (unitOutward B (pointG A B C) C)) (∠ B (pointF B C) (pointG A B C)) := rfl

/-! ### Measurability of the Semicircles and Regions -/

theorem measurableSet_semicircleC (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (semicircleC A B C) :=
  measurableSet_circularSector _ _ _ _

theorem measurableSet_semicircleA (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (semicircleA A B C) :=
  measurableSet_circularSector _ _ _ _

theorem measurableSet_semicircleB (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (semicircleB A B C) :=
  measurableSet_circularSector _ _ _ _

theorem measurableSet_regionA (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (regionA A B C) :=
  measurableSet_circularSegment _ _ _ _

theorem measurableSet_regionB (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (regionB A B C) :=
  measurableSet_circularSegment _ _ _ _

theorem measurableSet_regionC (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (regionC A B C) :=
  measurableSet_circularSegment _ _ _ _

theorem measurableSet_regionD (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (regionD A B C) :=
  measurableSet_circularSegment _ _ _ _

theorem measurableSet_regionE (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (regionE A B C) :=
  measurableSet_circularSegment _ _ _ _

theorem measurableSet_regionF (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (regionF A B C) :=
  measurableSet_circularSegment _ _ _ _

/-! ### Exact Lebesgue Area Formulas (Section 5 & Section 6) -/

/-- Area of the hypotenuse semicircle `S_c`: `π * c ^ 2 / 8`. -/
theorem measureReal_semicircleC (A B C : EuclideanSpace ℝ (Fin 2)) :
    volume.real (semicircleC A B C) = π * dist A B ^ 2 / 8 := by
  rw [semicircleC, measureReal_semicircle (by positivity)]
  ring

/-- Area of the leg semicircle `S_a` over `BC`: `π * a ^ 2 / 8`. -/
theorem measureReal_semicircleA (A B C : EuclideanSpace ℝ (Fin 2)) :
    volume.real (semicircleA A B C) = π * dist B C ^ 2 / 8 := by
  rw [semicircleA, measureReal_semicircle (by positivity)]
  ring

/-- Area of the leg semicircle `S_b` over `AC`: `π * b ^ 2 / 8`. -/
theorem measureReal_semicircleB (A B C : EuclideanSpace ℝ (Fin 2)) :
    volume.real (semicircleB A B C) = π * dist A C ^ 2 / 8 := by
  rw [semicircleB, measureReal_semicircle (by positivity)]
  ring

/-- Area of Region A (Equation (5)): `(π - 2 * θ) / 8 * c ^ 2 - a * b / 4`. -/
theorem measureReal_regionA {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionA A B C) =
      (π - 2 * theta A B C) / 8 * dist A B ^ 2 - dist B C * dist A C / 4 := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [regionA, angle_C_D_A_eq_pi_sub_two_theta h_right h_a h_b,
    measureReal_circularSegment (by positivity) (by linarith) (by linarith),
    Real.sin_pi_sub, sin_two_theta_eq h_right h_a]
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  field_simp [hc]
  ring

/-- Area of Region B (Equation (7)): `(2 * θ) / 8 * c ^ 2 - a * b / 4`. -/
theorem measureReal_regionB {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionB A B C) =
      (2 * theta A B C) / 8 * dist A B ^ 2 - dist B C * dist A C / 4 := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [regionB, angle_C_D_B_eq_two_theta h_right h_a h_b,
    measureReal_circularSegment (by positivity) (by linarith) (by linarith),
    sin_two_theta_eq h_right h_a]
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  field_simp [hc]
  ring

/-- Area of Region C (Equation (8)): `(π - 2 * θ) / 8 * b ^ 2 - a * b ^ 3 / (4 * c ^ 2)`. -/
theorem measureReal_regionC {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionC A B C) =
      (π - 2 * theta A B C) / 8 * dist A C ^ 2 -
        dist B C * dist A C ^ 3 / (4 * dist A B ^ 2) := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [regionC, angle_A_E_G_eq_pi_sub_two_theta h_right h_a h_b,
    measureReal_circularSegment (by positivity) (by linarith) (by linarith),
    Real.sin_pi_sub, sin_two_theta_eq h_right h_a]
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  field_simp [hc]
  ring

/-- Area of Region D (Equation (9)): `(2 * θ) / 8 * b ^ 2 - a * b ^ 3 / (4 * c ^ 2)`. -/
theorem measureReal_regionD {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionD A B C) =
      (2 * theta A B C) / 8 * dist A C ^ 2 -
        dist B C * dist A C ^ 3 / (4 * dist A B ^ 2) := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [regionD, angle_C_E_G_eq_two_theta h_right h_a h_b,
    measureReal_circularSegment (by positivity) (by linarith) (by linarith),
    sin_two_theta_eq h_right h_a]
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  field_simp [hc]
  ring

/-- Area of Region E (Equation (10)): `(π - 2 * θ) / 8 * a ^ 2 - a ^ 3 * b / (4 * c ^ 2)`. -/
theorem measureReal_regionE {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionE A B C) =
      (π - 2 * theta A B C) / 8 * dist B C ^ 2 -
        dist B C ^ 3 * dist A C / (4 * dist A B ^ 2) := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [regionE, angle_C_F_G_eq_pi_sub_two_theta h_right h_a h_b,
    measureReal_circularSegment (by positivity) (by linarith) (by linarith),
    Real.sin_pi_sub, sin_two_theta_eq h_right h_a]
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  field_simp [hc]
  ring

/-- Area of Region F (Equation (11)): `(2 * θ) / 8 * a ^ 2 - a ^ 3 * b / (4 * c ^ 2)`. -/
theorem measureReal_regionF {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionF A B C) =
      (2 * theta A B C) / 8 * dist B C ^ 2 -
        dist B C ^ 3 * dist A C / (4 * dist A B ^ 2) := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [regionF, angle_B_F_G_eq_two_theta h_right h_a h_b,
    measureReal_circularSegment (by positivity) (by linarith) (by linarith),
    sin_two_theta_eq h_right h_a]
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  field_simp [hc]
  ring

/-! ### Exact Geometric `convexHull` Triangle Areas (Sections 5 & 7.2, Without Trigonometry) -/

/-- Exact geometric area of right triangle `△ A C B` (Section 5): `a * b / 2`. -/
theorem measureReal_triangle_ABC {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    volume.real (convexHull ℝ ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C * dist A C / 2 := by
  rw [measureReal_convexHull_right_triangle h_right, dist_comm C B]
  ring

/-- Exact geometric area of right triangle `△ A G C` via similarity (Section 7.2):
`a * b ^ 3 / (2 * c ^ 2)`. -/
theorem measureReal_triangle_AGC {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    volume.real (convexHull ℝ ({A, pointG A B C, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C * dist A C ^ 3 / (2 * dist A B ^ 2) := by
  rw [measureReal_convexHull_right_triangle (angle_A_G_C_eq_pi_div_two A B C),
    dist_comm (pointG A B C) C, dist_A_pointG_eq h_right h_a, dist_C_pointG_eq h_right h_a]
  ring

/-- Exact geometric area of right triangle `△ C G B` via similarity (Section 7.2):
`a ^ 3 * b / (2 * c ^ 2)`. -/
theorem measureReal_triangle_CGB {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    volume.real (convexHull ℝ ({C, pointG A B C, B} : Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C ^ 3 * dist A C / (2 * dist A B ^ 2) := by
  have hset : ({C, pointG A B C, B} : Set (EuclideanSpace ℝ (Fin 2))) =
      {B, pointG A B C, C} := by
    ext x; simp; tauto
  rw [hset, measureReal_convexHull_right_triangle (angle_B_G_C_eq_pi_div_two A B C),
    dist_comm (pointG A B C) C, dist_B_pointG_eq h_right h_a, dist_C_pointG_eq h_right h_a]
  ring

/-- Exact geometric area of `△ D C A` (Section 5, Region A): `a * b / 4`. -/
theorem measureReal_triangle_DCA {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    volume.real (convexHull ℝ ({pointD A B, A, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C * dist A C / 4 := by
  have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, C, B} := by
    ext x; simp; tauto
  rw [pointD_def, Set.insert_comm (midpoint ℝ A B) A {C},
    measureReal_convexHull_midpoint_left A B C, hset, measureReal_triangle_ABC h_right]
  ring

/-- Exact geometric area of `△ D C B` (Section 5, Region B): `a * b / 4`. -/
theorem measureReal_triangle_DCB {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    volume.real (convexHull ℝ ({pointD A B, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C * dist A C / 4 := by
  have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, C, B} := by
    ext x; simp; tauto
  rw [pointD_def, measureReal_convexHull_midpoint_right A B C, hset,
    measureReal_triangle_ABC h_right]
  ring

/-- Exact geometric area of `△ E A G` via similarity (Sections 5 & 7.2, Region C):
`a * b ^ 3 / (4 * c ^ 2)`. -/
theorem measureReal_triangle_EAG {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    volume.real (convexHull ℝ ({pointE A C, A, pointG A B C} :
        Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C * dist A C ^ 3 / (4 * dist A B ^ 2) := by
  have hset : ({A, C, pointG A B C} : Set (EuclideanSpace ℝ (Fin 2))) =
      {A, pointG A B C, C} := by
    ext x; simp; tauto
  rw [pointE_def, Set.insert_comm (midpoint ℝ A C) A {pointG A B C},
    measureReal_convexHull_midpoint_left A C (pointG A B C), hset,
    measureReal_triangle_AGC h_right h_a]
  ring

/-- Exact geometric area of `△ E C G` via similarity (Sections 5 & 7.2, Region D):
`a * b ^ 3 / (4 * c ^ 2)`. -/
theorem measureReal_triangle_ECG {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    volume.real (convexHull ℝ ({pointE A C, C, pointG A B C} :
        Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C * dist A C ^ 3 / (4 * dist A B ^ 2) := by
  have hset : ({A, C, pointG A B C} : Set (EuclideanSpace ℝ (Fin 2))) =
      {A, pointG A B C, C} := by
    ext x; simp; tauto
  rw [pointE_def, measureReal_convexHull_midpoint_right A C (pointG A B C), hset,
    measureReal_triangle_AGC h_right h_a]
  ring

/-- Exact geometric area of `△ F C G` via similarity (Sections 5 & 7.2, Region E):
`a ^ 3 * b / (4 * c ^ 2)`. -/
theorem measureReal_triangle_FCG {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    volume.real (convexHull ℝ ({pointF B C, C, pointG A B C} :
        Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C ^ 3 * dist A C / (4 * dist A B ^ 2) := by
  have hset : ({B, C, pointG A B C} : Set (EuclideanSpace ℝ (Fin 2))) =
      {C, pointG A B C, B} := by
    ext x; simp; tauto
  rw [pointF_def, measureReal_convexHull_midpoint_right B C (pointG A B C), hset,
    measureReal_triangle_CGB h_right h_a]
  ring

/-- Exact geometric area of `△ F B G` via similarity (Sections 5 & 7.2, Region F):
`a ^ 3 * b / (4 * c ^ 2)`. -/
theorem measureReal_triangle_FBG {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    volume.real (convexHull ℝ ({pointF B C, B, pointG A B C} :
        Set (EuclideanSpace ℝ (Fin 2)))) =
      dist B C ^ 3 * dist A C / (4 * dist A B ^ 2) := by
  have hset : ({B, C, pointG A B C} : Set (EuclideanSpace ℝ (Fin 2))) =
      {C, pointG A B C, B} := by
    ext x; simp; tauto
  rw [pointF_def, Set.insert_comm (midpoint ℝ B C) B {pointG A B C},
    measureReal_convexHull_midpoint_left B C (pointG A B C), hset,
    measureReal_triangle_CGB h_right h_a]
  ring

/-! ### Sector-Minus-Triangle Decompositions and Similarity Areas for Regions A–F -/

private lemma not_collinear_of_angle_eq_pi_div_two {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hp12 : p₁ ≠ p₂) (hp32 : p₃ ≠ p₂) (hang : ∠ p₁ p₂ p₃ = π / 2) :
    ¬Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  push Not
  refine ⟨hp12, hp32, ?_, ?_⟩ <;> · rw [hang]; linarith [Real.pi_pos]

private lemma measureReal_circularSegment_unitOutward_eq_sector_sub_triangle
    {p₁ p₂ r : EuclideanSpace ℝ (Fin 2)}
    (h_nc : ¬Collinear ℝ ({p₁, p₂, r} : Set (EuclideanSpace ℝ (Fin 2))))
    (hr_pos : 0 < dist p₁ r / 2)
    (hp₂ : dist p₂ (midpoint ℝ p₁ r) = dist p₁ r / 2)
    (hθ0 : 0 < ∠ p₁ (midpoint ℝ p₁ r) p₂)
    (hθπ : ∠ p₁ (midpoint ℝ p₁ r) p₂ < π) :
    volume.real (circularSegment (midpoint ℝ p₁ r) (dist p₁ r / 2)
      (dirAngle (unitOutward p₁ p₂ r)) (∠ p₁ (midpoint ℝ p₁ r) p₂)) =
      volume.real (circularSector (midpoint ℝ p₁ r) (dist p₁ r / 2)
        (dirAngle (unitOutward p₁ p₂ r)) (∠ p₁ (midpoint ℝ p₁ r) p₂)) -
        volume.real (convexHull ℝ ({midpoint ℝ p₁ r, p₁, p₂} :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
  set s : EuclideanSpace ℝ (Fin 2) := midpoint ℝ p₁ r
  set rad : ℝ := dist p₁ r / 2
  set u : EuclideanSpace ℝ (Fin 2) := unitOutward p₁ p₂ r
  set θ : ℝ := ∠ p₁ s p₂
  have hu : ‖u‖ = 1 := norm_unitOutward h_nc
  have hp₁ : dist p₁ s = rad := by
    dsimp [s, rad]
    rw [dist_comm, dist_midpoint_left, Real.norm_two, div_eq_inv_mul]
  have hne : p₁ ≠ p₂ := by
    intro h
    apply h_nc
    rw [h]
    simpa using collinear_pair ℝ p₂ r
  have hu_edge : ⟪u, p₂ - p₁⟫_ℝ = 0 := inner_unitOutward_edge p₁ p₂ r
  have hu_opp : ⟪u, r - p₁⟫_ℝ ≤ 0 := inner_unitOutward_opp_nonpos p₁ p₂ r
  set x : ℝ := ⟪u, p₁ - s⟫_ℝ
  have hx1 : ⟪p₁ - s, u⟫_ℝ = x := real_inner_comm _ _
  have hx2 : ⟪p₂ - s, u⟫_ℝ = x := by
    have hp21 : p₂ - s = (p₁ - s) + (p₂ - p₁) := by abel
    rw [real_inner_comm, hp21, inner_add_right, hu_edge, add_zero]
  have hx_nn : 0 ≤ x := by
    have hp1s : p₁ - s = (-(2 : ℝ)⁻¹) • (r - p₁) := by
      dsimp [s]
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    dsimp [x]
    rw [hp1s, real_inner_smul_right]
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) hu_opp
  set y₁ : ℝ := ⟪p₁ - s, EuclideanGeometry.rot90 u⟫_ℝ
  set y₂ : ℝ := ⟪p₂ - s, EuclideanGeometry.rot90 u⟫_ℝ
  have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by
    have h1 := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu (p₁ - s)
    have h2 := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu (p₂ - s)
    rw [← dist_eq_norm p₁ s, hp₁, hx1] at h1
    rw [← dist_eq_norm p₂ s, hp₂, hx2] at h2
    change rad ^ 2 = x ^ 2 + y₁ ^ 2 at h1
    change rad ^ 2 = x ^ 2 + y₂ ^ 2 at h2
    linarith
  have hy_ne : y₁ ≠ y₂ := by
    intro hy
    have h := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu (p₂ - p₁)
    have h21 : p₂ - p₁ = (p₂ - s) - (p₁ - s) := by abel
    have hu21 : ⟪p₂ - p₁, u⟫_ℝ = 0 := (real_inner_comm _ _).trans hu_edge
    have h_rot : ⟪p₂ - p₁, EuclideanGeometry.rot90 u⟫_ℝ = 0 := by
      rw [h21, inner_sub_left]
      change y₂ - y₁ = 0
      rw [hy, sub_self]
    rw [hu21, h_rot] at h
    have hp21_ne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hpos : 0 < ‖p₂ - p₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp21_ne)
    linarith
  have hy_sum : y₁ + y₂ = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with h | h
    · exact absurd h hy_ne
    · linarith
  set m : EuclideanSpace ℝ (Fin 2) := midpoint ℝ p₁ p₂
  have hms : m - s = (2 : ℝ)⁻¹ • ((p₁ - s) + (p₂ - s)) := by
    dsimp [m]
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hms_u : ⟪m - s, u⟫_ℝ = x := by
    rw [hms, real_inner_smul_left, inner_add_left, hx1, hx2]
    ring
  have hms_rot : ⟪m - s, EuclideanGeometry.rot90 u⟫_ℝ = 0 := by
    rw [hms, real_inner_smul_left, inner_add_left]
    change (2 : ℝ)⁻¹ * (y₁ + y₂) = 0
    rw [hy_sum, mul_zero]
  have hms_norm_sq : ‖m - s‖ ^ 2 = x ^ 2 := by
    have h := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu (m - s)
    rw [hms_u, hms_rot] at h
    linarith
  have h_inner_p12 : ⟪p₁ - s, p₂ - s⟫_ℝ = rad * rad * Real.cos θ := by
    have h := (InnerProductGeometry.cos_angle_mul_norm_mul_norm (p₁ -ᵥ s) (p₂ -ᵥ s)).symm
    change ⟪p₁ - s, p₂ - s⟫_ℝ = Real.cos θ * (‖p₁ - s‖ * ‖p₂ - s‖) at h
    rw [← dist_eq_norm p₁ s, ← dist_eq_norm p₂ s, hp₁, hp₂] at h
    linarith
  have hms_cos_sq : ‖m - s‖ ^ 2 = (rad * Real.cos (θ / 2)) ^ 2 := by
    have hp21_in : ⟪p₂ - s, p₁ - s⟫_ℝ = rad * rad * Real.cos θ :=
      (real_inner_comm _ _).trans h_inner_p12
    rw [← real_inner_self_eq_norm_sq, hms, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← dist_eq_norm p₁ s, ← dist_eq_norm p₂ s, hp₁, hp₂, h_inner_p12, hp21_in]
    have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    rw [hcos]
    ring
  have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hx_val : x = rad * Real.cos (θ / 2) :=
    (sq_eq_sq₀ hx_nn (mul_nonneg hr_pos.le hcos_nn)).mp (hms_norm_sq.symm.trans hms_cos_sq)
  exact measureReal_circularSegment_eq_sector_sub_triangle
    hr_pos hθ0 hθπ hu hp₁ hp₂ hne hx_val ((real_inner_comm _ _).trans (hx2.trans hx_val))

/-- Geometric sector-minus-triangle decomposition for Region A. -/
theorem measureReal_regionA_eq_sector_sub_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionA A B C) =
      volume.real (circularSector (pointD A B) (dist A B / 2)
        (dirAngle (unitOutward A C B)) (∠ C (pointD A B) A)) -
        volume.real (convexHull ℝ ({pointD A B, A, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have h_nc : ¬Collinear ℝ ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
      ext x; simp; tauto
    rw [hset]
    exact not_collinear_ABC h_right h_a h_b
  have hr_pos : 0 < dist A B / 2 := half_pos (dist_A_B_pos h_right h_a)
  have hp₂ : dist C (midpoint ℝ A B) = dist A B / 2 := by
    rw [dist_comm]
    exact dist_D_C h_right
  have hθ0_t : 0 < theta A B C := theta_pos h_right h_a
  have hθπ_t : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  have hang : ∠ A (midpoint ℝ A B) C = π - 2 * theta A B C :=
    (EuclideanGeometry.angle_comm A (pointD A B) C).trans
      (angle_C_D_A_eq_pi_sub_two_theta h_right h_a h_b)
  have h_main := measureReal_circularSegment_unitOutward_eq_sector_sub_triangle
    h_nc hr_pos hp₂ (by linarith) (by linarith)
  rw [EuclideanGeometry.angle_comm A (midpoint ℝ A B) C, ← pointD_def, ← regionA_def] at h_main
  exact h_main

/-- Geometric sector-minus-triangle decomposition for Region B. -/
theorem measureReal_regionB_eq_sector_sub_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionB A B C) =
      volume.real (circularSector (pointD A B) (dist A B / 2)
        (dirAngle (unitOutward B C A)) (∠ C (pointD A B) B)) -
        volume.real (convexHull ℝ ({pointD A B, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have h_nc : ¬Collinear ℝ ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
      ext x; simp; tauto
    rw [hset]
    exact not_collinear_ABC h_right h_a h_b
  have hr_pos : 0 < dist B A / 2 := by
    rw [dist_comm]
    exact half_pos (dist_A_B_pos h_right h_a)
  have hp₂ : dist C (midpoint ℝ B A) = dist B A / 2 := by
    rw [dist_comm C, midpoint_comm B A, dist_comm B A]
    exact dist_D_C h_right
  have hθ0_t : 0 < theta A B C := theta_pos h_right h_a
  have hθπ_t : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  have hang : ∠ B (midpoint ℝ B A) C = 2 * theta A B C := by
    rw [midpoint_comm B A, ← pointD_def, EuclideanGeometry.angle_comm B (pointD A B) C]
    exact angle_C_D_B_eq_two_theta h_right h_a h_b
  have h_main := measureReal_circularSegment_unitOutward_eq_sector_sub_triangle
    h_nc hr_pos hp₂ (by linarith) (by linarith)
  rw [midpoint_comm B A, dist_comm B A, EuclideanGeometry.angle_comm B (midpoint ℝ A B) C,
    ← pointD_def, ← regionB_def] at h_main
  exact h_main

/-- Geometric sector-minus-triangle decomposition for Region C. -/
theorem measureReal_regionC_eq_sector_sub_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionC A B C) =
      volume.real (circularSector (pointE A C) (dist A C / 2)
        (dirAngle (unitOutward A (pointG A B C) C)) (∠ A (pointE A C) (pointG A B C))) -
        volume.real (convexHull ℝ ({pointE A C, A, pointG A B C} :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
  have h_nc : ¬Collinear ℝ ({A, pointG A B C, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    not_collinear_of_angle_eq_pi_div_two (pointG_ne_A h_right h_a h_b).symm
      (pointG_ne_C h_right h_a h_b).symm (angle_A_G_C_eq_pi_div_two A B C)
  have hr_pos : 0 < dist A C / 2 := half_pos h_b
  have hp₂ : dist (pointG A B C) (midpoint ℝ A C) = dist A C / 2 := by
    rw [dist_comm]
    exact dist_E_G A B C
  have hθ0_t : 0 < theta A B C := theta_pos h_right h_a
  have hθπ_t : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  have hang : ∠ A (midpoint ℝ A C) (pointG A B C) = π - 2 * theta A B C :=
    angle_A_E_G_eq_pi_sub_two_theta h_right h_a h_b
  have h_main := measureReal_circularSegment_unitOutward_eq_sector_sub_triangle
    h_nc hr_pos hp₂ (by linarith) (by linarith)
  rw [← pointE_def, ← regionC_def] at h_main
  exact h_main

/-- Geometric sector-minus-triangle decomposition for Region D. -/
theorem measureReal_regionD_eq_sector_sub_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionD A B C) =
      volume.real (circularSector (pointE A C) (dist A C / 2)
        (dirAngle (unitOutward C (pointG A B C) A)) (∠ C (pointE A C) (pointG A B C))) -
        volume.real (convexHull ℝ ({pointE A C, C, pointG A B C} :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
  have h_nc : ¬Collinear ℝ ({C, pointG A B C, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({C, pointG A B C, A} : Set (EuclideanSpace ℝ (Fin 2))) =
        {A, pointG A B C, C} := by
      ext x; simp; tauto
    rw [hset]
    exact not_collinear_of_angle_eq_pi_div_two (pointG_ne_A h_right h_a h_b).symm
      (pointG_ne_C h_right h_a h_b).symm (angle_A_G_C_eq_pi_div_two A B C)
  have hr_pos : 0 < dist C A / 2 := by
    rw [dist_comm]
    exact half_pos h_b
  have hp₂ : dist (pointG A B C) (midpoint ℝ C A) = dist C A / 2 := by
    rw [dist_comm (pointG A B C), midpoint_comm C A, dist_comm C A]
    exact dist_E_G A B C
  have hθ0_t : 0 < theta A B C := theta_pos h_right h_a
  have hθπ_t : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  have hang : ∠ C (midpoint ℝ C A) (pointG A B C) = 2 * theta A B C := by
    rw [midpoint_comm C A]
    exact angle_C_E_G_eq_two_theta h_right h_a h_b
  have h_main := measureReal_circularSegment_unitOutward_eq_sector_sub_triangle
    h_nc hr_pos hp₂ (by linarith) (by linarith)
  rw [midpoint_comm C A, dist_comm C A, ← pointE_def, ← regionD_def] at h_main
  exact h_main

/-- Geometric sector-minus-triangle decomposition for Region E. -/
theorem measureReal_regionE_eq_sector_sub_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionE A B C) =
      volume.real (circularSector (pointF B C) (dist B C / 2)
        (dirAngle (unitOutward C (pointG A B C) B)) (∠ C (pointF B C) (pointG A B C))) -
        volume.real (convexHull ℝ ({pointF B C, C, pointG A B C} :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
  have h_nc : ¬Collinear ℝ ({C, pointG A B C, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({C, pointG A B C, B} : Set (EuclideanSpace ℝ (Fin 2))) =
        {B, pointG A B C, C} := by
      ext x; simp; tauto
    rw [hset]
    exact not_collinear_of_angle_eq_pi_div_two (pointG_ne_B h_right h_a h_b).symm
      (pointG_ne_C h_right h_a h_b).symm (angle_B_G_C_eq_pi_div_two A B C)
  have hr_pos : 0 < dist C B / 2 := by
    rw [dist_comm]
    exact half_pos h_a
  have hp₂ : dist (pointG A B C) (midpoint ℝ C B) = dist C B / 2 := by
    rw [dist_comm (pointG A B C), midpoint_comm C B, dist_comm C B]
    exact dist_F_G A B C
  have hθ0_t : 0 < theta A B C := theta_pos h_right h_a
  have hθπ_t : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  have hang : ∠ C (midpoint ℝ C B) (pointG A B C) = π - 2 * theta A B C := by
    rw [midpoint_comm C B]
    exact angle_C_F_G_eq_pi_sub_two_theta h_right h_a h_b
  have h_main := measureReal_circularSegment_unitOutward_eq_sector_sub_triangle
    h_nc hr_pos hp₂ (by linarith) (by linarith)
  rw [midpoint_comm C B, dist_comm C B, ← pointF_def, ← regionE_def] at h_main
  exact h_main

/-- Geometric sector-minus-triangle decomposition for Region F. -/
theorem measureReal_regionF_eq_sector_sub_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionF A B C) =
      volume.real (circularSector (pointF B C) (dist B C / 2)
        (dirAngle (unitOutward B (pointG A B C) C)) (∠ B (pointF B C) (pointG A B C))) -
        volume.real (convexHull ℝ ({pointF B C, B, pointG A B C} :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
  have h_nc : ¬Collinear ℝ ({B, pointG A B C, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    not_collinear_of_angle_eq_pi_div_two (pointG_ne_B h_right h_a h_b).symm
      (pointG_ne_C h_right h_a h_b).symm (angle_B_G_C_eq_pi_div_two A B C)
  have hr_pos : 0 < dist B C / 2 := half_pos h_a
  have hp₂ : dist (pointG A B C) (midpoint ℝ B C) = dist B C / 2 := by
    rw [dist_comm]
    exact dist_F_G A B C
  have hθ0_t : 0 < theta A B C := theta_pos h_right h_a
  have hθπ_t : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  have hang : ∠ B (midpoint ℝ B C) (pointG A B C) = 2 * theta A B C :=
    angle_B_F_G_eq_two_theta h_right h_a h_b
  have h_main := measureReal_circularSegment_unitOutward_eq_sector_sub_triangle
    h_nc hr_pos hp₂ (by linarith) (by linarith)
  rw [← pointF_def, ← regionF_def] at h_main
  exact h_main

/-- Similarity-derived area of Region A (Section 7.2, without `sin` or `cos`):
`(π - 2 * θ) / 8 * c ^ 2 - a * b / 4`. -/
theorem measureReal_regionA_via_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionA A B C) =
      (π - 2 * theta A B C) / 8 * dist A B ^ 2 - dist B C * dist A C / 4 := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [measureReal_regionA_eq_sector_sub_triangle h_right h_a h_b,
    angle_C_D_A_eq_pi_sub_two_theta h_right h_a h_b,
    measureReal_circularSector (by positivity) (by linarith) (by linarith),
    measureReal_triangle_DCA h_right]
  ring

/-- Similarity-derived area of Region B (Section 7.2, without `sin` or `cos`):
`(2 * θ) / 8 * c ^ 2 - a * b / 4`. -/
theorem measureReal_regionB_via_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionB A B C) =
      (2 * theta A B C) / 8 * dist A B ^ 2 - dist B C * dist A C / 4 := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [measureReal_regionB_eq_sector_sub_triangle h_right h_a h_b,
    angle_C_D_B_eq_two_theta h_right h_a h_b,
    measureReal_circularSector (by positivity) (by linarith) (by linarith),
    measureReal_triangle_DCB h_right]
  ring

/-- Similarity-derived area of Region C (Section 7.2, without `sin` or `cos`):
`(π - 2 * θ) / 8 * b ^ 2 - a * b ^ 3 / (4 * c ^ 2)`. -/
theorem measureReal_regionC_via_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionC A B C) =
      (π - 2 * theta A B C) / 8 * dist A C ^ 2 -
        dist B C * dist A C ^ 3 / (4 * dist A B ^ 2) := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [measureReal_regionC_eq_sector_sub_triangle h_right h_a h_b,
    angle_A_E_G_eq_pi_sub_two_theta h_right h_a h_b,
    measureReal_circularSector (by positivity) (by linarith) (by linarith),
    measureReal_triangle_EAG h_right h_a]
  ring

/-- Similarity-derived area of Region D (Section 7.2, without `sin` or `cos`):
`(2 * θ) / 8 * b ^ 2 - a * b ^ 3 / (4 * c ^ 2)`. -/
theorem measureReal_regionD_via_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionD A B C) =
      (2 * theta A B C) / 8 * dist A C ^ 2 -
        dist B C * dist A C ^ 3 / (4 * dist A B ^ 2) := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [measureReal_regionD_eq_sector_sub_triangle h_right h_a h_b,
    angle_C_E_G_eq_two_theta h_right h_a h_b,
    measureReal_circularSector (by positivity) (by linarith) (by linarith),
    measureReal_triangle_ECG h_right h_a]
  ring

/-- Similarity-derived area of Region E (Section 7.2, without `sin` or `cos`):
`(π - 2 * θ) / 8 * a ^ 2 - a ^ 3 * b / (4 * c ^ 2)`. -/
theorem measureReal_regionE_via_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionE A B C) =
      (π - 2 * theta A B C) / 8 * dist B C ^ 2 -
        dist B C ^ 3 * dist A C / (4 * dist A B ^ 2) := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [measureReal_regionE_eq_sector_sub_triangle h_right h_a h_b,
    angle_C_F_G_eq_pi_sub_two_theta h_right h_a h_b,
    measureReal_circularSector (by positivity) (by linarith) (by linarith),
    measureReal_triangle_FCG h_right h_a]
  ring

/-- Similarity-derived area of Region F (Section 7.2, without `sin` or `cos`):
`(2 * θ) / 8 * a ^ 2 - a ^ 3 * b / (4 * c ^ 2)`. -/
theorem measureReal_regionF_via_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionF A B C) =
      (2 * theta A B C) / 8 * dist B C ^ 2 -
        dist B C ^ 3 * dist A C / (4 * dist A B ^ 2) := by
  have hθ0 : 0 < theta A B C := theta_pos h_right h_a
  have hθπ : theta A B C < π / 2 := theta_lt_pi_div_two h_right h_b
  rw [measureReal_regionF_eq_sector_sub_triangle h_right h_a h_b,
    angle_B_F_G_eq_two_theta h_right h_a h_b,
    measureReal_circularSector (by positivity) (by linarith) (by linarith),
    measureReal_triangle_FBG h_right h_a]
  ring

end Papers.arxiv_2507_02896
