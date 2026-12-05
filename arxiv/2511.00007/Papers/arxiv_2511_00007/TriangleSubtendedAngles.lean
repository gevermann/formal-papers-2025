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

public import Papers.arxiv_2511_00007.ChordSubtendedAngles
public import Papers.arxiv_2511_00007.PythagoreanCenter

/-!
# Right-Triangle Subtended Angle Constancy and Parabolic Center Erratum

Formalization under standard Lean axioms of triangle-level focal and central subtended angle
constancy across all three sides of a right triangle with constant side-to-sagitta ratios,
together with the parabolic center non-existence erratum counterexample and concrete `(3, 4, 5)`
elliptic and hyperbolic right-triangle witnesses.

## Main declarations

* **Right-triangle angle constancy**: `rightTriangle_focal_angles_eq`,
  `rightTriangle_central_angles_eq`, `rightTriangle_nonfocalEllipse_central_angles_eq`,
  `rightTriangle_nonfocalEllipse_focal_angles_eq`.
* **Source-errata counterexample and concrete witnesses**: `errata_parabola_no_center`,
  `subtendedAngles_rightTriangle345_witness`, `subtendedAngles_rightTriangle345_hyperbola_witness`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Lemma 2.2 (`\label{angulo}`, Fig. 4) applied to the three symmetric conics on the sides of a
  right triangle.

## Formalization Notes

* Lemma 2.2 asserts constancy of the angle subtended by each side from the
  centre of the respective conic for all fixed eccentricities `e ∈ [0, +∞)`, including parabolas
  (`e = 1`), whereas a non-degenerate parabola has no centre of point symmetry
  (`errata_parabola_no_center`).
-/

@[expose] public section

open EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

/-! ### Section 1: Triangle-Level Angle Constancy Across All Three Sides of a Right Triangle -/

section RightTriangleSubtendedAngles

private lemma rightTriangle_side_frames
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2) :
    (T.points 1 ≠ T.points 2 ∧ ‖outwardNormal1 T‖ = 1 ∧
      ⟪outwardNormal1 T, T.points 2 - T.points 1⟫_ℝ = 0) ∧
    (T.points 2 ≠ T.points 0 ∧ ‖outwardNormal2 T‖ = 1 ∧
      ⟪outwardNormal2 T, T.points 0 - T.points 2⟫_ℝ = 0) ∧
    (T.points 0 ≠ T.points 1 ∧ ‖outwardNormal3 T‖ = 1 ∧
      ⟪outwardNormal3 T, T.points 1 - T.points 0⟫_ℝ = 0) :=
  ⟨⟨T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2), norm_outwardNormal1 T hright,
      inner_outwardNormal1_hypotenuse T hright⟩,
    ⟨T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0), norm_outwardNormal2 T,
      inner_outwardNormal2_leg2 T hright⟩,
    ⟨T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1), norm_outwardNormal3 T,
      inner_outwardNormal3_leg3 T hright⟩⟩

/-- Constancy of the focal subtended angles across all three sides of a right triangle `T`
for any fixed eccentricity `e ≥ 0` and positive sagittae `f₁, f₂, f₃` maintaining constant
side-to-sagitta ratios. -/
theorem rightTriangle_focal_angles_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {e f₁ f₂ f₃ : ℝ} (he : 0 ≤ e) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hratio₁₂ : sideLength1 T / f₁ = sideLength2 T / f₂)
    (hratio₂₃ : sideLength2 T / f₂ = sideLength3 T / f₃) :
    let F₁ := unifiedChordFocus (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let F₂ := unifiedChordFocus (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let F₃ := unifiedChordFocus (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    angle (T.points 1) F₁ (T.points 2) = angle (T.points 2) F₂ (T.points 0) ∧
      angle (T.points 2) F₂ (T.points 0) = angle (T.points 0) F₃ (T.points 1) := by
  obtain ⟨⟨h12, hn1, ho1⟩, ⟨h20, hn2, ho2⟩, ⟨h01, hn3, ho3⟩⟩ :=
    rightTriangle_side_frames T hright
  rw [sideLength1_def, sideLength2_def] at hratio₁₂
  rw [sideLength2_def, sideLength3_def] at hratio₂₃
  exact ⟨angle_unifiedChordFocus_const h12 hn1 ho1 h20 hn2 ho2 he hf₁ hf₂ hratio₁₂,
    angle_unifiedChordFocus_const h20 hn2 ho2 h01 hn3 ho3 he hf₂ hf₃ hratio₂₃⟩

/-- Constancy of the central subtended angles across all three sides of a right triangle `T`
for any fixed central-conic eccentricity `e ≥ 0`, `e ≠ 1` (circles `e = 0`, ellipses `0 < e < 1`,
hyperbolas `e > 1`), and positive sagittae `f₁, f₂, f₃` maintaining constant side-to-sagitta
ratios. -/
theorem rightTriangle_central_angles_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {e f₁ f₂ f₃ : ℝ} (he0 : 0 ≤ e) (he1 : e ≠ 1)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hratio₁₂ : sideLength1 T / f₁ = sideLength2 T / f₂)
    (hratio₂₃ : sideLength2 T / f₂ = sideLength3 T / f₃) :
    let C₁ := centralConicCenter (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let C₂ := centralConicCenter (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let C₃ := centralConicCenter (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    angle (T.points 1) C₁ (T.points 2) = angle (T.points 2) C₂ (T.points 0) ∧
      angle (T.points 2) C₂ (T.points 0) = angle (T.points 0) C₃ (T.points 1) := by
  obtain ⟨⟨h12, hn1, ho1⟩, ⟨h20, hn2, ho2⟩, ⟨h01, hn3, ho3⟩⟩ :=
    rightTriangle_side_frames T hright
  rw [sideLength1_def, sideLength2_def] at hratio₁₂
  rw [sideLength2_def, sideLength3_def] at hratio₂₃
  exact ⟨angle_centralConicCenter_const h12 hn1 ho1 h20 hn2 ho2 he0 he1 hf₁ hf₂ hratio₁₂,
    angle_centralConicCenter_const h20 hn2 ho2 h01 hn3 ho3 he0 he1 hf₂ hf₃ hratio₂₃⟩

/-- Constancy of the central subtended angles across all three sides of a right triangle `T`
for non-focal-axis ellipses (`0 < e < 1`) with constant side-to-sagitta ratios. -/
theorem rightTriangle_nonfocalEllipse_central_angles_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {e f₁ f₂ f₃ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hratio₁₂ : sideLength1 T / f₁ = sideLength2 T / f₂)
    (hratio₂₃ : sideLength2 T / f₂ = sideLength3 T / f₃) :
    let C₁ := nonfocalEllipseCenter (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let C₂ := nonfocalEllipseCenter (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let C₃ := nonfocalEllipseCenter (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    angle (T.points 1) C₁ (T.points 2) = angle (T.points 2) C₂ (T.points 0) ∧
      angle (T.points 2) C₂ (T.points 0) = angle (T.points 0) C₃ (T.points 1) := by
  obtain ⟨⟨h12, hn1, ho1⟩, ⟨h20, hn2, ho2⟩, ⟨h01, hn3, ho3⟩⟩ :=
    rightTriangle_side_frames T hright
  rw [sideLength1_def, sideLength2_def] at hratio₁₂
  rw [sideLength2_def, sideLength3_def] at hratio₂₃
  exact ⟨angle_nonfocalEllipseCenter_const h12 hn1 ho1 h20 hn2 ho2 hf₁ hf₂ hratio₁₂,
    angle_nonfocalEllipseCenter_const h20 hn2 ho2 h01 hn3 ho3 hf₂ hf₃ hratio₂₃⟩

/-- Constancy of the focal subtended angles across all three sides of a right triangle `T`
for non-focal-axis ellipses (`0 < e < 1`) with constant side-to-sagitta ratios. -/
theorem rightTriangle_nonfocalEllipse_focal_angles_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {e f₁ f₂ f₃ : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hratio₁₂ : sideLength1 T / f₁ = sideLength2 T / f₂)
    (hratio₂₃ : sideLength2 T / f₂ = sideLength3 T / f₃) :
    let F₁ := nonfocalEllipseFocus (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let F₂ := nonfocalEllipseFocus (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let F₃ := nonfocalEllipseFocus (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    angle (T.points 1) F₁ (T.points 2) = angle (T.points 2) F₂ (T.points 0) ∧
      angle (T.points 2) F₂ (T.points 0) = angle (T.points 0) F₃ (T.points 1) := by
  obtain ⟨⟨h12, hn1, ho1⟩, ⟨h20, hn2, ho2⟩, ⟨h01, hn3, ho3⟩⟩ :=
    rightTriangle_side_frames T hright
  rw [sideLength1_def, sideLength2_def] at hratio₁₂
  rw [sideLength2_def, sideLength3_def] at hratio₂₃
  exact ⟨angle_nonfocalEllipseFocus_const h12 hn1 ho1 h20 hn2 ho2 he0 he1 hf₁ hf₂ hratio₁₂,
    angle_nonfocalEllipseFocus_const h20 hn2 ho2 h01 hn3 ho3 he0 he1 hf₂ hf₃ hratio₂₃⟩

end RightTriangleSubtendedAngles

/-! ### Section 2: Source-Errata Counterexample & Right-Triangle Angle Witnesses -/

section ErrataAndWitness

private lemma inner_perp_frame {n u : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hu : ‖u‖ = 1)
    (hnu : ⟪n, u⟫_ℝ = 0) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪x₁ • n + y₁ • u, x₂ • n + y₂ • u⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  have hun : ⟪u, n⟫_ℝ = 0 := by rw [real_inner_comm, hnu]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hu, hnu, hun]
  ring

/-- Non-existence of a center of point symmetry for any non-degenerate parabola (`p ≠ 0`). -/
theorem errata_parabola_no_center (V u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    {p : ℝ} (hp : p ≠ 0) :
    ¬ ∃ C : EuclideanSpace ℝ (Fin 2), ∀ Q : EuclideanSpace ℝ (Fin 2),
      Q ∈ focusDirectrixConic (V + p • u) (perpLine (V - p • u) u) 1 →
        (2 • C - Q) ∈ focusDirectrixConic (V + p • u) (perpLine (V - p • u) u) 1 := by
  rintro ⟨C, hC⟩
  have hrot_norm : ‖rot90 u‖ = 1 := by simpa using hu
  have hrot_orth : ⟪u, rot90 u⟫_ℝ = 0 := inner_self_rot90 u
  set x₀ : ℝ := ⟪C - V, u⟫_ℝ
  set y₀ : ℝ := ⟪C - V, rot90 u⟫_ℝ
  have hquad : ∀ t : ℝ, (2 * y₀ - t) ^ 2 = 4 * p * (2 * x₀ - t ^ 2 / (4 * p)) := by
    intro t
    set Q : EuclideanSpace ℝ (Fin 2) := V + (t ^ 2 / (4 * p)) • u + t • rot90 u
    have hQV : Q - V = (t ^ 2 / (4 * p)) • u + t • rot90 u := by dsimp only [Q]; module
    have hQu : ⟪Q - V, u⟫_ℝ = t ^ 2 / (4 * p) := by
      rw [hQV]; have h := inner_perp_frame hu hrot_norm hrot_orth (t ^ 2 / (4 * p)) t 1 0
      simpa using h
    have hQv : ⟪Q - V, rot90 u⟫_ℝ = t := by
      rw [hQV]; have h := inner_perp_frame hu hrot_norm hrot_orth (t ^ 2 / (4 * p)) t 0 1
      simpa using h
    have hQ_mem : Q ∈ focusDirectrixConic (V + p • u) (perpLine (V - p • u) u) 1 := by
      rw [mem_focusDirectrixConic_iff_parabola hu p, hQu, hQv]; field_simp [hp]
    have h2C := hC Q hQ_mem
    rw [mem_focusDirectrixConic_iff_parabola hu p] at h2C
    have h2CV : (2 • C - Q) - V = (2 : ℝ) • (C - V) - (Q - V) := by module
    have h2C1 : ⟪(2 • C - Q) - V, u⟫_ℝ = 2 * x₀ - t ^ 2 / (4 * p) := by
      rw [h2CV, inner_sub_left, real_inner_smul_left, hQu]
    have h2C2 : ⟪(2 • C - Q) - V, rot90 u⟫_ℝ = 2 * y₀ - t := by
      rw [h2CV, inner_sub_left, real_inner_smul_left, hQv]
    rw [h2C1, h2C2] at h2C
    exact h2C
  have h0 := hquad 0
  have h1 := hquad 1
  have hn1 := hquad (-1)
  have hp0 : 4 * p * (2 * x₀ - (0 : ℝ) ^ 2 / (4 * p)) = 8 * p * x₀ := by ring
  have hp1 : 4 * p * (2 * x₀ - (1 : ℝ) ^ 2 / (4 * p)) = 8 * p * x₀ - 1 := by
    field_simp [hp]; ring
  have hpn1 : 4 * p * (2 * x₀ - (-1 : ℝ) ^ 2 / (4 * p)) = 8 * p * x₀ - 1 := by
    field_simp [hp]; ring
  linarith

/-- Concrete `(3, 4, 5)` right-triangle witness (`e = 3 / 5`, `k = 5`) verifying constant
side-to-sagitta ratios, equal focal and central subtended angles across all three sides, and
exact central half-angle `Real.arctan (320 / 561)`. -/
theorem subtendedAngles_rightTriangle345_witness :
    let T := rightTriangle345
    let e : ℝ := 3 / 5
    let f₁ : ℝ := 1; let f₂ : ℝ := 4 / 5; let f₃ : ℝ := 3 / 5
    let F₁ := unifiedChordFocus (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let F₂ := unifiedChordFocus (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let F₃ := unifiedChordFocus (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    let C₁ := centralConicCenter (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let C₂ := centralConicCenter (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let C₃ := centralConicCenter (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    let S₁ := sagittaPoint (T.points 1) (T.points 2) (outwardNormal1 T) f₁
    (sideLength1 T / f₁ = 5 ∧ sideLength2 T / f₂ = 5 ∧ sideLength3 T / f₃ = 5) ∧
      (angle (T.points 1) F₁ (T.points 2) = angle (T.points 2) F₂ (T.points 0) ∧
        angle (T.points 2) F₂ (T.points 0) = angle (T.points 0) F₃ (T.points 1)) ∧
      (angle (T.points 1) C₁ (T.points 2) = angle (T.points 2) C₂ (T.points 0) ∧
        angle (T.points 2) C₂ (T.points 0) = angle (T.points 0) C₃ (T.points 1)) ∧
      angle (T.points 2) C₁ S₁ = Real.arctan (320 / 561) := by
  intro T e f₁ f₂ f₃ F₁ F₂ F₃ C₁ C₂ C₃ S₁
  have h12 : T.points 1 ≠ T.points 2 := T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hr1 : sideLength1 T / f₁ = 5 := by
    dsimp only [T, f₁]; rw [sideLength1_rightTriangle345]; norm_num
  have hr2 : sideLength2 T / f₂ = 5 := by
    dsimp only [T, f₂]; rw [sideLength2_rightTriangle345]; norm_num
  have hr3 : sideLength3 T / f₃ = 5 := by
    dsimp only [T, f₃]; rw [sideLength3_rightTriangle345]; norm_num
  have hfocal := rightTriangle_focal_angles_eq T rightTriangle345_rightAngle
    (by norm_num : (0 : ℝ) ≤ e) (by norm_num : (0 : ℝ) < f₁) (by norm_num : (0 : ℝ) < f₂)
    (by norm_num : (0 : ℝ) < f₃) (hr1.trans hr2.symm) (hr2.trans hr3.symm)
  have hcentral := rightTriangle_central_angles_eq T rightTriangle345_rightAngle
    (by norm_num : (0 : ℝ) ≤ e) (by norm_num : e ≠ 1) (by norm_num : (0 : ℝ) < f₁)
    (by norm_num : (0 : ℝ) < f₂) (by norm_num : (0 : ℝ) < f₃)
    (hr1.trans hr2.symm) (hr2.trans hr3.symm)
  have hk_bound : 2 * Real.sqrt (1 - e ^ 2) < dist (T.points 1) (T.points 2) / f₁ := by
    rw [← sideLength1_def, hr1]
    have hsq : 1 - e ^ 2 = (4 / 5 : ℝ) ^ 2 := by dsimp only [e]; norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num
  have hhalf := angle_ellipseCenter_half h12 (norm_outwardNormal1 T rightTriangle345_rightAngle)
    (inner_outwardNormal1_hypotenuse T rightTriangle345_rightAngle)
    (by norm_num : (0 : ℝ) < e) (by norm_num : e < 1) (by norm_num : (0 : ℝ) < f₁) hk_bound
  rw [← sideLength1_def, hr1, ellipseCentralHalfAngle_def] at hhalf
  have harg : 4 * (5 : ℝ) * (1 - e ^ 2) / ((5 : ℝ) ^ 2 - 4 * (1 - e ^ 2)) = 320 / 561 := by
    dsimp only [e]; norm_num
  rw [harg] at hhalf
  exact ⟨⟨hr1, hr2, hr3⟩, hfocal, hcentral, hhalf⟩

/-- Concrete `(3, 4, 5)` hyperbolic right-triangle witness (`e = 2`, `k = 5`) verifying the
constructibility bound `2 * √(e ^ 2 - 1) < k`, constant side-to-sagitta ratios, and equal
focal and central subtended angles across all three sides. -/
theorem subtendedAngles_rightTriangle345_hyperbola_witness :
    let T := rightTriangle345
    let e : ℝ := 2
    let f₁ : ℝ := 1; let f₂ : ℝ := 4 / 5; let f₃ : ℝ := 3 / 5
    let F₁ := hyperbolaFocus (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let F₂ := hyperbolaFocus (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let F₃ := hyperbolaFocus (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    let C₁ := hyperbolaCenter (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let C₂ := hyperbolaCenter (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let C₃ := hyperbolaCenter (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    2 * Real.sqrt (e ^ 2 - 1) < sideLength1 T / f₁ ∧
      (sideLength1 T / f₁ = 5 ∧ sideLength2 T / f₂ = 5 ∧ sideLength3 T / f₃ = 5) ∧
      (angle (T.points 1) F₁ (T.points 2) = angle (T.points 2) F₂ (T.points 0) ∧
        angle (T.points 2) F₂ (T.points 0) = angle (T.points 0) F₃ (T.points 1)) ∧
      (angle (T.points 1) C₁ (T.points 2) = angle (T.points 2) C₂ (T.points 0) ∧
        angle (T.points 2) C₂ (T.points 0) = angle (T.points 0) C₃ (T.points 1)) := by
  intro T e f₁ f₂ f₃ F₁ F₂ F₃ C₁ C₂ C₃
  have h12 : T.points 1 ≠ T.points 2 := T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have h20 : T.points 2 ≠ T.points 0 := T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have h01 : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hr1 : sideLength1 T / f₁ = 5 := by
    dsimp only [T, f₁]; rw [sideLength1_rightTriangle345]; norm_num
  have hr2 : sideLength2 T / f₂ = 5 := by
    dsimp only [T, f₂]; rw [sideLength2_rightTriangle345]; norm_num
  have hr3 : sideLength3 T / f₃ = 5 := by
    dsimp only [T, f₃]; rw [sideLength3_rightTriangle345]; norm_num
  have hk_bound : 2 * Real.sqrt (e ^ 2 - 1) < sideLength1 T / f₁ := by
    rw [hr1]
    refine (sq_lt_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by dsimp only [e]; norm_num)]
    dsimp only [e]; norm_num
  have hfocal := rightTriangle_focal_angles_eq T rightTriangle345_rightAngle
    (by norm_num : (0 : ℝ) ≤ e) (by norm_num : (0 : ℝ) < f₁) (by norm_num : (0 : ℝ) < f₂)
    (by norm_num : (0 : ℝ) < f₃) (hr1.trans hr2.symm) (hr2.trans hr3.symm)
  have hcentral := rightTriangle_central_angles_eq T rightTriangle345_rightAngle
    (by norm_num : (0 : ℝ) ≤ e) (by norm_num : e ≠ 1) (by norm_num : (0 : ℝ) < f₁)
    (by norm_num : (0 : ℝ) < f₂) (by norm_num : (0 : ℝ) < f₃)
    (hr1.trans hr2.symm) (hr2.trans hr3.symm)
  refine ⟨hk_bound, ⟨hr1, hr2, hr3⟩, ?_, ?_⟩
  · dsimp only [F₁, F₂, F₃]
    rw [hyperbolaFocus_eq_unified h12 (by norm_num) (by norm_num) (by norm_num),
      hyperbolaFocus_eq_unified h20 (by norm_num) (by norm_num) (by norm_num),
      hyperbolaFocus_eq_unified h01 (by norm_num) (by norm_num) (by norm_num)]
    exact hfocal
  · dsimp only [C₁, C₂, C₃]
    rw [← centralConicCenter_eq_hyperbolaCenter, ← centralConicCenter_eq_hyperbolaCenter,
      ← centralConicCenter_eq_hyperbolaCenter]
    exact hcentral

end ErrataAndWitness

end Papers.arxiv_2511_00007
