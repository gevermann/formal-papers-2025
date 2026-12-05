module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. F. C. Barboza, T. F. Cruz, R. B. Leal,
   "Stereographic Projections on Some Quadric Surfaces", arXiv:2506.08289 (v1),
   https://arxiv.org/abs/2506.08289v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08289.Ellipsoid
public import Papers.arxiv_2506_08289.Paraboloid

/-!
# Horizontal Sections of the Ellipsoid and Elliptical Paraboloid under Stereographic Projection

Formalization of Section 5 (`\section{Results and Applications}\label{section4}`, Subsections
5.1–5.4, Theorems 1–8) of *Stereographic Projections on Some Quadric Surfaces*
(`arXiv:2506.08289v1`; Remark 1 inverse growth duality and asymptotic limits live in
`Papers.arxiv_2506_08289.HorizontalLimits`):

1. Horizontal plane sections `ℰ_d = Σ ∩ {z = d}` (`-c < d < c`) and `𝒫_d = 𝒫 ∩ {z = d}` (`d < c`),
   their semi-axes, horizontal coordinate projections onto `ℝ²`, lifted 3D parametrizations, and
   stereographic images `ℰ_0 = φ⁻¹(ℰ_d)` and `𝒫_0 = ϕ⁻¹(𝒫_d)` on
   `EuclideanGeometry.axisEllipseBoundary 0`.
2. **Theorems 1 & 2** (`ellipsoid_proj_eccentricity`, `paraboloid_proj_eccentricity`): invariance
   of eccentricity under stereographic projection (`e(ℰ_0) = e(ℰ_d)` and `e(𝒫_0) = e(𝒫_d)`),
   including explicit formulas for both `b ≤ a` and `a ≤ b`.
3. **Theorems 3 & 4** (`ellipsoid_proj_curvature`, `paraboloid_proj_curvature`): signed curvature
   scaling `k_{ℰ_0}(t) = ((c - d)/c) k_{ℰ_d}(t)` and `k_{𝒫_0}(t) = ((c - d)/c) k_{𝒫_d}(t)`.
4. **Theorems 5 & 6** (`ellipsoid_proj_arcLength`, `paraboloid_proj_arcLength`): arc-length
   scaling `ℒ_{ℰ_0}(t₀, t) = (c/(c - d)) ℒ_{ℰ_d}(t₀, t)` and
   `ℒ_{𝒫_0}(t₀, t) = (c/(c - d)) ℒ_{𝒫_d}(t₀, t)` via `EuclideanGeometry.curveArcLength`.
5. **Theorems 7 & 8** (`ellipsoid_proj_area`, `paraboloid_proj_area`): area scaling
   `𝒜(ℰ_0) = (c/(c - d))² 𝒜(ℰ_d)` and `𝒜(𝒫_0) = (c/(c - d))² 𝒜(𝒫_d)` (for both `ellipseArea`
   and Lebesgue `MeasureTheory.volume` on `EuclideanGeometry.axisEllipse 0`).

## Main declarations

* `ellipsoidSection`, `image_xy_ellipsoidSection`, `image_ellipsoidProj_section`,
  `ellipsoidSectionCurve_mem`, `image_ellipsoidSectionCurve_Icc`,
  `ellipsoidProj_lift_ellipseCurve`.
* `paraboloidSection`, `image_xy_paraboloidSection`, `image_paraboloidProj_section`,
  `paraboloidSectionCurve_mem`, `image_paraboloidSectionCurve_Icc`,
  `paraboloidProj_lift_ellipseCurve`.
* `ellipsoid_proj_eccentricity` (Theorem 1), `ellipsoid_proj_eccentricity_of_ge`,
  `ellipsoid_proj_eccentricity_of_le`.
* `paraboloid_proj_eccentricity` (Theorem 2), `paraboloid_proj_eccentricity_of_ge`,
  `paraboloid_proj_eccentricity_of_le`.
* `ellipsoid_proj_curvature` (Theorem 3), `paraboloid_proj_curvature` (Theorem 4).
* `ellipsoid_proj_arcLength` (Theorem 5), `paraboloid_proj_arcLength` (Theorem 6).
* `ellipsoid_proj_area`, `ellipsoid_proj_volume` (Theorem 7).
* `paraboloid_proj_area`, `paraboloid_proj_volume` (Theorem 8).

## Source correspondence (`projections.tex`, Section 5)

* `\label{ellipse_intersection}`,
  `\label{parametriza elipse ed}`: `ellipsoidSection`, `ellipsoidSectionSemiA`,
  `ellipsoidSectionSemiB`, `ellipsoidProjSemiA`, `ellipsoidProjSemiB`,
  `image_xy_ellipsoidSection`, `image_ellipsoidProj_section`, `ellipsoidSectionCurve_mem`,
  `image_ellipsoidSectionCurve_Icc`, `ellipsoidProj_lift_ellipseCurve`.
* `\label{teorema1}`: `ellipsoid_proj_eccentricity`, `ellipsoid_proj_eccentricity_of_ge`,
  `ellipsoid_proj_eccentricity_of_le`.
* `\label{paraboloide_intersection}`, `\label{parametriza paraboloide Pd}`: `paraboloidSection`,
  `paraboloidSectionSemiA`, `paraboloidSectionSemiB`, `paraboloidProjSemiA`,
  `paraboloidProjSemiB`, `image_xy_paraboloidSection`, `image_paraboloidProj_section`,
  `paraboloidSectionCurve_mem`, `image_paraboloidSectionCurve_Icc`,
  `paraboloidProj_lift_ellipseCurve`.
* `\label{teorema2}`: `paraboloid_proj_eccentricity`, `paraboloid_proj_eccentricity_of_ge`,
  `paraboloid_proj_eccentricity_of_le`.
* `\label{teorema3}`, `\label{curvatura1}`: `ellipsoid_section_curvature`,
  `ellipsoid_proj_curvature_formula`, `ellipsoid_proj_curvature`.
* `\label{teorema4}`, `\label{k0 paraboloide}`: `paraboloid_section_curvature`,
  `paraboloid_proj_curvature_formula`, `paraboloid_proj_curvature`.
* `\label{teorema5}`, `\label{L_E0}`: `ellipsoid_proj_arcLength`,
  `ellipsoid_proj_perimeter`.
* `\label{teorema6}`: `paraboloid_proj_arcLength`, `paraboloid_proj_perimeter`.
* `\label{teorema7}`, `\label{area a0}`: `ellipsoid_section_area`,
  `ellipsoid_proj_area_formula`, `ellipsoid_proj_area`, `ellipsoid_proj_volume`.
* `\label{teorema8}`: `paraboloid_section_area`, `paraboloid_proj_area_formula`,
  `paraboloid_proj_area`, `paraboloid_proj_volume`.

## Formalization notes

None.
-/

public section

open MeasureTheory Set
open scoped Real EuclideanSpace

namespace Papers.arxiv_2506_08289

/-! ### Section 1: Horizontal Sections and Projected Ellipses -/

section HorizontalSectionGeometry

/-- The horizontal plane section `ℰ_d = {(x, y, z) ∈ Σ | z = d}` of the ellipsoid `Σ`. -/
@[expose] def ellipsoidSection (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ ellipsoidSet a b c | p 2 = d}

theorem ellipsoidSection_def (a b c d : ℝ) :
    ellipsoidSection a b c d = {p ∈ ellipsoidSet a b c | p 2 = d} := rfl

/-- Semi-axis `A = (a √(c² - d²)) / c` of the ellipsoid horizontal section `ℰ_d`. -/
@[expose] noncomputable def ellipsoidSectionSemiA (a c d : ℝ) : ℝ :=
  a * Real.sqrt (c ^ 2 - d ^ 2) / c

theorem ellipsoidSectionSemiA_def (a c d : ℝ) :
    ellipsoidSectionSemiA a c d = a * Real.sqrt (c ^ 2 - d ^ 2) / c := rfl

/-- Semi-axis `B = (b √(c² - d²)) / c` of the ellipsoid horizontal section `ℰ_d`. -/
@[expose] noncomputable def ellipsoidSectionSemiB (b c d : ℝ) : ℝ :=
  b * Real.sqrt (c ^ 2 - d ^ 2) / c

theorem ellipsoidSectionSemiB_def (b c d : ℝ) :
    ellipsoidSectionSemiB b c d = b * Real.sqrt (c ^ 2 - d ^ 2) / c := rfl

/-- Semi-axis `A₀ = (a √(c² - d²)) / (c - d)` of the projected ellipse `ℰ_0 = φ⁻¹(ℰ_d)`. -/
@[expose] noncomputable def ellipsoidProjSemiA (a c d : ℝ) : ℝ :=
  a * Real.sqrt (c ^ 2 - d ^ 2) / (c - d)

theorem ellipsoidProjSemiA_def (a c d : ℝ) :
    ellipsoidProjSemiA a c d = a * Real.sqrt (c ^ 2 - d ^ 2) / (c - d) := rfl

/-- Semi-axis `B₀ = (b √(c² - d²)) / (c - d)` of the projected ellipse `ℰ_0 = φ⁻¹(ℰ_d)`. -/
@[expose] noncomputable def ellipsoidProjSemiB (b c d : ℝ) : ℝ :=
  b * Real.sqrt (c ^ 2 - d ^ 2) / (c - d)

theorem ellipsoidProjSemiB_def (b c d : ℝ) :
    ellipsoidProjSemiB b c d = b * Real.sqrt (c ^ 2 - d ^ 2) / (c - d) := rfl

theorem ellipsoidSectionSemiA_pos {a c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) : 0 < ellipsoidSectionSemiA a c d :=
  div_pos (mul_pos ha (Real.sqrt_pos.mpr (by nlinarith))) hc

theorem ellipsoidSectionSemiB_pos {b c d : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) : 0 < ellipsoidSectionSemiB b c d :=
  ellipsoidSectionSemiA_pos hb hc hlo hhi

theorem ellipsoidProjSemiA_pos {a c d : ℝ} (ha : 0 < a) (hlo : -c < d) (hhi : d < c) :
    0 < ellipsoidProjSemiA a c d :=
  div_pos (mul_pos ha (Real.sqrt_pos.mpr (by nlinarith))) (sub_pos.mpr hhi)

theorem ellipsoidProjSemiB_pos {b c d : ℝ} (hb : 0 < b) (hlo : -c < d) (hhi : d < c) :
    0 < ellipsoidProjSemiB b c d := ellipsoidProjSemiA_pos hb hlo hhi

theorem ellipsoidProjSemiA_eq_scale (a : ℝ) {c d : ℝ} (hc : c ≠ 0) (hcd : c - d ≠ 0) :
    ellipsoidProjSemiA a c d = (c / (c - d)) * ellipsoidSectionSemiA a c d := by
  rw [ellipsoidProjSemiA_def, ellipsoidSectionSemiA_def]; field_simp [hc, hcd]

theorem ellipsoidProjSemiB_eq_scale (b : ℝ) {c d : ℝ} (hc : c ≠ 0) (hcd : c - d ≠ 0) :
    ellipsoidProjSemiB b c d = (c / (c - d)) * ellipsoidSectionSemiB b c d :=
  ellipsoidProjSemiA_eq_scale b hc hcd

/-- The stereographic projection `φ⁻¹(ℰ_d)` of the horizontal section `ℰ_d` (`-c < d < c`) equals
the planar ellipse `x² / A₀² + y² / B₀² = 1`. -/
theorem image_ellipsoidProj_section {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) :
    ellipsoidProj c '' ellipsoidSection a b c d =
      EuclideanGeometry.axisEllipseBoundary 0
        (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  have hsub : c - d ≠ 0 := (sub_pos.mpr hhi).ne'
  have hsr : Real.sqrt (c ^ 2 - d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hcd).ne'
  have hsq : Real.sqrt (c ^ 2 - d ^ 2) ^ 2 = c ^ 2 - d ^ 2 := Real.sq_sqrt hcd.le
  ext q; rw [mem_axisEllipseBoundary_zero_iff, mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [ellipsoidSection_def, mem_sep_iff, mem_ellipsoidSet_iff] at hp
    rcases hp with ⟨hpS, hpz⟩
    rw [ellipsoidProj_def, vec2_apply_zero, vec2_apply_one, hpz,
      ellipsoidProjSemiA_def, ellipsoidProjSemiB_def]
    rw [show (c * p 0 / (c - d) / (a * Real.sqrt (c ^ 2 - d ^ 2) / (c - d))) ^ 2 +
        (c * p 1 / (c - d) / (b * Real.sqrt (c ^ 2 - d ^ 2) / (c - d))) ^ 2 =
        (p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2) * c ^ 2 / Real.sqrt (c ^ 2 - d ^ 2) ^ 2 by
      field_simp [ha.ne', hb.ne', hsub, hsr], hsq,
      show p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 = 1 - d ^ 2 / c ^ 2 by rw [← hpS, hpz]; ring]
    field_simp [hc.ne', hcd.ne']
  · intro hq
    refine ⟨vec3 ((c - d) / c * q 0) ((c - d) / c * q 1) d, ?_, ?_⟩
    · rw [ellipsoidSection_def, mem_sep_iff, mem_ellipsoidSet_iff]
      refine ⟨?_, rfl⟩
      rw [vec3_apply_zero, vec3_apply_one, vec3_apply_two,
        ellipsoidProjSemiA_def, ellipsoidProjSemiB_def] at *
      rw [show (q 0 / (a * Real.sqrt (c ^ 2 - d ^ 2) / (c - d))) ^ 2 +
          (q 1 / (b * Real.sqrt (c ^ 2 - d ^ 2) / (c - d))) ^ 2 =
          (q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2) * (c - d) ^ 2 / Real.sqrt (c ^ 2 - d ^ 2) ^ 2 by
        field_simp [ha.ne', hb.ne', hsub, hsr], hsq, div_eq_one_iff_eq hcd.ne'] at hq
      rw [show ((c - d) / c * q 0) ^ 2 / a ^ 2 + ((c - d) / c * q 1) ^ 2 / b ^ 2 + d ^ 2 / c ^ 2 =
          ((q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2) * (c - d) ^ 2 + d ^ 2) / c ^ 2 by
        field_simp [ha.ne', hb.ne', hc.ne'], hq]
      field_simp [hc.ne']; ring
    · rw [ellipsoidProj_def, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      ext i; fin_cases i <;> simp [vec2_apply_zero, vec2_apply_one] <;> field_simp [hc.ne', hsub]

/-- Projecting the ellipsoid horizontal section `ℰ_d` onto the `xy`-plane yields the planar
ellipse `x² / A² + y² / B² = 1`. -/
theorem image_xy_ellipsoidSection {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) :
    (fun p : EuclideanSpace ℝ (Fin 3) ↦ vec2 (p 0) (p 1)) '' ellipsoidSection a b c d =
      EuclideanGeometry.axisEllipseBoundary 0
        (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  have hsr : Real.sqrt (c ^ 2 - d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hcd).ne'
  have hsq : Real.sqrt (c ^ 2 - d ^ 2) ^ 2 = c ^ 2 - d ^ 2 := Real.sq_sqrt hcd.le
  ext q; rw [mem_axisEllipseBoundary_zero_iff, mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [ellipsoidSection_def, mem_sep_iff, mem_ellipsoidSet_iff] at hp
    rcases hp with ⟨hpS, hpz⟩
    rw [vec2_apply_zero, vec2_apply_one, ellipsoidSectionSemiA_def, ellipsoidSectionSemiB_def]
    rw [show (p 0 / (a * Real.sqrt (c ^ 2 - d ^ 2) / c)) ^ 2 +
        (p 1 / (b * Real.sqrt (c ^ 2 - d ^ 2) / c)) ^ 2 =
        (p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2) * c ^ 2 / Real.sqrt (c ^ 2 - d ^ 2) ^ 2 by
      field_simp [ha.ne', hb.ne', hc.ne', hsr], hsq,
      show p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 = 1 - d ^ 2 / c ^ 2 by rw [← hpS, hpz]; ring]
    field_simp [hc.ne', hcd.ne']
  · intro hq
    refine ⟨vec3 (q 0) (q 1) d, ?_, by simp [vec2_eta]⟩
    rw [ellipsoidSection_def, mem_sep_iff, mem_ellipsoidSet_iff]
    refine ⟨?_, rfl⟩
    rw [vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      ellipsoidSectionSemiA_def, ellipsoidSectionSemiB_def] at *
    rw [show (q 0 / (a * Real.sqrt (c ^ 2 - d ^ 2) / c)) ^ 2 +
        (q 1 / (b * Real.sqrt (c ^ 2 - d ^ 2) / c)) ^ 2 =
        (q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2) * c ^ 2 / Real.sqrt (c ^ 2 - d ^ 2) ^ 2 by
      field_simp [ha.ne', hb.ne', hc.ne', hsr], hsq, div_eq_one_iff_eq hcd.ne'] at hq
    rw [show q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 + d ^ 2 / c ^ 2 =
        ((q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2) * c ^ 2 + d ^ 2) / c ^ 2 by
      field_simp [hc.ne'], hq]
    field_simp [hc.ne']; ring

/-- The lifted trigonometric parametrization `(A cos t, B sin t, d)` lies on the horizontal
section `ℰ_d` of the ellipsoid (`a, b, c > 0`, `-c < d < c`). -/
theorem ellipsoidSectionCurve_mem {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) (t : ℝ) :
    let q := ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) t
    vec3 (q 0) (q 1) d ∈ ellipsoidSection a b c d := by
  dsimp only
  have hmem := ellipseCurve_mem_axisEllipseBoundary
    (ellipsoidSectionSemiA_pos ha hc hlo hhi).ne'
    (ellipsoidSectionSemiB_pos hb hc hlo hhi).ne' t
  rw [← image_xy_ellipsoidSection ha hb hc hlo hhi] at hmem
  rcases hmem with ⟨p, hp, hpq⟩
  have hp2 : p 2 = d := by rw [ellipsoidSection_def, mem_sep_iff] at hp; exact hp.2
  have heq : vec3
      ((ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) t) 0)
      ((ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) t) 1) d = p := by
    rw [← hpq, vec2_apply_zero, vec2_apply_one, ← hp2, vec3_eta]
  rwa [heq]

/-- The lifted trigonometric parametrization `(A cos t, B sin t, d)` on `[0, 2π]` covers the
entire horizontal section `ℰ_d` of the ellipsoid (`a, b, c > 0`, `-c < d < c`). -/
theorem image_ellipsoidSectionCurve_Icc {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) :
    (fun t ↦
        let q := ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) t
        vec3 (q 0) (q 1) d) '' Set.Icc 0 (2 * Real.pi) = ellipsoidSection a b c d := by
  ext p; constructor
  · rintro ⟨t, _, rfl⟩; exact ellipsoidSectionCurve_mem ha hb hc hlo hhi t
  · intro hp
    have hp2 : p 2 = d := by rw [ellipsoidSection_def, mem_sep_iff] at hp; exact hp.2
    have hxy : vec2 (p 0) (p 1) ∈ EuclideanGeometry.axisEllipseBoundary 0
        (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) := by
      rw [← image_xy_ellipsoidSection ha hb hc hlo hhi]; exact ⟨p, hp, rfl⟩
    rw [← image_ellipseCurve_Icc (ellipsoidSectionSemiA_pos ha hc hlo hhi)
      (ellipsoidSectionSemiB_pos hb hc hlo hhi)] at hxy
    rcases hxy with ⟨t, ht, hqt⟩
    refine ⟨t, ht, ?_⟩; dsimp only
    rw [hqt, vec2_apply_zero, vec2_apply_one, ← hp2, vec3_eta]

/-- Stereographic projection `φ⁻¹` maps the lifted parametrization `(A cos t, B sin t, d)` of
`ℰ_d` to the trigonometric parametrization `(A₀ cos t, B₀ sin t)` of `ℰ_0`. -/
theorem ellipsoidProj_lift_ellipseCurve (a b : ℝ) {c d : ℝ} (hc : c ≠ 0) (hcd : c - d ≠ 0)
    (t : ℝ) :
    let q := ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) t
    ellipsoidProj c (vec3 (q 0) (q 1) d) =
      ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) t := by
  dsimp only
  rw [ellipsoidProj_def, ellipseCurve_def, ellipseCurve_def, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two, vec2_apply_zero, vec2_apply_one,
    ellipsoidProjSemiA_eq_scale a hc hcd, ellipsoidProjSemiB_eq_scale b hc hcd, vec2_eq_iff]
  constructor <;> ring

/-- The horizontal plane section `𝒫_d = {(x, y, z) ∈ 𝒫 | z = d}` of the elliptical paraboloid
`𝒫`. -/
@[expose] def paraboloidSection (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ paraboloidSet a b c | p 2 = d}

theorem paraboloidSection_def (a b c d : ℝ) :
    paraboloidSection a b c d = {p ∈ paraboloidSet a b c | p 2 = d} := rfl

/-- Semi-axis `A = a √(c - d)` of the paraboloid horizontal section `𝒫_d`. -/
@[expose] noncomputable def paraboloidSectionSemiA (a c d : ℝ) : ℝ := a * Real.sqrt (c - d)

theorem paraboloidSectionSemiA_def (a c d : ℝ) :
    paraboloidSectionSemiA a c d = a * Real.sqrt (c - d) := rfl

/-- Semi-axis `B = b √(c - d)` of the paraboloid horizontal section `𝒫_d`. -/
@[expose] noncomputable def paraboloidSectionSemiB (b c d : ℝ) : ℝ := b * Real.sqrt (c - d)

theorem paraboloidSectionSemiB_def (b c d : ℝ) :
    paraboloidSectionSemiB b c d = b * Real.sqrt (c - d) := rfl

/-- Semi-axis `A₀ = (c a) / √(c - d)` of the projected ellipse `𝒫_0 = ϕ⁻¹(𝒫_d)`. -/
@[expose] noncomputable def paraboloidProjSemiA (a c d : ℝ) : ℝ := c * a / Real.sqrt (c - d)

theorem paraboloidProjSemiA_def (a c d : ℝ) :
    paraboloidProjSemiA a c d = c * a / Real.sqrt (c - d) := rfl

/-- Semi-axis `B₀ = (c b) / √(c - d)` of the projected ellipse `𝒫_0 = ϕ⁻¹(𝒫_d)`. -/
@[expose] noncomputable def paraboloidProjSemiB (b c d : ℝ) : ℝ := c * b / Real.sqrt (c - d)

theorem paraboloidProjSemiB_def (b c d : ℝ) :
    paraboloidProjSemiB b c d = c * b / Real.sqrt (c - d) := rfl

theorem paraboloidSectionSemiA_pos {a c d : ℝ} (ha : 0 < a) (hhi : d < c) :
    0 < paraboloidSectionSemiA a c d := mul_pos ha (Real.sqrt_pos.mpr (sub_pos.mpr hhi))

theorem paraboloidSectionSemiB_pos {b c d : ℝ} (hb : 0 < b) (hhi : d < c) :
    0 < paraboloidSectionSemiB b c d := paraboloidSectionSemiA_pos hb hhi

theorem paraboloidProjSemiA_pos {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hhi : d < c) :
    0 < paraboloidProjSemiA a c d := div_pos (mul_pos hc ha) (Real.sqrt_pos.mpr (sub_pos.mpr hhi))

theorem paraboloidProjSemiB_pos {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hhi : d < c) :
    0 < paraboloidProjSemiB b c d := paraboloidProjSemiA_pos hb hc hhi

theorem paraboloidProjSemiA_eq_scale (a : ℝ) {c d : ℝ} (hhi : d < c) :
    paraboloidProjSemiA a c d = (c / (c - d)) * paraboloidSectionSemiA a c d := by
  have hcd : 0 < c - d := sub_pos.mpr hhi
  rw [paraboloidProjSemiA_def, paraboloidSectionSemiA_def]
  rw [show c * a / Real.sqrt (c - d) = c * a * Real.sqrt (c - d) / Real.sqrt (c - d) ^ 2 by
    field_simp [(Real.sqrt_pos.mpr hcd).ne'], Real.sq_sqrt hcd.le]
  field_simp [hcd.ne']

theorem paraboloidProjSemiB_eq_scale (b : ℝ) {c d : ℝ} (hhi : d < c) :
    paraboloidProjSemiB b c d = (c / (c - d)) * paraboloidSectionSemiB b c d :=
  paraboloidProjSemiA_eq_scale b hhi

/-- The stereographic projection `ϕ⁻¹(𝒫_d)` of the horizontal section `𝒫_d` (`d < c`) equals the
planar ellipse `x² / A₀² + y² / B₀² = 1`. -/
theorem image_paraboloidProj_section {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hhi : d < c) :
    paraboloidProj c '' paraboloidSection a b c d =
      EuclideanGeometry.axisEllipseBoundary 0
        (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) := by
  have hcd : 0 < c - d := sub_pos.mpr hhi
  have hsr : Real.sqrt (c - d) ≠ 0 := (Real.sqrt_pos.mpr hcd).ne'
  have hsq : Real.sqrt (c - d) ^ 2 = c - d := Real.sq_sqrt hcd.le
  ext q; rw [mem_axisEllipseBoundary_zero_iff, mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [paraboloidSection_def, mem_sep_iff, mem_paraboloidSet_iff] at hp
    rcases hp with ⟨hp𝒫, hpz⟩
    rw [paraboloidProj_def, vec2_apply_zero, vec2_apply_one, hpz,
      paraboloidProjSemiA_def, paraboloidProjSemiB_def]
    rw [show (c * p 0 / (c - d) / (c * a / Real.sqrt (c - d))) ^ 2 +
        (c * p 1 / (c - d) / (c * b / Real.sqrt (c - d))) ^ 2 =
        (p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2) * Real.sqrt (c - d) ^ 2 / (c - d) ^ 2 by
      field_simp [ha.ne', hb.ne', hc.ne', hcd.ne', hsr],
      show p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 = c - d by linarith, hsq]
    field_simp [hcd.ne']
  · intro hq
    refine ⟨vec3 ((c - d) / c * q 0) ((c - d) / c * q 1) d, ?_, ?_⟩
    · rw [paraboloidSection_def, mem_sep_iff, mem_paraboloidSet_iff]
      refine ⟨?_, rfl⟩
      rw [vec3_apply_zero, vec3_apply_one, vec3_apply_two,
        paraboloidProjSemiA_def, paraboloidProjSemiB_def] at *
      rw [show (q 0 / (c * a / Real.sqrt (c - d))) ^ 2 +
          (q 1 / (c * b / Real.sqrt (c - d))) ^ 2 =
          (q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2) * Real.sqrt (c - d) ^ 2 / c ^ 2 by
        field_simp [ha.ne', hb.ne', hc.ne', hsr], hsq,
        div_eq_one_iff_eq (pow_ne_zero 2 hc.ne')] at hq
      rw [show c - ((c - d) / c * q 0) ^ 2 / a ^ 2 - ((c - d) / c * q 1) ^ 2 / b ^ 2 =
          c - (q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2) * (c - d) * (c - d) / c ^ 2 by
        field_simp [ha.ne', hb.ne', hc.ne']; ring, hq]
      field_simp [hc.ne']; ring
    · rw [paraboloidProj_def, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      nth_rw 3 [← vec2_eta q]; rw [vec2_eq_iff]
      constructor <;> · field_simp [hc.ne', hcd.ne']

/-- Projecting the paraboloid horizontal section `𝒫_d` onto the `xy`-plane yields the planar
ellipse `x² / A² + y² / B² = 1`. -/
theorem image_xy_paraboloidSection {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hhi : d < c) :
    (fun p : EuclideanSpace ℝ (Fin 3) ↦ vec2 (p 0) (p 1)) '' paraboloidSection a b c d =
      EuclideanGeometry.axisEllipseBoundary 0
        (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) := by
  have hcd : 0 < c - d := sub_pos.mpr hhi
  have hsr : Real.sqrt (c - d) ≠ 0 := (Real.sqrt_pos.mpr hcd).ne'
  have hsq : Real.sqrt (c - d) ^ 2 = c - d := Real.sq_sqrt hcd.le
  ext q; rw [mem_axisEllipseBoundary_zero_iff, mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [paraboloidSection_def, mem_sep_iff, mem_paraboloidSet_iff] at hp
    rcases hp with ⟨hp𝒫, hpz⟩
    rw [vec2_apply_zero, vec2_apply_one, paraboloidSectionSemiA_def, paraboloidSectionSemiB_def]
    rw [show (p 0 / (a * Real.sqrt (c - d))) ^ 2 + (p 1 / (b * Real.sqrt (c - d))) ^ 2 =
        (p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2) / Real.sqrt (c - d) ^ 2 by
      field_simp [ha.ne', hb.ne', hsr],
      show p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 = c - d by linarith, hsq, div_self hcd.ne']
  · intro hq
    refine ⟨vec3 (q 0) (q 1) d, ?_, by simp [vec2_eta]⟩
    rw [paraboloidSection_def, mem_sep_iff, mem_paraboloidSet_iff]
    refine ⟨?_, rfl⟩
    rw [vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      paraboloidSectionSemiA_def, paraboloidSectionSemiB_def] at *
    rw [show (q 0 / (a * Real.sqrt (c - d))) ^ 2 + (q 1 / (b * Real.sqrt (c - d))) ^ 2 =
        (q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2) / Real.sqrt (c - d) ^ 2 by
      field_simp [ha.ne', hb.ne', hsr], hsq, div_eq_one_iff_eq hcd.ne'] at hq
    linarith

/-- The lifted trigonometric parametrization `(A cos t, B sin t, d)` lies on the horizontal
section `𝒫_d` of the elliptical paraboloid (`a, b > 0`, `d < c`). -/
theorem paraboloidSectionCurve_mem {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hhi : d < c)
    (t : ℝ) :
    let q := ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) t
    vec3 (q 0) (q 1) d ∈ paraboloidSection a b c d := by
  dsimp only
  have hmem := ellipseCurve_mem_axisEllipseBoundary
    (paraboloidSectionSemiA_pos ha hhi).ne'
    (paraboloidSectionSemiB_pos hb hhi).ne' t
  rw [← image_xy_paraboloidSection ha hb hhi] at hmem
  rcases hmem with ⟨p, hp, hpq⟩
  have hp2 : p 2 = d := by rw [paraboloidSection_def, mem_sep_iff] at hp; exact hp.2
  have heq : vec3
      ((ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) t) 0)
      ((ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) t) 1) d = p := by
    rw [← hpq, vec2_apply_zero, vec2_apply_one, ← hp2, vec3_eta]
  rwa [heq]

/-- The lifted trigonometric parametrization `(A cos t, B sin t, d)` on `[0, 2π]` covers the
entire horizontal section `𝒫_d` of the elliptical paraboloid (`a, b > 0`, `d < c`). -/
theorem image_paraboloidSectionCurve_Icc {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hhi : d < c) :
    (fun t ↦
        let q := ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) t
        vec3 (q 0) (q 1) d) '' Set.Icc 0 (2 * Real.pi) = paraboloidSection a b c d := by
  ext p; constructor
  · rintro ⟨t, _, rfl⟩; exact paraboloidSectionCurve_mem ha hb hhi t
  · intro hp
    have hp2 : p 2 = d := by rw [paraboloidSection_def, mem_sep_iff] at hp; exact hp.2
    have hxy : vec2 (p 0) (p 1) ∈ EuclideanGeometry.axisEllipseBoundary 0
        (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) := by
      rw [← image_xy_paraboloidSection ha hb hhi]; exact ⟨p, hp, rfl⟩
    rw [← image_ellipseCurve_Icc (paraboloidSectionSemiA_pos ha hhi)
      (paraboloidSectionSemiB_pos hb hhi)] at hxy
    rcases hxy with ⟨t, ht, hqt⟩
    refine ⟨t, ht, ?_⟩; dsimp only
    rw [hqt, vec2_apply_zero, vec2_apply_one, ← hp2, vec3_eta]

/-- Stereographic projection `ϕ⁻¹` maps the lifted parametrization `(A cos t, B sin t, d)` of
`𝒫_d` to the trigonometric parametrization `(A₀ cos t, B₀ sin t)` of `𝒫_0`. -/
theorem paraboloidProj_lift_ellipseCurve (a b : ℝ) {c d : ℝ} (hhi : d < c) (t : ℝ) :
    let q := ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) t
    paraboloidProj c (vec3 (q 0) (q 1) d) =
      ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) t := by
  dsimp only
  rw [paraboloidProj_def, ellipseCurve_def, ellipseCurve_def, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two, vec2_apply_zero, vec2_apply_one,
    paraboloidProjSemiA_eq_scale a hhi, paraboloidProjSemiB_eq_scale b hhi, vec2_eq_iff]
  constructor <;> ring

end HorizontalSectionGeometry

/-! ### Section 2: Eccentricity Invariance (Theorems 1 and 2) -/

section EccentricityResults

/-- **Theorem 1**: The stereographic projection `φ⁻¹` of the ellipsoid
preserves the eccentricity of every horizontal section `ℰ_d` (`d < c`):
`e(ℰ_0) = e(ℰ_d)`. -/
theorem ellipsoid_proj_eccentricity (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) :
    ellipseEccentricity (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) =
      ellipseEccentricity (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) := by
  rw [ellipsoidProjSemiA_eq_scale a hc.ne' (sub_pos.mpr hhi).ne',
    ellipsoidProjSemiB_eq_scale b hc.ne' (sub_pos.mpr hhi).ne',
    ellipseEccentricity_scale (div_pos hc (sub_pos.mpr hhi))]

/-- Explicit eccentricity formula `e(ℰ_0) = e(ℰ_d) = √(a² - b²) / a` when `0 < b ≤ a`. -/
theorem ellipsoid_proj_eccentricity_of_ge {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) (hab : b ≤ a) :
    ellipseEccentricity (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) =
      Real.sqrt (a ^ 2 - b ^ 2) / a := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  have hle : ellipsoidSectionSemiB b c d ≤ ellipsoidSectionSemiA a c d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)) hc.le
  rw [ellipsoid_proj_eccentricity a b hc hhi, ellipseEccentricity_of_ge hle,
    ellipsoidSectionSemiA_def, ellipsoidSectionSemiB_def,
    show (a * Real.sqrt (c ^ 2 - d ^ 2) / c) ^ 2 - (b * Real.sqrt (c ^ 2 - d ^ 2) / c) ^ 2 =
      (a ^ 2 - b ^ 2) * (Real.sqrt (c ^ 2 - d ^ 2) / c) ^ 2 by ring,
    Real.sqrt_mul (by nlinarith), Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hc.le)]
  field_simp [ha.ne', hc.ne', (Real.sqrt_pos.mpr hcd).ne']

/-- Explicit eccentricity formula `e(ℰ_0) = e(ℰ_d) = √(b² - a²) / b` when `0 < a ≤ b`. -/
theorem ellipsoid_proj_eccentricity_of_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) (hab : a ≤ b) :
    ellipseEccentricity (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) =
      Real.sqrt (b ^ 2 - a ^ 2) / b := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  have hle : ellipsoidSectionSemiA a c d ≤ ellipsoidSectionSemiB b c d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)) hc.le
  rw [ellipsoid_proj_eccentricity a b hc hhi, ellipseEccentricity_of_le hle,
    ellipsoidSectionSemiA_def, ellipsoidSectionSemiB_def,
    show (b * Real.sqrt (c ^ 2 - d ^ 2) / c) ^ 2 - (a * Real.sqrt (c ^ 2 - d ^ 2) / c) ^ 2 =
      (b ^ 2 - a ^ 2) * (Real.sqrt (c ^ 2 - d ^ 2) / c) ^ 2 by ring,
    Real.sqrt_mul (by nlinarith), Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hc.le)]
  field_simp [hb.ne', hc.ne', (Real.sqrt_pos.mpr hcd).ne']

/-- **Theorem 2**: The stereographic projection `ϕ⁻¹` of the elliptical
paraboloid preserves the eccentricity of every horizontal section `𝒫_d` (`d < c`):
`e(𝒫_0) = e(𝒫_d)`. -/
theorem paraboloid_proj_eccentricity (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) :
    ellipseEccentricity (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) =
      ellipseEccentricity (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) := by
  rw [paraboloidProjSemiA_eq_scale a hhi, paraboloidProjSemiB_eq_scale b hhi,
    ellipseEccentricity_scale (div_pos hc (sub_pos.mpr hhi))]

/-- Explicit eccentricity formula `e(𝒫_0) = e(𝒫_d) = √(a² - b²) / a` when `0 < b ≤ a`. -/
theorem paraboloid_proj_eccentricity_of_ge {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hhi : d < c) (hab : b ≤ a) :
    ellipseEccentricity (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) =
      Real.sqrt (a ^ 2 - b ^ 2) / a := by
  have hcd : 0 < c - d := sub_pos.mpr hhi
  have hle : paraboloidSectionSemiB b c d ≤ paraboloidSectionSemiA a c d :=
    mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)
  rw [paraboloid_proj_eccentricity a b hc hhi, ellipseEccentricity_of_ge hle,
    paraboloidSectionSemiA_def, paraboloidSectionSemiB_def,
    show (a * Real.sqrt (c - d)) ^ 2 - (b * Real.sqrt (c - d)) ^ 2 =
      (a ^ 2 - b ^ 2) * Real.sqrt (c - d) ^ 2 by ring,
    Real.sqrt_mul (by nlinarith), Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [ha.ne', (Real.sqrt_pos.mpr hcd).ne']

/-- Explicit eccentricity formula `e(𝒫_0) = e(𝒫_d) = √(b² - a²) / b` when `0 < a ≤ b`. -/
theorem paraboloid_proj_eccentricity_of_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hhi : d < c) (hab : a ≤ b) :
    ellipseEccentricity (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) =
      Real.sqrt (b ^ 2 - a ^ 2) / b := by
  have hcd : 0 < c - d := sub_pos.mpr hhi
  have hle : paraboloidSectionSemiA a c d ≤ paraboloidSectionSemiB b c d :=
    mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)
  rw [paraboloid_proj_eccentricity a b hc hhi, ellipseEccentricity_of_le hle,
    paraboloidSectionSemiA_def, paraboloidSectionSemiB_def,
    show (b * Real.sqrt (c - d)) ^ 2 - (a * Real.sqrt (c - d)) ^ 2 =
      (b ^ 2 - a ^ 2) * Real.sqrt (c - d) ^ 2 by ring,
    Real.sqrt_mul (by nlinarith), Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [hb.ne', (Real.sqrt_pos.mpr hcd).ne']

end EccentricityResults

/-! ### Section 3: Curvature Scaling Relations (Theorems 3 and 4) -/

section CurvatureResults

private lemma planarSignedCurvature_ellipseCurve_scale {A B s : ℝ} (hs : 0 < s) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature (ellipseCurve (s * A) (s * B)) t =
      s⁻¹ * EuclideanGeometry.planarSignedCurvature (ellipseCurve A B) t := by
  rw [planarSignedCurvature_ellipseCurve, planarSignedCurvature_ellipseCurve,
    show (s * A) ^ 2 * Real.sin t ^ 2 + (s * B) ^ 2 * Real.cos t ^ 2 =
      s ^ 2 * (A ^ 2 * Real.sin t ^ 2 + B ^ 2 * Real.cos t ^ 2) by ring,
    Real.mul_rpow (sq_nonneg s) (by positivity), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
  norm_num; field_simp [hs.ne']

/-- Explicit signed curvature of the horizontal section `ℰ_d` (`-c < d < c`):
`k_{ℰ_d}(t) = (a b c) / (√(c² - d²) (a² sin² t + b² cos² t)^(3/2))`. -/
theorem ellipsoid_section_curvature (a b : ℝ) {c d : ℝ} (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) t =
      (a * b * c) / (Real.sqrt (c ^ 2 - d ^ 2) *
          (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  rw [show ellipsoidSectionSemiA a c d = (Real.sqrt (c ^ 2 - d ^ 2) / c) * a by
      rw [ellipsoidSectionSemiA_def]; ring,
    show ellipsoidSectionSemiB b c d = (Real.sqrt (c ^ 2 - d ^ 2) / c) * b by
      rw [ellipsoidSectionSemiB_def]; ring,
    planarSignedCurvature_ellipseCurve_scale (div_pos (Real.sqrt_pos.mpr hcd) hc) t,
    planarSignedCurvature_ellipseCurve]
  field_simp [(Real.sqrt_pos.mpr hcd).ne', hc.ne']

/-- Explicit signed curvature of the projected ellipse `ℰ_0 = φ⁻¹(ℰ_d)` (`-c < d < c`):
`k_{ℰ_0}(t) = (a b (c - d)) / (√(c² - d²) (a² sin² t + b² cos² t)^(3/2))`. -/
theorem ellipsoid_proj_curvature_formula (a b : ℝ) {c d : ℝ} (hlo : -c < d) (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t =
      (a * b * (c - d)) / (Real.sqrt (c ^ 2 - d ^ 2) *
          (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  have hsub : 0 < c - d := sub_pos.mpr hhi
  rw [show ellipsoidProjSemiA a c d = (Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) * a by
      rw [ellipsoidProjSemiA_def]; ring,
    show ellipsoidProjSemiB b c d = (Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) * b by
      rw [ellipsoidProjSemiB_def]; ring,
    planarSignedCurvature_ellipseCurve_scale (div_pos (Real.sqrt_pos.mpr hcd) hsub) t,
    planarSignedCurvature_ellipseCurve]
  field_simp [(Real.sqrt_pos.mpr hcd).ne', hsub.ne']

/-- **Theorem 3**: For `c > 0` and `d < c`, the signed curvatures of the
projected ellipse `ℰ_0` and horizontal section `ℰ_d` satisfy
`k_{ℰ_0}(t) = ((c - d) / c) · k_{ℰ_d}(t)`. -/
theorem ellipsoid_proj_curvature (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t =
      ((c - d) / c) * EuclideanGeometry.planarSignedCurvature
          (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) t := by
  rw [ellipsoidProjSemiA_eq_scale a hc.ne' (sub_pos.mpr hhi).ne',
    ellipsoidProjSemiB_eq_scale b hc.ne' (sub_pos.mpr hhi).ne',
    planarSignedCurvature_ellipseCurve_scale (div_pos hc (sub_pos.mpr hhi)) t, inv_div]

/-- Explicit signed curvature of the paraboloid horizontal section `𝒫_d` (`d < c`):
`k_{𝒫_d}(t) = (a b) / (√(c - d) (a² sin² t + b² cos² t)^(3/2))`. -/
theorem paraboloid_section_curvature (a b : ℝ) {c d : ℝ} (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) t =
      (a * b) / (Real.sqrt (c - d) *
          (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hs : 0 < Real.sqrt (c - d) := Real.sqrt_pos.mpr (sub_pos.mpr hhi)
  rw [show paraboloidSectionSemiA a c d = Real.sqrt (c - d) * a by
      rw [paraboloidSectionSemiA_def]; ring,
    show paraboloidSectionSemiB b c d = Real.sqrt (c - d) * b by
      rw [paraboloidSectionSemiB_def]; ring,
    planarSignedCurvature_ellipseCurve_scale hs t, planarSignedCurvature_ellipseCurve]
  field_simp [hs.ne']

/-- Explicit signed curvature of the projected paraboloid ellipse `𝒫_0 = ϕ⁻¹(𝒫_d)` (`d < c`):
`k_{𝒫_0}(t) = (a b √(c - d)) / (c (a² sin² t + b² cos² t)^(3/2))`. -/
theorem paraboloid_proj_curvature_formula (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t =
      (a * b * Real.sqrt (c - d)) /
        (c * (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hsr : Real.sqrt (c - d) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hhi)).ne'
  rw [show paraboloidProjSemiA a c d = (c / Real.sqrt (c - d)) * a by
      rw [paraboloidProjSemiA_def]; ring,
    show paraboloidProjSemiB b c d = (c / Real.sqrt (c - d)) * b by
      rw [paraboloidProjSemiB_def]; ring,
    planarSignedCurvature_ellipseCurve_scale
      (div_pos hc (Real.sqrt_pos.mpr (sub_pos.mpr hhi))) t,
    planarSignedCurvature_ellipseCurve]
  field_simp [hc.ne', hsr]

/-- **Theorem 4**: For `c > 0` and `d < c`, the signed curvatures of the
projected ellipse `𝒫_0` and horizontal section `𝒫_d` satisfy
`k_{𝒫_0}(t) = ((c - d) / c) · k_{𝒫_d}(t)`. -/
theorem paraboloid_proj_curvature (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t =
      ((c - d) / c) * EuclideanGeometry.planarSignedCurvature
          (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) t := by
  rw [paraboloidProjSemiA_eq_scale a hhi, paraboloidProjSemiB_eq_scale b hhi,
    planarSignedCurvature_ellipseCurve_scale (div_pos hc (sub_pos.mpr hhi)) t, inv_div]

end CurvatureResults

/-! ### Section 4: Arc Length Scaling Relations (Theorems 5 and 6) -/

section ArcLengthResults

/-- **Theorem 5** (`\label{teorema5}`, general interval `[t₀, t]`): For `c > 0` and `d < c`, the
arc lengths of `ℰ_0` and `ℰ_d` satisfy `ℒ_{ℰ_0}(t₀, t) = (c / (c - d)) · ℒ_{ℰ_d}(t₀, t)`. -/
theorem ellipsoid_proj_arcLength (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) (t₀ t : ℝ) :
    EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t =
      (c / (c - d)) * EuclideanGeometry.curveArcLength
          (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) t₀ t := by
  rw [ellipsoidProjSemiA_eq_scale a hc.ne' (sub_pos.mpr hhi).ne',
    ellipsoidProjSemiB_eq_scale b hc.ne' (sub_pos.mpr hhi).ne',
    curveArcLength_ellipseCurve_scale (div_pos hc (sub_pos.mpr hhi)).le t₀ t]

/-- **Theorem 5** (`\label{teorema5}`, closed perimeter over `[0, 2π]`):
`ℒ_{ℰ_0}(0, 2π) = (c / (c - d)) · ℒ_{ℰ_d}(0, 2π)`. -/
theorem ellipsoid_proj_perimeter (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) :
    EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) 0 (2 * Real.pi) =
      (c / (c - d)) * EuclideanGeometry.curveArcLength
          (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d))
          0 (2 * Real.pi) :=
  ellipsoid_proj_arcLength a b hc hhi 0 (2 * Real.pi)

/-- **Theorem 6** (`\label{teorema6}`, general interval `[t₀, t]`): For `c > 0` and `d < c`, the
arc lengths of `𝒫_0` and `𝒫_d` satisfy `ℒ_{𝒫_0}(t₀, t) = (c / (c - d)) · ℒ_{𝒫_d}(t₀, t)`. -/
theorem paraboloid_proj_arcLength (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) (t₀ t : ℝ) :
    EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t =
      (c / (c - d)) * EuclideanGeometry.curveArcLength
          (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) t₀ t := by
  rw [paraboloidProjSemiA_eq_scale a hhi, paraboloidProjSemiB_eq_scale b hhi,
    curveArcLength_ellipseCurve_scale (div_pos hc (sub_pos.mpr hhi)).le t₀ t]

/-- **Theorem 6** (`\label{teorema6}`, closed perimeter over `[0, 2π]`):
`ℒ_{𝒫_0}(0, 2π) = (c / (c - d)) · ℒ_{𝒫_d}(0, 2π)`. -/
theorem paraboloid_proj_perimeter (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hhi : d < c) :
    EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) 0 (2 * Real.pi) =
      (c / (c - d)) * EuclideanGeometry.curveArcLength
          (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d))
          0 (2 * Real.pi) :=
  paraboloid_proj_arcLength a b hc hhi 0 (2 * Real.pi)

end ArcLengthResults

/-! ### Section 5: Area Scaling Relations (Theorems 7 and 8) -/

section AreaResults

/-- Explicit area of the ellipsoid horizontal section `ℰ_d` (`-c < d < c`):
`𝒜(ℰ_d) = (a b / c²) (c² - d²) π`. -/
theorem ellipsoid_section_area (a b : ℝ) {c d : ℝ} (hlo : -c < d) (hhi : d < c) :
    ellipseArea (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) =
      (a * b / c ^ 2) * (c ^ 2 - d ^ 2) * Real.pi := by
  rw [ellipseArea_def, ellipsoidSectionSemiA_def, ellipsoidSectionSemiB_def,
    show Real.pi * (a * Real.sqrt (c ^ 2 - d ^ 2) / c) * (b * Real.sqrt (c ^ 2 - d ^ 2) / c) =
      (a * b / c ^ 2) * Real.sqrt (c ^ 2 - d ^ 2) ^ 2 * Real.pi by ring,
    Real.sq_sqrt (by nlinarith : 0 ≤ c ^ 2 - d ^ 2)]

/-- Explicit area of the projected ellipsoid ellipse `ℰ_0` (`-c < d < c`):
`𝒜(ℰ_0) = (a b / (c - d)²) (c² - d²) π`. -/
theorem ellipsoid_proj_area_formula (a b : ℝ) {c d : ℝ} (hlo : -c < d) (hhi : d < c) :
    ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) =
      (a * b / (c - d) ^ 2) * (c ^ 2 - d ^ 2) * Real.pi := by
  have hsub : c - d ≠ 0 := (sub_pos.mpr hhi).ne'
  rw [ellipseArea_def, ellipsoidProjSemiA_def, ellipsoidProjSemiB_def,
    show Real.pi * (a * Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) *
      (b * Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) =
      (a * b / (c - d) ^ 2) * Real.sqrt (c ^ 2 - d ^ 2) ^ 2 * Real.pi by field_simp [hsub],
    Real.sq_sqrt (by nlinarith : 0 ≤ c ^ 2 - d ^ 2)]

/-- **Theorem 7**: For `c ≠ 0` and `d ≠ c`, the areas of `ℰ_0` and `ℰ_d`
satisfy `𝒜(ℰ_0) = (c / (c - d))² · 𝒜(ℰ_d)`. -/
theorem ellipsoid_proj_area (a b : ℝ) {c d : ℝ} (hc : c ≠ 0) (hcd : c - d ≠ 0) :
    ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) =
      (c / (c - d)) ^ 2 *
        ellipseArea (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) := by
  rw [ellipsoidProjSemiA_eq_scale a hc hcd, ellipsoidProjSemiB_eq_scale b hc hcd,
    ellipseArea_def, ellipseArea_def]; ring

/-- **Theorem 7** (`\label{teorema7}`, Lebesgue measure version): For `a, b, c > 0` and
`-c < d < c`, the 2D Lebesgue measures of the regions bounded by `ℰ_0` and `ℰ_d` satisfy
`vol(ℰ_0) = (c / (c - d))² · vol(ℰ_d)`. -/
theorem ellipsoid_proj_volume {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) :
    (volume (EuclideanGeometry.axisEllipse 0
      (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d))).toReal =
      (c / (c - d)) ^ 2 * (volume (EuclideanGeometry.axisEllipse 0
          (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d))).toReal := by
  rw [volume_axisEllipse_zero (ellipsoidProjSemiA_pos ha hlo hhi)
    (ellipsoidProjSemiB_pos hb hlo hhi),
    volume_axisEllipse_zero (ellipsoidSectionSemiA_pos ha hc hlo hhi)
      (ellipsoidSectionSemiB_pos hb hc hlo hhi),
    ellipsoid_proj_area a b hc.ne' (sub_pos.mpr hhi).ne']

/-- Explicit area of the paraboloid horizontal section `𝒫_d` (`d < c`):
`𝒜(𝒫_d) = a b (c - d) π`. -/
theorem paraboloid_section_area (a b : ℝ) {c d : ℝ} (hhi : d < c) :
    ellipseArea (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) =
      a * b * (c - d) * Real.pi := by
  rw [ellipseArea_def, paraboloidSectionSemiA_def, paraboloidSectionSemiB_def,
    show Real.pi * (a * Real.sqrt (c - d)) * (b * Real.sqrt (c - d)) =
      a * b * Real.sqrt (c - d) ^ 2 * Real.pi by ring, Real.sq_sqrt (sub_pos.mpr hhi).le]

/-- Explicit area of the projected paraboloid ellipse `𝒫_0` (`d < c`):
`𝒜(𝒫_0) = (c² a b / (c - d)) π`. -/
theorem paraboloid_proj_area_formula (a b : ℝ) {c d : ℝ} (hhi : d < c) :
    ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) =
      (c ^ 2 * a * b / (c - d)) * Real.pi := by
  rw [ellipseArea_def, paraboloidProjSemiA_def, paraboloidProjSemiB_def,
    show Real.pi * (c * a / Real.sqrt (c - d)) * (c * b / Real.sqrt (c - d)) =
      (c ^ 2 * a * b / Real.sqrt (c - d) ^ 2) * Real.pi by ring,
    Real.sq_sqrt (sub_pos.mpr hhi).le]

/-- **Theorem 8**: For `d < c`, the areas of `𝒫_0` and `𝒫_d` satisfy
`𝒜(𝒫_0) = (c / (c - d))² · 𝒜(𝒫_d)`. -/
theorem paraboloid_proj_area (a b : ℝ) {c d : ℝ} (hhi : d < c) :
    ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) =
      (c / (c - d)) ^ 2 *
        ellipseArea (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) := by
  rw [paraboloidProjSemiA_eq_scale a hhi, paraboloidProjSemiB_eq_scale b hhi,
    ellipseArea_def, ellipseArea_def]; ring

/-- **Theorem 8** (`\label{teorema8}`, Lebesgue measure version): For `a, b, c > 0` and `d < c`,
the 2D Lebesgue measures of the regions bounded by `𝒫_0` and `𝒫_d` satisfy
`vol(𝒫_0) = (c / (c - d))² · vol(𝒫_d)`. -/
theorem paraboloid_proj_volume {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hhi : d < c) :
    (volume (EuclideanGeometry.axisEllipse 0
      (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d))).toReal =
      (c / (c - d)) ^ 2 * (volume (EuclideanGeometry.axisEllipse 0
          (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d))).toReal := by
  rw [volume_axisEllipse_zero (paraboloidProjSemiA_pos ha hc hhi)
    (paraboloidProjSemiB_pos hb hc hhi),
    volume_axisEllipse_zero (paraboloidSectionSemiA_pos ha hhi)
      (paraboloidSectionSemiB_pos hb hhi),
    paraboloid_proj_area a b hhi]

end AreaResults

end Papers.arxiv_2506_08289
