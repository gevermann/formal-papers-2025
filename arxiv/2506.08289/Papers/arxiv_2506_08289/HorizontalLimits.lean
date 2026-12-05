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

public import Papers.arxiv_2506_08289.HorizontalSections

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Remark 1: Inverse Growth Duality and Asymptotic Limits for Quadric Sections

Formalization of Remark 1 (`projections.tex:1002-1013`) of *Stereographic Projections on Some
Quadric Surfaces* (`arXiv:2506.08289v1`), plus an unconditional non-degenerate witness:

1. **Inverse growth duality**:
   `(k_{ℰ_0}(t) / k_{ℰ_d}(t)) · (ℒ_{ℰ_0}(t₀, t) / ℒ_{ℰ_d}(t₀, t)) = 1`,
   `(k_{ℰ_0}(t) / k_{ℰ_d}(t))² · (𝒜(ℰ_0) / 𝒜(ℰ_d)) = 1`, the corresponding paraboloid ratios,
   and `d`-independent product constancy lemmas for `k · ℒ` and `k² · 𝒜`.
2. **Filter-implication duality (`⟹` arrows of Remark 1)**: direct filter implications
   `k → 0 ⟹ ℒ → +∞ ∧ 𝒜 → +∞`, `ℒ → 0 ⟹ k → +∞`, and `𝒜 → 0 ⟹ k → +∞` for both the
   ellipsoid and the elliptical paraboloid.
3. **Forward and reverse directional limits**: `d → c⁻` (`k → 0`, `ℒ → +∞`, `𝒜 → +∞`),
   `d → (-c)⁺` for `Σ`, and `d → -∞` for `𝒫` (`ℒ → 0`, `𝒜 → 0`, `k → +∞`).
4. **Circle / sphere-section duality**: `k = R⁻¹`, `k² · 𝒜 = π` (and Lebesgue volume version),
   and `k → 0 ⟹ 𝒜 → +∞`, `𝒜 → 0 ⟹ k → +∞`.
5. **Non-degenerate witness**: `quadric_sections_nondegenerate_witness`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2506_08289

/-! ### Section 1: Inverse Curvature–Length–Area Growth Duality -/

section InverseGrowthDuality

private lemma trig_elliptic_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    0 < a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := by
  by_contra hle
  push Not at hle
  have hsin : Real.sin t = 0 := by
    have : a ^ 2 * Real.sin t ^ 2 = 0 := by nlinarith [sq_nonneg (b * Real.cos t)]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 ha))
  have hcos : Real.cos t = 0 := by
    have : b ^ 2 * Real.cos t ^ 2 = 0 := by nlinarith [sq_nonneg (a * Real.sin t)]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hb))
  have h1 := Real.sin_sq_add_cos_sq t
  rw [hsin, hcos] at h1
  norm_num at h1

private lemma planarSignedCurvature_ellipseCurve_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) : 0 < EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t := by
  rw [planarSignedCurvature_ellipseCurve]
  exact div_pos (mul_pos ha hb)
    (Real.rpow_pos_of_pos (trig_elliptic_pos ha.ne' hb.ne' t) _)

private lemma ellipseArea_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : 0 < ellipseArea A B := by
  rw [ellipseArea_def]
  exact mul_pos (mul_pos Real.pi_pos hA) hB

private lemma curveArcLength_ellipsoidProj (a b : ℝ) {c d : ℝ} (hhi : d < c) (t₀ t : ℝ) :
    EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t =
      (Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) *
        EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t := by
  have hs : 0 ≤ Real.sqrt (c ^ 2 - d ^ 2) / (c - d) :=
    div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hhi).le
  rw [show ellipsoidProjSemiA a c d = (Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) * a by
      rw [ellipsoidProjSemiA_def]; ring,
    show ellipsoidProjSemiB b c d = (Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) * b by
      rw [ellipsoidProjSemiB_def]; ring,
    curveArcLength_ellipseCurve_scale hs t₀ t]

private lemma curveArcLength_paraboloidProj (a b : ℝ) {c d : ℝ} (hc : 0 ≤ c) (t₀ t : ℝ) :
    EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t =
      (c / Real.sqrt (c - d)) * EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t := by
  have hs : 0 ≤ c / Real.sqrt (c - d) := div_nonneg hc (Real.sqrt_nonneg _)
  rw [show paraboloidProjSemiA a c d = (c / Real.sqrt (c - d)) * a by
      rw [paraboloidProjSemiA_def]; ring,
    show paraboloidProjSemiB b c d = (c / Real.sqrt (c - d)) * b by
      rw [paraboloidProjSemiB_def]; ring,
    curveArcLength_ellipseCurve_scale hs t₀ t]

private lemma ellipsoid_section_curvature_ne_zero {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < c) (hlo : -c < d) (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
      (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) t ≠ 0 := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  rw [ellipsoid_section_curvature a b hc hlo hhi t]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc.ne')
    (mul_ne_zero (Real.sqrt_pos.mpr hcd).ne'
      (Real.rpow_pos_of_pos (trig_elliptic_pos ha hb t) _).ne')

private lemma paraboloid_section_curvature_ne_zero {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
      (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) t ≠ 0 := by
  rw [paraboloid_section_curvature a b hhi t]
  exact div_ne_zero (mul_ne_zero ha hb)
    (mul_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hhi)).ne'
      (Real.rpow_pos_of_pos (trig_elliptic_pos ha hb t) _).ne')

/-- **Remark 1** (inverse curvature-length growth duality for the ellipsoid):
`(k_{ℰ_0}(t) / k_{ℰ_d}(t)) · (ℒ_{ℰ_0}(t₀, t) / ℒ_{ℰ_d}(t₀, t)) = 1`. -/
theorem ellipsoid_curvature_arcLength_product {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < c) (hlo : -c < d) (hhi : d < c) {t₀ t : ℝ}
    (hL : EuclideanGeometry.curveArcLength
      (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) t₀ t ≠ 0) :
    (EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t /
      EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) t) *
    (EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t /
      EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) t₀ t) = 1 := by
  rw [ellipsoid_proj_curvature a b hc hhi t, ellipsoid_proj_arcLength a b hc hhi t₀ t,
    mul_div_cancel_right₀ _ (ellipsoid_section_curvature_ne_zero ha hb hc hlo hhi t),
    mul_div_cancel_right₀ _ hL]
  field_simp [hc.ne', (sub_pos.mpr hhi).ne']

/-- **Remark 1** (inverse curvature-area growth duality for the ellipsoid):
`(k_{ℰ_0}(t) / k_{ℰ_d}(t))² · (𝒜(ℰ_0) / 𝒜(ℰ_d)) = 1`. -/
theorem ellipsoid_curvature_area_product {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < c) (hlo : -c < d) (hhi : d < c) (t : ℝ) :
    (EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t /
      EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) t) ^ 2 *
    (ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) /
      ellipseArea (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d)) = 1 := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  have hA0 : ellipseArea (ellipsoidSectionSemiA a c d) (ellipsoidSectionSemiB b c d) ≠ 0 := by
    rw [ellipsoid_section_area a b hlo hhi]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hc.ne')) hcd.ne')
      Real.pi_ne_zero
  rw [ellipsoid_proj_curvature a b hc hhi t, ellipsoid_proj_area a b hc.ne' (sub_pos.mpr hhi).ne',
    mul_div_cancel_right₀ _ (ellipsoid_section_curvature_ne_zero ha hb hc hlo hhi t),
    mul_div_cancel_right₀ _ hA0]
  field_simp [hc.ne', (sub_pos.mpr hhi).ne']

/-- **Remark 1** (inverse curvature-area growth duality for the elliptical paraboloid):
`(k_{𝒫_0}(t) / k_{𝒫_d}(t))² · (𝒜(𝒫_0) / 𝒜(𝒫_d)) = 1`. -/
theorem paraboloid_curvature_area_product {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < c) (hhi : d < c) (t : ℝ) :
    (EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t /
      EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) t) ^ 2 *
    (ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) /
      ellipseArea (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) = 1 := by
  have hcd : 0 < c - d := sub_pos.mpr hhi
  have hA0 : ellipseArea (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d) ≠ 0 := by
    rw [paraboloid_section_area a b hhi]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hcd.ne') Real.pi_ne_zero
  rw [paraboloid_proj_curvature a b hc hhi t, paraboloid_proj_area a b hhi,
    mul_div_cancel_right₀ _ (paraboloid_section_curvature_ne_zero ha hb hhi t),
    mul_div_cancel_right₀ _ hA0]
  field_simp [hc.ne', hcd.ne']

/-- **Remark 1** (inverse curvature-length growth duality for the elliptical paraboloid):
`(k_{𝒫_0}(t) / k_{𝒫_d}(t)) · (ℒ_{𝒫_0}(t₀, t) / ℒ_{𝒫_d}(t₀, t)) = 1`. -/
theorem paraboloid_curvature_arcLength_product {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < c) (hhi : d < c) {t₀ t : ℝ}
    (hL : EuclideanGeometry.curveArcLength
      (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) t₀ t ≠ 0) :
    (EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t /
      EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) t) *
    (EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t /
      EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidSectionSemiA a c d) (paraboloidSectionSemiB b c d)) t₀ t) = 1 := by
  rw [paraboloid_proj_curvature a b hc hhi t, paraboloid_proj_arcLength a b hc hhi t₀ t,
    mul_div_cancel_right₀ _ (paraboloid_section_curvature_ne_zero ha hb hhi t),
    mul_div_cancel_right₀ _ hL]
  field_simp [hc.ne', (sub_pos.mpr hhi).ne']

private lemma curvature_mul_arcLength_pos {a b t₀ t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t₀ < t) :
    0 < EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t *
      EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t :=
  mul_pos (planarSignedCurvature_ellipseCurve_pos ha hb t)
    (curveArcLength_ellipseCurve_pos ha.ne' hb.ne' ht)

private lemma curvature_sq_mul_area_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t ^ 2 * ellipseArea a b :=
  mul_pos (sq_pos_of_pos (planarSignedCurvature_ellipseCurve_pos ha hb t))
    (ellipseArea_pos ha hb)

private lemma ellipsoid_proj_curvature_eq_scale (a b : ℝ) {c d : ℝ} (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t =
      ((c - d) / Real.sqrt (c ^ 2 - d ^ 2)) *
        EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t := by
  rw [ellipsoid_proj_curvature a b hc hhi t, ellipsoid_section_curvature a b hc hlo hhi t,
    planarSignedCurvature_ellipseCurve, div_mul_div_comm, div_mul_div_comm,
    show (c - d) * (a * b * c) = c * ((c - d) * (a * b)) by ring,
    mul_div_mul_left _ _ hc.ne']

private lemma paraboloid_proj_curvature_eq_scale (a b : ℝ) {c d : ℝ} (hc : 0 < c)
    (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t =
      (Real.sqrt (c - d) / c) *
        EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t := by
  rw [paraboloid_proj_curvature_formula a b hc hhi t, planarSignedCurvature_ellipseCurve,
    div_mul_div_comm, mul_comm (Real.sqrt (c - d)) (a * b)]

private lemma scale_mul_inv_scale {s t x y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (s / t * x) * (t / s * y) = x * y := by
  have h1 : (s / t) * (t / s) = 1 := by field_simp [hs, ht]
  calc
    (s / t * x) * (t / s * y) = ((s / t) * (t / s)) * (x * y) := by ring
    _ = x * y := by rw [h1, one_mul]

private lemma sq_scale_mul_inv_sq_scale {s t x y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (s / t * x) ^ 2 * ((t ^ 2 / s ^ 2) * y) = x ^ 2 * y := by
  have h1 : (s / t) ^ 2 * (t ^ 2 / s ^ 2) = 1 := by field_simp [hs, ht]
  calc
    (s / t * x) ^ 2 * ((t ^ 2 / s ^ 2) * y)
        = ((s / t) ^ 2 * (t ^ 2 / s ^ 2)) * (x ^ 2 * y) := by ring
    _ = x ^ 2 * y := by rw [h1, one_mul]

/-- **Remark 1** (`d`-independent curvature–length product for the projected ellipsoid `ℰ_0`):
`k_{ℰ_0}(t) · ℒ_{ℰ_0}(t₀, t)` equals the base-ellipse product `k(a, b; t) · ℒ(a, b; t₀, t)`. -/
theorem ellipsoid_proj_curvature_mul_arcLength {a b c d : ℝ} (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) (t₀ t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t *
      EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t =
      EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t *
        EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  rw [ellipsoid_proj_curvature_eq_scale a b hc hlo hhi t,
    curveArcLength_ellipsoidProj a b hhi t₀ t]
  exact scale_mul_inv_scale (sub_pos.mpr hhi).ne' (Real.sqrt_pos.mpr hcd).ne'

/-- **Remark 1** (`d`-independent curvature²–area product for the projected ellipsoid `ℰ_0`):
`k_{ℰ_0}(t)² · 𝒜(ℰ_0)` equals the base-ellipse invariant `k(a, b; t)² · 𝒜(a, b)`. -/
theorem ellipsoid_proj_curvature_sq_mul_area {a b c d : ℝ} (hc : 0 < c)
    (hlo : -c < d) (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t ^ 2 *
      ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d) =
      EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t ^ 2 * ellipseArea a b := by
  have hcd : 0 < c ^ 2 - d ^ 2 := by nlinarith
  rw [ellipsoid_proj_curvature_eq_scale a b hc hlo hhi t,
    ellipsoid_proj_area_formula a b hlo hhi, ellipseArea_def,
    show a * b / (c - d) ^ 2 * (c ^ 2 - d ^ 2) * Real.pi =
      (Real.sqrt (c ^ 2 - d ^ 2) ^ 2 / (c - d) ^ 2) * (Real.pi * a * b) by
      rw [Real.sq_sqrt hcd.le]; ring]
  exact sq_scale_mul_inv_sq_scale (sub_pos.mpr hhi).ne' (Real.sqrt_pos.mpr hcd).ne'

/-- **Remark 1** (`d`-independent curvature–length product for the projected paraboloid `𝒫_0`):
`k_{𝒫_0}(t) · ℒ_{𝒫_0}(t₀, t)` equals the base-ellipse product `k(a, b; t) · ℒ(a, b; t₀, t)`. -/
theorem paraboloid_proj_curvature_mul_arcLength {a b c d : ℝ} (hc : 0 < c)
    (hhi : d < c) (t₀ t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t *
      EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t =
      EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t *
        EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t := by
  rw [paraboloid_proj_curvature_eq_scale a b hc hhi t,
    curveArcLength_paraboloidProj a b hc.le t₀ t]
  exact scale_mul_inv_scale (Real.sqrt_pos.mpr (sub_pos.mpr hhi)).ne' hc.ne'

/-- **Remark 1** (`d`-independent curvature²–area product for the projected paraboloid `𝒫_0`):
`k_{𝒫_0}(t)² · 𝒜(𝒫_0)` equals the base-ellipse invariant `k(a, b; t)² · 𝒜(a, b)`. -/
theorem paraboloid_proj_curvature_sq_mul_area {a b c d : ℝ} (hc : 0 < c)
    (hhi : d < c) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t ^ 2 *
      ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d) =
      EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t ^ 2 * ellipseArea a b := by
  have hcd : 0 < c - d := sub_pos.mpr hhi
  rw [paraboloid_proj_curvature_eq_scale a b hc hhi t,
    paraboloid_proj_area_formula a b hhi, ellipseArea_def,
    show c ^ 2 * a * b / (c - d) * Real.pi =
      (c ^ 2 / Real.sqrt (c - d) ^ 2) * (Real.pi * a * b) by
      rw [Real.sq_sqrt hcd.le]; ring]
  exact sq_scale_mul_inv_sq_scale (Real.sqrt_pos.mpr hcd).ne' hc.ne'

end InverseGrowthDuality

/-! ### Section 2: Filter-Implication Duality (`⟹` Arrows of Remark 1) -/

section FilterImplicationDuality

private lemma tendsto_atTop_of_mul_eq_const {F : Filter ℝ} {f g : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hf_pos : ∀ᶠ d in F, 0 < f d) (hfg : ∀ᶠ d in F, f d * g d = C)
    (hf0 : Tendsto f F (𝓝 0)) : Tendsto g F atTop := by
  have hf_gt : Tendsto f F (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hf0, hf_pos⟩
  have hinv : Tendsto (fun d ↦ C * (f d)⁻¹) F atTop :=
    (tendsto_inv_nhdsGT_zero.comp hf_gt).const_mul_atTop hC
  refine hinv.congr' ?_
  filter_upwards [hf_pos, hfg] with d hfd hmul
  rw [← hmul]
  field_simp [hfd.ne']

private lemma tendsto_atTop_of_sq_first_mul_eq_const {F : Filter ℝ} {f g : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hf_pos : ∀ᶠ d in F, 0 < f d) (hfg : ∀ᶠ d in F, f d ^ 2 * g d = C)
    (hf0 : Tendsto f F (𝓝 0)) : Tendsto g F atTop := by
  have hf2 : Tendsto (fun d ↦ f d ^ 2) F (𝓝 0) := by
    have hpow := hf0.pow 2
    rwa [zero_pow two_ne_zero] at hpow
  exact tendsto_atTop_of_mul_eq_const hC
    (by filter_upwards [hf_pos] with d hd; exact sq_pos_of_pos hd) hfg hf2

private lemma tendsto_atTop_of_sq_mul_eq_const {F : Filter ℝ} {f g : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hf_pos : ∀ᶠ d in F, 0 < f d) (hg_pos : ∀ᶠ d in F, 0 < g d)
    (hfg : ∀ᶠ d in F, f d ^ 2 * g d = C) (hg0 : Tendsto g F (𝓝 0)) :
    Tendsto f F atTop := by
  have hsq : Tendsto (fun d ↦ f d ^ 2) F atTop :=
    tendsto_atTop_of_mul_eq_const hC hg_pos
      (by filter_upwards [hfg] with d hd; rw [mul_comm, hd]) hg0
  refine (Real.tendsto_sqrt_atTop.comp hsq).congr' ?_
  filter_upwards [hf_pos] with d hd
  exact Real.sqrt_sq hd.le

/-- **Remark 1** (`k_{ℰ_0}(t) → 0 ⟹ ℒ_{ℰ_0}(t₀, t) → +∞` along any filter on `(-c, c)`). -/
theorem tendsto_ellipsoid_proj_arcLength_of_curvature_zero {F : Filter ℝ} {a b c t₀ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : t₀ < t) (hF : ∀ᶠ d in F, -c < d ∧ d < c)
    (hk : Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t) F (𝓝 0)) :
    Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t) F atTop :=
  tendsto_atTop_of_mul_eq_const (curvature_mul_arcLength_pos ha hb ht)
    (hF.mono fun _ hd ↦ planarSignedCurvature_ellipseCurve_pos
      (ellipsoidProjSemiA_pos ha hd.1 hd.2) (ellipsoidProjSemiB_pos hb hd.1 hd.2) t)
    (hF.mono fun _ hd ↦
      ellipsoid_proj_curvature_mul_arcLength (by linarith [hd.1, hd.2]) hd.1 hd.2 t₀ t)
    hk

/-- **Remark 1** (`k_{ℰ_0}(t) → 0 ⟹ 𝒜(ℰ_0) → +∞` along any filter on `(-c, c)`). -/
theorem tendsto_ellipsoid_proj_area_of_curvature_zero {F : Filter ℝ} {a b c t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hF : ∀ᶠ d in F, -c < d ∧ d < c)
    (hk : Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t) F (𝓝 0)) :
    Tendsto (fun d ↦ ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d))
      F atTop :=
  tendsto_atTop_of_sq_first_mul_eq_const (curvature_sq_mul_area_pos ha hb t)
    (hF.mono fun _ hd ↦ planarSignedCurvature_ellipseCurve_pos
      (ellipsoidProjSemiA_pos ha hd.1 hd.2) (ellipsoidProjSemiB_pos hb hd.1 hd.2) t)
    (hF.mono fun _ hd ↦
      ellipsoid_proj_curvature_sq_mul_area (by linarith [hd.1, hd.2]) hd.1 hd.2 t)
    hk

/-- **Remark 1** (`ℒ_{ℰ_0}(t₀, t) → 0 ⟹ k_{ℰ_0}(t) → +∞` along any filter on `(-c, c)`). -/
theorem tendsto_ellipsoid_proj_curvature_of_arcLength_zero {F : Filter ℝ} {a b c t₀ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : t₀ < t) (hF : ∀ᶠ d in F, -c < d ∧ d < c)
    (hL : Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t) F (𝓝 0)) :
    Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t) F atTop :=
  tendsto_atTop_of_mul_eq_const (curvature_mul_arcLength_pos ha hb ht)
    (hF.mono fun _ hd ↦ curveArcLength_ellipseCurve_pos
      (ellipsoidProjSemiA_pos ha hd.1 hd.2).ne'
      (ellipsoidProjSemiB_pos hb hd.1 hd.2).ne' ht)
    (hF.mono fun _ hd ↦ by
      rw [mul_comm]
      exact ellipsoid_proj_curvature_mul_arcLength (by linarith [hd.1, hd.2]) hd.1 hd.2 t₀ t)
    hL

/-- **Remark 1** (`𝒜(ℰ_0) → 0 ⟹ k_{ℰ_0}(t) → +∞` along any filter on `(-c, c)`). -/
theorem tendsto_ellipsoid_proj_curvature_of_area_zero {F : Filter ℝ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (t : ℝ) (hF : ∀ᶠ d in F, -c < d ∧ d < c)
    (hA : Tendsto (fun d ↦ ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d))
      F (𝓝 0)) :
    Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t) F atTop :=
  tendsto_atTop_of_sq_mul_eq_const (curvature_sq_mul_area_pos ha hb t)
    (hF.mono fun _ hd ↦ planarSignedCurvature_ellipseCurve_pos
      (ellipsoidProjSemiA_pos ha hd.1 hd.2) (ellipsoidProjSemiB_pos hb hd.1 hd.2) t)
    (hF.mono fun _ hd ↦ ellipseArea_pos
      (ellipsoidProjSemiA_pos ha hd.1 hd.2) (ellipsoidProjSemiB_pos hb hd.1 hd.2))
    (hF.mono fun _ hd ↦
      ellipsoid_proj_curvature_sq_mul_area (by linarith [hd.1, hd.2]) hd.1 hd.2 t)
    hA

/-- **Remark 1** (`k_{𝒫_0}(t) → 0 ⟹ ℒ_{𝒫_0}(t₀, t) → +∞` along any filter on `(-∞, c)`). -/
theorem tendsto_paraboloid_proj_arcLength_of_curvature_zero {F : Filter ℝ} {a b c t₀ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t₀ < t) (hF : ∀ᶠ d in F, d < c)
    (hk : Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t) F (𝓝 0)) :
    Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t) F atTop :=
  tendsto_atTop_of_mul_eq_const (curvature_mul_arcLength_pos ha hb ht)
    (hF.mono fun _ hd ↦ planarSignedCurvature_ellipseCurve_pos
      (paraboloidProjSemiA_pos ha hc hd) (paraboloidProjSemiB_pos hb hc hd) t)
    (hF.mono fun _ hd ↦ paraboloid_proj_curvature_mul_arcLength hc hd t₀ t)
    hk

/-- **Remark 1** (`k_{𝒫_0}(t) → 0 ⟹ 𝒜(𝒫_0) → +∞` along any filter on `(-∞, c)`). -/
theorem tendsto_paraboloid_proj_area_of_curvature_zero {F : Filter ℝ} {a b c t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hF : ∀ᶠ d in F, d < c)
    (hk : Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t) F (𝓝 0)) :
    Tendsto (fun d ↦ ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d))
      F atTop :=
  tendsto_atTop_of_sq_first_mul_eq_const (curvature_sq_mul_area_pos ha hb t)
    (hF.mono fun _ hd ↦ planarSignedCurvature_ellipseCurve_pos
      (paraboloidProjSemiA_pos ha hc hd) (paraboloidProjSemiB_pos hb hc hd) t)
    (hF.mono fun _ hd ↦ paraboloid_proj_curvature_sq_mul_area hc hd t)
    hk

/-- **Remark 1** (`ℒ_{𝒫_0}(t₀, t) → 0 ⟹ k_{𝒫_0}(t) → +∞` along any filter on `(-∞, c)`). -/
theorem tendsto_paraboloid_proj_curvature_of_arcLength_zero {F : Filter ℝ} {a b c t₀ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t₀ < t) (hF : ∀ᶠ d in F, d < c)
    (hL : Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t) F (𝓝 0)) :
    Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t) F atTop :=
  tendsto_atTop_of_mul_eq_const (curvature_mul_arcLength_pos ha hb ht)
    (hF.mono fun _ hd ↦ curveArcLength_ellipseCurve_pos
      (paraboloidProjSemiA_pos ha hc hd).ne' (paraboloidProjSemiB_pos hb hc hd).ne' ht)
    (hF.mono fun _ hd ↦ by
      rw [mul_comm]
      exact paraboloid_proj_curvature_mul_arcLength hc hd t₀ t)
    hL

/-- **Remark 1** (`𝒜(𝒫_0) → 0 ⟹ k_{𝒫_0}(t) → +∞` along any filter on `(-∞, c)`). -/
theorem tendsto_paraboloid_proj_curvature_of_area_zero {F : Filter ℝ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) (hF : ∀ᶠ d in F, d < c)
    (hA : Tendsto (fun d ↦ ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d))
      F (𝓝 0)) :
    Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t) F atTop :=
  tendsto_atTop_of_sq_mul_eq_const (curvature_sq_mul_area_pos ha hb t)
    (hF.mono fun _ hd ↦ planarSignedCurvature_ellipseCurve_pos
      (paraboloidProjSemiA_pos ha hc hd) (paraboloidProjSemiB_pos hb hc hd) t)
    (hF.mono fun _ hd ↦ ellipseArea_pos
      (paraboloidProjSemiA_pos ha hc hd) (paraboloidProjSemiB_pos hb hc hd))
    (hF.mono fun _ hd ↦ paraboloid_proj_curvature_sq_mul_area hc hd t)
    hA

end FilterImplicationDuality

/-! ### Section 3: Forward Regime Limits (`d → c⁻`) -/

section ForwardAsymptoticLimits

private lemma tendsto_sub_nhdsLT_zero (c : ℝ) :
    Tendsto (fun d : ℝ ↦ c - d) (𝓝[<] c) (𝓝 0) := by
  have h0 : Tendsto (fun d : ℝ ↦ c - d) (𝓝 c) (𝓝 (c - c)) :=
    tendsto_const_nhds.sub tendsto_id
  rw [sub_self] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- **Remark 1** (asymptotic vanishing of curvature as `d → c⁻` for the ellipsoid):
`k_{ℰ_0}(t) → 0` as `d → c⁻`. -/
theorem tendsto_ellipsoid_proj_curvature_nhdsLT {a b c : ℝ} (hc : 0 < c) (t : ℝ) :
    Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t)
      (𝓝[<] c) (𝓝 0) := by
  have hev :
      (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t) =ᶠ[𝓝[<] c]
      fun d ↦ (Real.sqrt (c - d) / Real.sqrt (c + d)) *
        EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_self hc)] with d hd
    have h1 : 0 < c - d := sub_pos.mpr hd.2
    have h2 : 0 < c + d := by linarith [hd.1]
    rw [ellipsoid_proj_curvature_eq_scale a b hc hd.1 hd.2 t,
      show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring, Real.sqrt_mul h1.le,
      show (c - d) / (Real.sqrt (c - d) * Real.sqrt (c + d)) =
          Real.sqrt (c - d) / Real.sqrt (c + d) by
        nth_rw 1 [← Real.sq_sqrt h1.le]
        field_simp [(Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr h2).ne']]
  rw [tendsto_congr' hev]
  have hadd : Tendsto (fun d : ℝ ↦ c + d) (𝓝[<] c) (𝓝 (c + c)) :=
    (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun d : ℝ ↦ Real.sqrt (c - d)) (𝓝[<] c) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_sub_nhdsLT_zero c)
  have hden : Tendsto (fun d : ℝ ↦ Real.sqrt (c + d)) (𝓝[<] c) (𝓝 (Real.sqrt (c + c))) :=
    (Real.continuous_sqrt.tendsto (c + c)).comp hadd
  have hquot : Tendsto (fun d : ℝ ↦ Real.sqrt (c - d) / Real.sqrt (c + d)) (𝓝[<] c) (𝓝 0) := by
    have hq := hnum.div hden (Real.sqrt_pos.mpr (by linarith)).ne'
    rwa [zero_div] at hq
  simpa using hquot.mul_const (EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t)

/-- **Remark 1** (asymptotic blowup of projected arc length as `d → c⁻` for the ellipsoid):
`ℒ_{ℰ_0}(t₀, t) → +∞` as `d → c⁻` for `a, b, c > 0` and `t₀ < t`. -/
theorem tendsto_ellipsoid_proj_arcLength_nhdsLT {a b c t₀ t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : t₀ < t) :
    Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t)
      (𝓝[<] c) atTop :=
  tendsto_ellipsoid_proj_arcLength_of_curvature_zero ha hb ht
    (Ioo_mem_nhdsLT (neg_lt_self hc)) (tendsto_ellipsoid_proj_curvature_nhdsLT hc t)

/-- **Remark 1** (asymptotic blowup of projected perimeter as `d → c⁻` for the ellipsoid):
`ℒ_{ℰ_0}(0, 2π) → +∞` as `d → c⁻` for `a, b, c > 0`. -/
theorem tendsto_ellipsoid_proj_perimeter_nhdsLT {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) 0 (2 * Real.pi))
      (𝓝[<] c) atTop :=
  tendsto_ellipsoid_proj_arcLength_nhdsLT ha hb hc Real.two_pi_pos

/-- **Remark 1** (asymptotic blowup of projected area as `d → c⁻` for the ellipsoid):
`𝒜(ℰ_0) → +∞` as `d → c⁻` for `a, b, c > 0`. -/
theorem tendsto_ellipsoid_proj_area_nhdsLT {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun d ↦ ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d))
      (𝓝[<] c) atTop :=
  tendsto_ellipsoid_proj_area_of_curvature_zero ha hb
    (Ioo_mem_nhdsLT (neg_lt_self hc)) (tendsto_ellipsoid_proj_curvature_nhdsLT hc 0)

/-- **Remark 1** (asymptotic vanishing of curvature as `d → c⁻` for the paraboloid):
`k_{𝒫_0}(t) → 0` as `d → c⁻`. -/
theorem tendsto_paraboloid_proj_curvature_nhdsLT {a b c : ℝ} (hc : 0 < c) (t : ℝ) :
    Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t)
      (𝓝[<] c) (𝓝 0) := by
  have hev : (fun d ↦ EuclideanGeometry.planarSignedCurvature
      (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t) =ᶠ[𝓝[<] c]
      fun d ↦ Real.sqrt (c - d) *
        (EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t / c) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [paraboloid_proj_curvature_eq_scale a b hc hd t]; ring
  rw [tendsto_congr' hev]
  have hsqrt : Tendsto (fun d : ℝ ↦ Real.sqrt (c - d)) (𝓝[<] c) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_sub_nhdsLT_zero c)
  simpa using hsqrt.mul_const (EuclideanGeometry.planarSignedCurvature (ellipseCurve a b) t / c)

/-- **Remark 1** (asymptotic blowup of projected arc length as `d → c⁻` for the paraboloid):
`ℒ_{𝒫_0}(t₀, t) → +∞` as `d → c⁻` for `a, b, c > 0` and `t₀ < t`. -/
theorem tendsto_paraboloid_proj_arcLength_nhdsLT {a b c t₀ t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : t₀ < t) :
    Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t)
      (𝓝[<] c) atTop :=
  tendsto_paraboloid_proj_arcLength_of_curvature_zero ha hb hc ht
    self_mem_nhdsWithin (tendsto_paraboloid_proj_curvature_nhdsLT hc t)

/-- **Remark 1** (asymptotic blowup of projected perimeter as `d → c⁻` for the paraboloid):
`ℒ_{𝒫_0}(0, 2π) → +∞` as `d → c⁻` for `a, b, c > 0`. -/
theorem tendsto_paraboloid_proj_perimeter_nhdsLT {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) 0 (2 * Real.pi))
      (𝓝[<] c) atTop :=
  tendsto_paraboloid_proj_arcLength_nhdsLT ha hb hc Real.two_pi_pos

/-- **Remark 1** (asymptotic blowup of projected area as `d → c⁻` for the paraboloid):
`𝒜(𝒫_0) → +∞` as `d → c⁻` for `a, b, c > 0`. -/
theorem tendsto_paraboloid_proj_area_nhdsLT {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun d ↦ ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d))
      (𝓝[<] c) atTop :=
  tendsto_paraboloid_proj_area_of_curvature_zero ha hb hc
    self_mem_nhdsWithin (tendsto_paraboloid_proj_curvature_nhdsLT hc 0)

end ForwardAsymptoticLimits

/-! ### Section 4: Reverse Regime Limits (`d → (-c)⁺` and `d → -∞`) -/

section ReverseAsymptoticLimits

private lemma tendsto_c_sq_sub_sq_nhdsGT_neg (c : ℝ) :
    Tendsto (fun d : ℝ ↦ c ^ 2 - d ^ 2) (𝓝[>] (-c)) (𝓝 0) := by
  have h0 : Tendsto (fun d : ℝ ↦ c ^ 2 - d ^ 2) (𝓝 (-c)) (𝓝 (c ^ 2 - (-c) ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_id.pow 2)
  rw [show c ^ 2 - (-c) ^ 2 = 0 by ring] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- **Remark 1** (vanishing of projected arc length as `d → (-c)⁺` for the ellipsoid):
`ℒ_{ℰ_0}(t₀, t) → 0` as `d → (-c)⁺`. -/
theorem tendsto_ellipsoid_proj_arcLength_nhdsGT_neg {a b c t₀ t : ℝ} (hc : 0 < c) :
    Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t)
      (𝓝[>] (-c)) (𝓝 0) := by
  have hev :
      (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t₀ t) =ᶠ[𝓝[>] (-c)]
      fun d ↦ (Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) *
        EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t := by
    filter_upwards [Ioo_mem_nhdsGT (neg_lt_self hc)] with d hd
    exact curveArcLength_ellipsoidProj a b hd.2 t₀ t
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun d : ℝ ↦ Real.sqrt (c ^ 2 - d ^ 2)) (𝓝[>] (-c)) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_c_sq_sub_sq_nhdsGT_neg c)
  have hden : Tendsto (fun d : ℝ ↦ c - d) (𝓝[>] (-c)) (𝓝 (c - (-c))) :=
    (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun d : ℝ ↦ Real.sqrt (c ^ 2 - d ^ 2) / (c - d)) (𝓝[>] (-c)) (𝓝 0) := by
    have hq := hnum.div hden (by linarith : c - (-c) ≠ 0)
    rwa [zero_div] at hq
  simpa using hquot.mul_const (EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t)

/-- **Remark 1** (vanishing of projected area as `d → (-c)⁺` for the ellipsoid):
`𝒜(ℰ_0) → 0` as `d → (-c)⁺`. -/
theorem tendsto_ellipsoid_proj_area_nhdsGT_neg {a b c : ℝ} (hc : 0 < c) :
    Tendsto (fun d ↦ ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d))
      (𝓝[>] (-c)) (𝓝 0) := by
  have hev :
      (fun d ↦ ellipseArea (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) =ᶠ[𝓝[>] (-c)]
      fun d ↦ (a * b / (c - d) ^ 2) * (c ^ 2 - d ^ 2) * Real.pi := by
    filter_upwards [Ioo_mem_nhdsGT (neg_lt_self hc)] with d hd
    exact ellipsoid_proj_area_formula a b hd.1 hd.2
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun d : ℝ ↦ a * b / (c - d) ^ 2)
      (𝓝[>] (-c)) (𝓝 (a * b / (c - (-c)) ^ 2)) :=
    (tendsto_const_nhds.div ((tendsto_const_nhds.sub tendsto_id).pow 2)
      (pow_ne_zero 2 (by linarith))).mono_left nhdsWithin_le_nhds
  simpa using (h1.mul (tendsto_c_sq_sub_sq_nhdsGT_neg c)).mul_const Real.pi

/-- **Remark 1** (curvature blowup as `d → (-c)⁺` for the ellipsoid):
`k_{ℰ_0}(t) → +∞` as `d → (-c)⁺` for `a, b, c > 0`. -/
theorem tendsto_ellipsoid_proj_curvature_nhdsGT_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (t : ℝ) :
    Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (ellipsoidProjSemiA a c d) (ellipsoidProjSemiB b c d)) t)
      (𝓝[>] (-c)) atTop :=
  tendsto_ellipsoid_proj_curvature_of_area_zero ha hb t
    (Ioo_mem_nhdsGT (neg_lt_self hc)) (tendsto_ellipsoid_proj_area_nhdsGT_neg hc)

private lemma tendsto_sub_atBot_atTop (c : ℝ) :
    Tendsto (fun d : ℝ ↦ c - d) atBot atTop := by
  simpa [sub_eq_add_neg] using
    (tendsto_const_nhds (x := c)).add_atTop tendsto_neg_atBot_atTop

/-- **Remark 1** (vanishing of projected arc length as `d → -∞` for the paraboloid):
`ℒ_{𝒫_0}(t₀, t) → 0` as `d → -∞`. -/
theorem tendsto_paraboloid_proj_arcLength_atBot {a b c t₀ t : ℝ} (hc : 0 < c) :
    Tendsto (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t)
      atBot (𝓝 0) := by
  have hev :
      (fun d ↦ EuclideanGeometry.curveArcLength
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t₀ t) =ᶠ[atBot]
      fun d ↦ (c * EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t) *
        (Real.sqrt (c - d))⁻¹ := by
    filter_upwards [Iio_mem_atBot c] with d _
    rw [curveArcLength_paraboloidProj a b hc.le t₀ t]
    ring
  rw [tendsto_congr' hev]
  simpa using (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_sub_atBot_atTop c))).const_mul
    (c * EuclideanGeometry.curveArcLength (ellipseCurve a b) t₀ t)

/-- **Remark 1** (vanishing of projected area as `d → -∞` for the paraboloid):
`𝒜(𝒫_0) → 0` as `d → -∞`. -/
theorem tendsto_paraboloid_proj_area_atBot {a b c : ℝ} :
    Tendsto (fun d ↦ ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d))
      atBot (𝓝 0) := by
  have hev :
      (fun d ↦ ellipseArea (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) =ᶠ[atBot]
      fun d ↦ (c ^ 2 * a * b * Real.pi) * (c - d)⁻¹ := by
    filter_upwards [Iio_mem_atBot c] with d hd
    rw [paraboloid_proj_area_formula a b hd]
    ring
  rw [tendsto_congr' hev]
  simpa using (tendsto_inv_atTop_zero.comp (tendsto_sub_atBot_atTop c)).const_mul
    (c ^ 2 * a * b * Real.pi)

/-- **Remark 1** (curvature blowup as `d → -∞` for the paraboloid):
`k_{𝒫_0}(t) → +∞` as `d → -∞` for `a, b, c > 0`. -/
theorem tendsto_paraboloid_proj_curvature_atBot {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (t : ℝ) :
    Tendsto (fun d ↦ EuclideanGeometry.planarSignedCurvature
        (ellipseCurve (paraboloidProjSemiA a c d) (paraboloidProjSemiB b c d)) t)
      atBot atTop :=
  tendsto_paraboloid_proj_curvature_of_area_zero ha hb hc t
    (Iio_mem_atBot c) tendsto_paraboloid_proj_area_atBot

end ReverseAsymptoticLimits

/-! ### Section 5: Circle and Sphere-Section Curvature–Area Duality -/

section CircleCurvatureAreaDuality

/-- **Remark 1** (circle / sphere-section curvature): for `R > 0`, the signed curvature of the
circle `ellipseCurve R R` is identically `R⁻¹`. -/
theorem circle_curvature_eq_inv_radius {R : ℝ} (hR : 0 < R) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature (ellipseCurve R R) t = R⁻¹ := by
  have heq : ellipseCurve R R = fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] :=
    funext fun s ↦ by rw [ellipseCurve_def, vec2_def]
  rw [heq, EuclideanGeometry.planarSignedCurvature_circle hR t]

/-- **Remark 1** (circle curvature–area duality): for `R > 0`, `k(t)² · 𝒜(R, R) = π`. -/
theorem circle_curvature_sq_mul_area {R : ℝ} (hR : 0 < R) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature (ellipseCurve R R) t ^ 2 * ellipseArea R R =
      Real.pi := by
  rw [circle_curvature_eq_inv_radius hR t, ellipseArea_def]
  field_simp [hR.ne']

/-- **Remark 1** (circle curvature–area duality, Lebesgue measure version): for `R > 0`,
`k(t)² · vol(B(0, R)) = π`. -/
theorem circle_curvature_sq_mul_volume {R : ℝ} (hR : 0 < R) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature (ellipseCurve R R) t ^ 2 *
      (volume (EuclideanGeometry.axisEllipse 0 R R)).toReal = Real.pi := by
  rw [volume_axisEllipse_zero hR hR, circle_curvature_sq_mul_area hR t]

/-- **Remark 1** (circle regime `k → 0 ⟹ 𝒜 → +∞`). -/
theorem tendsto_circle_area_of_curvature_zero {F : Filter ℝ} {t : ℝ}
    (hF : ∀ᶠ R in F, 0 < R)
    (hk : Tendsto (fun R ↦ EuclideanGeometry.planarSignedCurvature (ellipseCurve R R) t)
      F (𝓝 0)) :
    Tendsto (fun R ↦ ellipseArea R R) F atTop :=
  tendsto_atTop_of_sq_first_mul_eq_const Real.pi_pos
    (hF.mono fun _ hR ↦ by rw [circle_curvature_eq_inv_radius hR t]; positivity)
    (hF.mono fun _ hR ↦ circle_curvature_sq_mul_area hR t)
    hk

/-- **Remark 1** (circle regime `𝒜 → 0 ⟹ k → +∞`). -/
theorem tendsto_circle_curvature_of_area_zero {F : Filter ℝ} (t : ℝ)
    (hF : ∀ᶠ R in F, 0 < R)
    (hA : Tendsto (fun R ↦ ellipseArea R R) F (𝓝 0)) :
    Tendsto (fun R ↦ EuclideanGeometry.planarSignedCurvature (ellipseCurve R R) t) F atTop :=
  tendsto_atTop_of_sq_mul_eq_const Real.pi_pos
    (hF.mono fun _ hR ↦ by rw [circle_curvature_eq_inv_radius hR t]; positivity)
    (hF.mono fun _ hR ↦ ellipseArea_pos hR hR)
    (hF.mono fun _ hR ↦ circle_curvature_sq_mul_area hR t)
    hA

end CircleCurvatureAreaDuality

/-! ### Section 6: Unconditional Non-Degenerate Witness -/

section NondegenerateWitness

/-- Unconditional non-degenerate witness instantiating `a = 2`, `b = 1`, `c = 3`, `d = 1` to
verify regular surfaces, regular stereographic parametrizations, lifted horizontal-section
membership, regular section curves, strictly positive closed arc lengths, strictly positive
eccentricity, and strictly positive 2D Lebesgue measures of projected ellipses. -/
theorem quadric_sections_nondegenerate_witness :
    IsRegularSurface (ellipsoidSet 2 1 3) ∧
    IsRegularSurface (paraboloidSet 2 1 3) ∧
    IsRegularParametrization (ellipsoidParam 2 1 3) univ
      (ellipsoidSet 2 1 3 \ {ellipsoidNorthPole 3}) ∧
    IsRegularParametrization (paraboloidParam 2 1 3) ({0}ᶜ)
      (paraboloidSet 2 1 3 \ {paraboloidVertex 3}) ∧
    (∀ t : ℝ,
      vec3 ((ellipseCurve (ellipsoidSectionSemiA 2 3 1) (ellipsoidSectionSemiB 1 3 1) t) 0)
        ((ellipseCurve (ellipsoidSectionSemiA 2 3 1) (ellipsoidSectionSemiB 1 3 1) t) 1) 1 ∈
        ellipsoidSection 2 1 3 1) ∧
    IsRegularPlaneCurve
      (ellipseCurve (ellipsoidSectionSemiA 2 3 1) (ellipsoidSectionSemiB 1 3 1)) univ ∧
    0 < EuclideanGeometry.curveArcLength
      (ellipseCurve (ellipsoidSectionSemiA 2 3 1) (ellipsoidSectionSemiB 1 3 1))
        0 (2 * Real.pi) ∧
    0 < EuclideanGeometry.curveArcLength
      (ellipseCurve (paraboloidSectionSemiA 2 3 1) (paraboloidSectionSemiB 1 3 1))
        0 (2 * Real.pi) ∧
    0 < ellipseEccentricity (ellipsoidProjSemiA 2 3 1) (ellipsoidProjSemiB 1 3 1) ∧
    0 < (volume (EuclideanGeometry.axisEllipse 0
      (ellipsoidProjSemiA 2 3 1) (ellipsoidProjSemiB 1 3 1))).toReal ∧
    0 < (volume (EuclideanGeometry.axisEllipse 0
      (paraboloidProjSemiA 2 3 1) (paraboloidProjSemiB 1 3 1))).toReal := by
  have hEA : ellipsoidSectionSemiA 2 3 1 ≠ 0 :=
    (ellipsoidSectionSemiA_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne'
  have hEB : ellipsoidSectionSemiB 1 3 1 ≠ 0 :=
    (ellipsoidSectionSemiB_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne'
  have hPA : paraboloidSectionSemiA 2 3 1 ≠ 0 :=
    (paraboloidSectionSemiA_pos (by norm_num) (by norm_num)).ne'
  have hPB : paraboloidSectionSemiB 1 3 1 ≠ 0 :=
    (paraboloidSectionSemiB_pos (by norm_num) (by norm_num)).ne'
  have hEA0 : 0 < ellipsoidProjSemiA 2 3 1 :=
    ellipsoidProjSemiA_pos (by norm_num) (by norm_num) (by norm_num)
  have hEB0 : 0 < ellipsoidProjSemiB 1 3 1 :=
    ellipsoidProjSemiB_pos (by norm_num) (by norm_num) (by norm_num)
  have hPA0 : 0 < paraboloidProjSemiA 2 3 1 :=
    paraboloidProjSemiA_pos (by norm_num) (by norm_num) (by norm_num)
  have hPB0 : 0 < paraboloidProjSemiB 1 3 1 :=
    paraboloidProjSemiB_pos (by norm_num) (by norm_num) (by norm_num)
  refine ⟨isRegularSurface_ellipsoidSet (by norm_num) (by norm_num) (by norm_num),
    isRegularSurface_paraboloidSet (by norm_num) (by norm_num) (by norm_num),
    isRegularParametrization_ellipsoidParam (by norm_num) (by norm_num) (by norm_num),
    isRegularParametrization_paraboloidParam (by norm_num) (by norm_num) (by norm_num),
    fun t ↦ ellipsoidSectionCurve_mem (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t,
    isRegularPlaneCurve_ellipseCurve hEA hEB,
    curveArcLength_ellipseCurve_pos hEA hEB Real.two_pi_pos,
    curveArcLength_ellipseCurve_pos hPA hPB Real.two_pi_pos, ?_, ?_, ?_⟩
  · rw [ellipsoid_proj_eccentricity_of_ge (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [volume_axisEllipse_zero hEA0 hEB0]
    exact ellipseArea_pos hEA0 hEB0
  · rw [volume_axisEllipse_zero hPA0 hPB0]
    exact ellipseArea_pos hPA0 hPB0

end NondegenerateWitness

end Papers.arxiv_2506_08289
