module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Díaz-Elbal, Andrei
   Martínez-Finkelshtein, Darío Ramos-López, "Sampling patterns for Zernike-like bases in
   non-standard geometries", arXiv:2504.04442, https://arxiv.org/abs/2504.04442v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Planar Domains, Diffeomorphic Mappings, Inverses, and Jacobians

Planar domains, coordinate mappings from the closed unit disk, inverse mappings, and Jacobian
determinants for regular polygons (specialized to the unit-side inscribed regular hexagon),
axis-aligned ellipses, and circular annuli.

## Main declarations

* **Polar angle & radial scaling**: `polarAngle`, `sectorAngle`, `polyRadial`,
  `sectorAngle_mem_Ico`, `cos_le_polyRadial`, `polyRadial_le_one`, `inv_polyRadial_mem_Icc`,
  `continuous_polyRadial`, `polyRadial_hex_bounds`, `inv_polyRadial_hex_bounds`.
* **Polygonal & hexagonal maps**: `regularPolygonDomain`, `unitHexagonDomain`,
  `unitHexagonDomain_edgeLength`, `polyMap`, `polyMapInv`, `polyMapInv_polyMap`,
  `polyMap_polyMapInv`, `norm_polyMap`, `norm_polyMapInv`, `mem_regularPolygonDomain_iff`,
  `bijOn_polyMap_regularPolygon`, `continuous_polyMap`, `continuous_polyMapInv`,
  `differentiableAt_polyMapInv_of_slitPlane`, `det_fderiv_polyMapInv_of_slitPlane`,
  `differentiableAt_polyMapInv_polygon`, `det_fderiv_polyMapInv_polygon`.
* **Elliptical domain & map**: `ellipseDomain`, `ellipseMap`, `ellipseMapInv`,
  `ellipseMapInv_ellipseMap`, `ellipseMap_ellipseMapInv`, `bijOn_ellipseMap_ellipseDomain`,
  `continuous_ellipseMap`, `continuous_ellipseMapInv`, `differentiableAt_ellipseMapInv`,
  `det_fderiv_ellipseMapInv`.
* **Annular domain & map**: `annulusDomain`, `annulusMap`, `annulusMapInv`,
  `annulusMap_polarCoord`, `norm_annulusMap`, `annulusMapInv_annulusMap`,
  `annulusMap_annulusMapInv`, `annulusMap_annulusMapInv_inner`, `mem_annulusDomain_annulusMap`,
  `bijOn_annulusMap_openAnnulus`, `differentiableAt_annulusMapInv`, `det_fderiv_annulusMapInv`,
  `det_fderiv_annulusMapInv_ratio`.

## Source correspondence

* `template.tex` (Sections 3–4):
  - Polygonal angular reduction & radial factor: `sectorAngle`, `polyRadial`,
    `polyRadial_hex_bounds`, `inv_polyRadial_hex_bounds`.
  - Regular polygon & hexagon domain, map, inverse, sector Jacobian: `regularPolygonDomain`,
    `unitHexagonDomain`, `unitHexagonDomain_edgeLength`, `polyMap`, `polyMapInv`,
    `bijOn_polyMap_regularPolygon`, `det_fderiv_polyMapInv_of_slitPlane`,
    `det_fderiv_polyMapInv_polygon`.
  - Elliptical domain, affine map, inverse, constant Jacobian: `ellipseDomain`, `ellipseMap`,
    `ellipseMapInv`, `bijOn_ellipseMap_ellipseDomain`, `det_fderiv_ellipseMapInv`.
  - Annular domain, radial-angular map, inverse, open-annulus Jacobian: `annulusDomain`,
    `annulusMap`, `annulusMapInv`, `annulusMap_polarCoord`, `annulusMapInv_annulusMap`,
    `annulusMap_annulusMapInv`, `det_fderiv_annulusMapInv`, `det_fderiv_annulusMapInv_ratio`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2504_04442

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_e2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_e2_eq_complex_norm (x : E2) : ‖x‖ = ‖(⟨x 0, x 1⟩ : ℂ)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [norm_sq_e2, Complex.sq_norm, Complex.normSq_apply]; ring)

private lemma norm_polar_e2 {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : E2)‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [norm_sq_e2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma norm_innerBase {a : ℝ} (ha : 0 ≤ a) : ‖(!₂[a, 0] : E2)‖ = a :=
  (sq_eq_sq₀ (norm_nonneg _) ha).mp (by rw [norm_sq_e2]; simp)

private lemma innerBase_ne_zero {a : ℝ} (ha : 0 < a) : (!₂[a, 0] : E2) ≠ 0 :=
  fun h ↦ ha.ne' (by simpa [h] using (norm_innerBase ha.le).symm)

private lemma pi_div_bounds {p : ℕ} (hp : 3 ≤ p) : 0 < Real.pi / p ∧ Real.pi / p < Real.pi / 2 :=
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  ⟨div_pos Real.pi_pos hp_pos, (div_lt_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩

/-! ### Section 1: Polar Angle and Polygonal Radial Function -/

section PolarAndRadial

/-- Principal polar angle of a planar point in `(-π, π]`, defaulting to `0` at the origin. -/
noncomputable def polarAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Complex.arg ⟨x 0, x 1⟩

/-- Definitional expansion of `polarAngle`. -/
theorem polarAngle_def (x : EuclideanSpace ℝ (Fin 2)) : polarAngle x = Complex.arg ⟨x 0, x 1⟩ := rfl

/-- The polar angle of the origin is `0`. -/
@[simp, grind =] theorem polarAngle_zero : polarAngle 0 = 0 := by
  rw [polarAngle_def, show (⟨(0 : E2) 0, (0 : E2) 1⟩ : ℂ) = 0 from rfl, Complex.arg_zero]

/-- Positive scalar multiplication preserves `polarAngle`. -/
@[simp] theorem polarAngle_smul_pos {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 2)) :
    polarAngle (c • x) = polarAngle x := by
  rw [polarAngle_def, polarAngle_def, show (⟨(c • x) 0, (c • x) 1⟩ : ℂ) =
    (c : ℂ) * ⟨x 0, x 1⟩ by apply Complex.ext <;> simp, Complex.arg_real_mul _ hc]

/-- Polar-coordinate inversion for `polarAngle` when `0 < r` and `θ ∈ (-π, π]`. -/
theorem polarAngle_polarCoord {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    polarAngle !₂[r * Real.cos θ, r * Real.sin θ] = θ := by
  rw [polarAngle_def, show (⟨(!₂[r * Real.cos θ, r * Real.sin θ] : E2) 0,
      (!₂[r * Real.cos θ, r * Real.sin θ] : E2) 1⟩ : ℂ) =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin],
    Complex.arg_mul_cos_add_sin_mul_I hr hθ]

/-- Cartesian horizontal coordinate recovery `‖x‖ * cos (polarAngle x) = x 0` for all `x`. -/
theorem norm_mul_cos_polarAngle (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ * Real.cos (polarAngle x) = x 0 :=
  (norm_e2_eq_complex_norm x).symm ▸ Complex.norm_mul_cos_arg ⟨x 0, x 1⟩

/-- Cartesian vertical coordinate recovery `‖x‖ * sin (polarAngle x) = x 1` for all `x`. -/
theorem norm_mul_sin_polarAngle (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ * Real.sin (polarAngle x) = x 1 :=
  (norm_e2_eq_complex_norm x).symm ▸ Complex.norm_mul_sin_arg ⟨x 0, x 1⟩

/-- Periodic angular reduction into the fundamental sector `[-α, α)`. -/
noncomputable def sectorAngle (α θ : ℝ) : ℝ := θ - ⌊(θ + α) / (2 * α)⌋ * (2 * α)

/-- Definitional expansion of `sectorAngle`. -/
theorem sectorAngle_def (α θ : ℝ) : sectorAngle α θ = θ - ⌊(θ + α) / (2 * α)⌋ * (2 * α) := rfl

/-- At `θ = 0`, `sectorAngle α 0 = 0` for every real parameter `α`. -/
@[simp, grind =] theorem sectorAngle_zero (α : ℝ) : sectorAngle α 0 = 0 := by
  rw [sectorAngle_def]; rcases eq_or_ne α 0 with rfl | hα
  · simp
  · rw [show (0 + α) / (2 * α) = 2⁻¹ by field_simp [hα]; ring,
      show ⌊(2⁻¹ : ℝ)⌋ = 0 from Int.floor_eq_iff.mpr (by norm_num)]; simp

/-- For `0 < α`, `sectorAngle α θ` lies in `[-α, α)` for every real angle `θ`. -/
theorem sectorAngle_mem_Ico {α : ℝ} (hα0 : 0 < α) (θ : ℝ) : sectorAngle α θ ∈ Ico (-α) α := by
  rw [sectorAngle_def, mem_Ico]
  set x : ℝ := (θ + α) / (2 * α); have h2α : 0 < 2 * α := by positivity
  have hx_mul : x * (2 * α) = θ + α := div_mul_cancel₀ (θ + α) h2α.ne'
  exact ⟨by linarith [hx_mul ▸ mul_le_mul_of_nonneg_right (Int.floor_le x) h2α.le],
    by linarith [hx_mul ▸ mul_lt_mul_of_pos_right (Int.lt_floor_add_one x) h2α]⟩

/-- Explicit evaluation of `sectorAngle α θ` on a half-open sector `[(2k - 1)α, (2k + 1)α)`. -/
theorem sectorAngle_eq_sub_of_mem_Ico {α θ : ℝ} {k : ℤ} (hα0 : 0 < α)
    (hlo : (2 * k - 1 : ℝ) * α ≤ θ) (hhi : θ < (2 * k + 1 : ℝ) * α) :
    sectorAngle α θ = θ - k * (2 * α) :=
  have h2α : 0 < 2 * α := by positivity
  by rw [sectorAngle_def, Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ h2α).mpr (by linarith), (div_lt_iff₀ h2α).mpr (by linarith)⟩]

/-- Polygonal radial scaling factor `cos α / cos (sectorAngle α θ)`. -/
noncomputable def polyRadial (α θ : ℝ) : ℝ := Real.cos α / Real.cos (sectorAngle α θ)

/-- Definitional expansion of `polyRadial`. -/
theorem polyRadial_def (α θ : ℝ) : polyRadial α θ = Real.cos α / Real.cos (sectorAngle α θ) := rfl

/-- At `θ = 0`, `polyRadial α 0 = cos α`. -/
@[simp, grind =] theorem polyRadial_zero (α : ℝ) : polyRadial α 0 = Real.cos α := by
  simp [polyRadial_def]

/-- Evenness of `polyRadial α` for `0 < α`. -/
theorem polyRadial_neg {α : ℝ} (hα0 : 0 < α) (θ : ℝ) : polyRadial α (-θ) = polyRadial α θ := by
  rw [polyRadial_def, polyRadial_def]; congr 1
  set x : ℝ := (θ + α) / (2 * α); set n : ℤ := ⌊x⌋; have h2α : 0 < 2 * α := by positivity
  have hx_mul : x * (2 * α) = θ + α := div_mul_cancel₀ (θ + α) h2α.ne'
  have hneg : (-θ + α) / (2 * α) = 1 - x := by dsimp [x]; field_simp [h2α.ne']; ring
  rcases (Int.floor_le x).eq_or_lt with hn_eq | hn_lt
  · have hθ_eq : θ = (2 * (n : ℝ) - 1) * α := by linarith [hn_eq ▸ hx_mul]
    rw [sectorAngle_def, sectorAngle_def, hneg,
      show ⌊1 - x⌋ = 1 - n by rw [← hn_eq, ← Int.cast_one, ← Int.cast_sub, Int.floor_intCast],
      show θ - (n : ℝ) * (2 * α) = -α by rw [hθ_eq]; ring,
      show -θ - ((1 - n : ℤ) : ℝ) * (2 * α) = -α by push_cast; rw [hθ_eq]; ring]
  · have hn_gt : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
    rw [sectorAngle_def, sectorAngle_def, hneg,
      show ⌊1 - x⌋ = -n from Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
      show -θ - ((-n : ℤ) : ℝ) * (2 * α) = -(θ - (n : ℝ) * (2 * α)) by push_cast; ring,
      Real.cos_neg]

/-- For `0 < α < π / 2`, `cos α ≤ cos (sectorAngle α θ)`. -/
theorem cos_le_cos_sectorAngle {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    Real.cos α ≤ Real.cos (sectorAngle α θ) := by
  have hu := sectorAngle_mem_Ico hα0 θ; rw [← Real.cos_abs (sectorAngle α θ)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.mpr ⟨hu.1, hu.2.le⟩)

/-- For `0 < α < π / 2`, `cos (sectorAngle α θ)` is strictly positive. -/
theorem cos_sectorAngle_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    0 < Real.cos (sectorAngle α θ) :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩).trans_le
    (cos_le_cos_sectorAngle hα0 hα2 θ)

/-- Lower bound `cos α ≤ polyRadial α θ` for `0 < α < π / 2`. -/
theorem cos_le_polyRadial {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    Real.cos α ≤ polyRadial α θ := by
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩
  rw [polyRadial_def, le_div_iff₀ (cos_sectorAngle_pos hα0 hα2 θ)]
  exact mul_le_of_le_one_right hcosα.le (Real.cos_le_one _)

/-- Upper bound `polyRadial α θ ≤ 1` for `0 < α < π / 2`. -/
theorem polyRadial_le_one {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    polyRadial α θ ≤ 1 :=
  (div_le_one (cos_sectorAngle_pos hα0 hα2 θ)).mpr (cos_le_cos_sectorAngle hα0 hα2 θ)

/-- Range containment `polyRadial α θ ∈ [cos α, 1]` for `0 < α < π / 2`. -/
theorem polyRadial_mem_Icc {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    polyRadial α θ ∈ Icc (Real.cos α) 1 :=
  ⟨cos_le_polyRadial hα0 hα2 θ, polyRadial_le_one hα0 hα2 θ⟩

/-- Positivity of `polyRadial α θ` for `0 < α < π / 2`. -/
theorem polyRadial_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    0 < polyRadial α θ :=
  div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩)
    (cos_sectorAngle_pos hα0 hα2 θ)

/-- Lower bound `1 ≤ 1 / polyRadial α θ` for `0 < α < π / 2`. -/
theorem one_le_inv_polyRadial {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    1 ≤ 1 / polyRadial α θ :=
  (one_le_div (polyRadial_pos hα0 hα2 θ)).mpr (polyRadial_le_one hα0 hα2 θ)

/-- Upper bound `1 / polyRadial α θ ≤ 1 / cos α` for `0 < α < π / 2`. -/
theorem inv_polyRadial_le_inv_cos {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    1 / polyRadial α θ ≤ 1 / Real.cos α :=
  one_div_le_one_div_of_le (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩)
    (cos_le_polyRadial hα0 hα2 θ)

/-- Range containment `1 / polyRadial α θ ∈ [1, 1 / cos α]` for `0 < α < π / 2`. -/
theorem inv_polyRadial_mem_Icc {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (θ : ℝ) :
    1 / polyRadial α θ ∈ Icc 1 (1 / Real.cos α) :=
  ⟨one_le_inv_polyRadial hα0 hα2 θ, inv_polyRadial_le_inv_cos hα0 hα2 θ⟩

private lemma continuous_cos_sectorAngle {α : ℝ} (hα0 : 0 < α) :
    Continuous (fun θ : ℝ ↦ Real.cos (sectorAngle α θ)) := by
  have hshift : ∀ c : ℤ, Continuous (fun θ : ℝ ↦ Real.cos (θ - (c : ℝ) * (2 * α))) :=
    fun c ↦ Real.continuous_cos.comp (continuous_id.sub continuous_const)
  rw [continuous_iff_continuousAt]; intro θ₀
  set k : ℤ := ⌊(θ₀ + α) / (2 * α)⌋
  have hmem := sectorAngle_mem_Ico hα0 θ₀; rw [sectorAngle_def] at hmem
  rcases hmem.1.eq_or_lt with h_eq | h_lt
  · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · have hval : Real.cos (sectorAngle α θ₀) = Real.cos (θ₀ - ((k - 1 : ℤ) : ℝ) * (2 * α)) := by
        rw [show θ₀ - ((k - 1 : ℤ) : ℝ) * (2 * α) = α by push_cast; linarith,
          show sectorAngle α θ₀ = -α by rw [sectorAngle_def, ← h_eq], Real.cos_neg]
      refine (hshift (k - 1)).continuousWithinAt.congr_of_eventuallyEq ?_ hval
      filter_upwards [Ioc_mem_nhdsLE (by linarith : θ₀ - 2 * α < θ₀)] with θ hθ
      rcases hθ.2.eq_or_lt with rfl | hlt
      · exact hval
      · rw [sectorAngle_eq_sub_of_mem_Ico (k := k - 1) hα0
          (by push_cast; linarith [hθ.1]) (by push_cast; linarith)]
    · refine (hshift k).continuousWithinAt.congr_of_eventuallyEq ?_ rfl
      filter_upwards [Ico_mem_nhdsGE (by linarith : θ₀ < θ₀ + 2 * α)] with θ hθ
      rw [sectorAngle_eq_sub_of_mem_Ico hα0 (by linarith [hθ.1]) (by linarith [hθ.2])]
  · refine (hshift k).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : (2 * k - 1 : ℝ) * α < θ₀)
      (by linarith [hmem.2] : θ₀ < (2 * k + 1 : ℝ) * α)] with θ hθ
    rw [sectorAngle_eq_sub_of_mem_Ico hα0 hθ.1.le hθ.2]

/-- Continuity of `polyRadial α` on `ℝ` for `0 < α < π / 2`. -/
theorem continuous_polyRadial {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) :
    Continuous (polyRadial α) :=
  continuous_const.div (continuous_cos_sectorAngle hα0)
    fun θ ↦ (cos_sectorAngle_pos hα0 hα2 θ).ne'

/-- Hexagonal radial bounds `√3 / 2 ≤ polyRadial (π / 6) θ ≤ 1`. -/
theorem polyRadial_hex_bounds (θ : ℝ) :
    Real.sqrt 3 / 2 ≤ polyRadial (Real.pi / 6) θ ∧ polyRadial (Real.pi / 6) θ ≤ 1 := by
  simpa [Real.cos_pi_div_six] using
    polyRadial_mem_Icc (by positivity : (0 : ℝ) < Real.pi / 6) (by linarith [Real.pi_pos]) θ

/-- Inverse hexagonal radial bounds `1 ≤ 1 / polyRadial (π / 6) θ ≤ 2 * √3 / 3`. -/
theorem inv_polyRadial_hex_bounds (θ : ℝ) :
    1 ≤ 1 / polyRadial (Real.pi / 6) θ ∧
      1 / polyRadial (Real.pi / 6) θ ≤ 2 * Real.sqrt 3 / 3 := by
  have hmem := inv_polyRadial_mem_Icc (by positivity : (0 : ℝ) < Real.pi / 6)
    (by linarith [Real.pi_pos]) θ
  have hcos : 1 / Real.cos (Real.pi / 6) = 2 * Real.sqrt 3 / 3 := by
    rw [Real.cos_pi_div_six]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    norm_num
  rwa [hcos] at hmem

end PolarAndRadial

/-! ### Section 2: Regular Polygon Domain, Hexagonal Specialization, and Radial Mapping -/

section PolygonMapping

/-- Regular `p`-sided polygon inscribed in the unit circle with first vertex at angle `π / p`. -/
noncomputable def regularPolygonDomain (p : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Polygon.regular p 0 1 (Real.pi / p)).hull ℝ

/-- Definitional expansion of `regularPolygonDomain`. -/
theorem regularPolygonDomain_def (p : ℕ) :
    regularPolygonDomain p = (Polygon.regular p 0 1 (Real.pi / p)).hull ℝ := rfl

/-- Regular hexagon inscribed in the unit circle with unit edge length. -/
noncomputable def unitHexagonDomain : Set (EuclideanSpace ℝ (Fin 2)) := regularPolygonDomain 6

/-- Definitional expansion of `unitHexagonDomain`. -/
theorem unitHexagonDomain_def : unitHexagonDomain = regularPolygonDomain 6 := rfl

/-- Every edge of the inscribed regular hexagon has length `1`. -/
theorem unitHexagonDomain_edgeLength :
    ∀ k : Fin 6, (Polygon.regular 6 0 1 (Real.pi / 6)).edgeLength k = 1 := fun k ↦ by
  rw [Polygon.edgeLength_regular (by decide) 0 zero_le_one (Real.pi / 6) k]
  norm_num [Real.sin_pi_div_six]

/-- Radial-angular diffeomorphism `φ_poly` mapping the closed unit disk onto a regular polygon. -/
noncomputable def polyMap (α : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := polyRadial α (polarAngle u) • u

/-- Definitional expansion of `polyMap`. -/
theorem polyMap_def (α : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    polyMap α u = polyRadial α (polarAngle u) • u := rfl

/-- `polyMap α` fixes the origin. -/
@[simp, grind =] theorem polyMap_zero (α : ℝ) : polyMap α 0 = 0 := by simp [polyMap_def]

/-- Inverse radial-angular mapping `φ_poly⁻¹` on `ℝ²`. -/
noncomputable def polyMapInv (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (1 / polyRadial α (polarAngle x)) • x

/-- Definitional expansion of `polyMapInv`. -/
theorem polyMapInv_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    polyMapInv α x = (1 / polyRadial α (polarAngle x)) • x := rfl

/-- `polyMapInv α` fixes the origin. -/
@[simp, grind =] theorem polyMapInv_zero (α : ℝ) : polyMapInv α 0 = 0 := by simp [polyMapInv_def]

/-- Left-inverse identity `polyMapInv α (polyMap α u) = u` on all of `ℝ²`. -/
theorem polyMapInv_polyMap {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (u : EuclideanSpace ℝ (Fin 2)) : polyMapInv α (polyMap α u) = u := by
  have hr : 0 < polyRadial α (polarAngle u) := polyRadial_pos hα0 hα2 _
  rw [polyMapInv_def, polyMap_def, polarAngle_smul_pos hr u, smul_smul,
    one_div_mul_cancel hr.ne', one_smul]

/-- Right-inverse identity `polyMap α (polyMapInv α x) = x` on all of `ℝ²`. -/
theorem polyMap_polyMapInv {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (x : EuclideanSpace ℝ (Fin 2)) : polyMap α (polyMapInv α x) = x := by
  have hr : 0 < polyRadial α (polarAngle x) := polyRadial_pos hα0 hα2 _
  rw [polyMap_def, polyMapInv_def, polarAngle_smul_pos (one_div_pos.mpr hr) x, smul_smul,
    mul_one_div_cancel hr.ne', one_smul]

/-- Norm identity `‖polyMap α u‖ = ‖u‖ * polyRadial α (polarAngle u)`. -/
theorem norm_polyMap {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (u : EuclideanSpace ℝ (Fin 2)) : ‖polyMap α u‖ = ‖u‖ * polyRadial α (polarAngle u) := by
  rw [polyMap_def, norm_smul, Real.norm_of_nonneg (polyRadial_pos hα0 hα2 _).le, mul_comm]

/-- Norm identity `‖polyMapInv α x‖ = ‖x‖ / polyRadial α (polarAngle x)`. -/
theorem norm_polyMapInv {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖polyMapInv α x‖ = ‖x‖ / polyRadial α (polarAngle x) := by
  rw [polyMapInv_def, norm_smul,
    Real.norm_of_nonneg (one_div_pos.mpr (polyRadial_pos hα0 hα2 _)).le]; ring

private lemma regular_angle_wrap {p : ℕ} (hp0 : (p : ℝ) ≠ 0) {k : Fin p} (hk : (k : ℕ) + 1 = p) :
    Real.pi / p + 2 * Real.pi * ((k : ℝ) + 1) / p = Real.pi / p + 2 * Real.pi := by
  have hkp : (p : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk.symm
  rw [← hkp]; field_simp [hp0]

private lemma regular_finRotate_coord {p : ℕ} (hp : 3 ≤ p) (k : Fin p) (i : Fin 2) :
    Polygon.regular p 0 1 (Real.pi / p) (finRotate p k) i =
      if i = 0 then Real.cos (Real.pi / p + 2 * Real.pi * ((k : ℝ) + 1) / p)
      else Real.sin (Real.pi / p + 2 * Real.pi * ((k : ℝ) + 1) / p) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polygon.regular_apply]
  simp only [PiLp.zero_apply, zero_add, one_mul, Fin.coe_finRotate_eq_ite]
  rcases eq_or_ne i 0 with rfl | hi <;> by_cases hk : (k : ℕ) + 1 = p <;>
    simp [hk, regular_angle_wrap hp0, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma mem_closedEdgeHalfPlane_regular_iff {p : ℕ} (hp : 3 ≤ p) (k : Fin p) (x : E2) :
    x ∈ (Polygon.regular p 0 1 (Real.pi / p)).closedEdgeHalfPlane
        EuclideanGeometry.stdPlaneOrientation k ↔
      Real.cos (2 * ((k : ℝ) + 1) * (Real.pi / p)) * x 0 +
        Real.sin (2 * ((k : ℝ) + 1) * (Real.pi / p)) * x 1 ≤ Real.cos (Real.pi / p) := by
  set poly := Polygon.regular p 0 1 (Real.pi / p)
  set α : ℝ := Real.pi / p; set β : ℝ := 2 * ((k : ℝ) + 1) * α
  rw [Polygon.mem_closedEdgeHalfPlane_iff, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
    Polygon.edgeVec_def]
  simp only [PiLp.sub_apply, vsub_eq_sub]
  have h1 : α + 2 * Real.pi * (k : ℕ) / p = β - α := by dsimp [α, β]; ring
  have h2 : α + 2 * Real.pi * ((k : ℝ) + 1) / p = β + α := by dsimp [α, β]; ring
  rw [show poly k 0 = Real.cos (β - α) by simp [poly, Polygon.regular_apply, α, h1],
    show poly k 1 = Real.sin (β - α) by simp [poly, Polygon.regular_apply, α, h1],
    show poly (finRotate p k) 0 = Real.cos (β + α) by
      simpa [poly, α, h2] using regular_finRotate_coord hp k 0,
    show poly (finRotate p k) 1 = Real.sin (β + α) by
      simpa [poly, α, h2] using regular_finRotate_coord hp k 1,
    show (Real.cos (β + α) - Real.cos (β - α)) * (x 1 - Real.sin (β - α)) -
        (Real.sin (β + α) - Real.sin (β - α)) * (x 0 - Real.cos (β - α)) =
        2 * Real.sin α * (Real.cos α - (Real.cos β * x 0 + Real.sin β * x 1)) by
      rw [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
      linear_combination 2 * Real.sin α * Real.cos α * (Real.sin_sq_add_cos_sq β)]
  obtain ⟨ha0, ha2⟩ := pi_div_bounds hp
  rw [mul_nonneg_iff_of_pos_left
    (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith))), sub_nonneg]

/-- Polar-radial membership characterization of `regularPolygonDomain p` for `3 ≤ p`. -/
theorem mem_regularPolygonDomain_iff {p : ℕ} (hp : 3 ≤ p) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ regularPolygonDomain p ↔ ‖x‖ ≤ polyRadial (Real.pi / p) (polarAngle x) := by
  obtain ⟨hα0, hα2⟩ := pi_div_bounds hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  set α : ℝ := Real.pi / p; set θ : ℝ := polarAngle x
  rw [regularPolygonDomain_def,
    (Polygon.isStrictlyPosConvex_regular hp 0 zero_lt_one α).hull_eq_iInter_closedEdgeHalfPlane,
    mem_iInter]
  have h_edge : ∀ k : Fin p,
      x ∈ (Polygon.regular p 0 1 α).closedEdgeHalfPlane EuclideanGeometry.stdPlaneOrientation k ↔
        ‖x‖ * Real.cos (θ - 2 * ((k : ℝ) + 1) * α) ≤ Real.cos α := fun k ↦ by
    rw [mem_closedEdgeHalfPlane_regular_iff hp k x,
      show Real.cos (2 * ((k : ℝ) + 1) * (Real.pi / p)) * x 0 +
        Real.sin (2 * ((k : ℝ) + 1) * (Real.pi / p)) * x 1 =
        ‖x‖ * Real.cos (θ - 2 * ((k : ℝ) + 1) * α) by
      rw [← norm_mul_cos_polarAngle x, ← norm_mul_sin_polarAngle x, Real.cos_sub]; dsimp [α]; ring]
  simp_rw [h_edge]; rw [polyRadial_def, le_div_iff₀ (cos_sectorAngle_pos hα0 hα2 θ)]
  set m : ℤ := ⌊(θ + α) / (2 * α)⌋
  have hpα : (p : ℝ) * α = Real.pi := mul_div_cancel₀ Real.pi hp_pos.ne'
  have hpZ : (0 : ℤ) < p := by omega
  have hmod : ∀ z : ℤ, 0 ≤ z % (p : ℤ) ∧ z % (p : ℤ) < p :=
    fun z ↦ ⟨Int.emod_nonneg _ hpZ.ne', Int.emod_lt_of_pos _ hpZ⟩
  have h2pi : ∀ q : ℤ, (q : ℝ) * (2 * Real.pi) = (q : ℝ) * (p : ℝ) * (2 * α) :=
    fun q ↦ by rw [← hpα]; ring
  constructor
  · intro hall
    set r' : ℤ := (m - 1) % (p : ℤ); set q : ℤ := (m - 1) / (p : ℤ)
    let k : Fin p := ⟨r'.toNat, by have := (hmod (m - 1)).2; omega⟩
    have hm_eq : (m : ℝ) = ((k : ℝ) + 1) + (q : ℝ) * (p : ℝ) := by
      have hdiv := Int.ediv_mul_add_emod (m - 1) (p : ℤ)
      exact_mod_cast (show m = (k : ℤ) + 1 + q * (p : ℤ) by
        rw [Int.toNat_of_nonneg (hmod (m - 1)).1]; dsimp [q, r'] at hdiv ⊢; omega)
    have hang : θ - 2 * ((k : ℝ) + 1) * α = sectorAngle α θ + (q : ℝ) * (2 * Real.pi) := by
      rw [sectorAngle_def, h2pi, hm_eq]; ring
    simpa [hang, Real.cos_add_int_mul_two_pi] using hall k
  · intro hsec k
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)) hsec
    set φ : ℝ := sectorAngle α θ; have hφ : φ ∈ Ico (-α) α := sectorAngle_mem_Ico hα0 θ
    set n : ℤ := m - ((k : ℤ) + 1); set q : ℤ := n / (p : ℤ); set r' : ℤ := n % (p : ℤ)
    have hn_eq : (n : ℝ) = (q : ℝ) * (p : ℝ) + (r' : ℝ) := by
      have hdiv := Int.ediv_mul_add_emod n (p : ℤ)
      exact_mod_cast (show n = q * (p : ℤ) + r' by dsimp [q, r'] at hdiv ⊢; omega)
    have hang : θ - 2 * ((k : ℝ) + 1) * α =
        (φ + (r' : ℝ) * (2 * α)) + (q : ℝ) * (2 * Real.pi) := by
      dsimp [φ]; rw [sectorAngle_def, h2pi,
        show (m : ℝ) = (k : ℝ) + 1 + (n : ℝ) by push_cast [n]; ring, hn_eq]; ring
    rw [hang, Real.cos_add_int_mul_two_pi]
    rcases eq_or_lt_of_le (hmod n).1 with hr0 | hr_pos
    · rw [show r' = 0 from hr0.symm]; simp
    · have hr1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ r')
      have hrp1 : (r' : ℝ) ≤ (p : ℝ) - 1 := by
        exact_mod_cast (by have := (hmod n).2; omega : r' ≤ (p : ℤ) - 1)
      set ψ : ℝ := φ + (r' : ℝ) * (2 * α)
      have hψ_lo : α ≤ ψ := by nlinarith [hφ.1]
      have hψ_hi : ψ ≤ 2 * Real.pi - α := by
        linarith [(by nlinarith [hφ.2] : ψ ≤ α + ((p : ℝ) - 1) * (2 * α))]
      rw [← Real.cos_abs φ]
      rcases le_or_gt ψ Real.pi with hpi | hpi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) hpi
          ((abs_le.mpr ⟨hφ.1, hφ.2.le⟩).trans hψ_lo)
      · rw [← Real.cos_two_pi_sub ψ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith)
          ((abs_le.mpr ⟨hφ.1, hφ.2.le⟩).trans (by linarith))

/-- The origin lies in `regularPolygonDomain p` for `3 ≤ p`. -/
theorem zero_mem_regularPolygonDomain {p : ℕ} (hp : 3 ≤ p) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ regularPolygonDomain p := by
  obtain ⟨_, hα2⟩ := pi_div_bounds hp
  rw [mem_regularPolygonDomain_iff hp, norm_zero, polarAngle_zero, polyRadial_zero]
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩).le

/-- `polyMap (π / p)` is a bijection from the closed unit ball onto `regularPolygonDomain p`. -/
theorem bijOn_polyMap_regularPolygon {p : ℕ} (hp : 3 ≤ p) :
    BijOn (polyMap (Real.pi / p)) (closedBall 0 1) (regularPolygonDomain p) := by
  obtain ⟨hα0, hα2⟩ := pi_div_bounds hp; set α : ℝ := Real.pi / p
  refine ⟨fun u hu ↦ ?_, fun u _ v _ h ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_regularPolygonDomain_iff hp, norm_polyMap hα0 hα2, polyMap_def,
      polarAngle_smul_pos (polyRadial_pos hα0 hα2 _) u]
    exact mul_le_of_le_one_left (polyRadial_pos hα0 hα2 _).le (mem_closedBall_zero_iff.mp hu)
  · simpa [polyMapInv_polyMap hα0 hα2] using congrArg (polyMapInv α) h
  · refine ⟨polyMapInv α x, ?_, polyMap_polyMapInv hα0 hα2 x⟩
    rw [mem_closedBall_zero_iff, norm_polyMapInv hα0 hα2]
    exact div_le_one_of_le₀ ((mem_regularPolygonDomain_iff hp x).mp hx)
      (polyRadial_pos hα0 hα2 _).le

/-- `polyMap (π / 6)` is a bijection from the closed unit ball onto `unitHexagonDomain`. -/
theorem bijOn_polyMap_unitHexagon :
    BijOn (polyMap (Real.pi / 6)) (closedBall 0 1) unitHexagonDomain :=
  bijOn_polyMap_regularPolygon (by decide)

private noncomputable def toComplexCLM : E2 →L[ℝ] ℂ where
  toFun y := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I
  map_add' y z := by apply Complex.ext <;> simp
  map_smul' c y := by apply Complex.ext <;> simp
  cont := by fun_prop

@[simp] private lemma toComplexCLM_re (y : E2) : (toComplexCLM y).re = y 0 := by simp [toComplexCLM]
@[simp] private lemma toComplexCLM_im (y : E2) : (toComplexCLM y).im = y 1 := by simp [toComplexCLM]

private lemma polarAngle_eq_arg_toComplexCLM : polarAngle = Complex.arg ∘ toComplexCLM :=
  funext fun y ↦ congrArg Complex.arg (by apply Complex.ext <;> simp)

private lemma polarAngle_eq_pi_of_negReal {x : E2} (hx : x ≠ 0) (hcut : ¬(0 < x 0 ∨ x 1 ≠ 0)) :
    x 0 < 0 ∧ x 1 = 0 ∧ polarAngle x = Real.pi := by
  push Not at hcut
  have hx0 : x 0 < 0 := hcut.1.lt_of_ne fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hcut.2])
  exact ⟨hx0, hcut.2, Complex.arg_eq_pi_iff.mpr ⟨hx0, hcut.2⟩⟩

private lemma tendsto_polarAngle_negReal {x : E2} (hx0 : x 0 < 0) (hx1 : x 1 = 0) :
    Tendsto polarAngle (𝓝[{y : E2 | 0 ≤ y 1}] x) (𝓝 Real.pi) ∧
      Tendsto polarAngle (𝓝[{y : E2 | y 1 < 0}] x) (𝓝 (-Real.pi)) := by
  have hz_re : (toComplexCLM x).re < 0 := by simpa using hx0
  have hz_im : (toComplexCLM x).im = 0 := by simpa using hx1
  rw [polarAngle_eq_arg_toComplexCLM]
  refine ⟨(Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hz_re hz_im).comp ?_,
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hz_re hz_im).comp ?_⟩ <;>
  · rw [tendsto_nhdsWithin_iff]
    exact ⟨toComplexCLM.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun y hy ↦ by simpa using hy⟩

private lemma continuousAt_polyRadial_polarAngle {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    {x : E2} (hx : x ≠ 0) : ContinuousAt (fun y : E2 ↦ polyRadial α (polarAngle y)) x := by
  by_cases hcut : 0 < x 0 ∨ x 1 ≠ 0
  · have hslit : toComplexCLM x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, toComplexCLM_re, toComplexCLM_im]; exact hcut
    rw [show (fun y : E2 ↦ polyRadial α (polarAngle y)) =
      (polyRadial α ∘ Complex.arg) ∘ toComplexCLM from funext fun y ↦ by
        rw [polarAngle_eq_arg_toComplexCLM]; rfl]
    exact ((continuous_polyRadial hα0 hα2).continuousAt.comp
      (Complex.continuousAt_arg hslit)).comp toComplexCLM.continuous.continuousAt
  · obtain ⟨hx0, hx1, harg⟩ := polarAngle_eq_pi_of_negReal hx hcut
    obtain ⟨ht_ge, ht_lt⟩ := tendsto_polarAngle_negReal hx0 hx1
    have hunion : ({y : E2 | 0 ≤ y 1} : Set _) ∪ {y : E2 | y 1 < 0} = univ := by
      ext y; simp [le_or_gt]
    have hsup :=
      (by rw [harg]; exact (continuous_polyRadial hα0 hα2).continuousAt.tendsto.comp ht_ge :
        Tendsto (fun y ↦ polyRadial α (polarAngle y)) (𝓝[{y : E2 | 0 ≤ y 1}] x)
          (𝓝 (polyRadial α (polarAngle x)))).sup
      (by rw [harg, ← polyRadial_neg hα0 Real.pi]
          exact (continuous_polyRadial hα0 hα2).continuousAt.tendsto.comp ht_lt :
        Tendsto (fun y ↦ polyRadial α (polarAngle y)) (𝓝[{y : E2 | y 1 < 0}] x)
          (𝓝 (polyRadial α (polarAngle x))))
    rwa [← nhdsWithin_union, hunion, nhdsWithin_univ] at hsup

/-- Global continuity of `polyMap α` on `ℝ²` for `0 < α < π / 2`. -/
theorem continuous_polyMap {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) :
    Continuous (polyMap α) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [polyMap_zero, dist_zero_right, polyMap_def, norm_smul,
      Real.norm_of_nonneg (polyRadial_pos hα0 hα2 _).le]
    exact (mul_le_of_le_one_left (norm_nonneg y) (polyRadial_le_one hα0 hα2 _)).trans_lt
      (by simpa [dist_zero_right] using hy)
  · exact (continuousAt_polyRadial_polarAngle hα0 hα2 hx).smul continuousAt_id

/-- Global continuity of `polyMapInv α` on `ℝ²` for `0 < α < π / 2`. -/
theorem continuous_polyMapInv {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) :
    Continuous (polyMapInv α) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Metric.continuousAt_iff]; intro ε hε
    have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩
    refine ⟨ε * Real.cos α, mul_pos hε hcos, fun y hy ↦ ?_⟩
    rw [polyMapInv_zero, dist_zero_right, polyMapInv_def, norm_smul,
      Real.norm_of_nonneg (one_div_pos.mpr (polyRadial_pos hα0 hα2 _)).le]
    calc (1 / polyRadial α (polarAngle y)) * ‖y‖
        ≤ (1 / Real.cos α) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (inv_polyRadial_le_inv_cos hα0 hα2 _) (norm_nonneg y)
      _ < (1 / Real.cos α) * (ε * Real.cos α) :=
          mul_lt_mul_of_pos_left (by simpa [dist_zero_right] using hy) (one_div_pos.mpr hcos)
      _ = ε := by field_simp [hcos.ne']
  · exact (continuous_const.continuousAt.div (continuousAt_polyRadial_polarAngle hα0 hα2 hx)
      (polyRadial_pos hα0 hα2 _).ne').smul continuousAt_id

private lemma det_radial_smul_fderiv {x : E2} (hx : x ≠ 0) (f : E2 → ℝ) (f' : E2 →L[ℝ] ℝ)
    (hf : HasFDerivAt f f' x) :
    DifferentiableAt ℝ (fun y ↦ f y • y) x ∧
      (fderiv ℝ (fun y ↦ f y • y) x : E2 →ₗ[ℝ] E2).det = (f' x + f x) * f x := by
  have hderiv : HasFDerivAt (fun y ↦ f y • y)
      (f x • ContinuousLinearMap.id ℝ E2 + f'.smulRight x) x := hf.smul (hasFDerivAt_id x)
  refine ⟨hderiv.differentiableAt, ?_⟩; rw [hderiv.fderiv]
  let x_perp : E2 := !₂[-x 1, x 0]
  have hli : LinearIndependent ℝ ![x, x_perp] :=
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent).mp (by
      rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      simp only [x_perp, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show x 0 * x 0 - x 1 * -x 1 = ‖x‖ ^ 2 by rw [norm_sq_e2]; ring]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hspan : Submodule.span ℝ (Set.range ![x, x_perp]) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hli).trans (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]))
  let b := Module.Basis.mk hli hspan.ge
  have hb0 : b 0 = x := Module.Basis.mk_apply hli hspan.ge 0
  have hb1 : b 1 = x_perp := Module.Basis.mk_apply hli hspan.ge 1
  set T : E2 →L[ℝ] E2 := f x • ContinuousLinearMap.id ℝ E2 + f'.smulRight x
  have hT0 : (T : E2 →ₗ[ℝ] E2) (b 0) = (f' x + f x) • b 0 + (0 : ℝ) • b 1 := by
    rw [hb0]; change f x • x + f' x • x = (f' x + f x) • x + (0 : ℝ) • b 1; module
  have hT1 : (T : E2 →ₗ[ℝ] E2) (b 1) = f' x_perp • b 0 + f x • b 1 := by
    rw [hb0, hb1]; change f x • x_perp + f' x_perp • x = f' x_perp • x + f x • x_perp; module
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hT0, hT1, map_add, map_smul, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private lemma hasFDerivAt_norm_e2 {x : E2} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E2 ↦ ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  convert (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt
    x (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  · ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext v; rw [Real.sqrt_sq (norm_nonneg x)]; simp only [smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_inv_norm_e2 {x : E2} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E2 ↦ ‖y‖⁻¹) (-(‖x‖ ^ 3)⁻¹ • innerSL ℝ x) x := by
  have hinv :=
    (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x (hasFDerivAt_norm_e2 hx)
  convert hinv using 1
  · rfl
  · ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma polyMapInv_eq_sector_map {α : ℝ} (hα0 : 0 < α) {k : ℤ} {y : E2}
    (hlo : (2 * k - 1 : ℝ) * α < polarAngle y) (hhi : polarAngle y < (2 * k + 1 : ℝ) * α) :
    polyMapInv α y =
      (((Real.cos (2 * k * α) * y 0 + Real.sin (2 * k * α) * y 1) / Real.cos α) * ‖y‖⁻¹) • y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [polyMapInv_def, polyRadial_def, sectorAngle_eq_sub_of_mem_Ico hα0 hlo.le hhi, one_div_div,
      Real.cos_sub]
    congr 1; rw [← norm_mul_cos_polarAngle y, ← norm_mul_sin_polarAngle y]
    field_simp [norm_ne_zero_iff.mpr hy]

private lemma det_fderiv_polySector_aux {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (β : ℝ) {x : E2} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : E2 ↦
        (((Real.cos β * y 0 + Real.sin β * y 1) / Real.cos α) * ‖y‖⁻¹) • y) x ∧
      (fderiv ℝ (fun y : E2 ↦
        (((Real.cos β * y 0 + Real.sin β * y 1) / Real.cos α) * ‖y‖⁻¹) • y) x :
          E2 →ₗ[ℝ] E2).det = (Real.cos (polarAngle x - β) / Real.cos α) ^ 2 := by
  have hcosα : Real.cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩).ne'
  let L : E2 →L[ℝ] ℝ :=
    { toFun := fun y ↦ (Real.cos β * y 0 + Real.sin β * y 1) / Real.cos α
      map_add' := fun y z ↦ by simp; ring
      map_smul' := fun c y ↦ by simp; ring
      cont := by fun_prop }
  obtain ⟨hdiff, hdet⟩ := det_radial_smul_fderiv hx (fun y ↦ L y * ‖y‖⁻¹) _
    (L.hasFDerivAt.mul (hasFDerivAt_inv_norm_e2 hx))
  refine ⟨hdiff, ?_⟩
  change (fderiv ℝ (fun y : E2 ↦ (L y * ‖y‖⁻¹) • y) x : E2 →ₗ[ℝ] E2).det = _
  rw [hdet]; have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hfx_zero : (L x • (-(‖x‖ ^ 3)⁻¹ • innerSL ℝ x) + ‖x‖⁻¹ • L) x = 0 := by
    simp only [add_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    field_simp [hn]; ring
  have hLx : L x * ‖x‖⁻¹ = Real.cos (polarAngle x - β) / Real.cos α := by
    dsimp [L]; rw [← norm_mul_cos_polarAngle x, ← norm_mul_sin_polarAngle x, Real.cos_sub]
    field_simp [hn, hcosα]
  rw [hfx_zero, zero_add, hLx, sq]

private lemma polyMapInv_eventuallyEq_of_slitPlane {α : ℝ} (hα0 : 0 < α)
    {x : E2} (hcut : 0 < x 0 ∨ x 1 ≠ 0) {k : ℤ}
    (hlo : (2 * k - 1 : ℝ) * α < polarAngle x) (hhi : polarAngle x < (2 * k + 1 : ℝ) * α) :
    polyMapInv α =ᶠ[𝓝 x] fun y : E2 ↦
      (((Real.cos (2 * k * α) * y 0 + Real.sin (2 * k * α) * y 1) / Real.cos α) * ‖y‖⁻¹) • y := by
  have hslit : toComplexCLM x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, toComplexCLM_re, toComplexCLM_im]; exact hcut
  have hcont : ContinuousAt polarAngle x := by
    rw [polarAngle_eq_arg_toComplexCLM]
    exact (Complex.continuousAt_arg hslit).comp toComplexCLM.continuous.continuousAt
  filter_upwards [hcont.tendsto.eventually (lt_mem_nhds hlo),
    hcont.tendsto.eventually (gt_mem_nhds hhi)] with y hy_lo hy_hi
  exact polyMapInv_eq_sector_map hα0 hy_lo hy_hi

/-- Differentiability of `polyMapInv α` on open slit-plane sectors. -/
theorem differentiableAt_polyMapInv_of_slitPlane {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hcut : 0 < x 0 ∨ x 1 ≠ 0) {k : ℤ}
    (hlo : (2 * k - 1 : ℝ) * α < polarAngle x) (hhi : polarAngle x < (2 * k + 1 : ℝ) * α) :
    DifferentiableAt ℝ (polyMapInv α) x :=
  (det_fderiv_polySector_aux hα0 hα2 (2 * k * α) hx).1.congr_of_eventuallyEq
    (polyMapInv_eventuallyEq_of_slitPlane hα0 hcut hlo hhi)

/-- Jacobian determinant `(fderiv ℝ (polyMapInv α) x).det = (1 / polyRadial α (polarAngle x)) ^ 2`
on open slit-plane sectors. -/
theorem det_fderiv_polyMapInv_of_slitPlane {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hcut : 0 < x 0 ∨ x 1 ≠ 0) {k : ℤ}
    (hlo : (2 * k - 1 : ℝ) * α < polarAngle x) (hhi : polarAngle x < (2 * k + 1 : ℝ) * α) :
    (fderiv ℝ (polyMapInv α) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det =
      (1 / polyRadial α (polarAngle x)) ^ 2 := by
  rw [(polyMapInv_eventuallyEq_of_slitPlane hα0 hcut hlo hhi).fderiv_eq,
    (det_fderiv_polySector_aux hα0 hα2 (2 * k * α) hx).2, polyRadial_def,
    sectorAngle_eq_sub_of_mem_Ico hα0 hlo.le hhi, one_div_div]; ring_nf

private lemma polyMapInv_polygon_eventuallyEq {p : ℕ} (hp : 3 ≤ p) {x : E2} (hx : x ≠ 0)
    (hodd : ∀ k : ℤ, polarAngle x ≠ (2 * k + 1 : ℝ) * (Real.pi / p)) :
    ∃ k : ℤ, (2 * k - 1 : ℝ) * (Real.pi / p) < polarAngle x ∧
      polarAngle x < (2 * k + 1 : ℝ) * (Real.pi / p) ∧
      polyMapInv (Real.pi / p) =ᶠ[𝓝 x] fun y : E2 ↦
        (((Real.cos (2 * k * (Real.pi / p)) * y 0 +
          Real.sin (2 * k * (Real.pi / p)) * y 1) / Real.cos (Real.pi / p)) * ‖y‖⁻¹) • y := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  set α : ℝ := Real.pi / p; have hα0 : 0 < α := div_pos Real.pi_pos hp_pos
  set k : ℤ := ⌊(polarAngle x + α) / (2 * α)⌋
  have hmem := sectorAngle_mem_Ico hα0 (polarAngle x); rw [sectorAngle_def] at hmem
  have hlo : (2 * k - 1 : ℝ) * α < polarAngle x :=
    (by linarith [hmem.1] : (2 * k - 1 : ℝ) * α ≤ polarAngle x).lt_of_ne
      fun h ↦ hodd (k - 1) (by push_cast; linarith)
  have hhi : polarAngle x < (2 * k + 1 : ℝ) * α := by linarith [hmem.2]
  refine ⟨k, hlo, hhi, ?_⟩
  by_cases hcut : 0 < x 0 ∨ x 1 ≠ 0
  · exact polyMapInv_eventuallyEq_of_slitPlane hα0 hcut hlo hhi
  · obtain ⟨hx0, hx1, harg⟩ := polarAngle_eq_pi_of_negReal hx hcut
    have hpi_eq : Real.pi = 2 * k * α := by
      have hpα : (p : ℝ) * α = Real.pi := mul_div_cancel₀ Real.pi hp_pos.ne'
      have hk1 : (2 * (k : ℝ) - 1) < (p : ℝ) :=
        lt_of_mul_lt_mul_right (by rw [hpα, ← harg]; exact hlo) hα0.le
      have hk2 : (p : ℝ) < (2 * (k : ℝ) + 1) :=
        lt_of_mul_lt_mul_right (by rw [hpα, ← harg]; exact hhi) hα0.le
      have hlt1 : (p : ℤ) - 1 < 2 * k := by exact_mod_cast (by linarith : (p : ℝ) - 1 < 2 * k)
      have hlt2 : 2 * k < (p : ℤ) + 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) < p + 1)
      rw [← hpα, (by exact_mod_cast (by omega : (p : ℤ) = 2 * k) : (p : ℝ) = 2 * (k : ℝ))]
    obtain ⟨ht_ge, ht_lt⟩ := tendsto_polarAngle_negReal hx0 hx1
    have hev_ge : ∀ᶠ y in 𝓝[{y : E2 | 0 ≤ y 1}] x,
        polyMapInv α y = (((Real.cos (2 * k * α) * y 0 +
          Real.sin (2 * k * α) * y 1) / Real.cos α) * ‖y‖⁻¹) • y := by
      filter_upwards [ht_ge.eventually (Ioo_mem_nhds (by linarith : Real.pi - α < Real.pi)
        (by linarith : Real.pi < Real.pi + α))] with y hy
      exact polyMapInv_eq_sector_map hα0 (by linarith [hy.1]) (by linarith [hy.2])
    have hev_lt : ∀ᶠ y in 𝓝[{y : E2 | y 1 < 0}] x,
        polyMapInv α y = (((Real.cos (2 * k * α) * y 0 +
          Real.sin (2 * k * α) * y 1) / Real.cos α) * ‖y‖⁻¹) • y := by
      filter_upwards [ht_lt.eventually (Ioo_mem_nhds (by linarith : -Real.pi - α < -Real.pi)
        (by linarith : -Real.pi < -Real.pi + α))] with y hy
      rw [polyMapInv_eq_sector_map hα0 (k := -k) (by push_cast; linarith [hy.1])
        (by push_cast; linarith [hy.2]),
        show Real.cos (2 * ((-k : ℤ) : ℝ) * α) = Real.cos (2 * k * α) by
          push_cast; rw [show 2 * -(k : ℝ) * α = -(2 * k * α) by ring, Real.cos_neg],
        show Real.sin (2 * ((-k : ℤ) : ℝ) * α) = Real.sin (2 * k * α) by
          rw [show 2 * ((-k : ℤ) : ℝ) * α = 2 * k * α - 2 * Real.pi by push_cast; linarith,
            Real.sin_sub_two_pi]]
    have hunion : ({y : E2 | 0 ≤ y 1} : Set _) ∪ {y : E2 | y 1 < 0} = univ := by
      ext y; simp [le_or_gt]
    have hsup := Filter.eventually_sup.mpr ⟨hev_ge, hev_lt⟩
    rwa [← nhdsWithin_union, hunion, nhdsWithin_univ] at hsup

/-- Differentiability of `polyMapInv (π / p)` away from the `p` vertex rays (`3 ≤ p`). -/
theorem differentiableAt_polyMapInv_polygon {p : ℕ} (hp : 3 ≤ p)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (hodd : ∀ k : ℤ, polarAngle x ≠ (2 * k + 1 : ℝ) * (Real.pi / p)) :
    DifferentiableAt ℝ (polyMapInv (Real.pi / p)) x := by
  obtain ⟨hα0, hα2⟩ := pi_div_bounds hp
  obtain ⟨k, _, _, hev⟩ := polyMapInv_polygon_eventuallyEq hp hx hodd
  exact (det_fderiv_polySector_aux hα0 hα2 (2 * k * (Real.pi / p)) hx).1.congr_of_eventuallyEq hev

/-- Jacobian determinant of `polyMapInv (π / p)` away from the `p` vertex rays (`3 ≤ p`). -/
theorem det_fderiv_polyMapInv_polygon {p : ℕ} (hp : 3 ≤ p)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (hodd : ∀ k : ℤ, polarAngle x ≠ (2 * k + 1 : ℝ) * (Real.pi / p)) :
    (fderiv ℝ (polyMapInv (Real.pi / p)) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det =
      (1 / polyRadial (Real.pi / p) (polarAngle x)) ^ 2 := by
  obtain ⟨hα0, hα2⟩ := pi_div_bounds hp
  obtain ⟨k, hlo, hhi, hev⟩ := polyMapInv_polygon_eventuallyEq hp hx hodd
  rw [hev.fderiv_eq, (det_fderiv_polySector_aux hα0 hα2 (2 * k * (Real.pi / p)) hx).2,
    polyRadial_def, sectorAngle_eq_sub_of_mem_Ico hα0 hlo.le hhi, one_div_div]; ring_nf

end PolygonMapping

/-! ### Section 3: Elliptical Domain and Affine Diffeomorphism -/

section EllipseMapping

/-- Axis-aligned closed elliptical domain `{(x, y) | (x / A)^2 + (y / B)^2 ≤ 1}`. -/
def ellipseDomain (A B : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 / A) ^ 2 + (x 1 / B) ^ 2 ≤ 1}

/-- Definitional expansion of `ellipseDomain`. -/
theorem ellipseDomain_def (A B : ℝ) :
    ellipseDomain A B = {x | (x 0 / A) ^ 2 + (x 1 / B) ^ 2 ≤ 1} := rfl

/-- Membership criterion for `ellipseDomain`. -/
@[simp, grind =] theorem mem_ellipseDomain_iff {A B : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ellipseDomain A B ↔ (x 0 / A) ^ 2 + (x 1 / B) ^ 2 ≤ 1 := Iff.rfl

/-- Affine coordinate mapping `φ_ell(u, v) = (A u, B v)` from the unit disk onto the ellipse. -/
noncomputable def ellipseMap (A B : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := !₂[A * u 0, B * u 1]

/-- Definitional expansion of `ellipseMap`. -/
theorem ellipseMap_def (A B : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ellipseMap A B u = !₂[A * u 0, B * u 1] := rfl

/-- First coordinate evaluation of `ellipseMap`. -/
@[simp, grind =] theorem ellipseMap_apply_zero (A B : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ellipseMap A B u 0 = A * u 0 := rfl

/-- Second coordinate evaluation of `ellipseMap`. -/
@[simp, grind =] theorem ellipseMap_apply_one (A B : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ellipseMap A B u 1 = B * u 1 := rfl

/-- Inverse affine mapping `φ_ell⁻¹(x, y) = (x / A, y / B)`. -/
noncomputable def ellipseMapInv (A B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := !₂[x 0 / A, x 1 / B]

/-- Definitional expansion of `ellipseMapInv`. -/
theorem ellipseMapInv_def (A B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseMapInv A B x = !₂[x 0 / A, x 1 / B] := rfl

/-- First coordinate evaluation of `ellipseMapInv`. -/
@[simp, grind =] theorem ellipseMapInv_apply_zero (A B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseMapInv A B x 0 = x 0 / A := rfl

/-- Second coordinate evaluation of `ellipseMapInv`. -/
@[simp, grind =] theorem ellipseMapInv_apply_one (A B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseMapInv A B x 1 = x 1 / B := rfl

/-- Left-inverse identity `ellipseMapInv A B (ellipseMap A B u) = u` for `0 < A, 0 < B`. -/
theorem ellipseMapInv_ellipseMap {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (u : EuclideanSpace ℝ (Fin 2)) : ellipseMapInv A B (ellipseMap A B u) = u := by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀, hA.ne', hB.ne']

/-- Right-inverse identity `ellipseMap A B (ellipseMapInv A B x) = x` for `0 < A, 0 < B`. -/
theorem ellipseMap_ellipseMapInv {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (x : EuclideanSpace ℝ (Fin 2)) : ellipseMap A B (ellipseMapInv A B x) = x := by
  ext i; fin_cases i <;> simp [mul_div_cancel₀, hA.ne', hB.ne']

/-- Membership equivalence `ellipseMap A B u ∈ ellipseDomain A B ↔ u ∈ closedBall 0 1`. -/
theorem mem_ellipseDomain_ellipseMap_iff {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ellipseMap A B u ∈ ellipseDomain A B ↔ u ∈ closedBall 0 1 := by
  rw [mem_ellipseDomain_iff, ellipseMap_apply_zero, ellipseMap_apply_one,
    mul_div_cancel_left₀ _ hA.ne', mul_div_cancel_left₀ _ hB.ne',
    EuclideanSpace.closedBall_zero_eq 1 zero_le_one, mem_ofPred_eq, Fin.sum_univ_two, one_pow]

/-- `ellipseMap A B` is a bijection from `closedBall 0 1` onto `ellipseDomain A B`. -/
theorem bijOn_ellipseMap_ellipseDomain {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    BijOn (ellipseMap A B) (closedBall 0 1) (ellipseDomain A B) := by
  refine ⟨fun u hu ↦ (mem_ellipseDomain_ellipseMap_iff hA hB u).mpr hu,
    fun u _ v _ h ↦ by simpa [ellipseMapInv_ellipseMap hA hB] using congrArg (ellipseMapInv A B) h,
    fun x hx ↦ ⟨ellipseMapInv A B x, ?_, ellipseMap_ellipseMapInv hA hB x⟩⟩
  rw [← mem_ellipseDomain_ellipseMap_iff hA hB, ellipseMap_ellipseMapInv hA hB]; exact hx

private noncomputable def ellipseMapInvCLM (A B : ℝ) : E2 →L[ℝ] E2 where
  toFun := ellipseMapInv A B
  map_add' x y := by ext i; fin_cases i <;> simp [add_div]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_div_assoc]
  cont := by
    rw [show ellipseMapInv A B = fun y : E2 ↦
      (y 0 / A) • (!₂[1, 0] : E2) + (y 1 / B) • (!₂[0, 1] : E2) by
      ext y i; fin_cases i <;> simp]
    fun_prop

/-- Global continuity of `ellipseMap A B`. -/
theorem continuous_ellipseMap (A B : ℝ) : Continuous (ellipseMap A B) := by
  rw [show ellipseMap A B = fun u : E2 ↦
    (A * u 0) • (!₂[1, 0] : E2) + (B * u 1) • (!₂[0, 1] : E2) by ext u i; fin_cases i <;> simp]
  fun_prop

/-- Global continuity of `ellipseMapInv A B`. -/
theorem continuous_ellipseMapInv (A B : ℝ) : Continuous (ellipseMapInv A B) :=
  (ellipseMapInvCLM A B).continuous

/-- Global differentiability of `ellipseMapInv A B`. -/
theorem differentiableAt_ellipseMapInv (A B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (ellipseMapInv A B) x := (ellipseMapInvCLM A B).differentiableAt

/-- Constant Jacobian determinant `(fderiv ℝ (ellipseMapInv A B) x).det = 1 / (A * B)`. -/
theorem det_fderiv_ellipseMapInv {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (ellipseMapInv A B) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det = 1 / (A * B) := by
  change (fderiv ℝ (ellipseMapInvCLM A B) x : E2 →ₗ[ℝ] E2).det = 1 / (A * B)
  rw [(ellipseMapInvCLM A B).hasFDerivAt.fderiv]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, ellipseMapInvCLM,
    LinearMap.coe_mk, AddHom.coe_mk, ellipseMapInv_apply_zero, ellipseMapInv_apply_one,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
  norm_num; field_simp [hA.ne', hB.ne']

end EllipseMapping

/-! ### Section 4: Annular Domain and Radial-Angular Diffeomorphism -/

section AnnulusMapping

/-- Closed circular annulus `{x | a ≤ ‖x‖ ∧ ‖x‖ ≤ A}` of inner radius `a` and outer radius `A`. -/
def annulusDomain (a A : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ A}

/-- Definitional expansion of `annulusDomain`. -/
theorem annulusDomain_def (a A : ℝ) : annulusDomain a A = {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ A} := rfl

/-- Membership criterion for `annulusDomain`. -/
@[simp, grind =] theorem mem_annulusDomain_iff {a A : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annulusDomain a A ↔ a ≤ ‖x‖ ∧ ‖x‖ ≤ A := Iff.rfl

/-- Radial-angular mapping `φ_ann` from the closed unit disk onto the circular annulus. -/
noncomputable def annulusMap (a A : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if u = 0 then !₂[a, 0] else (a / ‖u‖ + (A - a)) • u

/-- Definitional expansion of `annulusMap`. -/
theorem annulusMap_def (a A : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    annulusMap a A u = if u = 0 then !₂[a, 0] else (a / ‖u‖ + (A - a)) • u := rfl

/-- Value of `annulusMap a A` at the origin: `(a, 0)`. -/
@[simp, grind =] theorem annulusMap_zero (a A : ℝ) : annulusMap a A 0 = !₂[a, 0] := by
  simp [annulusMap_def]

/-- Evaluation of `annulusMap a A` away from the origin. -/
theorem annulusMap_of_ne_zero (a A : ℝ) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    annulusMap a A u = (a / ‖u‖ + (A - a)) • u := by simp [annulusMap_def, hu]

/-- Inverse radial-angular mapping `φ_ann⁻¹` on the circular annulus. -/
noncomputable def annulusMapInv (a A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else ((‖x‖ - a) / ((A - a) * ‖x‖)) • x

/-- Definitional expansion of `annulusMapInv`. -/
theorem annulusMapInv_def (a A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    annulusMapInv a A x = if x = 0 then 0 else ((‖x‖ - a) / ((A - a) * ‖x‖)) • x := rfl

/-- Value of `annulusMapInv a A` at the origin. -/
@[simp, grind =] theorem annulusMapInv_zero (a A : ℝ) : annulusMapInv a A 0 = 0 := by
  simp [annulusMapInv_def]

/-- Evaluation of `annulusMapInv a A` away from the origin. -/
theorem annulusMapInv_of_ne_zero (a A : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    annulusMapInv a A x = ((‖x‖ - a) / ((A - a) * ‖x‖)) • x := by simp [annulusMapInv_def, hx]

/-- Polar-coordinate formula for `annulusMap a A` when `0 < r`. -/
theorem annulusMap_polarCoord (a A : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    annulusMap a A !₂[r * Real.cos θ, r * Real.sin θ] =
      !₂[(a + (A - a) * r) * Real.cos θ, (a + (A - a) * r) * Real.sin θ] := by
  set u : E2 := !₂[r * Real.cos θ, r * Real.sin θ]
  have hnorm : ‖u‖ = r := norm_polar_e2 hr.le θ
  rw [annulusMap_of_ne_zero a A (fun h ↦ hr.ne' (by simpa [h] using hnorm.symm)), hnorm]
  ext i; fin_cases i <;> · simp [u]; field_simp [hr.ne']

/-- Radial norm law `‖annulusMap a A u‖ = a + (A - a) * ‖u‖` for `0 ≤ a < A`. -/
theorem norm_annulusMap {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖annulusMap a A u‖ = a + (A - a) * ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [annulusMap_zero, norm_zero, mul_zero, add_zero, norm_innerBase ha]
  · have hAa : 0 < A - a := sub_pos.mpr haA; have hpos : 0 < a / ‖u‖ + (A - a) := by positivity
    rw [annulusMap_of_ne_zero a A hu, norm_smul, Real.norm_of_nonneg hpos.le,
      add_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

/-- Global left-inverse identity `annulusMapInv a A (annulusMap a A u) = u` for `0 ≤ a < A`. -/
theorem annulusMapInv_annulusMap {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    (u : EuclideanSpace ℝ (Fin 2)) : annulusMapInv a A (annulusMap a A u) = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [annulusMap_zero]
    rcases ha.eq_or_lt with ha0 | ha_pos
    · subst ha0
      rw [show (!₂[(0 : ℝ), 0] : E2) = 0 by ext i; fin_cases i <;> simp, annulusMapInv_zero]
    · rw [annulusMapInv_of_ne_zero a A (innerBase_ne_zero ha_pos), norm_innerBase ha_pos.le,
        sub_self, zero_div, zero_smul]
  · have hAa_pos : 0 < A - a := sub_pos.mpr haA
    have hc_pos : 0 < a / ‖u‖ + (A - a) := by positivity
    have hx_ne : annulusMap a A u ≠ 0 := by
      rw [annulusMap_of_ne_zero a A hu]; exact smul_ne_zero hc_pos.ne' hu
    rw [annulusMapInv_of_ne_zero a A hx_ne, norm_annulusMap ha haA u,
      annulusMap_of_ne_zero a A hu, smul_smul]
    have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hx_pos : a + (A - a) * ‖u‖ ≠ 0 := by positivity
    rw [show (a + (A - a) * ‖u‖ - a) / ((A - a) * (a + (A - a) * ‖u‖)) *
        (a / ‖u‖ + (A - a)) = 1 by field_simp [hAa_pos.ne', hu_norm, hx_pos]; ring, one_smul]

/-- Right-inverse identity `annulusMap a A (annulusMapInv a A x) = x` on `a < ‖x‖`. -/
theorem annulusMap_annulusMapInv {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : a < ‖x‖) :
    annulusMap a A (annulusMapInv a A x) = x := by
  have hx_pos : 0 < ‖x‖ := ha.trans_lt hx; have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  have hAa : 0 < A - a := sub_pos.mpr haA
  have hd_pos : 0 < (‖x‖ - a) / ((A - a) * ‖x‖) := div_pos (sub_pos.mpr hx) (mul_pos hAa hx_pos)
  have hu_ne : annulusMapInv a A x ≠ 0 := by
    rw [annulusMapInv_of_ne_zero a A hx_ne]; exact smul_ne_zero hd_pos.ne' hx_ne
  have hu_norm : ‖annulusMapInv a A x‖ = (‖x‖ - a) / (A - a) := by
    rw [annulusMapInv_of_ne_zero a A hx_ne, norm_smul, Real.norm_of_nonneg hd_pos.le]
    field_simp [hAa.ne', hx_pos.ne']
  rw [annulusMap_of_ne_zero a A hu_ne, hu_norm, annulusMapInv_of_ne_zero a A hx_ne, smul_smul]
  rw [show (a / ((‖x‖ - a) / (A - a)) + (A - a)) * ((‖x‖ - a) / ((A - a) * ‖x‖)) = 1 by
    field_simp [hAa.ne', hx_pos.ne', (sub_ne_zero.mpr hx.ne')]; ring, one_smul]

/-- Right-inverse identity at the inner-circle basepoint `(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))`. -/
theorem annulusMap_annulusMapInv_inner {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) :
    annulusMap a A (annulusMapInv a A !₂[a, 0]) = !₂[a, 0] := by
  rcases ha.eq_or_lt with ha0 | ha_pos
  · subst ha0
    have hz : (!₂[(0 : ℝ), 0] : E2) = 0 := by ext i; fin_cases i <;> simp
    rw [hz, annulusMapInv_zero, annulusMap_zero]; exact hz
  · rw [annulusMapInv_of_ne_zero a A (innerBase_ne_zero ha_pos), norm_innerBase ha_pos.le,
      sub_self, zero_div, zero_smul, annulusMap_zero]

/-- `annulusMap a A` maps the closed unit ball into `annulusDomain a A`. -/
theorem mem_annulusDomain_annulusMap {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ closedBall 0 1) :
    annulusMap a A u ∈ annulusDomain a A := by
  rw [mem_annulusDomain_iff, norm_annulusMap ha haA u]
  have hAa : 0 ≤ A - a := sub_nonneg.mpr haA.le
  exact ⟨le_add_of_nonneg_right (mul_nonneg hAa (norm_nonneg u)),
    by linarith [mul_le_of_le_one_right hAa (mem_closedBall_zero_iff.mp hu)]⟩

/-- `annulusMap a A` maps `ball 0 1 \ {0}` bijectively onto `{x | a < ‖x‖ ∧ ‖x‖ < A}`. -/
theorem bijOn_annulusMap_openAnnulus {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) :
    BijOn (annulusMap a A) (ball 0 1 \ {0}) {x | a < ‖x‖ ∧ ‖x‖ < A} := by
  have hAa : 0 < A - a := sub_pos.mpr haA
  refine ⟨fun u hu ↦ ?_, fun u _ v _ h ↦ ?_, fun x hx ↦ ?_⟩
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu.2
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu.1
    rw [mem_ofPred_eq, norm_annulusMap ha haA u]
    exact ⟨lt_add_of_pos_right a (mul_pos hAa hu_pos), by nlinarith⟩
  · simpa [annulusMapInv_annulusMap ha haA] using congrArg (annulusMapInv a A) h
  · obtain ⟨hax, hxA⟩ := hx
    refine ⟨annulusMapInv a A x, ⟨?_, ?_⟩, annulusMap_annulusMapInv ha haA hax⟩
    · have hx_pos : 0 < ‖x‖ := ha.trans_lt hax
      have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
      have hd_pos : 0 < (‖x‖ - a) / ((A - a) * ‖x‖) :=
        div_pos (sub_pos.mpr hax) (mul_pos hAa hx_pos)
      rw [mem_ball_zero_iff, annulusMapInv_of_ne_zero a A hx_ne, norm_smul,
        Real.norm_of_nonneg hd_pos.le,
        show (‖x‖ - a) / ((A - a) * ‖x‖) * ‖x‖ = (‖x‖ - a) / (A - a) by
          field_simp [hAa.ne', hx_pos.ne'], div_lt_one hAa]
      linarith
    · intro h0; have h1 := annulusMap_annulusMapInv ha haA hax
      rw [h0, annulusMap_zero] at h1
      have hnorm : ‖x‖ = a := by rw [← h1, norm_innerBase ha]
      linarith

private lemma annulusMapInv_eventuallyEq {a A : ℝ} (ha : 0 ≤ a) {x : E2} (hx : a < ‖x‖) :
    annulusMapInv a A =ᶠ[𝓝 x] fun y : E2 ↦ ((A - a)⁻¹ - (a / (A - a)) * ‖y‖⁻¹) • y := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  have hy_pos : 0 < ‖y‖ := ha.trans_lt hy
  rw [annulusMapInv_of_ne_zero a A (norm_ne_zero_iff.mp hy_pos.ne')]
  congr 1; field_simp [hy_pos.ne']

private lemma det_fderiv_annulus_aux {a A : ℝ} (haA : a < A) {x : E2} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : E2 ↦ ((A - a)⁻¹ - (a / (A - a)) * ‖y‖⁻¹) • y) x ∧
      (fderiv ℝ (fun y : E2 ↦ ((A - a)⁻¹ - (a / (A - a)) * ‖y‖⁻¹) • y) x :
          E2 →ₗ[ℝ] E2).det = (‖x‖ - a) / (‖x‖ * (A - a) ^ 2) := by
  obtain ⟨hdiff, hdet⟩ := det_radial_smul_fderiv hx
    (fun y : E2 ↦ (A - a)⁻¹ - (a / (A - a)) * ‖y‖⁻¹) _
    ((hasFDerivAt_const (A - a)⁻¹ x).sub ((hasFDerivAt_inv_norm_e2 hx).const_smul (a / (A - a))))
  refine ⟨hdiff, ?_⟩; rw [hdet]
  have hAa : A - a ≠ 0 := sub_ne_zero.mpr haA.ne'; have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsum : (0 - (a / (A - a)) • (-(‖x‖ ^ 3)⁻¹ • innerSL ℝ x)) x +
      ((A - a)⁻¹ - (a / (A - a)) * ‖x‖⁻¹) = (A - a)⁻¹ := by
    simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    field_simp [hAa, hx_norm]; ring
  rw [hsum]; field_simp [hAa, hx_norm]

/-- Open-annulus differentiability of `annulusMapInv a A` for `0 ≤ a < A` and `a < ‖x‖`. -/
theorem differentiableAt_annulusMapInv {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : a < ‖x‖) :
    DifferentiableAt ℝ (annulusMapInv a A) x :=
  (det_fderiv_annulus_aux haA (norm_ne_zero_iff.mp (ha.trans_lt hx).ne')).1.congr_of_eventuallyEq
    (annulusMapInv_eventuallyEq ha hx)

/-- Open-annulus Jacobian determinant `(‖x‖ - a) / (‖x‖ * (A - a) ^ 2)` of `annulusMapInv a A`. -/
theorem det_fderiv_annulusMapInv {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : a < ‖x‖) :
    (fderiv ℝ (annulusMapInv a A) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det =
      (‖x‖ - a) / (‖x‖ * (A - a) ^ 2) := by
  rw [(annulusMapInv_eventuallyEq ha hx).fderiv_eq,
    (det_fderiv_annulus_aux haA (norm_ne_zero_iff.mp (ha.trans_lt hx).ne')).2]

/-- Open-annulus Jacobian determinant expressed in terms of the aspect ratio `h = a / A`. -/
theorem det_fderiv_annulusMapInv_ratio {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : a < ‖x‖) :
    (fderiv ℝ (annulusMapInv a A) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det =
      (‖x‖ - (a / A) * A) / (‖x‖ * A ^ 2 * (1 - a / A) ^ 2) := by
  rw [det_fderiv_annulusMapInv ha haA hx]; field_simp [(ha.trans_lt haA).ne']

end AnnulusMapping

end Papers.arxiv_2504_04442
