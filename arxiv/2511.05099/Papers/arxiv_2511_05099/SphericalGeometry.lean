module
/-
Source paper attribution (adapted work):
- Title: Optimal Quantization on Spherical Surfaces: Continuous and Discrete Models -- A
  Beginner-Friendly Expository Study
- Author: Mrinal Kanti Roychowdhury
- Source: arXiv:2511.05099 (staged TeX dated 2025-12-24), https://arxiv.org/abs/2511.05099
- Copyright: Copyright © 2025 Mrinal Kanti Roychowdhury, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; see Section 5 for the
  disclaimer of warranties: provided without warranties of any kind).
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation modified from the
  source preprint above.
- Non-endorsement: Nothing in this adaptation constitutes or implies endorsement by the original
  author or licensor.
-/

public import PaperLib.Geometry.Euclidean.FocusDirectrixConic
public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.GreatSubsphere

/-!
# Spherical Coordinates, Geodesic Distance, Arc Length, and Slerp

Geometric and analytical foundations of spherical surfaces from Sections 1.1–1.7 and 2.1–2.2 of
Mrinal Kanti Roychowdhury, *Optimal Quantization on Spherical Surfaces: Continuous and Discrete
Models -- A Beginner-Friendly Expository Study* (`arXiv:2511.05099`, staged TeX dated 2025-12-24),
formalized on Euclidean and Hilbert spheres in Lean with standard axioms.

## Main declarations

* **Coordinates (`EuclideanSpace`)**: `sphericalCoordVec`, `sphericalCoord`,
  `geographicalCoordVec`, `geographicalCoord`, `norm_sphericalCoordVec`,
  `norm_sphericalCoordVec_of_nonneg`, `norm_geographicalCoordVec`,
  `norm_geographicalCoordVec_of_nonneg`, `sphericalCoordVec_pi_div_two_sub`,
  `geographicalCoordVec_pi_div_two_sub`, `sphericalCoord_pi_div_two_sub`, and
  `sphericalCoordVec_zero_ne_geographicalCoordVec_zero`.
* **Circles, equator, prime meridian, and spherical triangles**:
  `isGreatSubsphere_one_euclideanFinThree_iff`, `IsSmallCircle`,
  `IsSmallCircle.not_isGreatSubsphere`, `equatorSet`, `smallCircleLat`, `primeMeridianSet`,
  `mem_smallCircleLat_iff_coord_two`, `smallCircleLat_zero_eq_equatorSet`,
  `equatorSet_eq_sphereEquator`, `isGreatSubsphere_equatorSet`,
  `isGreatSubsphere_smallCircleLat_iff`, `isSmallCircle_smallCircleLat`, and
  `toSphere_volume_octant_sphericalTriangle`.
* **Geodesic distance, arc length, and `atan2`**: `sphericalDist_eq_mul_arccos`,
  `sphericalDist_one_eq_arccos`, `cos_sphericalDist_one`, `sphericalDist_one_neg_right`,
  `sphericalDist_one_neg_left`, `sphericalDist_one_add_neg_left`, `sphericalDist_one_le_iff`,
  `sphericalDist_eq_mul_sphericalDist_one_symm`, `inner_geographicalCoordVec`,
  `sphericalDist_geographicalCoord`, `EuclideanGeometry.curveArcLength`,
  `curveArcLength_of_norm_deriv_eq`, `curveArcLength_const`, `norm_deriv_geographicalCoordVec_lon`,
  `curveArcLength_smallCircleLat`, `curveArcLength_equator`, `atan2`, `atan2_mem_Ioc`, `cos_atan2`,
  `sin_atan2`, `existsUnique_angle_Ioc_cos_sin`, and `atan2_geographicalCoordVec`.
* **Slerp and degenerate/antipodal geodesics**: `slerp`, `slerp_zero`, `slerp_one`,
  `norm_slerp_eq`, `hasDerivAt_slerp`, `norm_deriv_slerp_eq`, `angle_slerp_left`,
  `curveArcLength_slerp`, `curveArcLength_slerp_eq_sphericalDist`,
  `slerp_zero_angle_const_curve`, `semicircleSlerp`, `semicircleSlerp_zero`, `semicircleSlerp_one`,
  `norm_semicircleSlerp`, `norm_deriv_semicircleSlerp`, and `curveArcLength_semicircleSlerp`.
* **Intrinsic geodesic sphere metric carriers**: `GeodesicUnitSphere`, `GeodesicUnitSphere.toVec`,
  `dist_geodesicUnitSphere_eq_arccos`, `dist_geodesicUnitSphere_neg_left`,
  `dist_geodesicUnitSphere_add_neg_left`, `dist_geodesicUnitSphere_le_pi`,
  `inner_geodesicUnitSphere_mem_Icc`, `GeodesicUnitSphere.toSphereHomeomorph`, `geoS2`,
  `dist_geoS2`, `GeodesicSphereAt`, `unitSphereScalingEquiv`, `dist_unitSphereScalingEquiv`, and
  `GeodesicSphereAt.toUnitHomeomorph`.

## Source correspondence

* **Sections 1.1–1.2 & 2.2**: `isGreatSubsphere_one_euclideanFinThree_iff`, `IsSmallCircle`,
  `equatorSet`, `smallCircleLat`, `primeMeridianSet`, `smallCircleLat_zero_eq_equatorSet`,
  `equatorSet_eq_sphereEquator`, `isGreatSubsphere_equatorSet`,
  `isGreatSubsphere_smallCircleLat_iff`, `isSmallCircle_smallCircleLat`,
  `toSphere_volume_octant_sphericalTriangle`.
* **Sections 1.3 & 2.1** (`\eqref{Pav1}`, `\eqref{Pav2}`): `sphericalCoordVec`, `sphericalCoord`,
  `geographicalCoordVec`, `geographicalCoord`, `sphericalCoordVec_pi_div_two_sub`,
  `sphericalCoord_pi_div_two_sub`.
* **Sections 1.4 & 2.1**: `sphericalDist_eq_mul_arccos`, `sphericalDist_one_eq_arccos`,
  `cos_sphericalDist_one`, `sphericalDist_one_neg_right`, `sphericalDist_one_add_neg_left`,
  `sphericalDist_one_le_iff`, `sphericalDist_eq_mul_sphericalDist_one_symm`,
  `inner_geographicalCoordVec`, `sphericalDist_geographicalCoord`, `GeodesicUnitSphere`, `geoS2`,
  `dist_geoS2`, `GeodesicSphereAt`, `unitSphereScalingEquiv`.
* **Sections 1.5 & 2.2**: `EuclideanGeometry.curveArcLength`, `norm_deriv_geographicalCoordVec_lon`,
  `curveArcLength_smallCircleLat`, `curveArcLength_equator`.
* **Section 1.6**: `atan2`, `atan2_mem_Ioc`, `cos_atan2`, `sin_atan2`,
  `existsUnique_angle_Ioc_cos_sin`, `atan2_geographicalCoordVec`.
* **Section 1.7** (Proposition 1.7.1 `\label{prop00}`, Remark 1.7.2): `slerp`, `norm_slerp_eq`,
  `hasDerivAt_slerp`, `norm_deriv_slerp_eq`, `curveArcLength_slerp`,
  `curveArcLength_slerp_eq_sphericalDist`, `slerp_zero_angle_const_curve`, `semicircleSlerp`,
  `norm_semicircleSlerp`, `norm_deriv_semicircleSlerp`, `curveArcLength_semicircleSlerp`.

## Formalization Notes

* In Section 2.1 (`Paper1_12.17.2025_.Final.tex`, lines 944–948), the geographical coordinate
  formula `x(φ, θ) = (cos φ cos θ, cos φ sin θ, sin φ)` restates `\eqref{Pav2}` from Section 1.3
  while describing `φ ∈ [0, π]` as colatitude. Per Section 1.3 and the Section 2 coordinate box,
  the two formulas represent the same point when the first argument of `\eqref{Pav2}` is the
  latitude `λ = π / 2 - φ ∈ [-π / 2, π / 2]` (`sphericalCoordVec_pi_div_two_sub`),
  whereas at `φ = 0` (`ρ ≠ 0`) they yield `(0, 0, ρ)` vs `(ρ cos θ, ρ sin θ, 0)`
  (`sphericalCoordVec_zero_ne_geographicalCoordVec_zero`).
-/

public section

namespace Papers.arxiv_2511_05099

open EuclideanSpace Metric InnerProductGeometry Set
open EuclideanGeometry (curveArcLength curveArcLength_def)
open scoped Real InnerProductSpace Matrix

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma eq_of_sq_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

private lemma toLp_fin3_eq_sum_single (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : E3) = a • EuclideanSpace.single 0 1 +
      b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma hasDerivAt_toLp_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : E3))
      (WithLp.toLp 2 ![f₀', f₁', f₂']) t := by
  simp only [toLp_fin3_eq_sum_single]
  exact ((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)

/-! ### 1. Cartesian, Spherical, and Geographical Coordinates -/

/-- Ambient Cartesian vector `(ρ sin φ cos θ, ρ sin φ sin θ, ρ cos φ)` in
`EuclideanSpace ℝ (Fin 3)` for radial distance `ρ`, azimuthal longitude `θ`, and colatitude `φ`. -/
noncomputable def sphericalCoordVec (ρ θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ρ * Real.sin φ * Real.cos θ, ρ * Real.sin φ * Real.sin θ, ρ * Real.cos φ]

theorem sphericalCoordVec_def (ρ θ φ : ℝ) : sphericalCoordVec ρ θ φ =
    WithLp.toLp 2 ![ρ * Real.sin φ * Real.cos θ, ρ * Real.sin φ * Real.sin θ, ρ * Real.cos φ] :=
  (rfl)
@[simp, grind =] theorem sphericalCoordVec_apply_zero (ρ θ φ : ℝ) :
    sphericalCoordVec ρ θ φ 0 = ρ * Real.sin φ * Real.cos θ := (rfl)
@[simp, grind =] theorem sphericalCoordVec_apply_one (ρ θ φ : ℝ) :
    sphericalCoordVec ρ θ φ 1 = ρ * Real.sin φ * Real.sin θ := (rfl)
@[simp, grind =] theorem sphericalCoordVec_apply_two (ρ θ φ : ℝ) :
    sphericalCoordVec ρ θ φ 2 = ρ * Real.cos φ := (rfl)

/-- The Euclidean norm of `sphericalCoordVec ρ θ φ` equals `|ρ|`. -/
@[simp, grind =] theorem norm_sphericalCoordVec (ρ θ φ : ℝ) :
    ‖sphericalCoordVec ρ θ φ‖ = |ρ| := by
  refine eq_of_sq_eq_of_nonneg (norm_nonneg _) (abs_nonneg ρ) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
  simp only [Real.norm_eq_abs, sq_abs, sphericalCoordVec_apply_zero, sphericalCoordVec_apply_one,
    sphericalCoordVec_apply_two]
  linear_combination
    ρ ^ 2 * Real.sin φ ^ 2 * Real.sin_sq_add_cos_sq θ + ρ ^ 2 * Real.sin_sq_add_cos_sq φ

/-- For `0 ≤ ρ`, `‖sphericalCoordVec ρ θ φ‖ = ρ`. -/
theorem norm_sphericalCoordVec_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (θ φ : ℝ) :
    ‖sphericalCoordVec ρ θ φ‖ = ρ := by rw [norm_sphericalCoordVec, abs_of_nonneg hρ]

/-- Sphere-valued spherical coordinate map into `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ`. -/
noncomputable def sphericalCoord {ρ : ℝ} (hρ : 0 ≤ ρ) (θ φ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ :=
  ⟨sphericalCoordVec ρ θ φ, mem_sphere_zero_iff_norm.2 (norm_sphericalCoordVec_of_nonneg hρ θ φ)⟩

theorem sphericalCoord_def {ρ : ℝ} (hρ : 0 ≤ ρ) (θ φ : ℝ) : sphericalCoord hρ θ φ =
    ⟨sphericalCoordVec ρ θ φ,
      mem_sphere_zero_iff_norm.2 (norm_sphericalCoordVec_of_nonneg hρ θ φ)⟩ := (rfl)
@[simp, grind =] theorem coe_sphericalCoord {ρ : ℝ} (hρ : 0 ≤ ρ) (θ φ : ℝ) :
    (sphericalCoord hρ θ φ : EuclideanSpace ℝ (Fin 3)) = sphericalCoordVec ρ θ φ := (rfl)

/-- Ambient Cartesian vector `(ρ cos φ cos θ, ρ cos φ sin θ, ρ sin φ)` in
`EuclideanSpace ℝ (Fin 3)` for radial distance `ρ`, latitude `φ`, and longitude `θ`. -/
noncomputable def geographicalCoordVec (ρ φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ρ * Real.cos φ * Real.cos θ, ρ * Real.cos φ * Real.sin θ, ρ * Real.sin φ]

theorem geographicalCoordVec_def (ρ φ θ : ℝ) : geographicalCoordVec ρ φ θ =
    WithLp.toLp 2 ![ρ * Real.cos φ * Real.cos θ, ρ * Real.cos φ * Real.sin θ, ρ * Real.sin φ] :=
  (rfl)
@[simp, grind =] theorem geographicalCoordVec_apply_zero (ρ φ θ : ℝ) :
    geographicalCoordVec ρ φ θ 0 = ρ * Real.cos φ * Real.cos θ := (rfl)
@[simp, grind =] theorem geographicalCoordVec_apply_one (ρ φ θ : ℝ) :
    geographicalCoordVec ρ φ θ 1 = ρ * Real.cos φ * Real.sin θ := (rfl)
@[simp, grind =] theorem geographicalCoordVec_apply_two (ρ φ θ : ℝ) :
    geographicalCoordVec ρ φ θ 2 = ρ * Real.sin φ := (rfl)

/-- Colatitude-to-latitude conversion between `sphericalCoordVec` and `geographicalCoordVec`. -/
theorem sphericalCoordVec_pi_div_two_sub (ρ θ φ : ℝ) :
    sphericalCoordVec ρ θ (π / 2 - φ) = geographicalCoordVec ρ φ θ := by
  ext i; fin_cases i <;> simp [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

/-- Latitude-to-colatitude conversion between `geographicalCoordVec` and `sphericalCoordVec`. -/
theorem geographicalCoordVec_pi_div_two_sub (ρ φ θ : ℝ) :
    geographicalCoordVec ρ (π / 2 - φ) θ = sphericalCoordVec ρ θ φ := by
  rw [← sphericalCoordVec_pi_div_two_sub, sub_sub_cancel]

/-- Evaluating `sphericalCoordVec ρ θ 0` `(0, 0, ρ)` and `geographicalCoordVec ρ 0 θ`
`(ρ cos θ, ρ sin θ, 0)` yields distinct vectors whenever `ρ ≠ 0`. -/
theorem sphericalCoordVec_zero_ne_geographicalCoordVec_zero {ρ : ℝ} (hρ : ρ ≠ 0) (θ : ℝ) :
    sphericalCoordVec ρ θ 0 ≠ geographicalCoordVec ρ 0 θ := fun h ↦ by
  have h2 := congrArg (fun v : E3 ↦ v 2) h; simp [hρ] at h2

/-- The Euclidean norm of `geographicalCoordVec ρ φ θ` equals `|ρ|`. -/
@[simp, grind =] theorem norm_geographicalCoordVec (ρ φ θ : ℝ) :
    ‖geographicalCoordVec ρ φ θ‖ = |ρ| := by
  rw [← sphericalCoordVec_pi_div_two_sub, norm_sphericalCoordVec]

/-- For `0 ≤ ρ`, `‖geographicalCoordVec ρ φ θ‖ = ρ`. -/
theorem norm_geographicalCoordVec_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (φ θ : ℝ) :
    ‖geographicalCoordVec ρ φ θ‖ = ρ := by rw [norm_geographicalCoordVec, abs_of_nonneg hρ]

/-- Sphere-valued geographical coordinate map into `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ`. -/
noncomputable def geographicalCoord {ρ : ℝ} (hρ : 0 ≤ ρ) (φ θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ :=
  ⟨geographicalCoordVec ρ φ θ,
    mem_sphere_zero_iff_norm.2 (norm_geographicalCoordVec_of_nonneg hρ φ θ)⟩

theorem geographicalCoord_def {ρ : ℝ} (hρ : 0 ≤ ρ) (φ θ : ℝ) : geographicalCoord hρ φ θ =
    ⟨geographicalCoordVec ρ φ θ,
      mem_sphere_zero_iff_norm.2 (norm_geographicalCoordVec_of_nonneg hρ φ θ)⟩ := (rfl)
@[simp, grind =] theorem coe_geographicalCoord {ρ : ℝ} (hρ : 0 ≤ ρ) (φ θ : ℝ) :
    (geographicalCoord hρ φ θ : EuclideanSpace ℝ (Fin 3)) = geographicalCoordVec ρ φ θ := (rfl)

/-- Sphere-valued colatitude-to-latitude conversion on `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ`. -/
theorem sphericalCoord_pi_div_two_sub {ρ : ℝ} (hρ : 0 ≤ ρ) (θ φ : ℝ) :
    sphericalCoord hρ θ (π / 2 - φ) = geographicalCoord hρ φ θ :=
  Subtype.ext (sphericalCoordVec_pi_div_two_sub ρ θ φ)

/-! ### 2. Great Circles, Small Circles, Equator, Prime Meridian, and Spherical Triangles -/

/-- On `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ`, `IsGreatSubsphere ρ 1 C` holds iff `C` is a
central planar section `{x | ⟪u, x⟫_ℝ = 0}` with `‖u‖ = 1`. -/
theorem isGreatSubsphere_one_euclideanFinThree_iff {ρ : ℝ}
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ)} :
    IsGreatSubsphere ρ 1 C ↔
      ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
        C = {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ |
          ⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0} := by
  rw [isGreatSubsphere_iff]
  constructor
  · rintro ⟨W, hW, rfl⟩
    have horth : Module.finrank ℝ Wᗮ = 1 := by
      have hsum := W.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at hsum; omega
    let b := stdOrthonormalBasis ℝ Wᗮ
    let i₀ : Fin (Module.finrank ℝ Wᗮ) := ⟨0, by omega⟩
    let u : E3 := (b i₀ : E3)
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 i₀
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    have hspan : Wᗮ = ℝ ∙ u := (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem u Wᗮ).mpr (b i₀).2)
      (by rw [horth, finrank_span_singleton hu_ne])).symm
    have hW_eq : W = (ℝ ∙ u)ᗮ := by rw [← hspan, Submodule.orthogonal_orthogonal]
    refine ⟨u, hu_norm, ?_⟩
    ext x; simp only [mem_ofPred_eq, hW_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]
  · rintro ⟨u, hu, rfl⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    refine ⟨(ℝ ∙ u)ᗮ, ?_, ?_⟩
    · have hsum := (ℝ ∙ u).finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hu_ne] at hsum; omega
    · ext x; simp only [mem_ofPred_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- A subset `C` of `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ` is a *small circle* if it is an
off-center planar section `{x | ⟪u, x⟫_ℝ = c}` with `‖u‖ = 1` and `0 < |c| < ρ`. -/
def IsSmallCircle (ρ : ℝ) (C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ)) : Prop :=
  ∃ (u : EuclideanSpace ℝ (Fin 3)) (c : ℝ), ‖u‖ = 1 ∧ 0 < |c| ∧ |c| < ρ ∧
    C = {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ | ⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c}

theorem isSmallCircle_def (ρ : ℝ) (C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ)) :
    IsSmallCircle ρ C ↔ ∃ (u : EuclideanSpace ℝ (Fin 3)) (c : ℝ), ‖u‖ = 1 ∧ 0 < |c| ∧ |c| < ρ ∧
      C = {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ |
        ⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c} := Iff.rfl
@[simp, grind =] theorem isSmallCircle_iff {ρ : ℝ}
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ)} :
    IsSmallCircle ρ C ↔ ∃ (u : EuclideanSpace ℝ (Fin 3)) (c : ℝ), ‖u‖ = 1 ∧ 0 < |c| ∧ |c| < ρ ∧
      C = {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ |
        ⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c} := Iff.rfl

private lemma isSmallCircle_nonempty {ρ : ℝ}
    {C : Set (sphere (0 : E3) ρ)} (hC : IsSmallCircle ρ C) : C.Nonempty := by
  rcases hC with ⟨u, c, hu, hc_pos, hc_lt, rfl⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have horth_pos : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    have hsum := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hu_ne] at hsum; omega
  let b := stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ
  let v : E3 := (b ⟨0, horth_pos⟩ : E3)
  have hv_norm : ‖v‖ = 1 := b.orthonormal.1 ⟨0, horth_pos⟩
  have huv : inner ℝ u v = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b ⟨0, horth_pos⟩).2
  have hρ_pos : 0 < ρ := lt_trans hc_pos hc_lt
  have hcr : |c / ρ| ≤ 1 := by rw [abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]; exact hc_lt.le
  let θ := Real.arccos (c / ρ)
  let pvec : E3 := ρ • (Real.cos θ • u + Real.sin θ • v)
  have hp_norm : ‖pvec‖ = ρ := by
    rw [ norm_smul, Real.norm_of_nonneg hρ_pos.le,
      norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one hu hv_norm huv, mul_one]
  refine ⟨⟨pvec, mem_sphere_zero_iff_norm.2 hp_norm⟩, ?_⟩
  simp only [mem_ofPred_eq, pvec, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    hu, huv, θ, Real.cos_arccos (abs_le.mp hcr).1 (abs_le.mp hcr).2, one_pow, mul_one, mul_zero,
    add_zero, mul_div_cancel₀ _ hρ_pos.ne']

/-- No small circle on `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ` is a great circle. -/
theorem IsSmallCircle.not_isGreatSubsphere {ρ : ℝ}
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ)} (hC : IsSmallCircle ρ C) :
    ¬ IsGreatSubsphere ρ 1 C := by
  obtain ⟨x, hx⟩ := isSmallCircle_nonempty hC
  rcases hC with ⟨u, c, _, hc_pos, _, rfl⟩
  intro hG; rcases isGreatSubsphere_iff.mp hG with ⟨W, _, hCW⟩
  have hxW : (x : E3) ∈ W := show x ∈ {p : sphere (0 : E3) ρ | (p : E3) ∈ W} from hCW ▸ hx
  have hneg_mem : (-x : sphere (0 : E3) ρ) ∈ {y : sphere (0 : E3) ρ | ⟪u, (y : E3)⟫_ℝ = c} := by
    rw [hCW]; exact W.neg_mem hxW
  have hc_eq : ⟪u, (x : E3)⟫_ℝ = c := hx
  have hneg_eq : ⟪u, ((-x : sphere (0 : E3) ρ) : E3)⟫_ℝ = c := hneg_mem
  rw [coe_neg_sphere, inner_neg_right, hc_eq] at hneg_eq
  simp [show c = 0 by linarith] at hc_pos

/-- The equator `{x | x 2 = 0}` on `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ`. -/
def equatorSet (ρ : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ) :=
  {x | (x : EuclideanSpace ℝ (Fin 3)) 2 = 0}

theorem equatorSet_def (ρ : ℝ) : equatorSet ρ =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ | (x : EuclideanSpace ℝ (Fin 3)) 2 = 0} := (rfl)
@[simp, grind =] theorem mem_equatorSet_iff {ρ : ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ} :
    x ∈ equatorSet ρ ↔ (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := Iff.rfl

/-- Parameterized latitude circle `C_λ` on `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ` at latitude
`lam`, traced by `geographicalCoordVec ρ lam θ` for `θ ∈ [0, 2π)`. -/
def smallCircleLat (ρ lam : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ) :=
  {x | ∃ θ ∈ Ico 0 (2 * π), (x : EuclideanSpace ℝ (Fin 3)) = geographicalCoordVec ρ lam θ}

theorem smallCircleLat_def (ρ lam : ℝ) : smallCircleLat ρ lam =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ |
      ∃ θ ∈ Ico 0 (2 * π), (x : EuclideanSpace ℝ (Fin 3)) = geographicalCoordVec ρ lam θ} := (rfl)
@[simp, grind =] theorem mem_smallCircleLat_iff {ρ lam : ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ} :
    x ∈ smallCircleLat ρ lam ↔
      ∃ θ ∈ Ico 0 (2 * π), (x : EuclideanSpace ℝ (Fin 3)) = geographicalCoordVec ρ lam θ := Iff.rfl

/-- The Prime Meridian semicircular arc on `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ`,
parameterized at longitude `θ = 0` over latitudes `φ ∈ [-π / 2, π / 2]`. -/
def primeMeridianSet (ρ : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ) :=
  {x | ∃ φ ∈ Icc (-π / 2) (π / 2), (x : EuclideanSpace ℝ (Fin 3)) = geographicalCoordVec ρ φ 0}

theorem primeMeridianSet_def (ρ : ℝ) : primeMeridianSet ρ =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ |
      ∃ φ ∈ Icc (-π / 2) (π / 2), (x : EuclideanSpace ℝ (Fin 3)) = geographicalCoordVec ρ φ 0} :=
  (rfl)
@[simp, grind =] theorem mem_primeMeridianSet_iff {ρ : ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ} :
    x ∈ primeMeridianSet ρ ↔
      ∃ φ ∈ Icc (-π / 2) (π / 2), (x : EuclideanSpace ℝ (Fin 3)) = geographicalCoordVec ρ φ 0 :=
  Iff.rfl

/-- For `0 < ρ` and `lam ∈ (-π / 2, π / 2)`, `x ∈ smallCircleLat ρ lam ↔ x 2 = ρ * sin lam`. -/
theorem mem_smallCircleLat_iff_coord_two {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ} :
    x ∈ smallCircleLat ρ lam ↔ (x : EuclideanSpace ℝ (Fin 3)) 2 = ρ * Real.sin lam := by
  constructor
  · rintro ⟨θ, _, hx⟩; rw [hx, geographicalCoordVec_apply_two]
  · intro hx2
    have hcos_pos : 0 < Real.cos lam := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩
    let r := ρ * Real.cos lam
    have hr_pos : 0 < r := mul_pos hρ hcos_pos
    let x₀ := (x : E3) 0; let x₁ := (x : E3) 1
    have hxy_sq : x₀ ^ 2 + x₁ ^ 2 = r ^ 2 := by
      have hnorm := EuclideanSpace.norm_sq_eq (x : E3)
      rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_three] at hnorm
      simp only [Real.norm_eq_abs, sq_abs, hx2] at hnorm
      dsimp only [x₀, x₁, r]; nlinarith [Real.sin_sq_add_cos_sq lam]
    let z : ℂ := ⟨x₀ / r, x₁ / r⟩
    have hz_norm : ‖z‖ = 1 := eq_of_sq_eq_of_nonneg (norm_nonneg z) zero_le_one <| by
      rw [Complex.sq_norm, Complex.normSq_mk]; dsimp only; field_simp; linear_combination hxy_sq
    have hcos_arg : r * Real.cos z.arg = x₀ := by
      have h : Real.cos z.arg = x₀ / r := by simpa [hz_norm] using Complex.norm_mul_cos_arg z
      rw [h, mul_div_cancel₀ _ hr_pos.ne']
    have hsin_arg : r * Real.sin z.arg = x₁ := by
      have h : Real.sin z.arg = x₁ / r := by simpa [hz_norm] using Complex.norm_mul_sin_arg z
      rw [h, mul_div_cancel₀ _ hr_pos.ne']
    have harg_Ioc := Complex.arg_mem_Ioc z
    by_cases harg_nonneg : 0 ≤ z.arg
    · refine ⟨z.arg, ⟨harg_nonneg, by linarith [harg_Ioc.2, Real.pi_pos]⟩, ?_⟩
      ext i; fin_cases i <;> [exact hcos_arg.symm; exact hsin_arg.symm; exact hx2]
    · refine ⟨z.arg + 2 * π, ⟨by linarith [harg_Ioc.1, Real.pi_pos], by linarith⟩, ?_⟩
      ext i; fin_cases i
      · change x₀ = r * Real.cos (z.arg + 2 * π); rw [Real.cos_add_two_pi]; exact hcos_arg.symm
      · change x₁ = r * Real.sin (z.arg + 2 * π); rw [Real.sin_add_two_pi]; exact hsin_arg.symm
      · exact hx2

/-- At latitude `0`, `smallCircleLat ρ 0` coincides with `equatorSet ρ` for `0 ≤ ρ`. -/
theorem smallCircleLat_zero_eq_equatorSet {ρ : ℝ} (hρ : 0 ≤ ρ) :
    smallCircleLat ρ 0 = equatorSet ρ := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · ext x
    have hx0 : (x : E3) = 0 := norm_eq_zero.mp (mem_sphere_zero_iff_norm.1 x.2)
    simp only [mem_smallCircleLat_iff, mem_equatorSet_iff, hx0, PiLp.zero_apply, iff_true]
    refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩; ext i; fin_cases i <;> simp
  · ext x
    rw [mem_smallCircleLat_iff_coord_two hρ_pos ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩, Real.sin_zero, mul_zero, mem_equatorSet_iff]

/-- At unit radius `ρ = 1`, `equatorSet 1 = TauCeti.sphereEquator (single 2 1)`. -/
theorem equatorSet_eq_sphereEquator :
    equatorSet 1 = TauCeti.sphereEquator (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  ext x; rw [mem_equatorSet_iff, TauCeti.mem_sphereEquator, EuclideanSpace.inner_single_right]; simp

/-- The equator `equatorSet ρ` is a great `1`-subsphere (`Metric.IsGreatSubsphere ρ 1`). -/
theorem isGreatSubsphere_equatorSet (ρ : ℝ) : IsGreatSubsphere ρ 1 (equatorSet ρ) := by
  rw [isGreatSubsphere_one_euclideanFinThree_iff]
  refine ⟨EuclideanSpace.single 2 1, by simp, ?_⟩
  ext x; rw [mem_equatorSet_iff, mem_ofPred_eq, EuclideanSpace.inner_single_left]; simp

/-- For `0 < ρ` and `lam ∈ (-π / 2, π / 2)`, `smallCircleLat ρ lam` is a great circle iff
`lam = 0`. -/
theorem isGreatSubsphere_smallCircleLat_iff {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    IsGreatSubsphere ρ 1 (smallCircleLat ρ lam) ↔ lam = 0 := by
  refine ⟨fun hG ↦ ?_, fun h0 ↦ ?_⟩
  · rcases isGreatSubsphere_iff.mp hG with ⟨W, _, hSW⟩
    let p : sphere (0 : E3) ρ := geographicalCoord hρ.le lam 0
    have hp_mem : p ∈ smallCircleLat ρ lam := ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩
    have hpW : (p : E3) ∈ W := show p ∈ {q : sphere (0 : E3) ρ | (q : E3) ∈ W} from hSW ▸ hp_mem
    have hneg_mem : (-p : sphere (0 : E3) ρ) ∈ smallCircleLat ρ lam := by
      rw [hSW]; exact W.neg_mem hpW
    have hp2 := (mem_smallCircleLat_iff_coord_two hρ hlam).mp hp_mem
    have hneg2 := (mem_smallCircleLat_iff_coord_two hρ hlam).mp hneg_mem
    rw [coe_neg_sphere, PiLp.neg_apply, hp2] at hneg2
    have hmul0 : ρ * Real.sin lam = 0 := by linarith
    have hsin0 : Real.sin lam = 0 := (mul_eq_zero.mp hmul0).resolve_left hρ.ne'
    exact (Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [hlam.1, Real.pi_pos]) (by linarith [hlam.2, Real.pi_pos])).mp hsin0
  · subst h0; rw [smallCircleLat_zero_eq_equatorSet hρ.le]; exact isGreatSubsphere_equatorSet ρ

/-- For `0 < ρ`, `lam ∈ (-π / 2, π / 2)`, and `lam ≠ 0`, `smallCircleLat ρ lam` is a genuine small
circle (`Metric.IsSmallCircle ρ`). -/
theorem isSmallCircle_smallCircleLat {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) (hlam0 : lam ≠ 0) :
    IsSmallCircle ρ (smallCircleLat ρ lam) := by
  rw [isSmallCircle_iff]
  refine ⟨EuclideanSpace.single 2 1, ρ * Real.sin lam, by simp, ?_, ?_, ?_⟩
  · have hsin_ne : Real.sin lam ≠ 0 := fun hs0 ↦ hlam0 <|
      (Real.sin_eq_zero_iff_of_lt_of_lt
        (by linarith [hlam.1, Real.pi_pos]) (by linarith [hlam.2, Real.pi_pos])).mp hs0
    exact abs_pos.mpr (mul_ne_zero hρ.ne' hsin_ne)
  · rw [abs_mul, abs_of_pos hρ]
    have hcos_pos : 0 < Real.cos lam := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩
    have hsin_lt : |Real.sin lam| < 1 := by
      have hsq : |Real.sin lam| ^ 2 < 1 ^ 2 := by
        rw [sq_abs]; nlinarith [Real.sin_sq_add_cos_sq lam, sq_pos_of_pos hcos_pos]
      nlinarith [abs_nonneg (Real.sin lam)]
    nlinarith
  · ext x; rw [mem_smallCircleLat_iff_coord_two hρ hlam, mem_ofPred_eq,
      EuclideanSpace.inner_single_left]; simp

private lemma sphericalAngle_single_fin3 {a b c : sphere (0 : E3) 1}
    {i j k : Fin 3} (hij : j ≠ i) (hjk : j ≠ k) (hik : i ≠ k)
    (ha : (a : E3) = EuclideanSpace.single i 1) (hb : (b : E3) = EuclideanSpace.single j 1)
    (hc : (c : E3) = EuclideanSpace.single k 1) :
    InnerProductGeometry.sphericalAngle a b c = π / 2 := by
  rw [InnerProductGeometry.sphericalAngle_def, ha, hb, hc]
  simp [EuclideanSpace.inner_single_left, hij, hjk, hik, InnerProductGeometry.angle,
    Real.arccos_zero]

/-- First-octant spherical triangle witness on `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:
the spherical triangle `InnerProductGeometry.sphericalTriangle` with geographical vertices
`(0, 0)`, `(0, π / 2)`, and `(π / 2, 0)` is nonempty and has surface area `π / 2`. -/
theorem toSphere_volume_octant_sphericalTriangle :
    let a := geographicalCoord zero_le_one 0 0
    let b := geographicalCoord zero_le_one 0 (π / 2)
    let c := geographicalCoord zero_le_one (π / 2) 0
    (InnerProductGeometry.sphericalTriangle a b c).Nonempty ∧
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (InnerProductGeometry.sphericalTriangle a b c) = ENNReal.ofReal (π / 2) := by
  intro a b c
  have ha : (a : E3) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [a, EuclideanSpace.single]
  have hb : (b : E3) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.single]
  have hc : (c : E3) = EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [c, EuclideanSpace.single]
  have horth : Orthonormal ℝ ![a.1, b.1, c.1] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, EuclideanSpace.inner_single_left]
  have hli : LinearIndependent ℝ ![a.1, b.1, c.1] := horth.linearIndependent
  refine ⟨InnerProductGeometry.sphericalTriangle_nonempty hli, ?_⟩
  rw [InnerProductGeometry.toSphere_volume_sphericalTriangle hli,
    InnerProductGeometry.sphericalTriangleExcess_apply,
    sphericalAngle_single_fin3 (by decide) (by decide) (by decide) ha hb hc,
    sphericalAngle_single_fin3 (by decide) (by decide) (by decide) hb hc ha,
    sphericalAngle_single_fin3 (by decide) (by decide) (by decide) hc ha hb]
  congr 1; ring

/-! ### 3. Geodesic Distance via Inner Product, Geographical Coordinates, and Radial Scaling -/

section InnerProductSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On `sphere (0 : E) ρ` (`0 < ρ`), `sphericalDist ρ p q = ρ * arccos (⟪p, q⟫_ℝ / ρ²)`. -/
theorem sphericalDist_eq_mul_arccos {ρ : ℝ} (hρ : 0 < ρ) (p q : sphere (0 : E) ρ) :
    sphericalDist ρ p q = ρ * Real.arccos (⟪(p : E), (q : E)⟫_ℝ / ρ ^ 2) := by
  have hdiv := (div_eq_iff hρ.ne').mp (sphericalDist_div_eq_angle hρ p q)
  rw [hdiv, mul_comm, InnerProductGeometry.angle, mem_sphere_zero_iff_norm.1 p.2,
    mem_sphere_zero_iff_norm.1 q.2, ← sq]

/-- On the unit sphere `sphere (0 : E) 1`, `sphericalDist 1 p q = Real.arccos ⟪p, q⟫_ℝ`. -/
theorem sphericalDist_one_eq_arccos (p q : sphere (0 : E) 1) :
    sphericalDist 1 p q = Real.arccos ⟪(p : E), (q : E)⟫_ℝ := by
  simpa using sphericalDist_eq_mul_arccos one_pos p q

/-- On the unit sphere `sphere (0 : E) 1`, `cos (sphericalDist 1 p q) = ⟪p, q⟫_ℝ`. -/
@[grind =] theorem cos_sphericalDist_one (p q : sphere (0 : E) 1) :
    Real.cos (sphericalDist 1 p q) = ⟪(p : E), (q : E)⟫_ℝ := by
  rw [sphericalDist_one, InnerProductGeometry.cos_angle, mem_sphere_zero_iff_norm.1 p.2,
    mem_sphere_zero_iff_norm.1 q.2, mul_one, div_one]

/-- Antipodal distance on the unit sphere: `sphericalDist 1 p (-q) = π - sphericalDist 1 p q`. -/
theorem sphericalDist_one_neg_right (p q : sphere (0 : E) 1) :
    sphericalDist 1 p (-q) = π - sphericalDist 1 p q := by
  rw [sphericalDist_one, sphericalDist_one, coe_neg_sphere, InnerProductGeometry.angle_neg_right]

/-- Antipodal distance on the unit sphere: `sphericalDist 1 (-p) q = π - sphericalDist 1 p q`. -/
theorem sphericalDist_one_neg_left (p q : sphere (0 : E) 1) :
    sphericalDist 1 (-p) q = π - sphericalDist 1 p q := by
  rw [sphericalDist_one, sphericalDist_one, coe_neg_sphere, InnerProductGeometry.angle_neg_left]

/-- Geodesic distances from opposite unit-sphere points `p` and `-p` to `a` sum to `π`. -/
theorem sphericalDist_one_add_neg_left (p a : sphere (0 : E) 1) :
    sphericalDist 1 p a + sphericalDist 1 (-p) a = π := by
  rw [sphericalDist_one_neg_left]; ring

/-- Order-reversing characterization of unit-sphere geodesic distance via inner products:
`sphericalDist 1 p q ≤ sphericalDist 1 u v ↔ ⟪u, v⟫_ℝ ≤ ⟪p, q⟫_ℝ`. -/
theorem sphericalDist_one_le_iff (p q u v : sphere (0 : E) 1) :
    sphericalDist 1 p q ≤ sphericalDist 1 u v ↔ ⟪(u : E), (v : E)⟫_ℝ ≤ ⟪(p : E), (q : E)⟫_ℝ := by
  have hpq : sphericalDist 1 p q ∈ Icc 0 π :=
    ⟨sphericalDist_nonneg zero_le_one p q, by simpa using sphericalDist_le_mul_pi zero_le_one p q⟩
  have huv : sphericalDist 1 u v ∈ Icc 0 π :=
    ⟨sphericalDist_nonneg zero_le_one u v, by simpa using sphericalDist_le_mul_pi zero_le_one u v⟩
  rw [← cos_sphericalDist_one u v, ← cos_sphericalDist_one p q]
  exact (Real.strictAntiOn_cos.le_iff_ge huv hpq).symm

/-- Radial normalization identity `d_{G,ρ}(x, y) = ρ * d_{G,1}(x / ρ, y / ρ)`. -/
theorem sphericalDist_eq_mul_sphericalDist_one_symm {ρ : ℝ} (hρ : 0 < ρ) (x y : sphere (0 : E) ρ) :
    sphericalDist ρ x y = ρ * sphericalDist 1 ((Homeomorph.unitSphereRadial E hρ).symm x)
      ((Homeomorph.unitSphereRadial E hρ).symm y) := by
  simpa using sphericalDist_unitSphereRadial hρ
    ((Homeomorph.unitSphereRadial E hρ).symm x) ((Homeomorph.unitSphereRadial E hρ).symm y)

end InnerProductSphere

/-- Euclidean inner product of two geographical coordinate vectors of radius `ρ`:
`⟪x(φ₁, θ₁), x(φ₂, θ₂)⟫_ℝ = ρ² (sin φ₁ sin φ₂ + cos φ₁ cos φ₂ cos (θ₁ - θ₂))`. -/
theorem inner_geographicalCoordVec (ρ φ₁ θ₁ φ₂ θ₂ : ℝ) :
    ⟪geographicalCoordVec ρ φ₁ θ₁, geographicalCoordVec ρ φ₂ θ₂⟫_ℝ =
      ρ ^ 2 * (Real.sin φ₁ * Real.sin φ₂ + Real.cos φ₁ * Real.cos φ₂ * Real.cos (θ₁ - θ₂)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, Real.cos_sub]
  simp only [RCLike.inner_apply, conj_trivial, geographicalCoordVec_apply_zero,
    geographicalCoordVec_apply_one, geographicalCoordVec_apply_two]; ring

/-- Geodesic distance between two points on `sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ` (`0 < ρ`)
in geographical coordinates `(φ₁, θ₁)` and `(φ₂, θ₂)`. -/
theorem sphericalDist_geographicalCoord {ρ : ℝ} (hρ : 0 < ρ) (φ₁ θ₁ φ₂ θ₂ : ℝ) :
    sphericalDist ρ (geographicalCoord hρ.le φ₁ θ₁) (geographicalCoord hρ.le φ₂ θ₂) =
      ρ * Real.arccos
        (Real.sin φ₁ * Real.sin φ₂ + Real.cos φ₁ * Real.cos φ₂ * Real.cos (θ₁ - θ₂)) := by
  rw [sphericalDist_eq_mul_arccos hρ, coe_geographicalCoord, coe_geographicalCoord,
    inner_geographicalCoordVec, mul_div_cancel_left₀ _ (pow_ne_zero 2 hρ.ne')]

/-! ### 4. Arc Length on a Spherical Surface -/

section CurveArcLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `γ` has constant speed `‖deriv γ t‖ = c` for all `t`, its arc length on `[a, b]` is
`(b - a) * c`. -/
theorem curveArcLength_of_norm_deriv_eq {γ : ℝ → E} {c : ℝ} (h : ∀ t, ‖deriv γ t‖ = c)
    (a b : ℝ) : curveArcLength γ a b = (b - a) * c := by simp [curveArcLength_def, h]

/-- A constant curve `fun _ ↦ v` has zero arc length over any interval `[a, b]`. -/
@[simp] theorem curveArcLength_const (v : E) (a b : ℝ) :
    curveArcLength (fun _ : ℝ ↦ v) a b = 0 := by simp [curveArcLength_def]

end CurveArcLength

/-- Derivative with respect to longitude `θ` of `θ ↦ geographicalCoordVec ρ lam θ`. -/
theorem hasDerivAt_geographicalCoordVec_lon (ρ lam θ : ℝ) :
    HasDerivAt (fun t ↦ geographicalCoordVec ρ lam t)
      (WithLp.toLp 2 ![-(ρ * Real.cos lam * Real.sin θ), ρ * Real.cos lam * Real.cos θ, 0]) θ := by
  have h₀ : HasDerivAt (fun t ↦ ρ * Real.cos lam * Real.cos t)
      (-(ρ * Real.cos lam * Real.sin θ)) θ := by
    simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul (ρ * Real.cos lam)
  have h₁ : HasDerivAt (fun t ↦ ρ * Real.cos lam * Real.sin t)
      (ρ * Real.cos lam * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (ρ * Real.cos lam)
  exact hasDerivAt_toLp_fin3 h₀ h₁ (hasDerivAt_const θ _)

/-- For `0 ≤ ρ` and latitude `lam ∈ [-π / 2, π / 2]`, `θ ↦ geographicalCoordVec ρ lam θ` has
constant speed `ρ * cos lam`. -/
theorem norm_deriv_geographicalCoordVec_lon {ρ lam : ℝ} (hρ : 0 ≤ ρ)
    (hlam : lam ∈ Icc (-π / 2) (π / 2)) (θ : ℝ) :
    ‖deriv (fun t ↦ geographicalCoordVec ρ lam t) θ‖ = ρ * Real.cos lam := by
  rw [(hasDerivAt_geographicalCoordVec_lon ρ lam θ).deriv]
  have hcos : 0 ≤ Real.cos lam := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hlam.1], hlam.2⟩
  refine eq_of_sq_eq_of_nonneg (norm_nonneg _) (mul_nonneg hρ hcos) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (ρ * Real.cos lam) ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Intrinsic arc length of `θ ↦ geographicalCoordVec ρ lam θ` over `[0, 2π]` equals
`2πρ cos lam` for `0 ≤ ρ` and `lam ∈ [-π / 2, π / 2]`. -/
theorem curveArcLength_smallCircleLat {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : lam ∈ Icc (-π / 2) (π / 2)) :
    curveArcLength (fun θ ↦ geographicalCoordVec ρ lam θ) 0 (2 * π) =
      2 * π * ρ * Real.cos lam := by
  rw [curveArcLength_of_norm_deriv_eq (norm_deriv_geographicalCoordVec_lon hρ hlam)]; ring

/-- Intrinsic arc length of the equator `θ ↦ geographicalCoordVec ρ 0 θ` over `[0, 2π]` equals
`2πρ` for `0 ≤ ρ`. -/
theorem curveArcLength_equator {ρ : ℝ} (hρ : 0 ≤ ρ) :
    curveArcLength (fun θ ↦ geographicalCoordVec ρ 0 θ) 0 (2 * π) =
      2 * π * ρ := by
  have h0 : (0 : ℝ) ∈ Icc (-π / 2) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simpa using curveArcLength_smallCircleLat hρ h0

/-! ### 5. Four-Quadrant Arctangent `atan2` -/

/-- The four-quadrant arctangent `atan2 y x ∈ (-π, π]`, defined as `Complex.arg ⟨x, y⟩`. -/
noncomputable def atan2 (y x : ℝ) : ℝ := Complex.arg ⟨x, y⟩

theorem atan2_def (y x : ℝ) : atan2 y x = Complex.arg ⟨x, y⟩ := (rfl)

/-- For all `y, x : ℝ`, `atan2 y x` lies in `(-π, π]`. -/
theorem atan2_mem_Ioc (y x : ℝ) : atan2 y x ∈ Ioc (-π) π := Complex.arg_mem_Ioc ⟨x, y⟩

@[simp, grind =] theorem atan2_zero_zero : atan2 0 0 = 0 := Complex.arg_zero

private lemma norm_complex_mk_eq_sqrt (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring

private lemma complex_mk_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : (⟨x, y⟩ : ℂ) ≠ 0 := fun hz ↦
  h.elim (fun hx ↦ hx (congrArg Complex.re hz)) (fun hy ↦ hy (congrArg Complex.im hz))

/-- For `(x, y) ≠ (0, 0)`, `cos (atan2 y x) = x / √(x² + y²)`. -/
theorem cos_atan2 {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    Real.cos (atan2 y x) = x / √(x ^ 2 + y ^ 2) := by
  rw [atan2_def, Complex.cos_arg (complex_mk_ne_zero h), norm_complex_mk_eq_sqrt]

/-- For all `y, x : ℝ`, `sin (atan2 y x) = y / √(x² + y²)`. -/
theorem sin_atan2 (y x : ℝ) : Real.sin (atan2 y x) = y / √(x ^ 2 + y ^ 2) := by
  rw [atan2_def, Complex.sin_arg ⟨x, y⟩, norm_complex_mk_eq_sqrt]

/-- Tangent identity `tan (atan2 y x) = y / x`. -/
@[simp, grind =] theorem tan_atan2 (y x : ℝ) : Real.tan (atan2 y x) = y / x :=
  Complex.tan_arg ⟨x, y⟩

/-- Characterization of `atan2 y x` for `(x, y) ≠ (0, 0)` as the unique angle in `(-π, π]`
matching the normalized cosine and sine of `(x, y)`. -/
theorem atan2_eq_iff {y x θ : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    atan2 y x = θ ↔ θ ∈ Ioc (-π) π ∧ Real.cos θ = x / √(x ^ 2 + y ^ 2) ∧
      Real.sin θ = y / √(x ^ 2 + y ^ 2) := by
  refine ⟨fun hθ ↦ hθ ▸ ⟨atan2_mem_Ioc y x, cos_atan2 h, sin_atan2 y x⟩, ?_⟩
  rintro ⟨hθ, hcos, hsin⟩
  have hr_sq : 0 < x ^ 2 + y ^ 2 :=
    h.elim (fun hx ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y))
      (fun hy ↦ add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy))
  have hr : 0 < √(x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hr_sq
  have hmk : (⟨x, y⟩ : ℂ) = ↑(√(x ^ 2 + y ^ 2)) * (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I) := by
    apply Complex.ext <;> simp [hcos, hsin, mul_div_cancel₀ _ hr.ne']
  rw [atan2_def, hmk, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_mul_cos_add_sin_mul_I hr hθ]

/-- For `(x, y) ≠ (0, 0)`, there exists a unique angle `θ ∈ (-π, π]` satisfying
`cos θ = x / √(x² + y²)` and `sin θ = y / √(x² + y²)`. -/
theorem existsUnique_angle_Ioc_cos_sin {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃! θ, θ ∈ Ioc (-π) π ∧ Real.cos θ = x / √(x ^ 2 + y ^ 2) ∧
      Real.sin θ = y / √(x ^ 2 + y ^ 2) :=
  ⟨atan2 y x, ⟨atan2_mem_Ioc y x, cos_atan2 h, sin_atan2 y x⟩,
    fun _ hθ ↦ ((atan2_eq_iff h).mpr hθ).symm⟩

/-- Applying `atan2` to the horizontal coordinates `(y, x)` of `geographicalCoordVec ρ φ θ`
recovers the longitude `θ ∈ (-π, π]` away from the poles (`0 < ρ`, `φ ∈ (-π / 2, π / 2)`). -/
theorem atan2_geographicalCoordVec {ρ φ θ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo (-π / 2) (π / 2)) (hθ : θ ∈ Ioc (-π) π) :
    atan2 (geographicalCoordVec ρ φ θ 1) (geographicalCoordVec ρ φ θ 0) = θ := by
  have hr : 0 < ρ * Real.cos φ :=
    mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩)
  have hne : geographicalCoordVec ρ φ θ 0 ≠ 0 ∨ geographicalCoordVec ρ φ θ 1 ≠ 0 := by
    by_contra h0; push Not at h0
    simp only [geographicalCoordVec_apply_zero, geographicalCoordVec_apply_one] at h0
    have hc0 : Real.cos θ = 0 := (mul_eq_zero.mp h0.1).resolve_left hr.ne'
    have hs0 : Real.sin θ = 0 := (mul_eq_zero.mp h0.2).resolve_left hr.ne'
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [atan2_eq_iff hne]
  have hsqrt : √(geographicalCoordVec ρ φ θ 0 ^ 2 + geographicalCoordVec ρ φ θ 1 ^ 2) =
      ρ * Real.cos φ := by
    have hsq : geographicalCoordVec ρ φ θ 0 ^ 2 + geographicalCoordVec ρ φ θ 1 ^ 2 =
        (ρ * Real.cos φ) ^ 2 := by
      simp only [geographicalCoordVec_apply_zero, geographicalCoordVec_apply_one]
      linear_combination (ρ * Real.cos φ) ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hsq, Real.sqrt_sq hr.le]
  exact ⟨hθ, by rw [hsqrt, geographicalCoordVec_apply_zero, mul_div_cancel_left₀ _ hr.ne'],
    by rw [hsqrt, geographicalCoordVec_apply_one, mul_div_cancel_left₀ _ hr.ne']⟩

/-! ### 6. Spherical Linear Interpolation (Slerp) and Degenerate/Antipodal Geodesics -/

section Slerp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_smul_add_smul {ρ s : ℝ} {uA uB : E}
    (huA : ‖uA‖ = ρ) (huB : ‖uB‖ = ρ) (hinner : ⟪uA, uB⟫_ℝ = ρ ^ 2 * Real.cos s) (a b : ℝ) :
    ‖a • uA + b • uB‖ ^ 2 = ρ ^ 2 * (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos s) := by
  rw [← real_inner_self_eq_norm_sq]
  have huA2 : ⟪uA, uA⟫_ℝ = ρ ^ 2 := by rw [real_inner_self_eq_norm_sq, huA]
  have huB2 : ⟪uB, uB⟫_ℝ = ρ ^ 2 := by rw [real_inner_self_eq_norm_sq, huB]
  have hBA : ⟪uB, uA⟫_ℝ = ρ ^ 2 * Real.cos s := by rwa [real_inner_comm]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    huA2, huB2, hinner, hBA]; ring

/-- Spherical linear interpolation (Slerp) curve between `uA, uB : E` at central angle `s`:
`((sin ((1 - τ) * s)) / sin s) • uA + ((sin (τ * s)) / sin s) • uB`. -/
noncomputable def slerp (uA uB : E) (s τ : ℝ) : E :=
  (Real.sin ((1 - τ) * s) / Real.sin s) • uA + (Real.sin (τ * s) / Real.sin s) • uB

theorem slerp_def (uA uB : E) (s τ : ℝ) : slerp uA uB s τ =
    (Real.sin ((1 - τ) * s) / Real.sin s) • uA + (Real.sin (τ * s) / Real.sin s) • uB := (rfl)

/-- At `τ = 0`, `slerp uA uB s 0 = uA` whenever `sin s ≠ 0`. -/
theorem slerp_zero (uA uB : E) {s : ℝ} (hs : Real.sin s ≠ 0) :
    slerp uA uB s 0 = uA := by simp [slerp_def, div_self hs]

/-- At `τ = 1`, `slerp uA uB s 1 = uB` whenever `sin s ≠ 0`. -/
theorem slerp_one (uA uB : E) {s : ℝ} (hs : Real.sin s ≠ 0) :
    slerp uA uB s 1 = uB := by simp [slerp_def, div_self hs]

/-- For `0 ≤ ρ`, `‖uA‖ = ρ`, `‖uB‖ = ρ`, `⟪uA, uB⟫_ℝ = ρ² cos s`, and `s ∈ (0, π)`,
`‖slerp uA uB s τ‖ = ρ` for all `τ`. -/
theorem norm_slerp_eq {ρ s : ℝ} (hρ : 0 ≤ ρ) {uA uB : E}
    (huA : ‖uA‖ = ρ) (huB : ‖uB‖ = ρ) (hinner : ⟪uA, uB⟫_ℝ = ρ ^ 2 * Real.cos s)
    (hs : s ∈ Ioo 0 π) (τ : ℝ) : ‖slerp uA uB s τ‖ = ρ := by
  have hsin_ne : Real.sin s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
  refine eq_of_sq_eq_of_nonneg (norm_nonneg _) hρ ?_
  rw [slerp_def, norm_sq_smul_add_smul huA huB hinner]
  let α := (1 - τ) * s; let β := τ * s
  have hsum : α + β = s := by dsimp only [α, β]; ring
  have htrig : Real.sin α ^ 2 + Real.sin β ^ 2 +
      2 * Real.sin α * Real.sin β * Real.cos s = Real.sin s ^ 2 := by
    rw [← hsum, Real.cos_add, Real.sin_add]
    linear_combination
      -Real.sin α ^ 2 * Real.sin_sq_add_cos_sq β - Real.sin β ^ 2 * Real.sin_sq_add_cos_sq α
  change ρ ^ 2 * ((Real.sin α / Real.sin s) ^ 2 + (Real.sin β / Real.sin s) ^ 2 +
    2 * (Real.sin α / Real.sin s) * (Real.sin β / Real.sin s) * Real.cos s) = ρ ^ 2
  field_simp; linear_combination ρ ^ 2 * htrig

/-- Time derivative of `InnerProductGeometry.slerp` with respect to `τ`. -/
theorem hasDerivAt_slerp (uA uB : E) (s τ : ℝ) :
    HasDerivAt (slerp uA uB s)
      ((-(s * Real.cos ((1 - τ) * s)) / Real.sin s) • uA +
        (s * Real.cos (τ * s) / Real.sin s) • uB) τ := by
  have h1 : HasDerivAt (fun t ↦ (1 - t) * s) (-s) τ := by
    simpa using ((hasDerivAt_id τ).const_sub 1).mul_const s
  have h2 : HasDerivAt (fun t ↦ t * s) s τ := by simpa using (hasDerivAt_id τ).mul_const s
  have ha := (h1.sin.div_const (Real.sin s)).congr_deriv
    (by ring : _ = -(s * Real.cos ((1 - τ) * s)) / Real.sin s)
  have hb := (h2.sin.div_const (Real.sin s)).congr_deriv
    (by ring : _ = s * Real.cos (τ * s) / Real.sin s)
  exact (ha.smul_const uA).add (hb.smul_const uB)

/-- Constant speed of Slerp: for `0 ≤ ρ`, `‖uA‖ = ρ`, `‖uB‖ = ρ`, `⟪uA, uB⟫_ℝ = ρ² cos s`, and
`s ∈ (0, π)`, `‖deriv (slerp uA uB s) τ‖ = ρ * s` for all `τ`. -/
theorem norm_deriv_slerp_eq {ρ s : ℝ} (hρ : 0 ≤ ρ) {uA uB : E}
    (huA : ‖uA‖ = ρ) (huB : ‖uB‖ = ρ) (hinner : ⟪uA, uB⟫_ℝ = ρ ^ 2 * Real.cos s)
    (hs : s ∈ Ioo 0 π) (τ : ℝ) : ‖deriv (slerp uA uB s) τ‖ = ρ * s := by
  have hsin_ne : Real.sin s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
  refine eq_of_sq_eq_of_nonneg (norm_nonneg _) (mul_nonneg hρ hs.1.le) ?_
  rw [(hasDerivAt_slerp uA uB s τ).deriv, norm_sq_smul_add_smul huA huB hinner]
  let α := (1 - τ) * s; let β := τ * s
  have hsum : α + β = s := by dsimp only [α, β]; ring
  have htrig : Real.cos α ^ 2 + Real.cos β ^ 2 -
      2 * Real.cos α * Real.cos β * Real.cos s = Real.sin s ^ 2 := by
    rw [← hsum, Real.cos_add, Real.sin_add]
    linear_combination
      -Real.cos α ^ 2 * Real.sin_sq_add_cos_sq β - Real.cos β ^ 2 * Real.sin_sq_add_cos_sq α
  change ρ ^ 2 * ((-(s * Real.cos α) / Real.sin s) ^ 2 + (s * Real.cos β / Real.sin s) ^ 2 +
    2 * (-(s * Real.cos α) / Real.sin s) * (s * Real.cos β / Real.sin s) * Real.cos s) = (ρ * s) ^ 2
  field_simp; linear_combination (ρ * s) ^ 2 * htrig

/-- Linear progression of the central angle along Slerp: for `0 < ρ`, `s ∈ (0, π)`, and
`τ ∈ [0, 1]`, `angle uA (slerp uA uB s τ) = τ * s`. -/
theorem angle_slerp_left {ρ s : ℝ} (hρ : 0 < ρ) {uA uB : E}
    (huA : ‖uA‖ = ρ) (huB : ‖uB‖ = ρ) (hinner : ⟪uA, uB⟫_ℝ = ρ ^ 2 * Real.cos s)
    (hs : s ∈ Ioo 0 π) {τ : ℝ} (hτ : τ ∈ Icc 0 1) : angle uA (slerp uA uB s τ) = τ * s := by
  have hsin_ne : Real.sin s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
  have huA2 : ⟪uA, uA⟫_ℝ = ρ ^ 2 := by rw [real_inner_self_eq_norm_sq, huA]
  have hleft : ⟪uA, slerp uA uB s τ⟫_ℝ = ρ ^ 2 * Real.cos (τ * s) := by
    rw [slerp_def, inner_add_right, real_inner_smul_right, real_inner_smul_right, huA2, hinner,
      show (1 - τ) * s = s - τ * s by ring, Real.sin_sub]
    field_simp; ring
  rw [angle, hleft, huA, norm_slerp_eq hρ.le huA huB hinner hs τ, ← sq,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hρ.ne')]
  exact Real.arccos_cos (mul_nonneg hτ.1 hs.1.le)
    (calc τ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hτ.2 hs.1.le
      _ ≤ π := by linarith [hs.2])

/-- Total arc length of `slerp uA uB s` over `[0, 1]` equals `ρ * s`. -/
theorem curveArcLength_slerp {ρ s : ℝ} (hρ : 0 ≤ ρ) {uA uB : E}
    (huA : ‖uA‖ = ρ) (huB : ‖uB‖ = ρ) (hinner : ⟪uA, uB⟫_ℝ = ρ ^ 2 * Real.cos s)
    (hs : s ∈ Ioo 0 π) : curveArcLength (slerp uA uB s) 0 1 = ρ * s := by
  rw [curveArcLength_of_norm_deriv_eq (norm_deriv_slerp_eq hρ huA huB hinner hs), sub_zero, one_mul]

/-- For distinct, non-antipodal `p, q : sphere (0 : E) ρ` (`0 < ρ`), Slerp over `[0, 1]` has arc
length `Metric.sphericalDist ρ p q`. -/
theorem curveArcLength_slerp_eq_sphericalDist {ρ : ℝ} (hρ : 0 < ρ)
    {p q : sphere (0 : E) ρ} (hpq : p ≠ q) (hpnegq : p ≠ -q) :
    curveArcLength (slerp (p : E) (q : E) (angle (p : E) (q : E))) 0 1 = sphericalDist ρ p q := by
  let s := angle (p : E) (q : E)
  have hp_norm : ‖(p : E)‖ = ρ := mem_sphere_zero_iff_norm.1 p.2
  have hq_norm : ‖(q : E)‖ = ρ := mem_sphere_zero_iff_norm.1 q.2
  have hinner : ⟪(p : E), (q : E)⟫_ℝ = ρ ^ 2 * Real.cos s := by
    have h := cos_angle_mul_norm_mul_norm (p : E) (q : E)
    rw [hp_norm, hq_norm] at h; dsimp only [s]; linear_combination -h
  have hs_pos : 0 < s := lt_of_le_of_ne (angle_nonneg _ _) fun h0 ↦ hpq <|
    (sphericalDist_eq_zero_iff hρ p q).mp <| by
      rw [sphericalDist_apply]; change ρ * s = 0; rw [← h0, mul_zero]
  have hs_lt_pi : s < π := lt_of_le_of_ne (angle_le_pi _ _) fun hpi ↦ hpnegq <|
    (sphericalDist_eq_zero_iff hρ p (-q)).mp <| by
      rw [sphericalDist_apply, coe_neg_sphere, angle_neg_right]
      change ρ * (π - s) = 0; rw [hpi, sub_self, mul_zero]
  rw [curveArcLength_slerp hρ.le hp_norm hq_norm hinner ⟨hs_pos, hs_lt_pi⟩, sphericalDist_apply]

/-- Degenerate `s = 0` Slerp case: for `0 ≤ ρ` and `‖uA‖ = 1`, `fun _ : ℝ ↦ ρ • uA` has constant
norm `ρ`, zero velocity `deriv = 0`, and zero arc length over `[0, 1]`. -/
theorem slerp_zero_angle_const_curve {ρ : ℝ} (hρ : 0 ≤ ρ) {uA : E} (huA : ‖uA‖ = 1) :
    (∀ τ : ℝ, ‖(fun _ : ℝ ↦ ρ • uA) τ‖ = ρ) ∧
      (∀ τ : ℝ, deriv (fun _ : ℝ ↦ ρ • uA) τ = 0) ∧
      curveArcLength (fun _ : ℝ ↦ ρ • uA) 0 1 = 0 :=
  ⟨fun _ ↦ by rw [norm_smul, Real.norm_of_nonneg hρ, huA, mul_one],
    fun _ ↦ deriv_const _ _, curveArcLength_const _ 0 1⟩

/-- Antipodal `s = π` great-semicircle geodesic curve `ρ • (cos (π τ) • uA + sin (π τ) • e₂)`
joining `ρ • uA` at `τ = 0` to `-ρ • uA` at `τ = 1` via an orthogonal unit vector `e₂`. -/
noncomputable def semicircleSlerp (ρ : ℝ) (uA e₂ : E) (τ : ℝ) : E :=
  ρ • (Real.cos (π * τ) • uA + Real.sin (π * τ) • e₂)

theorem semicircleSlerp_def (ρ : ℝ) (uA e₂ : E) (τ : ℝ) :
    semicircleSlerp ρ uA e₂ τ = ρ • (Real.cos (π * τ) • uA + Real.sin (π * τ) • e₂) := (rfl)
@[simp, grind =] theorem semicircleSlerp_zero (ρ : ℝ) (uA e₂ : E) :
    semicircleSlerp ρ uA e₂ 0 = ρ • uA := by simp [semicircleSlerp_def]
@[simp, grind =] theorem semicircleSlerp_one (ρ : ℝ) (uA e₂ : E) :
    semicircleSlerp ρ uA e₂ 1 = -(ρ • uA) := by simp [semicircleSlerp_def]

/-- For `0 ≤ ρ` and orthonormal vectors `‖uA‖ = 1`, `‖e₂‖ = 1`, `⟪uA, e₂⟫_ℝ = 0`,
`‖semicircleSlerp ρ uA e₂ τ‖ = ρ` for all `τ`. -/
theorem norm_semicircleSlerp {ρ : ℝ} (hρ : 0 ≤ ρ) {uA e₂ : E}
    (huA : ‖uA‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪uA, e₂⟫_ℝ = 0) (τ : ℝ) :
    ‖semicircleSlerp ρ uA e₂ τ‖ = ρ := by
  have horth' : inner ℝ uA e₂ = 0 := horth
  rw [semicircleSlerp_def, norm_smul, Real.norm_of_nonneg hρ,
    norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one huA he₂ horth', mul_one]

/-- Time derivative of `InnerProductGeometry.semicircleSlerp` with respect to `τ`. -/
theorem hasDerivAt_semicircleSlerp (ρ : ℝ) (uA e₂ : E) (τ : ℝ) :
    HasDerivAt (semicircleSlerp ρ uA e₂)
      ((ρ * π) • (-(Real.sin (π * τ)) • uA + Real.cos (π * τ) • e₂)) τ := by
  have hlin : HasDerivAt (fun t ↦ π * t) π τ := by simpa using (hasDerivAt_id τ).const_mul π
  have hsum : HasDerivAt (fun t ↦ Real.cos (π * t) • uA + Real.sin (π * t) • e₂)
      ((-(Real.sin (π * τ)) * π) • uA + (Real.cos (π * τ) * π) • e₂) τ :=
    (hlin.cos.smul_const uA).add (hlin.sin.smul_const e₂)
  exact (hsum.const_smul ρ).congr_deriv (by simp only [smul_add, smul_smul]; module)

/-- For `0 ≤ ρ` and orthonormal vectors `‖uA‖ = 1`, `‖e₂‖ = 1`, `⟪uA, e₂⟫_ℝ = 0`,
`‖deriv (semicircleSlerp ρ uA e₂) τ‖ = ρ * π` for all `τ`. -/
theorem norm_deriv_semicircleSlerp {ρ : ℝ} (hρ : 0 ≤ ρ) {uA e₂ : E}
    (huA : ‖uA‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪uA, e₂⟫_ℝ = 0) (τ : ℝ) :
    ‖deriv (semicircleSlerp ρ uA e₂) τ‖ = ρ * π := by
  rw [(hasDerivAt_semicircleSlerp ρ uA e₂ τ).deriv, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hρ Real.pi_pos.le)]
  have hrew : -(Real.sin (π * τ)) • uA + Real.cos (π * τ) • e₂ =
      Real.cos (π * τ) • e₂ + Real.sin (π * τ) • (-uA) := by
    rw [neg_smul, smul_neg, add_comm]
  have horth' : inner ℝ e₂ (-uA) = 0 := by
    rw [inner_neg_right, real_inner_comm]; exact neg_eq_zero.mpr horth
  rw [hrew, norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one he₂ (by rw [norm_neg, huA])
    horth', mul_one]

/-- Total arc length of `semicircleSlerp ρ uA e₂` over `[0, 1]` equals `ρ * π` for `0 ≤ ρ` and
orthonormal vectors `‖uA‖ = 1`, `‖e₂‖ = 1`, `⟪uA, e₂⟫_ℝ = 0`. -/
theorem curveArcLength_semicircleSlerp {ρ : ℝ} (hρ : 0 ≤ ρ) {uA e₂ : E}
    (huA : ‖uA‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪uA, e₂⟫_ℝ = 0) :
    curveArcLength (semicircleSlerp ρ uA e₂) 0 1 = ρ * π := by
  rw [curveArcLength_of_norm_deriv_eq (norm_deriv_semicircleSlerp hρ huA he₂ horth), sub_zero,
    one_mul]

end Slerp

/-! ### 7. Intrinsic Geodesic Sphere Metric Carriers (`GeodesicUnitSphere`, `GeodesicSphereAt`) -/

section GeodesicUnitSphereSection
noncomputable section

/-- The unit sphere `Metric.sphere (0 : E) 1` equipped with the intrinsic spherical geodesic
distance `Metric.sphericalDist 1`. (Defined alongside `GreatSubsphere` because `Metric.sphere`
carries the ambient chordal metric and `VoronoiComparison` clashes with `GreatSubsphere` on
`Metric.sphericalDist`.) -/
@[ext]
structure GeodesicUnitSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The underlying point of `Metric.sphere (0 : E) 1`. -/
  val : Metric.sphere (0 : E) 1

section GeodesicUnitSphereAPI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ambient vector `(x.val : E)` of a point on `GeodesicUnitSphere E`. -/
def GeodesicUnitSphere.toVec (x : GeodesicUnitSphere E) : E := (x.val : E)

theorem GeodesicUnitSphere.toVec_def (x : GeodesicUnitSphere E) : x.toVec = (x.val : E) := (rfl)

@[simp, grind =]
theorem GeodesicUnitSphere.norm_toVec (x : GeodesicUnitSphere E) : ‖x.toVec‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.val.2

/-- Antipodal negation on `GeodesicUnitSphere E`. -/
scoped instance instNegGeodesicUnitSphere : Neg (GeodesicUnitSphere E) where
  neg x := ⟨-x.val⟩

@[simp, grind =]
theorem GeodesicUnitSphere.val_neg (x : GeodesicUnitSphere E) : (-x).val = -x.val := (rfl)

@[simp, grind =]
theorem GeodesicUnitSphere.toVec_neg (x : GeodesicUnitSphere E) : (-x).toVec = -x.toVec :=
  coe_neg_sphere x.val

/-- Intrinsic geodesic `MetricSpace` instance on `GeodesicUnitSphere E`. -/
scoped instance instMetricSpaceGeodesicUnitSphere : MetricSpace (GeodesicUnitSphere E) where
  dist x y := Metric.sphericalDist 1 x.val y.val
  dist_self x := Metric.sphericalDist_self zero_le_one x.val
  dist_comm x y := Metric.sphericalDist_comm 1 x.val y.val
  dist_triangle x y z := Metric.sphericalDist_triangle zero_le_one x.val y.val z.val
  eq_of_dist_eq_zero h :=
    GeodesicUnitSphere.ext ((Metric.sphericalDist_eq_zero_iff one_pos _ _).1 h)

/-- Borel `MeasurableSpace` instance on `GeodesicUnitSphere E`. -/
scoped instance instMeasurableSpaceGeodesicUnitSphere :
    MeasurableSpace (GeodesicUnitSphere E) := borel (GeodesicUnitSphere E)

scoped instance instBorelSpaceGeodesicUnitSphere : BorelSpace (GeodesicUnitSphere E) := ⟨rfl⟩

/-- Intrinsic geodesic distance on `GeodesicUnitSphere E` equals
`Real.arccos ⟪x.toVec, y.toVec⟫_ℝ`. -/
theorem dist_geodesicUnitSphere_eq_arccos (x y : GeodesicUnitSphere E) :
    dist x y = Real.arccos ⟪x.toVec, y.toVec⟫_ℝ :=
  sphericalDist_one_eq_arccos x.val y.val

/-- Antipodal geodesic distance identity `dist (-x) a = π - dist x a`. -/
theorem dist_geodesicUnitSphere_neg_left (x a : GeodesicUnitSphere E) :
    dist (-x) a = π - dist x a :=
  sphericalDist_one_neg_left x.val a.val

/-- Geodesic distances from antipodal points `x` and `-x` to any `a` sum to `π`. -/
theorem dist_geodesicUnitSphere_add_neg_left (x a : GeodesicUnitSphere E) :
    dist x a + dist (-x) a = π :=
  sphericalDist_one_add_neg_left x.val a.val

/-- Geodesic distance on `GeodesicUnitSphere E` is bounded above by `π`. -/
theorem dist_geodesicUnitSphere_le_pi (x y : GeodesicUnitSphere E) : dist x y ≤ π := by
  have h := Metric.sphericalDist_le_mul_pi zero_le_one x.val y.val
  rwa [one_mul] at h

/-- Inner product of two unit vectors on `GeodesicUnitSphere E` lies in `[-1, 1]`. -/
theorem inner_geodesicUnitSphere_mem_Icc (x y : GeodesicUnitSphere E) :
    ⟪x.toVec, y.toVec⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  mem_Icc.2 <| abs_le.1 <| by
    simpa [GeodesicUnitSphere.norm_toVec] using abs_real_inner_le_norm x.toVec y.toVec

private lemma norm_sub_le_sphericalDist_one (x y : Metric.sphere (0 : E) 1) :
    dist x y ≤ sphericalDist 1 x y := by
  have hnorm : dist x y = 2 * Real.sin (sphericalDist 1 x y / 2) := by
    have hd_nonneg : 0 ≤ sphericalDist 1 x y := sphericalDist_nonneg zero_le_one x y
    have hd_le : sphericalDist 1 x y ≤ π := by
      have h := sphericalDist_le_mul_pi zero_le_one x y
      rwa [one_mul] at h
    have hsin_nonneg : 0 ≤ Real.sin (sphericalDist 1 x y / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    refine eq_of_sq_eq_of_nonneg dist_nonneg (by positivity) ?_
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.1 x.2,
      mem_sphere_zero_iff_norm.1 y.2, ← cos_sphericalDist_one x y]
    have htwo : Real.cos (sphericalDist 1 x y) =
        Real.cos (sphericalDist 1 x y / 2) ^ 2 - Real.sin (sphericalDist 1 x y / 2) ^ 2 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        Real.cos_two_mul' (sphericalDist 1 x y / 2)
    have hsc := Real.sin_sq_add_cos_sq (sphericalDist 1 x y / 2)
    linarith
  rw [hnorm]
  have hsin := Real.sin_le (by linarith [sphericalDist_nonneg zero_le_one x y] :
    0 ≤ sphericalDist 1 x y / 2)
  linarith

/-- Homeomorphism between `GeodesicUnitSphere E` and `Metric.sphere (0 : E) 1`. -/
def GeodesicUnitSphere.toSphereHomeomorph :
    GeodesicUnitSphere E ≃ₜ Metric.sphere (0 : E) 1 where
  toFun x := x.val
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ε, hε, fun y hy ↦ (norm_sub_le_sphericalDist_one y.val x.val).trans_lt hy⟩
  continuous_invFun := continuous_iff_continuousAt.2 fun u ↦ by
    have hcont : Continuous (fun v : sphere (0 : E) 1 ↦
        Real.arccos ⟪(v : E), (u : E)⟫_ℝ) :=
      Real.continuous_arccos.comp
        ((continuous_subtype_val (p := (· ∈ sphere (0 : E) 1))).inner continuous_const)
    refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ε hε
    refine ⟨δ, hδ, fun v hv ↦ ?_⟩
    have hzero : Real.arccos ⟪(u : E), (u : E)⟫_ℝ = 0 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 u.2, one_pow, Real.arccos_one]
    have h0 := hball hv
    rwa [dist_eq_norm, hzero, sub_zero, Real.norm_of_nonneg (Real.arccos_nonneg _),
      ← sphericalDist_one_eq_arccos] at h0

scoped instance instCompactSpaceGeodesicUnitSphere [FiniteDimensional ℝ E] :
    CompactSpace (GeodesicUnitSphere E) :=
  GeodesicUnitSphere.toSphereHomeomorph.symm.compactSpace

scoped instance instSecondCountableTopologyGeodesicUnitSphere [SecondCountableTopology E] :
    SecondCountableTopology (GeodesicUnitSphere E) :=
  GeodesicUnitSphere.toSphereHomeomorph.secondCountableTopology

end GeodesicUnitSphereAPI

/-- Geographical point at latitude `φ` and longitude `θ` on `GeodesicUnitSphere E3`. -/
def geoS2 (φ θ : ℝ) : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) :=
  ⟨geographicalCoord zero_le_one φ θ⟩

theorem geoS2_def (φ θ : ℝ) : geoS2 φ θ = ⟨geographicalCoord zero_le_one φ θ⟩ := (rfl)

@[simp, grind =]
theorem geoS2_toVec (φ θ : ℝ) : (geoS2 φ θ).toVec = geographicalCoordVec 1 φ θ := by
  rw [geoS2_def, GeodesicUnitSphere.toVec_def, coe_geographicalCoord]

/-- Geodesic distance between two geographical coordinates on `GeodesicUnitSphere E3`. -/
theorem dist_geoS2 (φ₁ θ₁ φ₂ θ₂ : ℝ) :
    dist (geoS2 φ₁ θ₁) (geoS2 φ₂ θ₂) =
      Real.arccos
        (Real.sin φ₁ * Real.sin φ₂ + Real.cos φ₁ * Real.cos φ₂ * Real.cos (θ₁ - θ₂)) := by
  change sphericalDist 1 (geographicalCoord zero_le_one φ₁ θ₁)
    (geographicalCoord zero_le_one φ₂ θ₂) = _
  simpa using sphericalDist_geographicalCoord zero_lt_one φ₁ θ₁ φ₂ θ₂

/-- The radius-`ρ` sphere `Metric.sphere (0 : E) ρ` (`0 < ρ`) equipped with the intrinsic
spherical geodesic distance `Metric.sphericalDist ρ`. -/
@[ext]
structure GeodesicSphereAt (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) where
  /-- The underlying point of `Metric.sphere (0 : E) ρ`. -/
  val : Metric.sphere (0 : E) ρ

section GeodesicSphereAtAPI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : ℝ} (hρ : 0 < ρ)

/-- Intrinsic geodesic `MetricSpace` instance on `GeodesicSphereAt E hρ`. -/
scoped instance instMetricSpaceGeodesicSphereAt : MetricSpace (GeodesicSphereAt E hρ) where
  dist x y := Metric.sphericalDist ρ x.val y.val
  dist_self x := Metric.sphericalDist_self hρ.le x.val
  dist_comm x y := Metric.sphericalDist_comm ρ x.val y.val
  dist_triangle x y z := Metric.sphericalDist_triangle hρ.le x.val y.val z.val
  eq_of_dist_eq_zero h := GeodesicSphereAt.ext ((Metric.sphericalDist_eq_zero_iff hρ _ _).1 h)

/-- Borel `MeasurableSpace` instance on `GeodesicSphereAt E hρ`. -/
scoped instance instMeasurableSpaceGeodesicSphereAt :
    MeasurableSpace (GeodesicSphereAt E hρ) := borel (GeodesicSphereAt E hρ)

scoped instance instBorelSpaceGeodesicSphereAt : BorelSpace (GeodesicSphereAt E hρ) := ⟨rfl⟩

/-- Radial scaling bijection `GeodesicUnitSphere E ≃ GeodesicSphereAt E hρ` scaling distances
by `ρ`. -/
def unitSphereScalingEquiv : GeodesicUnitSphere E ≃ GeodesicSphereAt E hρ where
  toFun x := ⟨Homeomorph.unitSphereRadial E hρ x.val⟩
  invFun y := ⟨(Homeomorph.unitSphereRadial E hρ).symm y.val⟩
  left_inv x := GeodesicUnitSphere.ext ((Homeomorph.unitSphereRadial E hρ).symm_apply_apply x.val)
  right_inv y := GeodesicSphereAt.ext ((Homeomorph.unitSphereRadial E hρ).apply_symm_apply y.val)

theorem dist_unitSphereScalingEquiv (x y : GeodesicUnitSphere E) :
    dist (unitSphereScalingEquiv hρ x) (unitSphereScalingEquiv hρ y) = ρ * dist x y := by
  change sphericalDist ρ (Homeomorph.unitSphereRadial E hρ x.val)
    (Homeomorph.unitSphereRadial E hρ y.val) = ρ * sphericalDist 1 x.val y.val
  exact sphericalDist_unitSphereRadial hρ x.val y.val

/-- Homeomorphism between `GeodesicSphereAt E hρ` and `GeodesicUnitSphere E`. -/
def GeodesicSphereAt.toUnitHomeomorph : GeodesicSphereAt E hρ ≃ₜ GeodesicUnitSphere E where
  toFun := (unitSphereScalingEquiv hρ).symm
  invFun := unitSphereScalingEquiv hρ
  left_inv := (unitSphereScalingEquiv hρ).right_inv
  right_inv := (unitSphereScalingEquiv hρ).left_inv
  continuous_toFun := continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ρ * ε, mul_pos hρ hε, fun y hy ↦ by
      have hsc := dist_unitSphereScalingEquiv hρ ((unitSphereScalingEquiv hρ).symm y)
        ((unitSphereScalingEquiv hρ).symm x)
      simp only [(unitSphereScalingEquiv hρ).apply_symm_apply] at hsc
      rw [hsc] at hy
      exact (mul_lt_mul_iff_right₀ hρ).1 hy⟩
  continuous_invFun := continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ε / ρ, div_pos hε hρ, fun y hy ↦ by
      rw [dist_unitSphereScalingEquiv hρ y x, mul_comm]
      exact (lt_div_iff₀ hρ).1 hy⟩

scoped instance instCompactSpaceGeodesicSphereAt [FiniteDimensional ℝ E] :
    CompactSpace (GeodesicSphereAt E hρ) :=
  (GeodesicSphereAt.toUnitHomeomorph hρ).symm.compactSpace

scoped instance instSecondCountableTopologyGeodesicSphereAt [SecondCountableTopology E] :
    SecondCountableTopology (GeodesicSphereAt E hρ) :=
  (GeodesicSphereAt.toUnitHomeomorph hρ).secondCountableTopology

end GeodesicSphereAtAPI

end
end GeodesicUnitSphereSection

end Papers.arxiv_2511_05099
