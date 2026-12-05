module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Joscha Fregin, Thomas Bendall,
   Thomas Melvin, Daniel Ruprecht, Jemma Shipton, "Fast-wave slow-wave spectral deferred
   correction methods applied to the compressible Euler equations", arXiv:2505.15985,
   https://arxiv.org/abs/2505.15985v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Alex
Brown, Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton,
"Fast-wave slow-wave spectral deferred correction methods applied to the compressible Euler
equations", arXiv:2505.15985 (v1), https://arxiv.org/abs/2505.15985v1. Original paper copyright:
(c) Crown Copyright, Met Office; copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors, the Met
Office, or copyright holders is implied. See Papers/arxiv_2505_15985/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2505_15985.GoverningEquations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Atmospheric Dynamical Core Benchmark Test Cases

Formalization under standard Lean axioms of the four atmospheric numerical weather prediction
benchmark configurations, analytical background equilibrium states, buoyancy and balance laws,
convergence-table invariants, and source statement discrepancies from Section 3 of Alex Brown,
Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton, *Fast-wave
slow-wave spectral deferred correction methods applied to the compressible Euler equations*
(`arXiv:2505.15985v1`, <https://arxiv.org/abs/2505.15985v1>).

## Main declarations

* Williamson spherical cosine-bell advection (`MoistCompressibleEuler`):
  `earthRadius`, `advBellMax`, `advBellRadius`, `advCenterLon`, `advCenterLat`, `twelveDaysSec`,
  `advMaxWind`, `cubedSphereCells`, `cubedSphereCells_c32`, `sphericalGreatCircleDist`,
  `cosineBell`, `advInitialBell`, `advStreamfunction`, `solidBodyAdvection`,
  `continuous_cosineBell`, `advStreamfunction_zonal_wind_zero_alpha`,
  `advStreamfunction_meridional_wind_zero_alpha`, `solidBodyAdvection_pde`,
  `solidBodyAdvection_twelve_day_periodic`, `solidBodyAdvection_advInitialBell_twelve_day_periodic`.
* Skamarock–Klemp non-hydrostatic gravity waves and convergence-table invariants
  (`MoistCompressibleEuler`):
  `gwDomainL`, `gwDomainH`, `gwDeltaTheta0`, `gwHalfWidth`, `gwBuoyancyFreq`, `gwMeanWind`,
  `gwThetaPerturb`, `gwBgTheta`, `gwBgExner`, `gwBgRho`, `gwBgTheta_brunt_vaisala`,
  `hydrostaticExner_le_gwBgExner`, `gwBgExner_pos_on_hydrostaticDomain`,
  `isDryEulerSolution_gwBg_earth`, `isDryEulerSolution_skamarock_klemp`,
  `gwDxP1`, `gwDtP1`, `gwDxTrueP1`, `gwDxP3`, `gwDtP3`, `gwDxTrueP3`, `gwDxP5`, `gwDtP5`,
  `gwDxTrueP5`, `gwDtTrue`, `gw_table_dyadic_refinement`, `gw_p1_cfl_const`.
* Bryan–Fritsch moist rising thermal bubble (`MoistCompressibleEuler`):
  `bubbleThetaPerturb`, `bubbleThetaVd`, `bubbleAdjustedRho`, `bubbleThetaPerturb_symm_x`,
  `bubbleThetaPerturb_radial_deriv_boundary`, `exnerOfState_bubbleAdjustedRho`,
  `bubble_upward_buoyancy_accel`, `bubble_upward_buoyancy_accel_pos`.
* Ullrich–Reed–Jablonowski baroclinic channel wave and repaired balance/inversion theory
  (`MoistCompressibleEuler`):
  `urjMeridionalY`, `urjZonalWind`, `urjTempPaper`, `urjTempRepaired`, `urjGeopotential`,
  `urjNewtonStepPaper`, `urjNewtonStepRepaired`, `urjThetaVd`, `urjPerturbRadicandPaper`,
  `urjPerturbRadiusRepaired`, `urjWindPerturbRepaired`, `deriv_urjMeridionalY`,
  `urjGeopotential_geostrophic_balance`, `urjTempPaper_violates_hydrostatic_and_thermal_wind`,
  `urjTempRepaired_hydrostatic_and_thermal_wind`, `urjNewtonStepPaper_not_fixed_at_surface`,
  `urjNewtonStepRepaired_fixed_iff`, `strictAntiOn_urjGeopotential`,
  `urjGeopotential_inversion_unique`, `urjPerturbRadicandPaper_neg_in_channel`,
  `urjWindPerturbRepaired_eq_one_iff`.

## Source correspondence

* `main_arxiv.tex`, lines 397–546 (Section 3):
  * Section 3.1, *Advection on the sphere* `\label{subsec:adv}`,
    `\label{fig:time_conv}` (lines 403–431): `earthRadius`, `advBellMax`, `advBellRadius`,
    `advCenterLon`, `advCenterLat`,
    `twelveDaysSec`, `advMaxWind`, `cubedSphereCells`, `sphericalGreatCircleDist`, `cosineBell`,
    `advStreamfunction`, `solidBodyAdvection`, `solidBodyAdvection_pde`,
    `solidBodyAdvection_twelve_day_periodic`.
  * Section 3.2, *Non-hydrostatic gravity waves* `\label{subsec:nh_gw}`,
    `\label{fig:gw_sol}` (lines 432–472): `gwThetaPerturb`, `gwBgTheta`, `gwBgExner`, `gwBgRho`,
    `gwBgTheta_brunt_vaisala`, `isDryEulerSolution_gwBg_earth`, `gw_table_dyadic_refinement`,
    `gw_p1_cfl_const`.
  * Section 3.3, *Moist rising bubble* `\label{subsec:bubble}`,
    `\label{fig:moist_bf}` (lines 475–509): `bubbleThetaPerturb`, `bubbleThetaVd`,
    `bubbleAdjustedRho`, `exnerOfState_bubbleAdjustedRho`, `bubble_upward_buoyancy_accel`.
  * Section 3.4, *Baroclinic wave* `\label{subsec:baro}`,
    `\label{fig:baroclinic}` (lines 511–546): `urjMeridionalY`, `urjZonalWind`, `urjTempPaper`,
    `urjTempRepaired`, `urjGeopotential`, `urjNewtonStepPaper`, `urjNewtonStepRepaired`,
    `urjThetaVd`, `urjPerturbRadicandPaper`, `urjPerturbRadiusRepaired`, `urjWindPerturbRepaired`.

## Formalization Notes

Section 3.4 (`\label{subsec:baro}`, lines 518–537) contains three statement discrepancies in the
printed analytical formulas relative to Ullrich, Reed, and Jablonowski (2015) and standard
pressure-coordinate hydrostatic relations:

1. **Background temperature vertical factor (`main_arxiv.tex`, line 519)**: The meridional
   temperature perturbation in `\label{eqn:baroclinic}` prints `(2 / b ^ 2) * (ln η) ^ 2` rather
   than `(2 / b ^ 2) * (ln η) ^ 2 - 1` (Ullrich et al., 2015, Eq. 11). Consequently, `urjTempPaper`
   violates both hydrostatic balance `∂_η Φ = -R_d T / η` and thermal wind balance
   `f_0 ∂_η u = (R_d / η) ∂_y T` (`urjTempPaper_violates_hydrostatic_and_thermal_wind`), whereas
   `urjTempRepaired` satisfies both identically (`urjTempRepaired_hydrostatic_and_thermal_wind`).
2. **Geopotential-height Newton iteration (`main_arxiv.tex`, line 525)**: For `Φ(x, y, η) = g z`,
   the printed update `η^{k+1} = η^k - (Φ^k - g) / (T_v^k - R_d / η^k)` omits `z` in `Φ - g z` and
   replaces `∂_η Φ = -R_d T / η` by `T_v - R_d / η`. At `z = 0, η = 1` where `Φ = 0 = g z`,
   `urjNewtonStepPaper` steps away from `1` (`urjNewtonStepPaper_not_fixed_at_surface`), whereas
   `urjNewtonStepRepaired` (`η + (Φ - g z) η / (R_d T)`) has fixed-point locus `Φ = g z`
   (`urjNewtonStepRepaired_fixed_iff`), with root uniqueness on `(0, 1]` established in
   `strictAntiOn_urjGeopotential` and `urjGeopotential_inversion_unique`.
3. **Velocity perturbation radial distance (`main_arxiv.tex`, line 534)**: The perturbation
   radicand is printed as `(x - x_c) ^ 2 - (y - y_x) ^ 2` instead of Euclidean
   `(x - x_c) ^ 2 + (y - y_c) ^ 2`. At the interior channel point `(2000 km, 4000 km)`,
   `urjPerturbRadicandPaper` is strictly negative and vanishes along `(x_c + δ, y_c + δ)`
   (`urjPerturbRadicandPaper_neg_in_channel`), whereas `urjPerturbRadiusRepaired` and
   `urjWindPerturbRepaired` map into `(0, 1]` with unique maximum `1` at `(x_c, y_c)`
   (`urjWindPerturbRepaired_eq_one_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2505_15985

open Matrix

/-! ### 1. Williamson Spherical Cosine-Bell Advection -/

/-- Mean radius of the Earth `a = 6.37122 × 10⁶ m` used in the spherical advection benchmark. -/
noncomputable def earthRadius : ℝ := 6.37122e6
lemma earthRadius_def : earthRadius = 6.37122e6 := rfl
@[simp, grind =] lemma earthRadius_eq : earthRadius = 6.37122e6 := rfl

/-- Peak tracer amplitude `D_max = 1000 m` for the spherical cosine-bell initial condition. -/
def advBellMax : ℝ := 1000
lemma advBellMax_def : advBellMax = 1000 := rfl
@[simp, grind =] lemma advBellMax_eq : advBellMax = 1000 := rfl

/-- Support radius `R = a / 3` of the spherical cosine bell. -/
noncomputable def advBellRadius : ℝ := earthRadius / 3
lemma advBellRadius_def : advBellRadius = earthRadius / 3 := rfl
@[simp, grind =] lemma advBellRadius_eq : advBellRadius = earthRadius / 3 := rfl

/-- Initial longitude `3π / 2` of the cosine-bell center on the sphere. -/
noncomputable def advCenterLon : ℝ := 3 * Real.pi / 2
lemma advCenterLon_def : advCenterLon = 3 * Real.pi / 2 := rfl
@[simp, grind =] lemma advCenterLon_eq : advCenterLon = 3 * Real.pi / 2 := rfl

/-- Initial latitude `0` (on the equator) of the cosine-bell center on the sphere. -/
def advCenterLat : ℝ := 0
lemma advCenterLat_def : advCenterLat = 0 := rfl
@[simp, grind =] lemma advCenterLat_eq : advCenterLat = 0 := rfl

/-- Duration of twelve Earth days in seconds (`12 × 86400 = 1036800 s`). -/
def twelveDaysSec : ℝ := 12 * 86400
lemma twelveDaysSec_def : twelveDaysSec = 12 * 86400 := rfl
@[simp, grind =] lemma twelveDaysSec_eq : twelveDaysSec = 12 * 86400 := rfl

/-- Equatorial maximum zonal wind speed `u_max = 2π a / (12 days)` completing one full revolution
around the sphere of radius `earthRadius` in `twelveDaysSec`. -/
noncomputable def advMaxWind : ℝ := 2 * Real.pi * earthRadius / twelveDaysSec
lemma advMaxWind_def : advMaxWind = 2 * Real.pi * earthRadius / twelveDaysSec := rfl
@[simp, grind =] lemma advMaxWind_eq : advMaxWind = 2 * Real.pi * earthRadius / twelveDaysSec := rfl

/-- Strict positivity of the physical parameters `earthRadius`, `advBellMax`, `advBellRadius`,
`twelveDaysSec`, and `advMaxWind` in the spherical advection benchmark. -/
theorem adv_physical_params_pos :
    0 < earthRadius ∧ 0 < advBellMax ∧ 0 < advBellRadius ∧ 0 < twelveDaysSec ∧ 0 < advMaxWind := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [advMaxWind_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : (0 : ℝ) < earthRadius := by norm_num
  have ht : (0 : ℝ) < twelveDaysSec := by norm_num
  positivity

/-- Total horizontal cell count `6 n²` of a cubed-sphere `Cn` mesh having `6` panels of `n × n`
cells each. -/
def cubedSphereCells (n : ℕ) : ℕ := 6 * n * n
lemma cubedSphereCells_def : cubedSphereCells = fun n ↦ 6 * n * n := rfl
@[simp, grind =] lemma cubedSphereCells_apply (n : ℕ) : cubedSphereCells n = 6 * n * n := rfl

/-- Horizontal cell count `6144` of the `C32` cubed-sphere mesh. -/
theorem cubedSphereCells_c32 : cubedSphereCells 32 = 6144 := by norm_num

/-- Great-circle distance on a sphere of radius `a` between `(lon₁, lat₁)` and `(lon₂, lat₂)`. -/
noncomputable def sphericalGreatCircleDist (a lon₁ lat₁ lon₂ lat₂ : ℝ) : ℝ :=
  a * Real.arccos
    (Real.sin lat₁ * Real.sin lat₂ + Real.cos lat₁ * Real.cos lat₂ * Real.cos (lon₁ - lon₂))
lemma sphericalGreatCircleDist_def :
    sphericalGreatCircleDist = fun a lon₁ lat₁ lon₂ lat₂ ↦
      a * Real.arccos (Real.sin lat₁ * Real.sin lat₂ +
        Real.cos lat₁ * Real.cos lat₂ * Real.cos (lon₁ - lon₂)) := rfl
@[simp, grind =] lemma sphericalGreatCircleDist_apply (a lon₁ lat₁ lon₂ lat₂ : ℝ) :
    sphericalGreatCircleDist a lon₁ lat₁ lon₂ lat₂ =
      a * Real.arccos (Real.sin lat₁ * Real.sin lat₂ +
        Real.cos lat₁ * Real.cos lat₂ * Real.cos (lon₁ - lon₂)) := rfl

/-- The spherical cosine-law inner product always lies in `[-1, 1]`, ensuring `Real.arccos` is
evaluated strictly on its geometric domain. -/
theorem spherical_cos_central_angle_mem_Icc (lon₁ lat₁ lon₂ lat₂ : ℝ) :
    Real.sin lat₁ * Real.sin lat₂ + Real.cos lat₁ * Real.cos lat₂ * Real.cos (lon₁ - lon₂) ∈
      Set.Icc (-1 : ℝ) 1 := by
  have h1 := Real.sin_sq_add_cos_sq lat₁
  have h2 := Real.sin_sq_add_cos_sq lat₂
  have hcos_bound : |Real.cos lat₁ * Real.cos lat₂ * Real.cos (lon₁ - lon₂)| ≤
      |Real.cos lat₁ * Real.cos lat₂| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (lon₁ - lon₂))
  have hcauchy : |Real.sin lat₁ * Real.sin lat₂| + |Real.cos lat₁ * Real.cos lat₂| ≤ 1 := by
    rw [abs_mul, abs_mul]
    nlinarith [sq_nonneg (|Real.sin lat₁| - |Real.sin lat₂|),
      sq_nonneg (|Real.cos lat₁| - |Real.cos lat₂|), sq_abs (Real.sin lat₁),
      sq_abs (Real.sin lat₂), sq_abs (Real.cos lat₁), sq_abs (Real.cos lat₂)]
  exact abs_le.mp ((abs_add_le _ _).trans (by linarith))

/-- Coincident points on the sphere have great-circle distance zero. -/
theorem sphericalGreatCircleDist_self (a lon₁ lat₁ : ℝ) :
    sphericalGreatCircleDist a lon₁ lat₁ lon₁ lat₁ = 0 := by
  rw [sphericalGreatCircleDist_apply, sub_self, Real.cos_zero, mul_one]
  have h1 : Real.sin lat₁ * Real.sin lat₁ + Real.cos lat₁ * Real.cos lat₁ = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq lat₁]
  rw [h1, Real.arccos_one, mul_zero]

/-- Symmetry of great-circle distance with respect to interchanging the two points. -/
theorem sphericalGreatCircleDist_comm (a lon₁ lat₁ lon₂ lat₂ : ℝ) :
    sphericalGreatCircleDist a lon₁ lat₁ lon₂ lat₂ =
      sphericalGreatCircleDist a lon₂ lat₂ lon₁ lat₁ := by
  rw [sphericalGreatCircleDist_apply, sphericalGreatCircleDist_apply]
  have hcos : Real.cos (lon₁ - lon₂) = Real.cos (lon₂ - lon₁) := by rw [← Real.cos_neg, neg_sub]
  rw [hcos, mul_comm (Real.sin lat₁), mul_comm (Real.cos lat₁)]

/-- Great-circle distance is `2π`-periodic in the first longitude argument `lon₁`. -/
theorem sphericalGreatCircleDist_add_two_pi_lon (a lon₁ lat₁ lon₂ lat₂ : ℝ) :
    sphericalGreatCircleDist a (lon₁ + 2 * Real.pi) lat₁ lon₂ lat₂ =
      sphericalGreatCircleDist a lon₁ lat₁ lon₂ lat₂ := by
  rw [sphericalGreatCircleDist_apply, sphericalGreatCircleDist_apply]
  have hsub : lon₁ + 2 * Real.pi - lon₂ = (lon₁ - lon₂) + 2 * Real.pi := by ring
  rw [hsub, Real.cos_add_two_pi]

/-- Compactly supported spherical cosine-bell radial profile
`(1 / 2) D_max (1 + cos(3π r / R))` for `r ≤ R` and `0` for `r > R`. -/
noncomputable def cosineBell (D_max R r : ℝ) : ℝ :=
  if r ≤ R then (1 / 2) * D_max * (1 + Real.cos (3 * Real.pi * r / R)) else 0
lemma cosineBell_def :
    cosineBell = fun D_max R r ↦
      if r ≤ R then (1 / 2) * D_max * (1 + Real.cos (3 * Real.pi * r / R)) else 0 := rfl
@[simp, grind =] lemma cosineBell_apply (D_max R r : ℝ) :
    cosineBell D_max R r =
      if r ≤ R then (1 / 2) * D_max * (1 + Real.cos (3 * Real.pi * r / R)) else 0 := rfl

/-- At the bell center `r = 0`, `cosineBell D_max R 0` equals `D_max` whenever `0 ≤ R`. -/
theorem cosineBell_zero (D_max : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    cosineBell D_max R 0 = D_max := by
  rw [cosineBell_apply]
  split_ifs
  simp only [mul_zero, zero_div, Real.cos_zero]; ring

/-- At the support boundary `r = R` (`R ≠ 0`), `cosineBell D_max R R = 0`. -/
theorem cosineBell_self (D_max : ℝ) {R : ℝ} (hR : R ≠ 0) :
    cosineBell D_max R R = 0 := by
  rw [cosineBell_apply]
  split_ifs with h
  · rw [mul_div_cancel_right₀ (3 * Real.pi) hR]
    have hsplit : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
    rw [hsplit, Real.cos_add_two_pi, Real.cos_pi]; ring
  · exact absurd le_rfl h

/-- Outside the bell radius (`R < r`), `cosineBell` vanishes identically. -/
theorem cosineBell_of_gt (D_max : ℝ) {R r : ℝ} (hr : R < r) :
    cosineBell D_max R r = 0 := by
  rw [cosineBell_apply]
  split_ifs with h
  · exact absurd h (not_le_of_gt hr)
  · rfl

/-- Global continuity of `r ↦ cosineBell D_max R r` on `ℝ` for every nonzero radius `R ≠ 0`. -/
theorem continuous_cosineBell (D_max : ℝ) {R : ℝ} (hR : R ≠ 0) :
    Continuous (cosineBell D_max R) := by
  rw [cosineBell_def]
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  rintro r rfl
  rw [mul_div_cancel_right₀ (3 * Real.pi) hR]
  have hsplit : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
  rw [hsplit, Real.cos_add_two_pi, Real.cos_pi]; ring

/-- Pointwise non-negativity `0 ≤ cosineBell D_max R r` for `0 ≤ D_max` and `0 < R`. -/
theorem cosineBell_nonneg {D_max R : ℝ} (hD : 0 ≤ D_max) (hR : 0 < R) (r : ℝ) :
    0 ≤ cosineBell D_max R r := by
  rw [cosineBell_apply]
  split_ifs with hr
  · have hcos : -1 ≤ Real.cos (3 * Real.pi * r / R) := Real.neg_one_le_cos _
    have hposR : 0 ≤ 1 / R := le_of_lt (one_div_pos.mpr hR)
    nlinarith
  · exact le_rfl

/-- Concrete spherical cosine-bell initial condition on Earth centered at `(3π / 2, 0)`. -/
noncomputable def advInitialBell (lon lat : ℝ) : ℝ :=
  cosineBell advBellMax advBellRadius
    (sphericalGreatCircleDist earthRadius lon lat advCenterLon advCenterLat)
lemma advInitialBell_def :
    advInitialBell = fun lon lat ↦
      cosineBell advBellMax advBellRadius
        (sphericalGreatCircleDist earthRadius lon lat advCenterLon advCenterLat) := rfl
@[simp, grind =] lemma advInitialBell_apply (lon lat : ℝ) :
    advInitialBell lon lat =
      cosineBell advBellMax advBellRadius
        (sphericalGreatCircleDist earthRadius lon lat advCenterLon advCenterLat) := rfl

/-- `advInitialBell` is `2π`-periodic in longitude `lon`. -/
theorem advInitialBell_add_two_pi_lon (lon lat : ℝ) :
    advInitialBell (lon + 2 * Real.pi) lat = advInitialBell lon lat := by
  rw [advInitialBell_apply, advInitialBell_apply, sphericalGreatCircleDist_add_two_pi_lon]

/-- Spherical solid-body rotation streamfunction
`ψ(lon, lat) = -a u_max (sin lat cos α - cos lon cos lat sin α)` with axis tilt angle `α`. -/
noncomputable def advStreamfunction (a u_max α lon lat : ℝ) : ℝ :=
  -a * u_max * (Real.sin lat * Real.cos α - Real.cos lon * Real.cos lat * Real.sin α)
lemma advStreamfunction_def :
    advStreamfunction = fun a u_max α lon lat ↦
      -a * u_max * (Real.sin lat * Real.cos α - Real.cos lon * Real.cos lat * Real.sin α) := rfl
@[simp, grind =] lemma advStreamfunction_apply (a u_max α lon lat : ℝ) :
    advStreamfunction a u_max α lon lat =
      -a * u_max * (Real.sin lat * Real.cos α - Real.cos lon * Real.cos lat * Real.sin α) := rfl

/-- Perpendicular-gradient recovery of the zonal velocity `u_lon = -(1 / a) ∂_{lat} ψ` at `α = 0`,
yielding solid-body equatorial rotation `u_max cos lat` whenever `a ≠ 0`. -/
theorem advStreamfunction_zonal_wind_zero_alpha {a : ℝ} (ha : a ≠ 0) (u_max lon lat : ℝ) :
    -(1 / a) * deriv (fun lat' ↦ advStreamfunction a u_max 0 lon lat') lat =
      u_max * Real.cos lat := by
  have hfun : (fun lat' ↦ advStreamfunction a u_max 0 lon lat') =
      fun lat' ↦ (-a * u_max) * Real.sin lat' := by ext lat'; simp [advStreamfunction_apply]
  rw [hfun, ((Real.hasDerivAt_sin lat).const_mul (-a * u_max)).deriv]
  field_simp [ha]

/-- Perpendicular-gradient recovery of the meridional velocity
`u_lat = (1 / (a cos lat)) ∂_{lon} ψ = 0` at `α = 0`. -/
theorem advStreamfunction_meridional_wind_zero_alpha (a u_max lon lat : ℝ) :
    (1 / (a * Real.cos lat)) * deriv (fun lon' ↦ advStreamfunction a u_max 0 lon' lat) lon = 0 := by
  have hfun : (fun lon' ↦ advStreamfunction a u_max 0 lon' lat) =
      fun _ ↦ -a * u_max * Real.sin lat := by ext lon'; simp [advStreamfunction_apply]
  rw [hfun, deriv_const, mul_zero]

/-- Exact solid-body zonal rotation tracer field `D(t, lon, lat) = D₀(lon - (u_max / a) t, lat)`. -/
noncomputable def solidBodyAdvection (a u_max : ℝ) (D₀ : ℝ → ℝ → ℝ) (t lon lat : ℝ) : ℝ :=
  D₀ (lon - (u_max / a) * t) lat
lemma solidBodyAdvection_def (a u_max : ℝ) (D₀ : ℝ → ℝ → ℝ) :
    solidBodyAdvection a u_max D₀ = fun t lon lat ↦ D₀ (lon - (u_max / a) * t) lat := rfl
@[simp, grind =] lemma solidBodyAdvection_apply (a u_max : ℝ) (D₀ : ℝ → ℝ → ℝ) (t lon lat : ℝ) :
    solidBodyAdvection a u_max D₀ t lon lat = D₀ (lon - (u_max / a) * t) lat := rfl

/-- At `t = 0`, `solidBodyAdvection` recovers the exact initial tracer profile `D₀`. -/
theorem solidBodyAdvection_zero (a u_max : ℝ) (D₀ : ℝ → ℝ → ℝ) (lon lat : ℝ) :
    solidBodyAdvection a u_max D₀ 0 lon lat = D₀ lon lat := by simp

/-- Exact solution of the spherical advection PDE under solid-body rotation
(`u_lon = u_max cos lat`, `u_lat = 0`) for any `a ≠ 0`, `cos lat ≠ 0`, and longitude-differentiable
initial profile `D₀`. -/
theorem solidBodyAdvection_pde {a : ℝ} (ha : a ≠ 0) (u_max : ℝ) (D₀ : ℝ → ℝ → ℝ)
    (t lon lat : ℝ) (hcos : Real.cos lat ≠ 0)
    (hD₀ : DifferentiableAt ℝ (fun l ↦ D₀ l lat) (lon - (u_max / a) * t)) :
    deriv (fun s ↦ solidBodyAdvection a u_max D₀ s lon lat) t +
      ((u_max * Real.cos lat) / (a * Real.cos lat)) *
        deriv (fun lon' ↦ solidBodyAdvection a u_max D₀ t lon' lat) lon +
      ((0 : ℝ) / a) *
        deriv (fun lat' ↦ solidBodyAdvection a u_max D₀ t lon lat') lat = 0 := by
  have ht_inner : HasDerivAt (fun s : ℝ ↦ lon - (u_max / a) * s) (-(u_max / a)) t :=
    ((hasDerivAt_const t lon).sub ((hasDerivAt_id t).const_mul (u_max / a))).congr_deriv (by ring)
  have ht := hD₀.hasDerivAt.comp t ht_inner
  change HasDerivAt (fun s ↦ solidBodyAdvection a u_max D₀ s lon lat) _ t at ht
  have hlon_inner : HasDerivAt (fun lon' : ℝ ↦ lon' - (u_max / a) * t) 1 lon :=
    (hasDerivAt_id lon).sub_const ((u_max / a) * t)
  have hlon := hD₀.hasDerivAt.comp lon hlon_inner
  change HasDerivAt (fun lon' ↦ solidBodyAdvection a u_max D₀ t lon' lat) _ lon at hlon
  rw [ht.deriv, hlon.deriv, zero_div, zero_mul, add_zero]
  field_simp [ha, hcos]; ring

/-- Exact 12-day periodicity of solid-body advection on Earth for any initial profile `D₀` that is
`2π`-periodic in longitude. -/
theorem solidBodyAdvection_twelve_day_periodic (D₀ : ℝ → ℝ → ℝ) (t lon lat : ℝ)
    (hper : ∀ l : ℝ, D₀ (l + 2 * Real.pi) lat = D₀ l lat) :
    solidBodyAdvection earthRadius advMaxWind D₀ (t + twelveDaysSec) lon lat =
      solidBodyAdvection earthRadius advMaxWind D₀ t lon lat := by
  rw [solidBodyAdvection_apply, solidBodyAdvection_apply]
  have hshift : lon - (advMaxWind / earthRadius) * (t + twelveDaysSec) + 2 * Real.pi =
      lon - (advMaxWind / earthRadius) * t := by
    rw [advMaxWind_eq, earthRadius_eq, twelveDaysSec_eq]; ring
  rw [← hshift, hper]

/-- Concrete 12-day periodicity for the Williamson cosine-bell initial condition `advInitialBell`.
-/
theorem solidBodyAdvection_advInitialBell_twelve_day_periodic (t lon lat : ℝ) :
    solidBodyAdvection earthRadius advMaxWind advInitialBell (t + twelveDaysSec) lon lat =
      solidBodyAdvection earthRadius advMaxWind advInitialBell t lon lat :=
  solidBodyAdvection_twelve_day_periodic advInitialBell t lon lat fun l ↦
    advInitialBell_add_two_pi_lon l lat

/-! ### 2. Skamarock–Klemp Non-Hydrostatic Gravity Waves -/

/-- Horizontal length `L = 300000 m` (`300 km`) of the gravity-wave vertical slice domain. -/
def gwDomainL : ℝ := 300000
lemma gwDomainL_def : gwDomainL = 300000 := rfl
@[simp, grind =] lemma gwDomainL_eq : gwDomainL = 300000 := rfl

/-- Rigid-lid height `H = 10000 m` (`10 km`) of the gravity-wave vertical slice domain. -/
def gwDomainH : ℝ := 10000
lemma gwDomainH_def : gwDomainH = 10000 := rfl
@[simp, grind =] lemma gwDomainH_eq : gwDomainH = 10000 := rfl

/-- Peak potential temperature perturbation amplitude `Δθ₀ = 10⁻² K` for the gravity-wave test. -/
noncomputable def gwDeltaTheta0 : ℝ := 1e-2
lemma gwDeltaTheta0_def : gwDeltaTheta0 = 1e-2 := rfl
@[simp, grind =] lemma gwDeltaTheta0_eq : gwDeltaTheta0 = 1e-2 := rfl

/-- Horizontal half-width `a = 5000 m` (`5 km`) of the Witch-of-Agnesi thermal perturbation. -/
def gwHalfWidth : ℝ := 5000
lemma gwHalfWidth_def : gwHalfWidth = 5000 := rfl
@[simp, grind =] lemma gwHalfWidth_eq : gwHalfWidth = 5000 := rfl

/-- Background Brunt–Väisälä buoyancy frequency `N = 0.01 s⁻¹` for the gravity-wave atmosphere. -/
noncomputable def gwBuoyancyFreq : ℝ := 0.01
lemma gwBuoyancyFreq_def : gwBuoyancyFreq = 0.01 := rfl
@[simp, grind =] lemma gwBuoyancyFreq_eq : gwBuoyancyFreq = 0.01 := rfl

/-- Uniform horizontal background wind speed `U = 20 m s⁻¹` in the gravity-wave test case. -/
def gwMeanWind : ℝ := 20
lemma gwMeanWind_def : gwMeanWind = 20 := rfl
@[simp, grind =] lemma gwMeanWind_eq : gwMeanWind = 20 := rfl

/-- Initial potential temperature perturbation
`θ'(x, z) = Δθ₀ sin(π z / H) / (1 + (x - x_c)² / a²)` generating non-hydrostatic inertia-gravity
waves in a channel of depth `H`. -/
noncomputable def gwThetaPerturb (Δθ₀ H a x_c x z : ℝ) : ℝ :=
  Δθ₀ * Real.sin (Real.pi * z / H) / (1 + (x - x_c) ^ 2 / a ^ 2)
lemma gwThetaPerturb_def :
    gwThetaPerturb = fun Δθ₀ H a x_c x z ↦
      Δθ₀ * Real.sin (Real.pi * z / H) / (1 + (x - x_c) ^ 2 / a ^ 2) := rfl
@[simp, grind =] lemma gwThetaPerturb_apply (Δθ₀ H a x_c x z : ℝ) :
    gwThetaPerturb Δθ₀ H a x_c x z =
      Δθ₀ * Real.sin (Real.pi * z / H) / (1 + (x - x_c) ^ 2 / a ^ 2) := rfl

/-- `gwThetaPerturb` vanishes identically along the bottom boundary `z = 0`. -/
theorem gwThetaPerturb_zero_bottom (Δθ₀ H a x_c x : ℝ) :
    gwThetaPerturb Δθ₀ H a x_c x 0 = 0 := by simp [gwThetaPerturb_apply]

/-- `gwThetaPerturb` vanishes identically along the top rigid-lid boundary `z = H` (`H ≠ 0`). -/
theorem gwThetaPerturb_top_lid (Δθ₀ : ℝ) {H : ℝ} (hH : H ≠ 0) (a x_c x : ℝ) :
    gwThetaPerturb Δθ₀ H a x_c x H = 0 := by
  rw [gwThetaPerturb_apply, mul_div_cancel_right₀ Real.pi hH, Real.sin_pi, mul_zero, zero_div]

/-- Horizontal reflection symmetry of `gwThetaPerturb` across `x = x_c`. -/
theorem gwThetaPerturb_symm_x (Δθ₀ H a x_c x z : ℝ) :
    gwThetaPerturb Δθ₀ H a x_c (2 * x_c - x) z = gwThetaPerturb Δθ₀ H a x_c x z := by
  rw [gwThetaPerturb_apply, gwThetaPerturb_apply]
  have hsq : (2 * x_c - x - x_c) ^ 2 = (x - x_c) ^ 2 := by ring
  rw [hsq]

/-- At the mid-tropospheric center `(x_c, H / 2)` (`H ≠ 0`), `gwThetaPerturb` equals `Δθ₀`. -/
theorem gwThetaPerturb_peak (Δθ₀ : ℝ) {H : ℝ} (hH : H ≠ 0) (a x_c : ℝ) :
    gwThetaPerturb Δθ₀ H a x_c x_c (H / 2) = Δθ₀ := by
  rw [gwThetaPerturb_apply]
  have harg : Real.pi * (H / 2) / H = Real.pi / 2 := by field_simp [hH]
  rw [harg, Real.sin_pi_div_two]; simp

/-- Strict positivity of `gwThetaPerturb` throughout `0 < z < H` when `0 < Δθ₀` and `a ≠ 0`,
together with strict horizontal decay away from `x = x_c`. -/
theorem gwThetaPerturb_pos_and_decay {Δθ₀ H a : ℝ} (hΔ : 0 < Δθ₀) (ha : a ≠ 0)
    (x_c x : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo 0 H) :
    0 < gwThetaPerturb Δθ₀ H a x_c x z ∧
      (x ≠ x_c → gwThetaPerturb Δθ₀ H a x_c x z < gwThetaPerturb Δθ₀ H a x_c x_c z) := by
  rcases hz with ⟨hz0, hzH⟩
  have hH_pos : 0 < H := lt_trans hz0 hzH
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have harg_lt : Real.pi * z / H < Real.pi :=
    (div_lt_iff₀ hH_pos).mpr (mul_lt_mul_of_pos_left hzH Real.pi_pos)
  have hsin_pos : 0 < Real.sin (Real.pi * z / H) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hz0) hH_pos) harg_lt
  have hnum_pos : 0 < Δθ₀ * Real.sin (Real.pi * z / H) := mul_pos hΔ hsin_pos
  have hfrac_nonneg : 0 ≤ (x - x_c) ^ 2 / a ^ 2 := div_nonneg (sq_nonneg _) (le_of_lt ha2_pos)
  refine ⟨by rw [gwThetaPerturb_apply]; exact div_pos hnum_pos (by linarith), fun hx ↦ ?_⟩
  rw [gwThetaPerturb_apply, gwThetaPerturb_apply]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    div_one]
  have hfrac_pos : 0 < (x - x_c) ^ 2 / a ^ 2 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) ha2_pos
  exact div_lt_self hnum_pos (by linarith)

/-- Concrete benchmark check on `(gwDomainL, gwDomainH, gwDeltaTheta0, gwHalfWidth)`: for every
`x ∈ (0, gwDomainL)` at mid-depth `z = gwDomainH / 2`, the perturbation lies strictly between its
lateral value at `gwDomainL` and its peak `gwDeltaTheta0` at `x = 0`. -/
theorem gwThetaPerturb_benchmark_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 gwDomainL) :
    gwThetaPerturb gwDeltaTheta0 gwDomainH gwHalfWidth 0 gwDomainL (gwDomainH / 2) <
      gwThetaPerturb gwDeltaTheta0 gwDomainH gwHalfWidth 0 x (gwDomainH / 2) ∧
    gwThetaPerturb gwDeltaTheta0 gwDomainH gwHalfWidth 0 x (gwDomainH / 2) < gwDeltaTheta0 := by
  rcases hx with ⟨hx0, hxL⟩
  refine ⟨?_, ?_⟩
  · rw [gwDomainL_eq] at hxL
    rw [gwThetaPerturb_apply, gwThetaPerturb_apply, gwDomainH_eq, gwDeltaTheta0_eq, gwHalfWidth_eq,
      gwDomainL_eq]
    have harg : Real.pi * (10000 / 2) / 10000 = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    have hsq : x ^ 2 < 300000 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hx0]; norm_num; linarith)
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  · have hz : gwDomainH / 2 ∈ Set.Ioo 0 gwDomainH := by norm_num [gwDomainH_eq]
    have hdec := (gwThetaPerturb_pos_and_decay (Δθ₀ := gwDeltaTheta0) (H := gwDomainH)
      (a := gwHalfWidth) (by norm_num [gwDeltaTheta0_eq])
      (by norm_num [gwHalfWidth_eq]) 0 x hz).2 (ne_of_gt hx0)
    rwa [gwThetaPerturb_peak gwDeltaTheta0 (by norm_num [gwDomainH_eq]) gwHalfWidth 0] at hdec

/-- Exponentially stratified background potential temperature `θ̄(z) = θ₀ exp((N² / g) z)`. -/
noncomputable def gwBgTheta (C : MoistGasConstants) (θ₀ N z : ℝ) : ℝ :=
  θ₀ * Real.exp ((N ^ 2 / C.g) * z)
lemma gwBgTheta_def (C : MoistGasConstants) :
    gwBgTheta C = fun θ₀ N z ↦ θ₀ * Real.exp ((N ^ 2 / C.g) * z) := rfl
@[simp, grind =] lemma gwBgTheta_apply (C : MoistGasConstants) (θ₀ N z : ℝ) :
    gwBgTheta C θ₀ N z = θ₀ * Real.exp ((N ^ 2 / C.g) * z) := rfl

/-- Hydrostatically balanced background Exner pressure profile associated with `gwBgTheta`. -/
noncomputable def gwBgExner (C : MoistGasConstants) (θ₀ N : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  1 + (C.g ^ 2 / (C.cpDry * θ₀ * N ^ 2)) * (Real.exp (-(N ^ 2 / C.g) * x 2) - 1)
lemma gwBgExner_def (C : MoistGasConstants) (θ₀ N : ℝ) :
    gwBgExner C θ₀ N = fun x ↦
      1 + (C.g ^ 2 / (C.cpDry * θ₀ * N ^ 2)) * (Real.exp (-(N ^ 2 / C.g) * x 2) - 1) := rfl
@[simp, grind =] lemma gwBgExner_apply (C : MoistGasConstants) (θ₀ N : ℝ) (x : Fin 3 → ℝ) :
    gwBgExner C θ₀ N x =
      1 + (C.g ^ 2 / (C.cpDry * θ₀ * N ^ 2)) * (Real.exp (-(N ^ 2 / C.g) * x 2) - 1) := rfl

/-- Hydrostatically balanced compressible background dry density determined from `gwBgTheta` and
`gwBgExner` via the equation of state. -/
noncomputable def gwBgRho (C : MoistGasConstants) (θ₀ N : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (C.pRef / (C.rDry * gwBgTheta C θ₀ N (x 2))) *
    (gwBgExner C θ₀ N x) ^ ((1 - kappa C) / kappa C)
lemma gwBgRho_def (C : MoistGasConstants) (θ₀ N : ℝ) :
    gwBgRho C θ₀ N = fun x ↦
      (C.pRef / (C.rDry * gwBgTheta C θ₀ N (x 2))) *
        (gwBgExner C θ₀ N x) ^ ((1 - kappa C) / kappa C) := rfl
@[simp, grind =] lemma gwBgRho_apply (C : MoistGasConstants) (θ₀ N : ℝ) (x : Fin 3 → ℝ) :
    gwBgRho C θ₀ N x =
      (C.pRef / (C.rDry * gwBgTheta C θ₀ N (x 2))) *
        (gwBgExner C θ₀ N x) ^ ((1 - kappa C) / kappa C) := rfl

private lemma hasDerivAt_gwBgTheta (C : MoistGasConstants) (θ₀ N z : ℝ) :
    HasDerivAt (gwBgTheta C θ₀ N) (θ₀ * (Real.exp ((N ^ 2 / C.g) * z) * (N ^ 2 / C.g))) z :=
  (((hasDerivAt_id z).const_mul (N ^ 2 / C.g)).congr_deriv (mul_one _)).exp.const_mul θ₀

/-- Exact Brunt–Väisälä stratification identity `(g / θ̄(z)) (dθ̄/dz) = N²` for `θ₀ ≠ 0` and
`g ≠ 0`. -/
theorem gwBgTheta_brunt_vaisala (C : MoistGasConstants) {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0)
    (hg : C.g ≠ 0) (N z : ℝ) :
    (C.g / gwBgTheta C θ₀ N z) * deriv (gwBgTheta C θ₀ N) z = N ^ 2 := by
  rw [(hasDerivAt_gwBgTheta C θ₀ N z).deriv, gwBgTheta_apply]
  have hexp : Real.exp ((N ^ 2 / C.g) * z) ≠ 0 := Real.exp_ne_zero _
  field_simp [hθ₀, hg, hexp]

/-- Convexity lower bound: for physical gas constants `C` and `N ≠ 0`, `gwBgExner` dominates the
isentropic Exner column `hydrostaticExner` everywhere on `ℝ³`. -/
theorem hydrostaticExner_le_gwBgExner (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {N : ℝ} (hN : N ≠ 0) (t : ℝ) (x : Fin 3 → ℝ) :
    hydrostaticExner C t x ≤ gwBgExner C hydrostaticTheta0 N x := by
  rw [hydrostaticExner_apply, gwBgExner_apply]
  have hg_pos : 0 < C.g := IsPhysicalGasConstants.g_pos
  have hcp_pos : 0 < C.cpDry := IsPhysicalGasConstants.cpDry_pos
  have hθ_pos : (0 : ℝ) < hydrostaticTheta0 := by norm_num
  have hcoef_pos : 0 < C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2) :=
    div_pos (sq_pos_of_ne_zero (ne_of_gt hg_pos))
      (mul_pos (mul_pos hcp_pos hθ_pos) (sq_pos_of_ne_zero hN))
  have hexp : -(N ^ 2 / C.g) * x 2 ≤ Real.exp (-(N ^ 2 / C.g) * x 2) - 1 := by
    linarith [Real.add_one_le_exp (-(N ^ 2 / C.g) * x 2)]
  have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hcoef_pos)
  have hident : (C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2)) * (-(N ^ 2 / C.g) * x 2) =
      -(C.g / (C.cpDry * hydrostaticTheta0)) * x 2 := by
    field_simp [ne_of_gt hg_pos, ne_of_gt hcp_pos, ne_of_gt hθ_pos, hN]
  linarith

/-- Strict positivity of `gwBgExner` on `hydrostaticDomain` for every `N ≠ 0`. -/
theorem gwBgExner_pos_on_hydrostaticDomain {N : ℝ} (hN : N ≠ 0)
    {x : Fin 3 → ℝ} (hx : x ∈ hydrostaticDomain) :
    0 < gwBgExner earthGasConstants hydrostaticTheta0 N x :=
  lt_of_lt_of_le (hydrostaticExner_earth_pos 0 hx)
    (hydrostaticExner_le_gwBgExner earthGasConstants hN 0 x)

private lemma hasFDerivAt_comp_proj_two {F : ℝ → ℝ} {F' : ℝ} {x : Fin 3 → ℝ}
    (hF : HasDerivAt F F' (x 2)) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ F (y 2))
      (F' • (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3))) x :=
  hF.comp_hasFDerivAt x (hasFDerivAt_apply (2 : Fin 3) x)

private lemma spatialGrad_comp_proj_two {F : ℝ → ℝ} {F' : ℝ} {x : Fin 3 → ℝ}
    (hF : HasDerivAt F F' (x 2)) :
    spatialGrad (fun y : Fin 3 → ℝ ↦ F (y 2)) x = F' • verticalUnit := by
  ext i
  rw [spatialGrad_apply, spatialPartial_of_hasFDerivAt (hasFDerivAt_comp_proj_two hF) i]
  fin_cases i <;> simp

private lemma horizGrad_comp_proj_two {F : ℝ → ℝ} {F' : ℝ} {x : Fin 3 → ℝ}
    (hF : HasDerivAt F F' (x 2)) :
    horizGrad (fun y : Fin 3 → ℝ ↦ F (y 2)) x = 0 := by
  ext i; rw [horizGrad_apply, spatialGrad_comp_proj_two hF]; fin_cases i <;> simp

/-- Exact steady three-dimensional compressible Euler solution for a uniformly translating,
exponentially stratified hydrostatic Earth atmosphere (`U : ℝ`, `N ≠ 0`, `f = 0`). -/
theorem isDryEulerSolution_gwBg_earth (U : ℝ) {N : ℝ} (hN : N ≠ 0) :
    IsDryEulerSolution earthGasConstants 0 hydrostaticDomain
      (fun _ _ ↦ ![U, 0, 0])
      (fun _ x ↦ gwBgRho earthGasConstants hydrostaticTheta0 N x)
      (fun _ x ↦ gwBgTheta earthGasConstants hydrostaticTheta0 N (x 2))
      (fun _ x ↦ gwBgExner earthGasConstants hydrostaticTheta0 N x) := by
  rw [isDryEulerSolution_iff]
  intro t x hx
  set C := earthGasConstants
  have hExner_pos : 0 < gwBgExner C hydrostaticTheta0 N x :=
    gwBgExner_pos_on_hydrostaticDomain hN hx
  have hθ_pos : 0 < gwBgTheta C hydrostaticTheta0 N (x 2) :=
    gwBgTheta_apply C hydrostaticTheta0 N (x 2) ▸ mul_pos (by norm_num) (Real.exp_pos _)
  have hθ_1d := hasDerivAt_gwBgTheta C hydrostaticTheta0 N (x 2)
  have hEx_1d : HasDerivAt
      (fun z : ℝ ↦ 1 + (C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2)) *
        (Real.exp (-(N ^ 2 / C.g) * z) - 1))
      ((C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2)) *
        (Real.exp (-(N ^ 2 / C.g) * x 2) * (-(N ^ 2 / C.g)))) (x 2) := by
    have hlin : HasDerivAt (fun z : ℝ ↦ -(N ^ 2 / C.g) * z) (-(N ^ 2 / C.g)) (x 2) :=
      ((hasDerivAt_id (x 2)).const_mul (-(N ^ 2 / C.g))).congr_deriv (mul_one _)
    exact ((hasDerivAt_const (x 2) (1 : ℝ)).add
      ((hlin.exp.sub_const (1 : ℝ)).const_mul _)).congr_deriv (zero_add _)
  have hρ_1d : DifferentiableAt ℝ
      (fun z : ℝ ↦ (C.pRef / (C.rDry * gwBgTheta C hydrostaticTheta0 N z)) *
        (1 + (C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2)) *
          (Real.exp (-(N ^ 2 / C.g) * z) - 1)) ^ ((1 - kappa C) / kappa C)) (x 2) :=
    ((differentiableAt_const C.pRef).div (hθ_1d.differentiableAt.const_mul C.rDry)
      (mul_ne_zero (by norm_num [C]) (ne_of_gt hθ_pos))).mul
      (hEx_1d.differentiableAt.rpow_const (Or.inl (ne_of_gt hExner_pos)))
  have hρ_pos : 0 < gwBgRho C hydrostaticTheta0 N x := by
    rw [gwBgRho_apply]
    exact mul_pos (div_pos (by norm_num [C]) (mul_pos (by norm_num [C]) hθ_pos))
      (Real.rpow_pos_of_pos hExner_pos _)
  have hconst_grad : ∀ c : ℝ, spatialGrad (fun _ : Fin 3 → ℝ ↦ c) x = 0 := fun c ↦ by ext i; simp
  have hu_adv : vecAdvect (![U, 0, 0]) (fun _ : Fin 3 → ℝ ↦ ![U, 0, 0]) x = 0 := by
    ext i; rw [vecAdvect_apply, hconst_grad, dotProduct_zero, Pi.zero_apply]
  have hu_div : spatialDiv (fun _ : Fin 3 → ℝ ↦ (![U, 0, 0] : Fin 3 → ℝ)) x = 0 := by
    simp [spatialDiv_apply]
  have hu_vert : vertVec (![U, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> simp
  have hmom : vecTimePartial (fun _ _ ↦ (![U, 0, 0] : Fin 3 → ℝ)) t x +
      vecAdvect (![U, 0, 0]) (fun _ ↦ ![U, 0, 0]) x + coriolisVec 0 (![U, 0, 0]) +
      (C.cpDry * gwBgTheta C hydrostaticTheta0 N (x 2)) •
        spatialGrad (gwBgExner C hydrostaticTheta0 N) x + C.g • verticalUnit = 0 := by
    have hgradEx : spatialGrad (gwBgExner C hydrostaticTheta0 N) x =
        ((C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2)) *
          (Real.exp (-(N ^ 2 / C.g) * x 2) * (-(N ^ 2 / C.g)))) • verticalUnit :=
      spatialGrad_comp_proj_two hEx_1d
    have hexp_cancel : Real.exp ((N ^ 2 / C.g) * x 2) * Real.exp (-(N ^ 2 / C.g) * x 2) = 1 := by
      rw [← Real.exp_add]
      have hsum : (N ^ 2 / C.g) * x 2 + -(N ^ 2 / C.g) * x 2 = 0 := by ring
      rw [hsum, Real.exp_zero]
    have hbalance : (C.cpDry * gwBgTheta C hydrostaticTheta0 N (x 2)) *
        ((C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2)) *
          (Real.exp (-(N ^ 2 / C.g) * x 2) * (-(N ^ 2 / C.g)))) + C.g = 0 := by
      rw [gwBgTheta_apply]
      have hrew : (C.cpDry * (hydrostaticTheta0 * Real.exp ((N ^ 2 / C.g) * x 2))) *
          ((C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2)) *
            (Real.exp (-(N ^ 2 / C.g) * x 2) * (-(N ^ 2 / C.g)))) =
          (Real.exp ((N ^ 2 / C.g) * x 2) * Real.exp (-(N ^ 2 / C.g) * x 2)) *
            ((C.cpDry * hydrostaticTheta0) *
              ((C.g ^ 2 / (C.cpDry * hydrostaticTheta0 * N ^ 2)) * (-(N ^ 2 / C.g)))) := by ring
      rw [hrew, hexp_cancel, one_mul]
      field_simp [show C.g ≠ 0 by norm_num [C], show C.cpDry ≠ 0 by norm_num [C],
        show hydrostaticTheta0 ≠ 0 by norm_num, hN]
      ring
    rw [hgradEx, smul_smul, hu_adv, coriolisVec_zero_left]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply, vecTimePartial_apply, deriv_const, zero_add,
      Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> [simp; simp; simpa using hbalance]
  have heos : gwBgExner C hydrostaticTheta0 N x =
      exnerOfState C (gwBgRho C hydrostaticTheta0 N x) (gwBgTheta C hydrostaticTheta0 N (x 2)) := by
    rw [exnerOfState_apply, gwBgRho_apply]
    have hcancel : (C.pRef / (C.rDry * gwBgTheta C hydrostaticTheta0 N (x 2))) *
        (gwBgExner C hydrostaticTheta0 N x) ^ ((1 - kappa C) / kappa C) *
        C.rDry * gwBgTheta C hydrostaticTheta0 N (x 2) / C.pRef =
        (gwBgExner C hydrostaticTheta0 N x) ^ ((1 - kappa C) / kappa C) := by
      field_simp [show C.rDry ≠ 0 by norm_num [C], show C.pRef ≠ 0 by norm_num [C], ne_of_gt hθ_pos]
    rw [hcancel, ← Real.rpow_mul (le_of_lt hExner_pos),
      show ((1 - kappa C) / kappa C) * (kappa C / (1 - kappa C)) = 1 by norm_num [C],
      Real.rpow_one]
  refine ⟨fun _ ↦ differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    fun _ ↦ differentiableAt_const _, (hasFDerivAt_comp_proj_two hρ_1d.hasDerivAt).differentiableAt,
    (hasFDerivAt_comp_proj_two hθ_1d).differentiableAt,
    (hasFDerivAt_comp_proj_two hEx_1d).differentiableAt, hρ_pos, hθ_pos, hmom, ?_, ?_, heos⟩
  · have hhrho : horizGrad (gwBgRho C hydrostaticTheta0 N) x = 0 :=
      horizGrad_comp_proj_two hρ_1d.hasDerivAt
    rw [hu_div, hhrho, hu_vert]; simp
  · have hhtheta : horizGrad (fun y ↦ gwBgTheta C hydrostaticTheta0 N (y 2)) x = 0 :=
      horizGrad_comp_proj_two hθ_1d
    rw [hhtheta, hu_vert]; simp

/-- Concrete Skamarock–Klemp benchmark instantiation (`U = 20 m s⁻¹`, `N = 0.01 s⁻¹`). -/
theorem isDryEulerSolution_skamarock_klemp :
    IsDryEulerSolution earthGasConstants 0 hydrostaticDomain
      (fun _ _ ↦ ![gwMeanWind, 0, 0])
      (fun _ x ↦ gwBgRho earthGasConstants hydrostaticTheta0 gwBuoyancyFreq x)
      (fun _ x ↦ gwBgTheta earthGasConstants hydrostaticTheta0 gwBuoyancyFreq (x 2))
      (fun _ x ↦ gwBgExner earthGasConstants hydrostaticTheta0 gwBuoyancyFreq x) :=
  isDryEulerSolution_gwBg_earth gwMeanWind (by norm_num [gwBuoyancyFreq_eq])

/-- Reference high-resolution time step `Δt_true = 0.15 s` in the gravity-wave convergence study. -/
noncomputable def gwDtTrue : ℝ := 0.15
lemma gwDtTrue_def : gwDtTrue = 0.15 := rfl
@[simp, grind =] lemma gwDtTrue_eq : gwDtTrue = 0.15 := rfl

/-- Horizontal grid spacing sequence `[1250, 625, 312.5] m` for the `p = 1` convergence family. -/
noncomputable def gwDxP1 : Fin 3 → ℝ := ![1250, 625, 312.5]
lemma gwDxP1_def : gwDxP1 = ![1250, 625, 312.5] := rfl
@[simp, grind =] lemma gwDxP1_zero : gwDxP1 0 = 1250 := rfl
@[simp, grind =] lemma gwDxP1_one : gwDxP1 1 = 625 := rfl
@[simp, grind =] lemma gwDxP1_two : gwDxP1 2 = 312.5 := rfl

/-- Time step sequence `[3.75, 1.875, 0.9375] s` for the `p = 1` convergence family. -/
noncomputable def gwDtP1 : Fin 3 → ℝ := ![3.75, 1.875, 0.9375]
lemma gwDtP1_def : gwDtP1 = ![3.75, 1.875, 0.9375] := rfl
@[simp, grind =] lemma gwDtP1_zero : gwDtP1 0 = 3.75 := rfl
@[simp, grind =] lemma gwDtP1_one : gwDtP1 1 = 1.875 := rfl
@[simp, grind =] lemma gwDtP1_two : gwDtP1 2 = 0.9375 := rfl

/-- Reference horizontal spacing `Δx_true = 50 m` for the `p = 1` convergence family. -/
def gwDxTrueP1 : ℝ := 50
lemma gwDxTrueP1_def : gwDxTrueP1 = 50 := rfl
@[simp, grind =] lemma gwDxTrueP1_eq : gwDxTrueP1 = 50 := rfl

/-- Horizontal grid spacing sequence `[5000, 2500, 1250] m` for the `p = 3` convergence family. -/
def gwDxP3 : Fin 3 → ℝ := ![5000, 2500, 1250]
lemma gwDxP3_def : gwDxP3 = ![5000, 2500, 1250] := rfl
@[simp, grind =] lemma gwDxP3_zero : gwDxP3 0 = 5000 := rfl
@[simp, grind =] lemma gwDxP3_one : gwDxP3 1 = 2500 := rfl
@[simp, grind =] lemma gwDxP3_two : gwDxP3 2 = 1250 := rfl

/-- Time step sequence `[3.75, 1.875, 0.9375] s` for the `p = 3` convergence family. -/
noncomputable def gwDtP3 : Fin 3 → ℝ := ![3.75, 1.875, 0.9375]
lemma gwDtP3_def : gwDtP3 = ![3.75, 1.875, 0.9375] := rfl
@[simp, grind =] lemma gwDtP3_zero : gwDtP3 0 = 3.75 := rfl
@[simp, grind =] lemma gwDtP3_one : gwDtP3 1 = 1.875 := rfl
@[simp, grind =] lemma gwDtP3_two : gwDtP3 2 = 0.9375 := rfl

/-- Reference horizontal spacing `Δx_true = 200 m` for the `p = 3` convergence family. -/
def gwDxTrueP3 : ℝ := 200
lemma gwDxTrueP3_def : gwDxTrueP3 = 200 := rfl
@[simp, grind =] lemma gwDxTrueP3_eq : gwDxTrueP3 = 200 := rfl

/-- Horizontal grid spacing sequence `[10000, 5000, 2500] m` for the `p = 5` convergence family. -/
def gwDxP5 : Fin 3 → ℝ := ![10000, 5000, 2500]
lemma gwDxP5_def : gwDxP5 = ![10000, 5000, 2500] := rfl
@[simp, grind =] lemma gwDxP5_zero : gwDxP5 0 = 10000 := rfl
@[simp, grind =] lemma gwDxP5_one : gwDxP5 1 = 5000 := rfl
@[simp, grind =] lemma gwDxP5_two : gwDxP5 2 = 2500 := rfl

/-- Time step sequence `[1.875, 0.9375, 0.46875] s` for the `p = 5` convergence family. -/
noncomputable def gwDtP5 : Fin 3 → ℝ := ![1.875, 0.9375, 0.46875]
lemma gwDtP5_def : gwDtP5 = ![1.875, 0.9375, 0.46875] := rfl
@[simp, grind =] lemma gwDtP5_zero : gwDtP5 0 = 1.875 := rfl
@[simp, grind =] lemma gwDtP5_one : gwDtP5 1 = 0.9375 := rfl
@[simp, grind =] lemma gwDtP5_two : gwDtP5 2 = 0.46875 := rfl

/-- Reference horizontal spacing `Δx_true = 800 m` for the `p = 5` convergence family. -/
def gwDxTrueP5 : ℝ := 800
lemma gwDxTrueP5_def : gwDxTrueP5 = 800 := rfl
@[simp, grind =] lemma gwDxTrueP5_eq : gwDxTrueP5 = 800 := rfl

/-- Exact dyadic spatial and temporal refinement (`Δx_{j+1} = Δx_j / 2`, `Δt_{j+1} = Δt_j / 2`)
across `p = 1, 3, 5`, with each reference spacing strictly finer than the finest test mesh. -/
theorem gw_table_dyadic_refinement :
    (∀ j : Fin 2, gwDxP1 j.succ = gwDxP1 j.castSucc / 2 ∧
      gwDtP1 j.succ = gwDtP1 j.castSucc / 2 ∧
      gwDxP3 j.succ = gwDxP3 j.castSucc / 2 ∧
      gwDtP3 j.succ = gwDtP3 j.castSucc / 2 ∧
      gwDxP5 j.succ = gwDxP5 j.castSucc / 2 ∧
      gwDtP5 j.succ = gwDtP5 j.castSucc / 2) ∧
    gwDxTrueP1 < gwDxP1 2 ∧ gwDxTrueP3 < gwDxP3 2 ∧ gwDxTrueP5 < gwDxP5 2 ∧
    gwDtTrue < gwDtP5 2 := by
  refine ⟨fun j ↦ ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  fin_cases j <;> norm_num

/-- Constant advective CFL number `U Δt / Δx = 3 / 50 = 0.06` across all `p = 1` levels, together
with `3 / 200` (`p = 3`) and `3 / 800` (`p = 5`). -/
theorem gw_p1_cfl_const (i : Fin 3) :
    gwMeanWind * gwDtP1 i / gwDxP1 i = 3 / 50 ∧
      gwMeanWind * gwDtP3 i / gwDxP3 i = 3 / 200 ∧
      gwMeanWind * gwDtP5 i / gwDxP5 i = 3 / 800 := by
  fin_cases i <;> norm_num

/-! ### 3. Bryan–Fritsch Moist Rising Bubble -/

/-- Compactly supported squared-cosine virtual dry potential temperature perturbation
`ΔΘ cos²(π r / (2 r_c))` for `r = √((x - x_c)² + (z - z_c)²) ≤ r_c` and `0` outside. -/
noncomputable def bubbleThetaPerturb (ΔΘ r_c x_c z_c x z : ℝ) : ℝ :=
  let r := Real.sqrt ((x - x_c) ^ 2 + (z - z_c) ^ 2)
  if r ≤ r_c then ΔΘ * Real.cos (Real.pi * r / (2 * r_c)) ^ 2 else 0
lemma bubbleThetaPerturb_def :
    bubbleThetaPerturb = fun ΔΘ r_c x_c z_c x z ↦
      let r := Real.sqrt ((x - x_c) ^ 2 + (z - z_c) ^ 2)
      if r ≤ r_c then ΔΘ * Real.cos (Real.pi * r / (2 * r_c)) ^ 2 else 0 := rfl
@[simp, grind =] lemma bubbleThetaPerturb_apply (ΔΘ r_c x_c z_c x z : ℝ) :
    bubbleThetaPerturb ΔΘ r_c x_c z_c x z =
      if Real.sqrt ((x - x_c) ^ 2 + (z - z_c) ^ 2) ≤ r_c then
        ΔΘ * Real.cos (Real.pi * Real.sqrt ((x - x_c) ^ 2 + (z - z_c) ^ 2) / (2 * r_c)) ^ 2
      else 0 := rfl

/-- Perturbed virtual dry potential temperature `θ_{vd} = θ̄_{vd} (1 + θ'_{vd} / 300)`. -/
noncomputable def bubbleThetaVd (θBar θPerturb : ℝ) : ℝ := θBar * (1 + θPerturb / 300)
lemma bubbleThetaVd_def : bubbleThetaVd = fun θBar θPerturb ↦ θBar * (1 + θPerturb / 300) := rfl
@[simp, grind =] lemma bubbleThetaVd_apply (θBar θPerturb : ℝ) :
    bubbleThetaVd θBar θPerturb = θBar * (1 + θPerturb / 300) := rfl

/-- Adjusted dry density `ρ = ρ̄ / (1 + θ'_{vd} / 300)` preserving Exner pressure. -/
noncomputable def bubbleAdjustedRho (ρBar θPerturb : ℝ) : ℝ := ρBar / (1 + θPerturb / 300)
lemma bubbleAdjustedRho_def :
    bubbleAdjustedRho = fun ρBar θPerturb ↦ ρBar / (1 + θPerturb / 300) := rfl
@[simp, grind =] lemma bubbleAdjustedRho_apply (ρBar θPerturb : ℝ) :
    bubbleAdjustedRho ρBar θPerturb = ρBar / (1 + θPerturb / 300) := rfl

/-- Horizontal reflection symmetry of `bubbleThetaPerturb` across `x = x_c`. -/
theorem bubbleThetaPerturb_symm_x (ΔΘ r_c x_c z_c x z : ℝ) :
    bubbleThetaPerturb ΔΘ r_c x_c z_c (2 * x_c - x) z = bubbleThetaPerturb ΔΘ r_c x_c z_c x z := by
  rw [bubbleThetaPerturb_apply, bubbleThetaPerturb_apply]
  have hsq : (2 * x_c - x - x_c) ^ 2 = (x - x_c) ^ 2 := by ring
  rw [hsq]

/-- At the bubble center `(x_c, z_c)`, `bubbleThetaPerturb` equals `ΔΘ` whenever `0 ≤ r_c`. -/
theorem bubbleThetaPerturb_center (ΔΘ : ℝ) {r_c : ℝ} (hrc : 0 ≤ r_c) (x_c z_c : ℝ) :
    bubbleThetaPerturb ΔΘ r_c x_c z_c x_c z_c = ΔΘ := by
  rw [bubbleThetaPerturb_apply]; simp [hrc]

/-- Along the bubble boundary `√((x - x_c)² + (z - z_c)²) = r_c` (`0 < r_c`), `bubbleThetaPerturb`
vanishes continuously. -/
theorem bubbleThetaPerturb_boundary (ΔΘ : ℝ) {r_c : ℝ} (hrc : 0 < r_c)
    {x_c z_c x z : ℝ} (hr : Real.sqrt ((x - x_c) ^ 2 + (z - z_c) ^ 2) = r_c) :
    bubbleThetaPerturb ΔΘ r_c x_c z_c x z = 0 := by
  rw [bubbleThetaPerturb_apply, hr]
  split_ifs with h
  · have harg : Real.pi * r_c / (2 * r_c) = Real.pi / 2 := by field_simp [ne_of_gt hrc]
    rw [harg, Real.cos_pi_div_two]; ring
  · exact absurd le_rfl h

/-- Radial `C¹`-smoothness at `r = r_c`: for `0 < r_c`, the radial derivative of
`r ↦ ΔΘ cos²(π r / (2 r_c))` vanishes at `r = r_c`. -/
theorem bubbleThetaPerturb_radial_deriv_boundary (ΔΘ : ℝ) {r_c : ℝ} (hrc : 0 < r_c) :
    deriv (fun r ↦ ΔΘ * Real.cos (Real.pi * r / (2 * r_c)) ^ 2) r_c = 0 := by
  let g : ℝ → ℝ := fun r ↦ Real.cos (Real.pi * r / (2 * r_c))
  have hg_diff : DifferentiableAt ℝ g r_c := by
    change DifferentiableAt ℝ (fun r ↦ Real.cos (Real.pi * r / (2 * r_c))) r_c; fun_prop
  have hg_val : g r_c = 0 := by
    change Real.cos (Real.pi * r_c / (2 * r_c)) = 0
    have harg : Real.pi * r_c / (2 * r_c) = Real.pi / 2 := by field_simp [ne_of_gt hrc]
    rw [harg, Real.cos_pi_div_two]
  have hsq_eq : (fun r ↦ ΔΘ * Real.cos (Real.pi * r / (2 * r_c)) ^ 2) =
      fun r ↦ ΔΘ * (g r * g r) := by ext r; simp [g, sq]
  have hd : HasDerivAt (fun r ↦ ΔΘ * (g r * g r))
      (ΔΘ * (deriv g r_c * g r_c + g r_c * deriv g r_c)) r_c :=
    (hg_diff.hasDerivAt.mul hg_diff.hasDerivAt).const_mul ΔΘ
  rw [hsq_eq, hd.deriv, hg_val]; ring

/-- Strict positivity `0 < bubbleThetaPerturb` inside `√((x - x_c)² + (z - z_c)²) < r_c` for
`0 < ΔΘ`. -/
theorem bubbleThetaPerturb_pos_of_lt {ΔΘ r_c x_c z_c x z : ℝ} (hΔ : 0 < ΔΘ)
    (hr : Real.sqrt ((x - x_c) ^ 2 + (z - z_c) ^ 2) < r_c) :
    0 < bubbleThetaPerturb ΔΘ r_c x_c z_c x z := by
  set r := Real.sqrt ((x - x_c) ^ 2 + (z - z_c) ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hrc_pos : 0 < r_c := lt_of_le_of_lt hr_nonneg hr
  rw [bubbleThetaPerturb_apply]
  split_ifs with hle
  · have harg_nonneg : 0 ≤ Real.pi * r / (2 * r_c) :=
      div_nonneg (mul_nonneg (le_of_lt Real.pi_pos) hr_nonneg) (by linarith)
    have harg_lt : Real.pi * r / (2 * r_c) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos]
    exact mul_pos hΔ (sq_pos_of_pos
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩))
  · exact absurd (le_of_lt hr) hle

/-- Unchanged-pressure density adjustment: for `ρBar > 0`, `θBar > 0`, and `θPerturb > -300`,
`bubbleAdjustedRho` preserves `exnerOfState` and strictly reduces density when `θPerturb > 0`. -/
theorem exnerOfState_bubbleAdjustedRho (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {ρBar θBar θPerturb : ℝ} (hρBar : 0 < ρBar) (hθBar : 0 < θBar) (hPert : -300 < θPerturb) :
    exnerOfState C (bubbleAdjustedRho ρBar θPerturb) (bubbleThetaVd θBar θPerturb) =
      exnerOfState C ρBar θBar ∧
      (0 < θPerturb → bubbleAdjustedRho ρBar θPerturb < ρBar) := by
  have hfac_pos : 0 < 1 + θPerturb / 300 := by linarith
  have h300_ne : 300 + θPerturb ≠ 0 := by linarith
  have hρ_pos : 0 < bubbleAdjustedRho ρBar θPerturb :=
    bubbleAdjustedRho_apply ρBar θPerturb ▸ div_pos hρBar hfac_pos
  have hθ_pos : 0 < bubbleThetaVd θBar θPerturb :=
    bubbleThetaVd_apply θBar θPerturb ▸ mul_pos hθBar hfac_pos
  have hprod : bubbleAdjustedRho ρBar θPerturb * bubbleThetaVd θBar θPerturb = ρBar * θBar := by
    rw [bubbleAdjustedRho_apply, bubbleThetaVd_apply]; field_simp [h300_ne]
  refine ⟨(exnerOfState_eq_iff C hρ_pos hθ_pos hρBar hθBar).mpr hprod, fun hpos ↦ ?_⟩
  rw [bubbleAdjustedRho_apply]; exact div_lt_self hρBar (by linarith)

/-- Exact initial vertical buoyancy acceleration `-eulerFastMom ... 2 = g (θPerturb / 300)` on any
resting (`u = 0`), Coriolis-free (`f = 0`) hydrostatically balanced moist column. -/
theorem bubble_upward_buoyancy_accel (C : MoistGasConstants)
    (θBar θPerturb m_v m_c exnerBar : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ)
    (hHydro : (C.cpDry * θBar t x / (1 + totalMoisture (m_v t x) (m_c t x))) *
        spatialPartial 2 (exnerBar t) x + C.g = 0) :
    -eulerFastMom C 0 (fun _ _ ↦ 0)
        (fun s y ↦ bubbleThetaVd (θBar s y) (θPerturb s y)) m_v m_c exnerBar t x 2 =
      C.g * (θPerturb t x / 300) := by
  rw [eulerFastMom_apply, coriolisVec_zero_left, Pi.zero_apply, zero_add, spatialGrad_apply,
    verticalUnit_two, mul_one, bubbleThetaVd_apply]
  have hsplit : C.cpDry * (θBar t x * (1 + θPerturb t x / 300)) /
      (1 + totalMoisture (m_v t x) (m_c t x)) * spatialPartial 2 (exnerBar t) x =
      (1 + θPerturb t x / 300) * ((C.cpDry * θBar t x /
        (1 + totalMoisture (m_v t x) (m_c t x))) * spatialPartial 2 (exnerBar t) x) := by ring
  rw [hsplit, eq_neg_of_add_eq_zero_left hHydro]; ring

/-- Strict upward buoyancy `-eulerFastMom ... 2 > 0` strictly inside the moist thermal bubble. -/
theorem bubble_upward_buoyancy_accel_pos (C : MoistGasConstants) [IsPhysicalGasConstants C]
    {ΔΘ r_c x_c z_c : ℝ} (hΔ : 0 < ΔΘ)
    (θBar m_v m_c exnerBar : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) {x : Fin 3 → ℝ}
    (hr : Real.sqrt ((x 0 - x_c) ^ 2 + (x 2 - z_c) ^ 2) < r_c)
    (hHydro : (C.cpDry * θBar t x / (1 + totalMoisture (m_v t x) (m_c t x))) *
        spatialPartial 2 (exnerBar t) x + C.g = 0) :
    0 < -eulerFastMom C 0 (fun _ _ ↦ 0)
        (fun s y ↦ bubbleThetaVd (θBar s y)
          (bubbleThetaPerturb ΔΘ r_c x_c z_c (y 0) (y 2))) m_v m_c exnerBar t x 2 := by
  rw [bubble_upward_buoyancy_accel C θBar
    (fun _ y ↦ bubbleThetaPerturb ΔΘ r_c x_c z_c (y 0) (y 2)) m_v m_c exnerBar t x hHydro]
  have hpert_pos : 0 < bubbleThetaPerturb ΔΘ r_c x_c z_c (x 0) (x 2) :=
    bubbleThetaPerturb_pos_of_lt hΔ hr
  have hg_pos : 0 < C.g := IsPhysicalGasConstants.g_pos
  positivity

/-! ### 4. Ullrich–Reed–Jablonowski Baroclinic Wave and Source Discrepancies -/

/-- Meridional profile function `y - L_y / 2 - (L_y / (2π)) sin(2π y / L_y)`. -/
noncomputable def urjMeridionalY (L_y y : ℝ) : ℝ :=
  y - L_y / 2 - (L_y / (2 * Real.pi)) * Real.sin (2 * Real.pi * y / L_y)
lemma urjMeridionalY_def :
    urjMeridionalY = fun L_y y ↦
      y - L_y / 2 - (L_y / (2 * Real.pi)) * Real.sin (2 * Real.pi * y / L_y) := rfl
@[simp, grind =] lemma urjMeridionalY_apply (L_y y : ℝ) :
    urjMeridionalY L_y y =
      y - L_y / 2 - (L_y / (2 * Real.pi)) * Real.sin (2 * Real.pi * y / L_y) := rfl

/-- At the channel centerline `y = L_y / 2` (`L_y ≠ 0`), `urjMeridionalY` vanishes. -/
theorem urjMeridionalY_half {L_y : ℝ} (hLy : L_y ≠ 0) :
    urjMeridionalY L_y (L_y / 2) = 0 := by
  rw [urjMeridionalY_apply]
  have harg : 2 * Real.pi * (L_y / 2) / L_y = Real.pi := by field_simp [hLy]
  rw [harg, Real.sin_pi]; ring

private lemma hasDerivAt_urjMeridionalY {L_y : ℝ} (hLy : L_y ≠ 0) (y : ℝ) :
    HasDerivAt (urjMeridionalY L_y) (2 * Real.sin (Real.pi * y / L_y) ^ 2) y := by
  have hlin : HasDerivAt (fun y' : ℝ ↦ 2 * Real.pi * y' / L_y) (2 * Real.pi / L_y) y := by
    have hrew : (fun y' : ℝ ↦ 2 * Real.pi * y' / L_y) = fun y' ↦ (2 * Real.pi / L_y) * y' := by
      ext y'; ring
    rw [hrew]
    exact ((hasDerivAt_id y).const_mul (2 * Real.pi / L_y)).congr_deriv (mul_one _)
  refine (((hasDerivAt_id y).sub_const (L_y / 2)).sub
    (hlin.sin.const_mul (L_y / (2 * Real.pi)))).congr_deriv ?_
  have hcancel : (L_y / (2 * Real.pi)) * (Real.cos (2 * Real.pi * y / L_y) * (2 * Real.pi / L_y)) =
      Real.cos (2 * Real.pi * y / L_y) := by field_simp [hLy, ne_of_gt Real.pi_pos]
  rw [hcancel]
  have hdouble : 2 * Real.pi * y / L_y = (Real.pi * y / L_y) + (Real.pi * y / L_y) := by ring
  rw [hdouble, Real.cos_add]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * y / L_y)]

/-- Meridional derivative identity `∂_y (urjMeridionalY L_y y) = 2 sin²(π y / L_y)` for `L_y ≠ 0`.
-/
theorem deriv_urjMeridionalY {L_y : ℝ} (hLy : L_y ≠ 0) (y : ℝ) :
    deriv (urjMeridionalY L_y) y = 2 * Real.sin (Real.pi * y / L_y) ^ 2 :=
  (hasDerivAt_urjMeridionalY hLy y).deriv

/-- Analytical mid-latitude zonal jet wind profile in pressure coordinate `η`. -/
noncomputable def urjZonalWind (u_0 L_y b y η : ℝ) : ℝ :=
  -u_0 * Real.sin (Real.pi * y / L_y) ^ 2 * Real.log η * Real.exp (-(Real.log η / b) ^ 2)
lemma urjZonalWind_def :
    urjZonalWind = fun u_0 L_y b y η ↦
      -u_0 * Real.sin (Real.pi * y / L_y) ^ 2 * Real.log η *
        Real.exp (-(Real.log η / b) ^ 2) := rfl
@[simp, grind =] lemma urjZonalWind_apply (u_0 L_y b y η : ℝ) :
    urjZonalWind u_0 L_y b y η =
      -u_0 * Real.sin (Real.pi * y / L_y) ^ 2 * Real.log η *
        Real.exp (-(Real.log η / b) ^ 2) := rfl

/-- Background temperature profile as printed in the source manuscript with vertical factor
`(2 / b²) (ln η)²` in place of `(2 / b²) (ln η)² - 1`. -/
noncomputable def urjTempPaper (T_0 g rDry Γ f_0 u_0 L_y b y η : ℝ) : ℝ :=
  T_0 * η ^ (rDry * Γ / g) +
    (f_0 * u_0 / (2 * rDry)) * urjMeridionalY L_y y *
      ((2 / b ^ 2) * Real.log η ^ 2) * Real.exp (-(Real.log η / b) ^ 2)
lemma urjTempPaper_def :
    urjTempPaper = fun T_0 g rDry Γ f_0 u_0 L_y b y η ↦
      T_0 * η ^ (rDry * Γ / g) + (f_0 * u_0 / (2 * rDry)) * urjMeridionalY L_y y *
        ((2 / b ^ 2) * Real.log η ^ 2) * Real.exp (-(Real.log η / b) ^ 2) := rfl
@[simp, grind =] lemma urjTempPaper_apply (T_0 g rDry Γ f_0 u_0 L_y b y η : ℝ) :
    urjTempPaper T_0 g rDry Γ f_0 u_0 L_y b y η =
      T_0 * η ^ (rDry * Γ / g) + (f_0 * u_0 / (2 * rDry)) * urjMeridionalY L_y y *
        ((2 / b ^ 2) * Real.log η ^ 2) * Real.exp (-(Real.log η / b) ^ 2) := rfl

/-- Repaired background temperature profile (Ullrich, Reed, and Jablonowski, 2015, Eq. 11) with
vertical factor `(2 / b²) (ln η)² - 1` restoring exact hydrostatic and thermal wind balance. -/
noncomputable def urjTempRepaired (T_0 g rDry Γ f_0 u_0 L_y b y η : ℝ) : ℝ :=
  T_0 * η ^ (rDry * Γ / g) +
    (f_0 * u_0 / (2 * rDry)) * urjMeridionalY L_y y *
      ((2 / b ^ 2) * Real.log η ^ 2 - 1) * Real.exp (-(Real.log η / b) ^ 2)
lemma urjTempRepaired_def :
    urjTempRepaired = fun T_0 g rDry Γ f_0 u_0 L_y b y η ↦
      T_0 * η ^ (rDry * Γ / g) + (f_0 * u_0 / (2 * rDry)) * urjMeridionalY L_y y *
        ((2 / b ^ 2) * Real.log η ^ 2 - 1) * Real.exp (-(Real.log η / b) ^ 2) := rfl
@[simp, grind =] lemma urjTempRepaired_apply (T_0 g rDry Γ f_0 u_0 L_y b y η : ℝ) :
    urjTempRepaired T_0 g rDry Γ f_0 u_0 L_y b y η =
      T_0 * η ^ (rDry * Γ / g) + (f_0 * u_0 / (2 * rDry)) * urjMeridionalY L_y y *
        ((2 / b ^ 2) * Real.log η ^ 2 - 1) * Real.exp (-(Real.log η / b) ^ 2) := rfl

/-- Analytical background geopotential field `Φ(y, η)` in pressure coordinate `η`. -/
noncomputable def urjGeopotential (T_0 g rDry Γ f_0 u_0 L_y b y η : ℝ) : ℝ :=
  (T_0 * g / Γ) * (1 - η ^ (rDry * Γ / g)) +
    (f_0 * u_0 / 2) * urjMeridionalY L_y y * Real.log η * Real.exp (-(Real.log η / b) ^ 2)
lemma urjGeopotential_def :
    urjGeopotential = fun T_0 g rDry Γ f_0 u_0 L_y b y η ↦
      (T_0 * g / Γ) * (1 - η ^ (rDry * Γ / g)) +
        (f_0 * u_0 / 2) * urjMeridionalY L_y y * Real.log η *
          Real.exp (-(Real.log η / b) ^ 2) := rfl
@[simp, grind =] lemma urjGeopotential_apply (T_0 g rDry Γ f_0 u_0 L_y b y η : ℝ) :
    urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y η =
      (T_0 * g / Γ) * (1 - η ^ (rDry * Γ / g)) +
        (f_0 * u_0 / 2) * urjMeridionalY L_y y * Real.log η *
          Real.exp (-(Real.log η / b) ^ 2) := rfl

/-- At the surface pressure coordinate `η = 1`, `urjGeopotential` vanishes identically. -/
theorem urjGeopotential_one (T_0 g rDry Γ f_0 u_0 L_y b y : ℝ) :
    urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y 1 = 0 := by simp [urjGeopotential_apply]

/-- Exact geostrophic balance `∂_y Φ(y, η) = -f₀ u(y, η)` for every `η` and `L_y ≠ 0`. -/
theorem urjGeopotential_geostrophic_balance (T_0 g rDry Γ f_0 u_0 : ℝ) {L_y : ℝ} (hLy : L_y ≠ 0)
    (b y η : ℝ) :
    deriv (fun y' ↦ urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y' η) y =
      -f_0 * urjZonalWind u_0 L_y b y η := by
  have hrew : (fun y' ↦ urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y' η) =
      fun y' ↦ (T_0 * g / Γ) * (1 - η ^ (rDry * Γ / g)) +
        ((f_0 * u_0 / 2) * Real.log η * Real.exp (-(Real.log η / b) ^ 2)) *
          urjMeridionalY L_y y' := by ext y'; rw [urjGeopotential_apply]; ring
  have hd : HasDerivAt
      (fun y' ↦ (T_0 * g / Γ) * (1 - η ^ (rDry * Γ / g)) +
        ((f_0 * u_0 / 2) * Real.log η * Real.exp (-(Real.log η / b) ^ 2)) *
          urjMeridionalY L_y y')
      (0 + ((f_0 * u_0 / 2) * Real.log η * Real.exp (-(Real.log η / b) ^ 2)) *
        (2 * Real.sin (Real.pi * y / L_y) ^ 2)) y :=
    (hasDerivAt_const y _).add ((hasDerivAt_urjMeridionalY hLy y).const_mul _)
  rw [hrew, hd.deriv, urjZonalWind_apply]
  ring

private lemma hasDerivAt_urjVertFactor {b : ℝ} (hb : b ≠ 0) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun η' ↦ Real.log η' * Real.exp (-(Real.log η' / b) ^ 2))
      (-(1 / η) * ((2 / b ^ 2) * Real.log η ^ 2 - 1) * Real.exp (-(Real.log η / b) ^ 2)) η := by
  have hlog : HasDerivAt Real.log (1 / η) η :=
    (Real.hasDerivAt_log (ne_of_gt hη)).congr_deriv (one_div η).symm
  refine (hlog.mul (((hlog.div_const b).pow 2).neg.exp)).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply]
  set E := Real.exp (-(Real.log η / b) ^ 2)
  norm_num
  field_simp [hb, ne_of_gt hη]; ring

private lemma hasDerivAt_urjGeopotential_eta (T_0 : ℝ) {g rDry Γ : ℝ}
    (hg : g ≠ 0) (hrDry : rDry ≠ 0) (hΓ : Γ ≠ 0) (f_0 u_0 L_y : ℝ) {b : ℝ} (hb : b ≠ 0)
    (y : ℝ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y)
      (-rDry * urjTempRepaired T_0 g rDry Γ f_0 u_0 L_y b y η / η) η := by
  have hrpow := Real.hasDerivAt_rpow_const (x := η) (p := rDry * Γ / g) (Or.inl (ne_of_gt hη))
  have hbase := ((hasDerivAt_const η (1 : ℝ)).sub hrpow).const_mul (T_0 * g / Γ)
  have hjet := (hasDerivAt_urjVertFactor hb hη).const_mul ((f_0 * u_0 / 2) * urjMeridionalY L_y y)
  have hrew : urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y =
      fun η' ↦ (T_0 * g / Γ) * (1 - η' ^ (rDry * Γ / g)) +
        ((f_0 * u_0 / 2) * urjMeridionalY L_y y) *
          (Real.log η' * Real.exp (-(Real.log η' / b) ^ 2)) := by
    ext η'; rw [urjGeopotential_apply]; ring
  rw [hrew]
  refine (hbase.add hjet).congr_deriv ?_
  rw [Real.rpow_sub hη, Real.rpow_one, urjTempRepaired_apply]
  set E := Real.exp (-(Real.log η / b) ^ 2)
  set P := η ^ (rDry * Γ / g)
  field_simp [hg, hrDry, hΓ, hb, ne_of_gt hη]; ring

private lemma hasDerivAt_urjTempRepaired_y (T_0 g rDry Γ f_0 u_0 : ℝ) {L_y : ℝ} (hLy : L_y ≠ 0)
    (b y η : ℝ) :
    HasDerivAt (fun y' ↦ urjTempRepaired T_0 g rDry Γ f_0 u_0 L_y b y' η)
      (((f_0 * u_0 / (2 * rDry)) * ((2 / b ^ 2) * Real.log η ^ 2 - 1) *
        Real.exp (-(Real.log η / b) ^ 2)) * (2 * Real.sin (Real.pi * y / L_y) ^ 2)) y := by
  have hrew : (fun y' ↦ urjTempRepaired T_0 g rDry Γ f_0 u_0 L_y b y' η) =
      fun y' ↦ T_0 * η ^ (rDry * Γ / g) +
        ((f_0 * u_0 / (2 * rDry)) * ((2 / b ^ 2) * Real.log η ^ 2 - 1) *
          Real.exp (-(Real.log η / b) ^ 2)) * urjMeridionalY L_y y' := by
    ext y'; rw [urjTempRepaired_apply]; ring
  rw [hrew]
  exact ((hasDerivAt_const y _).add
    ((hasDerivAt_urjMeridionalY hLy y).const_mul _)).congr_deriv (zero_add _)

/-- Sharp repaired hydrostatic and thermal wind balance theorem: for every `η > 0`, `b ≠ 0`,
`g ≠ 0`, `Γ ≠ 0`, `rDry ≠ 0`, and `L_y ≠ 0`, `urjTempRepaired` simultaneously satisfies exact
pressure-coordinate hydrostatic balance and exact thermal wind balance. -/
theorem urjTempRepaired_hydrostatic_and_thermal_wind (T_0 : ℝ) {g rDry Γ : ℝ}
    (hg : g ≠ 0) (hrDry : rDry ≠ 0) (hΓ : Γ ≠ 0) (f_0 u_0 : ℝ) {L_y b : ℝ}
    (hLy : L_y ≠ 0) (hb : b ≠ 0) (y : ℝ) {η : ℝ} (hη : 0 < η) :
    deriv (urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y) η =
      -rDry * urjTempRepaired T_0 g rDry Γ f_0 u_0 L_y b y η / η ∧
    f_0 * deriv (urjZonalWind u_0 L_y b y) η =
      (rDry / η) * deriv (fun y' ↦ urjTempRepaired T_0 g rDry Γ f_0 u_0 L_y b y' η) y := by
  refine ⟨(hasDerivAt_urjGeopotential_eta T_0 hg hrDry hΓ f_0 u_0 L_y hb y hη).deriv, ?_⟩
  have hrew_u : urjZonalWind u_0 L_y b y =
      fun η' ↦ (-u_0 * Real.sin (Real.pi * y / L_y) ^ 2) *
        (Real.log η' * Real.exp (-(Real.log η' / b) ^ 2)) := by
    ext η'; rw [urjZonalWind_apply]; ring
  rw [hrew_u,
    ((hasDerivAt_urjVertFactor hb hη).const_mul (-u_0 * Real.sin (Real.pi * y / L_y) ^ 2)).deriv,
    (hasDerivAt_urjTempRepaired_y T_0 g rDry Γ f_0 u_0 hLy b y η).deriv]
  set E := Real.exp (-(Real.log η / b) ^ 2)
  field_simp [hrDry, hb, ne_of_gt hη]

/-- Statement discrepancy in the printed background temperature formula: on the baroclinic
channel's physical constants for every `f₀ ≠ 0`, at `y = 1.5 × 10⁶ ∈ (0, 6 × 10⁶)` and
`η = exp(-2 / √2) ∈ (0, 1)`, `urjTempPaper` violates both hydrostatic balance and thermal wind
balance. -/
theorem urjTempPaper_violates_hydrostatic_and_thermal_wind {f_0 : ℝ} (hf0 : f_0 ≠ 0) :
    let η := Real.exp (-2 / Real.sqrt 2)
    let y := (1.5e6 : ℝ)
    y ∈ Set.Ioo (0 : ℝ) 6e6 ∧
    η ∈ Set.Ioo (0 : ℝ) 1 ∧
    deriv (urjGeopotential 288 9.80616 287 0.005 f_0 35 6e6 2 y) η ≠
      -287 * urjTempPaper 288 9.80616 287 0.005 f_0 35 6e6 2 y η / η ∧
    f_0 * deriv (urjZonalWind 35 6e6 2 y) η ≠
      (287 / η) *
        deriv (fun y' ↦ urjTempPaper 288 9.80616 287 0.005 f_0 35 6e6 2 y' η) y := by
  intro η y
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt_one : η < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hsqrt2_pos)
  have hrep := urjTempRepaired_hydrostatic_and_thermal_wind 288
    (g := 9.80616) (rDry := 287) (Γ := 0.005) (by norm_num) (by norm_num) (by norm_num) f_0 35
    (L_y := 6e6) (b := 2) (by norm_num) (by norm_num) y hη_pos
  have hcoef_ne : f_0 * 35 / (2 * 287) ≠ 0 :=
    div_ne_zero (mul_ne_zero hf0 (by norm_num)) (by norm_num)
  refine ⟨by norm_num [y], ⟨hη_pos, hη_lt_one⟩, ?_, ?_⟩
  · rw [hrep.1]
    intro hEq
    have hmul := (div_left_inj₀ (ne_of_gt hη_pos)).mp hEq
    have hT_eq : urjTempPaper 288 9.80616 287 0.005 f_0 35 6e6 2 y η -
        urjTempRepaired 288 9.80616 287 0.005 f_0 35 6e6 2 y η = 0 := by linarith
    have hdiff : urjTempPaper 288 9.80616 287 0.005 f_0 35 6e6 2 y η -
        urjTempRepaired 288 9.80616 287 0.005 f_0 35 6e6 2 y η =
        (f_0 * 35 / (2 * 287)) * urjMeridionalY 6e6 y * Real.exp (-(Real.log η / 2) ^ 2) := by
      rw [urjTempPaper_apply, urjTempRepaired_apply]; ring
    rw [hdiff] at hT_eq
    have hy_val : urjMeridionalY 6e6 y < 0 := by
      rw [urjMeridionalY_apply]
      have harg : 2 * Real.pi * y / 6e6 = Real.pi / 2 := by dsimp [y]; ring
      rw [harg, Real.sin_pi_div_two]
      have hfrac_pos : 0 < (6e6 : ℝ) / (2 * Real.pi) :=
        div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
      dsimp [y]; linarith
    exact mul_ne_zero (mul_ne_zero hcoef_ne (ne_of_lt hy_val)) (Real.exp_ne_zero _) hT_eq
  · rw [hrep.2]
    intro hEq
    have hd_paper : HasDerivAt
        (fun y' ↦ urjTempPaper 288 9.80616 287 0.005 f_0 35 6e6 2 y' η)
        (deriv (fun y' ↦ urjTempRepaired 288 9.80616 287 0.005 f_0 35 6e6 2 y' η) y +
          ((f_0 * 35 / (2 * 287)) * Real.exp (-(Real.log η / 2) ^ 2)) *
            (2 * Real.sin (Real.pi * y / 6e6) ^ 2)) y := by
      have hrew_paper : (fun y' ↦ urjTempPaper 288 9.80616 287 0.005 f_0 35 6e6 2 y' η) =
          fun y' ↦ urjTempRepaired 288 9.80616 287 0.005 f_0 35 6e6 2 y' η +
            ((f_0 * 35 / (2 * 287)) * Real.exp (-(Real.log η / 2) ^ 2)) *
              urjMeridionalY 6e6 y' := by
        ext y'; rw [urjTempPaper_apply, urjTempRepaired_apply]; ring
      rw [hrew_paper]
      exact (hasDerivAt_urjTempRepaired_y 288 9.80616 287 0.005 f_0 35
        (by norm_num) 2 y η).differentiableAt.hasDerivAt.add
        ((hasDerivAt_urjMeridionalY (by norm_num) y).const_mul _)
    rw [hd_paper.deriv, mul_add] at hEq
    have hzero : (287 / η) * (((f_0 * 35 / (2 * 287)) * Real.exp (-(Real.log η / 2) ^ 2)) *
        (2 * Real.sin (Real.pi * y / 6e6) ^ 2)) = 0 := by linarith
    have hsin_pos : 0 < Real.sin (Real.pi * y / 6e6) := by
      have harg : Real.pi * y / 6e6 = Real.pi / 4 := by dsimp [y]; ring
      rw [harg, Real.sin_pi_div_four]; exact div_pos hsqrt2_pos (by norm_num)
    exact mul_ne_zero (div_ne_zero (by norm_num) (ne_of_gt hη_pos))
      (mul_ne_zero (mul_ne_zero hcoef_ne (Real.exp_ne_zero _))
        (mul_ne_zero (by norm_num) (ne_of_gt (sq_pos_of_pos hsin_pos)))) hzero

/-- Pressure-coordinate Newton step as printed: `η^{k+1} = η^k - (Φ^k - g) / (T_v^k - R_d / η^k)`.
-/
noncomputable def urjNewtonStepPaper (g rDry η Φ T_v : ℝ) : ℝ := η - (Φ - g) / (T_v - rDry / η)
lemma urjNewtonStepPaper_def :
    urjNewtonStepPaper = fun g rDry η Φ T_v ↦ η - (Φ - g) / (T_v - rDry / η) := rfl
@[simp, grind =] lemma urjNewtonStepPaper_apply (g rDry η Φ T_v : ℝ) :
    urjNewtonStepPaper g rDry η Φ T_v = η - (Φ - g) / (T_v - rDry / η) := rfl

/-- Repaired Newton-Raphson step `η + (Φ - g z) η / (R_d T)` for `Φ(x, y, η) - g z = 0` under
hydrostatic balance `∂_η Φ = -R_d T / η`. -/
noncomputable def urjNewtonStepRepaired (g rDry z η Φ T : ℝ) : ℝ :=
  η + (Φ - g * z) * η / (rDry * T)
lemma urjNewtonStepRepaired_def :
    urjNewtonStepRepaired = fun g rDry z η Φ T ↦ η + (Φ - g * z) * η / (rDry * T) := rfl
@[simp, grind =] lemma urjNewtonStepRepaired_apply (g rDry z η Φ T : ℝ) :
    urjNewtonStepRepaired g rDry z η Φ T = η + (Φ - g * z) * η / (rDry * T) := rfl

/-- Dry potential temperature `θ_{vd} = T (1 / η)^κ` in normalized pressure coordinate `η`. -/
noncomputable def urjThetaVd (C : MoistGasConstants) (T η : ℝ) : ℝ := T * (1 / η) ^ kappa C
lemma urjThetaVd_def (C : MoistGasConstants) : urjThetaVd C = fun T η ↦ T * (1 / η) ^ kappa C := rfl
@[simp, grind =] lemma urjThetaVd_apply (C : MoistGasConstants) (T η : ℝ) :
    urjThetaVd C T η = T * (1 / η) ^ kappa C := rfl

/-- Consistency of `urjThetaVd` with `dryPotentialTemp` at pressure `p = η p_R` (`η > 0`). -/
theorem urjThetaVd_eq_dryPotentialTemp (C : MoistGasConstants) [IsPhysicalGasConstants C]
    (T : ℝ) {η : ℝ} (hη : 0 < η) :
    urjThetaVd C T η = dryPotentialTemp C T (η * C.pRef) := by
  rw [urjThetaVd_apply, dryPotentialTemp_apply]
  have hdiv : C.pRef / (η * C.pRef) = 1 / η := by
    field_simp [ne_of_gt IsPhysicalGasConstants.pRef_pos, ne_of_gt hη]
  rw [hdiv]

/-- Derivation of `urjNewtonStepRepaired` from standard Newton root-finding when
`deriv Φ η = -R_d T / η`. -/
theorem urjNewtonStepRepaired_eq_newton (Φ : ℝ → ℝ) (g : ℝ) {rDry : ℝ} (hrDry : rDry ≠ 0)
    (z : ℝ) {η T : ℝ} (hη : η ≠ 0) (hT : T ≠ 0) (hDeriv : deriv Φ η = -rDry * T / η) :
    η - (Φ η - g * z) / deriv Φ η = urjNewtonStepRepaired g rDry z η (Φ η) T := by
  rw [hDeriv, urjNewtonStepRepaired_apply]; field_simp [hrDry, hη, hT]; ring

/-- Statement discrepancy in the printed Newton step: at `y = L_y / 2`, `z = 0`, `η = 1`—where
`Φ = 0 = g · 0` is already an exact root and `288 - 287 / 1 = 1 ≠ 0`—`urjNewtonStepPaper` steps
away from `1`, whereas `urjNewtonStepRepaired` fixes `η = 1`. -/
theorem urjNewtonStepPaper_not_fixed_at_surface (f_0 : ℝ) :
    urjGeopotential 288 9.80616 287 0.005 f_0 35 6e6 2 3e6 1 = 9.80616 * 0 ∧
    urjTempRepaired 288 9.80616 287 0.005 f_0 35 6e6 2 3e6 1 = 288 ∧
    (288 : ℝ) - 287 / 1 ≠ 0 ∧
    urjNewtonStepPaper 9.80616 287 1 0 288 ≠ 1 ∧
    urjNewtonStepRepaired 9.80616 287 0 1 0 288 = 1 := by
  have hy_half : urjMeridionalY 6e6 3e6 = 0 := by
    rw [show (3e6 : ℝ) = (6e6 : ℝ) / 2 by norm_num]; exact urjMeridionalY_half (by norm_num)
  refine ⟨by rw [urjGeopotential_one, mul_zero], ?_, by norm_num,
    by norm_num [urjNewtonStepPaper_apply], by norm_num [urjNewtonStepRepaired_apply]⟩
  rw [urjTempRepaired_apply, hy_half]; norm_num

/-- Sharp fixed-point characterization of `urjNewtonStepRepaired` for `η > 0`, `R_d > 0`, `T > 0`.
-/
theorem urjNewtonStepRepaired_fixed_iff (g : ℝ) {rDry : ℝ} (hrDry : 0 < rDry) (z : ℝ)
    {η : ℝ} (hη : 0 < η) (Φ : ℝ) {T : ℝ} (hT : 0 < T) :
    urjNewtonStepRepaired g rDry z η Φ T = η ↔ Φ = g * z := by
  rw [urjNewtonStepRepaired_apply]
  have hden_pos : 0 < rDry * T := mul_pos hrDry hT
  constructor
  · intro hEq
    have hzero : (Φ - g * z) * η / (rDry * T) = 0 := by linarith
    have hnum := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hden_pos)
    linarith [(mul_eq_zero.mp hnum).resolve_right (ne_of_gt hη)]
  · intro hΦ; rw [hΦ, sub_self, zero_mul, zero_div, add_zero]

/-- Strict decrease of `η ↦ urjGeopotential ... y η` on `(0, 1]` whenever `urjTempRepaired > 0`
across `(0, 1]`. -/
theorem strictAntiOn_urjGeopotential (T_0 : ℝ) {g rDry Γ : ℝ}
    (hg : g ≠ 0) (hrDry : 0 < rDry) (hΓ : Γ ≠ 0) (f_0 u_0 L_y : ℝ) {b : ℝ} (hb : b ≠ 0)
    (y : ℝ) (hT_pos : ∀ η ∈ Set.Ioc (0 : ℝ) 1, 0 < urjTempRepaired T_0 g rDry Γ f_0 u_0 L_y b y η) :
    StrictAntiOn (urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y) (Set.Ioc 0 1) := by
  have hrDry_ne : rDry ≠ 0 := ne_of_gt hrDry
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (fun η hη ↦
    (hasDerivAt_urjGeopotential_eta T_0 hg hrDry_ne hΓ f_0 u_0 L_y hb y
      hη.1).continuousAt.continuousWithinAt) fun η hη_int ↦ ?_
  have hη_mem : η ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hη_int
  rw [(hasDerivAt_urjGeopotential_eta T_0 hg hrDry_ne hΓ f_0 u_0 L_y hb y hη_mem.1).deriv]
  exact div_neg_of_neg_of_pos (by nlinarith [hT_pos η hη_mem]) hη_mem.1

/-- Uniqueness of the pressure-coordinate inversion `Φ(y, η) = g z` on `(0, 1]` under positive
repaired temperature. -/
theorem urjGeopotential_inversion_unique (T_0 : ℝ) {g rDry Γ : ℝ}
    (hg : g ≠ 0) (hrDry : 0 < rDry) (hΓ : Γ ≠ 0) (f_0 u_0 L_y : ℝ) {b : ℝ} (hb : b ≠ 0)
    (y z : ℝ)
    (hT_pos : ∀ η ∈ Set.Ioc (0 : ℝ) 1, 0 < urjTempRepaired T_0 g rDry Γ f_0 u_0 L_y b y η)
    {η₁ η₂ : ℝ} (hη₁ : η₁ ∈ Set.Ioc (0 : ℝ) 1) (hη₂ : η₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hΦ₁ : urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y η₁ = g * z)
    (hΦ₂ : urjGeopotential T_0 g rDry Γ f_0 u_0 L_y b y η₂ = g * z) :
    η₁ = η₂ :=
  (strictAntiOn_urjGeopotential T_0 hg hrDry hΓ f_0 u_0 L_y hb y hT_pos).injOn hη₁ hη₂
    (hΦ₁.trans hΦ₂.symm)

/-- Velocity perturbation radicand `(x - x_c)² - (y - y_c)²` as printed with a minus sign in the
source manuscript. -/
def urjPerturbRadicandPaper (x_c y_c x y : ℝ) : ℝ := (x - x_c) ^ 2 - (y - y_c) ^ 2
lemma urjPerturbRadicandPaper_def :
    urjPerturbRadicandPaper = fun x_c y_c x y ↦ (x - x_c) ^ 2 - (y - y_c) ^ 2 := rfl
@[simp, grind =] lemma urjPerturbRadicandPaper_apply (x_c y_c x y : ℝ) :
    urjPerturbRadicandPaper x_c y_c x y = (x - x_c) ^ 2 - (y - y_c) ^ 2 := rfl

/-- Statement discrepancy in the printed velocity perturbation radicand: at the interior channel
point `(2000 km, 4000 km)`, `urjPerturbRadicandPaper < 0` (admitting no real square root), while it
vanishes along the entire diagonal `(x_c + δ, y_c + δ)`. -/
theorem urjPerturbRadicandPaper_neg_in_channel :
    ((2000e3 : ℝ), (4000e3 : ℝ)) ∈ Set.Ioo (0 : ℝ) 40000e3 ×ˢ Set.Ioo (0 : ℝ) 6000e3 ∧
    urjPerturbRadicandPaper 2000e3 2500e3 2000e3 4000e3 < 0 ∧
    (¬ ∃ r : ℝ, r ^ 2 = urjPerturbRadicandPaper 2000e3 2500e3 2000e3 4000e3) ∧
    ∀ x_c y_c δ : ℝ, urjPerturbRadicandPaper x_c y_c (x_c + δ) (y_c + δ) = 0 := by
  have hneg : urjPerturbRadicandPaper 2000e3 2500e3 2000e3 4000e3 < 0 := by
    norm_num [urjPerturbRadicandPaper_apply]
  refine ⟨by norm_num [Set.mem_prod], hneg, fun ⟨r, hr⟩ ↦ by linarith [sq_nonneg r],
    fun x_c y_c δ ↦ by rw [urjPerturbRadicandPaper_apply]; ring⟩

/-- Repaired Euclidean horizontal distance `r(x, y) = √((x - x_c)² + (y - y_c)²)` from `(x_c, y_c)`.
-/
noncomputable def urjPerturbRadiusRepaired (x_c y_c x y : ℝ) : ℝ :=
  Real.sqrt ((x - x_c) ^ 2 + (y - y_c) ^ 2)
lemma urjPerturbRadiusRepaired_def :
    urjPerturbRadiusRepaired = fun x_c y_c x y ↦ Real.sqrt ((x - x_c) ^ 2 + (y - y_c) ^ 2) := rfl
@[simp, grind =] lemma urjPerturbRadiusRepaired_apply (x_c y_c x y : ℝ) :
    urjPerturbRadiusRepaired x_c y_c x y = Real.sqrt ((x - x_c) ^ 2 + (y - y_c) ^ 2) := rfl

/-- Repaired Gaussian zonal wind perturbation `u'(x, y) = exp(-(r(x, y) / L_p)²)`. -/
noncomputable def urjWindPerturbRepaired (L_p x_c y_c x y : ℝ) : ℝ :=
  Real.exp (-(urjPerturbRadiusRepaired x_c y_c x y / L_p) ^ 2)
lemma urjWindPerturbRepaired_def :
    urjWindPerturbRepaired = fun L_p x_c y_c x y ↦
      Real.exp (-(urjPerturbRadiusRepaired x_c y_c x y / L_p) ^ 2) := rfl
@[simp, grind =] lemma urjWindPerturbRepaired_apply (L_p x_c y_c x y : ℝ) :
    urjWindPerturbRepaired L_p x_c y_c x y =
      Real.exp (-(urjPerturbRadiusRepaired x_c y_c x y / L_p) ^ 2) := rfl

/-- `urjPerturbRadiusRepaired` is non-negative and `urjWindPerturbRepaired` maps into `(0, 1]`. -/
theorem urjWindPerturbRepaired_mem_Ioc (L_p x_c y_c x y : ℝ) :
    0 ≤ urjPerturbRadiusRepaired x_c y_c x y ∧
      urjWindPerturbRepaired L_p x_c y_c x y ∈ Set.Ioc 0 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.exp_pos _, ?_⟩
  rw [urjWindPerturbRepaired_apply, Real.exp_le_one_iff]
  linarith [sq_nonneg (urjPerturbRadiusRepaired x_c y_c x y / L_p)]

/-- Unique global maximum of `urjWindPerturbRepaired` at `(x_c, y_c)` for `L_p ≠ 0`. -/
theorem urjWindPerturbRepaired_eq_one_iff {L_p : ℝ} (hLp : L_p ≠ 0) (x_c y_c x y : ℝ) :
    urjWindPerturbRepaired L_p x_c y_c x y = 1 ↔ x = x_c ∧ y = y_c := by
  rw [urjWindPerturbRepaired_apply, Real.exp_eq_one_iff, neg_eq_zero, sq_eq_zero_iff,
    div_eq_zero_iff, or_iff_left hLp, urjPerturbRadiusRepaired_apply,
    Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  constructor
  · intro hsum
    have hx0 : (x - x_c) ^ 2 = 0 := by nlinarith [sq_nonneg (x - x_c), sq_nonneg (y - y_c)]
    have hy0 : (y - y_c) ^ 2 = 0 := by nlinarith [sq_nonneg (x - x_c), sq_nonneg (y - y_c)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx0), sub_eq_zero.mp (sq_eq_zero_iff.mp hy0)⟩
  · rintro ⟨rfl, rfl⟩; simp

end Papers.arxiv_2505_15985
