module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Martinez-del-Rio, Robert S. MacKay,
   "Numerical tests of formulae for volume enclosed by flux surfaces of integrable magnetic
   fields", arXiv:2510.01957 (v1), https://arxiv.org/abs/2510.01957, DOI:
   https://doi.org/10.3390/math13233772. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_01957.VolumeFormulae

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Toroidal Helical Magnetic Fields in Adapted Coordinates (Sections 3.2 & 4.2)

This module formalizes the single-mode toroidal helical magnetic field family in adapted toroidal
coordinates `(ψ, ϑ, φ)` from Section 3.2 (based on Kallinikos, MacKay, and Martínez-del-Río), its
diagonal-metric contour discretization from Section 4 / Appendix, and its `(m, n) = (2, 1)`
resonance specialization in Section 4.2 of David Martinez-del-Rio and Robert S. MacKay, *Numerical
tests of formulae for volume enclosed by flux surfaces of integrable magnetic fields*
(`arXiv:2510.01957v1`).

## Main declarations

- `Papers.arxiv_2510_01957.helicalMinorRadius`,
  `Papers.arxiv_2510_01957.helicalMajorRadius`,
  `Papers.arxiv_2510_01957.helicalVolumeFactor`,
  `Papers.arxiv_2510_01957.helicalPsi_of_minorRadius`,
  `Papers.arxiv_2510_01957.hasDerivAt_helicalMinorRadius`,
  `Papers.arxiv_2510_01957.helicalVolumeFactor_eq_jacobian`: adapted toroidal geometry `r(ψ)`,
  `R(ψ, ϑ)`, coordinate inversion, Jacobian derivation, and volume factor `√|g| = R² / (B₀ R₀)`
  (eqs. (12)–(13)).
- `Papers.arxiv_2510_01957.helicalPotentialPhi`,
  `Papers.arxiv_2510_01957.helicalField`,
  `Papers.arxiv_2510_01957.helicalField_eq_curl_potential`,
  `Papers.arxiv_2510_01957.helicalField_div_eq_zero`,
  `Papers.arxiv_2510_01957.helicalField_magneticAxis`: covariant vector potential `A` (eq. (14)),
  contravariant magnetic field `B = (B^ψ, B^ϑ, B^φ)` (eq. (15)), curl derivation, divergence-free
  proof, and magnetic axis `ψ = 0` for `m ≥ 2`.
- `Papers.arxiv_2510_01957.helicalFlux`, `Papers.arxiv_2510_01957.helicalSymmetry`: exact
  invariant flux function `Ψ = -nψ - m A_φ` (eq. (16)) and symmetry generator `u = n ∂_ϑ + m ∂_φ`
  (eq. (17)), with `Papers.arxiv_2510_01957.helicalField_dot_grad_flux_eq_zero` and
  `Papers.arxiv_2510_01957.helical_interior_symmetry_eq_deriv_flux` (`ι_u β = dΨ`).
- `Papers.arxiv_2510_01957.helical_lieDeriv_volume_coeff`,
  `Papers.arxiv_2510_01957.helical_preserves_density`: proof that
  `L_u Ω = -2n (r sin ϑ / (R₀ - r cos ϑ)) Ω` (eq. (18), non-volume-preserving for `n ≠ 0`) while
  `u` preserves the density `ρ = B^φ = 1/√|g|`.
- `Papers.arxiv_2510_01957.helicalSymplecticY`, `Papers.arxiv_2510_01957.helicalSymplecticZ`,
  `Papers.arxiv_2510_01957.helicalSymplectic_jacobian_det`,
  `Papers.arxiv_2510_01957.helicalPoloidalFlux_symplectic`: symplectic poloidal coordinates
  `(ỹ, z̃)` with Jacobian determinant `1 / B₀` and `B^φ √|g| = B₀ det(∂(ỹ, z̃)/∂(ψ, ϑ)) = 1`
  (eqs. (21)–(22)).
- `Papers.arxiv_2510_01957.helicalDiagMetric`,
  `Papers.arxiv_2510_01957.helical_diagMetric_normal_spec`,
  `Papers.arxiv_2510_01957.helical_interior_lambda_eq_det_div_Bphi`: diagonal metric for
  `n = ∇Ψ / |∇Ψ|²` and Appendix formula `i_ε λ = √|g| det W = det W / B^φ` (lines 487–490).
- `Papers.arxiv_2510_01957.helicalResonance21_lattice_det_eq`,
  `Papers.arxiv_2510_01957.helicalResonance21_loopFlux_eq`,
  `Papers.arxiv_2510_01957.helicalResonance21_thm3Prime`,
  `Papers.arxiv_2510_01957.helicalResonance21_thm4`,
  `Papers.arxiv_2510_01957.nonvacuity_helicalResonance21_example`: `(m, n) = (2, 1)` lattice
  determinant `Δ = 2π T`, loop flux integral `Φ = -2π Ψ` (eq. (29)), genuine 3-form Theorem 3'
  and Theorem 4 specializations on `ALFoliatedSpace`, and an explicit non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2510.01957v1`):
  - Section 3.2 (`\label{subsec:helical}`, eqs. (12)–(18), (21), lines 311–429):
    `helicalMinorRadius`, `helicalMajorRadius`, `helicalVolumeFactor`,
    `helicalPsi_of_minorRadius`, `hasDerivAt_helicalMinorRadius`,
    `helicalVolumeFactor_eq_jacobian`, `helicalPotentialPhi`, `helicalField`,
    `helicalField_eq_curl_potential`, `helicalField_div_eq_zero`, `helicalField_magneticAxis`,
    `helicalFlux`, `helicalSymmetry`, `helicalField_dot_grad_flux_eq_zero`,
    `helical_interior_symmetry_eq_deriv_flux`, `helical_lieDeriv_volume_coeff`,
    `helical_preserves_density`, `helicalSymplecticY`, `helicalSymplecticZ`,
    `helicalSymplectic_jacobian_det`.
  - Section 4.2 & Appendix (`\label{subsec:res_theo3}`, eqs. (22), (25)–(29),
    lines 387–403, 468–476, 487–490, 523–634, 1046–1048):
    `helicalPoloidalFlux_symplectic`, `helicalDiagMetric`, `helical_diagMetric_normal_spec`,
    `helical_interior_lambda_eq_det_div_Bphi`, `helicalResonance21_lattice_det_eq`,
    `helicalResonance21_loopFlux_eq`, `helicalResonance21_thm3Prime`, `helicalResonance21_thm4`,
    `nonvacuity_helicalResonance21_example`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_01957

open Bundle Filter Manifold MeasureTheory Real Set TauCeti Topology intervalIntegral
open scoped ContDiff Manifold

/-! ### Adapted Toroidal Geometry and Volume Factor (Eq. (13)) -/

/-- Minor radius `r(ψ) = R₀ √(1 - (1 - ψ / (B₀ R₀²))²)` in adapted toroidal coordinates. -/
noncomputable def helicalMinorRadius (B₀ R₀ ψ : ℝ) : ℝ :=
  R₀ * Real.sqrt (1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2)

/-- Cylindrical radius `R(ψ, ϑ) = (R₀² - r(ψ)²) / (R₀ - r(ψ) cos ϑ)` in adapted toroidal
coordinates. -/
noncomputable def helicalMajorRadius (B₀ R₀ ψ ϑ : ℝ) : ℝ :=
  (R₀ ^ 2 - helicalMinorRadius B₀ R₀ ψ ^ 2) / (R₀ - helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ)

/-- Adapted toroidal volume factor `√|g| = R(ψ, ϑ)² / (B₀ R₀)` (eq. (13)). -/
noncomputable def helicalVolumeFactor (B₀ R₀ ψ ϑ : ℝ) : ℝ :=
  (helicalMajorRadius B₀ R₀ ψ ϑ) ^ 2 / (B₀ * R₀)

/-- On the toroidal domain `0 < ψ < B₀ R₀²` with `B₀ > 0, R₀ > 0`, the minor radius satisfies
`0 < r(ψ) < R₀`. -/
theorem helicalMinorRadius_bounds {B₀ R₀ ψ : ℝ} (hB₀ : 0 < B₀) (hR₀ : 0 < R₀)
    (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2) :
    0 < helicalMinorRadius B₀ R₀ ψ ∧ helicalMinorRadius B₀ R₀ ψ < R₀ := by
  have hBR : 0 < B₀ * R₀ ^ 2 := by positivity
  have hq0 : 0 < ψ / (B₀ * R₀ ^ 2) := div_pos hψ0 hBR
  have hq1 : ψ / (B₀ * R₀ ^ 2) < 1 := (div_lt_one hBR).mpr hψ1
  have hu0 : 0 < 1 - ψ / (B₀ * R₀ ^ 2) := sub_pos.mpr hq1
  have hu1 : 1 - ψ / (B₀ * R₀ ^ 2) < 1 := by linarith
  have hsq1 : (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2 < 1 := by nlinarith
  have hrad_pos : 0 < 1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2 := sub_pos.mpr hsq1
  have hrad_lt : 1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2 < 1 := by
    nlinarith [sq_nonneg (1 - ψ / (B₀ * R₀ ^ 2))]
  refine ⟨mul_pos hR₀ (Real.sqrt_pos.mpr hrad_pos), ?_⟩
  calc
    R₀ * Real.sqrt (1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2) < R₀ * 1 :=
      mul_lt_mul_of_pos_left ((Real.sqrt_lt' zero_lt_one).mpr (by linarith)) hR₀
    _ = R₀ := mul_one R₀

/-- On `0 < ψ < B₀ R₀²`, `R(ψ, ϑ) > 0` and `√|g|(ψ, ϑ) > 0`. -/
theorem helicalMajorRadius_pos_and_volumeFactor_pos {B₀ R₀ ψ ϑ : ℝ}
    (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2) :
    0 < helicalMajorRadius B₀ R₀ ψ ϑ ∧ 0 < helicalVolumeFactor B₀ R₀ ψ ϑ := by
  obtain ⟨hr0, hr1⟩ := helicalMinorRadius_bounds hB₀ hR₀ hψ0 hψ1
  have hnum : 0 < R₀ ^ 2 - helicalMinorRadius B₀ R₀ ψ ^ 2 := by nlinarith
  have hcos : helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ ≤ helicalMinorRadius B₀ R₀ ψ :=
    mul_le_of_le_one_right hr0.le (Real.cos_le_one ϑ)
  have hden : 0 < R₀ - helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ := by linarith
  have hR_pos : 0 < helicalMajorRadius B₀ R₀ ψ ϑ := div_pos hnum hden
  exact ⟨hR_pos, div_pos (sq_pos_of_pos hR_pos) (mul_pos hB₀ hR₀)⟩

/-- Poloidal angular derivative of `R(ψ, ϑ)`:
`∂_ϑ R = -R * (r sin ϑ / (R₀ - r cos ϑ))`. -/
theorem hasDerivAt_helicalMajorRadius_theta {B₀ R₀ ψ ϑ : ℝ}
    (hden : R₀ - helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ ≠ 0) :
    HasDerivAt (fun ϑ' ↦ helicalMajorRadius B₀ R₀ ψ ϑ')
      (-helicalMajorRadius B₀ R₀ ψ ϑ *
        (helicalMinorRadius B₀ R₀ ψ * Real.sin ϑ /
          (R₀ - helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ))) ϑ := by
  set r := helicalMinorRadius B₀ R₀ ψ
  have hd : HasDerivAt (fun ϑ' ↦ R₀ - r * Real.cos ϑ') (r * Real.sin ϑ) ϑ := by
    refine ((Real.hasDerivAt_cos ϑ).const_mul r).const_sub R₀ |>.congr_deriv ?_
    ring
  have hq := (hd.inv hden).const_mul (R₀ ^ 2 - r ^ 2)
  refine hq.congr_deriv ?_
  change (R₀ ^ 2 - r ^ 2) * (-(r * Real.sin ϑ) / (R₀ - r * Real.cos ϑ) ^ 2) =
    -((R₀ ^ 2 - r ^ 2) / (R₀ - r * Real.cos ϑ)) *
      (r * Real.sin ϑ / (R₀ - r * Real.cos ϑ))
  field_simp [hden]

/-- **Toroidal flux coordinate inversion (eq. (12), line 329)**: for `B₀ > 0`, `R₀ > 0`, and
`0 ≤ ψ ≤ B₀ R₀²`, inverting `r(ψ)` recovers `ψ = B₀ R₀² (1 - √(1 - r(ψ)² / R₀²))`. -/
theorem helicalPsi_of_minorRadius {B₀ R₀ ψ : ℝ} (hB₀ : 0 < B₀) (hR₀ : 0 < R₀)
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ B₀ * R₀ ^ 2) :
    B₀ * R₀ ^ 2 * (1 - Real.sqrt (1 - (helicalMinorRadius B₀ R₀ ψ) ^ 2 / R₀ ^ 2)) = ψ := by
  have hBR : 0 < B₀ * R₀ ^ 2 := by positivity
  have hq0 : 0 ≤ ψ / (B₀ * R₀ ^ 2) := div_nonneg hψ0 hBR.le
  have hq1 : ψ / (B₀ * R₀ ^ 2) ≤ 1 := (div_le_one hBR).mpr hψ1
  have hu0 : 0 ≤ 1 - ψ / (B₀ * R₀ ^ 2) := sub_nonneg.mpr hq1
  have hu1 : 1 - ψ / (B₀ * R₀ ^ 2) ≤ 1 := by linarith
  have hrad : 0 ≤ 1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2 := by nlinarith
  have hr_sq : (helicalMinorRadius B₀ R₀ ψ) ^ 2 / R₀ ^ 2 =
      1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2 := by
    dsimp [helicalMinorRadius]
    rw [mul_pow, Real.sq_sqrt hrad]
    field_simp [hR₀.ne']
  rw [hr_sq, sub_sub_cancel, Real.sqrt_sq hu0, sub_sub_cancel]
  field_simp [hB₀.ne', hR₀.ne']

/-- Radial derivative `dr/dψ = √(1 - r² / R₀²) / (B₀ r)` of the adapted minor radius on
`0 < ψ < B₀ R₀²`. -/
theorem hasDerivAt_helicalMinorRadius {B₀ R₀ ψ : ℝ} (hB₀ : 0 < B₀) (hR₀ : 0 < R₀)
    (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2) :
    let r := helicalMinorRadius B₀ R₀ ψ
    HasDerivAt (helicalMinorRadius B₀ R₀) (Real.sqrt (1 - r ^ 2 / R₀ ^ 2) / (B₀ * r)) ψ := by
  intro r
  obtain ⟨hr0, _⟩ := helicalMinorRadius_bounds hB₀ hR₀ hψ0 hψ1
  have hBR : 0 < B₀ * R₀ ^ 2 := by positivity
  have hq1 : ψ / (B₀ * R₀ ^ 2) < 1 := (div_lt_one hBR).mpr hψ1
  have hu0 : 0 < 1 - ψ / (B₀ * R₀ ^ 2) := sub_pos.mpr hq1
  have hrad : 0 < 1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2 := by nlinarith [div_pos hψ0 hBR]
  have hinner : HasDerivAt (fun ψ' ↦ 1 - (1 - ψ' / (B₀ * R₀ ^ 2)) ^ 2)
      (2 * (1 - ψ / (B₀ * R₀ ^ 2)) / (B₀ * R₀ ^ 2)) ψ := by
    have h1 : HasDerivAt (fun ψ' ↦ 1 - ψ' / (B₀ * R₀ ^ 2)) (-(1 / (B₀ * R₀ ^ 2))) ψ := by
      refine (((hasDerivAt_id ψ).div_const (B₀ * R₀ ^ 2)).const_sub 1).congr_deriv ?_
      simp
    refine (h1.pow 2).const_sub 1 |>.congr_deriv ?_
    simp; ring
  have hsqrt := (hinner.sqrt hrad.ne').const_mul R₀
  have hsqrt_eq : Real.sqrt (1 - r ^ 2 / R₀ ^ 2) = 1 - ψ / (B₀ * R₀ ^ 2) := by
    have hr_sq : r ^ 2 / R₀ ^ 2 = 1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2 := by
      dsimp [r, helicalMinorRadius]
      rw [mul_pow, Real.sq_sqrt hrad.le]
      field_simp [hR₀.ne']
    rw [hr_sq, sub_sub_cancel, Real.sqrt_sq hu0.le]
  refine hsqrt.congr_deriv ?_
  rw [hsqrt_eq]
  change R₀ * ((2 * (1 - ψ / (B₀ * R₀ ^ 2)) / (B₀ * R₀ ^ 2)) /
      (2 * Real.sqrt (1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2))) =
    (1 - ψ / (B₀ * R₀ ^ 2)) / (B₀ * (R₀ * Real.sqrt (1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2)))
  have hsq_ne : Real.sqrt (1 - (1 - ψ / (B₀ * R₀ ^ 2)) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  field_simp [hB₀.ne', hR₀.ne', hsq_ne]

/-- **Adapted toroidal coordinate Jacobian identity (eqs. (12)–(13), lines 328–339)**: on
`0 < ψ < B₀ R₀²`, transforming the standard toroidal volume element `r R dr ∧ dθ ∧ dφ` via
`dr/dψ = √(1 - r² / R₀²) / (B₀ r)` and `∂θ/∂ϑ = R / (R₀ √(1 - r² / R₀²))` yields
`√|g| = r R (dr/dψ) (∂θ/∂ϑ) = R² / (B₀ R₀)`. -/
theorem helicalVolumeFactor_eq_jacobian {B₀ R₀ ψ ϑ : ℝ}
    (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2) :
    let r := helicalMinorRadius B₀ R₀ ψ
    let R := helicalMajorRadius B₀ R₀ ψ ϑ
    let dr_dψ := Real.sqrt (1 - r ^ 2 / R₀ ^ 2) / (B₀ * r)
    let dθ_dϑ := R / (R₀ * Real.sqrt (1 - r ^ 2 / R₀ ^ 2))
    r * R * dr_dψ * dθ_dϑ = helicalVolumeFactor B₀ R₀ ψ ϑ := by
  intro r R dr_dψ dθ_dϑ
  obtain ⟨hr0, hr1⟩ := helicalMinorRadius_bounds hB₀ hR₀ hψ0 hψ1
  have hrad : 0 < 1 - r ^ 2 / R₀ ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hR₀)]
    nlinarith
  have hr_ne : r ≠ 0 := hr0.ne'
  have hs_ne : Real.sqrt (1 - r ^ 2 / R₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  dsimp [dr_dψ, dθ_dϑ, helicalVolumeFactor]
  set s := Real.sqrt (1 - r ^ 2 / R₀ ^ 2)
  change r * R * (s / (B₀ * r)) * (R / (R₀ * s)) = R ^ 2 / (B₀ * R₀)
  field_simp [hB₀.ne', hR₀.ne', hr_ne, hs_ne]

/-! ### Vector Potential, Magnetic Field, Curl Derivation & Divergence-Free (Eqs. (14)–(15)) -/

/-- Toroidal covariant component `A_φ(ψ, ϑ, φ)` of the single-mode helical vector potential
(eq. (14)), with `A_ψ = 0` and `A_ϑ = ψ`. -/
noncomputable def helicalPotentialPhi (w₁ w₂ ε ζ : ℝ) (m n : ℤ) (f : ℝ → ℝ)
    (ψ ϑ φ : ℝ) : ℝ :=
  -(w₁ * ψ + w₂ * ψ ^ 2 +
    ε * (ψ ^ ((m : ℝ) / 2)) * f ψ * Real.cos ((m : ℝ) * ϑ - (n : ℝ) * φ + ζ))

/-- Contravariant components `(B^ψ, B^ϑ, B^φ)` of the single-mode helical magnetic field
(eq. (15)). -/
noncomputable def helicalField (B₀ R₀ w₁ w₂ ε ζ : ℝ) (m n : ℤ) (f : ℝ → ℝ)
    (ψ ϑ φ : ℝ) : Fin 3 → ℝ :=
  let invSqrtG := 1 / helicalVolumeFactor B₀ R₀ ψ ϑ
  let phase := (m : ℝ) * ϑ - (n : ℝ) * φ + ζ
  ![invSqrtG * ((m : ℝ) * ε * (ψ ^ ((m : ℝ) / 2)) * f ψ * Real.sin phase),
    invSqrtG * (w₁ + 2 * w₂ * ψ +
      ε * (ψ ^ ((m : ℝ) / 2 - 1)) * (((m : ℝ) / 2) * f ψ + ψ * deriv f ψ) * Real.cos phase),
    invSqrtG]

private theorem hasDerivAt_helicalPotentialPhi_psi {w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hψ : 0 < ψ) (hf : DifferentiableAt ℝ f ψ) :
    HasDerivAt (fun ψ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ' ϑ φ)
      (-(w₁ + 2 * w₂ * ψ +
        ε * (ψ ^ ((m : ℝ) / 2 - 1)) * (((m : ℝ) / 2) * f ψ + ψ * deriv f ψ) *
          Real.cos ((m : ℝ) * ϑ - (n : ℝ) * φ + ζ))) ψ := by
  set phase := (m : ℝ) * ϑ - (n : ℝ) * φ + ζ
  have hpow : HasDerivAt (fun ψ' ↦ ψ' ^ ((m : ℝ) / 2))
      (((m : ℝ) / 2) * ψ ^ ((m : ℝ) / 2 - 1)) ψ :=
    Real.hasDerivAt_rpow_const (Or.inl hψ.ne')
  have hpf : HasDerivAt (fun ψ' ↦ ψ' ^ ((m : ℝ) / 2) * f ψ')
      ((((m : ℝ) / 2) * ψ ^ ((m : ℝ) / 2 - 1)) * f ψ +
        ψ ^ ((m : ℝ) / 2) * deriv f ψ) ψ :=
    hpow.mul hf.hasDerivAt
  have hlin : HasDerivAt (fun ψ' ↦ w₁ * ψ' + w₂ * ψ' ^ 2) (w₁ + 2 * w₂ * ψ) ψ := by
    have h1 := (hasDerivAt_id ψ).const_mul w₁
    have h2 := ((hasDerivAt_id ψ).pow 2).const_mul w₂
    refine (h1.add h2).congr_deriv ?_
    simp; ring
  have htot := (hlin.add ((hpf.const_mul ε).mul_const (Real.cos phase))).neg
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ψ' ↦ by dsimp [helicalPotentialPhi, phase]; ring)
  have hrpow_split : ψ ^ ((m : ℝ) / 2) = ψ ^ ((m : ℝ) / 2 - 1) * ψ := by
    rw [← Real.rpow_add_one hψ.ne', sub_add_cancel]
  rw [hrpow_split]
  ring

private theorem hasDerivAt_helicalPotentialPhi_theta (w₁ w₂ ε ζ : ℝ) (m n : ℤ) (f : ℝ → ℝ)
    (ψ ϑ φ : ℝ) :
    HasDerivAt (fun ϑ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ' φ)
      ((m : ℝ) * ε * (ψ ^ ((m : ℝ) / 2)) * f ψ *
        Real.sin ((m : ℝ) * ϑ - (n : ℝ) * φ + ζ)) ϑ := by
  set phase := (m : ℝ) * ϑ - (n : ℝ) * φ + ζ
  have hph : HasDerivAt (fun ϑ' ↦ (m : ℝ) * ϑ' - (n : ℝ) * φ + ζ) (m : ℝ) ϑ := by
    refine (((hasDerivAt_id ϑ).const_mul (m : ℝ)).sub_const ((n : ℝ) * φ) |>.add_const ζ
      |>.congr_deriv ?_)
    simp
  have hcos := (Real.hasDerivAt_cos phase).comp ϑ hph
  have hmul := (hcos.const_mul (ε * (ψ ^ ((m : ℝ) / 2)) * f ψ)).const_add
    (w₁ * ψ + w₂ * ψ ^ 2) |>.neg
  refine hmul.congr_deriv ?_
  dsimp [helicalPotentialPhi, phase]
  ring

private theorem hasDerivAt_helicalPotentialPhi_phi (w₁ w₂ ε ζ : ℝ) (m n : ℤ) (f : ℝ → ℝ)
    (ψ ϑ φ : ℝ) :
    HasDerivAt (fun φ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ φ')
      (-(n : ℝ) * ε * (ψ ^ ((m : ℝ) / 2)) * f ψ *
        Real.sin ((m : ℝ) * ϑ - (n : ℝ) * φ + ζ)) φ := by
  set phase := (m : ℝ) * ϑ - (n : ℝ) * φ + ζ
  have hph : HasDerivAt (fun φ' ↦ (m : ℝ) * ϑ - (n : ℝ) * φ' + ζ) (-(n : ℝ)) φ := by
    refine ((((hasDerivAt_id φ).const_mul (n : ℝ)).const_sub ((m : ℝ) * ϑ)).add_const ζ
      |>.congr_deriv ?_)
    simp
  have hcos := (Real.hasDerivAt_cos phase).comp φ hph
  have hmul := (hcos.const_mul (ε * (ψ ^ ((m : ℝ) / 2)) * f ψ)).const_add
    (w₁ * ψ + w₂ * ψ ^ 2) |>.neg
  refine hmul.congr_deriv ?_
  dsimp [helicalPotentialPhi, phase]
  ring

/-- **Curl derivation of eq. (15) from eq. (14)**: for `ψ > 0` and differentiable `f`,
`B^ψ = (1 / √|g|) ∂_ϑ A_φ`, `B^ϑ = -(1 / √|g|) ∂_ψ A_φ`, and `B^φ = (1 / √|g|) ∂_ψ(ψ)`. -/
theorem helicalField_eq_curl_potential {B₀ R₀ w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hψ : 0 < ψ) (hf : DifferentiableAt ℝ f ψ) :
    let invSqrtG := 1 / helicalVolumeFactor B₀ R₀ ψ ϑ
    helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 0 =
        invSqrtG * deriv (fun ϑ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ' φ) ϑ ∧
      helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 1 =
        -invSqrtG * deriv (fun ψ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ' ϑ φ) ψ ∧
      helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 2 =
        invSqrtG * deriv (fun ψ' : ℝ ↦ ψ') ψ := by
  intro invSqrtG
  have hdϑ := hasDerivAt_helicalPotentialPhi_theta w₁ w₂ ε ζ m n f ψ ϑ φ
  have hdψ := hasDerivAt_helicalPotentialPhi_psi (w₁ := w₁) (w₂ := w₂) (ε := ε) (ζ := ζ)
    (m := m) (n := n) (ϑ := ϑ) (φ := φ) hψ hf
  refine ⟨?_, ?_, ?_⟩
  · simp [helicalField, invSqrtG, hdϑ.deriv]
  · simp [helicalField, invSqrtG, hdψ.deriv]
    ring
  · simp [helicalField, invSqrtG]

/-- **Divergence-free property (`div B = 0`)**: for `ψ > 0` and differentiable `f`,
`∂_ψ(√|g| B^ψ) + ∂_ϑ(√|g| B^ϑ) + ∂_φ(√|g| B^φ) = 0`. -/
theorem helicalField_div_eq_zero {B₀ R₀ w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2)
    (hf : DifferentiableAt ℝ f ψ) :
    deriv (fun ψ' ↦ helicalVolumeFactor B₀ R₀ ψ' ϑ *
        helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ' ϑ φ 0) ψ +
      deriv (fun ϑ' ↦ helicalVolumeFactor B₀ R₀ ψ ϑ' *
        helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ' φ 1) ϑ +
      deriv (fun φ' ↦ helicalVolumeFactor B₀ R₀ ψ ϑ *
        helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ' 2) φ = 0 := by
  have hsqrtG_ne (ϑ' : ℝ) : helicalVolumeFactor B₀ R₀ ψ ϑ' ≠ 0 :=
    (helicalMajorRadius_pos_and_volumeFactor_pos hB₀ hR₀ hψ0 hψ1).2.ne'
  set phase := (m : ℝ) * ϑ - (n : ℝ) * φ + ζ
  have h0_eq : (fun ψ' ↦ helicalVolumeFactor B₀ R₀ ψ' ϑ *
      helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ' ϑ φ 0) =ᶠ[nhds ψ]
      fun ψ' ↦ (m : ℝ) * ε * (ψ' ^ ((m : ℝ) / 2)) * f ψ' * Real.sin phase := by
    filter_upwards [eventually_gt_nhds hψ0, eventually_lt_nhds hψ1] with ψ' h0 h1
    have hsg : helicalVolumeFactor B₀ R₀ ψ' ϑ ≠ 0 :=
      (helicalMajorRadius_pos_and_volumeFactor_pos hB₀ hR₀ h0 h1).2.ne'
    simp [helicalField, phase]
    field_simp [hsg]
  have h1_eq : (fun ϑ' ↦ helicalVolumeFactor B₀ R₀ ψ ϑ' *
      helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ' φ 1) =
      fun ϑ' ↦ w₁ + 2 * w₂ * ψ +
        ε * (ψ ^ ((m : ℝ) / 2 - 1)) * (((m : ℝ) / 2) * f ψ + ψ * deriv f ψ) *
          Real.cos ((m : ℝ) * ϑ' - (n : ℝ) * φ + ζ) := by
    ext ϑ'
    have hsg := hsqrtG_ne ϑ'
    simp [helicalField]
    field_simp [hsg]
  have h2_eq : (fun φ' ↦ helicalVolumeFactor B₀ R₀ ψ ϑ *
      helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ' 2) = fun _ ↦ 1 := by
    ext φ'
    have hsg := hsqrtG_ne ϑ
    simp [helicalField]
    field_simp [hsg]
  have hd0 : HasDerivAt (fun ψ' ↦ (m : ℝ) * ε * (ψ' ^ ((m : ℝ) / 2)) * f ψ' * Real.sin phase)
      ((m : ℝ) * ε * (ψ ^ ((m : ℝ) / 2 - 1)) * (((m : ℝ) / 2) * f ψ + ψ * deriv f ψ) *
        Real.sin phase) ψ := by
    have hpow : HasDerivAt (fun ψ' ↦ ψ' ^ ((m : ℝ) / 2))
        (((m : ℝ) / 2) * ψ ^ ((m : ℝ) / 2 - 1)) ψ :=
      Real.hasDerivAt_rpow_const (Or.inl hψ0.ne')
    have hmul_pf : HasDerivAt (fun ψ' ↦ ψ' ^ ((m : ℝ) / 2) * f ψ')
        ((((m : ℝ) / 2) * ψ ^ ((m : ℝ) / 2 - 1)) * f ψ +
          ψ ^ ((m : ℝ) / 2) * deriv f ψ) ψ :=
      hpow.mul hf.hasDerivAt
    have hpf := (hmul_pf.const_mul ((m : ℝ) * ε)).mul_const (Real.sin phase)
    refine (hpf.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ψ' ↦ by dsimp; ring)
    have hrpow_split : ψ ^ ((m : ℝ) / 2) = ψ ^ ((m : ℝ) / 2 - 1) * ψ := by
      rw [← Real.rpow_add_one hψ0.ne', sub_add_cancel]
    rw [hrpow_split]
    ring
  have hd1 : HasDerivAt (fun ϑ' ↦ w₁ + 2 * w₂ * ψ +
      ε * (ψ ^ ((m : ℝ) / 2 - 1)) * (((m : ℝ) / 2) * f ψ + ψ * deriv f ψ) *
        Real.cos ((m : ℝ) * ϑ' - (n : ℝ) * φ + ζ))
      (-((m : ℝ) * ε * (ψ ^ ((m : ℝ) / 2 - 1)) * (((m : ℝ) / 2) * f ψ + ψ * deriv f ψ) *
        Real.sin phase)) ϑ := by
    have hph : HasDerivAt (fun ϑ' ↦ (m : ℝ) * ϑ' - (n : ℝ) * φ + ζ) (m : ℝ) ϑ := by
      refine (((hasDerivAt_id ϑ).const_mul (m : ℝ)).sub_const ((n : ℝ) * φ) |>.add_const ζ
        |>.congr_deriv ?_)
      simp
    have hcos := ((Real.hasDerivAt_cos phase).comp ϑ hph).const_mul
      (ε * (ψ ^ ((m : ℝ) / 2 - 1)) * (((m : ℝ) / 2) * f ψ + ψ * deriv f ψ))
      |>.const_add (w₁ + 2 * w₂ * ψ)
    refine hcos.congr_deriv ?_
    dsimp [phase]
    ring
  rw [h0_eq.deriv_eq, h1_eq, h2_eq, hd0.deriv, hd1.deriv, deriv_const]
  ring

/-- **Magnetic axis (`ψ = 0`, `m ≥ 2`, `main.tex` line 367)**: for `m ≥ 2`, the radial component
vanishes at `ψ = 0` (`B^ψ(0, ϑ, φ) = 0`), while `B^φ(0, ϑ, φ) = B₀ / R₀` for `B₀ ≠ 0, R₀ ≠ 0`,
so `ψ = 0` is an invariant closed fieldline (the magnetic axis). -/
theorem helicalField_magneticAxis {B₀ R₀ w₁ w₂ ε ζ : ℝ} {m n : ℤ} (hm : (2 : ℤ) ≤ m)
    (f : ℝ → ℝ) (ϑ φ : ℝ) :
    helicalField B₀ R₀ w₁ w₂ ε ζ m n f 0 ϑ φ 0 = 0 ∧
      (B₀ ≠ 0 → R₀ ≠ 0 → helicalField B₀ R₀ w₁ w₂ ε ζ m n f 0 ϑ φ 2 = B₀ / R₀) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) / 2 ≠ 0 := by linarith
  refine ⟨?_, fun hB₀ hR₀ ↦ ?_⟩
  · simp [helicalField, Real.zero_rpow hm_ne]
  · have hr0 : helicalMinorRadius B₀ R₀ 0 = 0 := by
      simp [helicalMinorRadius]
    have hR0 : helicalMajorRadius B₀ R₀ 0 ϑ = R₀ := by
      simp [helicalMajorRadius, hr0]
      field_simp [hR₀]
    have hsg0 : helicalVolumeFactor B₀ R₀ 0 ϑ = R₀ / B₀ := by
      simp [helicalVolumeFactor, hR0]
      field_simp [hB₀, hR₀]
    simp [helicalField, hsg0]

/-! ### Invariant Flux Function `Ψ`, Symmetry Field `u`, and Density Preservation -/

/-- Exact invariant flux function `Ψ = -n ψ - m A_φ` (eq. (16)). -/
noncomputable def helicalFlux (w₁ w₂ ε ζ : ℝ) (m n : ℤ) (f : ℝ → ℝ)
    (ψ ϑ φ : ℝ) : ℝ :=
  -(n : ℝ) * ψ - (m : ℝ) * helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ φ

/-- Helical symmetry vector field `u = n ∂_ϑ + m ∂_φ = (0, n, m)` (eq. (17)). -/
def helicalSymmetry (m n : ℤ) : Fin 3 → ℝ := ![0, (n : ℝ), (m : ℝ)]

private theorem helicalFlux_derivs {w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hψ : 0 < ψ) (hf : DifferentiableAt ℝ f ψ) :
    deriv (fun ψ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ' ϑ φ) ψ =
        -(n : ℝ) - (m : ℝ) * deriv (fun ψ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ' ϑ φ) ψ ∧
      deriv (fun ϑ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ ϑ' φ) ϑ =
        -(m : ℝ) * deriv (fun ϑ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ' φ) ϑ ∧
      deriv (fun φ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ ϑ φ') φ =
        -(m : ℝ) * deriv (fun φ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ φ') φ := by
  have hdAψ := hasDerivAt_helicalPotentialPhi_psi (w₁ := w₁) (w₂ := w₂) (ε := ε) (ζ := ζ)
    (m := m) (n := n) (ϑ := ϑ) (φ := φ) hψ hf
  have hdAϑ := hasDerivAt_helicalPotentialPhi_theta w₁ w₂ ε ζ m n f ψ ϑ φ
  have hdAφ := hasDerivAt_helicalPotentialPhi_phi w₁ w₂ ε ζ m n f ψ ϑ φ
  refine ⟨?_, ?_, ?_⟩
  · have h : HasDerivAt (fun ψ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ' ϑ φ)
        (-(n : ℝ) - (m : ℝ) * deriv (fun ψ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ' ϑ φ) ψ) ψ := by
      have h1 := ((hasDerivAt_id ψ).const_mul (-(n : ℝ))).sub (hdAψ.const_mul (m : ℝ))
      refine h1.congr_deriv ?_
      rw [hdAψ.deriv]; ring
    exact h.deriv
  · have h : HasDerivAt (fun ϑ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ ϑ' φ)
        (-(m : ℝ) * deriv (fun ϑ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ' φ) ϑ) ϑ := by
      have h1 := (hdAϑ.const_mul (m : ℝ)).const_sub (-(n : ℝ) * ψ)
      refine h1.congr_deriv ?_
      rw [hdAϑ.deriv]; ring
    exact h.deriv
  · have h : HasDerivAt (fun φ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ ϑ φ')
        (-(m : ℝ) * deriv (fun φ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ φ') φ) φ := by
      have h1 := (hdAφ.const_mul (m : ℝ)).const_sub (-(n : ℝ) * ψ)
      refine h1.congr_deriv ?_
      rw [hdAφ.deriv]; ring
    exact h.deriv

/-- **Integrability (`B · ∇Ψ = 0`)**: the helical magnetic field `B` is tangent to the level sets of
`Ψ = -n ψ - m A_φ` for all `m, n, ε, f`. -/
theorem helicalField_dot_grad_flux_eq_zero {B₀ R₀ w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hψ : 0 < ψ) (hf : DifferentiableAt ℝ f ψ) :
    helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 0 *
        deriv (fun ψ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ' ϑ φ) ψ +
      helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 1 *
        deriv (fun ϑ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ ϑ' φ) ϑ +
      helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 2 *
        deriv (fun φ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ ϑ φ') φ = 0 := by
  obtain ⟨hdΨψ, hdΨϑ, hdΨφ⟩ := helicalFlux_derivs (w₁ := w₁) (w₂ := w₂) (ε := ε) (ζ := ζ)
    (m := m) (n := n) (ϑ := ϑ) (φ := φ) hψ hf
  have hdAψ := hasDerivAt_helicalPotentialPhi_psi (w₁ := w₁) (w₂ := w₂) (ε := ε) (ζ := ζ)
    (m := m) (n := n) (ϑ := ϑ) (φ := φ) hψ hf
  have hdAϑ := hasDerivAt_helicalPotentialPhi_theta w₁ w₂ ε ζ m n f ψ ϑ φ
  have hdAφ := hasDerivAt_helicalPotentialPhi_phi w₁ w₂ ε ζ m n f ψ ϑ φ
  rw [hdΨψ, hdΨϑ, hdΨφ, hdAψ.deriv, hdAϑ.deriv, hdAφ.deriv]
  simp [helicalField]
  ring

/-- **Hamiltonian symmetry identity (`ι_u β = dΨ`, line 379)**:
`√|g| det [B, u, δx] = ∂_ψ Ψ · δx^ψ + ∂_ϑ Ψ · δx^ϑ + ∂_φ Ψ · δx^φ`. -/
theorem helical_interior_symmetry_eq_deriv_flux {B₀ R₀ w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2)
    (hf : DifferentiableAt ℝ f ψ) (δx : Fin 3 → ℝ) :
    helicalVolumeFactor B₀ R₀ ψ ϑ *
        Matrix.det (Matrix.of ![helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ,
          helicalSymmetry m n, δx]) =
      deriv (fun ψ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ' ϑ φ) ψ * δx 0 +
        deriv (fun ϑ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ ϑ' φ) ϑ * δx 1 +
        deriv (fun φ' ↦ helicalFlux w₁ w₂ ε ζ m n f ψ ϑ φ') φ * δx 2 := by
  have hsg : helicalVolumeFactor B₀ R₀ ψ ϑ ≠ 0 :=
    (helicalMajorRadius_pos_and_volumeFactor_pos hB₀ hR₀ hψ0 hψ1).2.ne'
  obtain ⟨hB0, hB1, hB2⟩ := helicalField_eq_curl_potential (B₀ := B₀) (R₀ := R₀) (w₁ := w₁)
    (w₂ := w₂) (ε := ε) (ζ := ζ) (m := m) (n := n) (ϑ := ϑ) (φ := φ) hψ0 hf
  obtain ⟨hdΨψ, hdΨϑ, hdΨφ⟩ := helicalFlux_derivs (w₁ := w₁) (w₂ := w₂) (ε := ε) (ζ := ζ)
    (m := m) (n := n) (ϑ := ϑ) (φ := φ) hψ0 hf
  have hdAϑ := hasDerivAt_helicalPotentialPhi_theta w₁ w₂ ε ζ m n f ψ ϑ φ
  have hdAφ := hasDerivAt_helicalPotentialPhi_phi w₁ w₂ ε ζ m n f ψ ϑ φ
  have hcurl_rel : deriv (fun ϑ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ' φ) ϑ * (n : ℝ) +
      deriv (fun φ' ↦ helicalPotentialPhi w₁ w₂ ε ζ m n f ψ ϑ φ') φ * (m : ℝ) = 0 := by
    rw [hdAϑ.deriv, hdAφ.deriv]; ring
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply, helicalSymmetry, hB0, hB1, hB2, hdΨψ, hdΨϑ, hdΨφ]
  field_simp [hsg]
  linear_combination δx 2 * hcurl_rel

/-- **Non-volume-preservation of `u` for `n ≠ 0` (eq. (18), line 381)**:
`div_Ω(u) = (∂_ϑ(n √|g|) + ∂_φ(m √|g|)) / √|g| = -2n (r sin ϑ / (R₀ - r cos ϑ))`. -/
theorem helical_lieDeriv_volume_coeff {B₀ R₀ ψ ϑ : ℝ} {m n : ℤ}
    (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2) :
    (deriv (fun ϑ' ↦ (n : ℝ) * helicalVolumeFactor B₀ R₀ ψ ϑ') ϑ +
        deriv (fun _ : ℝ ↦ (m : ℝ) * helicalVolumeFactor B₀ R₀ ψ ϑ) 0) /
      helicalVolumeFactor B₀ R₀ ψ ϑ =
      -2 * (n : ℝ) *
        (helicalMinorRadius B₀ R₀ ψ * Real.sin ϑ /
          (R₀ - helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ)) := by
  obtain ⟨hr0, hr1⟩ := helicalMinorRadius_bounds hB₀ hR₀ hψ0 hψ1
  have hcos : helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ ≤ helicalMinorRadius B₀ R₀ ψ :=
    mul_le_of_le_one_right hr0.le (Real.cos_le_one ϑ)
  have hden : R₀ - helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ ≠ 0 := by linarith
  have hR_ne : helicalMajorRadius B₀ R₀ ψ ϑ ≠ 0 :=
    (helicalMajorRadius_pos_and_volumeFactor_pos hB₀ hR₀ hψ0 hψ1).1.ne'
  have hsg_ne : helicalVolumeFactor B₀ R₀ ψ ϑ ≠ 0 :=
    (helicalMajorRadius_pos_and_volumeFactor_pos hB₀ hR₀ hψ0 hψ1).2.ne'
  have hdR := hasDerivAt_helicalMajorRadius_theta (B₀ := B₀) (R₀ := R₀) (ψ := ψ) (ϑ := ϑ) hden
  have hdsg : HasDerivAt (fun ϑ' ↦ (n : ℝ) * helicalVolumeFactor B₀ R₀ ψ ϑ')
      ((n : ℝ) * (2 * helicalMajorRadius B₀ R₀ ψ ϑ *
        (-helicalMajorRadius B₀ R₀ ψ ϑ *
          (helicalMinorRadius B₀ R₀ ψ * Real.sin ϑ /
            (R₀ - helicalMinorRadius B₀ R₀ ψ * Real.cos ϑ)))) / (B₀ * R₀)) ϑ := by
    have h1 := ((hdR.pow 2).div_const (B₀ * R₀)).const_mul (n : ℝ)
    refine h1.congr_deriv ?_
    simp; ring
  rw [hdsg.deriv, deriv_const, add_zero]
  dsimp [helicalVolumeFactor] at hsg_ne ⊢
  field_simp [hR_ne, hsg_ne]

/-- **Density preservation (`L_u(B^φ Ω) = 0`, line 384)**: for `ρ = B^φ = 1 / √|g|`, the weighted
volume density `ρ √|g| = 1` is constant, so `∂_ϑ(n (ρ √|g|)) + ∂_φ(m (ρ √|g|)) = 0`. -/
theorem helical_preserves_density {B₀ R₀ w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2) :
    deriv (fun ϑ' ↦ (n : ℝ) * (helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ' φ 2 *
        helicalVolumeFactor B₀ R₀ ψ ϑ')) ϑ +
      deriv (fun φ' ↦ (m : ℝ) * (helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ' 2 *
        helicalVolumeFactor B₀ R₀ ψ ϑ)) φ = 0 := by
  have h1 : (fun ϑ' ↦ (n : ℝ) * (helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ' φ 2 *
      helicalVolumeFactor B₀ R₀ ψ ϑ')) = fun _ ↦ (n : ℝ) := by
    ext ϑ'
    have hsg := (helicalMajorRadius_pos_and_volumeFactor_pos (ϑ := ϑ') hB₀ hR₀ hψ0 hψ1).2.ne'
    simp [helicalField]
    field_simp [hsg]
  have h2 : (fun φ' ↦ (m : ℝ) * (helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ' 2 *
      helicalVolumeFactor B₀ R₀ ψ ϑ)) = fun _ ↦ (m : ℝ) := by
    ext φ'
    have hsg := (helicalMajorRadius_pos_and_volumeFactor_pos (ϑ := ϑ) hB₀ hR₀ hψ0 hψ1).2.ne'
    simp [helicalField]
    field_simp [hsg]
  rw [h1, h2, deriv_const, deriv_const, add_zero]

/-! ### Symplectic Poloidal Coordinates `(ỹ, z̃)` (Eqs. (21)–(22)) -/

/-- Symplectic poloidal coordinate `ỹ = √(2ψ / B₀) cos ϑ` (eq. (21)). -/
noncomputable def helicalSymplecticY (B₀ ψ ϑ : ℝ) : ℝ :=
  Real.sqrt (2 * ψ / B₀) * Real.cos ϑ

/-- Symplectic poloidal coordinate `z̃ = √(2ψ / B₀) sin ϑ` (eq. (21)). -/
noncomputable def helicalSymplecticZ (B₀ ψ ϑ : ℝ) : ℝ :=
  Real.sqrt (2 * ψ / B₀) * Real.sin ϑ

/-- **Symplectic coordinate Jacobian determinant (eq. (22))**: for `B₀ > 0` and `ψ > 0`,
`det (∂(ỹ, z̃) / ∂(ψ, ϑ)) = 1 / B₀`, so `B₀ dỹ ∧ dz̃ = dψ ∧ dϑ = B^φ √|g| dψ ∧ dϑ = β_P`. -/
theorem helicalSymplectic_jacobian_det {B₀ ψ ϑ : ℝ} (hB₀ : 0 < B₀) (hψ : 0 < ψ) :
    deriv (fun ψ' ↦ helicalSymplecticY B₀ ψ' ϑ) ψ *
        deriv (fun ϑ' ↦ helicalSymplecticZ B₀ ψ ϑ') ϑ -
      deriv (fun ϑ' ↦ helicalSymplecticY B₀ ψ ϑ') ϑ *
        deriv (fun ψ' ↦ helicalSymplecticZ B₀ ψ' ϑ) ψ = 1 / B₀ := by
  have hpos : 0 < 2 * ψ / B₀ := div_pos (mul_pos two_pos hψ) hB₀
  have hsq_ne : Real.sqrt (2 * ψ / B₀) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdsq : HasDerivAt (fun ψ' ↦ Real.sqrt (2 * ψ' / B₀))
      ((2 / B₀) / (2 * Real.sqrt (2 * ψ / B₀))) ψ := by
    have hlin : HasDerivAt (fun ψ' ↦ 2 * ψ' / B₀) (2 / B₀) ψ := by
      refine (((hasDerivAt_id ψ).const_mul (2 : ℝ)).div_const B₀).congr_deriv ?_
      simp
    exact hlin.sqrt hpos.ne'
  have hdYψ : HasDerivAt (fun ψ' ↦ helicalSymplecticY B₀ ψ' ϑ)
      (((2 / B₀) / (2 * Real.sqrt (2 * ψ / B₀))) * Real.cos ϑ) ψ :=
    hdsq.mul_const (Real.cos ϑ)
  have hdZψ : HasDerivAt (fun ψ' ↦ helicalSymplecticZ B₀ ψ' ϑ)
      (((2 / B₀) / (2 * Real.sqrt (2 * ψ / B₀))) * Real.sin ϑ) ψ :=
    hdsq.mul_const (Real.sin ϑ)
  have hdYϑ : HasDerivAt (fun ϑ' ↦ helicalSymplecticY B₀ ψ ϑ')
      (-Real.sqrt (2 * ψ / B₀) * Real.sin ϑ) ϑ := by
    refine ((Real.hasDerivAt_cos ϑ).const_mul (Real.sqrt (2 * ψ / B₀))).congr_deriv ?_
    ring
  have hdZϑ : HasDerivAt (fun ϑ' ↦ helicalSymplecticZ B₀ ψ ϑ')
      (Real.sqrt (2 * ψ / B₀) * Real.cos ϑ) ϑ :=
    (Real.hasDerivAt_sin ϑ).const_mul (Real.sqrt (2 * ψ / B₀))
  rw [hdYψ.deriv, hdZϑ.deriv, hdYϑ.deriv, hdZψ.deriv]
  have htrig : Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2 = 1 := Real.cos_sq_add_sin_sq ϑ
  calc
    (2 / B₀) / (2 * Real.sqrt (2 * ψ / B₀)) * Real.cos ϑ *
          (Real.sqrt (2 * ψ / B₀) * Real.cos ϑ) -
        -Real.sqrt (2 * ψ / B₀) * Real.sin ϑ *
          ((2 / B₀) / (2 * Real.sqrt (2 * ψ / B₀)) * Real.sin ϑ)
      = (Real.sqrt (2 * ψ / B₀) / Real.sqrt (2 * ψ / B₀)) * (1 / B₀) *
          (Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2) := by ring
    _ = 1 * (1 / B₀) * 1 := by rw [div_self hsq_ne, htrig]
    _ = 1 / B₀ := by ring

/-- **Symplectic poloidal flux identity (eq. (22), line 473)**: for `B₀ > 0`, `R₀ > 0`, and
`0 < ψ < B₀ R₀²`, `B^φ √|g| = B₀ det (∂(ỹ, z̃) / ∂(ψ, ϑ)) = 1`, so
`β_P = B^φ √|g| dψ ∧ dϑ = B₀ dỹ ∧ dz̃`. -/
theorem helicalPoloidalFlux_symplectic {B₀ R₀ w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2) :
    helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 2 * helicalVolumeFactor B₀ R₀ ψ ϑ =
      B₀ * (deriv (fun ψ' ↦ helicalSymplecticY B₀ ψ' ϑ) ψ *
          deriv (fun ϑ' ↦ helicalSymplecticZ B₀ ψ ϑ') ϑ -
        deriv (fun ϑ' ↦ helicalSymplecticY B₀ ψ ϑ') ϑ *
          deriv (fun ψ' ↦ helicalSymplecticZ B₀ ψ' ϑ) ψ) ∧
      helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 2 * helicalVolumeFactor B₀ R₀ ψ ϑ = 1 := by
  have hsg : helicalVolumeFactor B₀ R₀ ψ ϑ ≠ 0 :=
    (helicalMajorRadius_pos_and_volumeFactor_pos hB₀ hR₀ hψ0 hψ1).2.ne'
  have h1 : helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 2 * helicalVolumeFactor B₀ R₀ ψ ϑ = 1 := by
    simp [helicalField]
    field_simp [hsg]
  rw [h1, helicalSymplectic_jacobian_det hB₀ hψ0]
  exact ⟨(mul_one_div_cancel hB₀.ne').symm, rfl⟩

/-! ### Diagonal Metric and Appendix Formula `i_ε λ = det W / B^φ` (Lines 488–490, 1046–1048) -/

/-- Diagonal metric components `(g_{ψψ}, g_{ϑϑ}, g_{φφ}) = ((2 B₀ ψ)⁻¹, 2ψ / B₀, R₀²)` in
adapted toroidal coordinates `(ψ, ϑ, φ)` (`main.tex` line 488). -/
noncomputable def helicalDiagMetric (B₀ R₀ ψ : ℝ) : Fin 3 → ℝ :=
  ![(2 * B₀ * ψ)⁻¹, 2 * ψ / B₀, R₀ ^ 2]

/-- **Normal vector normalization under `helicalDiagMetric` (`main.tex` line 487)**: for `B₀ > 0`,
`ψ > 0`, and `|∇Ψ|² ≠ 0`, setting `n^i = g^{ii} ∂_i Ψ / |∇Ψ|²` yields `∑ i, n^i ∂_i Ψ = 1`. -/
theorem helical_diagMetric_normal_spec (B₀ R₀ ψ : ℝ) (dΨ : Fin 3 → ℝ)
    (hB₀ : 0 < B₀) (hψ : 0 < ψ) :
    let g := helicalDiagMetric B₀ R₀ ψ
    let gradΨ : Fin 3 → ℝ := fun i ↦ (g i)⁻¹ * dΨ i
    let normSq : ℝ := ∑ i : Fin 3, g i * (gradΨ i) ^ 2
    let n : Fin 3 → ℝ := fun i ↦ gradΨ i / normSq
    normSq ≠ 0 → ∑ i : Fin 3, n i * dΨ i = 1 := by
  intro g gradΨ normSq n hnorm
  have hg0 : g 0 ≠ 0 := inv_ne_zero (by positivity)
  have hg1 : g 1 ≠ 0 := div_ne_zero (by positivity) hB₀.ne'
  have hsum : ∑ i : Fin 3, gradΨ i * dΨ i = normSq := by
    simp only [Fin.sum_univ_three, normSq, gradΨ]
    have h0 : g 0 * ((g 0)⁻¹ * dΨ 0) ^ 2 = (g 0)⁻¹ * dΨ 0 * dΨ 0 := by field_simp [hg0]
    have h1 : g 1 * ((g 1)⁻¹ * dΨ 1) ^ 2 = (g 1)⁻¹ * dΨ 1 * dΨ 1 := by field_simp [hg1]
    have h2 : g 2 * ((g 2)⁻¹ * dΨ 2) ^ 2 = (g 2)⁻¹ * dΨ 2 * dΨ 2 := by
      by_cases hg2 : g 2 = 0
      · simp [hg2]
      · field_simp [hg2]
    linarith
  have hn_sum : ∑ i : Fin 3, n i * dΨ i = (∑ i : Fin 3, gradΨ i * dΨ i) / normSq := by
    simp only [Fin.sum_univ_three, n]
    ring
  rw [hn_sum, hsum, div_self hnorm]

/-- **Appendix interior product identity (`i_ε λ = √|g| det W = det W / B^φ`, line 489)**:
on `0 < ψ < B₀ R₀²` with `B₀ > 0, R₀ > 0`, since `√|g| = 1 / B^φ`, the coordinate volume
contraction `√|g| det W` equals `det W / B^φ`. -/
theorem helical_interior_lambda_eq_det_div_Bphi {B₀ R₀ w₁ w₂ ε ζ : ℝ} {m n : ℤ} {f : ℝ → ℝ}
    {ψ ϑ φ : ℝ} (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hψ0 : 0 < ψ) (hψ1 : ψ < B₀ * R₀ ^ 2)
    (W : Matrix (Fin 3) (Fin 3) ℝ) :
    helicalVolumeFactor B₀ R₀ ψ ϑ * Matrix.det W =
      Matrix.det W / helicalField B₀ R₀ w₁ w₂ ε ζ m n f ψ ϑ φ 2 := by
  have hsg : helicalVolumeFactor B₀ R₀ ψ ϑ ≠ 0 :=
    (helicalMajorRadius_pos_and_volumeFactor_pos hB₀ hR₀ hψ0 hψ1).2.ne'
  simp [helicalField]
  field_simp [hsg]

/-! ### Resonance `(m, n) = (2, 1)` Specialization (Section 4.2, Eqs. (25)–(29)) -/

/-- Period lattice generator matrix `𝒯 = [[2π, -c], [0, T]]` for `(m, n) = (2, 1)` where
`u = ∂_ϑ + 2 ∂_φ` has closed orbits of period `τ = 2π` and `T` is the return time along `v = B / ρ`
(line 547). -/
noncomputable def helicalResonance21LatticeMatrix (c T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * Real.pi, -c; 0, T]

/-- Determinant `Δ = det 𝒯 = 2π T` of the `(m, n) = (2, 1)` lattice generator matrix,
independent of the phase shift `c` (line 547). -/
theorem helicalResonance21_lattice_det_eq (c T : ℝ) :
    Matrix.det (helicalResonance21LatticeMatrix c T) = 2 * Real.pi * T := by
  dsimp [helicalResonance21LatticeMatrix]
  rw [Matrix.det_fin_two]
  simp

/-- **Loop magnetic flux integral (eq. (29))**: for `(m, n) = (2, 1)` and
the `2π`-periodic `u`-orbit `γ(t) = (ψ₀, ϑ₀ + t, φ₀ + 2t)` (`t ∈ [0, 2π]`), the line integral
`Φ = ∫_γ A^♭` equals `-2π Ψ(ψ₀, ϑ₀, φ₀)`. -/
theorem helicalResonance21_loopFlux_eq (w₁ w₂ ε ζ : ℝ) (f : ℝ → ℝ) (ψ₀ ϑ₀ φ₀ : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      (ψ₀ * 1 + helicalPotentialPhi w₁ w₂ ε ζ 2 1 f ψ₀ (ϑ₀ + t) (φ₀ + 2 * t) * 2)) =
      -(2 * Real.pi) * helicalFlux w₁ w₂ ε ζ 2 1 f ψ₀ ϑ₀ φ₀ := by
  have hconst : ∀ t : ℝ,
      helicalPotentialPhi w₁ w₂ ε ζ 2 1 f ψ₀ (ϑ₀ + t) (φ₀ + 2 * t) =
        helicalPotentialPhi w₁ w₂ ε ζ 2 1 f ψ₀ ϑ₀ φ₀ := by
    intro t
    dsimp [helicalPotentialPhi]
    congr 1; congr 1; congr 1; congr 1
    simp
    ring
  simp_rw [hconst]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  dsimp [helicalFlux]
  simp
  ring

/-- **Theorem 3' specialization for `(m, n) = (2, 1)`** (`main.tex` line 547): since the `u`-orbits
of `u = ∂_ϑ + 2 ∂_φ` are closed with constant period `τ = 2π` and `Δ(Ψ) = det 𝒯(Ψ) = 2π T(Ψ)`,
Theorem 3' on `ALFoliatedSpace` yields `dV/dΨ = 2π T(Ψ) / ρ̂(Ψ)`. -/
theorem helicalResonance21_thm3Prime
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (ρ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
    (hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0)
    (c T : ℝ → ℝ) (hT : ContDiff ℝ ∞ T)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1] *
        helicalResonance21LatticeMatrix (c x.2) (T x.2) = 1)
    (Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt
      (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        (-alVolumeDensity Ω θ₁ θ₂ Ψ'))
      (2 * Real.pi * T Ψ₁ / harmonicDensity
        (fun θ₁ θ₂ Ψ' ↦ ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
          else (θ₂ : AddCircle (1 : ℝ))), Ψ')) Ψ₁) Ψ₁ := by
  have hmat (x : ALFoliatedSpace) :
      !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1] *
        periodicOrbitLatticeMatrix (2 * Real.pi) (c x.2) (T x.2) = 1 := by
    have h := h_inv x
    rwa [helicalResonance21LatticeMatrix, ← periodicOrbitLatticeMatrix_def] at h
  exact hasDerivAt_enclosedVolume_thm3Prime_periodic Ω B u n ρ hρ
    (fun _ ↦ 2 * Real.pi) c T contDiff_const hT h_ham hnΨ hmat Ψ₀ Ψ₁

/-- **Theorem 4 specialization for `(m, n) = (2, 1)`** (`main.tex` line 617): linking the
nowhere-zero density `ρ` on `ALFoliatedSpace` to the toroidal component `B^φ = 1 / √|g|` of
`helicalField` (`hρ_eq`), and evaluating the loop flux `Φ(Ψ) = ∫_γ A^♭` along `u`-orbits
`t ↦ (ψ₀(Ψ), ϑ₀(Ψ) + t, φ₀(Ψ) + 2t)` on level sets `helicalFlux ... = Ψ` near `Ψ₁` (`hΨ`),
gives `Φ(Ψ) = -2π Ψ` locally and `T(Ψ₁) / ρ̂(Ψ₁) = T̄_B(Ψ₁)`, so the 3D shell volume `V(Ψ)` of
`Ω` satisfies both `dV/dΨ = -T̄_B(Ψ₁) (dΦ/dΨ)(Ψ₁)` and `dV/dΨ = 2π T̄_B(Ψ₁)`. -/
theorem helicalResonance21_thm4
    (B₀ R₀ w₁ w₂ ε ζ : ℝ) (f : ℝ → ℝ) (hB₀ : 0 < B₀) (hR₀ : 0 < R₀)
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (ρ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
    (hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0)
    (c T : ℝ → ℝ) (hT : ContDiff ℝ ∞ T)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1] *
        helicalResonance21LatticeMatrix (c x.2) (T x.2) = 1)
    (ψ_al ϑ_al φ_al : ℝ → ℝ → ℝ → ℝ)
    (hρ_eq : ∀ θ₁ θ₂ Ψ : ℝ,
      ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
        else (θ₂ : AddCircle (1 : ℝ))), Ψ) =
        helicalField B₀ R₀ w₁ w₂ ε ζ 2 1 f (ψ_al θ₁ θ₂ Ψ) (ϑ_al θ₁ θ₂ Ψ) (φ_al θ₁ θ₂ Ψ) 2)
    (hψ_dom : ∀ θ₁ θ₂ Ψ : ℝ, 0 < ψ_al θ₁ θ₂ Ψ ∧ ψ_al θ₁ θ₂ Ψ < B₀ * R₀ ^ 2)
    (ψ₀ ϑ₀ φ₀ : ℝ → ℝ) (Ψ₀ Ψ₁ : ℝ)
    (hΨ : ∀ᶠ Ψ in nhds Ψ₁, helicalFlux w₁ w₂ ε ζ 2 1 f (ψ₀ Ψ) (ϑ₀ Ψ) (φ₀ Ψ) = Ψ) :
    let Φ : ℝ → ℝ := fun Ψ ↦
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (ψ₀ Ψ * 1 +
          helicalPotentialPhi w₁ w₂ ε ζ 2 1 f (ψ₀ Ψ) (ϑ₀ Ψ + t) (φ₀ Ψ + 2 * t) * 2)
    let Tbar_B : ℝ → ℝ := fun Ψ ↦
      T Ψ * ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        helicalVolumeFactor B₀ R₀ (ψ_al θ₁ θ₂ Ψ) (ϑ_al θ₁ θ₂ Ψ)
    let V : ℝ → ℝ := fun Ψ ↦
      ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        (-alVolumeDensity Ω θ₁ θ₂ Ψ')
    HasDerivAt V (-(Tbar_B Ψ₁ * deriv Φ Ψ₁)) Ψ₁ ∧
      HasDerivAt V (2 * Real.pi * Tbar_B Ψ₁) Ψ₁ := by
  intro Φ Tbar_B V
  have hV3p := helicalResonance21_thm3Prime Ω B u n ρ hρ c T hT h_ham hnΨ h_inv Ψ₀ Ψ₁
  let ρ_coord : ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ Ψ' ↦
    ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
      else (θ₂ : AddCircle (1 : ℝ))), Ψ')
  have hinv_rho : harmonicDensityInv ρ_coord Ψ₁ =
      ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        helicalVolumeFactor B₀ R₀ (ψ_al θ₁ θ₂ Ψ₁) (ϑ_al θ₁ θ₂ Ψ₁) := by
    rw [harmonicDensityInv_def]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
    obtain ⟨hψ0, hψ1⟩ := hψ_dom θ₁ θ₂ Ψ₁
    have hsg : helicalVolumeFactor B₀ R₀ (ψ_al θ₁ θ₂ Ψ₁) (ϑ_al θ₁ θ₂ Ψ₁) ≠ 0 :=
      (helicalMajorRadius_pos_and_volumeFactor_pos hB₀ hR₀ hψ0 hψ1).2.ne'
    dsimp [ρ_coord]
    rw [hρ_eq]
    have hbf : helicalField B₀ R₀ w₁ w₂ ε ζ 2 1 f
        (ψ_al θ₁ θ₂ Ψ₁) (ϑ_al θ₁ θ₂ Ψ₁) (φ_al θ₁ θ₂ Ψ₁) 2 =
        1 / helicalVolumeFactor B₀ R₀ (ψ_al θ₁ θ₂ Ψ₁) (ϑ_al θ₁ θ₂ Ψ₁) := rfl
    rw [hbf, one_div_one_div]
  have hTbar_eq : 2 * Real.pi * T Ψ₁ / harmonicDensity ρ_coord Ψ₁ = 2 * Real.pi * Tbar_B Ψ₁ := by
    rw [div_eq_mul_one_div, one_div_harmonicDensity, hinv_rho]
    dsimp [Tbar_B]
    ring
  have hV2 : HasDerivAt V (2 * Real.pi * Tbar_B Ψ₁) Ψ₁ :=
    hTbar_eq ▸ hV3p
  have hΦ_ev : Φ =ᶠ[nhds Ψ₁] fun Ψ ↦ -(2 * Real.pi) * Ψ := by
    filter_upwards [hΨ] with Ψ hΨ_eq
    dsimp [Φ]
    rw [helicalResonance21_loopFlux_eq, hΨ_eq]
  have hΦ_deriv : deriv Φ Ψ₁ = -(2 * Real.pi) := by
    have hd : HasDerivAt (fun Ψ' : ℝ ↦ -(2 * Real.pi) * Ψ') (-(2 * Real.pi)) Ψ₁ := by
      simpa using (hasDerivAt_id Ψ₁).const_mul (-(2 * Real.pi))
    exact (hd.congr_of_eventuallyEq hΦ_ev).deriv
  have hval : -(Tbar_B Ψ₁ * deriv Φ Ψ₁) = 2 * Real.pi * Tbar_B Ψ₁ := by
    rw [hΦ_deriv]
    ring
  exact ⟨hval ▸ hV2, hV2⟩

section NonVacuity

private instance instFactOnePosHelical : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private noncomputable def helicalWitnessRhoLift (θ : AddCircle (1 : ℝ)) : ℝ :=
  Quotient.liftOn' θ
    (fun t : ℝ ↦ helicalField 1 2 (1 / 4) 1 0 0 2 1 (fun ψ ↦ ψ - 4)
      (1 / 2) (2 * Real.pi * t) 0 2)
    fun a b hab ↦ by
      rw [QuotientAddGroup.leftRel_apply] at hab
      obtain ⟨k, hk⟩ := hab; simp only [zsmul_eq_mul, mul_one] at hk
      rw [show b = a + (k : ℝ) by linarith]
      have hper : 2 * Real.pi * (a + (k : ℝ)) = 2 * Real.pi * a + (k : ℤ) * (2 * Real.pi) := by
        ring
      change 1 / helicalVolumeFactor 1 2 (1 / 2) (2 * Real.pi * a) =
        1 / helicalVolumeFactor 1 2 (1 / 2) (2 * Real.pi * (a + (k : ℝ)))
      dsimp [helicalVolumeFactor, helicalMajorRadius]; rw [hper, Real.cos_add_int_mul_two_pi]

private theorem contMDiff_helicalWitnessRhoLift :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ helicalWitnessRhoLift := by
  set r := helicalMinorRadius 1 2 (1 / 2)
  obtain ⟨hr0, _⟩ := helicalMinorRadius_bounds (B₀ := 1) (R₀ := 2) (ψ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hden_ne : ∀ t : ℝ, (2 : ℝ) - r * Real.cos (2 * Real.pi * t) ≠ 0 := fun t ↦ by
    linarith [mul_le_of_le_one_right hr0.le (Real.cos_le_one (2 * Real.pi * t))]
  have hR_sm : ContDiff ℝ ∞
      (fun t : ℝ ↦ ((2 : ℝ) ^ 2 - r ^ 2) / ((2 : ℝ) - r * Real.cos (2 * Real.pi * t))) :=
    contDiff_const.div (contDiff_const.sub
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))) hden_ne
  have hsmooth : ContDiff ℝ ∞
      (fun t : ℝ ↦ helicalField 1 2 (1 / 4) 1 0 0 2 1 (fun ψ ↦ ψ - 4)
        (1 / 2) (2 * Real.pi * t) 0 2) :=
    contDiff_const.div ((hR_sm.pow 2).div_const _) fun t ↦
      div_ne_zero (pow_ne_zero 2 (div_ne_zero (by nlinarith) (hden_ne t))) (by norm_num)
  exact ((AddCircle.isLocalDiffeomorph_coe 1 ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl).mp hsmooth.contMDiff

private theorem contMDiff_helicalALConstSection (v : ALModelTangent) :
    let s : ∀ x : ALFoliatedSpace, TangentSpace alModelWithCorners x := fun _ ↦ v
    ContMDiff alModelWithCorners (alModelWithCorners.prod 𝓘(ℝ, ALModelTangent)) ∞
      (fun x ↦ Bundle.TotalSpace.mk (F := ALModelTangent) x (s x)) := by
  intro s x₀; rw [Bundle.contMDiffAt_section_iff]
  have hderiv : ∀ x ∈ (extChartAt alModelWithCorners x₀).source,
      fderivWithin ℝ (fun w : ALModelTangent ↦
          extChartAt alModelWithCorners x₀ ((extChartAt alModelWithCorners x).symm w))
        (Set.range alModelWithCorners) (extChartAt alModelWithCorners x x) =
        ContinuousLinearMap.id ℝ ALModelTangent := by
    intro x hx
    have hx_i (i : Fin 2) : x.1 i ∈ (extChartAt 𝓘(ℝ) (x₀.1 i)).source := by
      rw [extChartAt_prod, PartialEquiv.prod_source, TauCeti.extChartAt_pi,
        PartialEquiv.pi_source] at hx
      exact hx.1 i (Set.mem_univ i)
    let g : Fin 2 → ℝ → ℝ :=
      fun i t ↦ extChartAt 𝓘(ℝ) (x₀.1 i) ((extChartAt 𝓘(ℝ) (x.1 i)).symm t)
    let t₀ : Fin 2 → ℝ := fun i ↦ extChartAt 𝓘(ℝ) (x.1 i) (x.1 i)
    have hg (i : Fin 2) : HasFDerivAt (g i) (ContinuousLinearMap.id ℝ ℝ) (t₀ i) := by
      have ha_chart : x.1 i ∈ (chartAt ℝ (x₀.1 i)).source :=
        (extChartAt_source 𝓘(ℝ) (x₀.1 i)).symm ▸ hx_i i
      obtain ⟨k, hk⟩ := AddCircle.exists_eventuallyEq_add_zsmul
        (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ (x.1 i)) hy)
        (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ (x₀.1 i)) hy)
        (mem_chart_source ℝ (x.1 i)) ha_chart
      have htend : Tendsto (extChartAt 𝓘(ℝ) (x.1 i)).symm (𝓝 (t₀ i)) (𝓝 (x.1 i)) := by
        have hc := (continuousAt_extChartAt_symm (I := 𝓘(ℝ)) (x.1 i)).tendsto
        rwa [(extChartAt 𝓘(ℝ) (x.1 i)).left_inv (mem_extChartAt_source (x.1 i))] at hc
      have h2 : (fun t ↦ chartAt ℝ (x.1 i) ((extChartAt 𝓘(ℝ) (x.1 i)).symm t)) =ᶠ[𝓝 (t₀ i)]
          id := by
        filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ)) (x.1 i)).mem_nhds
          (mem_extChartAt_target (I := 𝓘(ℝ)) (x.1 i))] with t ht
        exact (extChartAt 𝓘(ℝ) (x.1 i)).right_inv ht
      have h3 : g i =ᶠ[𝓝 (t₀ i)] fun t ↦ t + k • (1 : ℝ) := by
        filter_upwards [hk.comp_tendsto htend, h2] with t ht1 ht2
        exact ht1.trans (congrArg (· + k • (1 : ℝ)) ht2)
      exact ((hasFDerivAt_id (t₀ i)).add_const (k • (1 : ℝ))).congr_of_eventuallyEq h3
    have hfst : HasFDerivAt (fun w : ALModelTangent ↦ fun i : Fin 2 ↦ g i (w.1 i))
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ) (t₀, x.2) := by
      refine (hasFDerivAt_pi.mpr fun i ↦ (hg i).comp (t₀, x.2)
          ((ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).hasFDerivAt).congr_fderiv ?_
      ext <;> simp
    have hΦ : HasFDerivAt (fun w : ALModelTangent ↦ (fun i : Fin 2 ↦ g i (w.1 i), w.2))
        (ContinuousLinearMap.id ℝ ALModelTangent) (t₀, x.2) :=
      hfst.prodMk (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).hasFDerivAt
    have hΦeq : (fun w : ALModelTangent ↦
        extChartAt alModelWithCorners x₀ ((extChartAt alModelWithCorners x).symm w)) =
        fun w : ALModelTangent ↦ (fun i : Fin 2 ↦ g i (w.1 i), w.2) := by
      funext w; rw [extChartAt_prod, TauCeti.extChartAt_pi, extChartAt_model_space_eq_id]; rfl
    have hz₀ : extChartAt alModelWithCorners x x = (t₀, x.2) := by
      rw [extChartAt_prod, TauCeti.extChartAt_pi, extChartAt_model_space_eq_id]; rfl
    rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hΦeq, hz₀, hΦ.fderiv]
  have heq : (fun x ↦ (trivializationAt ALModelTangent (TangentSpace alModelWithCorners) x₀
      ⟨x, s x⟩).2) =ᶠ[𝓝 x₀] (fun _ ↦ v) := by
    filter_upwards [extChartAt_source_mem_nhds (I := alModelWithCorners) x₀] with x hx
    rw [TangentBundle.trivializationAt_apply]
    exact congrArg (fun L : ALModelTangent →L[ℝ] ALModelTangent ↦ L v) (hderiv x hx)
  exact contMDiffAt_const.congr_of_eventuallyEq heq

private theorem wedge3_apply_helper
    (θ₀ θ₁ θ₂ : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 1)
    (x : ALFoliatedSpace) (v : Fin 3 → TangentSpace alModelWithCorners x) :
    (SmoothForm.wedge (SmoothForm.wedge θ₀ θ₁) θ₂).1 x v =
      θ₀.1 x ![v 0] * θ₁.1 x ![v 1] * θ₂.1 x ![v 2] -
      θ₀.1 x ![v 0] * θ₁.1 x ![v 2] * θ₂.1 x ![v 1] -
      θ₀.1 x ![v 1] * θ₁.1 x ![v 0] * θ₂.1 x ![v 2] +
      θ₀.1 x ![v 1] * θ₁.1 x ![v 2] * θ₂.1 x ![v 0] +
      θ₀.1 x ![v 2] * θ₁.1 x ![v 0] * θ₂.1 x ![v 1] -
      θ₀.1 x ![v 2] * θ₁.1 x ![v 1] * θ₂.1 x ![v 0] := by
  have h1 (f : Fin 1 → TangentSpace alModelWithCorners x) : f = ![f 0] := by ext i; fin_cases i; rfl
  have h2 (f : Fin 2 → TangentSpace alModelWithCorners x) : f = ![f 0, f 1] := by
    ext i; fin_cases i <;> rfl
  have ha0 (a : Fin 2) (σ : Equiv.Perm (Fin 1)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 0 = a := Equiv.Perm.decomposeFin_symm_apply_zero a σ
  have hw11 (u : Fin 2 → TangentSpace alModelWithCorners x) :
      (SmoothForm.wedge θ₀ θ₁).1 x u =
        θ₀.1 x ![u 0] * θ₁.1 x ![u 1] - θ₀.1 x ![u 1] * θ₁.1 x ![u 0] := by
    rw [SmoothForm.wedge_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
      Fin.sum_univ_one]
    simp [h1, ha0, smul_eq_mul]; ring
  have hb0 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 0 = a := Equiv.Perm.decomposeFin_symm_apply_zero a σ
  have hb1 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 1 = (Equiv.swap 0 a) (σ 0).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ σ a 0
  have hb2 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 2 = (Equiv.swap 0 a) (σ 1).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ σ a 1
  have hsw01 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := rfl
  have hsw02 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := rfl
  rw [SmoothForm.wedge_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simp [h2, h1, hw11, hb0, hb1, hb2, hsw01, hsw02, smul_eq_mul]; ring

/-- **Intended-domain non-vacuity witness for `(m, n) = (2, 1)`**: on `ALFoliatedSpace` with the
paper's standard parameters (`B₀ = 1, R₀ = 2, w₁ = 1/4, w₂ = 1, ζ = 0, f(ψ) = ψ - 4`, `main.tex`
eq. (19)) and `ε = 0`, non-constant density
`ρ(θ₁, θ₂, Ψ) = helicalField 1 2 (1/4) 1 0 0 2 1 (fun ψ ↦ ψ - 4) (1/2) (2π θ₁) 0 2`,
lattice parameters `c = 0, T = 1`, `u = (1 / (2π)) ∂_{θ₁}`, `B = ρ ∂_{θ₂}`, `n = ∂_Ψ`,
3-form `Ω = -((2π * 1) * smoothInv ρ hρ) • dθ₁ ∧ dθ₂ ∧ dΨ`, and level-set branch
`ψ₀(Ψ) = (1 + √(1 + 32 Ψ)) / 8` near `Ψ₁ = 1`, all hypotheses of `helicalResonance21_thm3Prime`
and `helicalResonance21_thm4` hold jointly. -/
theorem nonvacuity_helicalResonance21_example :
    ∃ (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
      (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
        (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
      (ρ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
      (c T : ℝ → ℝ)
      (ψ_al ϑ_al φ_al : ℝ → ℝ → ℝ → ℝ)
      (ψ₀ ϑ₀ φ₀ : ℝ → ℝ),
      (∀ x : ALFoliatedSpace, ρ x ≠ 0) ∧
      ContDiff ℝ ∞ T ∧
      (fluxForm Ω B).interior u = alFluxForm ∧
      alFluxForm.interior n = SmoothForm.ofFunction 1 ∧
      (∀ x : ALFoliatedSpace,
        !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1] *
          helicalResonance21LatticeMatrix (c x.2) (T x.2) = 1) ∧
      (∀ θ₁ θ₂ Ψ : ℝ,
        ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
          else (θ₂ : AddCircle (1 : ℝ))), Ψ) =
          helicalField 1 2 (1 / 4) 1 0 0 2 1 (fun ψ ↦ ψ - 4)
            (ψ_al θ₁ θ₂ Ψ) (ϑ_al θ₁ θ₂ Ψ) (φ_al θ₁ θ₂ Ψ) 2) ∧
      (∀ θ₁ θ₂ Ψ : ℝ, 0 < ψ_al θ₁ θ₂ Ψ ∧ ψ_al θ₁ θ₂ Ψ < 1 * 2 ^ 2) ∧
      (∀ᶠ Ψ in nhds (1 : ℝ),
        helicalFlux (1 / 4) 1 0 0 2 1 (fun ψ ↦ ψ - 4) (ψ₀ Ψ) (ϑ₀ Ψ) (φ₀ Ψ) = Ψ) ∧
      HasDerivAt
        (fun Ψ ↦ ∫ Ψ' in (0 : ℝ)..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
          (-alVolumeDensity Ω θ₁ θ₂ Ψ'))
        (2 * Real.pi * 1 * ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
          helicalVolumeFactor 1 2 (ψ_al θ₁ θ₂ 1) (ϑ_al θ₁ θ₂ 1)) 1 := by
  let ρ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯ :=
    ⟨fun x ↦ helicalWitnessRhoLift (x.1 0),
      contMDiff_helicalWitnessRhoLift.comp (contMDiff_apply.comp contMDiff_fst)⟩
  have hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0 := by
    intro x; obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 0)
    change helicalWitnessRhoLift (x.1 0) ≠ 0; rw [← ht]
    exact (one_div_pos.mpr (helicalMajorRadius_pos_and_volumeFactor_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2).ne'
  let u : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯ :=
    ⟨fun _ ↦ ((Pi.single 0 ((2 * Real.pi)⁻¹) : Fin 2 → ℝ), 0), contMDiff_helicalALConstSection _⟩
  let B : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯ :=
    ρ • (⟨fun _ ↦ ((Pi.single 1 1 : Fin 2 → ℝ), 0), contMDiff_helicalALConstSection _⟩ :
      Cₛ^∞⟮alModelWithCorners; ALModelTangent,
        (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
  let n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯ :=
    ⟨fun _ ↦ ((0 : Fin 2 → ℝ), 1), contMDiff_helicalALConstSection _⟩
  let Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯ := ⟨fun _ ↦ 2 * Real.pi, contMDiff_const⟩
  let Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3 :=
    -(Δ * smoothInv ρ hρ) • alCoordVolumeForm
  have hB0 : ∀ x, (B x).1 0 = 0 := fun x ↦ by
    rw [ContMDiffSection.smul_apply]; change ρ x * (Pi.single 1 1 : Fin 2 → ℝ) 0 = 0; simp
  have hB1 : ∀ x, (B x).1 1 = ρ x := fun x ↦ by
    rw [ContMDiffSection.smul_apply]; change ρ x * (Pi.single 1 1 : Fin 2 → ℝ) 1 = ρ x; simp
  have hB2 : ∀ x, (B x).2 = 0 := fun x ↦ by
    rw [ContMDiffSection.smul_apply]; change ρ x * (0 : ℝ) = 0; simp
  have hu0 : ∀ x, (u x).1 0 = (2 * Real.pi)⁻¹ := fun _ ↦ by
    change (Pi.single 0 ((2 * Real.pi)⁻¹) : Fin 2 → ℝ) 0 = (2 * Real.pi)⁻¹; simp
  have hu1 : ∀ x, (u x).1 1 = 0 := fun _ ↦ by
    change (Pi.single 0 ((2 * Real.pi)⁻¹) : Fin 2 → ℝ) 1 = 0; simp
  have h_ham : (fluxForm Ω B).interior u = alFluxForm := by
    ext x w; have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [SmoothForm.interior_apply, fluxForm_apply]
    have hvec : Matrix.vecCons (B x) (Matrix.vecCons (u x) w) = ![B x, u x, w 0] := by
      rw [hw]; ext i; fin_cases i <;> rfl
    rw [hvec, alFluxForm_apply]; dsimp [Ω, Δ]
    rw [SmoothForm.smul_contMDiffMap_apply, alCoordVolumeForm_def, wedge3_apply_helper]
    have hΔx : (Δ * smoothInv ρ hρ) x = 2 * Real.pi * (ρ x)⁻¹ := by
      rw [ContMDiffMap.coe_mul, Pi.mul_apply, smoothInv_apply]; rfl
    have hu2 : (u x).2 = 0 := rfl
    rw [ContMDiffMap.coe_neg, Pi.neg_apply, hΔx]
    simp only [smul_eq_mul, alAngleForm_apply, alFluxForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, hB0 x, hB1 x, hB2 x, hu0 x, hu1 x, hu2]
    have hinv_rho : (ρ x)⁻¹ * ρ x = 1 := inv_mul_cancel₀ (hρ x)
    have hinv_pi : (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ Real.two_pi_pos.ne'
    linear_combination (w 0).2 * ((2 * Real.pi) * (2 * Real.pi)⁻¹) * hinv_rho + (w 0).2 * hinv_pi
  have hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1 := by
    ext x v
    rw [SmoothForm.interior_apply, alFluxForm_apply, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply]
    rfl
  have h_inv : ∀ x : ALFoliatedSpace,
      !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1] *
        helicalResonance21LatticeMatrix 0 1 = 1 := by
    intro x; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [helicalResonance21LatticeMatrix, hB0 x, hB1 x, hu0 x, hu1 x, inv_mul_cancel₀ (hρ x)]
    linear_combination inv_mul_cancel₀ Real.two_pi_pos.ne'
  let ψ_al : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1 / 2
  let ϑ_al : ℝ → ℝ → ℝ → ℝ := fun θ₁ _ _ ↦ 2 * Real.pi * θ₁
  let φ_al : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let ψ₀ : ℝ → ℝ := fun Ψ ↦ (1 + Real.sqrt (1 + 32 * Ψ)) / 8
  have hΨ : ∀ᶠ Ψ in nhds (1 : ℝ),
      helicalFlux (1 / 4) 1 0 0 2 1 (fun ψ ↦ ψ - 4) (ψ₀ Ψ) 0 0 = Ψ := by
    filter_upwards [eventually_gt_nhds (zero_lt_one' ℝ)] with Ψ hΨpos
    have hsq : Real.sqrt (1 + 32 * Ψ) ^ 2 = 1 + 32 * Ψ := Real.sq_sqrt (by linarith)
    simp only [helicalFlux, helicalPotentialPhi, ψ₀]; linear_combination (1 / 32 : ℝ) * hsq
  have hthm4 := helicalResonance21_thm4 1 2 (1 / 4) 1 0 0 (fun ψ ↦ ψ - 4)
    (by norm_num) (by norm_num) Ω B u n ρ hρ (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const
    h_ham hnΨ h_inv ψ_al ϑ_al φ_al (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩) ψ₀ (fun _ ↦ 0) (fun _ ↦ 0) 0 1 hΨ
  refine ⟨Ω, B, u, n, ρ, fun _ ↦ 0, fun _ ↦ 1, ψ_al, ϑ_al, φ_al, ψ₀, fun _ ↦ 0, fun _ ↦ 0,
    hρ, contDiff_const, h_ham, hnΨ, h_inv, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩, hΨ, ?_⟩
  have h2 := hthm4.2; rw [← mul_assoc] at h2; exact h2
end NonVacuity
end Papers.arxiv_2510_01957
