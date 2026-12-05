module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anika Beckers and Niklas Kolbe,
"The Lax--Friedrichs method in one-dimensional hemodynamics", arXiv:2501.16115 (v1),
https://arxiv.org/abs/2501.16115 (DOI: 10.1080/10255842.2025.2532027). Original paper
copyright (c) 2025 Anika Beckers and Niklas Kolbe, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Reduced One-Dimensional Blood Flow Models in an Elastic Vessel

Formalization of reduced one-dimensional hemodynamic models for blood flow in a cylindrical elastic
vessel: Hagen--Poiseuille flow and viscous wall friction, elastic and Voigt--Kelvin viscoelastic
pressure laws, the pressure primitive `P(A)` and conservative reformulation, flow and velocity PDE
equivalences, conservative velocity-form characterization, velocity-dependent pressures, and the
generalized total pressure.

## Main declarations

- **Geometry, Hagen--Poiseuille profile & viscous source**:
  `Hemodynamics.vesselRadius`, `Hemodynamics.viscousWallSource`,
  `Hemodynamics.hagenPoiseuilleProfile`, `meanVelocity_hagenPoiseuilleProfile`,
  `momentumFluxCoeff_hagenPoiseuilleProfile`, `momentumFluxCoeff_iff_profileExp`,
  `momentumFluxCoeff_nine`, `profileExp_eleven_tenths`,
  `viscousWallSource_hagenPoiseuilleProfile`.
- **Pressure laws, primitive & parabolic reduction**:
  `Hemodynamics.wallStiffness`, `Hemodynamics.vascularPressure`, `Hemodynamics.vascularPressureInv`,
  `strictMonoOn_vascularPressure`, `hasDerivAt_vascularPressure`, `Hemodynamics.pressurePrimitive`,
  `hasDerivAt_pressurePrimitive`, `pressurePrimitive_eq`,
  `mul_vascularPressure_sub_pressurePrimitive`, `Hemodynamics.viscoelasticPressure`,
  `viscoelasticPressure_parabolic_reduction`.
- **PDE forms, conservative characterization & total pressure**:
  `Hemodynamics.IsFlowSolution`, `Hemodynamics.IsVelocitySolution`,
  `Hemodynamics.IsConservativeFlowSolution`, `isFlowSolution_iff_isVelocitySolution`,
  `isFlowSolution_iff_isConservativeFlowSolution`, `Hemodynamics.velMomentumCoeffA`,
  `Hemodynamics.velMomentumCoeffU`, `Hemodynamics.IsConservativeVelocitySystem`,
  `isConservativeVelocitySystem_curve_iff_partials`, `isConservativeVelocitySystem_iff_partials`,
  `isConservativeVelocitySystem_iff_eq_one`, `deriv_half_sq_add_div_eq`,
  `not_exists_flux_flowForm_of_velocityPressure`, `Hemodynamics.generalizedTotalPressure`.

## Source correspondence

Formalizes Section 2 (`\label{sec:model}`, lines 104--194) and Section 5.1 (line 348) of
Anika Beckers and Niklas Kolbe, *The Lax--Friedrichs method in one-dimensional hemodynamics*
(`arXiv:2501.16115v1`):
- Eqs. (1)--(3) `\label{eq:systemQ}`, `\label{eq:hpflow}`: `IsFlowSolution`, `vesselRadius`,
  `viscousWallSource`, `hagenPoiseuilleProfile`, and Smith et al. benchmark (`ψ = 9, α = 11 / 10`).
- Eqs. (4)--(6) `\label{eq:commonpressure}`, `\label{eq:pressurelong}`, `\label{eq:parabolicterm}`:
  `wallStiffness`, `vascularPressure`, `vascularPressureInv`, `viscoelasticPressure`,
  `viscoelasticPressure_parabolic_reduction`.
- Eqs. (7)--(8) `\label{eq:systemu}`, `\label{eq:flow2conservative}`: `IsVelocitySolution`,
  `pressurePrimitive`, `IsConservativeFlowSolution`, and equivalence theorems.
- Proposition 2.1 (`\label{eq:vel2variant}`), Remark 2.2, and Section 5.1 total pressure:
  `IsConservativeVelocitySystem`, `isConservativeVelocitySystem_iff_eq_one`,
  `deriv_half_sq_add_div_eq`, `not_exists_flux_flowForm_of_velocityPressure`,
  `generalizedTotalPressure`.

-/

@[expose] public section

namespace Papers.arxiv_2501_16115.Hemodynamics

open MeasureTheory Set intervalIntegral

/-! ### Cross-sectional radius, Hagen--Poiseuille profile, and viscous wall source -/

/-- Cross-sectional vessel radius `R = √(A / π)` corresponding to cross-sectional area `A`. -/
noncomputable def vesselRadius (A : ℝ) : ℝ := √(A / Real.pi)

/-- Definitional expansion of `Hemodynamics.vesselRadius`. -/
theorem vesselRadius_def (A : ℝ) : vesselRadius A = √(A / Real.pi) := rfl

@[simp, grind =]
theorem vesselRadius_zero : vesselRadius 0 = 0 := by simp [vesselRadius_def]

/-- Nonnegativity of `Hemodynamics.vesselRadius`. -/
theorem vesselRadius_nonneg (A : ℝ) : 0 ≤ vesselRadius A := by
  rw [vesselRadius_def]; exact Real.sqrt_nonneg _

/-- Positivity of `Hemodynamics.vesselRadius` for strictly positive cross-sectional area. -/
theorem vesselRadius_pos {A : ℝ} (hA : 0 < A) : 0 < vesselRadius A := by
  rw [vesselRadius_def]; exact Real.sqrt_pos.mpr (div_pos hA Real.pi_pos)

/-- Area identity `π * R ^ 2 = A` for `A ≥ 0`. -/
@[simp, grind =]
theorem pi_mul_vesselRadius_sq {A : ℝ} (hA : 0 ≤ A) : Real.pi * vesselRadius A ^ 2 = A := by
  rw [vesselRadius_def, Real.sq_sqrt (div_nonneg hA Real.pi_pos.le)]; field_simp

/-- Area identity `R ^ 2 * π = A` for `A ≥ 0`. -/
theorem vesselRadius_sq_mul_pi {A : ℝ} (hA : 0 ≤ A) : vesselRadius A ^ 2 * Real.pi = A := by
  rw [mul_comm, pi_mul_vesselRadius_sq hA]

/-- Radius of a circular cross-section of area `π * R ^ 2` for `R ≥ 0`. -/
theorem vesselRadius_pi_mul_sq {R : ℝ} (hR : 0 ≤ R) : vesselRadius (Real.pi * R ^ 2) = R := by
  rw [vesselRadius_def, mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.sqrt_sq hR]

/-- Viscous wall-shear momentum source `2 * μ * R * ∂_r v(R)` for dynamic viscosity `μ`,
cross-sectional area `A`, and radial velocity profile `v`. -/
noncomputable def viscousWallSource (μ A : ℝ) (v : ℝ → ℝ) : ℝ :=
  2 * μ * vesselRadius A * deriv v (vesselRadius A)

/-- Definitional expansion of `Hemodynamics.viscousWallSource`. -/
theorem viscousWallSource_def (μ A : ℝ) (v : ℝ → ℝ) :
    viscousWallSource μ A v = 2 * μ * vesselRadius A * deriv v (vesselRadius A) := rfl

@[simp, grind =]
theorem viscousWallSource_zero_viscosity (A : ℝ) (v : ℝ → ℝ) :
    viscousWallSource 0 A v = 0 := by simp [viscousWallSource_def]

@[simp, grind =]
theorem viscousWallSource_zero_area (μ : ℝ) (v : ℝ → ℝ) :
    viscousWallSource μ 0 v = 0 := by simp [viscousWallSource_def]

@[simp]
theorem viscousWallSource_const (μ A c : ℝ) :
    viscousWallSource μ A (fun _ ↦ c) = 0 := by simp [viscousWallSource_def]

/-- Hagen--Poiseuille radial velocity profile `u * ((ψ + 2) / ψ) * (1 - r ^ ψ / R ^ ψ)` with
average axial velocity `u`, vessel radius `R`, profile exponent `ψ`, and radial coordinate `r`. -/
noncomputable def hagenPoiseuilleProfile (u R ψ r : ℝ) : ℝ :=
  u * ((ψ + 2) / ψ) * (1 - r ^ ψ / R ^ ψ)

/-- Definitional expansion of `Hemodynamics.hagenPoiseuilleProfile`. -/
theorem hagenPoiseuilleProfile_def (u R ψ r : ℝ) :
    hagenPoiseuilleProfile u R ψ r = u * ((ψ + 2) / ψ) * (1 - r ^ ψ / R ^ ψ) := rfl

@[simp, grind =]
theorem hagenPoiseuilleProfile_zero_vel (R ψ r : ℝ) :
    hagenPoiseuilleProfile 0 R ψ r = 0 := by simp [hagenPoiseuilleProfile_def]

/-- No-slip boundary condition at the vessel wall `r = R` (`0 < R`). -/
@[simp, grind =]
theorem hagenPoiseuilleProfile_self (u : ℝ) {R : ℝ} (ψ : ℝ) (hR : 0 < R) :
    hagenPoiseuilleProfile u R ψ R = 0 := by
  rw [hagenPoiseuilleProfile_def, div_self (Real.rpow_pos_of_pos hR ψ).ne', sub_self, mul_zero]

/-- Centerline velocity at `r = 0` for `0 < ψ`. -/
@[simp, grind =]
theorem hagenPoiseuilleProfile_zero (u R : ℝ) {ψ : ℝ} (hψ : 0 < ψ) :
    hagenPoiseuilleProfile u R ψ 0 = u * ((ψ + 2) / ψ) := by
  rw [hagenPoiseuilleProfile_def, Real.zero_rpow hψ.ne', zero_div, sub_zero, mul_one]

private lemma intervalIntegrable_rpow_of_pos {p R : ℝ} (hp : 0 < p) :
    IntervalIntegrable (fun r : ℝ ↦ r ^ p) volume 0 R :=
  (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).intervalIntegrable 0 R

private lemma mul_rpow_of_nonneg {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) :
    r * r ^ p = r ^ (p + 1) := by
  rcases eq_or_lt_of_le hr with rfl | _
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_one_add' hr (by linarith), add_comm]

private lemma rpow_add_two {R p : ℝ} (hR : 0 < R) : R ^ (p + 1 + 1) = R ^ p * R ^ 2 := by
  rw [show p + 1 + 1 = p + (2 : ℕ) by ring, Real.rpow_add hR, Real.rpow_natCast]

/-- Cross-sectional average of the Hagen--Poiseuille velocity profile equals `u` (`0 < R`,
`0 < ψ`). -/
theorem meanVelocity_hagenPoiseuilleProfile (u : ℝ) {R ψ : ℝ} (hR : 0 < R) (hψ : 0 < ψ) :
    (Real.pi * R ^ 2)⁻¹ *
      ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * hagenPoiseuilleProfile u R ψ r = u := by
  have hint : ∀ r ∈ uIcc (0 : ℝ) R,
      2 * Real.pi * r * hagenPoiseuilleProfile u R ψ r =
        (2 * Real.pi * u * ((ψ + 2) / ψ)) * (r - (R ^ ψ)⁻¹ * r ^ (ψ + 1)) := by
    intro r hr; rw [uIcc_of_le hR.le] at hr; rw [hagenPoiseuilleProfile_def]
    calc
      2 * Real.pi * r * (u * ((ψ + 2) / ψ) * (1 - r ^ ψ / R ^ ψ))
          = (2 * Real.pi * u * ((ψ + 2) / ψ)) * (r - (R ^ ψ)⁻¹ * (r * r ^ ψ)) := by ring
      _ = (2 * Real.pi * u * ((ψ + 2) / ψ)) * (r - (R ^ ψ)⁻¹ * r ^ (ψ + 1)) := by
          rw [mul_rpow_of_nonneg hr.1 hψ]
  rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul]
  have h1 : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 R := continuous_id.intervalIntegrable 0 R
  have h2 : IntervalIntegrable (fun r : ℝ ↦ (R ^ ψ)⁻¹ * r ^ (ψ + 1)) volume 0 R :=
    (intervalIntegrable_rpow_of_pos (by linarith)).const_mul _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_id, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
    zero_pow two_ne_zero, sub_zero, rpow_add_two hR]
  have hRpow : R ^ ψ ≠ 0 := (Real.rpow_pos_of_pos hR ψ).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRne : R ≠ 0 := hR.ne'
  have hψne : ψ ≠ 0 := hψ.ne'
  have hψ2 : ψ + 2 ≠ 0 := by linarith
  field_simp; ring

/-- Momentum-flux correction identity for the Hagen--Poiseuille profile (`u ≠ 0`, `0 < R`,
`0 < ψ`). -/
theorem momentumFluxCoeff_hagenPoiseuilleProfile {u R ψ : ℝ} (hu : u ≠ 0) (hR : 0 < R)
    (hψ : 0 < ψ) :
    (Real.pi * R ^ 2 * u ^ 2)⁻¹ *
      ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * hagenPoiseuilleProfile u R ψ r ^ 2 =
        (ψ + 2) / (ψ + 1) := by
  have hint : ∀ r ∈ uIcc (0 : ℝ) R,
      2 * Real.pi * r * hagenPoiseuilleProfile u R ψ r ^ 2 =
        (2 * Real.pi * u ^ 2 * ((ψ + 2) / ψ) ^ 2) *
          (r - 2 * (R ^ ψ)⁻¹ * r ^ (ψ + 1) + ((R ^ ψ) ^ 2)⁻¹ * r ^ (2 * ψ + 1)) := by
    intro r hr; rw [uIcc_of_le hR.le] at hr; have hr0 := hr.1; rw [hagenPoiseuilleProfile_def]
    have hpow2 : r * (r ^ ψ) ^ 2 = r ^ (2 * ψ + 1) := by
      rw [← Real.rpow_natCast (r ^ ψ) 2, Nat.cast_ofNat, ← Real.rpow_mul hr0,
        mul_rpow_of_nonneg hr0 (by positivity), show ψ * 2 + 1 = 2 * ψ + 1 by ring]
    calc
      2 * Real.pi * r * (u * ((ψ + 2) / ψ) * (1 - r ^ ψ / R ^ ψ)) ^ 2
          = (2 * Real.pi * u ^ 2 * ((ψ + 2) / ψ) ^ 2) *
              (r - 2 * (R ^ ψ)⁻¹ * (r * r ^ ψ) + ((R ^ ψ) ^ 2)⁻¹ * (r * (r ^ ψ) ^ 2)) := by
            ring
      _ = (2 * Real.pi * u ^ 2 * ((ψ + 2) / ψ) ^ 2) *
            (r - 2 * (R ^ ψ)⁻¹ * r ^ (ψ + 1) + ((R ^ ψ) ^ 2)⁻¹ * r ^ (2 * ψ + 1)) := by
          rw [mul_rpow_of_nonneg hr0 hψ, hpow2]
  rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul]
  have h1 : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 R := continuous_id.intervalIntegrable 0 R
  have h2 : IntervalIntegrable (fun r : ℝ ↦ 2 * (R ^ ψ)⁻¹ * r ^ (ψ + 1)) volume 0 R :=
    (intervalIntegrable_rpow_of_pos (by linarith)).const_mul _
  have h3 : IntervalIntegrable (fun r : ℝ ↦ ((R ^ ψ) ^ 2)⁻¹ * r ^ (2 * ψ + 1)) volume 0 R :=
    (intervalIntegrable_rpow_of_pos (by linarith)).const_mul _
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero,
    zero_pow two_ne_zero, sub_zero, rpow_add_two hR, rpow_add_two hR,
    show R ^ (2 * ψ) = (R ^ ψ) ^ 2 by
      rw [mul_comm, Real.rpow_mul hR.le, show (R ^ ψ) ^ (2 : ℝ) = (R ^ ψ) ^ ((2 : ℕ) : ℝ) from rfl,
        Real.rpow_natCast]]
  have hRpow : R ^ ψ ≠ 0 := (Real.rpow_pos_of_pos hR ψ).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRne : R ≠ 0 := hR.ne'
  have hψne : ψ ≠ 0 := hψ.ne'
  have hψ1 : ψ + 1 ≠ 0 := by linarith
  have hψ2 : ψ + 2 ≠ 0 := by linarith
  have h2ψ2 : 2 * ψ + 1 + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Algebraic equivalence between the momentum-flux correction coefficient `α` and the
Hagen--Poiseuille profile exponent `ψ` (`α ≠ 1`, `ψ + 1 ≠ 0`). -/
theorem momentumFluxCoeff_iff_profileExp {α ψ : ℝ} (hα : α ≠ 1) (hψ : ψ + 1 ≠ 0) :
    α = (ψ + 2) / (ψ + 1) ↔ ψ = (2 - α) / (α - 1) := by
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  constructor
  · intro h; rw [eq_div_iff hψ] at h; rw [eq_div_iff hα1]; linarith
  · intro h; rw [eq_div_iff hα1] at h; rw [eq_div_iff hψ]; linarith

/-- Experimental momentum-flux correction coefficient `11 / 10` for `ψ = 9`. -/
theorem momentumFluxCoeff_nine : ((9 : ℝ) + 2) / (9 + 1) = 11 / 10 := by norm_num

/-- Experimental profile exponent `9` for `α = 11 / 10`. -/
theorem profileExp_eleven_tenths : (2 - (11 / 10 : ℝ)) / (11 / 10 - 1) = 9 := by norm_num

/-- Exact evaluation of the viscous wall source for the Hagen--Poiseuille profile (`0 < A`,
`0 < ψ`). -/
theorem viscousWallSource_hagenPoiseuilleProfile (μ u : ℝ) {A ψ : ℝ} (hA : 0 < A) (hψ : 0 < ψ) :
    viscousWallSource μ A (hagenPoiseuilleProfile u (vesselRadius A) ψ) =
      -2 * μ * (ψ + 2) * u := by
  have hR := vesselRadius_pos hA
  have hRpow : vesselRadius A ^ ψ ≠ 0 := (Real.rpow_pos_of_pos hR ψ).ne'
  have hprof : HasDerivAt (hagenPoiseuilleProfile u (vesselRadius A) ψ)
      (-(u * (ψ + 2) / vesselRadius A)) (vesselRadius A) := by
    have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ ψ) (ψ * vesselRadius A ^ (ψ - 1)) (vesselRadius A) :=
      Real.hasDerivAt_rpow_const (Or.inl hR.ne')
    have hsub := ((hasDerivAt_const (vesselRadius A) (1 : ℝ)).sub
      (hrpow.div_const (vesselRadius A ^ ψ))).const_mul (u * ((ψ + 2) / ψ))
    rw [funext (hagenPoiseuilleProfile_def u (vesselRadius A) ψ)]
    refine hsub.congr_deriv ?_
    have hratio : vesselRadius A ^ (ψ - 1) / vesselRadius A ^ ψ = (vesselRadius A)⁻¹ := by
      rw [Real.rpow_sub hR, Real.rpow_one]; field_simp
    have hψne := hψ.ne'
    calc
      u * ((ψ + 2) / ψ) * (0 - ψ * vesselRadius A ^ (ψ - 1) / vesselRadius A ^ ψ)
          = u * ((ψ + 2) / ψ) * (-ψ * (vesselRadius A ^ (ψ - 1) / vesselRadius A ^ ψ)) := by ring
      _ = -(u * (ψ + 2) / vesselRadius A) := by rw [hratio]; field_simp
  rw [viscousWallSource_def, hprof.deriv]; field_simp

/-! ### Algebraic & Voigt--Kelvin viscoelastic pressure laws, primitive, and parabolic reduction -/

/-- Elastic vessel-wall stiffness parameter `β = √π * h₀ * E / ((1 - ν ^ 2) * A₀)`. -/
noncomputable def wallStiffness (h₀ E ν A₀ : ℝ) : ℝ :=
  √Real.pi * h₀ * E / ((1 - ν ^ 2) * A₀)

/-- Definitional expansion of `Hemodynamics.wallStiffness`. -/
theorem wallStiffness_def (h₀ E ν A₀ : ℝ) :
    wallStiffness h₀ E ν A₀ = √Real.pi * h₀ * E / ((1 - ν ^ 2) * A₀) := rfl

@[simp, grind =]
theorem wallStiffness_zero_thickness (E ν A₀ : ℝ) : wallStiffness 0 E ν A₀ = 0 := by
  simp [wallStiffness_def]

@[simp, grind =]
theorem wallStiffness_zero_young (h₀ ν A₀ : ℝ) : wallStiffness h₀ 0 ν A₀ = 0 := by
  simp [wallStiffness_def]

/-- Positivity of `Hemodynamics.wallStiffness` under positive thickness `h₀`, positive Young
modulus `E`, Poisson ratio `|ν| < 1`, and positive reference area `A₀`. -/
theorem wallStiffness_pos {h₀ E ν A₀ : ℝ} (hh : 0 < h₀) (hE : 0 < E) (hν : |ν| < 1)
    (hA₀ : 0 < A₀) : 0 < wallStiffness h₀ E ν A₀ := by
  rw [wallStiffness_def]
  have hν_sq : ν ^ 2 < 1 := by nlinarith [abs_lt.mp hν]
  positivity

/-- Algebraic vascular pressure law `p(A) = P_ext + β * (√A - √A₀)`. -/
noncomputable def vascularPressure (P_ext β A₀ A : ℝ) : ℝ := P_ext + β * (√A - √A₀)

/-- Definitional expansion of `Hemodynamics.vascularPressure`. -/
theorem vascularPressure_def (P_ext β A₀ A : ℝ) :
    vascularPressure P_ext β A₀ A = P_ext + β * (√A - √A₀) := rfl

@[simp, grind =]
theorem vascularPressure_self (P_ext β A₀ : ℝ) : vascularPressure P_ext β A₀ A₀ = P_ext := by
  simp [vascularPressure_def]

@[simp, grind =]
theorem vascularPressure_zero_stiffness (P_ext A₀ A : ℝ) :
    vascularPressure P_ext 0 A₀ A = P_ext := by simp [vascularPressure_def]

/-- Continuity of `Hemodynamics.vascularPressure P_ext β A₀` everywhere on `ℝ`. -/
theorem continuous_vascularPressure (P_ext β A₀ : ℝ) :
    Continuous (vascularPressure P_ext β A₀) := by unfold vascularPressure; fun_prop

/-- Strict monotonicity of `Hemodynamics.vascularPressure P_ext β A₀` on `[0, ∞)` when `0 < β`. -/
theorem strictMonoOn_vascularPressure (P_ext : ℝ) {β : ℝ} (hβ : 0 < β) (A₀ : ℝ) :
    StrictMonoOn (vascularPressure P_ext β A₀) (Set.Ici 0) := by
  intro a₁ ha₁ a₂ _ ha₁₂
  simp only [vascularPressure_def, add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.sqrt_lt_sqrt ha₁ ha₁₂) _) hβ

/-- Derivative of `Hemodynamics.vascularPressure P_ext β A₀` at `A > 0`. -/
theorem hasDerivAt_vascularPressure (P_ext β A₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    HasDerivAt (vascularPressure P_ext β A₀) (β / (2 * √A)) A := by
  have hsqrt := (Real.hasDerivAt_sqrt hA.ne').sub_const (√A₀)
  rw [funext (vascularPressure_def P_ext β A₀)]
  exact ((hsqrt.const_mul β).const_add P_ext).congr_deriv (by ring)

/-- Value of `deriv (vascularPressure P_ext β A₀) A` for `0 < A`. -/
theorem deriv_vascularPressure (P_ext β A₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    deriv (vascularPressure P_ext β A₀) A = β / (2 * √A) :=
  (hasDerivAt_vascularPressure P_ext β A₀ hA).deriv

/-- Inverse algebraic vascular pressure law `A(p) = (√A₀ + (p - P_ext) / β) ^ 2`. -/
noncomputable def vascularPressureInv (P_ext β A₀ p : ℝ) : ℝ := (√A₀ + (p - P_ext) / β) ^ 2

/-- Definitional expansion of `Hemodynamics.vascularPressureInv`. -/
theorem vascularPressureInv_def (P_ext β A₀ p : ℝ) :
    vascularPressureInv P_ext β A₀ p = (√A₀ + (p - P_ext) / β) ^ 2 := rfl

@[simp, grind =]
theorem vascularPressureInv_self (P_ext β : ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    vascularPressureInv P_ext β A₀ P_ext = A₀ := by
  simp [vascularPressureInv_def, Real.sq_sqrt hA₀]

/-- Nonnegativity of `Hemodynamics.vascularPressureInv`. -/
theorem vascularPressureInv_nonneg (P_ext β A₀ p : ℝ) :
    0 ≤ vascularPressureInv P_ext β A₀ p := by rw [vascularPressureInv_def]; exact sq_nonneg _

/-- Positivity of `Hemodynamics.vascularPressureInv` when `P_ext - β * √A₀ < p` (`0 < β`). -/
theorem vascularPressureInv_pos {P_ext β A₀ p : ℝ} (hβ : 0 < β)
    (hp : P_ext - β * √A₀ < p) : 0 < vascularPressureInv P_ext β A₀ p := by
  rw [vascularPressureInv_def]; refine sq_pos_of_pos ?_
  have h1 : 0 < √A₀ * β + (p - P_ext) := by linarith
  rw [show √A₀ + (p - P_ext) / β = (√A₀ * β + (p - P_ext)) / β by field_simp]
  exact div_pos h1 hβ

/-- Right-inverse identity `p(p⁻¹(p)) = p` when `β ≠ 0` and `0 ≤ √A₀ + (p - P_ext) / β`. -/
@[simp, grind =]
theorem vascularPressure_vascularPressureInv {P_ext β A₀ p : ℝ}
    (hβ : β ≠ 0) (hp : 0 ≤ √A₀ + (p - P_ext) / β) :
    vascularPressure P_ext β A₀ (vascularPressureInv P_ext β A₀ p) = p := by
  rw [vascularPressure_def, vascularPressureInv_def, Real.sqrt_sq hp]; field_simp; ring

/-- Left-inverse identity `p⁻¹(p(A)) = A` when `0 ≤ A` and `β ≠ 0`. -/
@[simp, grind =]
theorem vascularPressureInv_vascularPressure {P_ext β A₀ A : ℝ} (hA : 0 ≤ A) (hβ : β ≠ 0) :
    vascularPressureInv P_ext β A₀ (vascularPressure P_ext β A₀ A) = A := by
  rw [vascularPressureInv_def, vascularPressure_def]
  have hsimp : √A₀ + (P_ext + β * (√A - √A₀) - P_ext) / β = √A := by field_simp; ring
  rw [hsimp, Real.sq_sqrt hA]

/-- Primitive `P(A) = A₀ * P_ext + ∫_{A₀}^A p(a) da` of the algebraic vascular pressure law. -/
noncomputable def pressurePrimitive (P_ext β A₀ A : ℝ) : ℝ :=
  A₀ * P_ext + ∫ a in A₀..A, vascularPressure P_ext β A₀ a

/-- Definitional expansion of `Hemodynamics.pressurePrimitive`. -/
theorem pressurePrimitive_def (P_ext β A₀ A : ℝ) :
    pressurePrimitive P_ext β A₀ A =
      A₀ * P_ext + ∫ a in A₀..A, vascularPressure P_ext β A₀ a := rfl

@[simp, grind =]
theorem pressurePrimitive_self (P_ext β A₀ : ℝ) :
    pressurePrimitive P_ext β A₀ A₀ = A₀ * P_ext := by simp [pressurePrimitive_def]

/-- `Hemodynamics.pressurePrimitive P_ext β A₀` is everywhere differentiable with derivative
`Hemodynamics.vascularPressure P_ext β A₀`. -/
theorem hasDerivAt_pressurePrimitive (P_ext β A₀ A : ℝ) :
    HasDerivAt (pressurePrimitive P_ext β A₀) (vascularPressure P_ext β A₀ A) A := by
  have hc := continuous_vascularPressure P_ext β A₀
  have hI : HasDerivAt (fun a ↦ ∫ s in A₀..a, vascularPressure P_ext β A₀ s)
      (vascularPressure P_ext β A₀ A) A :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable A₀ A)
      (hc.stronglyMeasurableAtFilter volume (nhds A)) hc.continuousAt
  rw [funext (pressurePrimitive_def P_ext β A₀)]
  exact hI.const_add (A₀ * P_ext)

/-- Value of `deriv (pressurePrimitive P_ext β A₀) A`. -/
theorem deriv_pressurePrimitive (P_ext β A₀ A : ℝ) :
    deriv (pressurePrimitive P_ext β A₀) A = vascularPressure P_ext β A₀ A :=
  (hasDerivAt_pressurePrimitive P_ext β A₀ A).deriv

/-- Closed algebraic formula for `Hemodynamics.pressurePrimitive` when `0 ≤ A₀` and `0 ≤ A`. -/
theorem pressurePrimitive_eq (P_ext β : ℝ) {A₀ A : ℝ} (hA₀ : 0 ≤ A₀) (hA : 0 ≤ A) :
    pressurePrimitive P_ext β A₀ A =
      A * P_ext - β * √A₀ * (A - A₀) + (2 / 3) * β * (A * √A - A₀ * √A₀) := by
  have hint : ∀ a ∈ uIcc A₀ A,
      vascularPressure P_ext β A₀ a = (P_ext - β * √A₀) + β * a ^ ((1 : ℝ) / 2) := by
    intro a _; rw [vascularPressure_def, Real.sqrt_eq_rpow]; ring
  rw [pressurePrimitive_def, intervalIntegral.integral_congr hint]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ P_ext - β * √A₀) volume A₀ A :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun a : ℝ ↦ β * a ^ ((1 : ℝ) / 2)) volume A₀ A :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable A₀ A |>.const_mul β
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  have h32 : ∀ x : ℝ, 0 ≤ x → x ^ ((1 : ℝ) / 2 + 1) = x * √x := fun x hx ↦ by
    rw [add_comm, Real.rpow_one_add' hx (by norm_num), Real.sqrt_eq_rpow]
  rw [h32 A hA, h32 A₀ hA₀, smul_eq_mul]; ring

/-- Conservative pressure flux identity `A * p(A) - P(A) = (1 / 3) * β * (A √A - A₀ √A₀)` for
`0 ≤ A₀` and `0 ≤ A`. -/
theorem mul_vascularPressure_sub_pressurePrimitive (P_ext β : ℝ) {A₀ A : ℝ}
    (hA₀ : 0 ≤ A₀) (hA : 0 ≤ A) :
    A * vascularPressure P_ext β A₀ A - pressurePrimitive P_ext β A₀ A =
      (1 / 3) * β * (A * √A - A₀ * √A₀) := by
  rw [pressurePrimitive_eq P_ext β hA₀ hA, vascularPressure_def]; ring

/-- Derivative of the conservative pressure flux term `a ↦ a * p(a) - P(a)` at `A > 0`. -/
theorem hasDerivAt_mul_vascularPressure_sub_pressurePrimitive (P_ext β A₀ : ℝ) {A : ℝ}
    (hA : 0 < A) :
    HasDerivAt (fun a ↦ a * vascularPressure P_ext β A₀ a - pressurePrimitive P_ext β A₀ a)
      (β * √A / 2) A := by
  have hsub := ((hasDerivAt_id A).fun_mul (hasDerivAt_vascularPressure P_ext β A₀ hA)).fun_sub
    (hasDerivAt_pressurePrimitive P_ext β A₀ A)
  refine hsub.congr_deriv ?_
  have hsqrt_ne : √A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsq : √A * √A = A := Real.mul_self_sqrt hA.le
  calc
    1 * vascularPressure P_ext β A₀ A + A * (β / (2 * √A)) - vascularPressure P_ext β A₀ A
        = (√A * √A) * (β / (2 * √A)) := by rw [hsq]; ring
    _ = β * √A / 2 := by field_simp

/-- Voigt--Kelvin viscoelastic pressure law
`\tilde p(x, t) = p(A(x, t)) + (γ * √π / (2 * √A₀ ^ 3)) * ∂_t A(x, t)`. -/
noncomputable def viscoelasticPressure (P_ext β A₀ γ : ℝ) (A : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  vascularPressure P_ext β A₀ (A x t) +
    (γ * √Real.pi / (2 * √A₀ ^ 3)) * deriv (fun τ ↦ A x τ) t

/-- Definitional expansion of `Hemodynamics.viscoelasticPressure`. -/
theorem viscoelasticPressure_def (P_ext β A₀ γ : ℝ) (A : ℝ → ℝ → ℝ) (x t : ℝ) :
    viscoelasticPressure P_ext β A₀ γ A x t =
      vascularPressure P_ext β A₀ (A x t) +
        (γ * √Real.pi / (2 * √A₀ ^ 3)) * deriv (fun τ ↦ A x τ) t := rfl

@[simp, grind =]
theorem viscoelasticPressure_zero_visco (P_ext β A₀ : ℝ) (A : ℝ → ℝ → ℝ) (x t : ℝ) :
    viscoelasticPressure P_ext β A₀ 0 A x t = vascularPressure P_ext β A₀ (A x t) := by
  simp [viscoelasticPressure_def]

private lemma differentiableAt_space_of_contDiff {F : ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    (hF : ContDiff ℝ k (Function.uncurry F)) (hk : 1 ≤ k) (x t : ℝ) :
    DifferentiableAt ℝ (fun ξ ↦ F ξ t) x :=
  ((hF.of_le hk).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x

private lemma differentiableAt_time_of_contDiff {F : ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    (hF : ContDiff ℝ k (Function.uncurry F)) (hk : 1 ≤ k) (x t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ F x τ) t :=
  ((hF.of_le hk).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t

private lemma hasDerivAt_vascularPressure_comp {P_ext β A₀ : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hpos : 0 < f x) :
    HasDerivAt (fun ξ ↦ vascularPressure P_ext β A₀ (f ξ))
      ((β / (2 * √(f x))) * deriv f x) x :=
  (hasDerivAt_vascularPressure P_ext β A₀ hpos).comp x hf.hasDerivAt

/-- Voigt--Kelvin parabolic reduction: under mass conservation `∂_t A + ∂_x Q = 0`, the spatial
gradient of the viscoelastic pressure reduces to the elastic pressure gradient plus a second-order
diffusive flux term in `Q`. -/
theorem viscoelasticPressure_parabolic_reduction (P_ext β A₀ γ ρ : ℝ) {A Q : ℝ → ℝ → ℝ}
    (hA : ContDiff ℝ 2 (Function.uncurry A)) (hQ : ContDiff ℝ 2 (Function.uncurry Q))
    (hmass : ∀ x' t', deriv (fun τ ↦ A x' τ) t' + deriv (fun ξ ↦ Q ξ t') x' = 0)
    (x t : ℝ) :
    (A x t / ρ) * deriv (fun ξ ↦ viscoelasticPressure P_ext β A₀ γ A ξ t) x =
      (A x t / ρ) * deriv (fun ξ ↦ vascularPressure P_ext β A₀ (A ξ t)) x -
        (γ * √Real.pi * A x t / (2 * ρ * √A₀ ^ 3)) *
          deriv (fun ξ ↦ deriv (fun ζ ↦ Q ζ t) ξ) x := by
  have heq : (fun ξ ↦ viscoelasticPressure P_ext β A₀ γ A ξ t) =
      fun ξ ↦ vascularPressure P_ext β A₀ (A ξ t) -
        (γ * √Real.pi / (2 * √A₀ ^ 3)) * deriv (fun ζ ↦ Q ζ t) ξ := by
    funext ξ; rw [viscoelasticPressure_def, eq_neg_of_add_eq_zero_left (hmass ξ t)]; ring
  rw [heq]
  have hQx : ContDiff ℝ 2 (fun ξ ↦ Q ξ t) := hQ.comp (contDiff_id.prodMk contDiff_const)
  have hQd := hQx.differentiable_deriv_two x
  have hQdiff : DifferentiableAt ℝ (fun ξ ↦ (γ * √Real.pi / (2 * √A₀ ^ 3)) *
      deriv (fun ζ ↦ Q ζ t) ξ) x := hQd.const_mul _
  rcases lt_trichotomy (A x t) 0 with hlt | heq0 | hgt
  · have hev_const : (fun ξ ↦ vascularPressure P_ext β A₀ (A ξ t)) =ᶠ[nhds x]
        fun _ ↦ P_ext - β * √A₀ := by
      have hAx_cont : Continuous (fun ξ ↦ A ξ t) :=
        hA.continuous.comp (continuous_id.prodMk continuous_const)
      filter_upwards [hAx_cont.continuousAt.eventually_lt continuousAt_const hlt] with ξ hξ
      rw [vascularPressure_def, Real.sqrt_eq_zero_of_nonpos hξ.le]; ring
    have hPdiff : DifferentiableAt ℝ (fun ξ ↦ vascularPressure P_ext β A₀ (A ξ t)) x :=
      (differentiableAt_const _).congr_of_eventuallyEq hev_const
    rw [deriv_fun_sub hPdiff hQdiff, deriv_const_mul _ hQd]; ring
  · simp [heq0]
  · have hPdiff := (hasDerivAt_vascularPressure_comp (P_ext := P_ext) (β := β) (A₀ := A₀)
      (differentiableAt_space_of_contDiff hA one_le_two x t) hgt).differentiableAt
    rw [deriv_fun_sub hPdiff hQdiff, deriv_const_mul _ hQd]; ring

/-! ### Flow form, velocity form, conservative form, and conservative characterizations -/

/-- One-dimensional blood-flow system in `(A, Q)` flow variables (`α` momentum-flux correction,
`ρ` constant density, `p` pressure field, `S_v` viscous source `(A, Q) ↦ S_v A Q`). -/
def IsFlowSolution (α ρ : ℝ) (p S_v A Q : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ Q ξ t) x = 0) ∧
    (∀ x t, deriv (fun τ ↦ Q x τ) t + deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t)) x +
      (A x t / ρ) * deriv (fun ξ ↦ p ξ t) x = S_v (A x t) (Q x t))

/-- Definitional expansion of `Hemodynamics.IsFlowSolution`. -/
theorem isFlowSolution_def (α ρ : ℝ) (p S_v A Q : ℝ → ℝ → ℝ) :
    IsFlowSolution α ρ p S_v A Q ↔
      (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ Q ξ t) x = 0) ∧
        (∀ x t, deriv (fun τ ↦ Q x τ) t + deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t)) x +
          (A x t / ρ) * deriv (fun ξ ↦ p ξ t) x = S_v (A x t) (Q x t)) := Iff.rfl

@[simp, grind =]
theorem isFlowSolution_iff (α ρ : ℝ) (p S_v A Q : ℝ → ℝ → ℝ) :
    IsFlowSolution α ρ p S_v A Q ↔
      (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ Q ξ t) x = 0) ∧
        (∀ x t, deriv (fun τ ↦ Q x τ) t + deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t)) x +
          (A x t / ρ) * deriv (fun ξ ↦ p ξ t) x = S_v (A x t) (Q x t)) := Iff.rfl

/-- One-dimensional blood-flow system in `(A, u)` velocity variables (`Q = A * u`). -/
def IsVelocitySolution (α ρ : ℝ) (p S_v A u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ A ξ t * u ξ t) x = 0) ∧
    (∀ x t, deriv (fun τ ↦ u x τ) t + (2 * α - 1) * u x t * deriv (fun ξ ↦ u ξ t) x +
      (α - 1) * (u x t ^ 2 / A x t) * deriv (fun ξ ↦ A ξ t) x +
      (1 / ρ) * deriv (fun ξ ↦ p ξ t) x = S_v (A x t) (A x t * u x t) / A x t)

/-- Definitional expansion of `Hemodynamics.IsVelocitySolution`. -/
theorem isVelocitySolution_def (α ρ : ℝ) (p S_v A u : ℝ → ℝ → ℝ) :
    IsVelocitySolution α ρ p S_v A u ↔
      (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ A ξ t * u ξ t) x = 0) ∧
        (∀ x t, deriv (fun τ ↦ u x τ) t + (2 * α - 1) * u x t * deriv (fun ξ ↦ u ξ t) x +
          (α - 1) * (u x t ^ 2 / A x t) * deriv (fun ξ ↦ A ξ t) x +
          (1 / ρ) * deriv (fun ξ ↦ p ξ t) x = S_v (A x t) (A x t * u x t) / A x t) := Iff.rfl

@[simp, grind =]
theorem isVelocitySolution_iff (α ρ : ℝ) (p S_v A u : ℝ → ℝ → ℝ) :
    IsVelocitySolution α ρ p S_v A u ↔
      (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ A ξ t * u ξ t) x = 0) ∧
        (∀ x t, deriv (fun τ ↦ u x τ) t + (2 * α - 1) * u x t * deriv (fun ξ ↦ u ξ t) x +
          (α - 1) * (u x t ^ 2 / A x t) * deriv (fun ξ ↦ A ξ t) x +
          (1 / ρ) * deriv (fun ξ ↦ p ξ t) x = S_v (A x t) (A x t * u x t) / A x t) := Iff.rfl

/-- Conservative balance-law formulation of the flow-form blood-flow system with algebraic
pressure `Hemodynamics.vascularPressure` and primitive `Hemodynamics.pressurePrimitive`. -/
def IsConservativeFlowSolution (α ρ P_ext β A₀ : ℝ) (S_v A Q : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ Q ξ t) x = 0) ∧
    (∀ x t, deriv (fun τ ↦ Q x τ) t +
      deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t) +
        (1 / ρ) * (A ξ t * vascularPressure P_ext β A₀ (A ξ t) -
          pressurePrimitive P_ext β A₀ (A ξ t))) x = S_v (A x t) (Q x t))

/-- Definitional expansion of `Hemodynamics.IsConservativeFlowSolution`. -/
theorem isConservativeFlowSolution_def (α ρ P_ext β A₀ : ℝ) (S_v A Q : ℝ → ℝ → ℝ) :
    IsConservativeFlowSolution α ρ P_ext β A₀ S_v A Q ↔
      (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ Q ξ t) x = 0) ∧
        (∀ x t, deriv (fun τ ↦ Q x τ) t +
          deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t) +
            (1 / ρ) * (A ξ t * vascularPressure P_ext β A₀ (A ξ t) -
              pressurePrimitive P_ext β A₀ (A ξ t))) x = S_v (A x t) (Q x t)) := Iff.rfl

@[simp, grind =]
theorem isConservativeFlowSolution_iff (α ρ P_ext β A₀ : ℝ) (S_v A Q : ℝ → ℝ → ℝ) :
    IsConservativeFlowSolution α ρ P_ext β A₀ S_v A Q ↔
      (∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ Q ξ t) x = 0) ∧
        (∀ x t, deriv (fun τ ↦ Q x τ) t +
          deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t) +
            (1 / ρ) * (A ξ t * vascularPressure P_ext β A₀ (A ξ t) -
              pressurePrimitive P_ext β A₀ (A ξ t))) x = S_v (A x t) (Q x t)) := Iff.rfl

private lemma flowMomentum_eq_velocityMomentum {α ρ : ℝ} {p A u : ℝ → ℝ → ℝ}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hA_pos : ∀ x t, 0 < A x t)
    (hmass : ∀ x t, deriv (fun τ ↦ A x τ) t + deriv (fun ξ ↦ A ξ t * u ξ t) x = 0)
    (x t : ℝ) :
    deriv (fun τ ↦ A x τ * u x τ) t +
        deriv (fun ξ ↦ α * ((A ξ t * u ξ t) ^ 2 / A ξ t)) x +
        (A x t / ρ) * deriv (fun ξ ↦ p ξ t) x =
      A x t * (deriv (fun τ ↦ u x τ) t + (2 * α - 1) * u x t * deriv (fun ξ ↦ u ξ t) x +
        (α - 1) * (u x t ^ 2 / A x t) * deriv (fun ξ ↦ A ξ t) x +
        (1 / ρ) * deriv (fun ξ ↦ p ξ t) x) := by
  have hAt := (differentiableAt_time_of_contDiff hA le_rfl x t).hasDerivAt
  have hut := (differentiableAt_time_of_contDiff hu le_rfl x t).hasDerivAt
  have hAx := (differentiableAt_space_of_contDiff hA le_rfl x t).hasDerivAt
  have hux := (differentiableAt_space_of_contDiff hu le_rfl x t).hasDerivAt
  have hflux_eq : (fun ξ ↦ α * ((A ξ t * u ξ t) ^ 2 / A ξ t)) =
      fun ξ ↦ α * (A ξ t * u ξ t ^ 2) := by
    funext ξ; have hAne := (hA_pos ξ t).ne'; field_simp
  have hdt : deriv (fun τ ↦ A x τ) t =
      -(deriv (fun ξ ↦ A ξ t) x * u x t + A x t * deriv (fun ξ ↦ u ξ t) x) := by
    have hm := hmass x t; rw [(hAx.fun_mul hux).deriv] at hm; linarith
  rw [(hAt.fun_mul hut).deriv, hflux_eq, ((hAx.fun_mul (hux.fun_pow 2)).const_mul α).deriv, hdt]
  have hAne := (hA_pos x t).ne'
  field_simp; ring

/-- Equivalence between the flow form `IsFlowSolution` and the velocity form `IsVelocitySolution`
for `C^1` fields `(A, u)` with `0 < A` everywhere and `Q = A * u`. -/
theorem isFlowSolution_iff_isVelocitySolution {α ρ : ℝ} {p S_v A u : ℝ → ℝ → ℝ}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hA_pos : ∀ x t, 0 < A x t) :
    IsFlowSolution α ρ p S_v A (fun x t ↦ A x t * u x t) ↔
      IsVelocitySolution α ρ p S_v A u := by
  rw [isFlowSolution_def, isVelocitySolution_def]
  constructor
  · rintro ⟨hmass, hmom⟩; refine ⟨hmass, fun x t ↦ ?_⟩
    have hm := hmom x t
    rw [flowMomentum_eq_velocityMomentum hA hu hA_pos hmass x t] at hm
    exact (eq_div_iff (hA_pos x t).ne').mpr (by linarith)
  · rintro ⟨hmass, hmom⟩; refine ⟨hmass, fun x t ↦ ?_⟩
    rw [flowMomentum_eq_velocityMomentum hA hu hA_pos hmass x t, hmom x t,
      mul_div_cancel₀ _ (hA_pos x t).ne']

/-- Equivalence between the flow form `IsFlowSolution` (with algebraic pressure
`Hemodynamics.vascularPressure`) and the conservative flow form `IsConservativeFlowSolution` for
`C^1` fields `(A, Q)` with `0 < A` everywhere. -/
theorem isFlowSolution_iff_isConservativeFlowSolution {α ρ P_ext β A₀ : ℝ}
    {S_v A Q : ℝ → ℝ → ℝ} (hA : ContDiff ℝ 1 (Function.uncurry A))
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hA_pos : ∀ x t, 0 < A x t) :
    IsFlowSolution α ρ (fun x t ↦ vascularPressure P_ext β A₀ (A x t)) S_v A Q ↔
      IsConservativeFlowSolution α ρ P_ext β A₀ S_v A Q := by
  rw [isFlowSolution_def, isConservativeFlowSolution_def]
  refine and_congr Iff.rfl (forall₂_congr fun x t ↦ ?_)
  have hA_diff := differentiableAt_space_of_contDiff hA le_rfl x t
  have hQ_diff := differentiableAt_space_of_contDiff hQ le_rfl x t
  have h1 : DifferentiableAt ℝ (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t)) x :=
    ((hQ_diff.pow 2).div hA_diff (hA_pos x t).ne').const_mul α
  have hPhi : HasDerivAt
      (fun ξ ↦ (1 / ρ) * (A ξ t * vascularPressure P_ext β A₀ (A ξ t) -
        pressurePrimitive P_ext β A₀ (A ξ t)))
      ((1 / ρ) * ((β * √(A x t) / 2) * deriv (fun ξ ↦ A ξ t) x)) x :=
    ((hasDerivAt_mul_vascularPressure_sub_pressurePrimitive P_ext β A₀ (hA_pos x t)).comp x
      hA_diff.hasDerivAt).const_mul (1 / ρ)
  have hp := hasDerivAt_vascularPressure_comp (P_ext := P_ext) (β := β) (A₀ := A₀)
    hA_diff (hA_pos x t)
  have hflux : deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t) +
        (1 / ρ) * (A ξ t * vascularPressure P_ext β A₀ (A ξ t) -
          pressurePrimitive P_ext β A₀ (A ξ t))) x =
      deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t)) x +
        (A x t / ρ) * deriv (fun ξ ↦ vascularPressure P_ext β A₀ (A ξ t)) x := by
    rw [deriv_fun_add h1 hPhi.differentiableAt, hPhi.deriv, hp.deriv]
    have hsqrt_ne : √(A x t) ≠ 0 := (Real.sqrt_pos.mpr (hA_pos x t)).ne'
    have hsq : √(A x t) * √(A x t) = A x t := Real.mul_self_sqrt (hA_pos x t).le
    calc
      deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t)) x +
          1 / ρ * (β * √(A x t) / 2 * deriv (fun ξ ↦ A ξ t) x)
          = deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t)) x +
              (√(A x t) * √(A x t) / ρ) *
                (β / (2 * √(A x t)) * deriv (fun ξ ↦ A ξ t) x) := by field_simp
      _ = deriv (fun ξ ↦ α * (Q ξ t ^ 2 / A ξ t)) x +
            (A x t / ρ) * (β / (2 * √(A x t)) * deriv (fun ξ ↦ A ξ t) x) := by rw [hsq]
  rw [hflux, add_assoc]

/-- Area-gradient coefficient `T^A(A, u) = (α - 1) * u ^ 2 / A + β / (2 * ρ * √A)` in the
velocity form of the momentum equation. -/
noncomputable def velMomentumCoeffA (α ρ β A u : ℝ) : ℝ :=
  (α - 1) * u ^ 2 / A + β / (2 * ρ * √A)

/-- Definitional expansion of `Hemodynamics.velMomentumCoeffA`. -/
theorem velMomentumCoeffA_def (α ρ β A u : ℝ) :
    velMomentumCoeffA α ρ β A u = (α - 1) * u ^ 2 / A + β / (2 * ρ * √A) := rfl

@[simp, grind =]
theorem velMomentumCoeffA_one (ρ β A u : ℝ) :
    velMomentumCoeffA 1 ρ β A u = β / (2 * ρ * √A) := by simp [velMomentumCoeffA_def]

/-- Velocity-gradient coefficient `T^u(u) = (2 * α - 1) * u` in the velocity form of the
momentum equation. -/
def velMomentumCoeffU (α u : ℝ) : ℝ := (2 * α - 1) * u

/-- Definitional expansion of `Hemodynamics.velMomentumCoeffU`. -/
theorem velMomentumCoeffU_def (α u : ℝ) : velMomentumCoeffU α u = (2 * α - 1) * u := rfl

@[simp, grind =]
theorem velMomentumCoeffU_one (u : ℝ) : velMomentumCoeffU 1 u = u := by
  simp [velMomentumCoeffU_def]; ring

@[simp, grind =]
theorem velMomentumCoeffU_zero_vel (α : ℝ) : velMomentumCoeffU α 0 = 0 := by
  simp [velMomentumCoeffU_def]

/-- Existence of a `C^2` scalar flux function `f(A, u)` on `{z : ℝ × ℝ | 0 < z.1}` whose spatial
derivative reproduces the spatial momentum operator of the velocity-form system with algebraic
pressure `Hemodynamics.vascularPressure`. -/
def IsConservativeVelocitySystem (α ρ P_ext β A₀ : ℝ) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f {z | 0 < z.1} ∧
    ∀ (A u : ℝ → ℝ), ContDiff ℝ 1 A → ContDiff ℝ 1 u → (∀ x, 0 < A x) →
      ∀ x, deriv (fun ξ ↦ f (A ξ, u ξ)) x =
        (2 * α - 1) * u x * deriv u x +
          (α - 1) * (u x ^ 2 / A x) * deriv A x +
          (1 / ρ) * deriv (fun ξ ↦ vascularPressure P_ext β A₀ (A ξ)) x

/-- Definitional expansion of `Hemodynamics.IsConservativeVelocitySystem`. -/
theorem isConservativeVelocitySystem_def (α ρ P_ext β A₀ : ℝ) :
    IsConservativeVelocitySystem α ρ P_ext β A₀ ↔
      ∃ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f {z | 0 < z.1} ∧
        ∀ (A u : ℝ → ℝ), ContDiff ℝ 1 A → ContDiff ℝ 1 u → (∀ x, 0 < A x) →
          ∀ x, deriv (fun ξ ↦ f (A ξ, u ξ)) x =
            (2 * α - 1) * u x * deriv u x +
              (α - 1) * (u x ^ 2 / A x) * deriv A x +
              (1 / ρ) * deriv (fun ξ ↦ vascularPressure P_ext β A₀ (A ξ)) x := Iff.rfl

@[simp, grind =]
theorem isConservativeVelocitySystem_iff (α ρ P_ext β A₀ : ℝ) :
    IsConservativeVelocitySystem α ρ P_ext β A₀ ↔
      ∃ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f {z | 0 < z.1} ∧
        ∀ (A u : ℝ → ℝ), ContDiff ℝ 1 A → ContDiff ℝ 1 u → (∀ x, 0 < A x) →
          ∀ x, deriv (fun ξ ↦ f (A ξ, u ξ)) x =
            (2 * α - 1) * u x * deriv u x +
              (α - 1) * (u x ^ 2 / A x) * deriv A x +
              (1 / ρ) * deriv (fun ξ ↦ vascularPressure P_ext β A₀ (A ξ)) x := Iff.rfl

/-- Characterization of `IsConservativeVelocitySystem` in terms of `velMomentumCoeffU` and
`velMomentumCoeffA`. -/
theorem isConservativeVelocitySystem_iff_coeffs (α ρ P_ext β A₀ : ℝ) :
    IsConservativeVelocitySystem α ρ P_ext β A₀ ↔
      ∃ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f {z | 0 < z.1} ∧
        ∀ (A u : ℝ → ℝ), ContDiff ℝ 1 A → ContDiff ℝ 1 u → (∀ x, 0 < A x) →
          ∀ x, deriv (fun ξ ↦ f (A ξ, u ξ)) x =
            velMomentumCoeffU α (u x) * deriv u x +
              velMomentumCoeffA α ρ β (A x) (u x) * deriv A x := by
  rw [isConservativeVelocitySystem_def]
  refine exists_congr fun f ↦ and_congr Iff.rfl ?_
  refine forall₅_congr fun A u hA _ hA_pos ↦ forall_congr' fun x ↦ ?_
  have hp := (hasDerivAt_vascularPressure_comp (P_ext := P_ext) (β := β) (A₀ := A₀)
    (hA.differentiable one_ne_zero x) (hA_pos x)).deriv
  rw [hp, velMomentumCoeffU_def, velMomentumCoeffA_def,
    show (2 * α - 1) * u x * deriv u x + (α - 1) * (u x ^ 2 / A x) * deriv A x +
        1 / ρ * (β / (2 * √(A x)) * deriv A x) =
      (2 * α - 1) * u x * deriv u x +
        ((α - 1) * u x ^ 2 / A x + β / (2 * ρ * √(A x))) * deriv A x by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring]

private lemma partials_eq_of_curve_deriv {F C₁ C₂ : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F {z | 0 < z.1})
    (hcurve : ∀ (x₁ x₂ : ℝ → ℝ), ContDiff ℝ 1 x₁ → ContDiff ℝ 1 x₂ → (∀ ξ, 0 < x₁ ξ) →
      ∀ ξ, deriv (fun ζ ↦ F (x₁ ζ, x₂ ζ)) ξ =
        C₁ (x₁ ξ, x₂ ξ) * deriv x₁ ξ + C₂ (x₁ ξ, x₂ ξ) * deriv x₂ ξ) :
    ∀ a, 0 < a → ∀ b, deriv (fun t ↦ F (t, b)) a = C₁ (a, b) ∧
      deriv (fun s ↦ F (a, s)) b = C₂ (a, b) := by
  intro a ha b
  have hopen : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hF_diff : DifferentiableAt ℝ F (a, b) :=
    (hF.contDiffAt (hopen.mem_nhds ha)).differentiableAt (by norm_num)
  constructor
  · let x₁ : ℝ → ℝ := fun ζ ↦ a * Real.exp (ζ / a)
    have hx₁_0 : x₁ 0 = a := by simp [x₁]
    have hx₁_d : HasDerivAt x₁ 1 0 := by
      have hdiv : HasDerivAt (fun ζ : ℝ ↦ ζ / a) a⁻¹ 0 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).div_const a
      simpa [x₁, mul_assoc, ha.ne'] using hdiv.exp.const_mul a
    have hFt : DifferentiableAt ℝ (fun t ↦ F (t, b)) (x₁ 0) := by
      rw [hx₁_0]; exact (TauCeti.hasDerivAt_slice_left hF_diff).differentiableAt
    have hcomp := (hFt.hasDerivAt.comp 0 hx₁_d).deriv
    have hc := hcurve x₁ (fun _ ↦ b) (contDiff_const.mul (contDiff_id.div_const a).exp)
      contDiff_const (fun ζ ↦ mul_pos ha (Real.exp_pos _)) 0
    simp only [deriv_const', mul_zero, add_zero, hx₁_0, hx₁_d.deriv, mul_one] at hc
    rw [Function.comp_def, hx₁_0, mul_one] at hcomp
    rwa [hcomp] at hc
  · let x₂ : ℝ → ℝ := fun ζ ↦ b + ζ
    have hx₂_0 : x₂ 0 = b := by simp [x₂]
    have hx₂_d : HasDerivAt x₂ 1 0 := by simpa [x₂] using (hasDerivAt_id (0 : ℝ)).const_add b
    have hFs : DifferentiableAt ℝ (fun s ↦ F (a, s)) (x₂ 0) := by
      rw [hx₂_0]; exact (TauCeti.hasDerivAt_slice_right hF_diff).differentiableAt
    have hcomp := (hFs.hasDerivAt.comp 0 hx₂_d).deriv
    have hc := hcurve (fun _ ↦ a) x₂ contDiff_const (contDiff_const.add contDiff_id) (fun _ ↦ ha) 0
    simp only [deriv_const', mul_zero, zero_add, hx₂_0, hx₂_d.deriv, mul_one] at hc
    rw [Function.comp_def, hx₂_0, mul_one] at hcomp
    rwa [hcomp] at hc

private lemma curve_deriv_of_partials {F C₁ C₂ : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F {z | 0 < z.1})
    (hpart : ∀ a, 0 < a → ∀ b, deriv (fun t ↦ F (t, b)) a = C₁ (a, b) ∧
      deriv (fun s ↦ F (a, s)) b = C₂ (a, b))
    {x₁ x₂ : ℝ → ℝ} (hx₁ : ContDiff ℝ 1 x₁) (hx₂ : ContDiff ℝ 1 x₂) (hx₁_pos : ∀ ξ, 0 < x₁ ξ)
    (ξ : ℝ) :
    deriv (fun ζ ↦ F (x₁ ζ, x₂ ζ)) ξ =
      C₁ (x₁ ξ, x₂ ξ) * deriv x₁ ξ + C₂ (x₁ ξ, x₂ ξ) * deriv x₂ ξ := by
  have hopen : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hF_diff : DifferentiableAt ℝ F (x₁ ξ, x₂ ξ) :=
    (hF.contDiffAt (hopen.mem_nhds (hx₁_pos ξ))).differentiableAt (by norm_num)
  have hpair : HasDerivAt (fun ζ ↦ (x₁ ζ, x₂ ζ)) (deriv x₁ ξ, deriv x₂ ξ) ξ :=
    HasDerivAt.prodMk (hx₁.differentiable one_ne_zero ξ).hasDerivAt
      (hx₂.differentiable one_ne_zero ξ).hasDerivAt
  have hcomp := (hF_diff.hasFDerivAt.comp_hasDerivAt ξ hpair).deriv
  have hsplit : (deriv x₁ ξ, deriv x₂ ξ) =
      deriv x₁ ξ • ((1 : ℝ), (0 : ℝ)) + deriv x₂ ξ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [Function.comp_def] at hcomp
  rw [hcomp, hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    TauCeti.fderiv_apply_mk_one_zero hF_diff, (hpart _ (hx₁_pos ξ) _).1,
    ← (TauCeti.hasDerivAt_slice_right hF_diff).deriv, (hpart _ (hx₁_pos ξ) _).2,
    mul_comm (deriv x₁ ξ), mul_comm (deriv x₂ ξ)]

/-- Equivalence between the curve chain-rule condition and the exact partial-derivative system
for a `C^2` scalar flux `f` on `{z : ℝ × ℝ | 0 < z.1}`. -/
theorem isConservativeVelocitySystem_curve_iff_partials {α ρ β : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {z | 0 < z.1}) :
    (∀ (A u : ℝ → ℝ), ContDiff ℝ 1 A → ContDiff ℝ 1 u → (∀ x, 0 < A x) →
      ∀ x, deriv (fun ξ ↦ f (A ξ, u ξ)) x =
        velMomentumCoeffU α (u x) * deriv u x +
          velMomentumCoeffA α ρ β (A x) (u x) * deriv A x) ↔
      (∀ A, 0 < A → ∀ u,
        deriv (fun a ↦ f (a, u)) A = velMomentumCoeffA α ρ β A u ∧
          deriv (fun v ↦ f (A, v)) u = velMomentumCoeffU α u) := by
  let C₁ : ℝ × ℝ → ℝ := fun z ↦ velMomentumCoeffA α ρ β z.1 z.2
  let C₂ : ℝ × ℝ → ℝ := fun z ↦ velMomentumCoeffU α z.2
  constructor
  · intro h A hA u
    exact partials_eq_of_curve_deriv (C₁ := C₁) (C₂ := C₂) hf
      (fun x₁ x₂ hx₁ hx₂ hx₁_pos ξ ↦ by rw [h x₁ x₂ hx₁ hx₂ hx₁_pos ξ, add_comm]) A hA u
  · intro hpart A u hA hu hA_pos x
    rw [curve_deriv_of_partials (C₁ := C₁) (C₂ := C₂) hf hpart hA hu hA_pos x, add_comm]

/-- Characterization of `IsConservativeVelocitySystem` in terms of the partial-derivative
system for `f`. -/
theorem isConservativeVelocitySystem_iff_partials (α ρ P_ext β A₀ : ℝ) :
    IsConservativeVelocitySystem α ρ P_ext β A₀ ↔
      ∃ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f {z | 0 < z.1} ∧
        ∀ A, 0 < A → ∀ u,
          deriv (fun a ↦ f (a, u)) A = velMomentumCoeffA α ρ β A u ∧
            deriv (fun v ↦ f (A, v)) u = velMomentumCoeffU α u := by
  rw [isConservativeVelocitySystem_iff_coeffs]
  exact exists_congr fun f ↦
    ⟨fun ⟨hf, h⟩ ↦ ⟨hf, (isConservativeVelocitySystem_curve_iff_partials hf).mp h⟩,
      fun ⟨hf, h⟩ ↦ ⟨hf, (isConservativeVelocitySystem_curve_iff_partials hf).mpr h⟩⟩

private lemma mixed_partial_symm_on_pos_fst {F C₁ C₂ : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F {z | 0 < z.1})
    (hpart : ∀ a, 0 < a → ∀ b, deriv (fun t ↦ F (t, b)) a = C₁ (a, b) ∧
      deriv (fun s ↦ F (a, s)) b = C₂ (a, b))
    {a b : ℝ} (ha : 0 < a) :
    deriv (fun v ↦ C₁ (a, v)) b = deriv (fun u ↦ C₂ (u, b)) a := by
  have hopen : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hz₀ : ContDiffAt ℝ 2 F (a, b) := hF.contDiffAt (hopen.mem_nhds ha)
  have hsymm := TauCeti.fderiv_fderiv_apply_comm hz₀ (by simp) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have hev₁ : (fun y : ℝ × ℝ ↦ fderiv ℝ F y (1, 0)) =ᶠ[nhds (a, b)] C₁ := by
    filter_upwards [hopen.mem_nhds ha] with y hy
    have hy_diff : DifferentiableAt ℝ F y :=
      (hF.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)
    rw [TauCeti.fderiv_apply_mk_one_zero hy_diff, (hpart y.1 hy y.2).1]
  have hev₂ : (fun y : ℝ × ℝ ↦ fderiv ℝ F y (0, 1)) =ᶠ[nhds (a, b)] C₂ := by
    filter_upwards [hopen.mem_nhds ha] with y hy
    have hy_diff : DifferentiableAt ℝ F y :=
      (hF.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)
    rw [← (TauCeti.hasDerivAt_slice_right hy_diff).deriv, (hpart y.1 hy y.2).2]
  have hd₁ : DifferentiableAt ℝ C₁ (a, b) :=
    (hz₀.hasFDerivAt_fderiv_apply le_rfl
      ((1 : ℝ), (0 : ℝ))).differentiableAt.congr_of_eventuallyEq hev₁.symm
  have hd₂ : DifferentiableAt ℝ C₂ (a, b) :=
    (hz₀.hasFDerivAt_fderiv_apply le_rfl
      ((0 : ℝ), (1 : ℝ))).differentiableAt.congr_of_eventuallyEq hev₂.symm
  rw [hev₁.fderiv_eq, hev₂.fderiv_eq] at hsymm
  rw [← (TauCeti.hasDerivAt_slice_right hd₁).deriv.symm,
    ← TauCeti.fderiv_apply_mk_one_zero hd₂, hsymm]

/-- Necessary and sufficient condition for the velocity-form hemodynamic system with algebraic
pressure to admit a `C^2` conservative scalar flux on `{z : ℝ × ℝ | 0 < z.1}`: `α = 1`. -/
theorem isConservativeVelocitySystem_iff_eq_one (α ρ P_ext β A₀ : ℝ) :
    IsConservativeVelocitySystem α ρ P_ext β A₀ ↔ α = 1 := by
  constructor
  · intro hcons
    rw [isConservativeVelocitySystem_iff_partials] at hcons
    rcases hcons with ⟨f, hf, hpart⟩
    have hsymm := mixed_partial_symm_on_pos_fst
      (C₁ := fun z : ℝ × ℝ ↦ velMomentumCoeffA α ρ β z.1 z.2)
      (C₂ := fun z : ℝ × ℝ ↦ velMomentumCoeffU α z.2) hf hpart (a := 1) (b := 1) one_pos
    have hC₁ : deriv (fun v ↦ velMomentumCoeffA α ρ β 1 v) 1 = 2 * (α - 1) := by
      have hfn : (fun v : ℝ ↦ velMomentumCoeffA α ρ β 1 v) =
          fun v ↦ (α - 1) * v ^ 2 + β / (2 * ρ * √1) := by
        funext v; simp [velMomentumCoeffA_def]
      rw [hfn, (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (α - 1)).add_const _).deriv]; ring
    have hC₂ : deriv (fun _ : ℝ ↦ velMomentumCoeffU α 1) 1 = 0 := by simp
    rw [hC₁, hC₂] at hsymm; linarith
  · rintro rfl
    rw [isConservativeVelocitySystem_def]
    refine ⟨fun z ↦ z.2 ^ 2 / 2 + vascularPressure P_ext β A₀ z.1 / ρ, ?_, ?_⟩
    · have hf₁ : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ z.2 ^ 2 / 2) {z : ℝ × ℝ | 0 < z.1} :=
        ((contDiff_snd.pow 2).div_const 2).contDiffOn
      have hsqrt : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ √z.1) {z : ℝ × ℝ | 0 < z.1} :=
        contDiffOn_fst.sqrt fun _ hz ↦ ne_of_gt hz
      have hf₂ : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ vascularPressure P_ext β A₀ z.1 / ρ)
          {z : ℝ × ℝ | 0 < z.1} := by
        simpa [vascularPressure_def] using
          ((contDiffOn_const.add (contDiffOn_const.mul (hsqrt.sub contDiffOn_const))).div_const ρ)
      exact hf₁.add hf₂
    · intro A u hA hu hA_pos x
      have hp := hasDerivAt_vascularPressure_comp (P_ext := P_ext) (β := β) (A₀ := A₀)
        (hA.differentiable one_ne_zero x) (hA_pos x)
      have h1 : HasDerivAt (fun ξ ↦ u ξ ^ 2 / 2) (u x * deriv u x) x := by
        simpa [mul_comm, mul_div_assoc] using
          ((hu.differentiable one_ne_zero x).hasDerivAt.fun_pow 2).div_const 2
      have h2 := hp.differentiableAt.hasDerivAt.div_const ρ
      change deriv (fun ξ ↦ u ξ ^ 2 / 2 + vascularPressure P_ext β A₀ (A ξ) / ρ) x = _
      rw [(h1.fun_add h2).deriv]; ring

/-- Conservative velocity-form identity when `α = 1` for an arbitrary pressure function `p(A, u)`
differentiable along the curve `(A, u)`. -/
theorem deriv_half_sq_add_div_eq {p : ℝ × ℝ → ℝ} {A u : ℝ → ℝ} {ρ x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hp : DifferentiableAt ℝ (fun ξ ↦ p (A ξ, u ξ)) x) :
    deriv (fun ξ ↦ u ξ ^ 2 / 2 + p (A ξ, u ξ) / ρ) x =
      u x * deriv u x + deriv (fun ξ ↦ p (A ξ, u ξ)) x / ρ := by
  have h1 : HasDerivAt (fun ξ ↦ u ξ ^ 2 / 2) (u x * deriv u x) x := by
    simpa [mul_comm, mul_div_assoc] using (hu.hasDerivAt.fun_pow 2).div_const 2
  exact (h1.fun_add (hp.hasDerivAt.div_const ρ)).deriv

/-- Non-conservativity of the flow-form spatial momentum operator under the velocity-dependent
pressure `p(A, u) = u = Q / A` even when `α = 1` (`ρ ≠ 0`). -/
theorem not_exists_flux_flowForm_of_velocityPressure {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 g {z | 0 < z.1} ∧
      ∀ (A Q : ℝ → ℝ), ContDiff ℝ 1 A → ContDiff ℝ 1 Q → (∀ x, 0 < A x) →
        ∀ x, deriv (fun ξ ↦ g (A ξ, Q ξ)) x =
          deriv (fun ξ ↦ Q ξ ^ 2 / A ξ) x + (A x / ρ) * deriv (fun ξ ↦ Q ξ / A ξ) x := by
  rintro ⟨g, hg, hcurve⟩
  let C₁ : ℝ × ℝ → ℝ := fun z ↦ -(z.2 ^ 2 / z.1 ^ 2) - z.2 / (ρ * z.1)
  let C₂ : ℝ × ℝ → ℝ := fun z ↦ 2 * z.2 / z.1 + 1 / ρ
  have hcurve' : ∀ (A Q : ℝ → ℝ), ContDiff ℝ 1 A → ContDiff ℝ 1 Q → (∀ x, 0 < A x) →
      ∀ x, deriv (fun ξ ↦ g (A ξ, Q ξ)) x =
        C₁ (A x, Q x) * deriv A x + C₂ (A x, Q x) * deriv Q x := by
    intro A Q hA hQ hA_pos x
    have hAd := (hA.differentiable one_ne_zero x).hasDerivAt
    have hQd := (hQ.differentiable one_ne_zero x).hasDerivAt
    have hAne := (hA_pos x).ne'
    rw [hcurve A Q hA hQ hA_pos x, ((hQd.fun_pow 2).fun_div hAd hAne).deriv,
      (hQd.fun_div hAd hAne).deriv]
    simp only [C₁, C₂]; field_simp; ring
  have hpart := partials_eq_of_curve_deriv (C₁ := C₁) (C₂ := C₂) hg hcurve'
  have hsymm := mixed_partial_symm_on_pos_fst (C₁ := C₁) (C₂ := C₂) hg hpart (a := 1) (b := 0)
    one_pos
  have hC₁ : deriv (fun v ↦ C₁ (1, v)) 0 = -1 / ρ := by
    have hfn : (fun v : ℝ ↦ C₁ (1, v)) = fun v ↦ -(v ^ 2) - v / ρ := by
      funext v; simp [C₁]
    have hid : HasDerivAt (fun v : ℝ ↦ v) 1 0 := hasDerivAt_id 0
    rw [hfn, (((hasDerivAt_pow 2 (0 : ℝ)).fun_neg).fun_sub (hid.div_const ρ)).deriv]
    simp [neg_div]
  have hC₂ : deriv (fun u ↦ C₂ (u, 0)) 1 = 0 := by
    have hfn : (fun u : ℝ ↦ C₂ (u, 0)) = fun _ ↦ 1 / ρ := by funext u; simp [C₂]
    rw [hfn]; simp
  rw [hC₁, hC₂] at hsymm
  exact hρ (inv_eq_zero.mp (neg_eq_zero.mp (by simpa [neg_div] using hsymm)))

/-- Generalized total pressure `p_t(A, Q) = α * (ρ / 2) * (Q / A) ^ 2 + p(A)` for state vector
`U = (A, Q)`. -/
noncomputable def generalizedTotalPressure (α ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) : ℝ :=
  α * (ρ / 2) * (U.2 / U.1) ^ 2 + vascularPressure P_ext β A₀ U.1

/-- Definitional expansion of `Hemodynamics.generalizedTotalPressure`. -/
theorem generalizedTotalPressure_def (α ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) :
    generalizedTotalPressure α ρ P_ext β A₀ U =
      α * (ρ / 2) * (U.2 / U.1) ^ 2 + vascularPressure P_ext β A₀ U.1 := rfl

@[simp, grind =]
theorem generalizedTotalPressure_apply (α ρ P_ext β A₀ A Q : ℝ) :
    generalizedTotalPressure α ρ P_ext β A₀ (A, Q) =
      α * (ρ / 2) * (Q / A) ^ 2 + vascularPressure P_ext β A₀ A := rfl

/-- Generalized total pressure at zero flow equals the algebraic vascular pressure. -/
@[grind =]
theorem generalizedTotalPressure_zero_flow (α ρ P_ext β A₀ A : ℝ) :
    generalizedTotalPressure α ρ P_ext β A₀ (A, 0) = vascularPressure P_ext β A₀ A := by
  simp [generalizedTotalPressure_def]

/-- Generalized total pressure expressed in terms of axial velocity `u` where `Q = A * u` and
`A ≠ 0`. -/
theorem generalizedTotalPressure_eq_velocity (α ρ P_ext β A₀ : ℝ) {A u : ℝ} (hA : A ≠ 0) :
    generalizedTotalPressure α ρ P_ext β A₀ (A, A * u) =
      α * (ρ / 2) * u ^ 2 + vascularPressure P_ext β A₀ A := by
  simp [generalizedTotalPressure_apply, mul_div_cancel_left₀ u hA]

end Papers.arxiv_2501_16115.Hemodynamics

end
