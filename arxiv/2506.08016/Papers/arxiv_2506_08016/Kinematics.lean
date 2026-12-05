/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Andrei Stan, "Stratified
   equatorial flows in cylindrical coordinates with surface tension", arXiv:2506.08016,
   https://arxiv.org/abs/2506.08016, DOI: https://doi.org/10.1007/s00605-024-02007-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotating Cylindrical Euler Kinematics, Azimuthal Reduction, and Free-Surface Mean Curvature

This module formalizes Section 2 (`\section{Preliminaries}`, lines 116–169), the azimuthal
reduction in Section 3 (`\section{Main result}`, lines 171–220), and Section 3.1
(`\subsection{On the dynamic conditions}`, lines 325–347) of *Stratified equatorial flows in
cylindrical coordinates with surface tension* (`arXiv:2506.08016v1`):

1. **Rotating cylindrical vectors and accelerations**: defines `omegaVec`, `velVec`, `posVec`, and
   `gravityVec` in `(e_r, e_θ, e_z)`, proving `coriolis_crossProduct` and
   `centripetal_crossProduct`.
2. **Full 3D cylindrical Euler system, mass conservation, and boundary conditions**: defines
   `SatisfiesBodyForceEuler`, `SatisfiesUnsteadyEuler`, `satisfiesUnsteadyEuler_iff_bodyForce`,
   `cylindricalGrad`, `cylindricalDiv`, `SatisfiesMassConservation` (with steady specialization),
   kinematic boundary conditions, `surfaceNormalVec`, `surfaceUnitNormal`, and `SatisfiesDynamicBC`.
3. **Steady `z`-invariant purely azimuthal reduction and transport PDE**: proves mass-conservation
   and kinematic-BC reductions, equivalences with `SatisfiesAzimuthalEuler` and
   `SatisfiesModifiedAzimuthalEuler`, and `vorticityFlux_transport_pde` via Schwarz symmetry.
4. **Free-surface unit normal, cylindrical mean curvature, and Erratum 1 disproof**: proves the
   azimuthal outward unit normal, sharp divergence `cylindricalDiv_surfaceUnitNormal_azimuthal`
   and free-surface specialization, and `not_cylindricalDiv_surfaceUnitNormal_eq_sq_numerator`
   refuting the squared-radius numerator printed in `\label{eq:33}`.

## Main declarations

- `Papers.arxiv_2506_08016.omegaVec`, `Papers.arxiv_2506_08016.velVec`,
  `Papers.arxiv_2506_08016.posVec`, `Papers.arxiv_2506_08016.gravityVec`,
  `Papers.arxiv_2506_08016.coriolis_crossProduct`,
  `Papers.arxiv_2506_08016.centripetal_crossProduct`
- `Papers.arxiv_2506_08016.SatisfiesBodyForceEuler`,
  `Papers.arxiv_2506_08016.SatisfiesUnsteadyEuler`,
  `Papers.arxiv_2506_08016.satisfiesUnsteadyEuler_iff_bodyForce`
- `Papers.arxiv_2506_08016.cylindricalGrad`, `Papers.arxiv_2506_08016.cylindricalDiv`,
  `Papers.arxiv_2506_08016.SatisfiesMassConservation`,
  `Papers.arxiv_2506_08016.satisfiesMassConservation_steady_iff`
- `Papers.arxiv_2506_08016.SatisfiesBottomKinematicBC`,
  `Papers.arxiv_2506_08016.SatisfiesSurfaceKinematicBC`,
  `Papers.arxiv_2506_08016.surfaceNormalVec`, `Papers.arxiv_2506_08016.surfaceUnitNormal`,
  `Papers.arxiv_2506_08016.SatisfiesDynamicBC`
- `Papers.arxiv_2506_08016.SatisfiesAzimuthalEuler`,
  `Papers.arxiv_2506_08016.satisfiesUnsteadyEuler_azimuthal_iff`,
  `Papers.arxiv_2506_08016.modifiedVel`,
  `Papers.arxiv_2506_08016.SatisfiesModifiedAzimuthalEuler`,
  `Papers.arxiv_2506_08016.satisfiesAzimuthalEuler_iff_modified`,
  `Papers.arxiv_2506_08016.vorticityFlux`, `Papers.arxiv_2506_08016.vorticityFlux_transport_pde`
- `Papers.arxiv_2506_08016.surfaceNormalVec_azimuthal`,
  `Papers.arxiv_2506_08016.surfaceUnitNormal_azimuthal_eq`,
  `Papers.arxiv_2506_08016.sum_sq_surfaceUnitNormal_azimuthal`,
  `Papers.arxiv_2506_08016.cylindricalDiv_surfaceUnitNormal_azimuthal`,
  `Papers.arxiv_2506_08016.cylindricalDiv_surfaceUnitNormal_azimuthal_of_contDiffAt`,
  `Papers.arxiv_2506_08016.cylindricalDiv_surfaceUnitNormal_freeSurface`,
  `Papers.arxiv_2506_08016.not_cylindricalDiv_surfaceUnitNormal_eq_sq_numerator`

## Source correspondence

Corresponds to `formatul_revistei.tex` (lines 116–220 and 325–347):
- `\label{eq:1}` (lines 123–131): `SatisfiesBodyForceEuler`, `satisfiesBodyForceEuler_def`
- `\label{eq:2}` (lines 132–135): `SatisfiesMassConservation`,
  `satisfiesMassConservation_steady_iff`, `satisfiesMassConservation_azimuthal`
- Coriolis and centripetal accelerations (lines 137–148): `omegaVec`, `velVec`, `posVec`,
  `gravityVec`, `coriolis_crossProduct`, `centripetal_crossProduct`,
  `satisfiesUnsteadyEuler_iff_bodyForce`
- `\label{eq:5}` (lines 149–157): `SatisfiesUnsteadyEuler`, `satisfiesUnsteadyEuler_def`
- `\label{eq:7}` (lines 159–161): `SatisfiesBottomKinematicBC`,
  `satisfiesBottomKinematicBC_azimuthal`
- `\label{eq:6}` (lines 162–164): `SatisfiesSurfaceKinematicBC`,
  `satisfiesSurfaceKinematicBC_steady_iff`, `satisfiesSurfaceKinematicBC_azimuthal`
- `\label{eq:8}` (lines 165–168), `\label{eq:10}` (lines 183–185): `cylindricalDiv`,
  `surfaceNormalVec`, `surfaceUnitNormal`, `SatisfiesDynamicBC`, `satisfiesDynamicBC_azimuthal_iff`
- `\label{eq:9}` (lines 179–181), `\label{eq:11}` (lines 191–197): `SatisfiesAzimuthalEuler`,
  `deriv_z_eq_zero_of_satisfiesUnsteadyEuler_azimuthal`, `satisfiesUnsteadyEuler_azimuthal_iff`
- `\label{eq:12}` (lines 199–205): `modifiedVel`, `SatisfiesModifiedAzimuthalEuler`,
  `satisfiesAzimuthalEuler_iff_modified`
- `\label{eq:14}` (lines 206–219): `vorticityFlux`, `contDiffOn_vorticityFlux`,
  `vorticityFlux_transport_pde`
- `\label{eq:32}` (lines 328–335): `cylindricalGrad`, `cylindricalGrad_freeSurface`,
  `surfaceNormalVec_azimuthal`, `surfaceUnitNormal_azimuthal_eq`,
  `sum_sq_surfaceUnitNormal_azimuthal`
- `\label{eq:33}` and dynamic pressure jump (lines 336–347):
  `hasDerivAt_mul_surfaceUnitNormal_azimuthal_zero`, `hasDerivAt_surfaceUnitNormal_azimuthal_one`,
  `cylindricalDiv_surfaceUnitNormal_azimuthal`,
  `cylindricalDiv_surfaceUnitNormal_azimuthal_of_contDiffAt`,
  `cylindricalDiv_surfaceUnitNormal_freeSurface`,
  `cylindricalDiv_surfaceUnitNormal_freeSurface_of_contDiffAt`,
  `satisfiesDynamicBC_azimuthal_eq_curvature_iff`,
  `not_cylindricalDiv_surfaceUnitNormal_eq_sq_numerator`

## Formalization Notes

1. **Free-surface mean-curvature numerator (`\label{eq:33}`, line 342 of `formatul_revistei.tex`)**:
   Line 339 computes `-(1 / r) * (r^2 h_{θθ} / (r^2 + h_θ^2)^{3/2})` and line 340 cancels `r` to
   obtain `(r^2 + 2 h_θ^2) / (r^2 + h_θ^2)^{3/2} - r h_{θθ} / (r^2 + h_θ^2)^{3/2}`. Substituting
   `r = R + h(θ)` on line 342, the paper prints a squared factor
   `h_{θθ} (R + h(θ))^2` in the second numerator instead of `(R + h(θ)) h_{θθ}`. At `R = 2`,
   `h(θ) = θ^2 / 2`, `θ = 0`, `z = 0`, the true cylindrical divergence is `1 / 4` while
   `\label{eq:33}` gives `0`. Disproved in
   `Papers.arxiv_2506_08016.not_cylindricalDiv_surfaceUnitNormal_eq_sq_numerator` and repaired in
   `Papers.arxiv_2506_08016.cylindricalDiv_surfaceUnitNormal_azimuthal` and
   `Papers.arxiv_2506_08016.cylindricalDiv_surfaceUnitNormal_freeSurface`.
2. **Advection typesetting typos in `\label{eq:1}` and `\label{eq:5}` (lines 127, 129, 153, 155)**:
   Lines 127 and 153 print `wvz` for `w v_z`, and lines 129 and 155 print `(v / r) + w_θ` for
   `(v / r) w_θ` (both vanish under `u = v = 0`, `w = w(r, θ)` in `\label{eq:9}`). Formalized with
   the standard cylindrical material derivative in `SatisfiesBodyForceEuler` and
   `SatisfiesUnsteadyEuler`.
-/

public section

noncomputable section

open Set Filter
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2506_08016

private theorem ext_fin_three {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Section 1: Rotating Cylindrical Vectors and Inertial Accelerations -/

/-- Planetary angular-velocity vector `-\Omega (\sin \theta \, e_r + \cos \theta \, e_\theta)` in
right-handed equatorial cylindrical coordinates `(e_r, e_θ, e_z)`. -/
def omegaVec (Ω θ : ℝ) : Fin 3 → ℝ := ![-Ω * Real.sin θ, -Ω * Real.cos θ, 0]

theorem omegaVec_def (Ω θ : ℝ) : omegaVec Ω θ = ![-Ω * Real.sin θ, -Ω * Real.cos θ, 0] := by rfl
@[simp] theorem omegaVec_zero (Ω θ : ℝ) : omegaVec Ω θ 0 = -Ω * Real.sin θ := by rfl
@[simp] theorem omegaVec_one (Ω θ : ℝ) : omegaVec Ω θ 1 = -Ω * Real.cos θ := by rfl
@[simp] theorem omegaVec_two (Ω θ : ℝ) : omegaVec Ω θ 2 = 0 := by rfl

/-- Fluid velocity vector `u e_r + v e_θ + w e_z` in cylindrical components. -/
def velVec (u v w : ℝ) : Fin 3 → ℝ := ![u, v, w]

theorem velVec_def (u v w : ℝ) : velVec u v w = ![u, v, w] := by rfl
@[simp] theorem velVec_zero (u v w : ℝ) : velVec u v w 0 = u := by rfl
@[simp] theorem velVec_one (u v w : ℝ) : velVec u v w 1 = v := by rfl
@[simp] theorem velVec_two (u v w : ℝ) : velVec u v w 2 = w := by rfl

/-- Radial position vector `r e_r` in equatorial cylindrical coordinates. -/
def posVec (r : ℝ) : Fin 3 → ℝ := ![r, 0, 0]

theorem posVec_def (r : ℝ) : posVec r = ![r, 0, 0] := by rfl
@[simp] theorem posVec_zero (r : ℝ) : posVec r 0 = r := by rfl
@[simp] theorem posVec_one (r : ℝ) : posVec r 1 = 0 := by rfl
@[simp] theorem posVec_two (r : ℝ) : posVec r 2 = 0 := by rfl

/-- Radial gravitational body-force vector `(-g, 0, 0)` in cylindrical coordinates. -/
def gravityVec (g : ℝ) : Fin 3 → ℝ := ![-g, 0, 0]

theorem gravityVec_def (g : ℝ) : gravityVec g = ![-g, 0, 0] := by rfl
@[simp] theorem gravityVec_zero (g : ℝ) : gravityVec g 0 = -g := by rfl
@[simp] theorem gravityVec_one (g : ℝ) : gravityVec g 1 = 0 := by rfl
@[simp] theorem gravityVec_two (g : ℝ) : gravityVec g 2 = 0 := by rfl

/-- Exact Coriolis acceleration `2 \vec{\Omega} \times \vec{u}` in cylindrical components. -/
theorem coriolis_crossProduct (Ω θ u v w : ℝ) :
    (2 • omegaVec Ω θ) ⨯₃ velVec u v w =
      ![-2 * Ω * w * Real.cos θ, 2 * Ω * w * Real.sin θ,
        2 * Ω * (u * Real.cos θ - v * Real.sin θ)] := by
  refine ext_fin_three ?_ ?_ ?_
  · simp only [cross_apply, Pi.smul_apply, omegaVec_one, omegaVec_two, velVec_one, velVec_two,
      Matrix.cons_val_zero]; ring
  · simp only [cross_apply, Pi.smul_apply, omegaVec_zero, omegaVec_two, velVec_zero, velVec_two,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp only [cross_apply, Pi.smul_apply, omegaVec_zero, omegaVec_one, velVec_zero, velVec_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

/-- Exact centripetal acceleration `\vec{\Omega} \times (\vec{\Omega} \times \vec{r})` in
cylindrical components. -/
theorem centripetal_crossProduct (Ω θ r : ℝ) :
    omegaVec Ω θ ⨯₃ (omegaVec Ω θ ⨯₃ posVec r) =
      ![-r * Ω ^ 2 * Real.cos θ ^ 2, r * Ω ^ 2 * Real.sin θ * Real.cos θ, 0] := by
  refine ext_fin_three ?_ ?_ ?_
  · simp only [cross_apply, omegaVec_zero, omegaVec_one, omegaVec_two, posVec_zero, posVec_one,
      posVec_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  · simp only [cross_apply, omegaVec_zero, omegaVec_one, omegaVec_two, posVec_zero, posVec_one,
      posVec_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  · simp only [cross_apply, omegaVec_zero, omegaVec_one, omegaVec_two, posVec_zero, posVec_one,
      posVec_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring

/-! ### Section 2: Full 3D Cylindrical Euler System, Mass Conservation, and Boundary Conditions -/

/-- Full unsteady inviscid Euler equations in cylindrical coordinates `(r, θ, z)` with general
body-force vector `F = (F_r, F_θ, F_z)` at `(t, r, θ, z)`. -/
def SatisfiesBodyForceEuler (ρ u v w p : ℝ → ℝ → ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → Fin 3 → ℝ) (t r θ z : ℝ) : Prop :=
  deriv (fun t' ↦ u t' r θ z) t + u t r θ z * deriv (fun r' ↦ u t r' θ z) r +
      (v t r θ z / r) * deriv (fun θ' ↦ u t r θ' z) θ +
      w t r θ z * deriv (fun z' ↦ u t r θ z') z - v t r θ z ^ 2 / r =
    -(1 / ρ t r θ z) * deriv (fun r' ↦ p t r' θ z) r + F t r θ z 0 ∧
  deriv (fun t' ↦ v t' r θ z) t + u t r θ z * deriv (fun r' ↦ v t r' θ z) r +
      (v t r θ z / r) * deriv (fun θ' ↦ v t r θ' z) θ +
      w t r θ z * deriv (fun z' ↦ v t r θ z') z + u t r θ z * v t r θ z / r =
    -(1 / ρ t r θ z) * (1 / r) * deriv (fun θ' ↦ p t r θ' z) θ + F t r θ z 1 ∧
  deriv (fun t' ↦ w t' r θ z) t + u t r θ z * deriv (fun r' ↦ w t r' θ z) r +
      (v t r θ z / r) * deriv (fun θ' ↦ w t r θ' z) θ +
      w t r θ z * deriv (fun z' ↦ w t r θ z') z =
    -(1 / ρ t r θ z) * deriv (fun z' ↦ p t r θ z') z + F t r θ z 2

theorem satisfiesBodyForceEuler_def (ρ u v w p : ℝ → ℝ → ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → Fin 3 → ℝ) (t r θ z : ℝ) :
    SatisfiesBodyForceEuler ρ u v w p F t r θ z ↔
      deriv (fun t' ↦ u t' r θ z) t + u t r θ z * deriv (fun r' ↦ u t r' θ z) r +
          (v t r θ z / r) * deriv (fun θ' ↦ u t r θ' z) θ +
          w t r θ z * deriv (fun z' ↦ u t r θ z') z - v t r θ z ^ 2 / r =
        -(1 / ρ t r θ z) * deriv (fun r' ↦ p t r' θ z) r + F t r θ z 0 ∧
      deriv (fun t' ↦ v t' r θ z) t + u t r θ z * deriv (fun r' ↦ v t r' θ z) r +
          (v t r θ z / r) * deriv (fun θ' ↦ v t r θ' z) θ +
          w t r θ z * deriv (fun z' ↦ v t r θ z') z + u t r θ z * v t r θ z / r =
        -(1 / ρ t r θ z) * (1 / r) * deriv (fun θ' ↦ p t r θ' z) θ + F t r θ z 1 ∧
      deriv (fun t' ↦ w t' r θ z) t + u t r θ z * deriv (fun r' ↦ w t r' θ z) r +
          (v t r θ z / r) * deriv (fun θ' ↦ w t r θ' z) θ +
          w t r θ z * deriv (fun z' ↦ w t r θ z') z =
        -(1 / ρ t r θ z) * deriv (fun z' ↦ p t r θ z') z + F t r θ z 2 := by exact Iff.rfl

/-- Full unsteady rotating cylindrical Euler equations incorporating Coriolis acceleration,
centripetal acceleration, and radial gravity `-g e_r` at `(t, r, θ, z)`. -/
def SatisfiesUnsteadyEuler (Ω g : ℝ) (ρ u v w p : ℝ → ℝ → ℝ → ℝ → ℝ) (t r θ z : ℝ) : Prop :=
  deriv (fun t' ↦ u t' r θ z) t + u t r θ z * deriv (fun r' ↦ u t r' θ z) r +
      (v t r θ z / r) * deriv (fun θ' ↦ u t r θ' z) θ +
      w t r θ z * deriv (fun z' ↦ u t r θ z') z - v t r θ z ^ 2 / r -
      2 * Ω * w t r θ z * Real.cos θ - r * Ω ^ 2 * Real.cos θ ^ 2 =
    -(1 / ρ t r θ z) * deriv (fun r' ↦ p t r' θ z) r - g ∧
  deriv (fun t' ↦ v t' r θ z) t + u t r θ z * deriv (fun r' ↦ v t r' θ z) r +
      (v t r θ z / r) * deriv (fun θ' ↦ v t r θ' z) θ +
      w t r θ z * deriv (fun z' ↦ v t r θ z') z + u t r θ z * v t r θ z / r +
      2 * Ω * w t r θ z * Real.sin θ + r * Ω ^ 2 * Real.sin θ * Real.cos θ =
    -(1 / ρ t r θ z) * (1 / r) * deriv (fun θ' ↦ p t r θ' z) θ ∧
  deriv (fun t' ↦ w t' r θ z) t + u t r θ z * deriv (fun r' ↦ w t r' θ z) r +
      (v t r θ z / r) * deriv (fun θ' ↦ w t r θ' z) θ +
      w t r θ z * deriv (fun z' ↦ w t r θ z') z +
      2 * Ω * (u t r θ z * Real.cos θ - v t r θ z * Real.sin θ) =
    -(1 / ρ t r θ z) * deriv (fun z' ↦ p t r θ z') z

theorem satisfiesUnsteadyEuler_def (Ω g : ℝ) (ρ u v w p : ℝ → ℝ → ℝ → ℝ → ℝ) (t r θ z : ℝ) :
    SatisfiesUnsteadyEuler Ω g ρ u v w p t r θ z ↔
      deriv (fun t' ↦ u t' r θ z) t + u t r θ z * deriv (fun r' ↦ u t r' θ z) r +
          (v t r θ z / r) * deriv (fun θ' ↦ u t r θ' z) θ +
          w t r θ z * deriv (fun z' ↦ u t r θ z') z - v t r θ z ^ 2 / r -
          2 * Ω * w t r θ z * Real.cos θ - r * Ω ^ 2 * Real.cos θ ^ 2 =
        -(1 / ρ t r θ z) * deriv (fun r' ↦ p t r' θ z) r - g ∧
      deriv (fun t' ↦ v t' r θ z) t + u t r θ z * deriv (fun r' ↦ v t r' θ z) r +
          (v t r θ z / r) * deriv (fun θ' ↦ v t r θ' z) θ +
          w t r θ z * deriv (fun z' ↦ v t r θ z') z + u t r θ z * v t r θ z / r +
          2 * Ω * w t r θ z * Real.sin θ + r * Ω ^ 2 * Real.sin θ * Real.cos θ =
        -(1 / ρ t r θ z) * (1 / r) * deriv (fun θ' ↦ p t r θ' z) θ ∧
      deriv (fun t' ↦ w t' r θ z) t + u t r θ z * deriv (fun r' ↦ w t r' θ z) r +
          (v t r θ z / r) * deriv (fun θ' ↦ w t r θ' z) θ +
          w t r θ z * deriv (fun z' ↦ w t r θ z') z +
          2 * Ω * (u t r θ z * Real.cos θ - v t r θ z * Real.sin θ) =
        -(1 / ρ t r θ z) * deriv (fun z' ↦ p t r θ z') z := by exact Iff.rfl

/-- The rotating cylindrical Euler equations coincide with the general cylindrical Euler equations
under effective force `(-g, 0, 0) - 2 \vec{\Omega} \times \vec{u} - \vec{\Omega} \times
(\vec{\Omega} \times \vec{r})`. -/
theorem satisfiesUnsteadyEuler_iff_bodyForce (Ω g : ℝ) (ρ u v w p : ℝ → ℝ → ℝ → ℝ → ℝ)
    (t r θ z : ℝ) :
    SatisfiesUnsteadyEuler Ω g ρ u v w p t r θ z ↔
      SatisfiesBodyForceEuler ρ u v w p
        (fun t' r' θ' z' ↦ gravityVec g -
          (2 • omegaVec Ω θ') ⨯₃ velVec (u t' r' θ' z') (v t' r' θ' z') (w t' r' θ' z') -
          omegaVec Ω θ' ⨯₃ (omegaVec Ω θ' ⨯₃ posVec r')) t r θ z := by
  simp only [SatisfiesUnsteadyEuler, SatisfiesBodyForceEuler, coriolis_crossProduct,
    centripetal_crossProduct, Pi.sub_apply, gravityVec_zero, gravityVec_one, gravityVec_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Cylindrical gradient `(∂_r H, (1 / r) ∂_θ H, ∂_z H)` of a scalar level-set function `H(r, θ, z)`
in cylindrical coordinates `(e_r, e_θ, e_z)`. -/
def cylindricalGrad (H : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun r' ↦ H r' θ z) r, (1 / r) * deriv (fun θ' ↦ H r θ' z) θ, deriv (fun z' ↦ H r θ z') z]

theorem cylindricalGrad_def (H : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylindricalGrad H r θ z =
      ![deriv (fun r' ↦ H r' θ z) r, (1 / r) * deriv (fun θ' ↦ H r θ' z) θ,
        deriv (fun z' ↦ H r θ z') z] := by rfl

@[simp] theorem cylindricalGrad_zero (H : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylindricalGrad H r θ z 0 = deriv (fun r' ↦ H r' θ z) r := by rfl
@[simp] theorem cylindricalGrad_one (H : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylindricalGrad H r θ z 1 = (1 / r) * deriv (fun θ' ↦ H r θ' z) θ := by rfl
@[simp] theorem cylindricalGrad_two (H : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylindricalGrad H r θ z 2 = deriv (fun z' ↦ H r θ z') z := by rfl

/-- Cylindrical divergence `(1 / r) ∂_r (r V_r) + (1 / r) ∂_θ V_θ + ∂_z V_z` of a spatial vector
field `V : ℝ → ℝ → ℝ → Fin 3 → ℝ`. -/
def cylindricalDiv (V : ℝ → ℝ → ℝ → Fin 3 → ℝ) (r θ z : ℝ) : ℝ :=
  (1 / r) * deriv (fun r' ↦ r' * V r' θ z 0) r +
    (1 / r) * deriv (fun θ' ↦ V r θ' z 1) θ + deriv (fun z' ↦ V r θ z' 2) z

theorem cylindricalDiv_def (V : ℝ → ℝ → ℝ → Fin 3 → ℝ) (r θ z : ℝ) :
    cylindricalDiv V r θ z =
      (1 / r) * deriv (fun r' ↦ r' * V r' θ z 0) r +
        (1 / r) * deriv (fun θ' ↦ V r θ' z 1) θ + deriv (fun z' ↦ V r θ z' 2) z := by rfl

/-- Mass-conservation equation `∂_t ρ + (1 / r) ∂_r (ρ r u) + (1 / r) ∂_θ (ρ v) + ∂_z (ρ w) = 0`
in cylindrical coordinates `(r, θ, z)`. -/
def SatisfiesMassConservation (ρ u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (t r θ z : ℝ) : Prop :=
  deriv (fun t' ↦ ρ t' r θ z) t + (1 / r) * deriv (fun r' ↦ ρ t r' θ z * r' * u t r' θ z) r +
    (1 / r) * deriv (fun θ' ↦ ρ t r θ' z * v t r θ' z) θ +
    deriv (fun z' ↦ ρ t r θ z' * w t r θ z') z = 0

theorem satisfiesMassConservation_def (ρ u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (t r θ z : ℝ) :
    SatisfiesMassConservation ρ u v w t r θ z ↔
      deriv (fun t' ↦ ρ t' r θ z) t + (1 / r) * deriv (fun r' ↦ ρ t r' θ z * r' * u t r' θ z) r +
        (1 / r) * deriv (fun θ' ↦ ρ t r θ' z * v t r θ' z) θ +
        deriv (fun z' ↦ ρ t r θ z' * w t r θ z') z = 0 := by exact Iff.rfl

/-- For a time-independent density `ρ(r, θ, z)`, mass conservation reduces to the steady continuity
equation `(1 / r) ∂_r (ρ r u) + (1 / r) ∂_θ (ρ v) + ∂_z (ρ w) = 0`. -/
@[simp]
theorem satisfiesMassConservation_steady_iff (ρ : ℝ → ℝ → ℝ → ℝ)
    (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (t r θ z : ℝ) :
    SatisfiesMassConservation (fun _ r' θ' z' ↦ ρ r' θ' z') u v w t r θ z ↔
      (1 / r) * deriv (fun r' ↦ ρ r' θ z * r' * u t r' θ z) r +
        (1 / r) * deriv (fun θ' ↦ ρ r θ' z * v t r θ' z) θ +
        deriv (fun z' ↦ ρ r θ z' * w t r θ z') z = 0 := by
  simp only [SatisfiesMassConservation, deriv_const', zero_add]

/-- Rigid-bottom kinematic boundary condition `u = v ∂_θ d / r + w ∂_z d` evaluated on the bed
`r = d(θ, z)`. -/
def SatisfiesBottomKinematicBC (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (t θ z : ℝ) : Prop :=
  u t (d θ z) θ z =
    v t (d θ z) θ z * deriv (fun θ' ↦ d θ' z) θ / d θ z +
      w t (d θ z) θ z * deriv (fun z' ↦ d θ z') z

theorem satisfiesBottomKinematicBC_def (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (t θ z : ℝ) :
    SatisfiesBottomKinematicBC u v w d t θ z ↔
      u t (d θ z) θ z =
        v t (d θ z) θ z * deriv (fun θ' ↦ d θ' z) θ / d θ z +
          w t (d θ z) θ z * deriv (fun z' ↦ d θ z') z := by exact Iff.rfl

/-- Free-surface kinematic boundary condition `u = ∂_t h + v ∂_θ h / r + w ∂_z h` evaluated on the
free surface `r = R + h(t, θ, z)`. -/
def SatisfiesSurfaceKinematicBC (R : ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ℝ → ℝ → ℝ → ℝ) (t θ z : ℝ) : Prop :=
  u t (R + h t θ z) θ z =
    deriv (fun t' ↦ h t' θ z) t +
      v t (R + h t θ z) θ z * deriv (fun θ' ↦ h t θ' z) θ / (R + h t θ z) +
      w t (R + h t θ z) θ z * deriv (fun z' ↦ h t θ z') z

theorem satisfiesSurfaceKinematicBC_def (R : ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ℝ → ℝ → ℝ → ℝ) (t θ z : ℝ) :
    SatisfiesSurfaceKinematicBC R u v w h t θ z ↔
      u t (R + h t θ z) θ z =
        deriv (fun t' ↦ h t' θ z) t +
          v t (R + h t θ z) θ z * deriv (fun θ' ↦ h t θ' z) θ / (R + h t θ z) +
          w t (R + h t θ z) θ z * deriv (fun z' ↦ h t θ z') z := by exact Iff.rfl

/-- For a time-independent free-surface profile `h(θ, z)`, the surface kinematic boundary condition
reduces to `u = v ∂_θ h / (R + h) + w ∂_z h`. -/
@[simp]
theorem satisfiesSurfaceKinematicBC_steady_iff (R : ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (t θ z : ℝ) :
    SatisfiesSurfaceKinematicBC R u v w (fun _ θ' z' ↦ h θ' z') t θ z ↔
      u t (R + h θ z) θ z =
        v t (R + h θ z) θ z * deriv (fun θ' ↦ h θ' z) θ / (R + h θ z) +
          w t (R + h θ z) θ z * deriv (fun z' ↦ h θ z') z := by
  simp only [SatisfiesSurfaceKinematicBC, deriv_const', zero_add]

/-- Unnormalized outward cylindrical gradient normal `(1, -(1 / r) ∂_θ h, -∂_z h)` of the level
surface `r - R - h(θ, z) = 0`. -/
def surfaceNormalVec (h : ℝ → ℝ → ℝ) (r θ z : ℝ) : Fin 3 → ℝ :=
  ![1, -(deriv (fun θ' ↦ h θ' z) θ / r), -deriv (fun z' ↦ h θ z') z]

theorem surfaceNormalVec_def (h : ℝ → ℝ → ℝ) (r θ z : ℝ) :
    surfaceNormalVec h r θ z =
      ![1, -(deriv (fun θ' ↦ h θ' z) θ / r), -deriv (fun z' ↦ h θ z') z] := by rfl

@[simp] theorem surfaceNormalVec_zero (h : ℝ → ℝ → ℝ) (r θ z : ℝ) :
    surfaceNormalVec h r θ z 0 = 1 := by rfl
@[simp] theorem surfaceNormalVec_one (h : ℝ → ℝ → ℝ) (r θ z : ℝ) :
    surfaceNormalVec h r θ z 1 = -(deriv (fun θ' ↦ h θ' z) θ / r) := by rfl
@[simp] theorem surfaceNormalVec_two (h : ℝ → ℝ → ℝ) (r θ z : ℝ) :
    surfaceNormalVec h r θ z 2 = -deriv (fun z' ↦ h θ z') z := by rfl

/-- For the free-surface level-set function `H(r, θ, z) = r - R - h(θ, z)`, the cylindrical
gradient `cylindricalGrad H` coincides with `surfaceNormalVec h`. -/
theorem cylindricalGrad_freeSurface (R : ℝ) (h : ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylindricalGrad (fun r' θ' z' ↦ r' - R - h θ' z') r θ z = surfaceNormalVec h r θ z := by
  have hdr : HasDerivAt (fun r' ↦ r' - R - h θ z) 1 r :=
    ((hasDerivAt_id r).sub_const R).sub_const (h θ z)
  have hdθ : deriv (fun θ' ↦ r - R - h θ' z) θ = -deriv (fun θ' ↦ h θ' z) θ := by
    have hfn : (fun θ' ↦ r - R - h θ' z) = fun θ' ↦ (r - R) + -h θ' z := by ext θ'; ring
    rw [hfn, deriv_const_add, deriv.fun_neg]
  have hdz : deriv (fun z' ↦ r - R - h θ z') z = -deriv (fun z' ↦ h θ z') z := by
    have hfn : (fun z' ↦ r - R - h θ z') = fun z' ↦ (r - R) + -h θ z' := by ext z'; ring
    rw [hfn, deriv_const_add, deriv.fun_neg]
  refine ext_fin_three ?_ ?_ ?_
  · rw [cylindricalGrad_zero, surfaceNormalVec_zero, hdr.deriv]
  · rw [cylindricalGrad_one, surfaceNormalVec_one, hdθ]; ring
  · rw [cylindricalGrad_two, surfaceNormalVec_two, hdz]

/-- Outward unit normal vector field `\vec{n} = \vec{N} / \lVert \vec{N} \rVert` associated to the
free surface `r - R - h(θ, z) = 0` in cylindrical components. -/
def surfaceUnitNormal (h : ℝ → ℝ → ℝ) (r θ z : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (1 + (deriv (fun θ' ↦ h θ' z) θ / r) ^ 2 +
    deriv (fun z' ↦ h θ z') z ^ 2))⁻¹ • surfaceNormalVec h r θ z

theorem surfaceUnitNormal_def (h : ℝ → ℝ → ℝ) (r θ z : ℝ) :
    surfaceUnitNormal h r θ z =
      (Real.sqrt (1 + (deriv (fun θ' ↦ h θ' z) θ / r) ^ 2 +
        deriv (fun z' ↦ h θ z') z ^ 2))⁻¹ • surfaceNormalVec h r θ z := by rfl

/-- The outward unit normal vector field `surfaceUnitNormal h r θ z` has unit Euclidean norm
squared at every point `(r, θ, z)`. -/
@[simp]
theorem sum_sq_surfaceUnitNormal (h : ℝ → ℝ → ℝ) (r θ z : ℝ) :
    ∑ i : Fin 3, surfaceUnitNormal h r θ z i ^ 2 = 1 := by
  set a := deriv (fun θ' ↦ h θ' z) θ / r
  set b := deriv (fun z' ↦ h θ z') z
  set S := Real.sqrt (1 + a ^ 2 + b ^ 2)
  have hpos : 0 < 1 + a ^ 2 + b ^ 2 := by positivity
  have hsq : S ^ 2 = 1 + a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hne : S ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [Fin.sum_univ_three, surfaceUnitNormal, Pi.smul_apply, smul_eq_mul,
    surfaceNormalVec_zero, surfaceNormalVec_one, surfaceNormalVec_two]
  change (S⁻¹ * 1) ^ 2 + (S⁻¹ * -a) ^ 2 + (S⁻¹ * -b) ^ 2 = 1
  field_simp; linear_combination -hsq

/-- Dynamic boundary condition `p = P(θ, z) + σ (∇ · \vec{n})` evaluated on the free surface
`r = R + h(θ, z)`. -/
def SatisfiesDynamicBC (R σ : ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) (P h : ℝ → ℝ → ℝ) (t θ z : ℝ) : Prop :=
  p t (R + h θ z) θ z = P θ z + σ * cylindricalDiv (surfaceUnitNormal h) (R + h θ z) θ z

theorem satisfiesDynamicBC_def (R σ : ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ) (P h : ℝ → ℝ → ℝ) (t θ z : ℝ) :
    SatisfiesDynamicBC R σ p P h t θ z ↔
      p t (R + h θ z) θ z =
        P θ z + σ * cylindricalDiv (surfaceUnitNormal h) (R + h θ z) θ z := by exact Iff.rfl

/-! ### Section 3: Steady `z`-Invariant Purely Azimuthal Reduction and Transport PDE -/

/-- Purely azimuthal steady `z`-invariant velocity and density fields identically satisfy the
cylindrical mass-conservation equation. -/
@[simp high]
theorem satisfiesMassConservation_azimuthal (ρ w : ℝ → ℝ → ℝ) (t r θ z : ℝ) :
    SatisfiesMassConservation (fun _ r' θ' _ ↦ ρ r' θ') 0 0
      (fun _ r' θ' _ ↦ w r' θ') t r θ z := by simp [SatisfiesMassConservation]

/-- Purely azimuthal steady `z`-invariant velocity fields and `z`-independent beds `r = d(θ)`
identically satisfy the bottom kinematic boundary condition. -/
@[simp]
theorem satisfiesBottomKinematicBC_azimuthal (w : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (t θ z : ℝ) :
    SatisfiesBottomKinematicBC 0 0 (fun _ r' θ' _ ↦ w r' θ') (fun θ' _ ↦ d θ') t θ z := by
  simp [SatisfiesBottomKinematicBC]

/-- Purely azimuthal steady `z`-invariant velocity fields and steady `z`-independent free surfaces
`r = R + h(θ)` identically satisfy the surface kinematic boundary condition. -/
@[simp high]
theorem satisfiesSurfaceKinematicBC_azimuthal (R : ℝ) (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (t θ z : ℝ) :
    SatisfiesSurfaceKinematicBC R 0 0 (fun _ r' θ' _ ↦ w r' θ') (fun _ θ' _ ↦ h θ') t θ z := by
  simp [SatisfiesSurfaceKinematicBC]

/-- Under steady `z`-invariant fields `p = p(r, θ)`, `P = P(θ)`, and `h = h(θ)`, the dynamic
free-surface boundary condition reduces to `p(R + h(θ), θ) = P(θ) + σ (∇ · \vec{n})`. -/
@[simp]
theorem satisfiesDynamicBC_azimuthal_iff (R σ : ℝ) (p : ℝ → ℝ → ℝ) (P h : ℝ → ℝ) (t θ z : ℝ) :
    SatisfiesDynamicBC R σ (fun _ r' θ' _ ↦ p r' θ') (fun θ' _ ↦ P θ')
        (fun θ' _ ↦ h θ') t θ z ↔
      p (R + h θ) θ =
        P θ + σ * cylindricalDiv (surfaceUnitNormal fun θ' _ ↦ h θ') (R + h θ) θ z := by
  exact Iff.rfl

/-- Steady `z`-invariant purely azimuthal Euler pressure-gradient system in primitive azimuthal
velocity `w(r, θ)`. -/
def SatisfiesAzimuthalEuler (Ω g : ℝ) (ρ w p : ℝ → ℝ → ℝ) (r θ : ℝ) : Prop :=
  deriv (fun r' ↦ p r' θ) r =
    ρ r θ * (2 * Ω * w r θ * Real.cos θ + r * Ω ^ 2 * Real.cos θ ^ 2 - g) ∧
  (1 / r) * deriv (p r) θ =
    -ρ r θ * (2 * Ω * w r θ * Real.sin θ + r * Ω ^ 2 * Real.sin θ * Real.cos θ)

theorem satisfiesAzimuthalEuler_def (Ω g : ℝ) (ρ w p : ℝ → ℝ → ℝ) (r θ : ℝ) :
    SatisfiesAzimuthalEuler Ω g ρ w p r θ ↔
      deriv (fun r' ↦ p r' θ) r =
        ρ r θ * (2 * Ω * w r θ * Real.cos θ + r * Ω ^ 2 * Real.cos θ ^ 2 - g) ∧
      (1 / r) * deriv (p r) θ =
        -ρ r θ * (2 * Ω * w r θ * Real.sin θ + r * Ω ^ 2 * Real.sin θ * Real.cos θ) := by
  exact Iff.rfl

/-- When `ρ(r, θ) ≠ 0`, a purely azimuthal steady `z`-independent flow `(0, 0, w(r, θ))` with
steady pressure `p(r, θ, z)` satisfies the `z`-momentum Euler equation only if `∂_z p = 0`. -/
theorem deriv_z_eq_zero_of_satisfiesUnsteadyEuler_azimuthal {Ω g : ℝ}
    {ρ w : ℝ → ℝ → ℝ} {p : ℝ → ℝ → ℝ → ℝ} {t r θ z : ℝ} (hρ : ρ r θ ≠ 0)
    (heuler : SatisfiesUnsteadyEuler Ω g (fun _ r' θ' _ ↦ ρ r' θ') 0 0
      (fun _ r' θ' _ ↦ w r' θ') (fun _ r' θ' z' ↦ p r' θ' z') t r θ z) :
    deriv (fun z' ↦ p r θ z') z = 0 := by
  have hz := heuler.2.2
  simp only [Pi.zero_apply, zero_mul, zero_div, add_zero, sub_zero, mul_zero, deriv_const'] at hz
  have hneg : (1 / ρ r θ) * deriv (fun z' ↦ p r θ z') z = 0 := by linarith
  exact (mul_eq_zero.mp hneg).resolve_left (one_div_ne_zero hρ)

/-- For steady `z`-independent purely azimuthal fields `(0, 0, w(r, θ))`, `ρ(r, θ)`, and `p(r, θ)`
with `ρ r θ ≠ 0`, the full unsteady cylindrical Euler system holds iff `SatisfiesAzimuthalEuler`
holds. -/
theorem satisfiesUnsteadyEuler_azimuthal_iff {Ω g : ℝ} {ρ w p : ℝ → ℝ → ℝ}
    {t r θ z : ℝ} (hρ : ρ r θ ≠ 0) :
    SatisfiesUnsteadyEuler Ω g (fun _ r' θ' _ ↦ ρ r' θ') 0 0
        (fun _ r' θ' _ ↦ w r' θ') (fun _ r' θ' _ ↦ p r' θ') t r θ z ↔
      SatisfiesAzimuthalEuler Ω g ρ w p r θ := by
  simp only [SatisfiesUnsteadyEuler, SatisfiesAzimuthalEuler, Pi.zero_apply, zero_mul, zero_div,
    zero_pow two_ne_zero, add_zero, zero_add, sub_zero, mul_zero, deriv_const', and_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' : (1 / ρ r θ) * deriv (fun r' ↦ p r' θ) r =
          2 * Ω * w r θ * Real.cos θ + r * Ω ^ 2 * Real.cos θ ^ 2 - g := by linarith
      calc deriv (fun r' ↦ p r' θ) r
          = ρ r θ * ((1 / ρ r θ) * deriv (fun r' ↦ p r' θ) r) := by field_simp
        _ = ρ r θ * (2 * Ω * w r θ * Real.cos θ + r * Ω ^ 2 * Real.cos θ ^ 2 - g) := by rw [h1']
    · have h2' : -(1 / ρ r θ) * ((1 / r) * deriv (p r) θ) =
          2 * Ω * w r θ * Real.sin θ + r * Ω ^ 2 * Real.sin θ * Real.cos θ := by linarith
      calc (1 / r) * deriv (p r) θ
          = -ρ r θ * (-(1 / ρ r θ) * ((1 / r) * deriv (p r) θ)) := by field_simp
        _ = -ρ r θ * (2 * Ω * w r θ * Real.sin θ + r * Ω ^ 2 * Real.sin θ * Real.cos θ) := by
            rw [h2']
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; field_simp; ring, ?_⟩
    have h2' : -(1 / ρ r θ) * (1 / r) * deriv (p r) θ =
        -(1 / ρ r θ) * ((1 / r) * deriv (p r) θ) := by ring
    rw [h2', h2]; field_simp

/-- Modified azimuthal velocity `\mathcal{U}(r, θ) := 2 w(r, θ) + r Ω \cos θ`. -/
def modifiedVel (Ω : ℝ) (w : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ := 2 * w r θ + r * Ω * Real.cos θ

theorem modifiedVel_def (Ω : ℝ) (w : ℝ → ℝ → ℝ) (r θ : ℝ) :
    modifiedVel Ω w r θ = 2 * w r θ + r * Ω * Real.cos θ := by rfl

/-- Steady azimuthal Euler system rewritten in terms of `modifiedVel` (`\mathcal{U}`):
`ρ Ω cos θ \mathcal{U} = ∂_r p + g ρ` and `ρ r Ω sin θ \mathcal{U} = -∂_θ p`. -/
def SatisfiesModifiedAzimuthalEuler (Ω g : ℝ) (ρ w p : ℝ → ℝ → ℝ) (r θ : ℝ) : Prop :=
  ρ r θ * Ω * Real.cos θ * modifiedVel Ω w r θ = deriv (fun r' ↦ p r' θ) r + g * ρ r θ ∧
  ρ r θ * r * Ω * Real.sin θ * modifiedVel Ω w r θ = -deriv (p r) θ

theorem satisfiesModifiedAzimuthalEuler_def (Ω g : ℝ) (ρ w p : ℝ → ℝ → ℝ) (r θ : ℝ) :
    SatisfiesModifiedAzimuthalEuler Ω g ρ w p r θ ↔
      ρ r θ * Ω * Real.cos θ * modifiedVel Ω w r θ = deriv (fun r' ↦ p r' θ) r + g * ρ r θ ∧
      ρ r θ * r * Ω * Real.sin θ * modifiedVel Ω w r θ = -deriv (p r) θ := by exact Iff.rfl

/-- For `r ≠ 0`, the primitive azimuthal Euler system `SatisfiesAzimuthalEuler` is equivalent to
the modified azimuthal system `SatisfiesModifiedAzimuthalEuler`. -/
theorem satisfiesAzimuthalEuler_iff_modified {Ω g : ℝ} {ρ w p : ℝ → ℝ → ℝ}
    {r θ : ℝ} (hr : r ≠ 0) :
    SatisfiesAzimuthalEuler Ω g ρ w p r θ ↔ SatisfiesModifiedAzimuthalEuler Ω g ρ w p r θ := by
  simp only [SatisfiesAzimuthalEuler, SatisfiesModifiedAzimuthalEuler, modifiedVel]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith [h1], ?_⟩
    have h2' : deriv (p r) θ =
        r * (-ρ r θ * (2 * Ω * w r θ * Real.sin θ + r * Ω ^ 2 * Real.sin θ * Real.cos θ)) := by
      calc deriv (p r) θ = r * ((1 / r) * deriv (p r) θ) := by field_simp
        _ = r * (-ρ r θ * (2 * Ω * w r θ * Real.sin θ +
              r * Ω ^ 2 * Real.sin θ * Real.cos θ)) := by rw [h2]
    linarith [h2']
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith [h1], ?_⟩
    have h2' : deriv (p r) θ = -(ρ r θ * r * Ω * Real.sin θ * (2 * w r θ + r * Ω * Real.cos θ)) :=
      by linarith [h2]
    rw [h2']; field_simp

/-- Vorticity-momentum flux `\mathcal{Z}(r, θ) := ρ(r, θ) r Ω \mathcal{U}(r, θ) \cos θ`. -/
def vorticityFlux (Ω : ℝ) (ρ w : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  ρ r θ * r * Ω * modifiedVel Ω w r θ * Real.cos θ

theorem vorticityFlux_def (Ω : ℝ) (ρ w : ℝ → ℝ → ℝ) (r θ : ℝ) :
    vorticityFlux Ω ρ w r θ = ρ r θ * r * Ω * modifiedVel Ω w r θ * Real.cos θ := by rfl

/-- Smoothness of `vorticityFlux` inherited from `ρ` and `w`. -/
theorem contDiffOn_vorticityFlux {Ω : ℝ} {ρ w : ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)} {n : WithTop ℕ∞}
    (hρ : ContDiffOn ℝ n (Function.uncurry ρ) O)
    (hw : ContDiffOn ℝ n (Function.uncurry w) O) :
    ContDiffOn ℝ n (Function.uncurry (vorticityFlux Ω ρ w)) O := by
  have hcos : ContDiffOn ℝ n (fun q : ℝ × ℝ ↦ Real.cos q.2) O :=
    (Real.contDiff_cos.comp contDiff_snd).contDiffOn
  have hU : ContDiffOn ℝ n (fun q : ℝ × ℝ ↦ modifiedVel Ω w q.1 q.2) O :=
    (contDiffOn_const.mul hw).add ((contDiffOn_fst.mul contDiffOn_const).mul hcos)
  exact (((hρ.mul contDiffOn_fst).mul contDiffOn_const).mul hU).mul hcos

/-- First partial derivative of a `C¹` function `f : ℝ → ℝ → ℝ` on an open set `O ⊆ ℝ × ℝ`
expressed via the Fréchet derivative of `Function.uncurry f` along `(1, 0)`. -/
theorem hasDerivAt_partial_fst_of_contDiffOn {f : ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 (Function.uncurry f) O) {r θ : ℝ} (hmem : (r, θ) ∈ O) :
    HasDerivAt (fun r' ↦ f r' θ) (fderiv ℝ (Function.uncurry f) (r, θ) (1, 0)) r := by
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (r, θ)) (r, θ) :=
    ((hf.contDiffAt (hO.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
  exact hF.comp_hasDerivAt r (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r θ))

/-- Second partial derivative of a `C¹` function `f : ℝ → ℝ → ℝ` on an open set `O ⊆ ℝ × ℝ`
expressed via the Fréchet derivative of `Function.uncurry f` along `(0, 1)`. -/
theorem hasDerivAt_partial_snd_of_contDiffOn {f : ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 (Function.uncurry f) O) {r θ : ℝ} (hmem : (r, θ) ∈ O) :
    HasDerivAt (f r) (fderiv ℝ (Function.uncurry f) (r, θ) (0, 1)) θ := by
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (r, θ)) (r, θ) :=
    ((hf.contDiffAt (hO.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
  exact hF.comp_hasDerivAt θ (HasDerivAt.prodMk (hasDerivAt_const θ r) (hasDerivAt_id θ))

private lemma mixed_partial_deriv_comm_of_contDiffOn {p : ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hp : ContDiffOn ℝ 2 (Function.uncurry p) O) {r θ : ℝ} (hmem : (r, θ) ∈ O) :
    DifferentiableAt ℝ (fun θ' ↦ deriv (fun r' ↦ p r' θ') r) θ ∧
      deriv (fun θ' ↦ deriv (fun r' ↦ p r' θ') r) θ = deriv (fun r' ↦ deriv (p r') θ) r := by
  set P : ℝ × ℝ → ℝ := Function.uncurry p
  have hpAt : ContDiffAt ℝ 2 P (r, θ) := hp.contDiffAt (hO.mem_nhds hmem)
  have hp1 : ContDiffOn ℝ 1 P O := hp.of_le (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ P (r, θ) := hpAt.isSymmSndFDerivAt (by simp)
  have hdP : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) (r, θ)) (r, θ) :=
    ((hpAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h_rθ_fderiv : HasDerivAt (fun θ' ↦ fderiv ℝ P (r, θ') (1, 0))
      (fderiv ℝ (fderiv ℝ P) (r, θ) (0, 1) (1, 0)) θ := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (r, θ) hdP
    exact h1.comp_hasDerivAt θ (HasDerivAt.prodMk (hasDerivAt_const θ r) (hasDerivAt_id θ))
  have h_θr_fderiv : HasDerivAt (fun r' ↦ fderiv ℝ P (r', θ) (0, 1))
      (fderiv ℝ (fderiv ℝ P) (r, θ) (1, 0) (0, 1)) r := by
    have h2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (r, θ) hdP
    exact h2.comp_hasDerivAt r (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r θ))
  have heq_rθ : (fun θ' ↦ deriv (fun r' ↦ p r' θ') r) =ᶠ[𝓝 θ]
      fun θ' ↦ fderiv ℝ P (r, θ') (1, 0) := by
    filter_upwards [((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds
      (hO.mem_nhds hmem)] with θ' hθ'
    exact (hasDerivAt_partial_fst_of_contDiffOn hO hp1 hθ').deriv
  have heq_θr : (fun r' ↦ deriv (p r') θ) =ᶠ[𝓝 r] fun r' ↦ fderiv ℝ P (r', θ) (0, 1) := by
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds
      (hO.mem_nhds hmem)] with r' hr'
    exact (hasDerivAt_partial_snd_of_contDiffOn hO hp1 hr').deriv
  have hd_rθ := h_rθ_fderiv.congr_of_eventuallyEq heq_rθ
  have hd_θr := h_θr_fderiv.congr_of_eventuallyEq heq_θr
  exact ⟨hd_rθ.differentiableAt, by rw [hd_rθ.deriv, hd_θr.deriv, hsymm (0, 1) (1, 0)]⟩

/-- Compatibility transport PDE `(r sin θ) ∂_r \mathcal{Z} + (cos θ) ∂_θ \mathcal{Z} =
(r cos θ) g ∂_θ ρ` for any solution `(w, p)` of `SatisfiesModifiedAzimuthalEuler` on an open set
`O ⊆ ℝ × ℝ` with `C²` pressure `p` and `C¹` density `ρ`. -/
theorem vorticityFlux_transport_pde {Ω g : ℝ} {ρ w p : ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hp : ContDiffOn ℝ 2 (Function.uncurry p) O)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) O)
    (hsol : ∀ r' θ', (r', θ') ∈ O → SatisfiesModifiedAzimuthalEuler Ω g ρ w p r' θ')
    {r θ : ℝ} (hmem : (r, θ) ∈ O) :
    (r * Real.sin θ) * deriv (fun r' ↦ vorticityFlux Ω ρ w r' θ) r +
        Real.cos θ * deriv (vorticityFlux Ω ρ w r) θ =
      (r * Real.cos θ) * g * deriv (ρ r) θ := by
  set Z := vorticityFlux Ω ρ w
  obtain ⟨hpr_diff, hmixed⟩ := mixed_partial_deriv_comm_of_contDiffOn hO hp hmem
  have hρ_diff : DifferentiableAt ℝ (ρ r) θ :=
    (hasDerivAt_partial_snd_of_contDiffOn hO hρ hmem).differentiableAt
  have hZ_θ_eq : Z r =ᶠ[𝓝 θ] fun θ' ↦ r * (deriv (fun ξ ↦ p ξ θ') r + g * ρ r θ') := by
    filter_upwards [((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds
      (hO.mem_nhds hmem)] with θ' hθ'
    calc Z r θ' = r * (ρ r θ' * Ω * Real.cos θ' * modifiedVel Ω w r θ') := by
          simp only [Z, vorticityFlux]; ring
      _ = r * (deriv (fun ξ ↦ p ξ θ') r + g * ρ r θ') := by rw [(hsol r θ' hθ').1]
  have hZ_r_eq : (fun r' ↦ Real.sin θ * Z r' θ) =ᶠ[𝓝 r]
      fun r' ↦ Real.cos θ * (-deriv (p r') θ) := by
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds
      (hO.mem_nhds hmem)] with r' hr'
    calc Real.sin θ * Z r' θ
        = Real.cos θ * (ρ r' θ * r' * Ω * Real.sin θ * modifiedVel Ω w r' θ) := by
          simp only [Z, vorticityFlux]; ring
      _ = Real.cos θ * (-deriv (p r') θ) := by rw [(hsol r' θ hr').2]
  have hdZ_θ : deriv (Z r) θ =
      r * (deriv (fun θ' ↦ deriv (fun ξ ↦ p ξ θ') r) θ + g * deriv (ρ r) θ) := by
    rw [Filter.EventuallyEq.deriv_eq hZ_θ_eq, deriv_const_mul_field,
      deriv_fun_add hpr_diff (hρ_diff.const_mul g), deriv_const_mul_field]
  have hdZ_r : Real.sin θ * deriv (fun r' ↦ Z r' θ) r =
      -Real.cos θ * deriv (fun r' ↦ deriv (p r') θ) r := by
    have h := Filter.EventuallyEq.deriv_eq hZ_r_eq
    rw [deriv_const_mul_field, deriv_const_mul_field, deriv.fun_neg] at h
    linarith
  calc (r * Real.sin θ) * deriv (fun r' ↦ Z r' θ) r + Real.cos θ * deriv (Z r) θ
      = r * (Real.sin θ * deriv (fun r' ↦ Z r' θ) r) + Real.cos θ * deriv (Z r) θ := by ring
    _ = r * (-Real.cos θ * deriv (fun r' ↦ deriv (p r') θ) r) +
          Real.cos θ * (r * (deriv (fun θ' ↦ deriv (fun ξ ↦ p ξ θ') r) θ +
            g * deriv (ρ r) θ)) := by rw [hdZ_r, hdZ_θ]
    _ = (r * Real.cos θ) * g * deriv (ρ r) θ := by rw [hmixed]; ring

/-! ### Section 4: Azimuthal Surface Normal, Cylindrical Mean Curvature, and Erratum 1 Disproof -/

/-- For a `z`-independent free-surface profile `h(θ)`, the outward cylindrical gradient normal
reduces to `(1, -h'(θ) / r, 0)`. -/
theorem surfaceNormalVec_azimuthal (h : ℝ → ℝ) (r θ z : ℝ) :
    surfaceNormalVec (fun θ' _ ↦ h θ') r θ z = ![1, -(deriv h θ / r), 0] := by
  refine ext_fin_three ?_ ?_ ?_
  · simp only [surfaceNormalVec_zero, Matrix.cons_val_zero]
  · simp only [surfaceNormalVec_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  · simp only [surfaceNormalVec_two, deriv_const', neg_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]

/-- For `0 < r` and a `z`-independent profile `h(θ)`, the outward unit normal vector reduces to
`(r / \sqrt{r^2 + h'(θ)^2}, -h'(θ) / \sqrt{r^2 + h'(θ)^2}, 0)`. -/
theorem surfaceUnitNormal_azimuthal_eq (h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    surfaceUnitNormal (fun θ' _ ↦ h θ') r θ z =
      ![r / Real.sqrt (r ^ 2 + deriv h θ ^ 2),
        -(deriv h θ) / Real.sqrt (r ^ 2 + deriv h θ ^ 2), 0] := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hpos : 0 < r ^ 2 + deriv h θ ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (r ^ 2 + deriv h θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hnorm : Real.sqrt (1 + (deriv h θ / r) ^ 2 + 0 ^ 2) =
      Real.sqrt (r ^ 2 + deriv h θ ^ 2) / r := by
    have hinside : 1 + (deriv h θ / r) ^ 2 + 0 ^ 2 = (r ^ 2 + deriv h θ ^ 2) / r ^ 2 := by
      field_simp; ring
    rw [hinside, Real.sqrt_div hpos.le, Real.sqrt_sq hr.le]
  refine ext_fin_three ?_ ?_ ?_
  · simp only [surfaceUnitNormal, Pi.smul_apply, smul_eq_mul, surfaceNormalVec_zero, deriv_const',
      hnorm, Matrix.cons_val_zero]; field_simp
  · simp only [surfaceUnitNormal, Pi.smul_apply, smul_eq_mul, surfaceNormalVec_one, deriv_const',
      hnorm, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp
  · simp only [surfaceUnitNormal, Pi.smul_apply, smul_eq_mul, surfaceNormalVec_two, deriv_const',
      neg_zero, mul_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- For a `z`-independent free-surface profile `h(θ)`, the Euclidean norm squared of
`surfaceUnitNormal` equals `1`. -/
theorem sum_sq_surfaceUnitNormal_azimuthal (h : ℝ → ℝ) (r θ z : ℝ) :
    ∑ i : Fin 3, surfaceUnitNormal (fun θ' _ ↦ h θ') r θ z i ^ 2 = 1 :=
  sum_sq_surfaceUnitNormal (fun θ' _ ↦ h θ') r θ z

private lemma rpow_three_div_two_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  calc x ^ (3 / 2 : ℝ) = x ^ ((1 : ℝ) + 1 / 2) := by ring_nf
    _ = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := Real.rpow_add hx 1 (1 / 2)
    _ = x * Real.sqrt x := by rw [Real.rpow_one, Real.sqrt_eq_rpow]

/-- Radial flux derivative `∂_r (r n_r) = r (r^2 + 2 h'(θ)^2) / (r^2 + h'(θ)^2)^{3/2}` of the
azimuthal outward unit normal for `0 < r`. -/
theorem hasDerivAt_mul_surfaceUnitNormal_azimuthal_zero (h : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (θ z : ℝ) :
    HasDerivAt (fun r' ↦ r' * surfaceUnitNormal (fun θ' _ ↦ h θ') r' θ z 0)
      (r * (r ^ 2 + 2 * deriv h θ ^ 2) / (r ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ)) r := by
  set a := deriv h θ
  have hpos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (r ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hpos
  have h_r2 : HasDerivAt (fun r' : ℝ ↦ r' ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id r).fun_pow 2
  have h_sqrt := (h_r2.add_const (a ^ 2)).sqrt hpos.ne'
  have h_quot := h_r2.fun_div h_sqrt hsqrt_pos.ne'
  have heq : (fun r' ↦ r' * surfaceUnitNormal (fun θ' _ ↦ h θ') r' θ z 0) =ᶠ[𝓝 r]
      fun r' : ℝ ↦ r' ^ 2 / Real.sqrt (r' ^ 2 + a ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with r' hr'
    rw [surfaceUnitNormal_azimuthal_eq h hr' θ z, Matrix.cons_val_zero]; ring
  refine (h_quot.congr_of_eventuallyEq heq).congr_deriv ?_
  have hsq : Real.sqrt (r ^ 2 + a ^ 2) ^ 2 = r ^ 2 + a ^ 2 := Real.sq_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (r ^ 2 + a ^ 2) ≠ 0 := hsqrt_pos.ne'
  rw [rpow_three_div_two_eq_mul_sqrt hpos]; field_simp; rw [hsq]; ring

/-- Polar component derivative `∂_θ n_θ = -(r^2 h''(θ)) / (r^2 + h'(θ)^2)^{3/2}` of the azimuthal
outward unit normal when `0 < r` and `deriv h` is differentiable at `θ`. -/
theorem hasDerivAt_surfaceUnitNormal_azimuthal_one {h : ℝ → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hh : DifferentiableAt ℝ (deriv h) θ) (z : ℝ) :
    HasDerivAt (fun θ' ↦ surfaceUnitNormal (fun η _ ↦ h η) r θ' z 1)
      (-(r ^ 2 * deriv (deriv h) θ) / (r ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ)) θ := by
  have hd : HasDerivAt (deriv h) (deriv (deriv h) θ) θ := hh.hasDerivAt
  have hpos : 0 < r ^ 2 + deriv h θ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (r ^ 2 + deriv h θ ^ 2) := Real.sqrt_pos.mpr hpos
  have hd_sq : HasDerivAt (fun θ' ↦ deriv h θ' ^ 2) (2 * deriv h θ * deriv (deriv h) θ) θ := by
    simpa [mul_assoc] using hd.fun_pow 2
  have hd_sqrt := (hd_sq.const_add (r ^ 2)).sqrt hpos.ne'
  have h_quot := hd.fun_neg.fun_div hd_sqrt hsqrt_pos.ne'
  have heq : (fun θ' ↦ -deriv h θ' / Real.sqrt (r ^ 2 + deriv h θ' ^ 2)) =
      fun θ' ↦ surfaceUnitNormal (fun η _ ↦ h η) r θ' z 1 := by
    ext θ'
    rw [surfaceUnitNormal_azimuthal_eq h hr θ' z, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← heq]
  refine h_quot.congr_deriv ?_
  have hsq : Real.sqrt (r ^ 2 + deriv h θ ^ 2) ^ 2 = r ^ 2 + deriv h θ ^ 2 := Real.sq_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (r ^ 2 + deriv h θ ^ 2) ≠ 0 := hsqrt_pos.ne'
  rw [rpow_three_div_two_eq_mul_sqrt hpos]; field_simp; rw [hsq]; ring

/-- Sharp cylindrical divergence formula for the azimuthal outward unit normal: for `0 < r` and
`deriv h` differentiable at `θ`,
`∇ · \vec{n} = (r^2 + 2 h'(θ)^2) / (r^2 + h'(θ)^2)^{3/2} - (r h''(θ)) / (r^2 + h'(θ)^2)^{3/2}`
with linear (unsquared) factor `r` in the second numerator. -/
theorem cylindricalDiv_surfaceUnitNormal_azimuthal {h : ℝ → ℝ} {r θ z : ℝ} (hr : 0 < r)
    (hh : DifferentiableAt ℝ (deriv h) θ) :
    cylindricalDiv (surfaceUnitNormal fun θ' _ ↦ h θ') r θ z =
      (r ^ 2 + 2 * deriv h θ ^ 2) / (r ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
        (r * deriv (deriv h) θ) / (r ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) := by
  have hdr := (hasDerivAt_mul_surfaceUnitNormal_azimuthal_zero h hr θ z).deriv
  have hdθ := (hasDerivAt_surfaceUnitNormal_azimuthal_one hr hh z).deriv
  have hdz : deriv (fun z' ↦ surfaceUnitNormal (fun θ' _ ↦ h θ') r θ z' 2) z = 0 := by
    have hz_eq : (fun z' ↦ surfaceUnitNormal (fun θ' _ ↦ h θ') r θ z' 2) = fun _ ↦ 0 := by
      ext z'
      rw [surfaceUnitNormal_azimuthal_eq h hr θ z', Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
    rw [hz_eq, deriv_const']
  have hr_ne : r ≠ 0 := hr.ne'
  have hpos : 0 < r ^ 2 + deriv h θ ^ 2 := by positivity
  have hpow_ne : (r ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  rw [cylindricalDiv_def, hdr, hdθ, hdz]; field_simp; ring

/-- `C²` corollary for the cylindrical divergence of the azimuthal outward unit normal when `0 < r`
and `ContDiffAt ℝ 2 h θ`. -/
theorem cylindricalDiv_surfaceUnitNormal_azimuthal_of_contDiffAt {h : ℝ → ℝ} {r θ z : ℝ}
    (hr : 0 < r) (hh : ContDiffAt ℝ 2 h θ) :
    cylindricalDiv (surfaceUnitNormal fun θ' _ ↦ h θ') r θ z =
      (r ^ 2 + 2 * deriv h θ ^ 2) / (r ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
        (r * deriv (deriv h) θ) / (r ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ h) θ := hh.fderiv_right (m := 1) le_rfl
  have hd : ContDiffAt ℝ 1 (deriv h) θ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp θ hdf
  exact cylindricalDiv_surfaceUnitNormal_azimuthal hr (hd.differentiableAt one_ne_zero)

/-- Sharp free-surface specialization of `cylindricalDiv_surfaceUnitNormal_azimuthal` at
`r = R + h(θ)` when `0 < R + h θ` and `deriv h` is differentiable at `θ`, yielding linear factor
`(R + h θ) * deriv (deriv h) θ` in the second numerator. -/
theorem cylindricalDiv_surfaceUnitNormal_freeSurface {R : ℝ} {h : ℝ → ℝ} {θ z : ℝ}
    (hr : 0 < R + h θ) (hh : DifferentiableAt ℝ (deriv h) θ) :
    cylindricalDiv (surfaceUnitNormal fun θ' _ ↦ h θ') (R + h θ) θ z =
      ((R + h θ) ^ 2 + 2 * deriv h θ ^ 2) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
        ((R + h θ) * deriv (deriv h) θ) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) :=
  cylindricalDiv_surfaceUnitNormal_azimuthal hr hh

/-- `C²` free-surface specialization of `cylindricalDiv_surfaceUnitNormal_azimuthal_of_contDiffAt`
at `r = R + h(θ)` when `0 < R + h θ` and `ContDiffAt ℝ 2 h θ`. -/
theorem cylindricalDiv_surfaceUnitNormal_freeSurface_of_contDiffAt {R : ℝ} {h : ℝ → ℝ} {θ z : ℝ}
    (hr : 0 < R + h θ) (hh : ContDiffAt ℝ 2 h θ) :
    cylindricalDiv (surfaceUnitNormal fun θ' _ ↦ h θ') (R + h θ) θ z =
      ((R + h θ) ^ 2 + 2 * deriv h θ ^ 2) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
        ((R + h θ) * deriv (deriv h) θ) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) :=
  cylindricalDiv_surfaceUnitNormal_azimuthal_of_contDiffAt hr hh

/-- Under steady `z`-invariant fields with `0 < R + h θ` and `deriv h` differentiable at `θ`, the
capillary dynamic boundary condition is equivalent to the exact surface-pressure jump relation
`P(θ) = p(R + h(θ), θ) - σ [((R + h)^2 + 2 h_θ^2) / ((R + h)^2 + h_θ^2)^{3/2} -
((R + h) h_{θθ}) / ((R + h)^2 + h_θ^2)^{3/2}]`. -/
theorem satisfiesDynamicBC_azimuthal_eq_curvature_iff {R σ : ℝ} {p : ℝ → ℝ → ℝ} {P h : ℝ → ℝ}
    {t θ z : ℝ} (hr : 0 < R + h θ) (hh : DifferentiableAt ℝ (deriv h) θ) :
    SatisfiesDynamicBC R σ (fun _ r' θ' _ ↦ p r' θ') (fun θ' _ ↦ P θ')
        (fun θ' _ ↦ h θ') t θ z ↔
      P θ = p (R + h θ) θ -
        σ * (((R + h θ) ^ 2 + 2 * deriv h θ ^ 2) /
              ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
            ((R + h θ) * deriv (deriv h) θ) /
              ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ)) := by
  rw [satisfiesDynamicBC_azimuthal_iff, cylindricalDiv_surfaceUnitNormal_freeSurface hr hh]
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- Disproof of the squared-radius numerator `(R + h(θ))^2 h''(θ)` in the free-surface mean
curvature identity: for `R = 2`, real-analytic profile `h(θ) = θ^2 / 2`, `θ = 0`, and `z = 0`, one
has `0 < R`, `ContDiff ℝ ⊤ h`, `0 < R + h θ`, and
`cylindricalDiv (surfaceUnitNormal ...) (R + h θ) θ z = 1 / 4`, whereas replacing
`(R + h θ) * deriv (deriv h) θ` by `deriv (deriv h) θ * (R + h θ) ^ 2` yields `0`. -/
theorem not_cylindricalDiv_surfaceUnitNormal_eq_sq_numerator :
    let R : ℝ := 2
    let h : ℝ → ℝ := fun θ ↦ θ ^ 2 / 2
    let θ : ℝ := 0
    let z : ℝ := 0
    0 < R ∧ ContDiff ℝ ⊤ h ∧ 0 < R + h θ ∧
    cylindricalDiv (surfaceUnitNormal fun θ' _ ↦ h θ') (R + h θ) θ z = 1 / 4 ∧
    (((R + h θ) ^ 2 + 2 * deriv h θ ^ 2) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
      (deriv (deriv h) θ * (R + h θ) ^ 2) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) = 0) ∧
    ¬ (∀ (R' : ℝ) (h' : ℝ → ℝ) (θ' z' : ℝ),
        0 < R' → ContDiff ℝ ⊤ h' → 0 < R' + h' θ' →
        cylindricalDiv (surfaceUnitNormal fun η _ ↦ h' η) (R' + h' θ') θ' z' =
          ((R' + h' θ') ^ 2 + 2 * deriv h' θ' ^ 2) /
              ((R' + h' θ') ^ 2 + deriv h' θ' ^ 2) ^ (3 / 2 : ℝ) -
            (deriv (deriv h') θ' * (R' + h' θ') ^ 2) /
              ((R' + h' θ') ^ 2 + deriv h' θ' ^ 2) ^ (3 / 2 : ℝ)) := by
  intro R h θ z
  have hR : 0 < R := by norm_num [R]
  have hh_smooth : ContDiff ℝ ⊤ h := (contDiff_id.pow 2).div_const 2
  have hh0 : h θ = 0 := by norm_num [h, θ]
  have hr : 0 < R + h θ := by norm_num [R, h, θ]
  have hdh : deriv h = id := by
    ext x
    have hd : HasDerivAt h (2 * x / 2) x := by
      simpa using ((hasDerivAt_id x).fun_pow 2).div_const 2
    rw [hd.deriv, id_eq]; ring
  have hdh0 : deriv h θ = 0 := by simp [hdh, θ]
  have hddh0 : deriv (deriv h) θ = 1 := by simp [hdh]
  have hpow4 : ((4 : ℝ)) ^ (3 / 2 : ℝ) = 8 := by
    rw [rpow_three_div_two_eq_mul_sqrt (by norm_num : (0 : ℝ) < 4)]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt4]; norm_num
  have hdiv : cylindricalDiv (surfaceUnitNormal fun θ' _ ↦ h θ') (R + h θ) θ z = 1 / 4 := by
    rw [cylindricalDiv_surfaceUnitNormal_freeSurface_of_contDiffAt hr
      (hh_smooth.contDiffAt.of_le le_top), hh0, hdh0, hddh0]
    simp only [R, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      mul_one]
    norm_num [hpow4]
  have hfalse_rhs :
      ((R + h θ) ^ 2 + 2 * deriv h θ ^ 2) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) -
        (deriv (deriv h) θ * (R + h θ) ^ 2) / ((R + h θ) ^ 2 + deriv h θ ^ 2) ^ (3 / 2 : ℝ) =
      0 := by
    rw [hh0, hdh0, hddh0]
    simp only [R, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      one_mul]
    norm_num [hpow4]
  refine ⟨hR, hh_smooth, hr, hdiv, hfalse_rhs, fun hall ↦ ?_⟩
  linarith [hdiv, hfalse_rhs, hall R h θ z hR hh_smooth hr]

end Papers.arxiv_2506_08016
