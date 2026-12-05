module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogEuler
public import Papers.arxiv_2510_04197.ChapmanEnskogOrders
public import Papers.arxiv_2510_04197.MaxwellianMoments
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport Coefficients, Constitutive Fluxes, and Macroscopic Streaming Identities

Formalization of Section 2.3 (`\label{sec:CE}`, `_main.tex:648-711`) transport coefficients
(`μ, ν, λ, η, ζ, κ, α`), Navier--Stokes stress tensor `τ_NS`, Fourier heat flux `q_F`, viscous
heating `q_H`, total energy flux `q_NSF`, Prandtl recovery (`_main.tex:704-710, 2359-2365`), and
the pure macroscopic Euler streaming-moment identities (`_main.tex:2133-2171, 2272-2307` in
Appendix B `_main.tex:2133-2365`) used in continuous and discrete Chapman--Enskog `ε²` derivations.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Transport coefficients, constitutive fluxes, and Prandtl recovery -/

/-- Dynamic shear viscosity `μ = {τ₁, τ₂} p` (`_main.tex:676, 690, 2192`). -/
def shearViscosity (Pr τ₁ τ₂ p : ℝ) : ℝ := tauMom Pr τ₁ τ₂ * p
theorem shearViscosity_def (Pr τ₁ τ₂ p : ℝ) :
    shearViscosity Pr τ₁ τ₂ p = tauMom Pr τ₁ τ₂ * p := shearViscosity.eq_1 Pr τ₁ τ₂ p
@[simp, grind =] theorem shearViscosity_apply (Pr τ₁ τ₂ p : ℝ) :
    shearViscosity Pr τ₁ τ₂ p = tauMom Pr τ₁ τ₂ * p := shearViscosity.eq_1 Pr τ₁ τ₂ p

/-- Kinematic shear viscosity `ν = μ / ρ = {τ₁, τ₂} R T` (`_main.tex:676, 690`). -/
def kinematicShearVisc (Pr τ₁ τ₂ R T : ℝ) : ℝ := tauMom Pr τ₁ τ₂ * (R * T)
theorem kinematicShearVisc_def (Pr τ₁ τ₂ R T : ℝ) :
    kinematicShearVisc Pr τ₁ τ₂ R T = tauMom Pr τ₁ τ₂ * (R * T) :=
  kinematicShearVisc.eq_1 Pr τ₁ τ₂ R T
@[simp, grind =] theorem kinematicShearVisc_apply (Pr τ₁ τ₂ R T : ℝ) :
    kinematicShearVisc Pr τ₁ τ₂ R T = tauMom Pr τ₁ τ₂ * (R * T) :=
  kinematicShearVisc.eq_1 Pr τ₁ τ₂ R T

theorem shearViscosity_eq_rho_mul_kinematic (Pr τ₁ τ₂ ρ R T : ℝ) :
    shearViscosity Pr τ₁ τ₂ (pressure ρ R T) = ρ * kinematicShearVisc Pr τ₁ τ₂ R T := by
  rw [shearViscosity_apply, kinematicShearVisc_apply, pressure_def]; ring

/-- Second viscosity `λ = -{τ₁, τ₂} p (R / Cᵥ)` (`_main.tex:2195`). -/
def secondViscosity (Pr τ₁ τ₂ R Cᵥ p : ℝ) : ℝ := -(tauMom Pr τ₁ τ₂ * p * (R / Cᵥ))
theorem secondViscosity_def (Pr τ₁ τ₂ R Cᵥ p : ℝ) :
    secondViscosity Pr τ₁ τ₂ R Cᵥ p = -(tauMom Pr τ₁ τ₂ * p * (R / Cᵥ)) :=
  secondViscosity.eq_1 Pr τ₁ τ₂ R Cᵥ p
@[simp, grind =] theorem secondViscosity_apply (Pr τ₁ τ₂ R Cᵥ p : ℝ) :
    secondViscosity Pr τ₁ τ₂ R Cᵥ p = -(tauMom Pr τ₁ τ₂ * p * (R / Cᵥ)) :=
  secondViscosity.eq_1 Pr τ₁ τ₂ R Cᵥ p

/-- Dynamic bulk viscosity `η = {τ₁, τ₂} p (2 / D - R / Cᵥ)` (`_main.tex:2198`). -/
def bulkViscosity (d : ℕ) (Pr τ₁ τ₂ R Cᵥ p : ℝ) : ℝ :=
  tauMom Pr τ₁ τ₂ * p * (2 / (d : ℝ) - R / Cᵥ)
theorem bulkViscosity_def (d : ℕ) (Pr τ₁ τ₂ R Cᵥ p : ℝ) :
    bulkViscosity d Pr τ₁ τ₂ R Cᵥ p = tauMom Pr τ₁ τ₂ * p * (2 / (d : ℝ) - R / Cᵥ) :=
  bulkViscosity.eq_1 d Pr τ₁ τ₂ R Cᵥ p
@[simp, grind =] theorem bulkViscosity_apply (d : ℕ) (Pr τ₁ τ₂ R Cᵥ p : ℝ) :
    bulkViscosity d Pr τ₁ τ₂ R Cᵥ p = tauMom Pr τ₁ τ₂ * p * (2 / (d : ℝ) - R / Cᵥ) :=
  bulkViscosity.eq_1 d Pr τ₁ τ₂ R Cᵥ p

/-- Kinematic bulk viscosity `ζ = η / ρ = (2 / D - R / Cᵥ) {τ₁, τ₂} R T`
(`_main.tex:680, 694`). -/
def kinematicBulkVisc (d : ℕ) (Pr τ₁ τ₂ R Cᵥ T : ℝ) : ℝ :=
  (2 / (d : ℝ) - R / Cᵥ) * (tauMom Pr τ₁ τ₂ * (R * T))
theorem kinematicBulkVisc_def (d : ℕ) (Pr τ₁ τ₂ R Cᵥ T : ℝ) :
    kinematicBulkVisc d Pr τ₁ τ₂ R Cᵥ T =
      (2 / (d : ℝ) - R / Cᵥ) * (tauMom Pr τ₁ τ₂ * (R * T)) :=
  kinematicBulkVisc.eq_1 d Pr τ₁ τ₂ R Cᵥ T
@[simp, grind =] theorem kinematicBulkVisc_apply (d : ℕ) (Pr τ₁ τ₂ R Cᵥ T : ℝ) :
    kinematicBulkVisc d Pr τ₁ τ₂ R Cᵥ T =
      (2 / (d : ℝ) - R / Cᵥ) * (tauMom Pr τ₁ τ₂ * (R * T)) :=
  kinematicBulkVisc.eq_1 d Pr τ₁ τ₂ R Cᵥ T

theorem bulkViscosity_eq_rho_mul_kinematic (d : ℕ) (Pr τ₁ τ₂ ρ R Cᵥ T : ℝ) :
    bulkViscosity d Pr τ₁ τ₂ R Cᵥ (pressure ρ R T) =
      ρ * kinematicBulkVisc d Pr τ₁ τ₂ R Cᵥ T := by
  rw [bulkViscosity_apply, kinematicBulkVisc_apply, pressure_def]; ring

theorem kinematicBulkVisc_eq_bulkViscCE (d : ℕ) (Pr τ₁ τ₂ R Cᵥ T : ℝ) :
    kinematicBulkVisc d Pr τ₁ τ₂ R Cᵥ T =
      (2 / (d : ℝ) - R / Cᵥ) * kinematicShearVisc Pr τ₁ τ₂ R T := by
  rw [kinematicBulkVisc_apply, kinematicShearVisc_apply]

/-- Thermal conductivity `κ = {τ₂, τ₁} p Cₚ` (`_main.tex:2354`). -/
def thermalConductivity (Pr τ₁ τ₂ R Cᵥ p : ℝ) : ℝ :=
  tauTh Pr τ₁ τ₂ * p * heatCapacityP R Cᵥ
theorem thermalConductivity_def (Pr τ₁ τ₂ R Cᵥ p : ℝ) :
    thermalConductivity Pr τ₁ τ₂ R Cᵥ p = tauTh Pr τ₁ τ₂ * p * heatCapacityP R Cᵥ :=
  thermalConductivity.eq_1 Pr τ₁ τ₂ R Cᵥ p
@[simp, grind =] theorem thermalConductivity_apply (Pr τ₁ τ₂ R Cᵥ p : ℝ) :
    thermalConductivity Pr τ₁ τ₂ R Cᵥ p = tauTh Pr τ₁ τ₂ * p * heatCapacityP R Cᵥ :=
  thermalConductivity.eq_1 Pr τ₁ τ₂ R Cᵥ p

/-- Thermal diffusivity `α = κ / (Cₚ ρ) = {τ₂, τ₁} R T` (`_main.tex:684, 698`). -/
def thermalDiffusivity (Pr τ₁ τ₂ R T : ℝ) : ℝ := tauTh Pr τ₁ τ₂ * (R * T)
theorem thermalDiffusivity_def (Pr τ₁ τ₂ R T : ℝ) :
    thermalDiffusivity Pr τ₁ τ₂ R T = tauTh Pr τ₁ τ₂ * (R * T) :=
  thermalDiffusivity.eq_1 Pr τ₁ τ₂ R T
@[simp, grind =] theorem thermalDiffusivity_apply (Pr τ₁ τ₂ R T : ℝ) :
    thermalDiffusivity Pr τ₁ τ₂ R T = tauTh Pr τ₁ τ₂ * (R * T) :=
  thermalDiffusivity.eq_1 Pr τ₁ τ₂ R T

theorem thermalConductivity_eq_rho_cp_mul_diffusivity (Pr τ₁ τ₂ ρ R Cᵥ T : ℝ) :
    thermalConductivity Pr τ₁ τ₂ R Cᵥ (pressure ρ R T) =
      ρ * heatCapacityP R Cᵥ * thermalDiffusivity Pr τ₁ τ₂ R T := by
  rw [thermalConductivity_apply, thermalDiffusivity_apply, pressure_def]; ring

/-- Navier--Stokes viscous stress tensor
`τ_NS = -μ (∇u + ∇u† - (R / Cᵥ)(∇·u) I)` (`_main.tex:650-655, 2181-2189`). -/
def nsStressTensor {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) : ℝ :=
  -(shearViscosity Pr τ₁ τ₂ (p (t₁, t₂, x)) *
    (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
      (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)))

theorem nsStressTensor_def {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x = fun α β ↦
      -(shearViscosity Pr τ₁ τ₂ (p (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0))) :=
  funext fun α ↦ funext fun β ↦ nsStressTensor.eq_1 Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β

@[simp, grind =] theorem nsStressTensor_apply {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β =
      -(shearViscosity Pr τ₁ τ₂ (p (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0))) :=
  nsStressTensor.eq_1 Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β

theorem nsStressTensor_symm {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β =
      nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x β α := by
  simp only [nsStressTensor_apply, eq_comm (a := α) (b := β)]; ring

theorem nsStressTensor_eq_traceless_add_bulk {d : ℕ} (hd : 0 < d) (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β =
      -shearViscosity Pr τ₁ τ₂ (p (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (2 / (d : ℝ)) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)) -
      bulkViscosity d Pr τ₁ τ₂ R Cᵥ (p (t₁, t₂, x)) *
        divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [nsStressTensor_apply, shearViscosity_apply, bulkViscosity_apply]; ring

theorem nsStressTensor_eq_secondViscosity {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β =
      -shearViscosity Pr τ₁ τ₂ (p (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x) -
      secondViscosity Pr τ₁ τ₂ R Cᵥ (p (t₁, t₂, x)) *
        divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0) := by
  rw [nsStressTensor_apply, shearViscosity_apply, secondViscosity_apply]; ring

/-- Fourier heat flux vector `q_F = -κ ∇T` (`_main.tex:659, 2349`). -/
def fourierHeatFlux {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) : ℝ :=
  -thermalConductivity Pr τ₁ τ₂ R Cᵥ (p (t₁, t₂, x)) * dxCoord β T t₁ t₂ x

theorem fourierHeatFlux_def {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ x = fun β ↦
      -thermalConductivity Pr τ₁ τ₂ R Cᵥ (p (t₁, t₂, x)) * dxCoord β T t₁ t₂ x :=
  funext fun β ↦ fourierHeatFlux.eq_1 Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ x β

@[simp, grind =] theorem fourierHeatFlux_apply {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) :
    fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ x β =
      -thermalConductivity Pr τ₁ τ₂ R Cᵥ (p (t₁, t₂, x)) * dxCoord β T t₁ t₂ x :=
  fourierHeatFlux.eq_1 Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ x β

theorem fourierHeatFlux_eq_grad {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) :
    fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ x β =
      -(thermalConductivity Pr τ₁ τ₂ R Cᵥ (p (t₁, t₂, x)) • gradScalar T t₁ t₂ x) β := by
  rw [fourierHeatFlux_apply, PiLp.smul_apply, smul_eq_mul, gradScalar_apply]; ring

/-- Viscous heating vector `(q_H)_β = ∑ α, u_α (τ_NS)_{αβ}` (`_main.tex:665-670, 2344`). -/
def viscousHeatingVec {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) : ℝ :=
  ∑ α : Fin d, u (t₁, t₂, x) α * nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β

theorem viscousHeatingVec_def {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x = fun β ↦
      ∑ α : Fin d, u (t₁, t₂, x) α * nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β :=
  funext fun β ↦ viscousHeatingVec.eq_1 Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x β

@[simp, grind =] theorem viscousHeatingVec_apply {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) :
    viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x β =
      ∑ α : Fin d, u (t₁, t₂, x) α * nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β :=
  viscousHeatingVec.eq_1 Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x β

/-- Componentwise expansion of `q_H = -μ [u·∇u + u·∇u† - (R / Cᵥ) u (∇·u)]`
(`_main.tex:665-670, 2323-2325`). -/
theorem viscousHeatingVec_expanded {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) :
    viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x β =
      -shearViscosity Pr τ₁ τ₂ (p (t₁, t₂, x)) *
        (∑ α : Fin d, u (t₁, t₂, x) α *
          (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x) -
          (R / Cᵥ) * u (t₁, t₂, x) β * divVec (fun z γ ↦ u z γ) t₁ t₂ x) := by
  rw [viscousHeatingVec_apply]
  have hs : ∀ α : Fin d, u (t₁, t₂, x) α * nsStressTensor Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x α β =
      -shearViscosity Pr τ₁ τ₂ (p (t₁, t₂, x)) *
        (u (t₁, t₂, x) α *
          (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x)) -
      -shearViscosity Pr τ₁ τ₂ (p (t₁, t₂, x)) * ((R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x) *
        (u (t₁, t₂, x) α * (if α = β then 1 else 0)) := fun α ↦ by
    rw [nsStressTensor_apply]; ring
  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiag : ∑ α : Fin d, u (t₁, t₂, x) α * (if α = β then (1 : ℝ) else 0) =
      u (t₁, t₂, x) β := by
    rw [Finset.sum_eq_single β (fun α _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ β) h)]; simp
  rw [hdiag]; ring

/-- Total NSF energy flux `q_NSF = q_F + q_H` (`_main.tex:641-642, 2338-2339`). -/
def nsfEnergyFlux {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) : ℝ :=
  fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ x β +
    viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x β

theorem nsfEnergyFlux_def {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ p T u t₁ t₂ x = fun β ↦
      fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ x β +
        viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x β :=
  funext fun β ↦ nsfEnergyFlux.eq_1 Pr τ₁ τ₂ R Cᵥ p T u t₁ t₂ x β

@[simp, grind =] theorem nsfEnergyFlux_apply {d : ℕ} (Pr τ₁ τ₂ R Cᵥ : ℝ)
    (p T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) :
    nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ p T u t₁ t₂ x β =
      fourierHeatFlux Pr τ₁ τ₂ R Cᵥ p T t₁ t₂ x β +
        viscousHeatingVec Pr τ₁ τ₂ R Cᵥ p u t₁ t₂ x β :=
  nsfEnergyFlux.eq_1 Pr τ₁ τ₂ R Cᵥ p T u t₁ t₂ x β

/-- Prandtl number recovery `Pr = ν / α = Cₚ μ / κ = {τ₁, τ₂} / {τ₂, τ₁}`
(`_main.tex:704-710, 2359-2365`). -/
theorem prandtl_recovery (Pr τ₁ τ₂ R Cᵥ p T : ℝ) (hCp : heatCapacityP R Cᵥ ≠ 0)
    (hp : p ≠ 0) (hRT : R * T ≠ 0) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) :
    kinematicShearVisc Pr τ₁ τ₂ R T / thermalDiffusivity Pr τ₁ τ₂ R T =
      prandtlFromTimes Pr τ₁ τ₂ ∧
    heatCapacityP R Cᵥ * shearViscosity Pr τ₁ τ₂ p /
      thermalConductivity Pr τ₁ τ₂ R Cᵥ p = prandtlFromTimes Pr τ₁ τ₂ := by
  have hmom : tauMom Pr τ₁ τ₂ ≠ 0 := by rw [tauMom_def]; split_ifs <;> assumption
  have hth : tauTh Pr τ₁ τ₂ ≠ 0 := by rw [tauTh_def]; split_ifs <;> assumption
  rw [kinematicShearVisc_apply, thermalDiffusivity_apply, shearViscosity_apply,
    thermalConductivity_apply, prandtlFromTimes_def]
  constructor
  · exact mul_div_mul_right _ _ hRT
  · rw [show heatCapacityP R Cᵥ * (tauMom Pr τ₁ τ₂ * p) =
        tauMom Pr τ₁ τ₂ * (heatCapacityP R Cᵥ * p) by ring,
      show tauTh Pr τ₁ τ₂ * p * heatCapacityP R Cᵥ =
        tauTh Pr τ₁ τ₂ * (heatCapacityP R Cᵥ * p) by ring]
    exact mul_div_mul_right _ _ (mul_ne_zero hCp hp)

/-- BGK limit `Pr = 1` when `τ₁ = τ₂` (`_main.tex:2365`). -/
theorem prandtl_recovery_bgk (Pr τ R Cᵥ p T : ℝ) (hCp : heatCapacityP R Cᵥ ≠ 0)
    (hp : p ≠ 0) (hRT : R * T ≠ 0) (hτ : τ ≠ 0) :
    kinematicShearVisc Pr τ τ R T / thermalDiffusivity Pr τ τ R T = 1 ∧
    heatCapacityP R Cᵥ * shearViscosity Pr τ τ p /
      thermalConductivity Pr τ τ R Cᵥ p = 1 := by
  have h := prandtl_recovery Pr τ τ R Cᵥ p T hCp hp hRT hτ hτ
  have h1 : prandtlFromTimes Pr τ τ = 1 := by
    rw [prandtlFromTimes_def, tauMom_def, tauTh_def]; split_ifs <;> exact div_self hτ
  simpa [h1] using h

/-! ### 2. Pure macroscopic streaming identities -/

/-- Macroscopic streaming-moment identity for the order-`ε¹` pressure tensor
(`_main.tex:2133-2171`), shared by continuous CE and discrete quadrature closures. -/
theorem ce_order1_pressure_tensor_streaming_rhs {d : ℕ} {R Cᵥ : ℝ} (hCᵥ : Cᵥ ≠ 0)
    {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (α β : Fin d) :
    dt1 (fun z ↦ ρ z * u z α * u z β + pressure (ρ z) R (T z) * (if α = β then 1 else 0))
        t₁ t₂ x +
      ∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z α * u z β * u z γ +
        pressure (ρ z) R (T z) * cyc3 (u z) α β γ) t₁ t₂ x =
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)) := by
  let δ : ℝ := if α = β then 1 else 0
  have hruα_t : DifferentiableAt ℝ (fun s ↦ ρ (s, t₂, x) * u (s, t₂, x) α) t₁ :=
    hc1.diff_t1_rho.mul (hc1.diff_t1_uCoord α)
  have hruu_t : DifferentiableAt ℝ (fun s ↦ ρ (s, t₂, x) * u (s, t₂, x) α * u (s, t₂, x) β) t₁ :=
    hruα_t.mul (hc1.diff_t1_uCoord β)
  have hp_t : DifferentiableAt ℝ (fun s ↦ pressure (ρ (s, t₂, x)) R (T (s, t₂, x)) * δ) t₁ :=
    (hc1.diff_t1_pressure R).mul_const δ
  have hdt_lhs : dt1 (fun z ↦ ρ z * u z α * u z β + pressure (ρ z) R (T z) * δ) t₁ t₂ x =
      dt1 (fun z ↦ ρ z * u z α) t₁ t₂ x * u (t₁, t₂, x) β +
      dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x * u (t₁, t₂, x) α -
      dt1 ρ t₁ t₂ x * u (t₁, t₂, x) α * u (t₁, t₂, x) β +
      dt1 (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x * δ := by
    rw [dt1_add hruu_t hp_t, dt1_congr (G := fun z ↦ (ρ z * u z α) * u z β) fun s ↦ rfl,
      dt1_mul hruα_t (hc1.diff_t1_uCoord β), dt1_mul hc1.diff_t1_rho (hc1.diff_t1_uCoord α),
      dt1_mul hc1.diff_t1_rho (hc1.diff_t1_uCoord β),
      dt1_congr (F := fun z ↦ pressure (ρ z) R (T z) * δ)
        (G := fun z ↦ δ * pressure (ρ z) R (T z)) fun s ↦ mul_comm _ δ,
      dt1_const_mul δ (hc1.diff_t1_pressure R)]; ring
  have hdx_sum : ∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z α * u z β * u z γ +
        pressure (ρ z) R (T z) * cyc3 (u z) α β γ) t₁ t₂ x =
      ∑ γ : Fin d, (dxCoord γ (fun z ↦ ρ z * u z α * u z γ) t₁ t₂ x * u (t₁, t₂, x) β +
        dxCoord γ (fun z ↦ ρ z * u z β * u z γ) t₁ t₂ x * u (t₁, t₂, x) α -
        dxCoord γ (fun z ↦ ρ z * u z γ) t₁ t₂ x * u (t₁, t₂, x) α * u (t₁, t₂, x) β) +
      dxCoord β (fun z ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x +
      dxCoord α (fun z ↦ pressure (ρ z) R (T z) * u z β) t₁ t₂ x +
      divVec (fun z γ ↦ pressure (ρ z) R (T z) * u z γ) t₁ t₂ x * δ := by
    have hsplit : ∀ γ : Fin d,
        dxCoord γ (fun z ↦ ρ z * u z α * u z β * u z γ +
          pressure (ρ z) R (T z) * cyc3 (u z) α β γ) t₁ t₂ x =
        (dxCoord γ (fun z ↦ ρ z * u z α * u z γ) t₁ t₂ x * u (t₁, t₂, x) β +
          dxCoord γ (fun z ↦ ρ z * u z β * u z γ) t₁ t₂ x * u (t₁, t₂, x) α -
          dxCoord γ (fun z ↦ ρ z * u z γ) t₁ t₂ x * u (t₁, t₂, x) α * u (t₁, t₂, x) β) +
        ((if β = γ then (1 : ℝ) else 0) *
            dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x +
          (if γ = α then (1 : ℝ) else 0) *
            dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z β) t₁ t₂ x +
          δ * dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z γ) t₁ t₂ x) := fun γ ↦ by
      have hruγ := hc1.diff_x_rho.mul (hc1.diff_x_uCoord γ)
      have hruα := hc1.diff_x_rho.mul (hc1.diff_x_uCoord α)
      have h1 : DifferentiableAt ℝ (fun y ↦ ρ (t₁, t₂, y) * u (t₁, t₂, y) α *
          u (t₁, t₂, y) β * u (t₁, t₂, y) γ) x :=
        (hruα.mul (hc1.diff_x_uCoord β)).mul (hc1.diff_x_uCoord γ)
      have hpuα := (hc1.diff_x_pressure R).mul (hc1.diff_x_uCoord α)
      have hpuβ := (hc1.diff_x_pressure R).mul (hc1.diff_x_uCoord β)
      have hpuγ := (hc1.diff_x_pressure R).mul (hc1.diff_x_uCoord γ)
      have hcyc : DifferentiableAt ℝ (fun y ↦ pressure (ρ (t₁, t₂, y)) R (T (t₁, t₂, y)) *
          cyc3 (u (t₁, t₂, y)) α β γ) x := by
        rw [show (fun y ↦ pressure (ρ (t₁, t₂, y)) R (T (t₁, t₂, y)) *
            cyc3 (u (t₁, t₂, y)) α β γ) = fun y ↦
            (if β = γ then 1 else 0) *
              (pressure (ρ (t₁, t₂, y)) R (T (t₁, t₂, y)) * u (t₁, t₂, y) α) +
            (if γ = α then 1 else 0) *
              (pressure (ρ (t₁, t₂, y)) R (T (t₁, t₂, y)) * u (t₁, t₂, y) β) +
            δ * (pressure (ρ (t₁, t₂, y)) R (T (t₁, t₂, y)) * u (t₁, t₂, y) γ) from
              funext fun y ↦ by rw [cyc3_apply]; dsimp [δ]; ring]
        exact ((hpuα.const_mul _).add (hpuβ.const_mul _)).add (hpuγ.const_mul _)
      have hd_all : dxCoord γ (fun z ↦ ρ z * u z α * u z β * u z γ) t₁ t₂ x =
          (ρ (t₁, t₂, x) * u (t₁, t₂, x) γ) * (u (t₁, t₂, x) α *
            dxCoord γ (fun z ↦ u z β) t₁ t₂ x + u (t₁, t₂, x) β *
            dxCoord γ (fun z ↦ u z α) t₁ t₂ x) +
          u (t₁, t₂, x) α * u (t₁, t₂, x) β * dxCoord γ (fun z ↦ ρ z * u z γ) t₁ t₂ x := by
        calc dxCoord γ (fun z ↦ ρ z * u z α * u z β * u z γ) t₁ t₂ x
            = dxCoord γ (fun z ↦ (ρ z * u z γ) * (u z α * u z β)) t₁ t₂ x :=
              dxCoord_congr γ fun y ↦ by ring
          _ = (ρ (t₁, t₂, x) * u (t₁, t₂, x) γ) *
                dxCoord γ (fun z ↦ u z α * u z β) t₁ t₂ x +
              (u (t₁, t₂, x) α * u (t₁, t₂, x) β) *
                dxCoord γ (fun z ↦ ρ z * u z γ) t₁ t₂ x := by
              rw [dxCoord_mul γ hruγ ((hc1.diff_x_uCoord α).mul (hc1.diff_x_uCoord β))]; ring
          _ = _ := by
              rw [dxCoord_mul γ (hc1.diff_x_uCoord α) (hc1.diff_x_uCoord β)]; ring
      have hd_a : dxCoord γ (fun z ↦ ρ z * u z α * u z γ) t₁ t₂ x =
          (ρ (t₁, t₂, x) * u (t₁, t₂, x) γ) * dxCoord γ (fun z ↦ u z α) t₁ t₂ x +
          u (t₁, t₂, x) α * dxCoord γ (fun z ↦ ρ z * u z γ) t₁ t₂ x := by
        rw [dxCoord_congr γ (F := fun z ↦ ρ z * u z α * u z γ)
            (G := fun z ↦ (ρ z * u z γ) * u z α) fun y ↦ by ring,
          dxCoord_mul γ hruγ (hc1.diff_x_uCoord α)]; ring
      have hd_b : dxCoord γ (fun z ↦ ρ z * u z β * u z γ) t₁ t₂ x =
          (ρ (t₁, t₂, x) * u (t₁, t₂, x) γ) * dxCoord γ (fun z ↦ u z β) t₁ t₂ x +
          u (t₁, t₂, x) β * dxCoord γ (fun z ↦ ρ z * u z γ) t₁ t₂ x := by
        rw [dxCoord_congr γ (F := fun z ↦ ρ z * u z β * u z γ)
            (G := fun z ↦ (ρ z * u z γ) * u z β) fun y ↦ by ring,
          dxCoord_mul γ hruγ (hc1.diff_x_uCoord β)]; ring
      have hd_cyc : dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * cyc3 (u z) α β γ) t₁ t₂ x =
          (if β = γ then (1 : ℝ) else 0) *
            dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x +
          (if γ = α then (1 : ℝ) else 0) *
            dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z β) t₁ t₂ x +
          δ * dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z γ) t₁ t₂ x := by
        rw [dxCoord_congr γ
            (F := fun z ↦ pressure (ρ z) R (T z) * cyc3 (u z) α β γ)
            (G := fun z ↦
              ((if β = γ then 1 else 0) * (pressure (ρ z) R (T z) * u z α) +
              (if γ = α then 1 else 0) * (pressure (ρ z) R (T z) * u z β)) +
              δ * (pressure (ρ z) R (T z) * u z γ)) fun y ↦ by
                rw [cyc3_apply]; dsimp [δ]; ring,
          dxCoord_add γ ((hpuα.const_mul _).add (hpuβ.const_mul _)) (hpuγ.const_mul _),
          dxCoord_add γ (hpuα.const_mul _) (hpuβ.const_mul _),
          dxCoord_const_mul γ _ hpuα, dxCoord_const_mul γ _ hpuβ, dxCoord_const_mul γ _ hpuγ]
      rw [dxCoord_add γ h1 hcyc, hd_all, hd_a, hd_b, hd_cyc]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have s1 : ∑ γ : Fin d, (if β = γ then (1 : ℝ) else 0) *
        dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x =
        dxCoord β (fun z ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x := by
      rw [Finset.sum_eq_single β (fun γ _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd (Finset.mem_univ β) h)]; simp
    have s2 : ∑ γ : Fin d, (if γ = α then (1 : ℝ) else 0) *
        dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z β) t₁ t₂ x =
        dxCoord α (fun z ↦ pressure (ρ z) R (T z) * u z β) t₁ t₂ x := by
      rw [Finset.sum_eq_single α (fun γ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ α) h)]; simp
    have s3 : ∑ γ : Fin d, δ * dxCoord γ (fun z ↦ pressure (ρ z) R (T z) * u z γ) t₁ t₂ x =
        divVec (fun z γ ↦ pressure (ρ z) R (T z) * u z γ) t₁ t₂ x * δ := by
      rw [divVec_apply, ← Finset.mul_sum]; ring
    rw [s1, s2, s3]; ring
  have hmα := heul.momentum_expanded hc1 α
  have hmβ := heul.momentum_expanded hc1 β
  have hc := heul.continuity
  have hp := euler_pressure_transport hCᵥ hc1 heul
  rw [divVec_apply] at hc
  rw [divTensor_apply] at hmα hmβ
  have hmom_α : dt1 (fun z ↦ ρ z * u z α) t₁ t₂ x +
      ∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z α * u z γ) t₁ t₂ x +
      dxCoord α (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x = 0 := by
    have : ∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z α * u z γ) t₁ t₂ x =
        ∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z γ * u z α) t₁ t₂ x :=
      Finset.sum_congr rfl fun γ _ ↦ dxCoord_congr γ fun y ↦ by ring
    linarith
  have hmom_β : dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x +
      ∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z β * u z γ) t₁ t₂ x +
      dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x = 0 := by
    have : ∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z β * u z γ) t₁ t₂ x =
        ∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z γ * u z β) t₁ t₂ x :=
      Finset.sum_congr rfl fun γ _ ↦ dxCoord_congr γ fun y ↦ by ring
    linarith
  have hpuα : dxCoord β (fun z ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x =
      u (t₁, t₂, x) α * dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x +
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * dxCoord β (fun z ↦ u z α) t₁ t₂ x :=
    dxCoord_mul β (hc1.diff_x_pressure R) (hc1.diff_x_uCoord α)
  have hpuβ : dxCoord α (fun z ↦ pressure (ρ z) R (T z) * u z β) t₁ t₂ x =
      u (t₁, t₂, x) β * dxCoord α (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x +
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * dxCoord α (fun z ↦ u z β) t₁ t₂ x :=
    dxCoord_mul α (hc1.diff_x_pressure R) (hc1.diff_x_uCoord β)
  have hcomb : (∑ γ : Fin d, (dxCoord γ (fun z ↦ ρ z * u z α * u z γ) t₁ t₂ x * u (t₁, t₂, x) β +
        dxCoord γ (fun z ↦ ρ z * u z β * u z γ) t₁ t₂ x * u (t₁, t₂, x) α -
        dxCoord γ (fun z ↦ ρ z * u z γ) t₁ t₂ x * u (t₁, t₂, x) α * u (t₁, t₂, x) β)) =
      (∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z α * u z γ) t₁ t₂ x) * u (t₁, t₂, x) β +
      (∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z β * u z γ) t₁ t₂ x) * u (t₁, t₂, x) α -
      (∑ γ : Fin d, dxCoord γ (fun z ↦ ρ z * u z γ) t₁ t₂ x) *
        u (t₁, t₂, x) α * u (t₁, t₂, x) β := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hdt_lhs, hdx_sum, hcomb, hpuα, hpuβ]
  have hp0 : dt1 (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x +
      divVec (fun z γ ↦ pressure (ρ z) R (T z) * u z γ) t₁ t₂ x =
      -((R / Cᵥ) * pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
        divVec (fun z γ ↦ u z γ) t₁ t₂ x) := by linarith
  have hp_eq := congr_arg (· * δ) hp0
  have hα_mul := congr_arg (· * u (t₁, t₂, x) β) hmom_α
  have hβ_mul := congr_arg (· * u (t₁, t₂, x) α) hmom_β
  have hc_mul := congr_arg (· * u (t₁, t₂, x) α * u (t₁, t₂, x) β) hc
  dsimp only [δ] at hp_eq ⊢
  linarith

/-- Macroscopic streaming-moment identity for the order-`ε¹` energy flux
(`_main.tex:2272-2307`), shared by continuous CE and discrete quadrature closures. -/
theorem ce_order1_energyFlux_streaming_rhs {d : ℕ} {R Cᵥ : ℝ} (hCᵥ : Cᵥ ≠ 0)
    {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (β : Fin d) :
    dt1 (fun z ↦ u z β * (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z))) t₁ t₂ x +
      ∑ α : Fin d, dxCoord α (fun z ↦ ρ z * R * T z * u z α * u z β +
        (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
          (u z α * u z β + R * T z * (if α = β then 1 else 0))) t₁ t₂ x =
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x +
      ∑ α : Fin d, u (t₁, t₂, x) α * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0))) := by
  have hdt_lhs :
      dt1 (fun z ↦ u z β * (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z))) t₁ t₂ x =
      dt1 (fun z ↦ pressure (ρ z) R (T z) * u z β) t₁ t₂ x +
      dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z) * u z β) t₁ t₂ x := by
    rw [dt1_congr (G := fun z ↦ pressure (ρ z) R (T z) * u z β +
          totalEnergy (ρ z) Cᵥ (T z) (u z) * u z β) fun s ↦ by ring]
    exact dt1_add ((hc1.diff_t1_pressure R).mul (hc1.diff_t1_uCoord β))
      ((hc1.diff_t1_totalEnergy Cᵥ).mul (hc1.diff_t1_uCoord β))
  let hspec : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ heatCapacityP R Cᵥ * T z + (1 / 2 : ℝ) * ∑ γ : Fin d, u z γ ^ 2
  have hh_diff : DifferentiableAt ℝ (fun y ↦ hspec (t₁, t₂, y)) x :=
    ((hc1.diff_x_T.const_mul _)).add
      ((DifferentiableAt.fun_sum fun γ _ ↦ (hc1.diff_x_uCoord γ).pow 2).const_mul _)
  have hprod_id : ∀ z, (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
      (R * T z) = pressure (ρ z) R (T z) * hspec z := fun z ↦ by
    dsimp only [hspec]
    rw [totalEnergy_def, pressure_def, heatCapacityP_def, EuclideanSpace.real_norm_sq_eq]; ring
  have hdx_sum : ∑ α : Fin d, dxCoord α (fun z ↦ ρ z * R * T z * u z α * u z β +
        (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
          (u z α * u z β + R * T z * (if α = β then 1 else 0))) t₁ t₂ x =
      divTensor (fun z α γ ↦ pressure (ρ z) R (T z) * u z α * u z γ) t₁ t₂ x β +
      divTensor (fun z α γ ↦
        (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α * u z γ) t₁ t₂ x β +
      dxCoord β (fun z ↦ pressure (ρ z) R (T z) * hspec z) t₁ t₂ x := by
    have hpt : ∀ α : Fin d, dxCoord α (fun z ↦ ρ z * R * T z * u z α * u z β +
          (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
            (u z α * u z β + R * T z * (if α = β then 1 else 0))) t₁ t₂ x =
        dxCoord α (fun z ↦ pressure (ρ z) R (T z) * u z α * u z β) t₁ t₂ x +
        dxCoord α (fun z ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
          u z α * u z β) t₁ t₂ x +
        (if α = β then 1 else 0) * dxCoord α (fun z ↦ pressure (ρ z) R (T z) * hspec z) t₁ t₂ x :=
      fun α ↦ by
        have hA := ((hc1.diff_x_pressure R).mul (hc1.diff_x_uCoord α)).mul (hc1.diff_x_uCoord β)
        have hB := (((hc1.diff_x_totalEnergy Cᵥ).add (hc1.diff_x_pressure R)).mul
          (hc1.diff_x_uCoord α)).mul (hc1.diff_x_uCoord β)
        have hC := ((hc1.diff_x_pressure R).mul hh_diff).const_mul (if α = β then (1 : ℝ) else 0)
        rw [dxCoord_congr α (G := fun z ↦ (pressure (ρ z) R (T z) * u z α * u z β +
            (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α * u z β) +
            (if α = β then (1 : ℝ) else 0) * (pressure (ρ z) R (T z) * hspec z)) fun y ↦ by
              rw [← hprod_id, pressure_def]; ring,
          dxCoord_add α (hA.add hB) hC, dxCoord_add α hA hB, dxCoord_const_mul α _
            ((hc1.diff_x_pressure R).mul hh_diff)]
    simp_rw [hpt, Finset.sum_add_distrib, divTensor_apply]
    congr 1; rw [Finset.sum_eq_single β (fun α _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ β) h)]; simp
  have hdx_ph : dxCoord β (fun z ↦ pressure (ρ z) R (T z) * hspec z) t₁ t₂ x =
      hspec (t₁, t₂, x) * dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x +
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * (heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x +
        ∑ α : Fin d, u (t₁, t₂, x) α * dxCoord β (fun z ↦ u z α) t₁ t₂ x) := by
    rw [dxCoord_mul β (hc1.diff_x_pressure R) hh_diff]
    have hdh : dxCoord β hspec t₁ t₂ x = heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x +
        ∑ α : Fin d, u (t₁, t₂, x) α * dxCoord β (fun z ↦ u z α) t₁ t₂ x := by
      dsimp only [hspec]
      rw [dxCoord_add β (hc1.diff_x_T.const_mul _)
          ((DifferentiableAt.fun_sum fun γ _ ↦ (hc1.diff_x_uCoord γ).pow 2).const_mul _),
        dxCoord_const_mul β _ hc1.diff_x_T,
        dxCoord_const_mul β (1 / 2 : ℝ)
          (DifferentiableAt.fun_sum fun γ _ ↦ (hc1.diff_x_uCoord γ).pow 2),
        dxCoord_sum β Finset.univ fun γ _ ↦ (hc1.diff_x_uCoord γ).pow 2]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [dxCoord_congr β (G := fun z ↦ u z α * u z α) fun y ↦ sq (u (t₁, t₂, y) α),
        dxCoord_mul β (hc1.diff_x_uCoord α) (hc1.diff_x_uCoord α)]; ring
    rw [hdh]
  have hne : ρ (t₁, t₂, x) ≠ 0 := hc1.ne_rho
  have hh_div : hspec (t₁, t₂, x) =
      (totalEnergy (ρ (t₁, t₂, x)) Cᵥ (T (t₁, t₂, x)) (u (t₁, t₂, x)) +
        pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x))) / ρ (t₁, t₂, x) := by
    dsimp only [hspec]
    rw [totalEnergy_def, pressure_def, heatCapacityP_def, EuclideanSpace.real_norm_sq_eq]
    field_simp [hne]; ring
  have hpu := euler_pu_transport hCᵥ hc1 heul β
  have hEu := euler_Eu_transport hc1 heul β
  have hsum_u : ∑ α : Fin d, u (t₁, t₂, x) α * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0))) =
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * advectVec (u (t₁, t₂, x)) u t₁ t₂ x β +
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
        (∑ α : Fin d, u (t₁, t₂, x) α * dxCoord β (fun z ↦ u z α) t₁ t₂ x) -
      (R / Cᵥ) * pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * u (t₁, t₂, x) β *
        divVec (fun z γ ↦ u z γ) t₁ t₂ x := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [advectVec_apply]
    have hdiag : ∑ α : Fin d, u (t₁, t₂, x) α * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
          (R / Cᵥ * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then (1 : ℝ) else 0))) =
        R / Cᵥ * pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * u (t₁, t₂, x) β *
          divVec (fun z γ ↦ u z γ) t₁ t₂ x := by
      rw [Finset.sum_eq_single β (fun α _ hne' ↦ by simp [hne'])
        (fun h ↦ absurd (Finset.mem_univ β) h)]; simp; ring
    rw [hdiag, Finset.mul_sum, Finset.mul_sum]
    have hs1 : (∑ α : Fin d, pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
          (u (t₁, t₂, x) α * dxCoord α (fun z ↦ u z β) t₁ t₂ x)) =
        ∑ α : Fin d, u (t₁, t₂, x) α * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
          dxCoord α (fun z ↦ u z β) t₁ t₂ x) := Finset.sum_congr rfl fun α _ ↦ by ring
    have hs2 : (∑ α : Fin d, pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
          (u (t₁, t₂, x) α * dxCoord β (fun z ↦ u z α) t₁ t₂ x)) =
        ∑ α : Fin d, u (t₁, t₂, x) α * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
          dxCoord β (fun z ↦ u z α) t₁ t₂ x) := Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hs1, hs2]
  rw [hdt_lhs, hdx_sum, hdx_ph, hh_div, hsum_u, add_div]
  linarith

end Papers.arxiv_2510_04197
