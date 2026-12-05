module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou,
   Onur Bilgen, "An adaptive switch strategy for acquisition functions in Bayesian optimization
   of wind farm layout", arXiv:2502.10778 (v1), https://arxiv.org/abs/2502.10778v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wind Farm Layout Optimization, Gaussian Wake, RANS $k$-$\epsilon$, and Actuator Disk Aerodynamics

This module formalizes under standard Lean axioms the wind farm layout optimization (WFLO)
problem formulation, three-dimensional Gaussian wake aerodynamics, three-dimensional
incompressible Reynolds-averaged Navier--Stokes (RANS) and standard Launder--Spalding
$k$-$\epsilon$ turbulence transport equations, Goldstein annular actuator-disk force
distributions, and one-dimensional actuator-disk momentum theory from Section 3 of Wang, Tu,
Zhang, Zhou, and Bilgen, `arXiv:2502.10778v1`.

## Main declarations

- **WFLO and annual energy production**: `hoursPerYear`, `TurbineLayout`, `IsFeasibleLayout`,
  `annualEnergyProduction`, `siteAnnualEnergyProduction`, `annualEnergyProduction_site_eq`,
  `annualEnergyProduction_nonneg`, `annualEnergyProduction_windState_sum`,
  `annualEnergyProduction_le_freestream`.
- **Gaussian wake and mechanical power**: `initialWakeWidth`, `wakeWidthZ`, `wakeWidthY`,
  `wakeCenterDeficit`, `gaussianWakeVelPaper`, `gaussianWakeVel`, `gaussianWakeVel_eq_paper_at_hub`,
  `wakeCenterDeficit_antitoneOn`, `tendsto_wakeCenterDeficit_atTop`,
  `gaussianWakeVelPaper_centerline_const_z`, `not_tendsto_gaussianWakeVelPaper_centerline_z`,
  `turbineMechanicalPower`, `turbineMechanicalPower_gaussianWakeVel_le`.
- **RANS and $k$-$\epsilon$ turbulence**: `spatialPartial`, `spatialDiv`, `IsIncompressible`,
  `IsRANSSolutionOn`, `IsRANSSolution`, `KEpsilonConstants`, `launderSpaldingConstants`,
  `turbulenceProduction`, `eddyViscosityPaper`, `eddyViscosity`, `IsKEpsilonSolutionOn`,
  `IsKEpsilonSolution`, `eddyViscosityPaper_neg`, `eddyViscosityPaper_antidiffusive_at_max`,
  `isRANSSolution_and_isKEpsilonSolution_homogeneousDecay`.
- **Goldstein actuator-disk forces and 1D momentum theory**: `admNormalizedRadius`,
  `goldsteinThrustScale`, `goldsteinAxialForce`, `goldsteinTorqueScalePaper`,
  `goldsteinTorqueScale`, `goldsteinTangentialForcePaper`, `goldsteinTangentialForce`,
  `annularDiskThrust`, `annularDiskTorque`, `annularDiskThrust_goldsteinAxialForce`,
  `annularDiskTorque_goldsteinTangentialForcePaper`,
  `annularDiskTorque_goldsteinTangentialForcePaper_ne`,
  `annularDiskTorque_goldsteinTangentialForce`, `admDiskVelocity`, `admThrustCoeffFromForce`,
  `admThrustCoeff`, `admAxialInduction`, `admThrustCoeff_eq_iff`,
  `admAxialInduction_admThrustCoeff_three_quarters`, `admPredictedPower`.

## Source correspondence

- `\label{sec:WFLO}`, `\label{sec:problem}` (`main.tex` lines 441--456): layout space, boundary
  feasibility `(x_i, y_i) \in D`, and `hoursPerYear = 8766` weighted AEP sum.
- `\label{sec:gch}` (`main.tex` lines 457--485): 3D Gaussian wake velocity deficit, linear wake
  widths, initial rotor wake width, and cubic mechanical power law.
- `\label{sec:cfd}`, `\label{equ:pkmu}`
  (`main.tex` lines 488--517): 3D incompressible RANS equations, standard $k$-$\epsilon$ transport
  equations, shear production, eddy viscosity, and Launder--Spalding closure constants.
- `\label{equ:distribution}`,
  `\label{equ:power}` (`main.tex` lines 519--557): Goldstein annular thrust and tangential forces,
  1D actuator-disk axial induction relations, and discrete cell power sum.

## Formalization Notes

1. **Gaussian wake vertical exponent (`\label{sec:gch}`, `main.tex` line 464)**: The printed
   vertical factor `\exp(-(z - z_h)^2 / (2 \sigma_z^2))` sits inside the lateral exponent
   denominator instead of multiplying `C \exp(-(y - y_0)^2 / (2 \sigma_y^2))`. Along `y = y_0`,
   `gaussianWakeVelPaper` equals `U_\infty (1 - C)` for all `z` and fails to converge to `U_\infty`
   as `z \to +\infty` (`gaussianWakeVelPaper_centerline_const_z`,
   `not_tendsto_gaussianWakeVelPaper_centerline_z`), while matching `gaussianWakeVel` at `z = z_h`.
2. **Eddy viscosity sign (`\label{equ:pkmu}`b, `main.tex` line 514)**: Printed
   `\mu_t = -\rho C_\mu k^2 / \epsilon` is strictly negative for positive fields
   (`eddyViscosityPaper_neg`) and produces anti-diffusive positive flux divergence at a strict TKE
   maximum (`eddyViscosityPaper_antidiffusive_at_max`), whereas positive `eddyViscosity` yields
   dissipation and admits unsteady decaying RANS + $k$-$\epsilon$ solutions.
3. **Goldstein torque scale weights (`\label{equ:distributionpara}`c, `main.tex` line 533)**:
   Printed `A_\theta` writes `(3 R_P + 4 R_H)` in place of `(3 R_H + 4 R_P)`, integrating to
   `Q (3 R_H + 4 R_P) / (3 R_P + 4 R_H) \ne Q` (`annularDiskTorque_goldsteinTangentialForcePaper`,
   `annularDiskTorque_goldsteinTangentialForcePaper_ne`); repaired `goldsteinTorqueScale`
   integrates to `Q` (`annularDiskTorque_goldsteinTangentialForce`).
-/

public section

open scoped Topology Matrix

namespace Papers.arxiv_2502_10778

/-! ### Wind Farm Layout Optimization and Annual Energy Production -/

/-- Mean number of hours per Julian year `((365 * 3 + 366) / 4) * 24 = 8766`. -/
noncomputable def hoursPerYear : ℝ := (365 * 3 + 366) / 4 * 24

theorem hoursPerYear_def : hoursPerYear = (365 * 3 + 366) / 4 * 24 := by rfl

@[simp, grind =]
theorem hoursPerYear_eq : hoursPerYear = 8766 := by norm_num [hoursPerYear]

/-- Strict positivity of `hoursPerYear`. -/
theorem hoursPerYear_pos : 0 < hoursPerYear := by simp

/-- Planar layout of `N` wind turbines assigning coordinates `(x_i, y_i) ∈ ℝ × ℝ` to each `i`. -/
abbrev TurbineLayout (N : ℕ) : Type := Fin N → ℝ × ℝ

/-- Feasibility of a wind farm layout `L` within a design region `D ⊆ ℝ × ℝ`. -/
def IsFeasibleLayout (D : Set (ℝ × ℝ)) {N : ℕ} (L : TurbineLayout N) : Prop :=
  ∀ i : Fin N, L i ∈ D

theorem isFeasibleLayout_def (D : Set (ℝ × ℝ)) {N : ℕ} (L : TurbineLayout N) :
    IsFeasibleLayout D L = ∀ i : Fin N, L i ∈ D := by rfl

@[simp, grind =]
theorem isFeasibleLayout_iff {D : Set (ℝ × ℝ)} {N : ℕ} {L : TurbineLayout N} :
    IsFeasibleLayout D L ↔ ∀ i : Fin N, L i ∈ D := Iff.rfl

/-- Feasibility of a turbine layout is monotone with respect to design-domain inclusion. -/
theorem IsFeasibleLayout.mono {D₁ D₂ : Set (ℝ × ℝ)} (hSub : D₁ ⊆ D₂) {N : ℕ}
    {L : TurbineLayout N} (hL : IsFeasibleLayout D₁ L) : IsFeasibleLayout D₂ L :=
  fun i ↦ hSub (hL i)

/-- Layout feasibility in an intersection `D₁ ∩ D₂` splits as simultaneous feasibility in both. -/
theorem isFeasibleLayout_inter_iff {D₁ D₂ : Set (ℝ × ℝ)} {N : ℕ} {L : TurbineLayout N} :
    IsFeasibleLayout (D₁ ∩ D₂) L ↔ IsFeasibleLayout D₁ L ∧ IsFeasibleLayout D₂ L :=
  ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h₁, h₂⟩ i ↦ ⟨h₁ i, h₂ i⟩⟩

/-- Permuting turbine indices preserves layout feasibility in `D`. -/
theorem IsFeasibleLayout.comp_perm {D : Set (ℝ × ℝ)} {N : ℕ} {L : TurbineLayout N}
    (hL : IsFeasibleLayout D L) (σ : Equiv.Perm (Fin N)) : IsFeasibleLayout D (L ∘ σ) :=
  fun i ↦ hL (σ i)

/-- Wind farm annual energy production (AEP) for `N` turbines across `M` discrete wind states,
allowing turbine power `P j L i` to depend on the full layout `L` via wake interactions. -/
noncomputable def annualEnergyProduction {N M : ℕ} (P : Fin M → TurbineLayout N → Fin N → ℝ)
    (freq : Fin M → ℝ) (L : TurbineLayout N) : ℝ :=
  hoursPerYear * ∑ i : Fin N, ∑ j : Fin M, P j L i * freq j

theorem annualEnergyProduction_def {N M : ℕ} (P : Fin M → TurbineLayout N → Fin N → ℝ)
    (freq : Fin M → ℝ) (L : TurbineLayout N) :
    annualEnergyProduction P freq L =
      hoursPerYear * ∑ i : Fin N, ∑ j : Fin M, P j L i * freq j := by rfl

/-- Site-separable annual energy production `hoursPerYear * ∑ i, ∑ j, Ps j (L i) * freq j`. -/
noncomputable def siteAnnualEnergyProduction {N M : ℕ} (Ps : Fin M → ℝ × ℝ → ℝ)
    (freq : Fin M → ℝ) (L : TurbineLayout N) : ℝ :=
  hoursPerYear * ∑ i : Fin N, ∑ j : Fin M, Ps j (L i) * freq j

theorem siteAnnualEnergyProduction_def {N M : ℕ} (Ps : Fin M → ℝ × ℝ → ℝ) (freq : Fin M → ℝ)
    (L : TurbineLayout N) :
    siteAnnualEnergyProduction Ps freq L =
      hoursPerYear * ∑ i : Fin N, ∑ j : Fin M, Ps j (L i) * freq j := by rfl

@[simp]
theorem annualEnergyProduction_site_eq {N M : ℕ} (Ps : Fin M → ℝ × ℝ → ℝ) (freq : Fin M → ℝ)
    (L : TurbineLayout N) :
    annualEnergyProduction (fun j L' i ↦ Ps j (L' i)) freq L =
      siteAnnualEnergyProduction Ps freq L := by rfl

/-- Reordering summation in `annualEnergyProduction` to wind-state-outer form. -/
theorem annualEnergyProduction_windState_sum {N M : ℕ}
    (P : Fin M → TurbineLayout N → Fin N → ℝ) (freq : Fin M → ℝ) (L : TurbineLayout N) :
    annualEnergyProduction P freq L =
      hoursPerYear * ∑ j : Fin M, freq j * ∑ i : Fin N, P j L i := by
  rw [annualEnergyProduction_def, Finset.sum_comm]
  refine congrArg (hoursPerYear * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (P j L i) (freq j)

/-- Nonnegativity of `annualEnergyProduction` under nonnegative turbine powers and frequencies. -/
theorem annualEnergyProduction_nonneg {N M : ℕ}
    {P : Fin M → TurbineLayout N → Fin N → ℝ} {freq : Fin M → ℝ} {L : TurbineLayout N}
    (hP : ∀ j i, 0 ≤ P j L i) (hf : ∀ j, 0 ≤ freq j) :
    0 ≤ annualEnergyProduction P freq L := by
  rw [annualEnergyProduction_def]
  exact mul_nonneg hoursPerYear_pos.le
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP j i) (hf j))

/-- Monotonicity of `annualEnergyProduction` in turbine power outputs for `0 ≤ freq`. -/
theorem annualEnergyProduction_mono {N M : ℕ}
    {P₁ P₂ : Fin M → TurbineLayout N → Fin N → ℝ} {freq : Fin M → ℝ} {L : TurbineLayout N}
    (hP : ∀ j i, P₁ j L i ≤ P₂ j L i) (hf : ∀ j, 0 ≤ freq j) :
    annualEnergyProduction P₁ freq L ≤ annualEnergyProduction P₂ freq L := by
  rw [annualEnergyProduction_def, annualEnergyProduction_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hP j i) (hf j))
    hoursPerYear_pos.le

/-- Wake-loss upper bound on `annualEnergyProduction` by wakes-free freestream capacity. -/
theorem annualEnergyProduction_le_freestream {N M : ℕ}
    {P : Fin M → TurbineLayout N → Fin N → ℝ} {Pfree freq : Fin M → ℝ} {L : TurbineLayout N}
    (hP : ∀ j i, P j L i ≤ Pfree j) (hf : ∀ j, 0 ≤ freq j) :
    annualEnergyProduction P freq L ≤
      hoursPerYear * (N : ℝ) * ∑ j : Fin M, Pfree j * freq j := by
  refine (annualEnergyProduction_mono (P₂ := fun j _ _ ↦ Pfree j) hP hf).trans_eq ?_
  rw [annualEnergyProduction_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-- Relabeling turbine indices leaves `siteAnnualEnergyProduction` invariant. -/
theorem siteAnnualEnergyProduction_comp_perm {N M : ℕ} (Ps : Fin M → ℝ × ℝ → ℝ)
    (freq : Fin M → ℝ) (L : TurbineLayout N) (σ : Equiv.Perm (Fin N)) :
    siteAnnualEnergyProduction Ps freq (L ∘ σ) = siteAnnualEnergyProduction Ps freq L := by
  rw [siteAnnualEnergyProduction_def, siteAnnualEnergyProduction_def]
  exact congrArg (hoursPerYear * ·)
    (Equiv.sum_comp σ fun i : Fin N ↦ ∑ j : Fin M, Ps j (L i) * freq j)

/-! ### Three-Dimensional Gaussian Wake Aerodynamics and Mechanical Power -/

/-- Initial lateral and vertical wake width `(D / 2) * √(uR / (uInf + u0))` at the rotor plane. -/
noncomputable def initialWakeWidth (D uR uInf u0 : ℝ) : ℝ := (D / 2) * √(uR / (uInf + u0))

theorem initialWakeWidth_def (D uR uInf u0 : ℝ) :
    initialWakeWidth D uR uInf u0 = (D / 2) * √(uR / (uInf + u0)) := by rfl

/-- Dimensionless initial wake-width ratio `σ₀ / D = (1 / 2) * √(uR / (uInf + u0))` for `D ≠ 0`. -/
theorem initialWakeWidth_div_diameter {D : ℝ} (hD : D ≠ 0) (uR uInf u0 : ℝ) :
    initialWakeWidth D uR uInf u0 / D = (1 / 2) * √(uR / (uInf + u0)) := by
  rw [initialWakeWidth_def]; field_simp

/-- Strict positivity of `initialWakeWidth` for `0 < D`, `0 < uR`, and `0 < uInf + u0`. -/
theorem initialWakeWidth_pos {D uR uInf u0 : ℝ} (hD : 0 < D) (huR : 0 < uR)
    (hu : 0 < uInf + u0) : 0 < initialWakeWidth D uR uInf u0 := by
  rw [initialWakeWidth_def]; exact mul_pos (half_pos hD) (Real.sqrt_pos.mpr (div_pos huR hu))

/-- Vertical Gaussian wake width `σ_z = kz * (x - x0) + σz0` downstream of a turbine at `x0`. -/
def wakeWidthZ (kz x x0 σz0 : ℝ) : ℝ := kz * (x - x0) + σz0

theorem wakeWidthZ_def (kz x x0 σz0 : ℝ) : wakeWidthZ kz x x0 σz0 = kz * (x - x0) + σz0 := by rfl

/-- Lateral Gaussian wake width `σ_y = ky * (x - x0) + σy0` downstream of a turbine at `x0`. -/
def wakeWidthY (ky x x0 σy0 : ℝ) : ℝ := ky * (x - x0) + σy0

theorem wakeWidthY_def (ky x x0 σy0 : ℝ) : wakeWidthY ky x x0 σy0 = ky * (x - x0) + σy0 := by rfl

@[simp, grind =]
theorem wakeWidthZ_at_rotor (kz x0 σz0 : ℝ) : wakeWidthZ kz x0 x0 σz0 = σz0 := by simp [wakeWidthZ]

@[simp, grind =]
theorem wakeWidthY_at_rotor (ky x0 σy0 : ℝ) : wakeWidthY ky x0 x0 σy0 = σy0 := by simp [wakeWidthY]

/-- Dimensionless vertical wake expansion `σ_z / D = kz * ((x - x0) / D) + σz0 / D` for `D ≠ 0`. -/
theorem wakeWidthZ_div_diameter {D : ℝ} (hD : D ≠ 0) (kz x x0 σz0 : ℝ) :
    wakeWidthZ kz x x0 σz0 / D = kz * ((x - x0) / D) + σz0 / D := by
  rw [wakeWidthZ_def]; field_simp

/-- Dimensionless lateral wake expansion `σ_y / D = ky * ((x - x0) / D) + σy0 / D` for `D ≠ 0`. -/
theorem wakeWidthY_div_diameter {D : ℝ} (hD : D ≠ 0) (ky x x0 σy0 : ℝ) :
    wakeWidthY ky x x0 σy0 / D = ky * ((x - x0) / D) + σy0 / D := by
  rw [wakeWidthY_def]; field_simp

/-- Downstream lower bound `σz0 ≤ wakeWidthZ kz x x0 σz0` for `x0 ≤ x` and `0 ≤ kz`. -/
theorem le_wakeWidthZ_of_le {kz x x0 σz0 : ℝ} (hkz : 0 ≤ kz) (hx : x0 ≤ x) :
    σz0 ≤ wakeWidthZ kz x x0 σz0 := by
  rw [wakeWidthZ_def]; linarith [mul_nonneg hkz (sub_nonneg.mpr hx)]

/-- Downstream lower bound `σy0 ≤ wakeWidthY ky x x0 σy0` for `x0 ≤ x` and `0 ≤ ky`. -/
theorem le_wakeWidthY_of_le {ky x x0 σy0 : ℝ} (hky : 0 ≤ ky) (hx : x0 ≤ x) :
    σy0 ≤ wakeWidthY ky x x0 σy0 := by
  rw [wakeWidthY_def]; linarith [mul_nonneg hky (sub_nonneg.mpr hx)]

/-- Wake-center normalized velocity deficit `C = 1 - √(1 - (σy0 * σz0 * cT) / (σy * σz))`. -/
noncomputable def wakeCenterDeficit (cT σy0 σz0 σy σz : ℝ) : ℝ :=
  1 - √(1 - (σy0 * σz0 * cT) / (σy * σz))

theorem wakeCenterDeficit_def (cT σy0 σz0 σy σz : ℝ) :
    wakeCenterDeficit cT σy0 σz0 σy σz = 1 - √(1 - (σy0 * σz0 * cT) / (σy * σz)) := by rfl

@[simp, grind =]
theorem wakeCenterDeficit_zero_thrust (σy0 σz0 σy σz : ℝ) :
    wakeCenterDeficit 0 σy0 σz0 σy σz = 0 := by simp [wakeCenterDeficit]

/-- At the rotor plane (`σy = σy0`, `σz = σz0` nonzero), `wakeCenterDeficit = 1 - √(1 - cT)`. -/
theorem wakeCenterDeficit_at_rotor (cT : ℝ) {σy0 σz0 : ℝ} (hσy0 : σy0 ≠ 0) (hσz0 : σz0 ≠ 0) :
    wakeCenterDeficit cT σy0 σz0 σy0 σz0 = 1 - √(1 - cT) := by
  rw [wakeCenterDeficit_def]; congr 2; field_simp

private lemma wakeWidth_ratio_bounds {cT ky kz x x0 σy0 σz0 : ℝ}
    (hcT0 : 0 ≤ cT) (hky : 0 ≤ ky) (hkz : 0 ≤ kz)
    (hσy0 : 0 < σy0) (hσz0 : 0 < σz0) (hx : x0 ≤ x) :
    0 ≤ (σy0 * σz0 * cT) / (wakeWidthY ky x x0 σy0 * wakeWidthZ kz x x0 σz0) ∧
      (σy0 * σz0 * cT) / (wakeWidthY ky x x0 σy0 * wakeWidthZ kz x x0 σz0) ≤ cT := by
  have hσy : σy0 ≤ wakeWidthY ky x x0 σy0 := le_wakeWidthY_of_le hky hx
  have hσz : σz0 ≤ wakeWidthZ kz x x0 σz0 := le_wakeWidthZ_of_le hkz hx
  have hProd0 : 0 < σy0 * σz0 := mul_pos hσy0 hσz0
  have hProdLe : σy0 * σz0 ≤ wakeWidthY ky x x0 σy0 * wakeWidthZ kz x x0 σz0 :=
    mul_le_mul hσy hσz hσz0.le (hσy0.le.trans hσy)
  have hProdPos : 0 < wakeWidthY ky x x0 σy0 * wakeWidthZ kz x x0 σz0 := hProd0.trans_le hProdLe
  exact ⟨div_nonneg (mul_nonneg hProd0.le hcT0) hProdPos.le,
    (div_le_iff₀ hProdPos).mpr (by nlinarith)⟩

/-- Downstream (`x0 ≤ x`), the radicand in `wakeCenterDeficit` lies in `[0, 1]`. -/
theorem wakeCenterDeficit_radicand_mem_Icc {cT ky kz x x0 σy0 σz0 : ℝ}
    (hcT0 : 0 ≤ cT) (hcT1 : cT ≤ 1) (hky : 0 ≤ ky) (hkz : 0 ≤ kz)
    (hσy0 : 0 < σy0) (hσz0 : 0 < σz0) (hx : x0 ≤ x) :
    1 - (σy0 * σz0 * cT) / (wakeWidthY ky x x0 σy0 * wakeWidthZ kz x x0 σz0) ∈
      Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, hLe⟩ := wakeWidth_ratio_bounds hcT0 hky hkz hσy0 hσz0 hx
  exact ⟨by linarith, by linarith⟩

/-- Downstream bounds `0 ≤ wakeCenterDeficit ... ≤ 1 - √(1 - cT) ≤ 1` and exact quadratic
recovery `(1 - C) ^ 2 = 1 - (σy0 * σz0 * cT) / (σy * σz)` for `x0 ≤ x` and `0 ≤ cT ≤ 1`. -/
theorem wakeCenterDeficit_bounds {cT ky kz x x0 σy0 σz0 : ℝ}
    (hcT0 : 0 ≤ cT) (hcT1 : cT ≤ 1) (hky : 0 ≤ ky) (hkz : 0 ≤ kz)
    (hσy0 : 0 < σy0) (hσz0 : 0 < σz0) (hx : x0 ≤ x) :
    0 ≤ wakeCenterDeficit cT σy0 σz0 (wakeWidthY ky x x0 σy0) (wakeWidthZ kz x x0 σz0) ∧
      wakeCenterDeficit cT σy0 σz0 (wakeWidthY ky x x0 σy0) (wakeWidthZ kz x x0 σz0) ≤
        1 - √(1 - cT) ∧
      1 - √(1 - cT) ≤ 1 ∧
      (1 - wakeCenterDeficit cT σy0 σz0 (wakeWidthY ky x x0 σy0) (wakeWidthZ kz x x0 σz0)) ^ 2 =
        1 - (σy0 * σz0 * cT) / (wakeWidthY ky x x0 σy0 * wakeWidthZ kz x x0 σz0) := by
  obtain ⟨hDiv0, hDivCT⟩ := wakeWidth_ratio_bounds hcT0 hky hkz hσy0 hσz0 hx
  have hRad := (wakeCenterDeficit_radicand_mem_Icc hcT0 hcT1 hky hkz hσy0 hσz0 hx).1
  set r := (σy0 * σz0 * cT) / (wakeWidthY ky x x0 σy0 * wakeWidthZ kz x x0 σz0)
  have hSqrtLe1 : √(1 - r) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith : 1 - r ≤ 1)).trans_eq Real.sqrt_one
  have hSqrtGe : √(1 - cT) ≤ √(1 - r) := Real.sqrt_le_sqrt (by linarith)
  rw [wakeCenterDeficit_def]
  refine ⟨by linarith, by linarith, by linarith [Real.sqrt_nonneg (1 - cT)], ?_⟩
  rw [sub_sub_cancel]; exact Real.sq_sqrt hRad

/-- Antitone downstream decay of `wakeCenterDeficit` on `[x0, ∞)` for `0 ≤ cT ≤ 1`, `0 ≤ ky`,
`0 ≤ kz`, `0 < σy0`, and `0 < σz0`. -/
theorem wakeCenterDeficit_antitoneOn {cT ky kz x0 σy0 σz0 : ℝ}
    (hcT0 : 0 ≤ cT) (hcT1 : cT ≤ 1) (hky : 0 ≤ ky) (hkz : 0 ≤ kz)
    (hσy0 : 0 < σy0) (hσz0 : 0 < σz0) :
    AntitoneOn
      (fun x ↦ wakeCenterDeficit cT σy0 σz0 (wakeWidthY ky x x0 σy0) (wakeWidthZ kz x x0 σz0))
      (Set.Ici x0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  dsimp only
  have hRad₂ := (wakeCenterDeficit_radicand_mem_Icc hcT0 hcT1 hky hkz hσy0 hσz0 hx₂).1
  have hσy₁ : σy0 ≤ wakeWidthY ky x₁ x0 σy0 := le_wakeWidthY_of_le hky hx₁
  have hσz₁ : σz0 ≤ wakeWidthZ kz x₁ x0 σz0 := le_wakeWidthZ_of_le hkz hx₁
  have hσy₁₂ : wakeWidthY ky x₁ x0 σy0 ≤ wakeWidthY ky x₂ x0 σy0 := by
    rw [wakeWidthY_def, wakeWidthY_def]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hx₁₂ x0) hky]
  have hσz₁₂ : wakeWidthZ kz x₁ x0 σz0 ≤ wakeWidthZ kz x₂ x0 σz0 := by
    rw [wakeWidthZ_def, wakeWidthZ_def]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hx₁₂ x0) hkz]
  have hP₁Pos : 0 < wakeWidthY ky x₁ x0 σy0 * wakeWidthZ kz x₁ x0 σz0 :=
    mul_pos (hσy0.trans_le hσy₁) (hσz0.trans_le hσz₁)
  have hP₁₂ : wakeWidthY ky x₁ x0 σy0 * wakeWidthZ kz x₁ x0 σz0 ≤
      wakeWidthY ky x₂ x0 σy0 * wakeWidthZ kz x₂ x0 σz0 :=
    mul_le_mul hσy₁₂ hσz₁₂ (hσz0.le.trans hσz₁) ((hσy0.le.trans hσy₁).trans hσy₁₂)
  have hDivLe := div_le_div_of_nonneg_left (mul_nonneg (mul_pos hσy0 hσz0).le hcT0) hP₁Pos hP₁₂
  have hSqrtLe : √(1 - (σy0 * σz0 * cT) / (wakeWidthY ky x₁ x0 σy0 * wakeWidthZ kz x₁ x0 σz0)) ≤
      √(1 - (σy0 * σz0 * cT) / (wakeWidthY ky x₂ x0 σy0 * wakeWidthZ kz x₂ x0 σz0)) :=
    (Real.sqrt_le_sqrt_iff hRad₂).mpr (sub_le_sub_left hDivLe 1)
  rw [wakeCenterDeficit_def, wakeCenterDeficit_def]
  linarith

/-- Far-wake recovery of `wakeCenterDeficit` to `0` as `x → +∞` when `0 < ky` and `0 < kz`. -/
theorem tendsto_wakeCenterDeficit_atTop {ky kz : ℝ} (hky : 0 < ky) (hkz : 0 < kz)
    (cT x0 σy0 σz0 : ℝ) :
    Filter.Tendsto
      (fun x ↦ wakeCenterDeficit cT σy0 σz0 (wakeWidthY ky x x0 σy0) (wakeWidthZ kz x x0 σz0))
      Filter.atTop (𝓝 0) := by
  have hSub : Filter.Tendsto (fun x : ℝ ↦ x - x0) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-x0) Filter.tendsto_id
  have hWy : Filter.Tendsto (fun x : ℝ ↦ wakeWidthY ky x x0 σy0) Filter.atTop Filter.atTop := by
    simpa [wakeWidthY] using
      Filter.tendsto_atTop_add_const_right Filter.atTop σy0 (hSub.const_mul_atTop' hky)
  have hWz : Filter.Tendsto (fun x : ℝ ↦ wakeWidthZ kz x x0 σz0) Filter.atTop Filter.atTop := by
    simpa [wakeWidthZ] using
      Filter.tendsto_atTop_add_const_right Filter.atTop σz0 (hSub.const_mul_atTop' hkz)
  have hDiv : Filter.Tendsto
      (fun x : ℝ ↦ (σy0 * σz0 * cT) / (wakeWidthY ky x x0 σy0 * wakeWidthZ kz x x0 σz0))
      Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := σy0 * σz0 * cT)).mul
      (tendsto_inv_atTop_zero.comp (hWy.atTop_mul_atTop₀ hWz))
  have hSqrt := (Real.continuous_sqrt.tendsto (1 - 0)).comp
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hDiv)
  rw [sub_zero, Real.sqrt_one] at hSqrt
  simpa [wakeCenterDeficit] using (tendsto_const_nhds (x := (1 : ℝ))).sub hSqrt

/-- Streamwise wake velocity written literally as printed in the source paper, with the vertical
factor placed inside the denominator of the lateral Gaussian exponent. -/
noncomputable def gaussianWakeVelPaper (uInf C y y0 z zh σy σz : ℝ) : ℝ :=
  uInf * (1 - C * Real.exp
    (-(y - y0) ^ 2 / (2 * σy ^ 2 * Real.exp (-(z - zh) ^ 2 / (2 * σz ^ 2)))))

theorem gaussianWakeVelPaper_def (uInf C y y0 z zh σy σz : ℝ) :
    gaussianWakeVelPaper uInf C y y0 z zh σy σz =
      uInf * (1 - C * Real.exp
        (-(y - y0) ^ 2 / (2 * σy ^ 2 * Real.exp (-(z - zh) ^ 2 / (2 * σz ^ 2))))) := by rfl

/-- Separable 3D Gaussian streamwise wake velocity of Bastankhah--Porté-Agel (2014) and King et al.
(2021): `uInf * (1 - C * exp (-(y - y0)^2 / (2 * σy^2) - (z - zh)^2 / (2 * σz^2)))`. -/
noncomputable def gaussianWakeVel (uInf C y y0 z zh σy σz : ℝ) : ℝ :=
  uInf * (1 - C * Real.exp (-(y - y0) ^ 2 / (2 * σy ^ 2) - (z - zh) ^ 2 / (2 * σz ^ 2)))

theorem gaussianWakeVel_def (uInf C y y0 z zh σy σz : ℝ) :
    gaussianWakeVel uInf C y y0 z zh σy σz =
      uInf * (1 - C * Real.exp (-(y - y0) ^ 2 / (2 * σy ^ 2) - (z - zh) ^ 2 / (2 * σz ^ 2))) := by
  rfl

/-- Multiplicative separation of lateral and vertical Gaussian factors in `gaussianWakeVel`. -/
theorem gaussianWakeVel_eq_mul_exp (uInf C y y0 z zh σy σz : ℝ) :
    gaussianWakeVel uInf C y y0 z zh σy σz =
      uInf * (1 - C * Real.exp (-(y - y0) ^ 2 / (2 * σy ^ 2)) *
        Real.exp (-(z - zh) ^ 2 / (2 * σz ^ 2))) := by
  rw [gaussianWakeVel_def, show -(y - y0) ^ 2 / (2 * σy ^ 2) - (z - zh) ^ 2 / (2 * σz ^ 2) =
    (-(y - y0) ^ 2 / (2 * σy ^ 2)) + (-(z - zh) ^ 2 / (2 * σz ^ 2)) by ring, Real.exp_add,
    mul_assoc]

/-- On the hub-height plane `z = zh`, `gaussianWakeVel` and `gaussianWakeVelPaper` coincide. -/
theorem gaussianWakeVel_eq_paper_at_hub (uInf C y y0 zh σy σz : ℝ) :
    gaussianWakeVel uInf C y y0 zh zh σy σz =
      gaussianWakeVelPaper uInf C y y0 zh zh σy σz := by
  simp [gaussianWakeVel, gaussianWakeVelPaper]

@[simp, grind =]
theorem gaussianWakeVel_at_center (uInf C y0 zh σy σz : ℝ) :
    gaussianWakeVel uInf C y0 y0 zh zh σy σz = uInf * (1 - C) := by simp [gaussianWakeVel]

/-- Physical bounds `0 ≤ uInf * (1 - C) ≤ gaussianWakeVel ... ≤ uInf` for `0 ≤ uInf` and
`C ∈ [0, 1]`. -/
theorem gaussianWakeVel_bounds {uInf C : ℝ} (huInf : 0 ≤ uInf) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (y y0 z zh σy σz : ℝ) :
    0 ≤ gaussianWakeVel uInf C y y0 z zh σy σz ∧
      uInf * (1 - C) ≤ gaussianWakeVel uInf C y y0 z zh σy σz ∧
      gaussianWakeVel uInf C y y0 z zh σy σz ≤ uInf := by
  set q := -(y - y0) ^ 2 / (2 * σy ^ 2) - (z - zh) ^ 2 / (2 * σz ^ 2)
  have hq : q ≤ 0 := by
    have hy : 0 ≤ (y - y0) ^ 2 / (2 * σy ^ 2) := by positivity
    have hz : 0 ≤ (z - zh) ^ 2 / (2 * σz ^ 2) := by positivity
    have hEq : q = -((y - y0) ^ 2 / (2 * σy ^ 2) + (z - zh) ^ 2 / (2 * σz ^ 2)) := by ring
    linarith
  have hCExp0 : 0 ≤ C * Real.exp q := mul_nonneg hC0 (Real.exp_pos q).le
  have hCExpC : C * Real.exp q ≤ C := mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.mpr hq)
  have hLow : uInf * (1 - C) ≤ gaussianWakeVel uInf C y y0 z zh σy σz := by
    rw [gaussianWakeVel_def]; exact mul_le_mul_of_nonneg_left (by linarith) huInf
  have hHigh : gaussianWakeVel uInf C y y0 z zh σy σz ≤ uInf := by
    rw [gaussianWakeVel_def]
    exact (mul_le_mul_of_nonneg_left (by linarith) huInf).trans_eq (mul_one uInf)
  exact ⟨(mul_nonneg huInf (by linarith)).trans hLow, hLow, hHigh⟩

/-- For `0 < uInf`, `0 < C`, `0 < σy`, and `0 < σz`, `gaussianWakeVel` attains its minimum
`uInf * (1 - C)` uniquely at `(y, z) = (y0, zh)`. -/
theorem gaussianWakeVel_eq_center_iff {uInf C y y0 z zh σy σz : ℝ}
    (huInf : 0 < uInf) (hC : 0 < C) (hσy : 0 < σy) (hσz : 0 < σz) :
    gaussianWakeVel uInf C y y0 z zh σy σz = uInf * (1 - C) ↔ y = y0 ∧ z = zh := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hy, hz⟩ ↦ by subst hy hz; simp⟩
  rw [gaussianWakeVel_def] at hEq
  set q := -(y - y0) ^ 2 / (2 * σy ^ 2) - (z - zh) ^ 2 / (2 * σz ^ 2)
  have hInner : 1 - C * Real.exp q = 1 - C := mul_left_cancel₀ huInf.ne' hEq
  have hExpOne : Real.exp q = 1 := mul_left_cancel₀ hC.ne' (by linarith)
  have hq0 : q = 0 := Real.exp_injective (hExpOne.trans Real.exp_zero.symm)
  have hy0 : 0 ≤ (y - y0) ^ 2 / (2 * σy ^ 2) := by positivity
  have hz0 : 0 ≤ (z - zh) ^ 2 / (2 * σz ^ 2) := by positivity
  have hNegEq : q = -((y - y0) ^ 2 / (2 * σy ^ 2) + (z - zh) ^ 2 / (2 * σz ^ 2)) := by ring
  have hySq0 : (y - y0) ^ 2 = 0 :=
    (div_eq_zero_iff.mp (by linarith : (y - y0) ^ 2 / (2 * σy ^ 2) = 0)).resolve_right
      (by positivity)
  have hzSq0 : (z - zh) ^ 2 = 0 :=
    (div_eq_zero_iff.mp (by linarith : (z - zh) ^ 2 / (2 * σz ^ 2) = 0)).resolve_right
      (by positivity)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hySq0), sub_eq_zero.mp (sq_eq_zero_iff.mp hzSq0)⟩

private lemma tendsto_neg_sq_div_sub_atBot {σ : ℝ} (hσ : 0 < σ) (x0 c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ -(x - x0) ^ 2 / (2 * σ ^ 2) - c) Filter.atTop Filter.atBot := by
  have hSub : Filter.Tendsto (fun x : ℝ ↦ x - x0) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-x0) Filter.tendsto_id
  have hSq : Filter.Tendsto (fun x : ℝ ↦ (x - x0) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hSub
  have hDiv : Filter.Tendsto (fun x : ℝ ↦ (2 * σ ^ 2)⁻¹ * (x - x0) ^ 2)
      Filter.atTop Filter.atTop := hSq.const_mul_atTop' (inv_pos.mpr (by positivity))
  have hNeg : Filter.Tendsto (fun x : ℝ ↦ -((2 * σ ^ 2)⁻¹ * (x - x0) ^ 2) + -c)
      Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot_add_const_right Filter.atTop (-c)
      (Filter.tendsto_neg_atTop_atBot.comp hDiv)
  exact hNeg.congr fun _ ↦ by ring

private lemma tendsto_wakeVel_of_atBot {uInf C : ℝ} {q : ℝ → ℝ}
    (hq : Filter.Tendsto q Filter.atTop Filter.atBot) :
    Filter.Tendsto (fun s ↦ uInf * (1 - C * Real.exp (q s))) Filter.atTop (𝓝 uInf) := by
  have hInner : Filter.Tendsto (fun s ↦ 1 - C * Real.exp (q s)) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp hq))
  simpa using (tendsto_const_nhds (x := uInf)).mul hInner

/-- Lateral freestream recovery of `gaussianWakeVel` as `y → +∞` for `0 < σy`. -/
theorem tendsto_gaussianWakeVel_y_atTop {σy : ℝ} (hσy : 0 < σy) (uInf C y0 z zh σz : ℝ) :
    Filter.Tendsto (fun y ↦ gaussianWakeVel uInf C y y0 z zh σy σz) Filter.atTop (𝓝 uInf) :=
  tendsto_wakeVel_of_atBot (tendsto_neg_sq_div_sub_atBot hσy y0 ((z - zh) ^ 2 / (2 * σz ^ 2)))

/-- Vertical freestream recovery of `gaussianWakeVel` as `z → +∞` for `0 < σz`. -/
theorem tendsto_gaussianWakeVel_z_atTop {σz : ℝ} (hσz : 0 < σz) (uInf C y y0 zh σy : ℝ) :
    Filter.Tendsto (fun z ↦ gaussianWakeVel uInf C y y0 z zh σy σz) Filter.atTop (𝓝 uInf) :=
  tendsto_wakeVel_of_atBot
    ((tendsto_neg_sq_div_sub_atBot hσz zh ((y - y0) ^ 2 / (2 * σy ^ 2))).congr fun _ ↦ by ring)

/-- Along the lateral wake centerline `y = y0`, `gaussianWakeVelPaper` is constant in `z`. -/
theorem gaussianWakeVelPaper_centerline_const_z (uInf C y0 z zh σy σz : ℝ) :
    gaussianWakeVelPaper uInf C y0 y0 z zh σy σz = uInf * (1 - C) := by simp [gaussianWakeVelPaper]

/-- Along `y = y0`, for `0 < uInf` and `0 < C`, `gaussianWakeVelPaper` fails to recover `uInf`
as `z → +∞`, including on `(uInf, C, y0, zh, σy, σz) = (10, 1/2, 0, 90, 50, 50)`. -/
theorem not_tendsto_gaussianWakeVelPaper_centerline_z {uInf C : ℝ}
    (huInf : 0 < uInf) (hC : 0 < C) (y0 zh σy σz : ℝ) :
    ¬ Filter.Tendsto (fun z ↦ gaussianWakeVelPaper uInf C y0 y0 z zh σy σz)
        Filter.atTop (𝓝 uInf) ∧
      (∀ z : ℝ, gaussianWakeVelPaper 10 (1 / 2) 0 0 z 90 50 50 = 5) := by
  refine ⟨fun hTend ↦ ?_, fun z ↦ by rw [gaussianWakeVelPaper_centerline_const_z]; norm_num⟩
  have hConst : Filter.Tendsto (fun z ↦ gaussianWakeVelPaper uInf C y0 y0 z zh σy σz)
      Filter.atTop (𝓝 (uInf * (1 - C))) := by
    simp_rw [gaussianWakeVelPaper_centerline_const_z]; exact tendsto_const_nhds
  have hEq : uInf * (1 - C) = uInf := tendsto_nhds_unique hConst hTend
  nlinarith

/-- Aerodynamic mechanical power `(1 / 2) * ρ * A * u^3 * cP` of a wind turbine. -/
noncomputable def turbineMechanicalPower (ρ A u cP : ℝ) : ℝ := (1 / 2) * ρ * A * u ^ 3 * cP

theorem turbineMechanicalPower_def (ρ A u cP : ℝ) :
    turbineMechanicalPower ρ A u cP = (1 / 2) * ρ * A * u ^ 3 * cP := by rfl

/-- Nonnegativity of `turbineMechanicalPower` for nonnegative physical inputs. -/
theorem turbineMechanicalPower_nonneg {ρ A u cP : ℝ}
    (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hu : 0 ≤ u) (hcP : 0 ≤ cP) :
    0 ≤ turbineMechanicalPower ρ A u cP := by rw [turbineMechanicalPower_def]; positivity

/-- Cubic monotonicity of `turbineMechanicalPower` in nonnegative wind speed `0 ≤ u₁ ≤ u₂`. -/
theorem turbineMechanicalPower_mono_vel {ρ A u₁ u₂ cP : ℝ}
    (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hcP : 0 ≤ cP) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) :
    turbineMechanicalPower ρ A u₁ cP ≤ turbineMechanicalPower ρ A u₂ cP := by
  rw [turbineMechanicalPower_def, turbineMechanicalPower_def]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₁ hu₁₂ 3) (by positivity)) hcP

/-- Wake power reduction: mechanical power at `gaussianWakeVel` does not exceed freestream power. -/
theorem turbineMechanicalPower_gaussianWakeVel_le {ρ A uInf C cP : ℝ}
    (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (huInf : 0 ≤ uInf) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hcP : 0 ≤ cP)
    (y y0 z zh σy σz : ℝ) :
    turbineMechanicalPower ρ A (gaussianWakeVel uInf C y y0 z zh σy σz) cP ≤
      turbineMechanicalPower ρ A uInf cP := by
  obtain ⟨hNonneg, _, hLe⟩ := gaussianWakeVel_bounds huInf hC0 hC1 y y0 z zh σy σz
  exact turbineMechanicalPower_mono_vel hρ hA hcP hNonneg hLe

/-! ### Three-Dimensional Incompressible RANS and Standard $k$-$\epsilon$ Turbulence -/

/-- Spatial partial derivative `∂g/∂x_j` at `x : Fin 3 → ℝ` via `fderiv`. -/
noncomputable def spatialPartial (g : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single j 1)

theorem spatialPartial_def (g : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    spatialPartial g j x = fderiv ℝ g x (Pi.single j 1) := by rfl

/-- Spatial divergence `∇ · v = ∑ i, ∂v_i/∂x_i` of `v : (Fin 3 → ℝ) → Fin 3 → ℝ`. -/
noncomputable def spatialDiv (v : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y ↦ v y i) i x

theorem spatialDiv_def (v : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    spatialDiv v x = ∑ i : Fin 3, spatialPartial (fun y ↦ v y i) i x := by rfl

/-- Incompressibility `∀ x, spatialDiv v x = 0` of a three-dimensional velocity field. -/
def IsIncompressible (v : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop := ∀ x : Fin 3 → ℝ, spatialDiv v x = 0

theorem isIncompressible_def (v : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    IsIncompressible v = ∀ x : Fin 3 → ℝ, spatialDiv v x = 0 := by rfl

@[simp, grind =]
theorem isIncompressible_iff {v : (Fin 3 → ℝ) → Fin 3 → ℝ} :
    IsIncompressible v ↔ ∀ x : Fin 3 → ℝ, spatialDiv v x = 0 := Iff.rfl

@[simp]
theorem spatialPartial_const (c : ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    spatialPartial (fun _ ↦ c) j x = 0 := by simp [spatialPartial]

/-- If `g` is constant along the `j`-th coordinate line through `x`, `spatialPartial g j x = 0`. -/
theorem spatialPartial_eq_zero_of_line_const {g : (Fin 3 → ℝ) → ℝ} {j : Fin 3} {x : Fin 3 → ℝ}
    (hLine : ∀ s : ℝ, g (x + s • Pi.single j 1) = g x) :
    spatialPartial g j x = 0 := by
  by_cases hd : DifferentiableAt ℝ g x
  · have hRay : HasDerivAt (fun s : ℝ ↦ x + s • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
    have hx0 : x + (0 : ℝ) • Pi.single j (1 : ℝ) = x := by simp
    have hAt : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
      rw [hx0]; exact hd.hasFDerivAt
    have hComp : HasDerivAt (g ∘ fun s : ℝ ↦ x + s • Pi.single j 1) (spatialPartial g j x) 0 :=
      hAt.comp_hasDerivAt 0 hRay
    have hFun : (g ∘ fun s : ℝ ↦ x + s • Pi.single j 1) = fun _ ↦ g x := funext hLine
    have hConst : HasDerivAt (g ∘ fun s : ℝ ↦ x + s • Pi.single j 1) 0 0 := by
      rw [hFun]; exact hasDerivAt_const 0 (g x)
    exact hComp.unique hConst
  · simp [spatialPartial, fderiv_zero_of_not_differentiableAt hd]

/-- Every streamwise parallel shear velocity field `x ↦ ![φ (x 1) (x 2), 0, 0]` is
incompressible everywhere on `Fin 3 → ℝ`. -/
theorem isIncompressible_streamwise_shear (φ : ℝ → ℝ → ℝ) :
    IsIncompressible (fun x : Fin 3 → ℝ ↦ ![φ (x 1) (x 2), 0, 0]) := by
  intro x
  rw [spatialDiv_def, Fin.sum_univ_three]
  have h0 : spatialPartial (fun y : Fin 3 → ℝ ↦ ![φ (y 1) (y 2), 0, 0] 0) 0 x = 0 :=
    spatialPartial_eq_zero_of_line_const fun s ↦ by simp
  have h1 : spatialPartial (fun y : Fin 3 → ℝ ↦ ![φ (y 1) (y 2), 0, 0] 1) 1 x = 0 := by simp
  have h2 : spatialPartial (fun y : Fin 3 → ℝ ↦ ![φ (y 1) (y 2), 0, 0] 2) 2 x = 0 := by simp
  linarith

/-- Classical solution predicate on `I ⊆ ℝ` for the 3D incompressible RANS continuity and
momentum equations with density `ρ`, viscosity `μ`, mean velocity `u`, mean pressure `p`,
Reynolds stress `reynoldsStress` (`R t x j i = \overline{u'_j u'_i}`), and body force `f`. -/
def IsRANSSolutionOn (I : Set ℝ) (ρ μ : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℝ → (Fin 3 → ℝ) → ℝ)
    (reynoldsStress : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x : Fin 3 → ℝ, ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s x i) t) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ, ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ (p t) x) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      DifferentiableAt ℝ
        (fun y ↦ μ * (spatialPartial (fun z ↦ u t z i) j y +
          spatialPartial (fun z ↦ u t z j) i y) - ρ * reynoldsStress t y j i) x) ∧
    (∀ t ∈ I, IsIncompressible (u t)) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ, ∀ i : Fin 3,
      ρ * deriv (fun s ↦ u s x i) t +
        ρ * (∑ j : Fin 3, spatialPartial (fun y ↦ u t y i * u t y j) j x) =
      -spatialPartial (p t) i x +
        (∑ j : Fin 3, spatialPartial
          (fun y ↦ μ * (spatialPartial (fun z ↦ u t z i) j y +
            spatialPartial (fun z ↦ u t z j) i y) - ρ * reynoldsStress t y j i) j x) +
        f t x i)

/-- Forward-time (`t > 0`) classical solution predicate for 3D incompressible RANS equations. -/
def IsRANSSolution (ρ μ : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℝ → (Fin 3 → ℝ) → ℝ)
    (reynoldsStress : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  IsRANSSolutionOn (Set.Ioi 0) ρ μ u p reynoldsStress f

theorem isRANSSolution_def (ρ μ : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℝ → (Fin 3 → ℝ) → ℝ)
    (reynoldsStress : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) :
    IsRANSSolution ρ μ u p reynoldsStress f =
      IsRANSSolutionOn (Set.Ioi 0) ρ μ u p reynoldsStress f := by rfl

/-- Restriction of `IsRANSSolutionOn` to `I₁ ⊆ I₂`. -/
theorem IsRANSSolutionOn.mono {I₁ I₂ : Set ℝ} (hSub : I₁ ⊆ I₂) {ρ μ : ℝ}
    {u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℝ → (Fin 3 → ℝ) → ℝ}
    {reynoldsStress : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hSol : IsRANSSolutionOn I₂ ρ μ u p reynoldsStress f) :
    IsRANSSolutionOn I₁ ρ μ u p reynoldsStress f := by
  rcases hSol with ⟨hUt, hUx, hPx, hSx, hInc, hMom⟩
  exact ⟨fun t ht ↦ hUt t (hSub ht), fun t ht ↦ hUx t (hSub ht),
    fun t ht ↦ hPx t (hSub ht), fun t ht ↦ hSx t (hSub ht),
    fun t ht ↦ hInc t (hSub ht), fun t ht ↦ hMom t (hSub ht)⟩

/-- Empirical closure constants `(C_μ, σ_k, σ_ε, C_{1ε}, C_{2ε})` of standard $k$-$\epsilon$. -/
@[ext]
structure KEpsilonConstants where
  /-- Eddy-viscosity proportionality constant `C_μ`. -/
  cMu : ℝ
  /-- Turbulent Prandtl number `σ_k` for turbulent kinetic energy diffusion. -/
  σk : ℝ
  /-- Turbulent Prandtl number `σ_ε` for dissipation-rate diffusion. -/
  σEps : ℝ
  /-- Production amplification constant `C_{1ε}` in the `ε`-equation. -/
  c1Eps : ℝ
  /-- Destruction constant `C_{2ε}` in the `ε`-equation. -/
  c2Eps : ℝ

/-- Standard Launder--Spalding $k$-$\epsilon$ closure constants `(0.09, 1.0, 1.3, 1.44, 1.92)`. -/
noncomputable def launderSpaldingConstants : KEpsilonConstants :=
  ⟨9 / 100, 1, 13 / 10, 144 / 100, 192 / 100⟩

@[simp, grind =]
theorem launderSpaldingConstants_cMu : launderSpaldingConstants.cMu = 9 / 100 := by rfl

@[simp, grind =]
theorem launderSpaldingConstants_σk : launderSpaldingConstants.σk = 1 := by rfl

@[simp, grind =]
theorem launderSpaldingConstants_σEps : launderSpaldingConstants.σEps = 13 / 10 := by rfl

@[simp, grind =]
theorem launderSpaldingConstants_c1Eps : launderSpaldingConstants.c1Eps = 144 / 100 := by rfl

@[simp, grind =]
theorem launderSpaldingConstants_c2Eps : launderSpaldingConstants.c2Eps = 192 / 100 := by rfl

/-- Shear production rate `P_k = ∑ i, ∑ j, -ρ * R_{ji} * ∂u_j/∂x_i` of turbulent kinetic energy. -/
noncomputable def turbulenceProduction (ρ : ℝ) (v : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (reynoldsStress : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, -ρ * reynoldsStress x j i * spatialPartial (fun y ↦ v y j) i x

theorem turbulenceProduction_def (ρ : ℝ) (v : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (reynoldsStress : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    turbulenceProduction ρ v reynoldsStress x =
      ∑ i : Fin 3, ∑ j : Fin 3, -ρ * reynoldsStress x j i * spatialPartial (fun y ↦ v y j) i x := by
  rfl

/-- Eddy viscosity `-ρ * cMu * k^2 / eps` written with the printed leading minus sign. -/
noncomputable def eddyViscosityPaper (ρ cMu k eps : ℝ) : ℝ := -ρ * cMu * k ^ 2 / eps

theorem eddyViscosityPaper_def (ρ cMu k eps : ℝ) :
    eddyViscosityPaper ρ cMu k eps = -ρ * cMu * k ^ 2 / eps := by rfl

/-- Standard positive Launder--Spalding turbulent eddy viscosity `ρ * cMu * k^2 / eps`. -/
noncomputable def eddyViscosity (ρ cMu k eps : ℝ) : ℝ := ρ * cMu * k ^ 2 / eps

theorem eddyViscosity_def (ρ cMu k eps : ℝ) :
    eddyViscosity ρ cMu k eps = ρ * cMu * k ^ 2 / eps := by rfl

/-- Strict positivity of `eddyViscosity` for positive physical state variables. -/
theorem eddyViscosity_pos {ρ cMu k eps : ℝ}
    (hρ : 0 < ρ) (hcMu : 0 < cMu) (hk : 0 < k) (heps : 0 < eps) :
    0 < eddyViscosity ρ cMu k eps := by rw [eddyViscosity_def]; positivity

/-- Strict negativity of `eddyViscosityPaper` for positive physical state variables. -/
theorem eddyViscosityPaper_neg {ρ cMu k eps : ℝ}
    (hρ : 0 < ρ) (hcMu : 0 < cMu) (hk : 0 < k) (heps : 0 < eps) :
    eddyViscosityPaper ρ cMu k eps < 0 := by
  have hEq : eddyViscosityPaper ρ cMu k eps = -eddyViscosity ρ cMu k eps := by
    rw [eddyViscosityPaper_def, eddyViscosity_def]; ring
  linarith [eddyViscosity_pos hρ hcMu hk heps]

/-- Smooth 3D turbulent kinetic energy test field `x ↦ 2 - (x 0)^2`, attaining a maximum at `0`. -/
def benchmarkTKEField (x : Fin 3 → ℝ) : ℝ := 2 - (x 0) ^ 2

/-- Upper bound `benchmarkTKEField x ≤ benchmarkTKEField 0 = 2` for all `x : Fin 3 → ℝ`. -/
theorem benchmarkTKEField_le_zero (x : Fin 3 → ℝ) :
    benchmarkTKEField x ≤ benchmarkTKEField 0 ∧ benchmarkTKEField 0 = 2 := by
  simp only [benchmarkTKEField, Pi.zero_apply]; exact ⟨by nlinarith [sq_nonneg (x 0)], by norm_num⟩

private lemma hasFDerivAt_coord0 (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).hasFDerivAt

private lemma spatialPartial_benchmarkTKEField_zero (y : Fin 3 → ℝ) :
    spatialPartial benchmarkTKEField 0 y = -2 * y 0 := by
  have hSub := (hasFDerivAt_const (2 : ℝ) y).sub
    ((hasFDerivAt_coord0 y).mul (hasFDerivAt_coord0 y))
  have hFun :
      benchmarkTKEField = ((fun _ : Fin 3 → ℝ ↦ (2 : ℝ)) - (fun z ↦ z 0) * fun z ↦ z 0) := by
    ext z; simp [benchmarkTKEField, sq]
  rw [spatialPartial_def, hFun, hSub.fderiv]; simp; ring

/-- Exact diffusive-flux divergence `∑ j, ∂/∂x_j ((μt / σk) ∂k/∂x_j) = -2 * μt / σk` of
`benchmarkTKEField` at `x = 0` for constant viscosity `μt` and Prandtl number `σk`. -/
theorem diffusiveFluxDiv_benchmarkTKEField_at_zero (μt σk : ℝ) :
    (∑ j : Fin 3,
      spatialPartial (fun y ↦ (μt / σk) * spatialPartial benchmarkTKEField j y) j 0) =
      -2 * μt / σk := by
  rw [Fin.sum_univ_three]
  have h0 : spatialPartial (fun y ↦ (μt / σk) * spatialPartial benchmarkTKEField 0 y) 0 0 =
      -2 * μt / σk := by
    have hFun : (fun y : Fin 3 → ℝ ↦ (μt / σk) * spatialPartial benchmarkTKEField 0 y) =
        fun y : Fin 3 → ℝ ↦ (-2 * (μt / σk)) * y 0 := by
      ext y; rw [spatialPartial_benchmarkTKEField_zero]; ring
    rw [hFun, spatialPartial_def, ((hasFDerivAt_coord0 0).const_mul (-2 * (μt / σk))).fderiv]
    simp; ring
  have h1 : spatialPartial (fun y ↦ (μt / σk) * spatialPartial benchmarkTKEField 1 y) 1 0 = 0 := by
    have hP1 : ∀ y, spatialPartial benchmarkTKEField 1 y = 0 := fun y ↦
      spatialPartial_eq_zero_of_line_const fun s ↦ by simp [benchmarkTKEField]
    simp_rw [hP1, mul_zero, spatialPartial_const]
  have h2 : spatialPartial (fun y ↦ (μt / σk) * spatialPartial benchmarkTKEField 2 y) 2 0 = 0 := by
    have hP2 : ∀ y, spatialPartial benchmarkTKEField 2 y = 0 := fun y ↦
      spatialPartial_eq_zero_of_line_const fun s ↦ by simp [benchmarkTKEField]
    simp_rw [hP2, mul_zero, spatialPartial_const]
  linarith

/-- Anti-diffusive sign reversal at a local TKE maximum (`x = 0`): for positive physical parameters
(including standard air `ρ = 1.225` with `launderSpaldingConstants`), diffusive-flux divergence is
strictly positive under `eddyViscosityPaper` and strictly negative under `eddyViscosity`. -/
theorem eddyViscosityPaper_antidiffusive_at_max {ρ cMu σk k eps : ℝ}
    (hρ : 0 < ρ) (hcMu : 0 < cMu) (hσk : 0 < σk) (hk : 0 < k) (heps : 0 < eps) :
    0 < (∑ j : Fin 3,
      spatialPartial
        (fun y ↦ (eddyViscosityPaper ρ cMu k eps / σk) * spatialPartial benchmarkTKEField j y)
        j 0) ∧
      (∑ j : Fin 3,
        spatialPartial
          (fun y ↦ (eddyViscosity ρ cMu k eps / σk) * spatialPartial benchmarkTKEField j y)
          j 0) < 0 ∧
      eddyViscosityPaper (1225 / 1000) launderSpaldingConstants.cMu 1 1 < 0 := by
  rw [diffusiveFluxDiv_benchmarkTKEField_at_zero, diffusiveFluxDiv_benchmarkTKEField_at_zero]
  have hNeg := eddyViscosityPaper_neg hρ hcMu hk heps
  have hPos := eddyViscosity_pos hρ hcMu hk heps
  refine ⟨div_pos (by linarith) hσk, div_neg_of_neg_of_pos (by linarith) hσk, ?_⟩
  norm_num [eddyViscosityPaper, launderSpaldingConstants]

/-- Classical solution predicate on `I ⊆ ℝ` for the standard Launder--Spalding $k$-$\epsilon$
transport equations with positive `k` and `eps`, using `eddyViscosity` and
`turbulenceProduction`. -/
def IsKEpsilonSolutionOn (I : Set ℝ) (ρ : ℝ) (c : KEpsilonConstants)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (reynoldsStress : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (k eps : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x : Fin 3 → ℝ, 0 < k t x ∧ 0 < eps t x) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ,
      DifferentiableAt ℝ (fun s ↦ k s x) t ∧ DifferentiableAt ℝ (fun s ↦ eps s x) t) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ (k t) x ∧ DifferentiableAt ℝ (eps t) x) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ, ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y i) x) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ, ∀ j : Fin 3,
      DifferentiableAt ℝ
        (fun y ↦ (eddyViscosity ρ c.cMu (k t y) (eps t y) / c.σk) *
          spatialPartial (k t) j y) x ∧
      DifferentiableAt ℝ
        (fun y ↦ (eddyViscosity ρ c.cMu (k t y) (eps t y) / c.σEps) *
          spatialPartial (eps t) j y) x) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ,
      ρ * deriv (fun s ↦ k s x) t +
        ρ * (∑ i : Fin 3, spatialPartial (fun y ↦ u t y i * k t y) i x) =
      (∑ j : Fin 3, spatialPartial
        (fun y ↦ (eddyViscosity ρ c.cMu (k t y) (eps t y) / c.σk) *
          spatialPartial (k t) j y) j x) +
        turbulenceProduction ρ (u t) (reynoldsStress t) x - ρ * eps t x) ∧
    (∀ t ∈ I, ∀ x : Fin 3 → ℝ,
      ρ * deriv (fun s ↦ eps s x) t +
        ρ * (∑ i : Fin 3, spatialPartial (fun y ↦ u t y i * eps t y) i x) =
      (∑ j : Fin 3, spatialPartial
        (fun y ↦ (eddyViscosity ρ c.cMu (k t y) (eps t y) / c.σEps) *
          spatialPartial (eps t) j y) j x) +
        c.c1Eps * (eps t x / k t x) * turbulenceProduction ρ (u t) (reynoldsStress t) x -
        c.c2Eps * (eps t x ^ 2 / k t x) * ρ)

/-- Forward-time (`t > 0`) classical solution predicate for the $k$-$\epsilon$ equations. -/
def IsKEpsilonSolution (ρ : ℝ) (c : KEpsilonConstants)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (reynoldsStress : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (k eps : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  IsKEpsilonSolutionOn (Set.Ioi 0) ρ c u reynoldsStress k eps

theorem isKEpsilonSolution_def (ρ : ℝ) (c : KEpsilonConstants)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (reynoldsStress : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (k eps : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsKEpsilonSolution ρ c u reynoldsStress k eps =
      IsKEpsilonSolutionOn (Set.Ioi 0) ρ c u reynoldsStress k eps := by rfl

/-- Restriction of `IsKEpsilonSolutionOn` to `I₁ ⊆ I₂`. -/
theorem IsKEpsilonSolutionOn.mono {I₁ I₂ : Set ℝ} (hSub : I₁ ⊆ I₂) {ρ : ℝ}
    {c : KEpsilonConstants} {u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {reynoldsStress : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {k eps : ℝ → (Fin 3 → ℝ) → ℝ}
    (hSol : IsKEpsilonSolutionOn I₂ ρ c u reynoldsStress k eps) :
    IsKEpsilonSolutionOn I₁ ρ c u reynoldsStress k eps := by
  rcases hSol with ⟨hPos, hDt, hDx, hUx, hFlux, hEqK, hEqEps⟩
  exact ⟨fun t ht ↦ hPos t (hSub ht), fun t ht ↦ hDt t (hSub ht),
    fun t ht ↦ hDx t (hSub ht), fun t ht ↦ hUx t (hSub ht),
    fun t ht ↦ hFlux t (hSub ht), fun t ht ↦ hEqK t (hSub ht),
    fun t ht ↦ hEqEps t (hSub ht)⟩

/-- Power-law decaying turbulent kinetic energy `(1 + t)^(-25 / 23)` on `t > -1`. -/
noncomputable def homogeneousKDecay (t : ℝ) : ℝ := (1 + t) ^ (-(25 / 23 : ℝ))

/-- Power-law decaying dissipation rate `(25 / 23) * (1 + t)^(-48 / 23)` on `t > -1`. -/
noncomputable def homogeneousEpsDecay (t : ℝ) : ℝ :=
  (25 / 23 : ℝ) * (1 + t) ^ (-(48 / 23 : ℝ))

/-- Isotropic Reynolds stress tensor `(2 / 3) k I_3` whose half-trace recovers `k`. -/
noncomputable def isotropicReynoldsStress (kVal : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun _ : Fin 3 ↦ (2 / 3 : ℝ) * kVal)

/-- Half the trace of `isotropicReynoldsStress kVal` equals `kVal`. -/
theorem half_trace_isotropicReynoldsStress (kVal : ℝ) :
    (1 / 2 : ℝ) * Matrix.trace (isotropicReynoldsStress kVal) = kVal := by
  simp [isotropicReynoldsStress, Matrix.trace]; ring

private lemma hasDerivAt_homogeneousKDecay {t : ℝ} (ht : -1 < t) :
    HasDerivAt homogeneousKDecay (-homogeneousEpsDecay t) t := by
  have hPos : 0 < 1 + t := by linarith
  have hBase : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  refine (hBase.rpow_const (Or.inl hPos.ne')).congr_deriv ?_
  rw [show (-(25 / 23 : ℝ)) - 1 = -(48 / 23 : ℝ) by norm_num, homogeneousEpsDecay]; ring

private lemma hasDerivAt_homogeneousEpsDecay {t : ℝ} (ht : -1 < t) :
    HasDerivAt homogeneousEpsDecay
      (-launderSpaldingConstants.c2Eps * (homogeneousEpsDecay t ^ 2 / homogeneousKDecay t)) t := by
  have hPos : 0 < 1 + t := by linarith
  have hBase : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  refine ((hBase.rpow_const (Or.inl hPos.ne')).const_mul (25 / 23 : ℝ)).congr_deriv ?_
  rw [launderSpaldingConstants_c2Eps, homogeneousEpsDecay, homogeneousKDecay]
  have hSq : ((1 + t) ^ (-(48 / 23 : ℝ))) ^ 2 = (1 + t) ^ (-(96 / 23 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hPos.le]; norm_num
  have hDiv : (1 + t) ^ (-(96 / 23 : ℝ)) / (1 + t) ^ (-(25 / 23 : ℝ)) =
      (1 + t) ^ (-(71 / 23 : ℝ)) := by rw [← Real.rpow_sub hPos]; norm_num
  rw [show (-(48 / 23 : ℝ)) - 1 = -(71 / 23 : ℝ) by norm_num, mul_pow, mul_div_assoc, hSq, hDiv]
  ring

/-- Joint classical solution witness for the coupled 3D incompressible RANS and Launder--Spalding
$k$-$\epsilon$ PDEs on `t > -1` and `t > 0`, with strictly positive `k`, `ε`, and `eddyViscosity`
whenever `0 < ρ`. -/
theorem isRANSSolution_and_isKEpsilonSolution_homogeneousDecay {ρ : ℝ} (hρ : 0 < ρ)
    (μ uInf : ℝ) :
    (∀ t ∈ Set.Ioi (-1 : ℝ),
      0 < homogeneousKDecay t ∧ 0 < homogeneousEpsDecay t ∧
        0 < eddyViscosity ρ launderSpaldingConstants.cMu
          (homogeneousKDecay t) (homogeneousEpsDecay t)) ∧
      IsRANSSolutionOn (Set.Ioi (-1 : ℝ)) ρ μ
        (fun _ _ ↦ ![uInf, 0, 0]) (fun _ _ ↦ 0)
        (fun t _ ↦ isotropicReynoldsStress (homogeneousKDecay t)) (fun _ _ ↦ 0) ∧
      IsKEpsilonSolutionOn (Set.Ioi (-1 : ℝ)) ρ launderSpaldingConstants
        (fun _ _ ↦ ![uInf, 0, 0])
        (fun t _ ↦ isotropicReynoldsStress (homogeneousKDecay t))
        (fun t _ ↦ homogeneousKDecay t) (fun t _ ↦ homogeneousEpsDecay t) ∧
      IsRANSSolution ρ μ
        (fun _ _ ↦ ![uInf, 0, 0]) (fun _ _ ↦ 0)
        (fun t _ ↦ isotropicReynoldsStress (homogeneousKDecay t)) (fun _ _ ↦ 0) ∧
      IsKEpsilonSolution ρ launderSpaldingConstants
        (fun _ _ ↦ ![uInf, 0, 0])
        (fun t _ ↦ isotropicReynoldsStress (homogeneousKDecay t))
        (fun t _ ↦ homogeneousKDecay t) (fun t _ ↦ homogeneousEpsDecay t) := by
  have hPos : ∀ t ∈ Set.Ioi (-1 : ℝ),
      0 < homogeneousKDecay t ∧ 0 < homogeneousEpsDecay t ∧
        0 < eddyViscosity ρ launderSpaldingConstants.cMu
          (homogeneousKDecay t) (homogeneousEpsDecay t) := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
    have hk : 0 < homogeneousKDecay t := Real.rpow_pos_of_pos h1t _
    have heps : 0 < homogeneousEpsDecay t := mul_pos (by norm_num) (Real.rpow_pos_of_pos h1t _)
    exact ⟨hk, heps, eddyViscosity_pos hρ (by norm_num [launderSpaldingConstants]) hk heps⟩
  have hRANS : IsRANSSolutionOn (Set.Ioi (-1 : ℝ)) ρ μ (fun _ _ ↦ ![uInf, 0, 0]) (fun _ _ ↦ 0)
      (fun t _ ↦ isotropicReynoldsStress (homogeneousKDecay t)) (fun _ _ ↦ 0) := by
    refine ⟨fun _ _ _ _ ↦ differentiableAt_const _, fun _ _ _ _ ↦ differentiableAt_const _,
      fun _ _ _ ↦ differentiableAt_const _, ?_, fun _ _ _ ↦ by simp [spatialDiv],
      fun _ _ _ _ ↦ by simp [deriv_const]⟩
    intro _ _ _ _ _; simp only [spatialPartial_const, add_zero, mul_zero, zero_sub]
    exact differentiableAt_const _
  have hKEps : IsKEpsilonSolutionOn (Set.Ioi (-1 : ℝ)) ρ launderSpaldingConstants
      (fun _ _ ↦ ![uInf, 0, 0]) (fun t _ ↦ isotropicReynoldsStress (homogeneousKDecay t))
      (fun t _ ↦ homogeneousKDecay t) (fun t _ ↦ homogeneousEpsDecay t) := by
    refine ⟨fun t ht _ ↦ ⟨(hPos t ht).1, (hPos t ht).2.1⟩,
      fun t ht _ ↦ ⟨(hasDerivAt_homogeneousKDecay ht).differentiableAt,
        (hasDerivAt_homogeneousEpsDecay ht).differentiableAt⟩,
      fun _ _ _ ↦ ⟨differentiableAt_const _, differentiableAt_const _⟩,
      fun _ _ _ _ ↦ differentiableAt_const _, ?_, ?_, ?_⟩
    · intro _ _ _ _; simp only [spatialPartial_const, mul_zero]
      exact ⟨differentiableAt_const _, differentiableAt_const _⟩
    · intro t ht _; rw [(hasDerivAt_homogeneousKDecay ht).deriv]
      simp only [spatialPartial_const, Finset.sum_const_zero, mul_zero, add_zero,
        turbulenceProduction]; ring
    · intro t ht _; rw [(hasDerivAt_homogeneousEpsDecay ht).deriv]
      simp only [spatialPartial_const, Finset.sum_const_zero, mul_zero, add_zero,
        turbulenceProduction]; ring
  have hSub : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (-1 : ℝ) := Set.Ioi_subset_Ioi (by norm_num)
  exact ⟨hPos, hRANS, hKEps, hRANS.mono hSub, hKEps.mono hSub⟩

/-! ### Goldstein Actuator-Disk Volumetric Forces and One-Dimensional Momentum Theory -/

/-- Normalized annular radial coordinate `r* = (r / rP - rH / rP) / (1 - rH / rP)`. -/
noncomputable def admNormalizedRadius (r rH rP : ℝ) : ℝ := (r / rP - rH / rP) / (1 - rH / rP)

theorem admNormalizedRadius_def (r rH rP : ℝ) :
    admNormalizedRadius r rH rP = (r / rP - rH / rP) / (1 - rH / rP) := by rfl

/-- Simplified affine form `admNormalizedRadius r rH rP = (r - rH) / (rP - rH)` for `rP ≠ 0`. -/
theorem admNormalizedRadius_eq_sub_div (r rH : ℝ) {rP : ℝ} (hrP : rP ≠ 0) :
    admNormalizedRadius r rH rP = (r - rH) / (rP - rH) := by
  by_cases hEq : rH = rP
  · subst hEq; rw [admNormalizedRadius_def, div_self hrP, sub_self, div_zero, sub_self, div_zero]
  · have hDen : 1 - rH / rP ≠ 0 := fun h0 ↦ hEq ((div_eq_one_iff_eq hrP).mp (by linarith))
    rw [admNormalizedRadius_def]; field_simp

/-- Goldstein axial thrust scale factor
`A_x = (105 / 8) * T / (π * Δ * (3 * rH + 4 * rP) * (rP - rH))`. -/
noncomputable def goldsteinThrustScale (T Δ rH rP : ℝ) : ℝ :=
  (105 / 8) * T / (Real.pi * Δ * (3 * rH + 4 * rP) * (rP - rH))

theorem goldsteinThrustScale_def (T Δ rH rP : ℝ) :
    goldsteinThrustScale T Δ rH rP =
      (105 / 8) * T / (Real.pi * Δ * (3 * rH + 4 * rP) * (rP - rH)) := by rfl

/-- Goldstein axial volumetric force density `f_{ix}(r) = A_x * r* * √(1 - r*)`. -/
noncomputable def goldsteinAxialForce (T Δ rH rP r : ℝ) : ℝ :=
  let rStar := admNormalizedRadius r rH rP
  goldsteinThrustScale T Δ rH rP * rStar * √(1 - rStar)

theorem goldsteinAxialForce_def (T Δ rH rP r : ℝ) :
    goldsteinAxialForce T Δ rH rP r =
      goldsteinThrustScale T Δ rH rP * admNormalizedRadius r rH rP *
        √(1 - admNormalizedRadius r rH rP) := by rfl

/-- Printed Goldstein torque scale factor with transposed radial weights `(3 * rP + 4 * rH)`. -/
noncomputable def goldsteinTorqueScalePaper (Q Δ rH rP : ℝ) : ℝ :=
  (105 / 8) * Q / (Real.pi * Δ * rP * (3 * rP + 4 * rH) * (rP - rH))

theorem goldsteinTorqueScalePaper_def (Q Δ rH rP : ℝ) :
    goldsteinTorqueScalePaper Q Δ rH rP =
      (105 / 8) * Q / (Real.pi * Δ * rP * (3 * rP + 4 * rH) * (rP - rH)) := by rfl

/-- Torque-conserving Goldstein torque scale factor with `(3 * rH + 4 * rP)`. -/
noncomputable def goldsteinTorqueScale (Q Δ rH rP : ℝ) : ℝ :=
  (105 / 8) * Q / (Real.pi * Δ * rP * (3 * rH + 4 * rP) * (rP - rH))

theorem goldsteinTorqueScale_def (Q Δ rH rP : ℝ) :
    goldsteinTorqueScale Q Δ rH rP =
      (105 / 8) * Q / (Real.pi * Δ * rP * (3 * rH + 4 * rP) * (rP - rH)) := by rfl

/-- Tangential volumetric force density `f_{iθ}(r)` using `goldsteinTorqueScalePaper`. -/
noncomputable def goldsteinTangentialForcePaper (Q Δ rH rP r : ℝ) : ℝ :=
  let rStar := admNormalizedRadius r rH rP
  goldsteinTorqueScalePaper Q Δ rH rP * (rStar * √(1 - rStar)) /
    (rStar * (1 - rH / rP) + rH / rP)

theorem goldsteinTangentialForcePaper_def (Q Δ rH rP r : ℝ) :
    goldsteinTangentialForcePaper Q Δ rH rP r =
      goldsteinTorqueScalePaper Q Δ rH rP *
        (admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP)) /
        (admNormalizedRadius r rH rP * (1 - rH / rP) + rH / rP) := by rfl

/-- Torque-conserving Goldstein tangential volumetric force density
`f_{iθ}(r) = A_θ * (r* * √(1 - r*)) / (r* * (1 - rH / rP) + rH / rP)`. -/
noncomputable def goldsteinTangentialForce (Q Δ rH rP r : ℝ) : ℝ :=
  let rStar := admNormalizedRadius r rH rP
  goldsteinTorqueScale Q Δ rH rP * (rStar * √(1 - rStar)) /
    (rStar * (1 - rH / rP) + rH / rP)

theorem goldsteinTangentialForce_def (Q Δ rH rP r : ℝ) :
    goldsteinTangentialForce Q Δ rH rP r =
      goldsteinTorqueScale Q Δ rH rP *
        (admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP)) /
        (admNormalizedRadius r rH rP * (1 - rH / rP) + rH / rP) := by rfl

/-- Total axial thrust `2 * π * Δ * ∫ r in rH..rP, fx r * r` integrated over an annular disk. -/
noncomputable def annularDiskThrust (Δ rH rP : ℝ) (fx : ℝ → ℝ) : ℝ :=
  2 * Real.pi * Δ * ∫ r in rH..rP, fx r * r

theorem annularDiskThrust_def (Δ rH rP : ℝ) (fx : ℝ → ℝ) :
    annularDiskThrust Δ rH rP fx = 2 * Real.pi * Δ * ∫ r in rH..rP, fx r * r := by rfl

/-- Total aerodynamic torque `2 * π * Δ * ∫ r in rH..rP, r * fθ r * r` over an annular disk. -/
noncomputable def annularDiskTorque (Δ rH rP : ℝ) (fθ : ℝ → ℝ) : ℝ :=
  2 * Real.pi * Δ * ∫ r in rH..rP, r * fθ r * r

theorem annularDiskTorque_def (Δ rH rP : ℝ) (fθ : ℝ → ℝ) :
    annularDiskTorque Δ rH rP fθ = 2 * Real.pi * Δ * ∫ r in rH..rP, r * fθ r * r := by rfl

private noncomputable def goldsteinMomentPrimitive (rH rP r : ℝ) : ℝ :=
  let h := rP - rH
  let u := (rP - r) / h
  (-(2 / 3 : ℝ) * h * rP * u + (2 / 5 : ℝ) * h * (rP + h) * u ^ 2 -
      (2 / 7 : ℝ) * h ^ 2 * u ^ 3) * √u

/-- Exact evaluation `∫ r in rH..rP, r* * √(1 - r*) * r = (4 / 105) * (3 * rH + 4 * rP) * (rP - rH)`
for `0 ≤ rH` and `rH < rP`. -/
theorem integral_admNormalizedRadius_moment {rH rP : ℝ} (hrH : 0 ≤ rH) (hr : rH < rP) :
    (∫ r in rH..rP,
      admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP) * r) =
      (4 / 105 : ℝ) * (3 * rH + 4 * rP) * (rP - rH) := by
  have hrP : 0 < rP := hrH.trans_lt hr
  have hh : 0 < rP - rH := sub_pos.mpr hr
  have hContPrim : ContinuousOn (goldsteinMomentPrimitive rH rP) (Set.Icc rH rP) := by
    unfold goldsteinMomentPrimitive; fun_prop
  have hContInt : Continuous
      (fun r : ℝ ↦ admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP) * r) := by
    unfold admNormalizedRadius; fun_prop
  have hDeriv : ∀ r ∈ Set.Ioo rH rP, HasDerivAt (goldsteinMomentPrimitive rH rP)
      (admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP) * r) r := by
    intro r ⟨_, hr2⟩
    set h := rP - rH
    set u : ℝ → ℝ := fun s ↦ (rP - s) / h
    set ur := u r
    have huPos : 0 < ur := div_pos (sub_pos.mpr hr2) hh
    have huDeriv : HasDerivAt u (-1 / h) r :=
      (((hasDerivAt_const r rP).sub (hasDerivAt_id r)).div_const h).congr_deriv (by ring)
    set poly : ℝ → ℝ := fun w ↦
      -(2 / 3 : ℝ) * h * rP * w + (2 / 5 : ℝ) * h * (rP + h) * w ^ 2 - (2 / 7 : ℝ) * h ^ 2 * w ^ 3
    have hPolyDeriv : HasDerivAt (fun s ↦ poly (u s))
        ((-(2 / 3 : ℝ) * h * rP + (4 / 5 : ℝ) * h * (rP + h) * ur -
            (6 / 7 : ℝ) * h ^ 2 * ur ^ 2) * (-1 / h)) r :=
      (((huDeriv.const_mul (-(2 / 3 : ℝ) * h * rP)).add
        ((huDeriv.pow 2).const_mul ((2 / 5 : ℝ) * h * (rP + h)))).sub
          ((huDeriv.pow 3).const_mul ((2 / 7 : ℝ) * h ^ 2))).congr_deriv (by push_cast; ring)
    have hProd := hPolyDeriv.mul (HasDerivAt.sqrt huDeriv huPos.ne')
    change HasDerivAt (fun s ↦ poly (u s) * √(u s)) _ r
    refine hProd.congr_deriv ?_
    have hRHS : admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP) * r =
        (1 - ur) * √ur * (rP - h * ur) := by
      have hNorm : admNormalizedRadius r rH rP = 1 - ur := by
        rw [admNormalizedRadius_eq_sub_div r rH hrP.ne']
        simp only [ur, u, h]; field_simp [hh.ne']; ring
      have hrEq : r = rP - h * ur := by simp only [ur, u]; field_simp [hh.ne']; ring
      rw [hNorm, show 1 - (1 - ur) = ur by ring]
      exact congrArg ((1 - ur) * √ur * ·) hrEq
    rw [hRHS]; simp only [poly, ur]
    have hSqrtSq : √(u r) * √(u r) = u r := Real.mul_self_sqrt huPos.le
    have hSqrtNe : √(u r) ≠ 0 := (Real.sqrt_pos.mpr huPos).ne'
    field_simp [hh.ne', hSqrtNe]; rw [sq (√(u r)), hSqrtSq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hContPrim hDeriv
    (hContInt.intervalIntegrable rH rP)]
  simp only [goldsteinMomentPrimitive, sub_self, zero_div, Real.sqrt_zero, mul_zero, zero_sub]
  rw [div_self hh.ne', Real.sqrt_one]; ring

/-- Exact thrust conservation for `goldsteinAxialForce`: integrating `2 π r Δ f_{ix}(r)` over
`[rH, rP]` recovers `T` whenever `0 ≤ rH < rP` and `0 < Δ`. -/
theorem annularDiskThrust_goldsteinAxialForce (T : ℝ) {Δ rH rP : ℝ}
    (hrH : 0 ≤ rH) (hr : rH < rP) (hΔ : 0 < Δ) :
    annularDiskThrust Δ rH rP (goldsteinAxialForce T Δ rH rP) = T := by
  have hh : rP - rH ≠ 0 := (sub_pos.mpr hr).ne'
  have hRad : 3 * rH + 4 * rP ≠ 0 := by linarith
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [annularDiskThrust_def]
  have hRewrite : (fun r ↦ goldsteinAxialForce T Δ rH rP r * r) =
      fun r ↦ goldsteinThrustScale T Δ rH rP *
        (admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP) * r) := by
    ext r; rw [goldsteinAxialForce_def]; ring
  rw [hRewrite, intervalIntegral.integral_const_mul,
    integral_admNormalizedRadius_moment hrH hr, goldsteinThrustScale_def]
  field_simp [hΔ.ne']; ring

private lemma tangential_torque_integrand_eq (Aθ : ℝ) {rH rP : ℝ} (hrH : 0 ≤ rH)
    (hr : rH < rP) (r : ℝ) :
    r * (Aθ * (admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP)) /
        (admNormalizedRadius r rH rP * (1 - rH / rP) + rH / rP)) * r =
      Aθ * rP * (admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP) * r) := by
  have hrP : 0 < rP := hrH.trans_lt hr
  have hDenNe : 1 - rH / rP ≠ 0 := fun h0 ↦ hr.ne ((div_eq_one_iff_eq hrP.ne').mp (by linarith))
  rw [show admNormalizedRadius r rH rP * (1 - rH / rP) + rH / rP = r / rP by
    rw [admNormalizedRadius_def, div_mul_cancel₀ _ hDenNe]; ring]
  by_cases hr0 : r = 0
  · subst hr0; ring
  · field_simp [hrP.ne', hr0]

/-- Exact annular torque integral for `goldsteinTangentialForcePaper`: integrating
`2 π r Δ (r f_{iθ,paper}(r))` over `[rH, rP]` gives `Q * (3 * rH + 4 * rP) / (3 * rP + 4 * rH)`. -/
theorem annularDiskTorque_goldsteinTangentialForcePaper (Q : ℝ) {Δ rH rP : ℝ}
    (hrH : 0 ≤ rH) (hr : rH < rP) (hΔ : 0 < Δ) :
    annularDiskTorque Δ rH rP (goldsteinTangentialForcePaper Q Δ rH rP) =
      Q * (3 * rH + 4 * rP) / (3 * rP + 4 * rH) := by
  have hrP : 0 < rP := hrH.trans_lt hr
  have hh : rP - rH ≠ 0 := (sub_pos.mpr hr).ne'
  have hDenPaper : 3 * rP + 4 * rH ≠ 0 := by linarith
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [annularDiskTorque_def]
  have hRewrite : (fun r ↦ r * goldsteinTangentialForcePaper Q Δ rH rP r * r) =
      fun r ↦ (goldsteinTorqueScalePaper Q Δ rH rP * rP) *
        (admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP) * r) := by
    ext r; rw [goldsteinTangentialForcePaper_def, tangential_torque_integrand_eq _ hrH hr]
  rw [hRewrite, intervalIntegral.integral_const_mul,
    integral_admNormalizedRadius_moment hrH hr, goldsteinTorqueScalePaper_def]
  field_simp [hΔ.ne', hrP.ne']; ring

/-- For every nondegenerate rotor annulus (`0 ≤ rH`, `rH < rP`, `0 < Δ`) and `Q ≠ 0`,
`goldsteinTangentialForcePaper` fails to integrate to `Q`; at `rH = 1`, `rP = 2`, `Δ = 1`,
`Q = 1`, its integrated torque equals `11 / 10 ≠ 1`. -/
theorem annularDiskTorque_goldsteinTangentialForcePaper_ne {Q Δ rH rP : ℝ}
    (hrH : 0 ≤ rH) (hr : rH < rP) (hΔ : 0 < Δ) (hQ : Q ≠ 0) :
    annularDiskTorque Δ rH rP (goldsteinTangentialForcePaper Q Δ rH rP) ≠ Q ∧
      annularDiskTorque 1 1 2 (goldsteinTangentialForcePaper 1 1 1 2) = 11 / 10 := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · rw [annularDiskTorque_goldsteinTangentialForcePaper Q hrH hr hΔ] at hEq
    have hDenPos : 0 < 3 * rP + 4 * rH := by linarith
    have hLin := mul_left_cancel₀ hQ ((div_eq_iff hDenPos.ne').mp hEq)
    linarith
  · rw [annularDiskTorque_goldsteinTangentialForcePaper 1 (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- Exact torque conservation for `goldsteinTangentialForce`: integrating `2 π r Δ (r f_{iθ}(r))`
over `[rH, rP]` recovers `Q` whenever `0 ≤ rH < rP` and `0 < Δ`. -/
theorem annularDiskTorque_goldsteinTangentialForce (Q : ℝ) {Δ rH rP : ℝ}
    (hrH : 0 ≤ rH) (hr : rH < rP) (hΔ : 0 < Δ) :
    annularDiskTorque Δ rH rP (goldsteinTangentialForce Q Δ rH rP) = Q := by
  have hrP : 0 < rP := hrH.trans_lt hr
  have hh : rP - rH ≠ 0 := (sub_pos.mpr hr).ne'
  have hRad : 3 * rH + 4 * rP ≠ 0 := by linarith
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [annularDiskTorque_def]
  have hRewrite : (fun r ↦ r * goldsteinTangentialForce Q Δ rH rP r * r) =
      fun r ↦ (goldsteinTorqueScale Q Δ rH rP * rP) *
        (admNormalizedRadius r rH rP * √(1 - admNormalizedRadius r rH rP) * r) := by
    ext r; rw [goldsteinTangentialForce_def, tangential_torque_integrand_eq _ hrH hr]
  rw [hRewrite, intervalIntegral.integral_const_mul,
    integral_admNormalizedRadius_moment hrH hr, goldsteinTorqueScale_def]
  field_simp [hΔ.ne', hrP.ne']; ring

/-- One-dimensional actuator-disk averaged velocity `U_D = uInf * (1 - a)`. -/
def admDiskVelocity (uInf a : ℝ) : ℝ := uInf * (1 - a)

theorem admDiskVelocity_def (uInf a : ℝ) : admDiskVelocity uInf a = uInf * (1 - a) := by rfl

/-- Dimensionless thrust coefficient `C_T = T / ((1 / 2) * ρ * uInf^2 * aD)`. -/
noncomputable def admThrustCoeffFromForce (T ρ uInf aD : ℝ) : ℝ :=
  T / ((1 / 2) * ρ * uInf ^ 2 * aD)

theorem admThrustCoeffFromForce_def (T ρ uInf aD : ℝ) :
    admThrustCoeffFromForce T ρ uInf aD = T / ((1 / 2) * ρ * uInf ^ 2 * aD) := by rfl

/-- Equivalence between `admThrustCoeffFromForce T ρ uInf aD = cT` and
`T = (1 / 2) * ρ * uInf^2 * aD * cT` for nonzero `ρ`, `uInf`, and `aD`. -/
theorem admThrustCoeffFromForce_eq_iff {T ρ uInf aD cT : ℝ}
    (hρ : ρ ≠ 0) (huInf : uInf ≠ 0) (haD : aD ≠ 0) :
    admThrustCoeffFromForce T ρ uInf aD = cT ↔ T = (1 / 2) * ρ * uInf ^ 2 * aD * cT := by
  rw [admThrustCoeffFromForce_def,
    div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hρ) (pow_ne_zero 2 huInf)) haD)]
  ring_nf

/-- One-dimensional momentum-theory thrust coefficient `C_T(a) = 4 * a * (1 - a)`. -/
def admThrustCoeff (a : ℝ) : ℝ := 4 * a * (1 - a)

theorem admThrustCoeff_def (a : ℝ) : admThrustCoeff a = 4 * a * (1 - a) := by rfl

/-- Axial induction factor `a(C_T) = (1 / 2) * (1 - √(1 - C_T))` on the lower branch `a ≤ 1 / 2`. -/
noncomputable def admAxialInduction (cT : ℝ) : ℝ := (1 / 2) * (1 - √(1 - cT))

theorem admAxialInduction_def (cT : ℝ) : admAxialInduction cT = (1 / 2) * (1 - √(1 - cT)) := by
  rfl

/-- Universal upper bound `admThrustCoeff a ≤ 1` for all real `a`. -/
theorem admThrustCoeff_le_one (a : ℝ) : admThrustCoeff a ≤ 1 := by
  rw [admThrustCoeff_def]; nlinarith [sq_nonneg (1 - 2 * a)]

/-- Left inverse `admAxialInduction (admThrustCoeff a) = a` for `a ≤ 1 / 2`. -/
theorem admAxialInduction_admThrustCoeff {a : ℝ} (ha : a ≤ 1 / 2) :
    admAxialInduction (admThrustCoeff a) = a := by
  rw [admAxialInduction_def, admThrustCoeff_def,
    show 1 - 4 * a * (1 - a) = (1 - 2 * a) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring

/-- Right inverse `admThrustCoeff (admAxialInduction cT) = cT` for `cT ≤ 1`. -/
theorem admThrustCoeff_admAxialInduction {cT : ℝ} (hcT : cT ≤ 1) :
    admThrustCoeff (admAxialInduction cT) = cT := by
  rw [admThrustCoeff_def, admAxialInduction_def]
  have hSq : √(1 - cT) ^ 2 = 1 - cT := Real.sq_sqrt (by linarith)
  nlinarith

/-- Sharp branch equivalence `admThrustCoeff a = cT ↔ a = admAxialInduction cT` on `a ≤ 1 / 2` and
`cT ≤ 1`. -/
theorem admThrustCoeff_eq_iff {a cT : ℝ} (ha : a ≤ 1 / 2) (hcT : cT ≤ 1) :
    admThrustCoeff a = cT ↔ a = admAxialInduction cT :=
  ⟨fun hEq ↦ by rw [← hEq, admAxialInduction_admThrustCoeff ha],
    fun hEq ↦ by rw [hEq, admThrustCoeff_admAxialInduction hcT]⟩

/-- Bijection equivalence between `a ∈ [0, 1 / 2]` satisfying `C_T = 4a(1 - a)` and `cT ∈ [0, 1]`
satisfying `a = (1 - √(1 - cT)) / 2`. -/
theorem admThrustCoeff_mem_Icc_iff {a cT : ℝ} :
    a ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ admThrustCoeff a = cT ↔
      cT ∈ Set.Icc (0 : ℝ) 1 ∧ a = admAxialInduction cT := by
  refine ⟨fun ⟨⟨ha0, haHalf⟩, hEq⟩ ↦
    ⟨⟨by rw [← hEq, admThrustCoeff_def]; nlinarith, hEq ▸ admThrustCoeff_le_one a⟩,
      (admThrustCoeff_eq_iff haHalf (hEq ▸ admThrustCoeff_le_one a)).mp hEq⟩,
    fun ⟨⟨hcT0, hcT1⟩, hEq⟩ ↦ ?_⟩
  have hSqrt0 : 0 ≤ √(1 - cT) := Real.sqrt_nonneg _
  have hSqrt1 : √(1 - cT) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith : 1 - cT ≤ 1)).trans_eq Real.sqrt_one
  exact ⟨⟨by rw [hEq, admAxialInduction_def]; linarith,
    by rw [hEq, admAxialInduction_def]; linarith⟩,
    by rw [hEq, admThrustCoeff_admAxialInduction hcT1]⟩

/-- Upper-branch sharpness witness: at `a = 3 / 4 > 1 / 2`, `admAxialInduction (admThrustCoeff a)`
evaluates to `1 / 4 ≠ 3 / 4`. -/
theorem admAxialInduction_admThrustCoeff_three_quarters :
    admAxialInduction (admThrustCoeff (3 / 4)) = 1 / 4 ∧
      admAxialInduction (admThrustCoeff (3 / 4)) ≠ 3 / 4 := by
  have hVal : admAxialInduction (admThrustCoeff (3 / 4)) = 1 / 4 := by
    rw [admThrustCoeff_def, admAxialInduction_def,
      show (1 : ℝ) - 4 * (3 / 4) * (1 - 3 / 4) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hVal, by rw [hVal]; norm_num⟩

/-- Predicted actuator-disk rotor power `∑ i, ⟪F i, U i⟫_ℝ` summed over `k` discrete cells. -/
noncomputable def admPredictedPower {k : ℕ}
    (F U : Fin k → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin k, inner ℝ (F i) (U i)

theorem admPredictedPower_def {k : ℕ} (F U : Fin k → EuclideanSpace ℝ (Fin 3)) :
    admPredictedPower F U = ∑ i : Fin k, inner ℝ (F i) (U i) := by rfl

/-- Additivity of `admPredictedPower` in the cell force vector field. -/
theorem admPredictedPower_add_left {k : ℕ}
    (F₁ F₂ U : Fin k → EuclideanSpace ℝ (Fin 3)) :
    admPredictedPower (F₁ + F₂) U = admPredictedPower F₁ U + admPredictedPower F₂ U := by
  simp [admPredictedPower, inner_add_left, Finset.sum_add_distrib]

/-- Scalar homogeneity of `admPredictedPower` in the cell force vector field. -/
theorem admPredictedPower_smul_left {k : ℕ} (c : ℝ)
    (F U : Fin k → EuclideanSpace ℝ (Fin 3)) :
    admPredictedPower (c • F) U = c * admPredictedPower F U := by
  simp [admPredictedPower, inner_smul_left, Finset.mul_sum]

/-- Cellwise Cauchy--Schwarz upper bound `|admPredictedPower F U| ≤ ∑ i, ‖F i‖ * ‖U i‖`. -/
theorem admPredictedPower_abs_le_sum_norm_mul {k : ℕ}
    (F U : Fin k → EuclideanSpace ℝ (Fin 3)) :
    |admPredictedPower F U| ≤ ∑ i : Fin k, ‖F i‖ * ‖U i‖ := by
  rw [admPredictedPower_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (F i) (U i))

end Papers.arxiv_2502_10778
