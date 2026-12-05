module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ShallowWater
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shallow Water and Arterial Blood Flow Mathematical Models (`arXiv:2512.02989v1`, Section 2)

Formalization of Section 2 of Tommaso Tenna (2025),
*Relaxation Schemes for Flows in Networks: Application to Shallow Water and Blood Flow Equations*
(`arXiv:2512.02989v1`), covering the 1D Saint-Venant shallow water system and the 1D arterial
blood flow conservation-law system.

## Main declarations

* `swState`, `swVel`, `swFlux`, `swJacobian`, `swEigval₁` (`swEigval₁_def`),
  `swEigval₂` (`swEigval₂_def`), `swEigvec₁` (`swEigvec₁_def`), `swEigvec₂` (`swEigvec₂_def`):
  shallow water conserved state, flux, Jacobian matrix (verified as Fréchet derivative via
  `swFlux_hasFDerivAt`), eigenvalues, and right eigenvectors.
* `IsSubcriticalSW`, `IsSupercriticalRightSW`, `froudeNumber`,
  `isSubcriticalSW_iff_eigvals`, `isSupercriticalRightSW_iff_eigvals`: fluvial and torrential
  regime characterizations.
* `bfPressure`, `bfIntegratedPressure`, `bfIntegratedPressure_eq_intervalIntegral`, `bfFlux`,
  `bfSource`, `bfJacobian`, `bfEigval₁`, `bfEigval₂`, `bfEigvec₁` (`bfEigvec₁_def`),
  `bfEigvec₂` (`bfEigvec₂_def`): arterial blood flow pressure constitutive law, integral pressure
  relation, conservative flux, viscous source, Jacobian Fréchet derivative (`bfFlux_hasFDerivAt`),
  and eigenstructure.
* `bfMoensKorteweg`, `IsSubcriticalBF`, `isSubcriticalBF_iff_eigvals`,
  `bfVelocityForm_of_conservation`, `counterexample_bfSaintVenant_pi_vs_p`: Moens–Korteweg wave
  speed, subcritical regime characterization, smooth reduction to velocity form with `p(a)/ρ`, and
  counterexample to using `π(a)/ρ`.

## Source correspondence

Formalizes Section 2 (`main_Tenna.tex:86-254`):
* `\label{shallow_system}`, `\label{flux_shallow}`: `swState`, `swFlux`, `swJacobian`,
  `swFlux_hasFDerivAt`, `swJacobian_mulVec_swEigvec₁`, `swJacobian_mulVec_swEigvec₂`.
* `\label{eq::chap4_subcritical_condition}` (SW): `IsSubcriticalSW`, `froudeNumber`,
  `isSubcriticalSW_iff_eigvals`, `isSupercriticalRightSW_iff_eigvals`.
* `\label{System_Arterial}`, `\label{eigenvectors_blood}`: `bfPressure`,
  `bfIntegratedPressure`, `bfIntegratedPressure_eq_intervalIntegral`, `bfFlux`, `bfSource`,
  `bfJacobian`, `bfFlux_hasFDerivAt`, `bfJacobian_mulVec_bfEigvec₁`,
  `bfJacobian_mulVec_bfEigvec₂`, `bfVelocityForm_of_conservation`.

## Formalization notes

* For supercritical shallow water (`main_Tenna.tex:148-152`), `|v| ≥ √(g h)` includes the
  critical case `|v| = √(g h)` (where one eigenvalue vanishes) and negative supercritical flow
  `v < -√(g h)` (where `λ₁ < λ₂ < 0`); `0 < λ₁ < λ₂` holds strictly iff `√(g h) < v`.
  Similarly, `main_Tenna.tex:154` writes `λ₁ = λ₂ = 0` for the critical case, which only occurs
  when `h = 0` and `v = 0` (for `g > 0`), whereas `Fr = 1` means `λ₁ = 0` or `λ₂ = 0`.
* In `main_Tenna.tex:207-214`, the velocity equation
  writes `(1/ρ) π(a)` inside the spatial derivative even at `α = 1, ν = 0` (text: "total
  pressure rescaled w.r.t. the density `ρ`"), whereas smooth conservation-law solutions satisfy
  `∂_t v + ∂_x (v² / 2 + p(a) / ρ) = 0` (`bfVelocityForm_of_conservation`), and using `π(a)/ρ`
  fails even on smooth positive data (`counterexample_bfSaintVenant_pi_vs_p`).
* In arterial blood flow (`main_Tenna.tex:238`), the Moens–Korteweg wave speed sets
  `a₀ = π` (or `R₀²` vs `π R₀²`) and for general momentum correction `α ≥ 1`,
  `λ₁ < 0 < λ₂` holds iff `α v² < π'(a) / ρ` (reducing to `|v| < c` at `α = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_02989

open Matrix Set

/-! ### 1. The Shallow Water Equations -/

section ShallowWater

/-- Conservative shallow water state vector `u = (h, h v)ᵀ ∈ ℝ²`. -/
abbrev swState (h v : ℝ) : Fin 2 → ℝ := PDE.ShallowWater.primToCons ![h, v]

theorem swState_def (h v : ℝ) : swState h v = ![h, h * v] := by rfl

@[simp, grind =]
theorem swState_zero (h v : ℝ) : swState h v 0 = h := by rfl

theorem swState_one (h v : ℝ) : swState h v 1 = h * v := by rfl

/-- Fluid velocity `v = q / h` extracted from a conservative state `u = (h, q)ᵀ`. -/
abbrev swVel (u : Fin 2 → ℝ) : ℝ := PDE.ShallowWater.consVelocity u

theorem swVel_def (u : Fin 2 → ℝ) : swVel u = u 1 / u 0 := by rfl

@[simp]
theorem swVel_swState {h : ℝ} (hh : h ≠ 0) (v : ℝ) : swVel (swState h v) = v := by
  exact PDE.ShallowWater.consVelocity_primToCons (V := ![h, v]) hh

/-- Shallow water conservative flux `F(u) = (q, q² / h + (1 / 2) g h²)ᵀ`. -/
abbrev swFlux (g : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := PDE.ShallowWater.swFlux g u

theorem swFlux_def (g : ℝ) (u : Fin 2 → ℝ) :
    swFlux g u = ![u 1, u 1 ^ 2 / u 0 + (1 / 2 : ℝ) * g * u 0 ^ 2] := by
  simp only [PDE.ShallowWater.swFlux_def]
  congr 2
  ring

@[simp, grind =]
theorem swFlux_zero (g : ℝ) (u : Fin 2 → ℝ) : swFlux g u 0 = u 1 := by rfl

theorem swFlux_one (g : ℝ) (u : Fin 2 → ℝ) :
    swFlux g u 1 = u 1 ^ 2 / u 0 + (1 / 2 : ℝ) * g * u 0 ^ 2 := by
  simp only [PDE.ShallowWater.swFlux_one]
  ring

/-- Shallow water topographic source vector `S(u) = (0, -g h z_x)ᵀ`. -/
abbrev swTopographySource (g zx : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  PDE.ShallowWater.swTopographySource g zx (u 0)

theorem swTopographySource_def (g zx : ℝ) (u : Fin 2 → ℝ) :
    swTopographySource g zx u = ![0, -g * u 0 * zx] := by rfl

@[simp]
theorem swTopographySource_zero (g zx : ℝ) (u : Fin 2 → ℝ) :
    swTopographySource g zx u 0 = 0 := by rfl

theorem swTopographySource_one (g zx : ℝ) (u : Fin 2 → ℝ) :
    swTopographySource g zx u 1 = -g * u 0 * zx := by rfl

/-- Shallow water flux evaluated on primitive variables `(h, v)` for `h ≠ 0`. -/
theorem swFlux_swState (g : ℝ) {h : ℝ} (hh : h ≠ 0) (v : ℝ) :
    swFlux g (swState h v) = ![h * v, h * v ^ 2 + (1 / 2 : ℝ) * g * h ^ 2] := by
  dsimp only [swFlux, swState]
  rw [PDE.ShallowWater.swFlux_primToCons g (V := ![h, v]) hh]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  ring

/-- Shallow water flux Jacobian matrix `A(u) = [[0, 1], [-v² + g h, 2 v]]`. -/
abbrev swJacobian (g h v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  PDE.ShallowWater.swFluxJacobian g ![h, v]

theorem swJacobian_def (g h v : ℝ) :
    swJacobian g h v =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -v ^ 2 + g * h
        | 1, 1 => 2 * v := by
  simp only [PDE.ShallowWater.swFluxJacobian_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

@[simp] theorem swJacobian_00 (g h v : ℝ) : swJacobian g h v 0 0 = 0 := by rfl
@[simp] theorem swJacobian_01 (g h v : ℝ) : swJacobian g h v 0 1 = 1 := by rfl
theorem swJacobian_10 (g h v : ℝ) : swJacobian g h v 1 0 = -v ^ 2 + g * h := by
  simp only [PDE.ShallowWater.swFluxJacobian_one_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
theorem swJacobian_11 (g h v : ℝ) : swJacobian g h v 1 1 = 2 * v := by rfl

/-- Fréchet derivative of `swFlux g` at any state `u = (h, q)ᵀ` with `h ≠ 0` is `swJacobian`. -/
theorem swFlux_hasFDerivAt (g : ℝ) {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) :
    HasFDerivAt (swFlux g)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (swJacobian g (u 0) (swVel u)))) u := by
  exact PDE.ShallowWater.hasFDerivAt_swFlux g hu

/-- First characteristic eigenvalue `λ₁ = v - √(g h)` of the shallow water Jacobian. -/
abbrev swEigval₁ (g h v : ℝ) : ℝ := PDE.ShallowWater.swEigenvalues g ![h, v] 0

/-- Second characteristic eigenvalue `λ₂ = v + √(g h)` of the shallow water Jacobian. -/
abbrev swEigval₂ (g h v : ℝ) : ℝ := PDE.ShallowWater.swEigenvalues g ![h, v] 1

theorem swEigval₁_def (g h v : ℝ) : swEigval₁ g h v = v - Real.sqrt (g * h) := by rfl
theorem swEigval₂_def (g h v : ℝ) : swEigval₂ g h v = v + Real.sqrt (g * h) := by rfl

/-- First right eigenvector `r₁ = (1, v - √(g h))ᵀ` of `swJacobian`. -/
def swEigvec₁ (g h v : ℝ) : Fin 2 → ℝ := ![1, swEigval₁ g h v]

/-- Second right eigenvector `r₂ = (1, v + √(g h))ᵀ` of `swJacobian`. -/
def swEigvec₂ (g h v : ℝ) : Fin 2 → ℝ := ![1, swEigval₂ g h v]

theorem swEigvec₁_def (g h v : ℝ) : swEigvec₁ g h v = ![1, swEigval₁ g h v] := by rfl
theorem swEigvec₂_def (g h v : ℝ) : swEigvec₂ g h v = ![1, swEigval₂ g h v] := by rfl

@[simp] theorem swEigvec₁_zero (g h v : ℝ) : swEigvec₁ g h v 0 = 1 := by rfl
@[simp] theorem swEigvec₁_one (g h v : ℝ) : swEigvec₁ g h v 1 = swEigval₁ g h v := by rfl
@[simp] theorem swEigvec₂_zero (g h v : ℝ) : swEigvec₂ g h v 0 = 1 := by rfl
@[simp] theorem swEigvec₂_one (g h v : ℝ) : swEigvec₂ g h v 1 = swEigval₂ g h v := by rfl

/-- Verification `A(u) r₁ = λ₁ r₁` for `0 ≤ g * h`. -/
theorem swJacobian_mulVec_swEigvec₁ {g h : ℝ} (hgh : 0 ≤ g * h) (v : ℝ) :
    swJacobian g h v *ᵥ swEigvec₁ g h v = swEigval₁ g h v • swEigvec₁ g h v := by
  ext i
  have hsq : Real.sqrt (g * h) ^ 2 = g * h := Real.sq_sqrt hgh
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two], ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swJacobian_10, swJacobian_11,
    swEigvec₁_zero, swEigvec₁_one, Pi.smul_apply, smul_eq_mul, swEigval₁_def]
  linarith [hsq]

/-- Verification `A(u) r₂ = λ₂ r₂` for `0 ≤ g * h`. -/
theorem swJacobian_mulVec_swEigvec₂ {g h : ℝ} (hgh : 0 ≤ g * h) (v : ℝ) :
    swJacobian g h v *ᵥ swEigvec₂ g h v = swEigval₂ g h v • swEigvec₂ g h v := by
  ext i
  have hsq : Real.sqrt (g * h) ^ 2 = g * h := Real.sq_sqrt hgh
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two], ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swJacobian_10, swJacobian_11,
    swEigvec₂_zero, swEigvec₂_one, Pi.smul_apply, smul_eq_mul, swEigval₂_def]
  linarith [hsq]

/-- Froude number `Fr = |v| / √(g h)`. -/
abbrev froudeNumber (g h v : ℝ) : ℝ := PDE.ShallowWater.froudeNumber g ![h, v]

theorem froudeNumber_def (g h v : ℝ) : froudeNumber g h v = |v| / Real.sqrt (g * h) := by rfl

/-- Subcritical (fluvial) shallow water regime: `|v| < √(g h)`. -/
def IsSubcriticalSW (g h v : ℝ) : Prop := |v| < Real.sqrt (g * h)

theorem isSubcriticalSW_iff (g h v : ℝ) :
    IsSubcriticalSW g h v ↔ |v| < Real.sqrt (g * h) := by rfl

/-- Right-going supercritical (torrential) shallow water regime: `√(g h) < v`. -/
def IsSupercriticalRightSW (g h v : ℝ) : Prop := Real.sqrt (g * h) < v

theorem isSupercriticalRightSW_iff (g h v : ℝ) :
    IsSupercriticalRightSW g h v ↔ Real.sqrt (g * h) < v := by rfl

/-- Subcritical flow `|v| < √(g h)` is equivalent to opposite-sign eigenvalues `λ₁ < 0 < λ₂`. -/
theorem isSubcriticalSW_iff_eigvals (g h v : ℝ) :
    IsSubcriticalSW g h v ↔ swEigval₁ g h v < 0 ∧ 0 < swEigval₂ g h v := by
  rw [isSubcriticalSW_iff, swEigval₁_def, swEigval₂_def, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Right-going supercritical flow `√(g h) < v` is equivalent to `0 < λ₁ < λ₂` when `0 < g * h`. -/
theorem isSupercriticalRightSW_iff_eigvals {g h : ℝ} (hgh : 0 < g * h) (v : ℝ) :
    IsSupercriticalRightSW g h v ↔ 0 < swEigval₁ g h v ∧ swEigval₁ g h v < swEigval₂ g h v := by
  have hc : 0 < Real.sqrt (g * h) := Real.sqrt_pos.mpr hgh
  rw [isSupercriticalRightSW_iff, swEigval₁_def, swEigval₂_def]
  constructor
  · intro hv
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, _⟩
    linarith

/-- Froude number criterion `Fr < 1` coincides with subcriticality when `0 < g * h`. -/
theorem froudeNumber_lt_one_iff {g h : ℝ} (hgh : 0 < g * h) (v : ℝ) :
    froudeNumber g h v < 1 ↔ IsSubcriticalSW g h v := by
  rw [froudeNumber_def, isSubcriticalSW_iff, div_lt_one (Real.sqrt_pos.mpr hgh)]

/-- Critical shallow water regime `|v| = √(g h)` (`Fr = 1`). -/
def IsCriticalSW (g h v : ℝ) : Prop := |v| = Real.sqrt (g * h)

@[simp, grind =]
theorem isCriticalSW_iff (g h v : ℝ) :
    IsCriticalSW g h v ↔ |v| = Real.sqrt (g * h) := by rfl

/-- Critical shallow water flow (`|v| = √(g h)`) is equivalent to the vanishing of at least
one characteristic eigenvalue (`λ₁ = 0` or `λ₂ = 0`). -/
theorem isCriticalSW_iff_eigval_zero (g h v : ℝ) :
    IsCriticalSW g h v ↔ swEigval₁ g h v = 0 ∨ swEigval₂ g h v = 0 := by
  rw [isCriticalSW_iff, swEigval₁_def, swEigval₂_def,
    abs_eq (Real.sqrt_nonneg (g * h))]
  constructor
  · rintro (hv | hv)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Counterexample showing `|v| ≥ √(g h)` alone does not imply `0 < λ₁ < λ₂`. -/
theorem counterexample_supercritical_negative_vel :
    let g := (1 : ℝ)
    let h := (1 : ℝ)
    let v := (-2 : ℝ)
    0 < g ∧ 0 < h ∧ (|v| ≥ Real.sqrt (g * h)) ∧ ¬ (0 < swEigval₁ g h v) := by
  norm_num [PDE.ShallowWater.waveSpeed_def]

/-- Counterexample showing critical flow (`Fr = 1`) with `g > 0, h > 0` never satisfies
`λ₁ = λ₂ = 0` simultaneously. -/
theorem counterexample_critical_both_eigvals_zero :
    let g := (1 : ℝ)
    let h := (1 : ℝ)
    let v := (1 : ℝ)
    0 < g ∧ 0 < h ∧ froudeNumber g h v = 1 ∧
      ¬ (swEigval₁ g h v = 0 ∧ swEigval₂ g h v = 0) := by
  norm_num [froudeNumber_def, PDE.ShallowWater.waveSpeed_def]

end ShallowWater

/-! ### 2. The Arterial Network (1D Blood Flow Equations) -/

section BloodFlow

/-- Arterial wall constitutive pressure `p(a) = p_ref + β (√(a / a₀) - 1)`. -/
def bfPressure (pRef β a₀ a : ℝ) : ℝ :=
  pRef + β * (Real.sqrt (a / a₀) - 1)

theorem bfPressure_def (pRef β a₀ a : ℝ) :
    bfPressure pRef β a₀ a = pRef + β * (Real.sqrt (a / a₀) - 1) := by rfl

/-- Closed-form integrated arterial pressure `π(a) = (1 / 3) β (√(a³ / a₀) - a₀)`. -/
def bfIntegratedPressure (β a₀ a : ℝ) : ℝ :=
  (1 / 3 : ℝ) * β * (Real.sqrt (a ^ 3 / a₀) - a₀)

theorem bfIntegratedPressure_def (β a₀ a : ℝ) :
    bfIntegratedPressure β a₀ a = (1 / 3 : ℝ) * β * (Real.sqrt (a ^ 3 / a₀) - a₀) := by rfl

/-- Derivative of `bfIntegratedPressure β a₀` on `(0, ∞)` is `π'(a) = β √a / (2 √a₀)`. -/
def bfIntegratedPressureDeriv (β a₀ a : ℝ) : ℝ :=
  β * Real.sqrt a / (2 * Real.sqrt a₀)

theorem bfIntegratedPressureDeriv_def (β a₀ a : ℝ) :
    bfIntegratedPressureDeriv β a₀ a = β * Real.sqrt a / (2 * Real.sqrt a₀) := by rfl

/-- Derivative of `bfPressure pRef β a₀` at any `a > 0` with `a₀ > 0`. -/
theorem hasDerivAt_bfPressure (pRef β : ℝ) {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a) :
    HasDerivAt (bfPressure pRef β a₀) (β / (2 * Real.sqrt a₀ * Real.sqrt a)) a := by
  have hq : HasDerivAt (fun x : ℝ ↦ x / a₀) (1 / a₀) a := (hasDerivAt_id a).div_const a₀
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x / a₀))
      ((1 / a₀) / (2 * Real.sqrt (a / a₀))) a :=
    hq.sqrt (div_pos ha ha₀).ne'
  have hfull : HasDerivAt (bfPressure pRef β a₀)
      (β * ((1 / a₀) / (2 * Real.sqrt (a / a₀)))) a := by
    change HasDerivAt (fun x : ℝ ↦ pRef + β * (Real.sqrt (x / a₀) - 1)) _ a
    exact ((hsqrt.sub_const 1).const_mul β).const_add pRef
  convert hfull using 1
  rw [Real.sqrt_div ha.le]
  have ha₀s : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀).ne'
  have has : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq : Real.sqrt a₀ ^ 2 = a₀ := Real.sq_sqrt ha₀.le
  field_simp
  rw [hsq]

/-- Derivative of `bfIntegratedPressure β a₀` at any `a > 0` with `a₀ > 0`. -/
theorem hasDerivAt_bfIntegratedPressure (β : ℝ) {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a) :
    HasDerivAt (bfIntegratedPressure β a₀) (bfIntegratedPressureDeriv β a₀ a) a := by
  have hq : HasDerivAt (fun x : ℝ ↦ x ^ 3 / a₀) (3 * a ^ 2 / a₀) a := by
    simpa using (hasDerivAt_pow 3 a).div_const a₀
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 3 / a₀))
      ((3 * a ^ 2 / a₀) / (2 * Real.sqrt (a ^ 3 / a₀))) a :=
    hq.sqrt (div_pos (pow_pos ha 3) ha₀).ne'
  have hfull : HasDerivAt (bfIntegratedPressure β a₀)
      ((1 / 3 : ℝ) * β * ((3 * a ^ 2 / a₀) / (2 * Real.sqrt (a ^ 3 / a₀)))) a := by
    change HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * β * (Real.sqrt (x ^ 3 / a₀) - a₀)) _ a
    exact (hsqrt.sub_const a₀).const_mul ((1 / 3 : ℝ) * β)
  convert hfull using 1
  rw [bfIntegratedPressureDeriv_def, Real.sqrt_div (pow_pos ha 3).le]
  have h3 : Real.sqrt (a ^ 3) = a * Real.sqrt a := by
    rw [show a ^ 3 = a ^ 2 * a by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [h3]
  have ha₀s : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀).ne'
  have has : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsq0 : Real.sqrt a₀ ^ 2 = a₀ := Real.sq_sqrt ha₀.le
  field_simp
  rw [hsq0, hsqa]
  ring

/-- Integral representation `π(a) = ∫ a₀..a, ã p'(ã) dã` of the arterial integrated pressure. -/
theorem bfIntegratedPressure_eq_intervalIntegral (pRef β : ℝ) {a₀ a : ℝ}
    (ha₀ : 0 < a₀) (ha : 0 < a) :
    bfIntegratedPressure β a₀ a =
      ∫ x in a₀..a, x * deriv (bfPressure pRef β a₀) x := by
  have hpi0 : bfIntegratedPressure β a₀ a₀ = 0 := by
    rw [bfIntegratedPressure_def, show a₀ ^ 3 / a₀ = a₀ ^ 2 by field_simp,
      Real.sqrt_sq ha₀.le, sub_self, mul_zero]
  have hmin : 0 < min a₀ a := lt_min ha₀ ha
  have hEq : Set.EqOn (fun x : ℝ ↦ x * deriv (bfPressure pRef β a₀) x)
      (bfIntegratedPressureDeriv β a₀) (uIcc a₀ a) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hmin (mem_uIcc.mp hx |>.elim
      (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1))
    dsimp only
    rw [(hasDerivAt_bfPressure pRef β ha₀ hx_pos).deriv, bfIntegratedPressureDeriv_def]
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hxne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have h0ne : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀).ne'
    field_simp
    rw [hsqx]
    ring
  have hderiv : ∀ x ∈ uIcc a₀ a,
      HasDerivAt (bfIntegratedPressure β a₀) (x * deriv (bfPressure pRef β a₀) x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hmin (mem_uIcc.mp hx |>.elim
      (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1))
    have h1 := hEq hx
    dsimp only at h1
    rw [h1]
    exact hasDerivAt_bfIntegratedPressure β ha₀ hx_pos
  have hcont : ContinuousOn (fun x : ℝ ↦ x * deriv (bfPressure pRef β a₀) x) (uIcc a₀ a) := by
    rw [continuousOn_congr hEq]
    exact ((continuous_const.mul Real.continuous_sqrt).div_const _).continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint, hpi0, sub_zero]

/-- For any differentiable vessel cross-section profile `a : ℝ → ℝ` with `0 < a x` and `0 < a₀`,
the non-conservative pressure term `(a(x) / ρ) ∂_x(p(a(x)))` coincides with the conservative
flux derivative `(1 / ρ) ∂_x(π(a(x)))`. -/
theorem bfPressureGradient_eq_deriv_bfIntegratedPressure (pRef β ρ : ℝ) {a₀ x a' : ℝ}
    {a : ℝ → ℝ} (ha₀ : 0 < a₀) (hax : 0 < a x) (ha : HasDerivAt a a' x) :
    (a x / ρ) * deriv (fun y ↦ bfPressure pRef β a₀ (a y)) x =
      (1 / ρ) * deriv (fun y ↦ bfIntegratedPressure β a₀ (a y)) x := by
  have hp : HasDerivAt (bfPressure pRef β a₀ ∘ a)
      ((β / (2 * Real.sqrt a₀ * Real.sqrt (a x))) * a') x :=
    HasDerivAt.comp x (hasDerivAt_bfPressure pRef β ha₀ hax) ha
  have hpi : HasDerivAt (bfIntegratedPressure β a₀ ∘ a)
      (bfIntegratedPressureDeriv β a₀ (a x) * a') x :=
    HasDerivAt.comp x (hasDerivAt_bfIntegratedPressure β ha₀ hax) ha
  change (a x / ρ) * deriv (bfPressure pRef β a₀ ∘ a) x =
    (1 / ρ) * deriv (bfIntegratedPressure β a₀ ∘ a) x
  rw [hp.deriv, hpi.deriv, bfIntegratedPressureDeriv_def]
  have hsq : Real.sqrt (a x) ^ 2 = a x := Real.sq_sqrt hax.le
  have hxne : Real.sqrt (a x) ≠ 0 := (Real.sqrt_pos.mpr hax).ne'
  have h0ne : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀).ne'
  by_cases hρ : ρ = 0
  · simp [hρ]
  · field_simp [hρ]
    rw [hsq]
    ring

/-- Conservative flux for 1D arterial blood flow `F(u) = (q, α q² / a + π(a) / ρ)ᵀ`. -/
def bfFlux (α β ρ a₀ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, α * u 1 ^ 2 / u 0 + (1 / ρ) * bfIntegratedPressure β a₀ (u 0)]

theorem bfFlux_def (α β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfFlux α β ρ a₀ u =
      ![u 1, α * u 1 ^ 2 / u 0 + (1 / ρ) * bfIntegratedPressure β a₀ (u 0)] := by rfl

@[simp, grind =]
theorem bfFlux_zero (α β ρ a₀ : ℝ) (u : Fin 2 → ℝ) : bfFlux α β ρ a₀ u 0 = u 1 := by rfl

@[simp, grind =]
theorem bfFlux_one (α β ρ a₀ : ℝ) (u : Fin 2 → ℝ) :
    bfFlux α β ρ a₀ u 1 =
      α * u 1 ^ 2 / u 0 + (1 / ρ) * bfIntegratedPressure β a₀ (u 0) := by rfl

/-- Viscous friction source term `S(u) = (0, -2 (α / (α - 1)) ν (q / a))ᵀ`. -/
def bfSource (α ν : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, -2 * (α / (α - 1)) * ν * (u 1 / u 0)]

theorem bfSource_def (α ν : ℝ) (u : Fin 2 → ℝ) :
    bfSource α ν u = ![0, -2 * (α / (α - 1)) * ν * (u 1 / u 0)] := by rfl

@[simp, grind =]
theorem bfSource_zero (α ν : ℝ) (u : Fin 2 → ℝ) : bfSource α ν u 0 = 0 := by rfl

@[simp, grind =]
theorem bfSource_one (α ν : ℝ) (u : Fin 2 → ℝ) :
    bfSource α ν u 1 = -2 * (α / (α - 1)) * ν * (u 1 / u 0) := by rfl

/-- Arterial blood flow flux Jacobian `A(u) = [[0, 1], [-α v² + π'(a) / ρ, 2 α v]]`. -/
def bfJacobian (α β ρ a₀ a v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -α * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a
    | 1, 1 => 2 * α * v

theorem bfJacobian_def (α β ρ a₀ a v : ℝ) :
    bfJacobian α β ρ a₀ a v =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -α * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a
        | 1, 1 => 2 * α * v := by rfl

@[simp] theorem bfJacobian_00 (α β ρ a₀ a v : ℝ) : bfJacobian α β ρ a₀ a v 0 0 = 0 := by rfl
@[simp] theorem bfJacobian_01 (α β ρ a₀ a v : ℝ) : bfJacobian α β ρ a₀ a v 0 1 = 1 := by rfl
@[simp] theorem bfJacobian_10 (α β ρ a₀ a v : ℝ) :
    bfJacobian α β ρ a₀ a v 1 0 = -α * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a := by rfl
@[simp] theorem bfJacobian_11 (α β ρ a₀ a v : ℝ) :
    bfJacobian α β ρ a₀ a v 1 1 = 2 * α * v := by rfl

/-- Fréchet derivative of `bfFlux` at any state `u = (a, q)ᵀ` with `0 < a, 0 < a₀`
is `bfJacobian`. -/
theorem bfFlux_hasFDerivAt (α β ρ : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) {u : Fin 2 → ℝ} (hu : 0 < u 0) :
    HasFDerivAt (bfFlux α β ρ a₀)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (bfJacobian α β ρ a₀ (u 0) (swVel u)))) u := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 u := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 u := p1.hasFDerivAt
  have hsq1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 ^ 2) ((2 * u 1) • p1) u := by
    simpa [pow_one, mul_comm] using hp1.pow 2
  have hinv0 := (hasDerivAt_inv hu.ne').comp_hasFDerivAt u hp0
  have hdiv := (hsq1.fun_mul hinv0).const_mul α
  have hpi : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (1 / ρ) * bfIntegratedPressure β a₀ (x 0))
      ((1 / ρ) • (bfIntegratedPressureDeriv β a₀ (u 0) • p0)) u :=
    ((hasDerivAt_bfIntegratedPressure β ha₀ hu).comp_hasFDerivAt u hp0).const_mul (1 / ρ)
  have h1 := hdiv.fun_add hpi
  refine hasFDerivAt_pi'' fun i ↦ ?_
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · convert! hp1 using 1
    ext w
    simp [p1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · convert! h1 using 1
    · ext x
      simp [bfFlux_one, div_eq_mul_inv, mul_assoc]
    · ext w
      simp only [p0, p1, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bfJacobian_10,
        bfJacobian_11, swVel_def, Function.comp_apply]
      field_simp [hu.ne']
      ring

/-- First characteristic eigenvalue of the arterial blood flow Jacobian. -/
def bfEigval₁ (α β ρ a₀ a v : ℝ) : ℝ :=
  α * v - Real.sqrt (α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a)

/-- Second characteristic eigenvalue of the arterial blood flow Jacobian. -/
def bfEigval₂ (α β ρ a₀ a v : ℝ) : ℝ :=
  α * v + Real.sqrt (α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a)

theorem bfEigval₁_def (α β ρ a₀ a v : ℝ) :
    bfEigval₁ α β ρ a₀ a v =
      α * v - Real.sqrt (α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a) := by rfl

theorem bfEigval₂_def (α β ρ a₀ a v : ℝ) :
    bfEigval₂ α β ρ a₀ a v =
      α * v + Real.sqrt (α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a) := by rfl

/-- First right eigenvector of `bfJacobian`. -/
def bfEigvec₁ (α β ρ a₀ a v : ℝ) : Fin 2 → ℝ := ![1, bfEigval₁ α β ρ a₀ a v]

/-- Second right eigenvector of `bfJacobian`. -/
def bfEigvec₂ (α β ρ a₀ a v : ℝ) : Fin 2 → ℝ := ![1, bfEigval₂ α β ρ a₀ a v]

theorem bfEigvec₁_def (α β ρ a₀ a v : ℝ) :
    bfEigvec₁ α β ρ a₀ a v = ![1, bfEigval₁ α β ρ a₀ a v] := by rfl
theorem bfEigvec₂_def (α β ρ a₀ a v : ℝ) :
    bfEigvec₂ α β ρ a₀ a v = ![1, bfEigval₂ α β ρ a₀ a v] := by rfl

@[simp] theorem bfEigvec₁_zero (α β ρ a₀ a v : ℝ) : bfEigvec₁ α β ρ a₀ a v 0 = 1 := by rfl
@[simp] theorem bfEigvec₁_one (α β ρ a₀ a v : ℝ) :
    bfEigvec₁ α β ρ a₀ a v 1 = bfEigval₁ α β ρ a₀ a v := by rfl
@[simp] theorem bfEigvec₂_zero (α β ρ a₀ a v : ℝ) : bfEigvec₂ α β ρ a₀ a v 0 = 1 := by rfl
@[simp] theorem bfEigvec₂_one (α β ρ a₀ a v : ℝ) :
    bfEigvec₂ α β ρ a₀ a v 1 = bfEigval₂ α β ρ a₀ a v := by rfl

/-- Verification `A(u) r₁ = λ₁ r₁` for arterial blood flow when the radicand is nonnegative. -/
theorem bfJacobian_mulVec_bfEigvec₁ {α β ρ a₀ a v : ℝ}
    (hr : 0 ≤ α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a) :
    bfJacobian α β ρ a₀ a v *ᵥ bfEigvec₁ α β ρ a₀ a v =
      bfEigval₁ α β ρ a₀ a v • bfEigvec₁ α β ρ a₀ a v := by
  ext i
  have hsq : Real.sqrt (α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a) ^ 2 =
      α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a := Real.sq_sqrt hr
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two], ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bfJacobian_10, bfJacobian_11,
    bfEigvec₁_zero, bfEigvec₁_one, Pi.smul_apply, smul_eq_mul, bfEigval₁_def]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- Verification `A(u) r₂ = λ₂ r₂` for arterial blood flow when the radicand is nonnegative. -/
theorem bfJacobian_mulVec_bfEigvec₂ {α β ρ a₀ a v : ℝ}
    (hr : 0 ≤ α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a) :
    bfJacobian α β ρ a₀ a v *ᵥ bfEigvec₂ α β ρ a₀ a v =
      bfEigval₂ α β ρ a₀ a v • bfEigvec₂ α β ρ a₀ a v := by
  ext i
  have hsq : Real.sqrt (α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a) ^ 2 =
      α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a := Real.sq_sqrt hr
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two], ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bfJacobian_10, bfJacobian_11,
    bfEigvec₂_zero, bfEigvec₂_one, Pi.smul_apply, smul_eq_mul, bfEigval₂_def]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- Moens–Korteweg wave propagation speed `c = √(π'(a) / ρ) = √(β √a / (2 ρ √a₀))`. -/
def bfMoensKorteweg (β ρ a₀ a : ℝ) : ℝ :=
  Real.sqrt ((1 / ρ) * bfIntegratedPressureDeriv β a₀ a)

theorem bfMoensKorteweg_def (β ρ a₀ a : ℝ) :
    bfMoensKorteweg β ρ a₀ a = Real.sqrt ((1 / ρ) * bfIntegratedPressureDeriv β a₀ a) := by rfl

/-- Subcritical arterial blood flow regime for `α = 1`: `|v| < c`. -/
def IsSubcriticalBF (β ρ a₀ a v : ℝ) : Prop :=
  (|v| < bfMoensKorteweg β ρ a₀ a)

@[simp, grind =]
theorem isSubcriticalBF_iff (β ρ a₀ a v : ℝ) :
    IsSubcriticalBF β ρ a₀ a v ↔ |v| < bfMoensKorteweg β ρ a₀ a := by rfl

/-- Subcritical arterial condition `|v| < c` (for `α = 1`) is equivalent to `λ₁ < 0 < λ₂`. -/
theorem isSubcriticalBF_iff_eigvals (β ρ a₀ a v : ℝ) :
    IsSubcriticalBF β ρ a₀ a v ↔ bfEigval₁ 1 β ρ a₀ a v < 0 ∧ 0 < bfEigval₂ 1 β ρ a₀ a v := by
  rw [isSubcriticalBF_iff, bfMoensKorteweg_def, bfEigval₁_def, bfEigval₂_def]
  simp only [one_mul, sub_self, zero_mul, zero_add, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- General momentum-corrected subcritical characterization (`α ≥ 1`): `λ₁ < 0 < λ₂` holds
iff `α v² < (1 / ρ) π'(a)`. -/
theorem bf_eigvals_opposite_sign_iff {α β ρ a₀ a v : ℝ} (hα : 1 ≤ α)
    (hpi : 0 ≤ (1 / ρ) * bfIntegratedPressureDeriv β a₀ a) :
    (bfEigval₁ α β ρ a₀ a v < 0 ∧ 0 < bfEigval₂ α β ρ a₀ a v) ↔
      α * v ^ 2 < (1 / ρ) * bfIntegratedPressureDeriv β a₀ a := by
  set D := α * (α - 1) * v ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ a
  have hD : 0 ≤ D :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg v)) hpi
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  rw [bfEigval₁_def, bfEigval₂_def]
  constructor
  · rintro ⟨h1, h2⟩
    have habs : |α * v| < Real.sqrt D := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq_lt : (α * v) ^ 2 < Real.sqrt D ^ 2 := by
      rw [← sq_abs (α * v)]
      exact sq_lt_sq' (by linarith [abs_nonneg (α * v)]) habs
    rw [hsq] at hsq_lt
    dsimp [D] at hsq_lt
    linarith
  · intro hlt
    have hsq_lt : (α * v) ^ 2 < D := by
      dsimp [D]
      linarith
    have hlt_sqrt : |α * v| < Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    obtain ⟨h1, h2⟩ := abs_lt.mp hlt_sqrt
    exact ⟨by linarith, by linarith⟩

/-- Counterexample showing that for momentum correction `α > 1`, `|v| < c` does not imply
`λ₁ < 0 < λ₂`. -/
theorem counterexample_bf_subcritical_alpha_gt_one :
    let α := (2 : ℝ)
    let β := (2 : ℝ)
    let ρ := (1 : ℝ)
    let a₀ := (1 : ℝ)
    let a := (1 : ℝ)
    let v := (4 / 5 : ℝ)
    1 < α ∧ 0 < β ∧ 0 < ρ ∧ 0 < a₀ ∧ 0 < a ∧
      (|v| < bfMoensKorteweg β ρ a₀ a) ∧ ¬ (bfEigval₁ α β ρ a₀ a v < 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [bfMoensKorteweg_def, bfIntegratedPressureDeriv_def]
  · simp only [bfEigval₁_def, bfIntegratedPressureDeriv_def, not_lt]
    have hle : Real.sqrt (57 / 25 : ℝ) ≤ 8 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hrad :
        (2 : ℝ) * (2 - 1) * (4 / 5) ^ 2 + 1 / 1 * (2 * Real.sqrt 1 / (2 * Real.sqrt 1)) =
          57 / 25 := by norm_num
    rw [hrad]
    linarith

/-- Counterexample showing `|v| ≥ c` with negative velocity gives `λ₁ < 0` in arterial flow. -/
theorem counterexample_bf_supercritical_negative_vel :
    let β := (2 : ℝ)
    let ρ := (1 : ℝ)
    let a₀ := (1 : ℝ)
    let a := (1 : ℝ)
    let v := (-2 : ℝ)
    0 < β ∧ 0 < ρ ∧ 0 < a₀ ∧ 0 < a ∧
      (|v| ≥ bfMoensKorteweg β ρ a₀ a) ∧ ¬ (0 < bfEigval₁ 1 β ρ a₀ a v) := by
  norm_num [bfMoensKorteweg_def, bfEigval₁_def, bfIntegratedPressureDeriv_def]

/-- Exact smooth reduction of the inviscid (`α = 1, ν = 0`) arterial conservation law
`∂_t U + ∂_x (bfFlux 1 β ρ a₀ U) = 0` (`U = (a, a v)ᵀ`) to the velocity-form equation
`∂_t v + ∂_x (v² / 2 + p(a) / ρ) = 0` whenever `0 < a` and `0 < a₀`. -/
theorem bfVelocityForm_of_conservation (pRef β : ℝ) {ρ a₀ : ℝ} (hρ : ρ ≠ 0) (ha₀ : 0 < a₀)
    {a v : ℝ → ℝ → ℝ} {t x atVal axVal vtVal vxVal : ℝ} (haPos : 0 < a t x)
    (hat : HasDerivAt (fun s ↦ a s x) atVal t) (hax : HasDerivAt (fun y ↦ a t y) axVal x)
    (hvt : HasDerivAt (fun s ↦ v s x) vtVal t) (hvx : HasDerivAt (fun y ↦ v t y) vxVal x)
    (hpde : deriv (fun s ↦ swState (a s x) (v s x)) t +
      deriv (fun y ↦ bfFlux 1 β ρ a₀ (swState (a t y) (v t y))) x = 0) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * v t y ^ 2 + bfPressure pRef β a₀ (a t y) / ρ)
      (v t x * vxVal + (β / (2 * Real.sqrt a₀ * Real.sqrt (a t x)) * axVal) / ρ) x ∧
      vtVal + (v t x * vxVal +
        (β / (2 * Real.sqrt a₀ * Real.sqrt (a t x)) * axVal) / ρ) = 0 := by
  have hUt : HasDerivAt (fun s ↦ swState (a s x) (v s x))
      ![atVal, atVal * v t x + a t x * vtVal] t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    revert i; rw [Fin.forall_fin_two]
    exact ⟨hat, hat.mul hvt⟩
  have hUx : HasDerivAt (fun y ↦ swState (a t y) (v t y))
      ![axVal, axVal * v t x + a t x * vxVal] x := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    revert i; rw [Fin.forall_fin_two]
    exact ⟨hax, hax.mul hvx⟩
  have hFx := (bfFlux_hasFDerivAt 1 β ρ ha₀ (u := swState (a t x) (v t x))
    (by simpa using haPos)).comp_hasDerivAt x hUx
  have hFxd : deriv (fun y ↦ bfFlux 1 β ρ a₀ (swState (a t y) (v t y))) x =
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (bfJacobian 1 β ρ a₀ (swState (a t x) (v t x) 0)
          (swVel (swState (a t x) (v t x)))))) ![axVal, axVal * v t x + a t x * vxVal] :=
    hFx.deriv
  rw [hUt.deriv, hFxd] at hpde
  have hswV : swVel (swState (a t x) (v t x)) = v t x := by
    rw [swVel_def, swState_zero, swState_one, mul_div_cancel_left₀ _ haPos.ne']
  have hmass : atVal + (axVal * v t x + a t x * vxVal) = 0 := by
    have h0 := congrFun hpde 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hmom : (atVal * v t x + a t x * vtVal) +
      (axVal * v t x ^ 2 + 2 * a t x * v t x * vxVal +
        (1 / ρ) * bfIntegratedPressureDeriv β a₀ (a t x) * axVal) = 0 := by
    have h1 := congrFun hpde 1
    simp only [Pi.add_apply, Pi.zero_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bfJacobian_10,
      bfJacobian_11, swState_zero, hswV, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith [h1]
  have hvsq : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * v t y ^ 2) (v t x * vxVal) x := by
    convert! (hvx.pow 2).const_mul (1 / 2 : ℝ) using 1
    ring
  have hp : HasDerivAt (fun y ↦ bfPressure pRef β a₀ (a t y) / ρ)
      ((β / (2 * Real.sqrt a₀ * Real.sqrt (a t x)) * axVal) / ρ) x :=
    ((hasDerivAt_bfPressure pRef β ha₀ haPos).comp x hax).div_const ρ
  refine ⟨hvsq.fun_add hp, ?_⟩
  have hpi : (1 / ρ) * bfIntegratedPressureDeriv β a₀ (a t x) =
      a t x * (β / (2 * Real.sqrt a₀ * Real.sqrt (a t x)) / ρ) := by
    rw [bfIntegratedPressureDeriv_def]
    have hsq : Real.sqrt (a t x) ^ 2 = a t x := Real.sq_sqrt haPos.le
    have has : Real.sqrt (a t x) ≠ 0 := (Real.sqrt_pos.mpr haPos).ne'
    have h0s : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀).ne'
    field_simp [hρ]
    rw [hsq]
  have hmul : a t x * (vtVal + (v t x * vxVal +
      (β / (2 * Real.sqrt a₀ * Real.sqrt (a t x)) * axVal) / ρ)) = 0 := by
    linear_combination hmom - v t x * hmass - axVal * hpi
  exact (mul_eq_zero.mp hmul).resolve_left haPos.ne'

/-- Counterexample showing that the inviscid velocity equation with `π(a) / ρ` instead of
`p(a) / ρ` fails at `(t, x) = (0, 10)` on an explicit smooth positive simple-wave solution
`b(t, x) = x / (5 (t + 1))`, `a = b⁴`, `v = 4 b` of `∂_t U + ∂_x (bfFlux 1 β ρ a₀ U) = 0` on
the open quadrant `{ (t, x) | -1 < t ∧ 0 < x }`. -/
theorem counterexample_bfSaintVenant_pi_vs_p :
    let β := (2 : ℝ)
    let ρ := (1 : ℝ)
    let a₀ := (1 : ℝ)
    let b : ℝ → ℝ → ℝ := fun s y ↦ y / (5 * (s + 1))
    let a : ℝ → ℝ → ℝ := fun s y ↦ b s y ^ 4
    let v : ℝ → ℝ → ℝ := fun s y ↦ 4 * b s y
    let U : ℝ → ℝ → Fin 2 → ℝ := fun s y ↦ swState (a s y) (v s y)
    0 < β ∧ 0 < ρ ∧ 0 < a₀ ∧
      (∀ t > (-1 : ℝ), ∀ x > (0 : ℝ), 0 < a t x ∧
        ∃ Ut Fx : Fin 2 → ℝ,
          HasDerivAt (fun s ↦ U s x) Ut t ∧
          HasDerivAt (fun y ↦ bfFlux 1 β ρ a₀ (U t y)) Fx x ∧
          Ut + Fx = 0) ∧
      deriv (fun s ↦ v s 10) 0 +
        deriv (fun y ↦ (1 / 2 : ℝ) * v 0 y ^ 2 +
          bfIntegratedPressure β a₀ (a 0 y) / ρ) 10 ≠ 0 := by
  intro β ρ a₀ b a v U
  refine ⟨by norm_num, by norm_num, by norm_num, fun t ht x hx ↦ ?_, ?_⟩
  · have ht1pos : 0 < t + 1 := by linarith
    have ht1 : t + 1 ≠ 0 := ht1pos.ne'
    have hbpos : 0 < b t x := div_pos hx (by positivity)
    set bt : ℝ := -x / (5 * (t + 1) ^ 2)
    set bx : ℝ := 1 / (5 * (t + 1))
    have hbt : HasDerivAt (fun s ↦ b s x) bt t := by
      have hden : HasDerivAt (fun s : ℝ ↦ 5 * (s + 1)) 5 t :=
        (((hasDerivAt_id t).add_const 1).const_mul 5).congr_deriv (by ring)
      exact ((hasDerivAt_const t x).div hden (by positivity)).congr_deriv
        (by simp only [bt]; field_simp [ht1]; ring)
    have hbx : HasDerivAt (fun y ↦ b t y) bx x :=
      ((hasDerivAt_id x).div_const (5 * (t + 1))).congr_deriv (by simp only [bx])
    have hwave : bt + 5 * b t x * bx = 0 := by
      simp only [bt, bx, b]; field_simp [ht1]; ring
    have haDeriv : HasDerivAt (fun s ↦ a s x) (4 * b t x ^ 3 * bt) t :=
      (hbt.pow 4).congr_deriv (by ring)
    have hqDeriv : HasDerivAt (fun s ↦ a s x * v s x) (20 * b t x ^ 4 * bt) t :=
      (haDeriv.mul (hbt.const_mul 4)).congr_deriv (by simp only [a]; ring)
    have hUt : HasDerivAt (fun s ↦ U s x) ![4 * b t x ^ 3 * bt, 20 * b t x ^ 4 * bt] t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]
      exact ⟨haDeriv, hqDeriv⟩
    have hFx0 : HasDerivAt (fun y ↦ 4 * b t y ^ 5) (20 * b t x ^ 4 * bx) x :=
      ((hbx.pow 5).const_mul 4).congr_deriv (by ring)
    have hFx1 : HasDerivAt (fun y ↦ (50 / 3 : ℝ) * b t y ^ 6 - 2 / 3)
        (100 * b t x ^ 5 * bx) x :=
      (((hbx.pow 6).const_mul (50 / 3 : ℝ)).sub_const (2 / 3 : ℝ)).congr_deriv (by ring)
    have hFxModel : HasDerivAt (fun y ↦ ![4 * b t y ^ 5, (50 / 3 : ℝ) * b t y ^ 6 - 2 / 3])
        ![20 * b t x ^ 4 * bx, 100 * b t x ^ 5 * bx] x := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      revert i; rw [Fin.forall_fin_two]
      exact ⟨hFx0, hFx1⟩
    have hFxEq : (fun y ↦ bfFlux 1 β ρ a₀ (U t y)) =ᶠ[nhds x]
        fun y ↦ ![4 * b t y ^ 5, (50 / 3 : ℝ) * b t y ^ 6 - 2 / 3] := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
      have hby : 0 < b t y := div_pos hy (by positivity)
      have hsq : Real.sqrt (((b t y ^ 4) ^ 3) / 1) = b t y ^ 6 := by
        rw [div_one, show (b t y ^ 4) ^ 3 = (b t y ^ 6) ^ 2 by ring,
          Real.sqrt_sq (pow_nonneg hby.le 6)]
      ext i; revert i; rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [U, bfFlux_zero, swState_one, a, v, Matrix.cons_val_zero]; ring
      · simp only [U, bfFlux_one, bfIntegratedPressure_def, swState_zero, swState_one, a, v, β, ρ,
          a₀, hsq, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hby.ne']; ring
    have hFx : HasDerivAt (fun y ↦ bfFlux 1 β ρ a₀ (U t y))
        ![20 * b t x ^ 4 * bx, 100 * b t x ^ 5 * bx] x :=
      hFxModel.congr_of_eventuallyEq hFxEq
    refine ⟨pow_pos hbpos 4, _, _, hUt, hFx, ?_⟩
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linear_combination 4 * b t x ^ 3 * hwave,
      by linear_combination 20 * b t x ^ 4 * hwave⟩
  · have hden0 : HasDerivAt (fun s : ℝ ↦ 5 * (s + 1)) 5 0 :=
      (((hasDerivAt_id (0 : ℝ)).add_const 1).const_mul 5).congr_deriv (by ring)
    have hb0 : HasDerivAt (fun s ↦ b s 10) (-2) 0 :=
      ((hasDerivAt_const (0 : ℝ) (10 : ℝ)).div hden0 (by norm_num)).congr_deriv (by norm_num)
    have hv0 : HasDerivAt (fun s ↦ v s 10) (-8) 0 :=
      (hb0.const_mul 4).congr_deriv (by norm_num)
    have hpiEq : (fun y ↦ (1 / 2 : ℝ) * v 0 y ^ 2 + bfIntegratedPressure β a₀ (a 0 y) / ρ) =ᶠ[
        nhds (10 : ℝ)] fun y ↦ (8 / 25 : ℝ) * y ^ 2 + (2 / 3 : ℝ) * ((y / 5) ^ 6 - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 10)] with y (hy : 0 < y)
      have hy5 : 0 ≤ (y / 5) ^ 6 := pow_nonneg (div_nonneg hy.le (by norm_num)) 6
      have hsq : Real.sqrt (((y / (5 * (0 + 1))) ^ 4) ^ 3 / 1) = (y / 5) ^ 6 := by
        rw [div_one, show (y / (5 * ((0 : ℝ) + 1))) ^ 4 = (y / 5) ^ 4 by ring,
          show ((y / 5) ^ 4) ^ 3 = ((y / 5) ^ 6) ^ 2 by ring, Real.sqrt_sq hy5]
      simp only [v, a, b, bfIntegratedPressure_def, β, ρ, a₀, hsq]
      ring
    have hpiModel : HasDerivAt
        (fun y : ℝ ↦ (8 / 25 : ℝ) * y ^ 2 + (2 / 3 : ℝ) * ((y / 5) ^ 6 - 1)) 32 10 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (8 / 25 : ℝ) * y ^ 2) (32 / 5) 10 :=
        ((hasDerivAt_pow 2 (10 : ℝ)).const_mul (8 / 25 : ℝ)).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * ((y / 5) ^ 6 - 1)) (128 / 5) 10 :=
        (((((hasDerivAt_id (10 : ℝ)).div_const 5).pow 6).sub_const 1).const_mul
          (2 / 3 : ℝ)).congr_deriv (by norm_num)
      exact (h1.fun_add h2).congr_deriv (by norm_num)
    rw [hv0.deriv, (hpiModel.congr_of_eventuallyEq hpiEq).deriv]
    norm_num

end BloodFlow

end Papers.arxiv_2512_02989
