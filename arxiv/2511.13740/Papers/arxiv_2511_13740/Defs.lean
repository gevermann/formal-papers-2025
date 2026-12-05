module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Integrability in a
   Time-Dependent Nonlinear Oscillator", arXiv:2511.13740, https://arxiv.org/abs/2511.13740.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Tube Integrability in a Time-Dependent Nonlinear Oscillator

This module defines the differential-equation predicates, quadratic first-integral ansatz,
coupled determining system, tube and torus integrability predicates, rescaled auxiliary equations,
linearized differential operator, and periodic mean functional for `arXiv:2511.13740v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_13740.IsGeneralOscillatorSolOn`,
  `Papers.arxiv_2511_13740.IsGeneralOscillatorSol`,
  `Papers.arxiv_2511_13740.IsNonlinearOscillatorSolOn`,
  `Papers.arxiv_2511_13740.IsNonlinearOscillatorSol`: classical trajectories of
  `z'' + F(z, t) = 0` and `z'' + ω^2 z + g(t) z^2 = 0`.
* `Papers.arxiv_2511_13740.quadraticAnsatz`, `Papers.arxiv_2511_13740.ansatzCoeffA2`,
  `Papers.arxiv_2511_13740.ansatzCoeffA1`, `Papers.arxiv_2511_13740.ansatzCoeffA0`,
  `Papers.arxiv_2511_13740.IsDeterminingSystemSolOn`,
  `Papers.arxiv_2511_13740.IsDeterminingSystemSol`: quadratic-in-momentum first-integral ansatz
  and coupled determining differential equations.
* `Papers.arxiv_2511_13740.alpha2Coupling`, `Papers.arxiv_2511_13740.harmonicAlpha1`,
  `Papers.arxiv_2511_13740.IsAlpha2SolOn`, `Papers.arxiv_2511_13740.IsAlpha2Sol`,
  `Papers.arxiv_2511_13740.quadraticInvariant`, `Papers.arxiv_2511_13740.systemInvariant`,
  `Papers.arxiv_2511_13740.invariantSurface`: closed-form quadratic invariant and extended
  phase-space level surfaces.
* `Papers.arxiv_2511_13740.evalTimeBivarPoly`,
  `Papers.arxiv_2511_13740.IsOscillatorTubeIntegrable`,
  `Papers.arxiv_2511_13740.IsOscillatorTorusIntegrable`,
  `Papers.arxiv_2511_13740.IsTubeIntegrable`,
  `Papers.arxiv_2511_13740.IsTorusIntegrable`: polynomial invariants in `(z, p)` with `C¹`
  time-dependent coefficients and tube vs. torus integrability.
* `Papers.arxiv_2511_13740.IsRescaledYSolOn`, `Papers.arxiv_2511_13740.IsRescaledYSol`,
  `Papers.arxiv_2511_13740.IsComplexifiedRescaledYSolOn`,
  `Papers.arxiv_2511_13740.IsSimplifiedYSol`,
  `Papers.arxiv_2511_13740.IsPeriodicSectionYSol`,
  `Papers.arxiv_2511_13740.linearizedOpL`, `Papers.arxiv_2511_13740.twoPiMean`:
  rescaled auxiliary differential equations, complexified fractional-power equation, linearized
  operator `D^3 + 4 D`, and `2π`-period mean functional.

## Source correspondence

- Source file: `paper.tex` (`arXiv:2511.13740v1`).
- Eqs. (1.1), (2.2), `(S1)`: `IsNonlinearOscillatorSolOn`, `IsNonlinearOscillatorSol`.
- Equations (2.1)--(2.7), `(S2)`--`(S4)`: `quadraticAnsatz`, `ansatzCoeffA2`, `ansatzCoeffA1`,
  `ansatzCoeffA0`, `IsDeterminingSystemSolOn`, `IsDeterminingSystemSol`, `alpha2Coupling`,
  `harmonicAlpha1`, `IsAlpha2SolOn`, `IsAlpha2Sol`, `quadraticInvariant`, `systemInvariant`,
  `invariantSurface`.
- Definition 3.1 (Tube integrability, `paper.tex` lines 183--211): `evalTimeBivarPoly`,
  `IsOscillatorTubeIntegrable`, `IsOscillatorTorusIntegrable`, `IsTubeIntegrable`,
  `IsTorusIntegrable`. Whereas `paper.tex` line 190 writes the invariant shorthand as
  `\sum_{k=0}^N a_k(t) p^k`, these predicates retain polynomial dependence on both `z` and `p`
  with `C¹` time-dependent coefficients, matching Section 2 (`paper.tex` line 120), `(S4)`, and
  Eq. (3.3); see `README.md#formalization-notes`.
- Eqs. (4.1)--(4.6), (4.8): `IsRescaledYSolOn`, `IsRescaledYSol`,
  `IsComplexifiedRescaledYSolOn`, `IsSimplifiedYSol`, `IsPeriodicSectionYSol`, `linearizedOpL`,
  `twoPiMean`.
-/

public section

namespace Papers.arxiv_2511_13740

open Finset MeasureTheory

/-! ### Section 1 & Section 2: Nonlinear oscillator and quadratic invariant -/

/-- Classical solution on `U ⊆ ℝ` of a general second-order non-autonomous oscillator
`z''(t) + F(z(t), t) = 0`. -/
def IsGeneralOscillatorSolOn (U : Set ℝ) (F : ℝ → ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  ∀ t ∈ U, ContDiffAt ℝ 2 z t ∧ deriv (deriv z) t + F (z t) t = 0

/-- Defining equality for `IsGeneralOscillatorSolOn`. -/
theorem isGeneralOscillatorSolOn_def (U : Set ℝ) (F : ℝ → ℝ → ℝ) (z : ℝ → ℝ) :
    IsGeneralOscillatorSolOn U F z =
      ∀ t ∈ U, ContDiffAt ℝ 2 z t ∧ deriv (deriv z) t + F (z t) t = 0 := by rfl

@[simp]
theorem isGeneralOscillatorSolOn_iff (U : Set ℝ) (F : ℝ → ℝ → ℝ) (z : ℝ → ℝ) :
    IsGeneralOscillatorSolOn U F z ↔
      ∀ t ∈ U, ContDiffAt ℝ 2 z t ∧ deriv (deriv z) t + F (z t) t = 0 := by
  exact Iff.rfl

/-- Global `C²` solution on `ℝ` of a general second-order non-autonomous oscillator
`z''(t) + F(z(t), t) = 0`. -/
def IsGeneralOscillatorSol (F : ℝ → ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 z ∧ ∀ t : ℝ, deriv (deriv z) t + F (z t) t = 0

/-- Defining equality for `IsGeneralOscillatorSol`. -/
theorem isGeneralOscillatorSol_def (F : ℝ → ℝ → ℝ) (z : ℝ → ℝ) :
    IsGeneralOscillatorSol F z =
      (ContDiff ℝ 2 z ∧ ∀ t : ℝ, deriv (deriv z) t + F (z t) t = 0) := by rfl

@[simp]
theorem isGeneralOscillatorSol_iff (F : ℝ → ℝ → ℝ) (z : ℝ → ℝ) :
    IsGeneralOscillatorSol F z ↔
      ContDiff ℝ 2 z ∧ ∀ t : ℝ, deriv (deriv z) t + F (z t) t = 0 := by
  exact Iff.rfl

/-- Classical solution on `U ⊆ ℝ` of the time-dependent quadratic nonlinear oscillator
`z''(t) + ω^2 z(t) + g(t) z(t)^2 = 0`. -/
def IsNonlinearOscillatorSolOn (U : Set ℝ) (ω : ℝ) (g z : ℝ → ℝ) : Prop :=
  ∀ t ∈ U, ContDiffAt ℝ 2 z t ∧ deriv (deriv z) t + ω ^ 2 * z t + g t * (z t) ^ 2 = 0

/-- Defining equality for `IsNonlinearOscillatorSolOn`. -/
theorem isNonlinearOscillatorSolOn_def (U : Set ℝ) (ω : ℝ) (g z : ℝ → ℝ) :
    IsNonlinearOscillatorSolOn U ω g z =
      ∀ t ∈ U, ContDiffAt ℝ 2 z t ∧ deriv (deriv z) t + ω ^ 2 * z t + g t * (z t) ^ 2 = 0 := by
  rfl

@[simp]
theorem isNonlinearOscillatorSolOn_iff (U : Set ℝ) (ω : ℝ) (g z : ℝ → ℝ) :
    IsNonlinearOscillatorSolOn U ω g z ↔
      ∀ t ∈ U, ContDiffAt ℝ 2 z t ∧ deriv (deriv z) t + ω ^ 2 * z t + g t * (z t) ^ 2 = 0 := by
  exact Iff.rfl

/-- Compatibility between `IsNonlinearOscillatorSolOn` and `IsGeneralOscillatorSolOn`. -/
theorem isNonlinearOscillatorSolOn_iff_general (U : Set ℝ) (ω : ℝ) (g z : ℝ → ℝ) :
    IsNonlinearOscillatorSolOn U ω g z ↔
      IsGeneralOscillatorSolOn U (fun x t ↦ ω ^ 2 * x + g t * x ^ 2) z := by
  simp [add_assoc]

/-- Global `C²` solution on `ℝ` of the time-dependent quadratic nonlinear oscillator
`z''(t) + ω^2 z(t) + g(t) z^2 = 0`. -/
def IsNonlinearOscillatorSol (ω : ℝ) (g z : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 z ∧ ∀ t : ℝ, deriv (deriv z) t + ω ^ 2 * z t + g t * (z t) ^ 2 = 0

/-- Defining equality for `IsNonlinearOscillatorSol`. -/
theorem isNonlinearOscillatorSol_def (ω : ℝ) (g z : ℝ → ℝ) :
    IsNonlinearOscillatorSol ω g z =
      (ContDiff ℝ 2 z ∧ ∀ t : ℝ, deriv (deriv z) t + ω ^ 2 * z t + g t * (z t) ^ 2 = 0) := by
  rfl

@[simp]
theorem isNonlinearOscillatorSol_iff (ω : ℝ) (g z : ℝ → ℝ) :
    IsNonlinearOscillatorSol ω g z ↔
      ContDiff ℝ 2 z ∧ ∀ t : ℝ, deriv (deriv z) t + ω ^ 2 * z t + g t * (z t) ^ 2 = 0 := by
  exact Iff.rfl

/-- General quadratic-in-momentum first-integral ansatz
`I(z, p, t) = a₀(z, t) + a₁(z, t) p + a₂(t) p^2`. -/
def quadraticAnsatz (a₀ a₁ : ℝ → ℝ → ℝ) (a₂ : ℝ → ℝ) (z p t : ℝ) : ℝ :=
  a₀ z t + a₁ z t * p + a₂ t * p ^ 2

/-- Defining equality for `quadraticAnsatz`. -/
theorem quadraticAnsatz_def (a₀ a₁ : ℝ → ℝ → ℝ) (a₂ : ℝ → ℝ) :
    quadraticAnsatz a₀ a₁ a₂ = fun z p t ↦ a₀ z t + a₁ z t * p + a₂ t * p ^ 2 := by rfl

@[simp]
theorem quadraticAnsatz_apply (a₀ a₁ : ℝ → ℝ → ℝ) (a₂ : ℝ → ℝ) (z p t : ℝ) :
    quadraticAnsatz a₀ a₁ a₂ z p t = a₀ z t + a₁ z t * p + a₂ t * p ^ 2 := by rfl

/-- Leading momentum coefficient `a₂(t) = α₂(t)` in the quadratic ansatz. -/
def ansatzCoeffA2 (α₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  α₂ t

/-- Defining equality for `ansatzCoeffA2`. -/
theorem ansatzCoeffA2_def (α₂ : ℝ → ℝ) : ansatzCoeffA2 α₂ = α₂ := by rfl

@[simp]
theorem ansatzCoeffA2_apply (α₂ : ℝ → ℝ) (t : ℝ) : ansatzCoeffA2 α₂ t = α₂ t := by rfl

/-- Linear momentum coefficient `a₁(z, t) = -α₂'(t) z + α₁(t)` in the quadratic ansatz. -/
noncomputable def ansatzCoeffA1 (α₁ α₂ : ℝ → ℝ) (z t : ℝ) : ℝ :=
  -deriv α₂ t * z + α₁ t

/-- Defining equality for `ansatzCoeffA1`. -/
theorem ansatzCoeffA1_def (α₁ α₂ : ℝ → ℝ) :
    ansatzCoeffA1 α₁ α₂ = fun z t ↦ -deriv α₂ t * z + α₁ t := by rfl

@[simp]
theorem ansatzCoeffA1_apply (α₁ α₂ : ℝ → ℝ) (z t : ℝ) :
    ansatzCoeffA1 α₁ α₂ z t = -deriv α₂ t * z + α₁ t := by rfl

/-- Potential term `a₀(z, t)` in the quadratic ansatz, parameterized by `(α₀, α₁, α₂, g)`. -/
noncomputable def ansatzCoeffA0 (ω : ℝ) (α₀ α₁ α₂ g : ℝ → ℝ) (z t : ℝ) : ℝ :=
  ω ^ 2 * α₂ t * z ^ 2 + 2 / 3 * α₂ t * g t * z ^ 3 - deriv α₁ t * z +
    1 / 2 * deriv (deriv α₂) t * z ^ 2 + α₀ t

/-- Defining equality for `ansatzCoeffA0`. -/
theorem ansatzCoeffA0_def (ω : ℝ) (α₀ α₁ α₂ g : ℝ → ℝ) :
    ansatzCoeffA0 ω α₀ α₁ α₂ g = fun z t ↦
      ω ^ 2 * α₂ t * z ^ 2 + 2 / 3 * α₂ t * g t * z ^ 3 - deriv α₁ t * z +
        1 / 2 * deriv (deriv α₂) t * z ^ 2 + α₀ t := by rfl

@[simp]
theorem ansatzCoeffA0_apply (ω : ℝ) (α₀ α₁ α₂ g : ℝ → ℝ) (z t : ℝ) :
    ansatzCoeffA0 ω α₀ α₁ α₂ g z t =
      ω ^ 2 * α₂ t * z ^ 2 + 2 / 3 * α₂ t * g t * z ^ 3 - deriv α₁ t * z +
        1 / 2 * deriv (deriv α₂) t * z ^ 2 + α₀ t := by rfl

/-- Coupled determining differential system on `U ⊆ ℝ` ensuring conservation of the quadratic
first integral:
`α₁'' + ω^2 α₁ = 0`, `α₂''' + 4 ω^2 α₂' - 2 α₁ g = 0`, and `5 g α₂' + 2 α₂ g' = 0`. -/
def IsDeterminingSystemSolOn (U : Set ℝ) (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) : Prop :=
  ∀ t ∈ U, ContDiffAt ℝ 2 α₁ t ∧ ContDiffAt ℝ 3 α₂ t ∧ DifferentiableAt ℝ g t ∧
    deriv (deriv α₁) t + ω ^ 2 * α₁ t = 0 ∧
    deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
    5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0

/-- Defining equality for `IsDeterminingSystemSolOn`. -/
theorem isDeterminingSystemSolOn_def (U : Set ℝ) (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) :
    IsDeterminingSystemSolOn U ω α₁ α₂ g =
      ∀ t ∈ U, ContDiffAt ℝ 2 α₁ t ∧ ContDiffAt ℝ 3 α₂ t ∧ DifferentiableAt ℝ g t ∧
        deriv (deriv α₁) t + ω ^ 2 * α₁ t = 0 ∧
        deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
        5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := by rfl

@[simp]
theorem isDeterminingSystemSolOn_iff (U : Set ℝ) (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) :
    IsDeterminingSystemSolOn U ω α₁ α₂ g ↔
      ∀ t ∈ U, ContDiffAt ℝ 2 α₁ t ∧ ContDiffAt ℝ 3 α₂ t ∧ DifferentiableAt ℝ g t ∧
        deriv (deriv α₁) t + ω ^ 2 * α₁ t = 0 ∧
        deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
        5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := by exact Iff.rfl

/-- Global coupled determining differential system on `ℝ`. -/
def IsDeterminingSystemSol (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 α₁ ∧ ContDiff ℝ 3 α₂ ∧ Differentiable ℝ g ∧
    ∀ t : ℝ,
      deriv (deriv α₁) t + ω ^ 2 * α₁ t = 0 ∧
      deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
      5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0

/-- Defining equality for `IsDeterminingSystemSol`. -/
theorem isDeterminingSystemSol_def (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) :
    IsDeterminingSystemSol ω α₁ α₂ g =
      (ContDiff ℝ 2 α₁ ∧ ContDiff ℝ 3 α₂ ∧ Differentiable ℝ g ∧
        ∀ t : ℝ,
          deriv (deriv α₁) t + ω ^ 2 * α₁ t = 0 ∧
          deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
          5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) := by rfl

@[simp]
theorem isDeterminingSystemSol_iff (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) :
    IsDeterminingSystemSol ω α₁ α₂ g ↔
      ContDiff ℝ 2 α₁ ∧ ContDiff ℝ 3 α₂ ∧ Differentiable ℝ g ∧
        ∀ t : ℝ,
          deriv (deriv α₁) t + ω ^ 2 * α₁ t = 0 ∧
          deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
          5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := by exact Iff.rfl

/-- Nonlinear oscillator coupling law `g(t) = α₂(t)^(-5/2)` associated with a positive auxiliary
function `α₂`. -/
noncomputable def alpha2Coupling (α₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (α₂ t) ^ (-5 / 2 : ℝ)

/-- Defining equality for `alpha2Coupling`. -/
theorem alpha2Coupling_def (α₂ : ℝ → ℝ) :
    alpha2Coupling α₂ = fun t ↦ (α₂ t) ^ (-5 / 2 : ℝ) := by rfl

@[simp]
theorem alpha2Coupling_apply (α₂ : ℝ → ℝ) (t : ℝ) :
    alpha2Coupling α₂ t = (α₂ t) ^ (-5 / 2 : ℝ) := by rfl

/-- Oscillatory auxiliary function `α₁(t) = (1/2) C₁ cos(ω t) + (1/2) C₂ sin(ω t)` solving
`α₁'' + ω^2 α₁ = 0`. -/
noncomputable def harmonicAlpha1 (ω C₁ C₂ t : ℝ) : ℝ :=
  1 / 2 * C₁ * Real.cos (ω * t) + 1 / 2 * C₂ * Real.sin (ω * t)

/-- Defining equality for `harmonicAlpha1`. -/
theorem harmonicAlpha1_def (ω C₁ C₂ : ℝ) :
    harmonicAlpha1 ω C₁ C₂ =
      fun t ↦ 1 / 2 * C₁ * Real.cos (ω * t) + 1 / 2 * C₂ * Real.sin (ω * t) := by rfl

@[simp]
theorem harmonicAlpha1_apply (ω C₁ C₂ t : ℝ) :
    harmonicAlpha1 ω C₁ C₂ t =
      1 / 2 * C₁ * Real.cos (ω * t) + 1 / 2 * C₂ * Real.sin (ω * t) := by rfl

/-- Strictly positive `C³` solution on `U ⊆ ℝ` of the nonlinear third-order auxiliary equation
`α₂'''(t) + 4 ω^2 α₂'(t) - (C₁ cos(ω t) + C₂ sin(ω t)) α₂(t)^(-5/2) = 0`. -/
def IsAlpha2SolOn (U : Set ℝ) (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ U, ContDiffAt ℝ 3 α₂ t ∧ 0 < α₂ t ∧
    deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t -
      (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-5 / 2 : ℝ) = 0

/-- Defining equality for `IsAlpha2SolOn`. -/
theorem isAlpha2SolOn_def (U : Set ℝ) (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) :
    IsAlpha2SolOn U ω C₁ C₂ α₂ =
      ∀ t ∈ U, ContDiffAt ℝ 3 α₂ t ∧ 0 < α₂ t ∧
        deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t -
          (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-5 / 2 : ℝ) = 0 := by rfl

@[simp]
theorem isAlpha2SolOn_iff (U : Set ℝ) (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) :
    IsAlpha2SolOn U ω C₁ C₂ α₂ ↔
      ∀ t ∈ U, ContDiffAt ℝ 3 α₂ t ∧ 0 < α₂ t ∧
        deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t -
          (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-5 / 2 : ℝ) = 0 := by
  exact Iff.rfl

/-- Global strictly positive `C³` solution on `ℝ` of the nonlinear third-order auxiliary equation
`α₂'''(t) + 4 ω^2 α₂'(t) - (C₁ cos(ω t) + C₂ sin(ω t)) α₂(t)^(-5/2) = 0`. -/
def IsAlpha2Sol (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 α₂ ∧ ∀ t : ℝ, 0 < α₂ t ∧
    deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t -
      (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-5 / 2 : ℝ) = 0

/-- Defining equality for `IsAlpha2Sol`. -/
theorem isAlpha2Sol_def (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) :
    IsAlpha2Sol ω C₁ C₂ α₂ =
      (ContDiff ℝ 3 α₂ ∧ ∀ t : ℝ, 0 < α₂ t ∧
        deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t -
          (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-5 / 2 : ℝ) = 0) := by rfl

@[simp]
theorem isAlpha2Sol_iff (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) :
    IsAlpha2Sol ω C₁ C₂ α₂ ↔
      ContDiff ℝ 3 α₂ ∧ ∀ t : ℝ, 0 < α₂ t ∧
        deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t -
          (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-5 / 2 : ℝ) = 0 := by
  exact Iff.rfl

/-- Explicit quadratic first integral
`I(z, p, t) = α₂(t) p^2 - α₂'(t) z p + α₁(t) p + (ω^2 α₂(t) + (1/2) α₂''(t)) z^2`
`- α₁'(t) z + (2/3) α₂(t) g(t) z^3`. -/
noncomputable def quadraticInvariant (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (z p t : ℝ) : ℝ :=
  α₂ t * p ^ 2 - deriv α₂ t * z * p + α₁ t * p +
    (ω ^ 2 * α₂ t + 1 / 2 * deriv (deriv α₂) t) * z ^ 2 -
    deriv α₁ t * z + 2 / 3 * α₂ t * g t * z ^ 3

/-- Defining equality for `quadraticInvariant`. -/
theorem quadraticInvariant_def (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) :
    quadraticInvariant ω α₁ α₂ g = fun z p t ↦
      α₂ t * p ^ 2 - deriv α₂ t * z * p + α₁ t * p +
        (ω ^ 2 * α₂ t + 1 / 2 * deriv (deriv α₂) t) * z ^ 2 -
        deriv α₁ t * z + 2 / 3 * α₂ t * g t * z ^ 3 := by rfl

@[simp]
theorem quadraticInvariant_apply (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (z p t : ℝ) :
    quadraticInvariant ω α₁ α₂ g z p t =
      α₂ t * p ^ 2 - deriv α₂ t * z * p + α₁ t * p +
        (ω ^ 2 * α₂ t + 1 / 2 * deriv (deriv α₂) t) * z ^ 2 -
        deriv α₁ t * z + 2 / 3 * α₂ t * g t * z ^ 3 := by rfl

/-- Specialized quadratic invariant `(S4)` for `α₁ = harmonicAlpha1 ω C₁ C₂` and
`g = alpha2Coupling α₂`. -/
noncomputable def systemInvariant (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) (z p t : ℝ) : ℝ :=
  quadraticInvariant ω (harmonicAlpha1 ω C₁ C₂) α₂ (alpha2Coupling α₂) z p t

/-- Defining equality for `systemInvariant`. -/
theorem systemInvariant_def (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) :
    systemInvariant ω C₁ C₂ α₂ =
      quadraticInvariant ω (harmonicAlpha1 ω C₁ C₂) α₂ (alpha2Coupling α₂) := by rfl

@[simp]
theorem systemInvariant_apply (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) (z p t : ℝ) :
    systemInvariant ω C₁ C₂ α₂ z p t =
      quadraticInvariant ω (harmonicAlpha1 ω C₁ C₂) α₂ (alpha2Coupling α₂) z p t := by rfl

/-- Invariant level surface `{(z, p, t) ∈ ℝ × ℝ × ℝ | I(z, p, t) = K}` in extended phase space. -/
def invariantSurface (I : ℝ → ℝ → ℝ → ℝ) (K : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | I q.1 q.2.1 q.2.2 = K}

/-- Defining equality for `invariantSurface`. -/
theorem invariantSurface_def (I : ℝ → ℝ → ℝ → ℝ) (K : ℝ) :
    invariantSurface I K = {q | I q.1 q.2.1 q.2.2 = K} := by rfl

@[simp]
theorem mem_invariantSurface_iff (I : ℝ → ℝ → ℝ → ℝ) (K : ℝ) (q : ℝ × ℝ × ℝ) :
    q ∈ invariantSurface I K ↔ I q.1 q.2.1 q.2.2 = K := by exact Iff.rfl

/-! ### Section 3: Polynomial invariants and tube vs. torus integrability -/

/-- Evaluation of a bivariate polynomial in `(z, p)` of bidegree at most `(M, N)` with
time-dependent coefficient functions `c j k : ℝ → ℝ`:
`I(z, p, t) = ∑_{k=0}^N (∑_{j=0}^M c_{j,k}(t) z^j) p^k`. -/
def evalTimeBivarPoly (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ) (z p t : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), (∑ j ∈ range (M + 1), c j k t * z ^ j) * p ^ k

/-- Defining equality for `evalTimeBivarPoly`. -/
theorem evalTimeBivarPoly_def (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ) :
    evalTimeBivarPoly M N c = fun z p t ↦
      ∑ k ∈ range (N + 1), (∑ j ∈ range (M + 1), c j k t * z ^ j) * p ^ k := by rfl

@[simp]
theorem evalTimeBivarPoly_apply (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ) (z p t : ℝ) :
    evalTimeBivarPoly M N c z p t =
      ∑ k ∈ range (N + 1), (∑ j ∈ range (M + 1), c j k t * z ^ j) * p ^ k := by rfl

/-- Tube integrability for a general second-order non-autonomous oscillator
`z''(t) + F(z(t), t) = 0`: existence of a non-trivial polynomial invariant in `(z, p)` with `C¹`
time-dependent coefficients conserved along all local `C²` trajectories on open sets `U ⊆ ℝ`,
whose coefficient family has no positive common period `T > 0`. -/
def IsOscillatorTubeIntegrable (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ),
    (∀ j ≤ M, ∀ k ≤ N, ContDiff ℝ 1 (c j k)) ∧
    (∃ t : ℝ, ∃ j ≤ M, ∃ k ≤ N, (j ≠ 0 ∨ k ≠ 0) ∧ c j k t ≠ 0) ∧
    (∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsGeneralOscillatorSolOn U F z →
      ∀ t ∈ U, HasDerivAt (fun s ↦ evalTimeBivarPoly M N c (z s) (deriv z s) s) 0 t) ∧
    ¬ ∃ T > 0, ∀ j ≤ M, ∀ k ≤ N, Function.Periodic (c j k) T

/-- Defining equality for `IsOscillatorTubeIntegrable`. -/
theorem isOscillatorTubeIntegrable_def (F : ℝ → ℝ → ℝ) :
    IsOscillatorTubeIntegrable F =
      ∃ (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ),
        (∀ j ≤ M, ∀ k ≤ N, ContDiff ℝ 1 (c j k)) ∧
        (∃ t : ℝ, ∃ j ≤ M, ∃ k ≤ N, (j ≠ 0 ∨ k ≠ 0) ∧ c j k t ≠ 0) ∧
        (∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsGeneralOscillatorSolOn U F z →
          ∀ t ∈ U, HasDerivAt (fun s ↦ evalTimeBivarPoly M N c (z s) (deriv z s) s) 0 t) ∧
        ¬ ∃ T > 0, ∀ j ≤ M, ∀ k ≤ N, Function.Periodic (c j k) T := by rfl

@[simp]
theorem isOscillatorTubeIntegrable_iff (F : ℝ → ℝ → ℝ) :
    IsOscillatorTubeIntegrable F ↔
      ∃ (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ),
        (∀ j ≤ M, ∀ k ≤ N, ContDiff ℝ 1 (c j k)) ∧
        (∃ t : ℝ, ∃ j ≤ M, ∃ k ≤ N, (j ≠ 0 ∨ k ≠ 0) ∧ c j k t ≠ 0) ∧
        (∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsGeneralOscillatorSolOn U F z →
          ∀ t ∈ U, HasDerivAt (fun s ↦ evalTimeBivarPoly M N c (z s) (deriv z s) s) 0 t) ∧
        ¬ ∃ T > 0, ∀ j ≤ M, ∀ k ≤ N, Function.Periodic (c j k) T := by exact Iff.rfl

/-- Classical periodic (torus-type) polynomial integrability for a general second-order
non-autonomous oscillator `z''(t) + F(z(t), t) = 0`: existence of a non-trivial polynomial invariant
in `(z, p)` with `C¹` time-dependent coefficients conserved along all local `C²` trajectories, whose
coefficient functions share a positive common period `T > 0`. -/
def IsOscillatorTorusIntegrable (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ),
    (∀ j ≤ M, ∀ k ≤ N, ContDiff ℝ 1 (c j k)) ∧
    (∃ t : ℝ, ∃ j ≤ M, ∃ k ≤ N, (j ≠ 0 ∨ k ≠ 0) ∧ c j k t ≠ 0) ∧
    (∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsGeneralOscillatorSolOn U F z →
      ∀ t ∈ U, HasDerivAt (fun s ↦ evalTimeBivarPoly M N c (z s) (deriv z s) s) 0 t) ∧
    ∃ T > 0, ∀ j ≤ M, ∀ k ≤ N, Function.Periodic (c j k) T

/-- Defining equality for `IsOscillatorTorusIntegrable`. -/
theorem isOscillatorTorusIntegrable_def (F : ℝ → ℝ → ℝ) :
    IsOscillatorTorusIntegrable F =
      ∃ (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ),
        (∀ j ≤ M, ∀ k ≤ N, ContDiff ℝ 1 (c j k)) ∧
        (∃ t : ℝ, ∃ j ≤ M, ∃ k ≤ N, (j ≠ 0 ∨ k ≠ 0) ∧ c j k t ≠ 0) ∧
        (∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsGeneralOscillatorSolOn U F z →
          ∀ t ∈ U, HasDerivAt (fun s ↦ evalTimeBivarPoly M N c (z s) (deriv z s) s) 0 t) ∧
        ∃ T > 0, ∀ j ≤ M, ∀ k ≤ N, Function.Periodic (c j k) T := by rfl

@[simp]
theorem isOscillatorTorusIntegrable_iff (F : ℝ → ℝ → ℝ) :
    IsOscillatorTorusIntegrable F ↔
      ∃ (M N : ℕ) (c : ℕ → ℕ → ℝ → ℝ),
        (∀ j ≤ M, ∀ k ≤ N, ContDiff ℝ 1 (c j k)) ∧
        (∃ t : ℝ, ∃ j ≤ M, ∃ k ≤ N, (j ≠ 0 ∨ k ≠ 0) ∧ c j k t ≠ 0) ∧
        (∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsGeneralOscillatorSolOn U F z →
          ∀ t ∈ U, HasDerivAt (fun s ↦ evalTimeBivarPoly M N c (z s) (deriv z s) s) 0 t) ∧
        ∃ T > 0, ∀ j ≤ M, ∀ k ≤ N, Function.Periodic (c j k) T := by exact Iff.rfl

/-- Tube integrability for the quadratic nonlinear oscillator
`z''(t) + ω^2 z(t) + g(t) z(t)^2 = 0`. -/
def IsTubeIntegrable (ω : ℝ) (g : ℝ → ℝ) : Prop :=
  IsOscillatorTubeIntegrable (fun z t ↦ ω ^ 2 * z + g t * z ^ 2)

/-- Defining equality for `IsTubeIntegrable`. -/
theorem isTubeIntegrable_def (ω : ℝ) (g : ℝ → ℝ) :
    IsTubeIntegrable ω g =
      IsOscillatorTubeIntegrable (fun z t ↦ ω ^ 2 * z + g t * z ^ 2) := by rfl

@[simp]
theorem isTubeIntegrable_iff (ω : ℝ) (g : ℝ → ℝ) :
    IsTubeIntegrable ω g ↔
      IsOscillatorTubeIntegrable (fun z t ↦ ω ^ 2 * z + g t * z ^ 2) := by exact Iff.rfl

/-- Classical periodic (torus-type) polynomial integrability for the quadratic nonlinear
oscillator `z''(t) + ω^2 z(t) + g(t) z(t)^2 = 0`. -/
def IsTorusIntegrable (ω : ℝ) (g : ℝ → ℝ) : Prop :=
  IsOscillatorTorusIntegrable (fun z t ↦ ω ^ 2 * z + g t * z ^ 2)

/-- Defining equality for `IsTorusIntegrable`. -/
theorem isTorusIntegrable_def (ω : ℝ) (g : ℝ → ℝ) :
    IsTorusIntegrable ω g =
      IsOscillatorTorusIntegrable (fun z t ↦ ω ^ 2 * z + g t * z ^ 2) := by rfl

@[simp]
theorem isTorusIntegrable_iff (ω : ℝ) (g : ℝ → ℝ) :
    IsTorusIntegrable ω g ↔
      IsOscillatorTorusIntegrable (fun z t ↦ ω ^ 2 * z + g t * z ^ 2) := by exact Iff.rfl

/-! ### Section 4: Rescaled auxiliary equations, linearized operator, and periodic mean -/

/-- Strictly positive `C³` solution on `U ⊆ ℝ` of the time-rescaled (`τ = ω t`) auxiliary equation
`y'''(τ) + 4 y'(τ) - ω^(-3) (C₁ cos τ + C₂ sin τ) y(τ)^(-5/2) = 0`. -/
def IsRescaledYSolOn (U : Set ℝ) (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ τ ∈ U, ContDiffAt ℝ 3 y τ ∧ 0 < y τ ∧
    deriv (deriv (deriv y)) τ + 4 * deriv y τ -
      (1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) * (y τ) ^ (-5 / 2 : ℝ) = 0

/-- Defining equality for `IsRescaledYSolOn`. -/
theorem isRescaledYSolOn_def (U : Set ℝ) (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) :
    IsRescaledYSolOn U ω C₁ C₂ y =
      ∀ τ ∈ U, ContDiffAt ℝ 3 y τ ∧ 0 < y τ ∧
        deriv (deriv (deriv y)) τ + 4 * deriv y τ -
          (1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) * (y τ) ^ (-5 / 2 : ℝ) = 0 := by rfl

@[simp]
theorem isRescaledYSolOn_iff (U : Set ℝ) (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) :
    IsRescaledYSolOn U ω C₁ C₂ y ↔
      ∀ τ ∈ U, ContDiffAt ℝ 3 y τ ∧ 0 < y τ ∧
        deriv (deriv (deriv y)) τ + 4 * deriv y τ -
          (1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) * (y τ) ^ (-5 / 2 : ℝ) = 0 := by
  exact Iff.rfl

/-- Global strictly positive `C³` solution on `ℝ` of the time-rescaled auxiliary equation. -/
def IsRescaledYSol (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
    deriv (deriv (deriv y)) τ + 4 * deriv y τ -
      (1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) * (y τ) ^ (-5 / 2 : ℝ) = 0

/-- Defining equality for `IsRescaledYSol`. -/
theorem isRescaledYSol_def (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) :
    IsRescaledYSol ω C₁ C₂ y =
      (ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
        deriv (deriv (deriv y)) τ + 4 * deriv y τ -
          (1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) * (y τ) ^ (-5 / 2 : ℝ) = 0) := by rfl

@[simp]
theorem isRescaledYSol_iff (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) :
    IsRescaledYSol ω C₁ C₂ y ↔
      ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
        deriv (deriv (deriv y)) τ + 4 * deriv y τ -
          (1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) * (y τ) ^ (-5 / 2 : ℝ) = 0 := by
  exact Iff.rfl

/-- Real-valued non-vanishing `C³` solution on `U ⊆ ℝ` of the rescaled equation interpreted over
`ℂ` via principal complex power `(y(τ) : ℂ)^(-5/2)`, modeling the positivity proof in
Subsection 4.2 without real-power junk values on negative arguments. -/
def IsComplexifiedRescaledYSolOn (U : Set ℝ) (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ τ ∈ U, ContDiffAt ℝ 3 y τ ∧ y τ ≠ 0 ∧
    ((deriv (deriv (deriv y)) τ + 4 * deriv y τ : ℝ) : ℂ) =
      (((1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) : ℝ) : ℂ) *
        (y τ : ℂ) ^ (-5 / 2 : ℂ)

/-- Defining equality for `IsComplexifiedRescaledYSolOn`. -/
theorem isComplexifiedRescaledYSolOn_def (U : Set ℝ) (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) :
    IsComplexifiedRescaledYSolOn U ω C₁ C₂ y =
      ∀ τ ∈ U, ContDiffAt ℝ 3 y τ ∧ y τ ≠ 0 ∧
        ((deriv (deriv (deriv y)) τ + 4 * deriv y τ : ℝ) : ℂ) =
          (((1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) : ℝ) : ℂ) *
            (y τ : ℂ) ^ (-5 / 2 : ℂ) := by rfl

@[simp]
theorem isComplexifiedRescaledYSolOn_iff (U : Set ℝ) (ω C₁ C₂ : ℝ) (y : ℝ → ℝ) :
    IsComplexifiedRescaledYSolOn U ω C₁ C₂ y ↔
      ∀ τ ∈ U, ContDiffAt ℝ 3 y τ ∧ y τ ≠ 0 ∧
        ((deriv (deriv (deriv y)) τ + 4 * deriv y τ : ℝ) : ℂ) =
          (((1 / ω ^ 3) * (C₁ * Real.cos τ + C₂ * Real.sin τ) : ℝ) : ℂ) *
            (y τ : ℂ) ^ (-5 / 2 : ℂ) := by exact Iff.rfl

/-- Global strictly positive `C³` solution of the phase-reduced single-cosine equation
`y'''(τ) + 4 y'(τ) = ε cos τ · y(τ)^(-5/2)`. -/
def IsSimplifiedYSol (ε : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
    deriv (deriv (deriv y)) τ + 4 * deriv y τ = ε * Real.cos τ * (y τ) ^ (-5 / 2 : ℝ)

/-- Defining equality for `IsSimplifiedYSol`. -/
theorem isSimplifiedYSol_def (ε : ℝ) (y : ℝ → ℝ) :
    IsSimplifiedYSol ε y =
      (ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
        deriv (deriv (deriv y)) τ + 4 * deriv y τ = ε * Real.cos τ * (y τ) ^ (-5 / 2 : ℝ)) := by
  rfl

@[simp]
theorem isSimplifiedYSol_iff (ε : ℝ) (y : ℝ → ℝ) :
    IsSimplifiedYSol ε y ↔
      ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
        deriv (deriv (deriv y)) τ + 4 * deriv y τ = ε * Real.cos τ * (y τ) ^ (-5 / 2 : ℝ) := by
  exact Iff.rfl

/-- Global strictly positive `C³` solution of the periodicity-section equation
`y'''(τ) + 4 y'(τ) + ε y(τ)^(-5/2) cos τ = 0`. -/
def IsPeriodicSectionYSol (ε : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
    deriv (deriv (deriv y)) τ + 4 * deriv y τ + ε * (y τ) ^ (-5 / 2 : ℝ) * Real.cos τ = 0

/-- Defining equality for `IsPeriodicSectionYSol`. -/
theorem isPeriodicSectionYSol_def (ε : ℝ) (y : ℝ → ℝ) :
    IsPeriodicSectionYSol ε y =
      (ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
        deriv (deriv (deriv y)) τ + 4 * deriv y τ + ε * (y τ) ^ (-5 / 2 : ℝ) * Real.cos τ = 0) := by
  rfl

@[simp]
theorem isPeriodicSectionYSol_iff (ε : ℝ) (y : ℝ → ℝ) :
    IsPeriodicSectionYSol ε y ↔
      ContDiff ℝ 3 y ∧ ∀ τ : ℝ, 0 < y τ ∧
        deriv (deriv (deriv y)) τ + 4 * deriv y τ + ε * (y τ) ^ (-5 / 2 : ℝ) * Real.cos τ = 0 := by
  exact Iff.rfl

/-- Linearized differential operator `L(u)(τ) = u'''(τ) + 4 u'(τ)`. -/
noncomputable def linearizedOpL (u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv (deriv (deriv u)) τ + 4 * deriv u τ

/-- Defining equality for `linearizedOpL`. -/
theorem linearizedOpL_def (u : ℝ → ℝ) :
    linearizedOpL u = fun τ ↦ deriv (deriv (deriv u)) τ + 4 * deriv u τ := by rfl

@[simp]
theorem linearizedOpL_apply (u : ℝ → ℝ) (τ : ℝ) :
    linearizedOpL u τ = deriv (deriv (deriv u)) τ + 4 * deriv u τ := by rfl

/-- Mean value `(1 / (2π)) ∫_0^(2π) y(τ) dτ` over one `2π` period. -/
noncomputable def twoPiMean (y : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ τ in (0 : ℝ)..(2 * Real.pi), y τ

/-- Defining equality for `twoPiMean`. -/
theorem twoPiMean_def :
    twoPiMean = fun y : ℝ → ℝ ↦ (1 / (2 * Real.pi)) * ∫ τ in (0 : ℝ)..(2 * Real.pi), y τ := by rfl

@[simp]
theorem twoPiMean_apply (y : ℝ → ℝ) :
    twoPiMean y = (1 / (2 * Real.pi)) * ∫ τ in (0 : ℝ)..(2 * Real.pi), y τ := by rfl

end Papers.arxiv_2511_13740
