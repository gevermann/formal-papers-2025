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

public import Papers.arxiv_2511_13740.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbation-Theoretic Computation of the Auxiliary Function `y(τ)`

Formalization of Section 5 of `arXiv:2511.13740v1` under standard Lean axioms: Volterra and
exponential master-equation reductions, exact terms `pertRho0`–`pertRho3`, `compositeYOrder2`,
`pertYOrder3`, `O(ε⁴)` and `O(ε³)` ODE residual bounds, scaling invariance, and erratum `(5.14)`.

## Source correspondence

- Source: `paper.tex` (`arXiv:2511.13740v1`), Section 5.
- Eqs. (5.1)--(5.11): `isSimplifiedYSol_iff_volterra`, `volterra_iff_expMaster`,
  `pertRho0`--`pertRho2` and IVPs.
- Eqs. (5.12)--(5.13): `compositeYOrder2`, `effectiveEpsilon`, `validityHorizon`, scaling & bound.
- Eqs. (5.14)--(5.17), Sec. 5.2: `printedF3`, counterexample, `pertRho3`, `pertYOrder3`,
  residuals.
-/

public section

namespace Papers.arxiv_2511_13740

open MeasureTheory

/-! ### Perturbation definitions -/

/-- Zeroth-order exponential perturbation term `ρ₀ = log y₀`. -/
noncomputable def pertRho0 (y₀ : ℝ) : ℝ := Real.log y₀
/-- Defining equality for `pertRho0`. -/
theorem pertRho0_def : pertRho0 = fun y₀ ↦ Real.log y₀ := by rfl
@[simp] theorem pertRho0_apply (y₀ : ℝ) : pertRho0 y₀ = Real.log y₀ := by rfl

/-- First-order exponential perturbation term `ρ₁(τ) = y₀^(-7/2) (1/3 sin τ - 1/6 sin 2τ)`. -/
noncomputable def pertRho1 (y₀ τ : ℝ) : ℝ :=
  y₀ ^ (-7 / 2 : ℝ) * (1 / 3 * Real.sin τ - 1 / 6 * Real.sin (2 * τ))
/-- Defining equality for `pertRho1`. -/
theorem pertRho1_def : pertRho1 = fun y₀ τ ↦
    y₀ ^ (-7 / 2 : ℝ) * (1 / 3 * Real.sin τ - 1 / 6 * Real.sin (2 * τ)) := by rfl
@[simp] theorem pertRho1_apply (y₀ τ : ℝ) : pertRho1 y₀ τ =
    y₀ ^ (-7 / 2 : ℝ) * (1 / 3 * Real.sin τ - 1 / 6 * Real.sin (2 * τ)) := by rfl

/-- Second-order exponential perturbation term `ρ₂(τ)` with secular `5/96 τ sin 2τ` mode. -/
noncomputable def pertRho2 (y₀ τ : ℝ) : ℝ := y₀ ^ (-7 : ℝ) * (-5 / 288 - 1 / 24 * Real.cos τ +
  19 / 288 * Real.cos (2 * τ) - 1 / 72 * Real.cos (3 * τ) + 1 / 144 * Real.cos (4 * τ) +
  5 / 96 * τ * Real.sin (2 * τ))
/-- Defining equality for `pertRho2`. -/
theorem pertRho2_def : pertRho2 = fun y₀ τ ↦ y₀ ^ (-7 : ℝ) * (-5 / 288 - 1 / 24 * Real.cos τ +
    19 / 288 * Real.cos (2 * τ) - 1 / 72 * Real.cos (3 * τ) + 1 / 144 * Real.cos (4 * τ) +
    5 / 96 * τ * Real.sin (2 * τ)) := by rfl
@[simp] theorem pertRho2_apply (y₀ τ : ℝ) : pertRho2 y₀ τ = y₀ ^ (-7 : ℝ) * (-5 / 288 -
    1 / 24 * Real.cos τ + 19 / 288 * Real.cos (2 * τ) - 1 / 72 * Real.cos (3 * τ) +
    1 / 144 * Real.cos (4 * τ) + 5 / 96 * τ * Real.sin (2 * τ)) := by rfl

/-- Third-order exponential perturbation term `ρ₃(τ)`. -/
noncomputable def pertRho3 (y₀ τ : ℝ) : ℝ := (1 / (2592 * y₀ ^ (21 / 2 : ℝ))) * (-45 / 4 * τ +
  135 / 4 * τ * Real.cos τ - 45 / 2 * τ * Real.cos (2 * τ) + 45 / 4 * τ * Real.cos (3 * τ) -
  45 / 4 * τ * Real.cos (4 * τ) + 159 / 2 * Real.sin τ - 327 / 4 * Real.sin (2 * τ) +
  73 / 4 * Real.sin (3 * τ) + 69 / 8 * Real.sin (4 * τ) - 9 / 4 * Real.sin (5 * τ) +
  Real.sin (6 * τ))
/-- Defining equality for `pertRho3`. -/
theorem pertRho3_def : pertRho3 = fun y₀ τ ↦ (1 / (2592 * y₀ ^ (21 / 2 : ℝ))) * (-45 / 4 * τ +
    135 / 4 * τ * Real.cos τ - 45 / 2 * τ * Real.cos (2 * τ) + 45 / 4 * τ * Real.cos (3 * τ) -
    45 / 4 * τ * Real.cos (4 * τ) + 159 / 2 * Real.sin τ - 327 / 4 * Real.sin (2 * τ) +
    73 / 4 * Real.sin (3 * τ) + 69 / 8 * Real.sin (4 * τ) - 9 / 4 * Real.sin (5 * τ) +
    Real.sin (6 * τ)) := by rfl
@[simp] theorem pertRho3_apply (y₀ τ : ℝ) : pertRho3 y₀ τ = (1 / (2592 * y₀ ^ (21 / 2 : ℝ))) *
    (-45 / 4 * τ + 135 / 4 * τ * Real.cos τ - 45 / 2 * τ * Real.cos (2 * τ) +
      45 / 4 * τ * Real.cos (3 * τ) - 45 / 4 * τ * Real.cos (4 * τ) + 159 / 2 * Real.sin τ -
      327 / 4 * Real.sin (2 * τ) + 73 / 4 * Real.sin (3 * τ) + 69 / 8 * Real.sin (4 * τ) -
      9 / 4 * Real.sin (5 * τ) + Real.sin (6 * τ)) := by rfl

/-- Composite second-order polynomial approximation for `y(τ)`. -/
noncomputable def compositeYOrder2 (y₀ ε τ : ℝ) : ℝ :=
  y₀ * (1 + ε * pertRho1 y₀ τ + ε ^ 2 * (pertRho2 y₀ τ + 1 / 2 * (pertRho1 y₀ τ) ^ 2))
/-- Defining equality for `compositeYOrder2`. -/
theorem compositeYOrder2_def : compositeYOrder2 = fun y₀ ε τ ↦ y₀ *
    (1 + ε * pertRho1 y₀ τ + ε ^ 2 * (pertRho2 y₀ τ + 1 / 2 * (pertRho1 y₀ τ) ^ 2)) := by rfl
@[simp] theorem compositeYOrder2_apply (y₀ ε τ : ℝ) : compositeYOrder2 y₀ ε τ = y₀ *
    (1 + ε * pertRho1 y₀ τ + ε ^ 2 * (pertRho2 y₀ τ + 1 / 2 * (pertRho1 y₀ τ) ^ 2)) := by rfl

/-- Third-order strictly positive exponential approximation for `y(τ)`. -/
noncomputable def pertYOrder3 (y₀ ε τ : ℝ) : ℝ :=
  y₀ * Real.exp (ε * pertRho1 y₀ τ + ε ^ 2 * pertRho2 y₀ τ + ε ^ 3 * pertRho3 y₀ τ)
/-- Defining equality for `pertYOrder3`. -/
theorem pertYOrder3_def : pertYOrder3 = fun y₀ ε τ ↦
    y₀ * Real.exp (ε * pertRho1 y₀ τ + ε ^ 2 * pertRho2 y₀ τ + ε ^ 3 * pertRho3 y₀ τ) := by rfl
@[simp] theorem pertYOrder3_apply (y₀ ε τ : ℝ) : pertYOrder3 y₀ ε τ =
    y₀ * Real.exp (ε * pertRho1 y₀ τ + ε ^ 2 * pertRho2 y₀ τ + ε ^ 3 * pertRho3 y₀ τ) := by rfl

/-- Effective small parameter `ε_eff = ε y₀^(-7/2)`. -/
noncomputable def effectiveEpsilon (ε y₀ : ℝ) : ℝ := ε * y₀ ^ (-7 / 2 : ℝ)
/-- Defining equality for `effectiveEpsilon`. -/
theorem effectiveEpsilon_def : effectiveEpsilon = fun ε y₀ ↦ ε * y₀ ^ (-7 / 2 : ℝ) := by rfl
@[simp] theorem effectiveEpsilon_apply (ε y₀ : ℝ) :
    effectiveEpsilon ε y₀ = ε * y₀ ^ (-7 / 2 : ℝ) := by rfl

/-- Secular validity horizon `τ* = 96 y₀⁶ / (5 ε²)`. -/
noncomputable def validityHorizon (ε y₀ : ℝ) : ℝ := 96 * y₀ ^ 6 / (5 * ε ^ 2)
/-- Defining equality for `validityHorizon`. -/
theorem validityHorizon_def : validityHorizon = fun ε y₀ ↦ 96 * y₀ ^ 6 / (5 * ε ^ 2) := by rfl
@[simp] theorem validityHorizon_apply (ε y₀ : ℝ) :
    validityHorizon ε y₀ = 96 * y₀ ^ 6 / (5 * ε ^ 2) := by rfl

/-- Printed third-order Volterra source term `F₃(τ)` from the source text. -/
noncomputable def printedF3 (y₀ τ : ℝ) : ℝ := -(5 / 2) * Real.exp (-(5 / 2) * pertRho0 y₀) *
    (-(5 / 2) * pertRho2 y₀ τ + 25 / 8 * (pertRho1 y₀ τ) ^ 2) *
    (∫ s in (0 : ℝ)..τ, Real.exp (-(5 / 2) * pertRho0 y₀) * Real.cos s) -
  5 / 2 * Real.exp (-(5 / 2) * pertRho0 y₀) * (∫ s in (0 : ℝ)..τ, (-(5 / 2) * pertRho2 y₀ s +
    25 / 8 * (pertRho1 y₀ s) ^ 2) * Real.exp (-(5 / 2) * pertRho0 y₀) * Real.cos s)
/-- Defining equality for `printedF3`. -/
theorem printedF3_def : printedF3 = fun y₀ τ ↦ -(5 / 2) * Real.exp (-(5 / 2) * pertRho0 y₀) *
    (-(5 / 2) * pertRho2 y₀ τ + 25 / 8 * (pertRho1 y₀ τ) ^ 2) *
    (∫ s in (0 : ℝ)..τ, Real.exp (-(5 / 2) * pertRho0 y₀) * Real.cos s) -
    5 / 2 * Real.exp (-(5 / 2) * pertRho0 y₀) * (∫ s in (0 : ℝ)..τ, (-(5 / 2) * pertRho2 y₀ s +
      25 / 8 * (pertRho1 y₀ s) ^ 2) * Real.exp (-(5 / 2) * pertRho0 y₀) * Real.cos s) := by rfl
@[simp] theorem printedF3_apply (y₀ τ : ℝ) : printedF3 y₀ τ =
    -(5 / 2) * Real.exp (-(5 / 2) * pertRho0 y₀) * (-(5 / 2) * pertRho2 y₀ τ +
      25 / 8 * (pertRho1 y₀ τ) ^ 2) * (∫ s in (0 : ℝ)..τ, Real.exp (-(5 / 2) * pertRho0 y₀) *
      Real.cos s) - 5 / 2 * Real.exp (-(5 / 2) * pertRho0 y₀) * (∫ s in (0 : ℝ)..τ,
      (-(5 / 2) * pertRho2 y₀ s + 25 / 8 * (pertRho1 y₀ s) ^ 2) *
        Real.exp (-(5 / 2) * pertRho0 y₀) * Real.cos s) := by rfl

/-! ### Private trigonometric, derivative, and normalized perturbation helpers -/

private lemma sin_three (τ : ℝ) : Real.sin (3 * τ) = (4 * Real.cos τ ^ 2 - 1) * Real.sin τ := by
  rw [show 3 * τ = 2 * τ + τ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring
private lemma cos_three (τ : ℝ) : Real.cos (3 * τ) = 4 * Real.cos τ ^ 3 - 3 * Real.cos τ := by
  rw [show 3 * τ = 2 * τ + τ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination -2 * Real.cos τ * Real.sin_sq_add_cos_sq τ
private lemma sin_four (τ : ℝ) : Real.sin (4 * τ) =
    (8 * Real.cos τ ^ 3 - 4 * Real.cos τ) * Real.sin τ := by
  rw [show 4 * τ = 2 * (2 * τ) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
  ring
private lemma cos_four (τ : ℝ) : Real.cos (4 * τ) = 8 * Real.cos τ ^ 4 - 8 * Real.cos τ ^ 2 + 1 :=
  by rw [show 4 * τ = 2 * (2 * τ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring
private lemma sin_five (τ : ℝ) : Real.sin (5 * τ) =
    (16 * Real.cos τ ^ 4 - 12 * Real.cos τ ^ 2 + 1) * Real.sin τ := by
  rw [show 5 * τ = 4 * τ + τ by ring, Real.sin_add, sin_four, cos_four]; ring
private lemma cos_five (τ : ℝ) : Real.cos (5 * τ) =
    16 * Real.cos τ ^ 5 - 20 * Real.cos τ ^ 3 + 5 * Real.cos τ := by
  rw [show 5 * τ = 4 * τ + τ by ring, Real.cos_add, cos_four, sin_four]
  have hs := Real.sin_sq τ; ring_nf; simp only [hs]; ring
private lemma sin_six (τ : ℝ) : Real.sin (6 * τ) =
    (32 * Real.cos τ ^ 5 - 32 * Real.cos τ ^ 3 + 6 * Real.cos τ) * Real.sin τ := by
  rw [show 6 * τ = 2 * (3 * τ) by ring, Real.sin_two_mul, sin_three, cos_three]; ring
private lemma cos_six (τ : ℝ) : Real.cos (6 * τ) =
    32 * Real.cos τ ^ 6 - 48 * Real.cos τ ^ 4 + 18 * Real.cos τ ^ 2 - 1 := by
  rw [show 6 * τ = 2 * (3 * τ) by ring, Real.cos_two_mul, cos_three]; ring

private lemma hdCmId (c τ : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c τ := by
  simpa using (hasDerivAt_id τ).const_mul c
private lemma hdCos (c a τ : ℝ) :
    HasDerivAt (fun t ↦ c * Real.cos (a * t)) (-c * a * Real.sin (a * τ)) τ :=
  (((Real.hasDerivAt_cos (a * τ)).comp τ (hdCmId a τ)).const_mul c).congr_deriv (by ring)
private lemma hdSin (c a τ : ℝ) :
    HasDerivAt (fun t ↦ c * Real.sin (a * t)) (c * a * Real.cos (a * τ)) τ :=
  (((Real.hasDerivAt_sin (a * τ)).comp τ (hdCmId a τ)).const_mul c).congr_deriv (by ring)
private lemma hdCos1 (c τ : ℝ) : HasDerivAt (fun t ↦ c * Real.cos t) (-c * Real.sin τ) τ :=
  ((Real.hasDerivAt_cos τ).const_mul c).congr_deriv (by ring)
private lemma hdSin1 (c τ : ℝ) : HasDerivAt (fun t ↦ c * Real.sin t) (c * Real.cos τ) τ :=
  ((Real.hasDerivAt_sin τ).const_mul c).congr_deriv (by ring)
private lemma hdTCos1 (c τ : ℝ) :
    HasDerivAt (fun t ↦ c * t * Real.cos t) (c * Real.cos τ - c * τ * Real.sin τ) τ :=
  ((hdCmId c τ).mul (Real.hasDerivAt_cos τ)).congr_deriv (by ring)
private lemma hdTSin1 (c τ : ℝ) :
    HasDerivAt (fun t ↦ c * t * Real.sin t) (c * Real.sin τ + c * τ * Real.cos τ) τ :=
  ((hdCmId c τ).mul (Real.hasDerivAt_sin τ)).congr_deriv (by ring)
private lemma hdTCos (c a τ : ℝ) : HasDerivAt (fun t ↦ c * t * Real.cos (a * t))
    (c * Real.cos (a * τ) - c * a * τ * Real.sin (a * τ)) τ :=
  ((hdCmId c τ).mul ((Real.hasDerivAt_cos (a * τ)).comp τ (hdCmId a τ))).congr_deriv
    (by dsimp [Function.comp]; ring)
private lemma hdTSin (c a τ : ℝ) : HasDerivAt (fun t ↦ c * t * Real.sin (a * t))
    (c * Real.sin (a * τ) + c * a * τ * Real.cos (a * τ)) τ :=
  ((hdCmId c τ).mul ((Real.hasDerivAt_sin (a * τ)).comp τ (hdCmId a τ))).congr_deriv
    (by dsimp [Function.comp]; ring)

private noncomputable def rho1B (τ : ℝ) : ℝ := 1 / 3 * Real.sin τ - 1 / 6 * Real.sin (2 * τ)
private noncomputable def rho1D1 (τ : ℝ) : ℝ := 1 / 3 * Real.cos τ - 1 / 3 * Real.cos (2 * τ)
private noncomputable def rho1D2 (τ : ℝ) : ℝ := -(1 / 3) * Real.sin τ + 2 / 3 * Real.sin (2 * τ)
private noncomputable def rho1D3 (τ : ℝ) : ℝ := -(1 / 3) * Real.cos τ + 4 / 3 * Real.cos (2 * τ)
private noncomputable def rho2B (τ : ℝ) : ℝ := -5 / 288 - 1 / 24 * Real.cos τ +
  19 / 288 * Real.cos (2 * τ) - 1 / 72 * Real.cos (3 * τ) + 1 / 144 * Real.cos (4 * τ) +
  5 / 96 * τ * Real.sin (2 * τ)
private noncomputable def rho2D1 (τ : ℝ) : ℝ := 1 / 24 * Real.sin τ -
  23 / 288 * Real.sin (2 * τ) + 1 / 24 * Real.sin (3 * τ) - 1 / 36 * Real.sin (4 * τ) +
  5 / 48 * τ * Real.cos (2 * τ)
private noncomputable def rho2D2 (τ : ℝ) : ℝ := 1 / 24 * Real.cos τ - 1 / 18 * Real.cos (2 * τ) +
  1 / 8 * Real.cos (3 * τ) - 1 / 9 * Real.cos (4 * τ) - 5 / 24 * τ * Real.sin (2 * τ)
private noncomputable def rho2D3 (τ : ℝ) : ℝ := -(1 / 24) * Real.sin τ -
  7 / 72 * Real.sin (2 * τ) - 3 / 8 * Real.sin (3 * τ) + 4 / 9 * Real.sin (4 * τ) -
  5 / 12 * τ * Real.cos (2 * τ)
private noncomputable def rho3B (τ : ℝ) : ℝ := (1 / 2592 : ℝ) * (-45 / 4 * τ +
  135 / 4 * τ * Real.cos τ - 45 / 2 * τ * Real.cos (2 * τ) + 45 / 4 * τ * Real.cos (3 * τ) -
  45 / 4 * τ * Real.cos (4 * τ) + 159 / 2 * Real.sin τ - 327 / 4 * Real.sin (2 * τ) +
  73 / 4 * Real.sin (3 * τ) + 69 / 8 * Real.sin (4 * τ) - 9 / 4 * Real.sin (5 * τ) +
  Real.sin (6 * τ))
private noncomputable def rho3D1 (τ : ℝ) : ℝ := (1 / 2592 : ℝ) * (-45 / 4 + 453 / 4 * Real.cos τ -
  186 * Real.cos (2 * τ) + 66 * Real.cos (3 * τ) + 93 / 4 * Real.cos (4 * τ) -
  45 / 4 * Real.cos (5 * τ) + 6 * Real.cos (6 * τ) - 135 / 4 * τ * Real.sin τ +
  45 * τ * Real.sin (2 * τ) - 135 / 4 * τ * Real.sin (3 * τ) + 45 * τ * Real.sin (4 * τ))
private noncomputable def rho3D2 (τ : ℝ) : ℝ := (1 / 2592 : ℝ) * (-147 * Real.sin τ +
  417 * Real.sin (2 * τ) - 927 / 4 * Real.sin (3 * τ) - 48 * Real.sin (4 * τ) +
  225 / 4 * Real.sin (5 * τ) - 36 * Real.sin (6 * τ) - 135 / 4 * τ * Real.cos τ +
  90 * τ * Real.cos (2 * τ) - 405 / 4 * τ * Real.cos (3 * τ) + 180 * τ * Real.cos (4 * τ))
private noncomputable def rho3D3 (τ : ℝ) : ℝ := (1 / 2592 : ℝ) * (-723 / 4 * Real.cos τ +
  924 * Real.cos (2 * τ) - 1593 / 2 * Real.cos (3 * τ) - 12 * Real.cos (4 * τ) +
  1125 / 4 * Real.cos (5 * τ) - 216 * Real.cos (6 * τ) + 135 / 4 * τ * Real.sin τ -
  180 * τ * Real.sin (2 * τ) + 1215 / 4 * τ * Real.sin (3 * τ) - 720 * τ * Real.sin (4 * τ))

private lemma hd_rho1B (τ : ℝ) : HasDerivAt rho1B (rho1D1 τ) τ :=
  ((hdSin1 (1 / 3) τ).sub (hdSin (1 / 6) 2 τ)).congr_deriv (by simp only [rho1D1]; ring)
private lemma hd_rho1D1 (τ : ℝ) : HasDerivAt rho1D1 (rho1D2 τ) τ :=
  ((hdCos1 (1 / 3) τ).sub (hdCos (1 / 3) 2 τ)).congr_deriv (by simp only [rho1D2]; ring)
private lemma hd_rho1D2 (τ : ℝ) : HasDerivAt rho1D2 (rho1D3 τ) τ :=
  ((hdSin1 (-(1 / 3)) τ).add (hdSin (2 / 3) 2 τ)).congr_deriv (by simp only [rho1D3]; ring)
private lemma hd_rho2B (τ : ℝ) : HasDerivAt rho2B (rho2D1 τ) τ :=
  ((((((hasDerivAt_const τ (-5 / 288)).sub (hdCos1 (1 / 24) τ)).add (hdCos (19 / 288) 2 τ)).sub
    (hdCos (1 / 72) 3 τ)).add (hdCos (1 / 144) 4 τ)).add (hdTSin (5 / 96) 2 τ)).congr_deriv
    (by simp only [rho2D1]; ring)
private lemma hd_rho2D1 (τ : ℝ) : HasDerivAt rho2D1 (rho2D2 τ) τ :=
  (((((hdSin1 (1 / 24) τ).sub (hdSin (23 / 288) 2 τ)).add (hdSin (1 / 24) 3 τ)).sub
    (hdSin (1 / 36) 4 τ)).add (hdTCos (5 / 48) 2 τ)).congr_deriv (by simp only [rho2D2]; ring)
private lemma hd_rho2D2 (τ : ℝ) : HasDerivAt rho2D2 (rho2D3 τ) τ :=
  (((((hdCos1 (1 / 24) τ).sub (hdCos (1 / 18) 2 τ)).add (hdCos (1 / 8) 3 τ)).sub
    (hdCos (1 / 9) 4 τ)).sub (hdTSin (5 / 24) 2 τ)).congr_deriv (by simp only [rho2D3]; ring)
private lemma hd_rho3B (τ : ℝ) : HasDerivAt rho3B (rho3D1 τ) τ :=
  ((((((((((((hdCmId (-45 / 4) τ).add (hdTCos1 (135 / 4) τ)).sub (hdTCos (45 / 2) 2 τ)).add
    (hdTCos (45 / 4) 3 τ)).sub (hdTCos (45 / 4) 4 τ)).add (hdSin1 (159 / 2) τ)).sub
    (hdSin (327 / 4) 2 τ)).add (hdSin (73 / 4) 3 τ)).add (hdSin (69 / 8) 4 τ)).sub
    (hdSin (9 / 4) 5 τ)).add ((Real.hasDerivAt_sin (6 * τ)).comp τ (hdCmId 6 τ))).const_mul
    (1 / 2592)).congr_deriv (by simp only [rho3D1]; ring)
private lemma hd_rho3D1 (τ : ℝ) : HasDerivAt rho3D1 (rho3D2 τ) τ :=
  ((((((((((((hasDerivAt_const τ (-45 / 4)).add (hdCos1 (453 / 4) τ)).sub (hdCos 186 2 τ)).add
    (hdCos 66 3 τ)).add (hdCos (93 / 4) 4 τ)).sub (hdCos (45 / 4) 5 τ)).add (hdCos 6 6 τ)).sub
    (hdTSin1 (135 / 4) τ)).add (hdTSin 45 2 τ)).sub (hdTSin (135 / 4) 3 τ)).add (hdTSin 45 4
    τ)).const_mul (1 / 2592)).congr_deriv (by simp only [rho3D2]; ring)
private lemma hd_rho3D2 (τ : ℝ) : HasDerivAt rho3D2 (rho3D3 τ) τ :=
  (((((((((((hdSin1 (-147) τ).add (hdSin 417 2 τ)).sub (hdSin (927 / 4) 3 τ)).sub (hdSin 48 4
    τ)).add (hdSin (225 / 4) 5 τ)).sub (hdSin 36 6 τ)).sub (hdTCos1 (135 / 4) τ)).add (hdTCos 90 2
    τ)).sub (hdTCos (405 / 4) 3 τ)).add (hdTCos 180 4 τ)).const_mul (1 / 2592)).congr_deriv
    (by simp only [rho3D3]; ring)

private lemma pertRho1_eq (y₀ τ : ℝ) : pertRho1 y₀ τ = y₀ ^ (-7 / 2 : ℝ) * rho1B τ := rfl
private lemma pertRho2_eq (y₀ τ : ℝ) : pertRho2 y₀ τ = y₀ ^ (-7 : ℝ) * rho2B τ := rfl
private lemma pertRho3_eq {y₀ : ℝ} (hy₀ : 0 < y₀) (τ : ℝ) :
    pertRho3 y₀ τ = y₀ ^ (-21 / 2 : ℝ) * rho3B τ := by
  rw [pertRho3, rho3B, show (-21 / 2 : ℝ) = -(21 / 2) by ring, Real.rpow_neg hy₀.le, one_div]
  ring
private lemma rpow_sq {y₀ : ℝ} (hy₀ : 0 < y₀) : (y₀ ^ (-7 / 2 : ℝ)) ^ 2 = y₀ ^ (-7 : ℝ) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy₀.le]; norm_num
private lemma rpow_cube {y₀ : ℝ} (hy₀ : 0 < y₀) : (y₀ ^ (-7 / 2 : ℝ)) ^ 3 = y₀ ^ (-21 / 2 : ℝ) :=
  by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hy₀.le]; norm_num
private lemma deriv_cmul_eq {c : ℝ} {f g f' : ℝ → ℝ} (hfg : ∀ t, f t = c * g t)
    (hf' : ∀ t, HasDerivAt g (f' t) t) (τ : ℝ) : deriv f τ = c * f' τ := by
  rw [show f = fun t ↦ c * g t from funext hfg]; exact ((hf' τ).const_mul c).deriv
private lemma deriv2_cmul_eq {c : ℝ} {f g f' f'' : ℝ → ℝ} (hfg : ∀ t, f t = c * g t)
    (hf' : ∀ t, HasDerivAt g (f' t) t) (hf'' : ∀ t, HasDerivAt f' (f'' t) t) (τ : ℝ) :
    deriv (deriv f) τ = c * f'' τ := deriv_cmul_eq (deriv_cmul_eq hfg hf') hf'' τ

private noncomputable def i1B (τ : ℝ) : ℝ :=
  -1 / 36 + 1 / 12 * Real.cos τ - 1 / 12 * Real.cos (2 * τ) + 1 / 36 * Real.cos (3 * τ)
private noncomputable def i2B (τ : ℝ) : ℝ := 5 / 192 * Real.sin τ + 5 / 144 * Real.sin (2 * τ) -
  85 / 1152 * Real.sin (3 * τ) + 5 / 192 * Real.sin (4 * τ) - 7 / 1152 * Real.sin (5 * τ) -
  5 / 144 * τ + 25 / 384 * τ * Real.cos τ + 25 / 1152 * τ * Real.cos (3 * τ)

private lemma integral_rho1B_cos (τ : ℝ) : ∫ s in (0 : ℝ)..τ, rho1B s * Real.cos s = i1B τ := by
  have hd x (_ : x ∈ Set.uIcc (0 : ℝ) τ) : HasDerivAt i1B (rho1B x * Real.cos x) x :=
    ((((hasDerivAt_const x (-1 / 36)).add (hdCos1 (1 / 12) x)).sub (hdCos (1 / 12) 2 x)).add
      (hdCos (1 / 36) 3 x)).congr_deriv (by simp only [rho1B, Real.sin_two_mul, sin_three]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by simp only [rho1B]; fun_prop) 0 τ)]; simp [i1B]; norm_num
private lemma integral_rho2_rho1_cos (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, (-(5 / 2) * rho2B s + 25 / 8 * (rho1B s) ^ 2) * Real.cos s = i2B τ := by
  have hd x (_ : x ∈ Set.uIcc (0 : ℝ) τ) :
      HasDerivAt i2B ((-(5 / 2) * rho2B x + 25 / 8 * (rho1B x) ^ 2) * Real.cos x) x := by
    refine ((((((((hdSin1 (5 / 192) x).add (hdSin (5 / 144) 2 x)).sub (hdSin (85 / 1152) 3 x)).add
      (hdSin (5 / 192) 4 x)).sub (hdSin (7 / 1152) 5 x)).sub (hdCmId (5 / 144) x)).add
      (hdTCos1 (25 / 384) x)).add (hdTCos (25 / 1152) 3 x)).congr_deriv ?_
    simp only [rho2B, rho1B, Real.sin_two_mul, Real.cos_two_mul, sin_three, cos_three, cos_four,
      cos_five]; have hs := Real.sin_sq x; ring_nf; simp only [hs]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by simp only [rho2B, rho1B]; fun_prop) 0 τ)]; simp [i2B]
private lemma integral_pertRho1_cos (y₀ τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, pertRho1 y₀ s * Real.cos s = y₀ ^ (-7 / 2 : ℝ) * i1B τ := by
  simp only [pertRho1_eq, mul_assoc, intervalIntegral.integral_const_mul, integral_rho1B_cos]

/-! ### Volterra and exponential master equations -/

/-- Equivalence between the simplified third-order ODE `IsSimplifiedYSol ε y` and the integrated
Volterra form `y''(τ) + 4 y(τ) = y₀'' + 4 y₀ + ε ∫₀^τ y(s)^(-5/2) cos s ds`. -/
theorem isSimplifiedYSol_iff_volterra (ε : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ 3 y)
    (y₀ y₀'' : ℝ) (hy₀ : y 0 = y₀) (hy₀'' : deriv (deriv y) 0 = y₀'') :
    IsSimplifiedYSol ε y ↔ ∀ τ : ℝ, 0 < y τ ∧ deriv (deriv y) τ + 4 * y τ =
      y₀'' + 4 * y₀ + ε * ∫ s in (0 : ℝ)..τ, (y s) ^ (-5 / 2 : ℝ) * Real.cos s := by
  let F τ := deriv (deriv y) τ + 4 * y τ
  have hF τ : HasDerivAt F (deriv (deriv (deriv y)) τ + 4 * deriv y τ) τ :=
    (((hy.deriv' (n := 2)).deriv' (n := 1)).differentiable (by simp) τ).hasDerivAt.add
      ((hy.differentiable (by simp) τ).hasDerivAt.const_mul 4)
  have hc (hp : ∀ τ, 0 < y τ) : Continuous (fun s ↦ (y s) ^ (-5 / 2 : ℝ) * Real.cos s) :=
    (hy.continuous.rpow_const fun s ↦ Or.inl (hp s).ne').mul Real.continuous_cos
  rw [isSimplifiedYSol_iff]; constructor
  · rintro ⟨_, hsol⟩ τ; refine ⟨(hsol τ).1, ?_⟩
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt F (ε * ((y s) ^ (-5 / 2 : ℝ) * Real.cos s)) s :=
      fun s _ ↦ (hF s).congr_deriv (by rw [(hsol s).2]; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (hc fun s ↦ (hsol s).1)).intervalIntegrable 0 τ)
    rw [intervalIntegral.integral_const_mul] at hint
    linarith [show F 0 = y₀'' + 4 * y₀ by simp [F, hy₀, hy₀'']]
  · intro hvol; refine ⟨hy, fun τ ↦ ⟨(hvol τ).1, ?_⟩⟩
    have hci := hc fun s ↦ (hvol s).1
    have hI : HasDerivAt F (0 + ε * ((y τ) ^ (-5 / 2 : ℝ) * Real.cos τ)) τ :=
      ((hasDerivAt_const τ (y₀'' + 4 * y₀)).add ((intervalIntegral.integral_hasDerivAt_right
        (hci.intervalIntegrable 0 τ) hci.stronglyMeasurable.stronglyMeasurableAtFilter
        hci.continuousAt).const_mul ε)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ (hvol t).2)
    linarith [(hF τ).unique hI]

/-- Equivalence between the zero-slope/zero-curvature Volterra equation under `y(τ) = exp(ρ(τ))`
and the exponential master equation. -/
theorem volterra_iff_expMaster (ε y₀ : ℝ) (hy₀ : 0 < y₀) {y ρ : ℝ → ℝ}
    (hy : y = fun τ ↦ Real.exp (ρ τ)) (hρ : ContDiff ℝ 2 ρ) :
    (y 0 = y₀ ∧ deriv y 0 = 0 ∧ deriv (deriv y) 0 = 0 ∧ ∀ τ : ℝ, 0 < y τ ∧
      deriv (deriv y) τ + 4 * y τ =
        4 * y₀ + ε * ∫ s in (0 : ℝ)..τ, (y s) ^ (-5 / 2 : ℝ) * Real.cos s) ↔
    (ρ 0 = Real.log y₀ ∧ deriv ρ 0 = 0 ∧ ∀ τ : ℝ,
      deriv (deriv ρ) τ + (deriv ρ τ) ^ 2 + 4 = 4 * y₀ * Real.exp (-ρ τ) +
        ε * Real.exp (-ρ τ) * ∫ s in (0 : ℝ)..τ, Real.exp (-5 / 2 * ρ s) * Real.cos s) := by
  subst hy; have hdρ := hρ.differentiable (by simp)
  have hd2ρ := (hρ.deriv' (n := 1)).differentiable (by simp)
  have hdy τ : deriv (fun t ↦ Real.exp (ρ t)) τ = Real.exp (ρ τ) * deriv ρ τ :=
    ((Real.hasDerivAt_exp (ρ τ)).comp τ (hdρ τ).hasDerivAt).deriv
  have hddy τ : deriv (deriv (fun t ↦ Real.exp (ρ t))) τ =
      Real.exp (ρ τ) * (deriv (deriv ρ) τ + (deriv ρ τ) ^ 2) := by
    rw [show deriv (fun t ↦ Real.exp (ρ t)) = fun t ↦ Real.exp (ρ t) * deriv ρ t from funext hdy]
    exact ((((Real.hasDerivAt_exp (ρ τ)).comp τ (hdρ τ).hasDerivAt).mul
      (hd2ρ τ).hasDerivAt).congr_deriv (by simp [Function.comp]; ring)).deriv
  constructor
  · rintro ⟨hy0, hdy0, _, hvol⟩; dsimp only at hy0
    refine ⟨by rw [← Real.log_exp (ρ 0), hy0],
      (mul_eq_zero.mp ((hdy 0).symm.trans hdy0)).resolve_left (Real.exp_ne_zero _), fun τ ↦ ?_⟩
    have hv := (hvol τ).2; simp only [← Real.exp_mul, mul_comm _ (-5 / 2 : ℝ)] at hv
    rw [hddy τ] at hv; set I := ∫ s in (0 : ℝ)..τ, Real.exp (-5 / 2 * ρ s) * Real.cos s
    rw [Real.exp_neg]; field_simp [Real.exp_ne_zero (ρ τ)]; linarith
  · rintro ⟨hρ0, hdρ0, hmas⟩
    refine ⟨by dsimp only; rw [hρ0, Real.exp_log hy₀], by rw [hdy 0, hdρ0, mul_zero], ?_,
      fun τ ↦ ⟨Real.exp_pos _, ?_⟩⟩
    · have hm0 := hmas 0; simp only [intervalIntegral.integral_same, mul_zero, add_zero, hρ0,
        Real.exp_neg, Real.exp_log hy₀] at hm0
      rw [show 4 * y₀ * y₀⁻¹ = 4 by field_simp [hy₀.ne']] at hm0
      rw [hddy 0, show deriv (deriv ρ) 0 + deriv ρ 0 ^ 2 = 0 by linarith, mul_zero]
    · have hm := hmas τ; simp only [← Real.exp_mul, mul_comm _ (-5 / 2 : ℝ)]; rw [hddy τ]
      set I := ∫ s in (0 : ℝ)..τ, Real.exp (-5 / 2 * ρ s) * Real.cos s
      rw [Real.exp_neg] at hm; field_simp [Real.exp_ne_zero (ρ τ)] at hm; linarith

/-! ### Exact order-by-order verification -/

/-- Exact zeroth-order identity `4 y₀ exp(-ρ₀) = 4`. -/
theorem pertRho0_eq {y₀ : ℝ} (hy₀ : 0 < y₀) : 4 * y₀ * Real.exp (-pertRho0 y₀) = 4 := by
  rw [pertRho0_apply, Real.exp_neg, Real.exp_log hy₀]; field_simp [hy₀.ne']

/-- Exact first-order IVP for `pertRho1`. -/
theorem pertRho1_ivp (y₀ : ℝ) : pertRho1 y₀ 0 = 0 ∧ deriv (pertRho1 y₀) 0 = 0 ∧
    ∀ τ : ℝ, deriv (deriv (pertRho1 y₀)) τ + 4 * pertRho1 y₀ τ =
      y₀ ^ (-7 / 2 : ℝ) * Real.sin τ := by
  refine ⟨by simp [pertRho1], by rw [deriv_cmul_eq (pertRho1_eq y₀) hd_rho1B]; simp [rho1D1],
    fun τ ↦ ?_⟩
  rw [deriv2_cmul_eq (pertRho1_eq y₀) hd_rho1B hd_rho1D1, pertRho1_eq]; simp only [rho1D2, rho1B]
  ring

/-- Exact second-order IVP for `pertRho2`. -/
theorem pertRho2_ivp {y₀ : ℝ} (hy₀ : 0 < y₀) : pertRho2 y₀ 0 = 0 ∧ deriv (pertRho2 y₀) 0 = 0 ∧
    ∀ τ : ℝ, deriv (deriv (pertRho2 y₀)) τ + 4 * pertRho2 y₀ τ =
      2 * (pertRho1 y₀ τ) ^ 2 - (deriv (pertRho1 y₀) τ) ^ 2 + y₀ ^ (-7 / 2 : ℝ) *
        (-(5 / 2) * (∫ s in (0 : ℝ)..τ, pertRho1 y₀ s * Real.cos s) -
          pertRho1 y₀ τ * Real.sin τ) := by
  refine ⟨by simp [pertRho2]; norm_num,
    by rw [deriv_cmul_eq (pertRho2_eq y₀) hd_rho2B]; simp [rho2D1], fun τ ↦ ?_⟩
  rw [integral_pertRho1_cos, deriv2_cmul_eq (pertRho2_eq y₀) hd_rho2B hd_rho2D1, pertRho2_eq,
    pertRho1_eq, deriv_cmul_eq (pertRho1_eq y₀) hd_rho1B, ← rpow_sq hy₀]
  have hbody : rho2D2 τ + 4 * rho2B τ = 2 * (rho1B τ) ^ 2 - (rho1D1 τ) ^ 2 +
      (-(5 / 2) * i1B τ - rho1B τ * Real.sin τ) := by
    simp only [rho2D2, rho2B, rho1B, rho1D1, i1B, Real.sin_two_mul, Real.cos_two_mul, cos_three,
      cos_four]; have hs := Real.sin_sq τ; ring_nf; simp only [hs]; ring
  linear_combination (y₀ ^ (-7 / 2 : ℝ)) ^ 2 * hbody

/-- Exact third-order IVP for `pertRho3` matching the true `O(ε³)` term of the master
equation. -/
theorem pertRho3_ivp {y₀ : ℝ} (hy₀ : 0 < y₀) : pertRho3 y₀ 0 = 0 ∧ deriv (pertRho3 y₀) 0 = 0 ∧
    ∀ τ : ℝ, deriv (deriv (pertRho3 y₀)) τ + 4 * pertRho3 y₀ τ +
        2 * deriv (pertRho1 y₀) τ * deriv (pertRho2 y₀) τ =
      4 * (pertRho1 y₀ τ * pertRho2 y₀ τ - (pertRho1 y₀ τ) ^ 3 / 6) + y₀ ^ (-7 / 2 : ℝ) *
        ((∫ s in (0 : ℝ)..τ,
            (-(5 / 2) * pertRho2 y₀ s + 25 / 8 * (pertRho1 y₀ s) ^ 2) * Real.cos s) +
          5 / 2 * pertRho1 y₀ τ * (∫ s in (0 : ℝ)..τ, pertRho1 y₀ s * Real.cos s) +
          (-pertRho2 y₀ τ + 1 / 2 * (pertRho1 y₀ τ) ^ 2) * Real.sin τ) := by
  refine ⟨by simp [pertRho3],
    by rw [deriv_cmul_eq (pertRho3_eq hy₀) hd_rho3B]; simp [rho3D1]; norm_num, fun τ ↦ ?_⟩
  have hsq := rpow_sq hy₀; have hcu := rpow_cube hy₀
  have hint2 : ∫ s in (0 : ℝ)..τ, (-(5 / 2) * pertRho2 y₀ s + 25 / 8 * (pertRho1 y₀ s) ^ 2) *
        Real.cos s = y₀ ^ (-7 : ℝ) * i2B τ := by
    rw [show (fun s ↦ (-(5 / 2) * pertRho2 y₀ s + 25 / 8 * (pertRho1 y₀ s) ^ 2) * Real.cos s) =
        fun s ↦ y₀ ^ (-7 : ℝ) * ((-(5 / 2) * rho2B s + 25 / 8 * (rho1B s) ^ 2) * Real.cos s) by
      ext s; rw [pertRho2_eq, pertRho1_eq, mul_pow, hsq]; ring,
      intervalIntegral.integral_const_mul, integral_rho2_rho1_cos]
  have hbody : rho3D2 τ + 4 * rho3B τ + 2 * rho1D1 τ * rho2D1 τ =
      4 * (rho1B τ * rho2B τ - (rho1B τ) ^ 3 / 6) + (i2B τ + 5 / 2 * rho1B τ * i1B τ +
        (-rho2B τ + 1 / 2 * (rho1B τ) ^ 2) * Real.sin τ) := by
    simp only [rho3D2, rho3B, rho2D1, rho2B, rho1D1, rho1B, i1B, i2B, Real.sin_two_mul,
      Real.cos_two_mul, sin_three, cos_three, sin_four, cos_four, sin_five, sin_six]
    have hs2 := Real.sin_sq τ
    have hs3 : Real.sin τ ^ 3 = (1 - Real.cos τ ^ 2) * Real.sin τ := by rw [pow_succ, hs2]
    ring_nf; simp only [hs2, hs3]; ring
  rw [integral_pertRho1_cos, hint2, deriv2_cmul_eq (pertRho3_eq hy₀) hd_rho3B hd_rho3D1,
    pertRho3_eq hy₀, deriv_cmul_eq (pertRho1_eq y₀) hd_rho1B,
    deriv_cmul_eq (pertRho2_eq y₀) hd_rho2B, pertRho1_eq, pertRho2_eq, ← hcu, ← hsq]
  linear_combination (y₀ ^ (-7 / 2 : ℝ)) ^ 3 * hbody

/-! ### Positivity, initial data, scaling invariance, and asymptotic ODE residuals -/

/-- Strict positivity of the third-order exponential ansatz `pertYOrder3` for all `ε, τ`. -/
theorem pertYOrder3_pos {y₀ : ℝ} (hy₀ : 0 < y₀) (ε τ : ℝ) : 0 < pertYOrder3 y₀ ε τ :=
  mul_pos hy₀ (Real.exp_pos _)

/-- Exact initial data `y(0) = y₀` and `y'(0) = 0` for `pertYOrder3`. -/
theorem pertYOrder3_init (y₀ ε : ℝ) :
    pertYOrder3 y₀ ε 0 = y₀ ∧ deriv (pertYOrder3 y₀ ε) 0 = 0 := by
  have hd1 : HasDerivAt (pertRho1 y₀) 0 0 :=
    ((hd_rho1B 0).const_mul (y₀ ^ (-7 / 2 : ℝ))).congr_deriv (by simp [rho1D1])
  have hd2 : HasDerivAt (pertRho2 y₀) 0 0 :=
    ((hd_rho2B 0).const_mul (y₀ ^ (-7 : ℝ))).congr_deriv (by simp [rho2D1])
  have hd3 : HasDerivAt (pertRho3 y₀) 0 0 := by
    rw [show pertRho3 y₀ = fun t ↦ (1 / (2592 * y₀ ^ (21 / 2 : ℝ))) * (2592 * rho3B t) from
      funext fun t ↦ by simp [pertRho3, rho3B]]
    exact (((hd_rho3B 0).const_mul 2592).const_mul _).congr_deriv (by simp [rho3D1]; norm_num)
  have hexp : HasDerivAt (pertYOrder3 y₀ ε) 0 0 := (((Real.hasDerivAt_exp _).comp 0
    (((hd1.const_mul ε).add (hd2.const_mul (ε ^ 2))).add (hd3.const_mul (ε ^ 3)))).const_mul
    y₀).congr_deriv (by simp)
  exact ⟨by simp [pertYOrder3_apply, pertRho1, pertRho2, pertRho3]; norm_num, hexp.deriv⟩

/-- Smoothness (`C³`) of `pertYOrder3 y₀ ε`. -/
theorem pertYOrder3_contDiff (y₀ ε : ℝ) : ContDiff ℝ 3 (pertYOrder3 y₀ ε) := by
  simp only [pertYOrder3_def, pertRho1_def, pertRho2_def, pertRho3_def]; fun_prop

/-- Effective-parameter scaling identity for `pertYOrder3`. -/
theorem pertYOrder3_scaling {y₀ : ℝ} (hy₀ : 0 < y₀) (ε τ : ℝ) :
    pertYOrder3 y₀ ε τ = y₀ * pertYOrder3 1 (effectiveEpsilon ε y₀) τ := by
  simp only [pertYOrder3_apply, effectiveEpsilon_apply, pertRho1_eq, pertRho2_eq, pertRho3_eq hy₀,
    pertRho3_eq zero_lt_one, Real.one_rpow, one_mul]; rw [← rpow_sq hy₀, ← rpow_cube hy₀]; ring_nf

/-- Effective-parameter scaling identity for `compositeYOrder2`. -/
theorem compositeYOrder2_scaling {y₀ : ℝ} (hy₀ : 0 < y₀) (ε τ : ℝ) :
    compositeYOrder2 y₀ ε τ = y₀ * compositeYOrder2 1 (effectiveEpsilon ε y₀) τ := by
  simp only [compositeYOrder2_apply, effectiveEpsilon_apply, pertRho1_eq, pertRho2_eq,
    Real.one_rpow, one_mul]; rw [← rpow_sq hy₀]; ring

private lemma deriv3_cmul (y₀ : ℝ) (f : ℝ → ℝ) (τ : ℝ) :
    deriv (deriv (deriv (fun t ↦ y₀ * f t))) τ = y₀ * deriv (deriv (deriv f)) τ := by
  have hd (g : ℝ → ℝ) : deriv (fun s ↦ y₀ * g s) = fun s ↦ y₀ * deriv g s :=
    funext fun _ ↦ deriv_const_mul_field y₀
  simp only [hd]

private lemma rpow_one_m72 {y₀ : ℝ} (hy₀ : 0 < y₀) : y₀ * y₀ ^ (-7 / 2 : ℝ) = y₀ ^ (-5 / 2 : ℝ) :=
  by (conv_lhs => arg 1; rw [← Real.rpow_one y₀]); rw [← Real.rpow_add hy₀]; norm_num

/-- Scaling invariance of the phase-reduced equation under `y(τ) = y₀ * ỹ(τ)` and
`ε_eff = ε * y₀^(-7/2)`. -/
theorem isSimplifiedYSol_scaling {y₀ : ℝ} (hy₀ : 0 < y₀) (ε : ℝ) (yTilde : ℝ → ℝ) :
    IsSimplifiedYSol ε (fun τ ↦ y₀ * yTilde τ) ↔
      IsSimplifiedYSol (effectiveEpsilon ε y₀) yTilde := by
  simp only [isSimplifiedYSol_iff, effectiveEpsilon_apply]; constructor
  · rintro ⟨hc, hsol⟩
    refine ⟨by rw [show yTilde = fun t ↦ y₀⁻¹ * (y₀ * yTilde t) by ext t; field_simp [hy₀.ne']]
               exact contDiff_const.mul hc, fun τ ↦ ?_⟩
    obtain ⟨hpos, heq⟩ := hsol τ; have hpos' := pos_of_mul_pos_right hpos hy₀.le
    rw [deriv3_cmul, deriv_const_mul_field y₀, Real.mul_rpow hy₀.le hpos'.le,
      ← rpow_one_m72 hy₀] at heq
    exact ⟨hpos', mul_left_cancel₀ hy₀.ne' (by linear_combination heq)⟩
  · rintro ⟨hc, hsol⟩; refine ⟨contDiff_const.mul hc, fun τ ↦ ?_⟩
    obtain ⟨hpos, heq⟩ := hsol τ; refine ⟨mul_pos hy₀ hpos, ?_⟩
    rw [deriv3_cmul, deriv_const_mul_field y₀, Real.mul_rpow hy₀.le hpos.le, ← rpow_one_m72 hy₀]
    linear_combination congrArg (y₀ * ·) heq

private lemma abs_exp_sub_quad_le {M x : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ max 1 (Real.exp M + 1 + M + M ^ 2 / 2) * |x| ^ 3 := by
  by_cases h1 : |x| ≤ 1
  · have hb := Real.exp_bound h1 (n := 3) (by decide)
    rw [show ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 by
      simp [Finset.sum_range_succ, Nat.factorial]] at hb
    refine (hb.trans (mul_le_mul_of_nonneg_left (by norm_num : ((3 : ℕ).succ : ℝ) /
      ((3 : ℕ).factorial * 3 : ℝ) ≤ 1) (pow_nonneg (abs_nonneg x) 3))).trans ?_
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_max_left 1 _) (pow_nonneg (abs_nonneg x) 3)
  · push Not at h1; have hM : 0 ≤ M := (abs_nonneg x).trans hx
    have hexp := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
    have h1x : |1 + x + x ^ 2 / 2| ≤ 1 + M + M ^ 2 / 2 := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le 1 x).trans (by rw [abs_one]; linarith))
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]; gcongr))
    have hsub := abs_sub (Real.exp x) (1 + x + x ^ 2 / 2); rw [abs_of_pos (Real.exp_pos x)] at hsub
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1.le)).trans' (by linarith)
      |>.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma abs_one_add_rpow_sub_linear_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) ^ (-5 / 2 : ℝ) - (1 - 5 / 2 * u)| ≤ 280 * u ^ 2 := by
  let g t : ℝ := (1 + t) ^ (-5 / 2 : ℝ) - (1 - 5 / 2 * t)
  let g' t : ℝ := -(5 / 2) * ((1 + t) ^ (-7 / 2 : ℝ) - 1)
  let I := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hdg t (ht : t ∈ I) : HasDerivAt g (g' t) t := ((((hasDerivAt_id' t).const_add 1).rpow_const
    (Or.inl (by linarith [ht.1]))).sub ((hasDerivAt_const t 1).sub
      ((hasDerivAt_id' t).const_mul (5 / 2)))).congr_deriv (by dsimp [g']; norm_num; ring)
  have hdg' t (ht : t ∈ I) : HasDerivAt g' (35 / 4 * (1 + t) ^ (-9 / 2 : ℝ)) t :=
    (((((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl (by linarith [ht.1]))).sub
    (hasDerivAt_const t 1)).const_mul (-(5 / 2))).congr_deriv (by norm_num; ring)
  have hb2 t (ht : t ∈ I) : ‖deriv g' t‖ ≤ (280 : ℝ) := by
    have ht0 : 0 < 1 + t := by linarith [ht.1]
    rw [(hdg' t ht).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [ht.1] : (1 / 2 : ℝ) ≤ 1 + t) (by norm_num : (-9 / 2 : ℝ) ≤ 0)
    have h2 : (1 / 2 : ℝ) ^ (-9 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    norm_num at h2; linarith
  have h0 : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hsub : Set.uIcc (0 : ℝ) u ⊆ I :=
    Set.uIcc_subset_Icc h0 ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
  have hm : ∀ x ∈ Set.uIcc (0 : ℝ) u, |g' x| ≤ 280 * |x| := fun x hx ↦ by
    have hbd := Convex.norm_image_sub_le_of_norm_deriv_le (f := g') (C := 280)
      (fun z hz ↦ (hdg' z hz).differentiableAt) hb2 (convex_Icc (-1 / 2 : ℝ) (1 / 2))
      h0 (hsub hx)
    simpa [show g' 0 = 0 by simp [g'], Real.norm_eq_abs, sub_zero] using hbd
  have hgu := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := 280 * |u|)
    (fun x hx ↦ (hdg x (hsub hx)).differentiableAt)
    (fun x hx ↦ by
      rw [(hdg x (hsub hx)).deriv, Real.norm_eq_abs]
      have hxle : |x| ≤ |u| := abs_le.mpr
        (Set.uIcc_subset_Icc ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
          (abs_le.mp le_rfl) hx)
      exact (hm x hx).trans (mul_le_mul_of_nonneg_left hxle (by norm_num)))
    (convex_uIcc (0 : ℝ) u) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [g, show g 0 = 0 by simp [g], Real.norm_eq_abs, mul_assoc, sq, sq_abs] using hgu

private lemma body_q1_eq (τ : ℝ) : rho1D3 τ + 4 * rho1D1 τ = Real.cos τ := by
  simp only [rho1D3, rho1D1]; ring
private lemma body_q2_eq (τ : ℝ) : (rho2D3 τ + 4 * rho2D1 τ + 3 * rho1D1 τ * rho1D2 τ) +
    rho1B τ * (rho1D3 τ + 4 * rho1D1 τ) = -(5 / 2) * rho1B τ * Real.cos τ := by
  simp only [rho2D3, rho2D1, rho1B, rho1D1, rho1D2, rho1D3, Real.sin_two_mul, Real.cos_two_mul,
    sin_three, sin_four]; ring_nf
private lemma body_q3_eq (τ : ℝ) :
    (rho3D3 τ + 4 * rho3D1 τ + 3 * (rho1D1 τ * rho2D2 τ + rho2D1 τ * rho1D2 τ) + (rho1D1 τ) ^ 3) +
      rho1B τ * (rho2D3 τ + 4 * rho2D1 τ + 3 * rho1D1 τ * rho1D2 τ) +
      (rho2B τ + 1 / 2 * (rho1B τ) ^ 2) * (rho1D3 τ + 4 * rho1D1 τ) =
      (-(5 / 2) * rho2B τ + 25 / 8 * (rho1B τ) ^ 2) * Real.cos τ := by
  simp only [rho3D3, rho3D1, rho2D3, rho2D2, rho2D1, rho2B, rho1D3, rho1D2, rho1D1, rho1B,
    Real.sin_two_mul, Real.cos_two_mul, sin_three, cos_three, sin_four, cos_four, cos_five,
    cos_six]; have hs2 := Real.sin_sq τ; ring_nf; simp only [hs2]; ring

private lemma compact_box_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ∃ B ≥ (0 : ℝ), ∀ ε : ℝ, |ε| ≤ M → ∀ τ ∈ Set.Icc (-T) T, |f ε τ| ≤ B := by
  obtain ⟨p, _, hp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨neg_nonpos.mpr hM, hM⟩, ⟨neg_nonpos.mpr hT, hT⟩⟩ hf.abs.continuousOn
  exact ⟨|f p.1 p.2|, abs_nonneg _, fun ε hε τ hτ ↦
    hp (show (ε, τ) ∈ Set.Icc (-M) M ×ˢ Set.Icc (-T) T from ⟨abs_le.mp hε, hτ⟩)⟩

private lemma scaled_ode_residual_pow {y₀ ε : ℝ} (hy₀ : 0 < y₀) {f : ℝ → ℝ} {τ C : ℝ}
    (k : ℕ) (hpos : 0 ≤ f τ) (hres : |deriv (deriv (deriv f)) τ + 4 * deriv f τ -
      effectiveEpsilon ε y₀ * Real.cos τ * (f τ) ^ (-5 / 2 : ℝ)| ≤
        C * |effectiveEpsilon ε y₀| ^ k) :
    |deriv (deriv (deriv (fun t ↦ y₀ * f t))) τ + 4 * deriv (fun t ↦ y₀ * f t) τ -
      ε * Real.cos τ * (y₀ * f τ) ^ (-5 / 2 : ℝ)| ≤
      (y₀ * C * (y₀ ^ (-7 / 2 : ℝ)) ^ k) * |ε| ^ k := by
  rw [show deriv (deriv (deriv (fun t ↦ y₀ * f t))) τ + 4 * deriv (fun t ↦ y₀ * f t) τ -
      ε * Real.cos τ * (y₀ * f τ) ^ (-5 / 2 : ℝ) = y₀ * (deriv (deriv (deriv f)) τ +
        4 * deriv f τ - effectiveEpsilon ε y₀ * Real.cos τ * (f τ) ^ (-5 / 2 : ℝ)) by
      rw [deriv3_cmul, deriv_const_mul_field y₀, Real.mul_rpow hy₀.le hpos,
        effectiveEpsilon_apply, ← rpow_one_m72 hy₀]; ring, abs_mul, abs_of_pos hy₀]
  have hpow : |effectiveEpsilon ε y₀| ^ k = (y₀ ^ (-7 / 2 : ℝ)) ^ k * |ε| ^ k := by
    rw [effectiveEpsilon_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy₀ _), mul_pow]; ring
  exact (mul_le_mul_of_nonneg_left hres hy₀.le).trans_eq (by rw [hpow]; ring)

private noncomputable def delta1 (ε τ : ℝ) : ℝ := ε * rho1B τ + ε ^ 2 * rho2B τ + ε ^ 3 * rho3B τ
private noncomputable def remQ3 (ε τ : ℝ) : ℝ :=
  let δ := delta1 ε τ; let w2 := rho2B τ + ε * rho3B τ; let u1 := rho2D1 τ + ε * rho3D1 τ
  let u2 := rho2D2 τ + ε * rho3D2 τ; let Erem := rho3B τ + rho1B τ * w2 + 1 / 2 * ε * w2 ^ 2
  let Frem := -(5 / 2) * rho3B τ + 25 / 4 * rho1B τ * w2 + 25 / 8 * ε * w2 ^ 2
  let Q1 := rho1D3 τ + 4 * rho1D1 τ; let Q2 := rho2D3 τ + 4 * rho2D1 τ + 3 * rho1D1 τ * rho1D2 τ
  let Q3 := rho3D3 τ + 4 * rho3D1 τ + 3 * (rho1D1 τ * rho2D2 τ + rho2D1 τ * rho1D2 τ) +
    rho1D1 τ ^ 3
  let Qrem := 3 * (rho1D1 τ * rho3D2 τ + rho3D1 τ * rho1D2 τ + u1 * u2) +
    3 * rho1D1 τ ^ 2 * u1 + 3 * ε * rho1D1 τ * u1 ^ 2 + ε ^ 2 * u1 ^ 3
  (1 + δ + δ ^ 2 / 2) * Qrem + rho1B τ * Q3 + (rho2B τ + 1 / 2 * rho1B τ ^ 2) * (Q2 + ε * Q3) +
    Erem * (Q1 + ε * Q2 + ε ^ 2 * Q3) - Real.cos τ * Frem

private lemma delta1_box_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ Bδ ≥ (0 : ℝ), ∀ ε : ℝ, |ε| ≤ M → ∀ τ ∈ Set.Icc (-T) T,
      |delta1 ε τ| ≤ Bδ * |ε| ∧ |delta1 ε τ| ≤ M * Bδ := by
  obtain ⟨Bδ, hBδ, hbδ⟩ := compact_box_bound hM hT (f := fun ε τ ↦ rho1B τ + ε * rho2B τ +
    ε ^ 2 * rho3B τ) (by simp only [rho1B, rho2B, rho3B]; fun_prop)
  refine ⟨Bδ, hBδ, fun ε hε τ hτ ↦ ?_⟩
  have hδ : |delta1 ε τ| ≤ Bδ * |ε| := by
    rw [show delta1 ε τ = ε * (rho1B τ + ε * rho2B τ + ε ^ 2 * rho3B τ) by simp [delta1]; ring,
      abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hbδ ε hε τ hτ) (abs_nonneg _)
  exact ⟨hδ, hδ.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hε hBδ)⟩

private lemma abs_exp_mul_sub_quad_le {a δ Bδ D ε : ℝ} (hδ : |δ| ≤ Bδ * |ε|) (hδM : |δ| ≤ D) :
    |Real.exp (a * δ) - (1 + a * δ + (a * δ) ^ 2 / 2)| ≤ max 1
      (Real.exp (|a| * D) + 1 + |a| * D + (|a| * D) ^ 2 / 2) * (|a| * Bδ) ^ 3 * |ε| ^ 3 := by
  have haδ : |a * δ| ≤ |a| * D := abs_mul a δ ▸ mul_le_mul_of_nonneg_left hδM (abs_nonneg _)
  have hcub : |a * δ| ^ 3 ≤ (|a| * Bδ) ^ 3 * |ε| ^ 3 := by rw [abs_mul]; exact (pow_le_pow_left₀
    (by positivity) (mul_le_mul_of_nonneg_left hδ (abs_nonneg _)) 3).trans_eq (by ring)
  exact (abs_exp_sub_quad_le haδ).trans
    ((mul_le_mul_of_nonneg_left hcub (by positivity)).trans_eq (by ring))

private lemma hd_lin3 (a b c : ℝ) {f1 f2 f3 g1 g2 g3 : ℝ → ℝ} {τ : ℝ}
    (h1 : HasDerivAt f1 (g1 τ) τ) (h2 : HasDerivAt f2 (g2 τ) τ) (h3 : HasDerivAt f3 (g3 τ) τ) :
    HasDerivAt (fun t ↦ a * f1 t + b * f2 t + c * f3 t) (a * g1 τ + b * g2 τ + c * g3 τ) τ :=
  ((h1.const_mul a).add (h2.const_mul b)).add (h3.const_mul c)

private lemma pertYOrder3_one_deriv3 (ε τ : ℝ) :
    let δ1 := ε * rho1D1 τ + ε ^ 2 * rho2D1 τ + ε ^ 3 * rho3D1 τ
    let δ2 := ε * rho1D2 τ + ε ^ 2 * rho2D2 τ + ε ^ 3 * rho3D2 τ
    let δ3 := ε * rho1D3 τ + ε ^ 2 * rho2D3 τ + ε ^ 3 * rho3D3 τ
    deriv (pertYOrder3 1 ε) τ = Real.exp (delta1 ε τ) * δ1 ∧
    deriv (deriv (deriv (pertYOrder3 1 ε))) τ =
      Real.exp (delta1 ε τ) * (δ3 + 3 * δ1 * δ2 + δ1 ^ 3) := by
  let f1 t := ε * rho1D1 t + ε ^ 2 * rho2D1 t + ε ^ 3 * rho3D1 t
  let f2 t := ε * rho1D2 t + ε ^ 2 * rho2D2 t + ε ^ 3 * rho3D2 t
  let f3 t := ε * rho1D3 t + ε ^ 2 * rho2D3 t + ε ^ 3 * rho3D3 t
  have hf t := hd_lin3 ε (ε ^ 2) (ε ^ 3) (hd_rho1B t) (hd_rho2B t) (hd_rho3B t)
  have hf1 t := hd_lin3 ε (ε ^ 2) (ε ^ 3) (hd_rho1D1 t) (hd_rho2D1 t) (hd_rho3D1 t)
  have hf2 t := hd_lin3 ε (ε ^ 2) (ε ^ 3) (hd_rho1D2 t) (hd_rho2D2 t) (hd_rho3D2 t)
  have hd1 t : HasDerivAt (pertYOrder3 1 ε) (Real.exp (delta1 ε t) * f1 t) t := by
    rw [show pertYOrder3 1 ε = fun s ↦ Real.exp (delta1 ε s) by
      ext s; simp [pertYOrder3, delta1, rho1B, rho2B, rho3B]]
    exact ((Real.hasDerivAt_exp _).comp t (hf t)).congr_deriv (by dsimp [delta1, f1])
  have hd2 t : HasDerivAt (deriv (pertYOrder3 1 ε))
      (Real.exp (delta1 ε t) * (f2 t + f1 t ^ 2)) t := by
    rw [show deriv (pertYOrder3 1 ε) = fun s ↦ Real.exp (delta1 ε s) * f1 s from
      funext fun s ↦ (hd1 s).deriv]
    exact (((Real.hasDerivAt_exp _).comp t (hf t)).mul (hf1 t)).congr_deriv
      (by dsimp [Function.comp, delta1, f1, f2]; ring)
  have hd3 t : HasDerivAt (deriv (deriv (pertYOrder3 1 ε)))
      (Real.exp (delta1 ε t) * (f3 t + 3 * f1 t * f2 t + f1 t ^ 3)) t := by
    rw [show deriv (deriv (pertYOrder3 1 ε)) =
        fun s ↦ Real.exp (delta1 ε s) * (f2 s + f1 s ^ 2) from funext fun s ↦ (hd2 s).deriv]
    exact (((Real.hasDerivAt_exp _).comp t (hf t)).mul ((hf2 t).add
      ((hf1 t).pow 2))).congr_deriv (by dsimp [Function.comp, delta1, f1, f2, f3]; ring)
  exact ⟨(hd1 τ).deriv, (hd3 τ).deriv⟩

private lemma pertYOrder3_one_residual_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ M → ∀ τ ∈ Set.Icc (-T) T,
      |deriv (deriv (deriv (pertYOrder3 1 ε))) τ + 4 * deriv (pertYOrder3 1 ε) τ -
          ε * Real.cos τ * (pertYOrder3 1 ε τ) ^ (-5 / 2 : ℝ)| ≤ C * |ε| ^ 4 := by
  let QF : ℝ → ℝ → ℝ := fun ε τ ↦ (rho1D3 τ + 4 * rho1D1 τ) + ε * (rho2D3 τ + 4 * rho2D1 τ) +
    ε ^ 2 * (rho3D3 τ + 4 * rho3D1 τ) + 3 * ε * (rho1D1 τ + ε * rho2D1 τ + ε ^ 2 * rho3D1 τ) *
      (rho1D2 τ + ε * rho2D2 τ + ε ^ 2 * rho3D2 τ) +
    ε ^ 2 * (rho1D1 τ + ε * rho2D1 τ + ε ^ 2 * rho3D1 τ) ^ 3
  obtain ⟨Bδ, _, hbδ⟩ := delta1_box_bound hM hT
  obtain ⟨BQ, _, hbQ⟩ := compact_box_bound hM hT (f := QF) (by
    simp only [QF, rho1D1, rho1D2, rho1D3, rho2D1, rho2D2, rho2D3, rho3D1, rho3D2, rho3D3]
    fun_prop)
  obtain ⟨BP, _, hbP⟩ := compact_box_bound hM hT (f := remQ3) (by
    simp only [remQ3, delta1, rho1B, rho2B, rho3B, rho1D1, rho1D2, rho1D3, rho2D1, rho2D2, rho2D3,
      rho3D1, rho3D2, rho3D3]; fun_prop)
  let D := M * Bδ; let Kexp := max 1 (Real.exp D + 1 + D + D ^ 2 / 2)
  let Kneg := max 1 (Real.exp (5 / 2 * D) + 1 + 5 / 2 * D + (5 / 2 * D) ^ 2 / 2)
  refine ⟨Kexp * Bδ ^ 3 * BQ + Kneg * (5 / 2 * Bδ) ^ 3 + BP + 1, by positivity,
    fun ε hε τ hτ ↦ ?_⟩
  have ⟨hdy, hdddy⟩ := pertYOrder3_one_deriv3 ε τ; have ⟨hδ, hδM⟩ := hbδ ε hε τ hτ
  set δ := delta1 ε τ; set δ1 := ε * rho1D1 τ + ε ^ 2 * rho2D1 τ + ε ^ 3 * rho3D1 τ
  set δ2 := ε * rho1D2 τ + ε ^ 2 * rho2D2 τ + ε ^ 3 * rho3D2 τ
  set δ3 := ε * rho1D3 τ + ε ^ 2 * rho2D3 τ + ε ^ 3 * rho3D3 τ
  set Q := δ3 + 4 * δ1 + 3 * δ1 * δ2 + δ1 ^ 3
  have hrpow : (pertYOrder3 1 ε τ) ^ (-5 / 2 : ℝ) = Real.exp (-5 / 2 * δ) := by
    simp only [pertYOrder3_apply, pertRho1_eq, pertRho2_eq, pertRho3_eq zero_lt_one,
      Real.one_rpow, one_mul, ← Real.exp_mul]; congr 1; simp only [δ, delta1]; ring
  have hQ : |Q| ≤ BQ * |ε| := by
    rw [show Q = ε * QF ε τ by simp [Q, δ1, δ2, δ3, QF]; ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbQ ε hε τ hτ) (abs_nonneg _)
  have hexp1 : |Real.exp δ - (1 + δ + δ ^ 2 / 2)| * |Q| ≤ Kexp * Bδ ^ 3 * BQ * |ε| ^ 4 := by
    have hb := abs_exp_mul_sub_quad_le (a := 1) hδ hδM; simp only [one_mul, abs_one] at hb
    exact (mul_le_mul hb hQ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hexp2 : |ε| * |Real.cos τ| * |Real.exp (-5 / 2 * δ) - (1 - 5 / 2 * δ + 25 / 8 * δ ^ 2)| ≤
      Kneg * (5 / 2 * Bδ) ^ 3 * |ε| ^ 4 := by
    have hb := abs_exp_mul_sub_quad_le (a := -5 / 2) hδ hδM
    rw [show |(-5 / 2 : ℝ)| = 5 / 2 by norm_num,
      show 1 + -5 / 2 * δ + (-5 / 2 * δ) ^ 2 / 2 = 1 - 5 / 2 * δ + 25 / 8 * δ ^ 2 by ring] at hb
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_cos_le_one τ))
      hb (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)
  have hpoly : |(1 + δ + δ ^ 2 / 2) * Q - ε * Real.cos τ * (1 - 5 / 2 * δ + 25 / 8 * δ ^ 2)| ≤
      BP * |ε| ^ 4 := by
    rw [show (1 + δ + δ ^ 2 / 2) * Q - ε * Real.cos τ * (1 - 5 / 2 * δ + 25 / 8 * δ ^ 2) =
        ε ^ 4 * remQ3 ε τ by
      simp only [δ, delta1, Q, δ1, δ2, δ3, remQ3]
      linear_combination ε * body_q1_eq τ + ε ^ 2 * body_q2_eq τ + ε ^ 3 * body_q3_eq τ,
      abs_mul, abs_pow, mul_comm BP]
    exact mul_le_mul_of_nonneg_left (hbP ε hε τ hτ) (by positivity)
  set A := (Real.exp δ - (1 + δ + δ ^ 2 / 2)) * Q
  set B := ε * Real.cos τ * (Real.exp (-5 / 2 * δ) - (1 - 5 / 2 * δ + 25 / 8 * δ ^ 2))
  set R := (1 + δ + δ ^ 2 / 2) * Q - ε * Real.cos τ * (1 - 5 / 2 * δ + 25 / 8 * δ ^ 2)
  have htri : |A - B + R| ≤ |A| + |B| + |R| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub A B) le_rfl)
  rw [show deriv (deriv (deriv (pertYOrder3 1 ε))) τ + 4 * deriv (pertYOrder3 1 ε) τ -
      ε * Real.cos τ * (pertYOrder3 1 ε τ) ^ (-5 / 2 : ℝ) = A - B + R by
    rw [hdy, hdddy, hrpow]; simp only [A, B, R, Q]; ring]
  simp only [A, B, R, abs_mul] at htri hexp1 hexp2 hpoly ⊢
  linarith [show (0 : ℝ) ≤ |ε| ^ 4 by positivity]

/-- Asymptotic `O(ε⁴)` ODE residual bound for `pertYOrder3` on `[-T, T]` for `|ε| ≤ 1`. -/
theorem pertYOrder3_ode_residual_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ τ ∈ Set.Icc (-T) T,
      |deriv (deriv (deriv (pertYOrder3 y₀ ε))) τ + 4 * deriv (pertYOrder3 y₀ ε) τ -
          ε * Real.cos τ * (pertYOrder3 y₀ ε τ) ^ (-5 / 2 : ℝ)| ≤ C * |ε| ^ 4 := by
  let M := y₀ ^ (-7 / 2 : ℝ); have hM : 0 < M := Real.rpow_pos_of_pos hy₀ _
  obtain ⟨C₁, _, hres⟩ := pertYOrder3_one_residual_bound (M := M) hM.le hT
  refine ⟨y₀ * C₁ * M ^ 4, by positivity, fun ε hε τ hτ ↦ ?_⟩
  have hε₁ : |effectiveEpsilon ε y₀| ≤ M := by
    rw [effectiveEpsilon_apply, abs_mul, abs_of_pos hM]
    simpa using mul_le_mul_of_nonneg_right hε hM.le
  rw [show pertYOrder3 y₀ ε = fun s ↦ y₀ * pertYOrder3 1 (effectiveEpsilon ε y₀) s from
    funext (pertYOrder3_scaling hy₀ ε)]
  exact scaled_ode_residual_pow hy₀ 4 (pertYOrder3_pos zero_lt_one _ τ).le (hres _ hε₁ τ hτ)

/-- Asymptotic `O(ε³)` ODE residual bound (and strict positivity) for `compositeYOrder2` on
`[-T, T]` for `|ε| ≤ ε₀` sufficiently small. -/
theorem compositeYOrder2_ode_residual_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ τ ∈ Set.Icc (-T) T,
      0 < compositeYOrder2 y₀ ε τ ∧ |deriv (deriv (deriv (compositeYOrder2 y₀ ε))) τ +
        4 * deriv (compositeYOrder2 y₀ ε) τ -
          ε * Real.cos τ * (compositeYOrder2 y₀ ε τ) ^ (-5 / 2 : ℝ)| ≤ C * |ε| ^ 3 := by
  obtain ⟨B0, hB0, hb0⟩ := compact_box_bound le_rfl hT (f := fun _ τ ↦ max |rho1B τ|
    |rho2B τ + 1 / 2 * (rho1B τ) ^ 2|) (by simp only [rho1B, rho2B]; fun_prop)
  let B := B0 + 1; have hB : 0 < B := by linarith
  let M := y₀ ^ (-7 / 2 : ℝ); have hM : 0 < M := Real.rpow_pos_of_pos hy₀ _
  let ε₀₁ := min 1 (1 / (8 * B)); let C₁ : ℝ := 5 / 2 * B + 280 * (2 * B) ^ 2
  refine ⟨ε₀₁ / M, by positivity, y₀ * C₁ * M ^ 3, by positivity, fun ε hε τ hτ ↦ ?_⟩
  let ε₁ := effectiveEpsilon ε y₀
  have hε₁ : |ε₁| ≤ ε₀₁ := by
    rw [show ε₁ = ε * M from rfl, abs_mul, abs_of_pos hM]
    exact (mul_le_mul_of_nonneg_right hε hM.le).trans (by rw [div_mul_cancel₀ _ hM.ne'])
  let E1 := rho1B τ; let E2 := rho2B τ + 1 / 2 * (rho1B τ) ^ 2; let u := ε₁ * E1 + ε₁ ^ 2 * E2
  have hBm := hb0 0 (by simp) τ hτ; rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at hBm
  have hE1 : |E1| ≤ B := (le_max_left _ _).trans (hBm.trans (by linarith))
  have hE2 : |E2| ≤ B := (le_max_right _ _).trans (hBm.trans (by linarith))
  have hub : |u| ≤ 2 * B * |ε₁| := (abs_add_le _ _).trans (by
    have hsq : |ε₁| ^ 2 ≤ |ε₁| := by
      have hε1 : |ε₁| ≤ 1 := hε₁.trans (min_le_left _ _); nlinarith [abs_nonneg ε₁]
    rw [abs_mul, abs_mul, abs_pow]; nlinarith [mul_le_mul_of_nonneg_left hE1 (abs_nonneg ε₁),
      mul_le_mul hsq hE2 (abs_nonneg _) (abs_nonneg _)])
  have hu : |u| ≤ 1 / 2 := hub.trans ((mul_le_mul_of_nonneg_left (hε₁.trans (min_le_right _ _))
    (by positivity)).trans (by field_simp; norm_num))
  have h1u : compositeYOrder2 1 ε₁ τ = 1 + u := by
    rw [compositeYOrder2_apply, pertRho1_eq, pertRho2_eq]; simp [u, E1, E2]; ring
  have hpos1 : 0 < compositeYOrder2 1 ε₁ τ := by rw [h1u]; linarith [abs_le.mp hu]
  refine ⟨by rw [compositeYOrder2_scaling hy₀]; exact mul_pos hy₀ hpos1, ?_⟩
  let y1 t := 1 + ε₁ * rho1B t + ε₁ ^ 2 * (rho2B t + 1 / 2 * rho1B t ^ 2)
  let y1' t := ε₁ * rho1D1 t + ε₁ ^ 2 * (rho2D1 t + rho1B t * rho1D1 t)
  let y1'' t := ε₁ * rho1D2 t + ε₁ ^ 2 * (rho2D2 t + (rho1D1 t ^ 2 + rho1B t * rho1D2 t))
  let y1''' t :=
    ε₁ * rho1D3 t + ε₁ ^ 2 * (rho2D3 t + (3 * rho1D1 t * rho1D2 t + rho1B t * rho1D3 t))
  have hy1 : compositeYOrder2 1 ε₁ = y1 :=
    funext fun t ↦ by rw [compositeYOrder2_apply, pertRho1_eq, pertRho2_eq]; simp [y1]
  have hy' t : HasDerivAt y1 (y1' t) t := (((hd_rho1B t).const_mul ε₁).const_add 1).add
    (((hd_rho2B t).add (((hd_rho1B t).pow 2).const_mul (1 / 2))).const_mul (ε₁ ^ 2))
    |>.congr_deriv (by dsimp [y1']; ring)
  have hy'' t : HasDerivAt y1' (y1'' t) t := ((hd_rho1D1 t).const_mul ε₁).add (((hd_rho2D1 t).add
    ((hd_rho1B t).mul (hd_rho1D1 t))).const_mul (ε₁ ^ 2)) |>.congr_deriv (by dsimp [y1'']; ring)
  have hy''' t : HasDerivAt y1'' (y1''' t) t := (((hd_rho1D2 t).const_mul ε₁).add
    (((hd_rho2D2 t).add (((hd_rho1D1 t).pow 2).add ((hd_rho1B t).mul
      (hd_rho1D2 t)))).const_mul (ε₁ ^ 2))).congr_deriv (by dsimp [y1''']; ring)
  have hres1 : |deriv (deriv (deriv (compositeYOrder2 1 ε₁))) τ +
      4 * deriv (compositeYOrder2 1 ε₁) τ -
      ε₁ * Real.cos τ * (compositeYOrder2 1 ε₁ τ) ^ (-5 / 2 : ℝ)| ≤ C₁ * |ε₁| ^ 3 := by
    rw [hy1, show deriv y1 = y1' from funext fun t ↦ (hy' t).deriv, show deriv y1' = y1'' from
        funext fun t ↦ (hy'' t).deriv, (hy''' τ).deriv,
      show y1''' τ + 4 * y1' τ = ε₁ * Real.cos τ - 5 / 2 * ε₁ ^ 2 * E1 * Real.cos τ by
        simp only [y1''', y1', E1]; linear_combination ε₁ * body_q1_eq τ + ε₁ ^ 2 * body_q2_eq τ,
      ← hy1, h1u, show ε₁ * Real.cos τ - 5 / 2 * ε₁ ^ 2 * E1 * Real.cos τ -
          ε₁ * Real.cos τ * (1 + u) ^ (-5 / 2 : ℝ) = 5 / 2 * ε₁ ^ 3 * E2 * Real.cos τ -
            ε₁ * Real.cos τ * ((1 + u) ^ (-5 / 2 : ℝ) - (1 - 5 / 2 * u)) by simp [u]; ring]
    have ht1 : |5 / 2 * ε₁ ^ 3 * E2 * Real.cos τ| ≤ 5 / 2 * B * |ε₁| ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), abs_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hE2 (by positivity)) (Real.abs_cos_le_one τ)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |ε₁ * Real.cos τ * ((1 + u) ^ (-5 / 2 : ℝ) - (1 - 5 / 2 * u))| ≤
        280 * (2 * B) ^ 2 * |ε₁| ^ 3 := by
      have hu2 : u ^ 2 ≤ (2 * B) ^ 2 * |ε₁| ^ 2 := by
        rw [← sq_abs u]; exact (pow_le_pow_left₀ (abs_nonneg _) hub 2).trans_eq (by ring)
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg ε₁) (Real.abs_cos_le_one τ))
        ((abs_one_add_rpow_sub_linear_le hu).trans (mul_le_mul_of_nonneg_left hu2 (by norm_num)))
        (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)
    exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq (by dsimp [C₁]; ring)
  rw [show compositeYOrder2 y₀ ε = fun s ↦ y₀ * compositeYOrder2 1 ε₁ s from
    funext (compositeYOrder2_scaling hy₀ ε)]
  exact scaled_ode_residual_pow hy₀ 3 hpos1.le hres1

/-- Asymptotic `O(ε³)` agreement between `pertYOrder3` and `compositeYOrder2` on `[-T, T]`. -/
theorem pertYOrder3_sub_compositeYOrder2_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ τ ∈ Set.Icc (-T) T,
      |pertYOrder3 y₀ ε τ - compositeYOrder2 y₀ ε τ| ≤ C * |ε| ^ 3 := by
  let M := y₀ ^ (-7 / 2 : ℝ); have hM : 0 < M := Real.rpow_pos_of_pos hy₀ _
  let RF : ℝ → ℝ → ℝ := fun ε τ ↦
    rho3B τ + rho1B τ * (rho2B τ + ε * rho3B τ) + 1 / 2 * ε * (rho2B τ + ε * rho3B τ) ^ 2
  obtain ⟨Bδ, _, hbδ⟩ := delta1_box_bound hM.le hT
  obtain ⟨BR, _, hbR⟩ := compact_box_bound hM.le hT (f := RF)
    (by simp only [RF, rho1B, rho2B, rho3B]; fun_prop)
  let D := M * Bδ; let C₁ := max 1 (Real.exp D + 1 + D + D ^ 2 / 2) * Bδ ^ 3 + BR
  refine ⟨y₀ * C₁ * M ^ 3 + 1, by positivity, fun ε hε τ hτ ↦ ?_⟩
  let ε₁ := effectiveEpsilon ε y₀
  have hεa : |ε₁| = M * |ε| := by rw [show ε₁ = ε * M from rfl, abs_mul, abs_of_pos hM, mul_comm]
  have hε₁ : |ε₁| ≤ M := by rw [hεa]; simpa using mul_le_mul_of_nonneg_left hε hM.le
  have ⟨hδ, hδM⟩ := hbδ ε₁ hε₁ τ hτ
  have hexp := abs_exp_mul_sub_quad_le (a := 1) hδ hδM; simp only [one_mul, abs_one] at hexp
  have hR : |ε₁ ^ 3 * RF ε₁ τ| ≤ BR * |ε₁| ^ 3 := by
    rw [abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbR ε₁ hε₁ τ hτ) (pow_nonneg (abs_nonneg ε₁) 3)
  rw [show pertYOrder3 y₀ ε τ - compositeYOrder2 y₀ ε τ = y₀ * ((Real.exp (delta1 ε₁ τ) -
      (1 + delta1 ε₁ τ + delta1 ε₁ τ ^ 2 / 2)) + ε₁ ^ 3 * RF ε₁ τ) by
    rw [pertYOrder3_scaling hy₀, compositeYOrder2_scaling hy₀, pertYOrder3_apply,
      compositeYOrder2_apply]; simp only [pertRho1_eq, pertRho2_eq, pertRho3_eq zero_lt_one,
      Real.one_rpow, one_mul, delta1, RF]; ring, abs_mul, abs_of_pos hy₀]
  have hpow : (M * |ε|) ^ 3 = M ^ 3 * |ε| ^ 3 := mul_pow M |ε| 3
  exact (mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans (add_le_add hexp hR)).trans_eq
    (by dsimp [C₁])) hy₀.le).trans
    (by rw [hεa, hpow]; nlinarith [show (0 : ℝ) ≤ |ε| ^ 3 by positivity])

/-- Inside the secular validity horizon `0 ≤ τ < validityHorizon ε y₀`, the secular amplitude
`5/96 ε² y₀^(-6) τ sin(2τ)` remains strictly bounded by `1`. -/
theorem secular_amplitude_lt_one_of_lt_validityHorizon {y₀ ε τ : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hτ0 : 0 ≤ τ) (hτ : τ < validityHorizon ε y₀) :
    |5 / 96 * ε ^ 2 * y₀ ^ (-6 : ℝ) * τ * Real.sin (2 * τ)| < 1 := by
  rw [validityHorizon_apply] at hτ; have hc : 0 < 5 / 96 * ε ^ 2 * y₀ ^ (-6 : ℝ) := by positivity
  have h1 : 5 / 96 * ε ^ 2 * y₀ ^ (-6 : ℝ) * τ < 1 := by
    have hmul := mul_lt_mul_of_pos_left hτ hc
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy₀.le,
      Real.rpow_natCast] at hmul ⊢
    convert hmul using 1; field_simp [hy₀.ne', hε]
  rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le hτ0)]
  exact (mul_le_of_le_one_right (mul_nonneg hc.le hτ0) (Real.abs_sin_le_one _)).trans_lt h1

/-- Counterexample showing that `pertRho3` does not satisfy the misprinted Volterra source term
`printedF3`, evaluated at `y₀ = 1` and `τ = π / 2`. -/
theorem printed_volterra_514_515_counterexample :
    deriv (deriv (pertRho3 1)) (Real.pi / 2) + 4 * pertRho3 1 (Real.pi / 2) ≠
      printedF3 1 (Real.pi / 2) := by
  have hlhs : deriv (deriv (pertRho3 1)) (Real.pi / 2) + 4 * pertRho3 1 (Real.pi / 2) =
      377 / 2592 + 5 / 288 * Real.pi := by
    rw [deriv2_cmul_eq (pertRho3_eq zero_lt_one) hd_rho3B hd_rho3D1, pertRho3_eq zero_lt_one,
      Real.one_rpow, one_mul, one_mul]
    simp only [rho3D2, rho3B, Real.sin_two_mul, Real.cos_two_mul, sin_three, cos_three, sin_four,
      cos_four, sin_five, sin_six, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hrhs : printedF3 1 (Real.pi / 2) = -(455 / 288) + 25 / 576 * Real.pi := by
    simp only [printedF3_apply, pertRho0_apply, Real.log_one, mul_zero, Real.exp_zero, one_mul,
      mul_one, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    rw [show ∫ s in (0 : ℝ)..(Real.pi / 2), (-(5 / 2) * pertRho2 1 s +
          25 / 8 * (pertRho1 1 s) ^ 2) * Real.cos s = i2B (Real.pi / 2) by
      rw [← integral_rho2_rho1_cos (Real.pi / 2)]; congr 1; ext s
      rw [pertRho2_eq, pertRho1_eq, Real.one_rpow, Real.one_rpow, one_mul, one_mul]]
    simp only [i2B, pertRho2_eq, pertRho1_eq, rho2B, rho1B, Real.one_rpow, one_mul,
      Real.sin_two_mul, Real.cos_two_mul, sin_three, cos_three, sin_four, cos_four, sin_five,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  rw [hlhs, hrhs]; linarith [Real.pi_lt_four]

end Papers.arxiv_2511_13740
