/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous
public import PaperLib.Analysis.ODE.Matignon
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2502_17798.CaputoLimit
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Caputo-Type Denatured Morris–Lecar Models: Equations, Equilibria, and Jacobians

Formalizes the dynamical systems, equilibrium manifolds, and Jacobians of `arXiv:2502.17798`
(Sections 1–4 below; Sections 2–5 of the paper) on genuine `Fin 2 → ℝ` and `Fin 4 → ℝ` carriers
using `ODE.IsCaputoGlobalSol`, `MeasureTheory.caputoDeriv`, and `Real.sigmoid`. Nonlinear Caputo
Matignon stability and non-constant solution witnesses live in
`Papers.arxiv_2502_17798.CaputoDynamics`, and the generic `β → 1⁻` kernel-convergence helpers
live in `Papers.arxiv_2502_17798.CaputoLimit`.

1. **Parameter space and vector fields**: `DMLParams`, `DMLParams.Positive`,
   `DMLParams.paperDefault`, `dml2DField`, `dml4DLinearField`, `sigmoidCoupling`,
   `sigmoidDerivR`, and `dml4DSigmoidField`.
2. **Equilibrium manifolds and nullcline curves**: `yInf`, `IInf`, `IInfSigmoid`, `IsEq2D`,
   `IsSymmEq4DLinear`, and `IsSymmEq4DSigmoid`.
3. **Caputo fractional differential systems**: `IsCaputo2DSol`, `IsCaputo4DLinearSol`,
   `IsCaputo4DSigmoidSol` (as transparent `abbrev`s of `ODE.IsCaputoGlobalSol`),
   constant-equilibrium characterizations via `ODE.isCaputoGlobalSol_const` and
   `MeasureTheory.caputoDeriv_const`, `C²` regularity (`contDiff_dml2DField`,
   `contDiff_dml4DLinearField`, `contDiff_dml4DSigmoidField`), and `β → 1⁻` uniform convergence
   of a `β`-indexed solution family to the classical integer-order ODE.
4. **Jacobian matrices and Fréchet derivatives**: `dml2DJacobian`, `dml4DLinearJacobian`,
   `dml4DSigmoidJacobian`, symmetric `2 × 2` block decompositions, and exact `HasFDerivAt` proofs.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`):
  - Eq. `\eqref{eq:dML}`, `\eqref{eq:Caputo2}`, Section 2 (`β → 1` limit and constant property)
  - Eq. `\eqref{eq:DML_2D}`, `\eqref{eq:DML_4D}`, `\eqref{eq:dML_4D_chemical}`
  - Eq. `\eqref{eq:fp_2d_1}`, `\eqref{eq:fp_2d_2}`, `\eqref{eq:param}`,
    `\eqref{eq:trace2D}`, `\eqref{eq:deter2D}`
  - Eq. `\eqref{eq:eqPoints4D}`, `\eqref{eq:traceDet4D}`, `\eqref{eq:eqPoints4DChem}`,
    `\eqref{eq:traceDet4DChemical}`.
-/

public section

namespace Papers.arxiv_2502_17798

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Local Parameters and Vector Fields -/

section Fields

/-- Local biophysical parameters `(A, α, γ)` of the denatured Morris–Lecar neuron. -/
@[ext]
structure DMLParams where
  /-- Exponential recovery prefactor `A`. -/
  A : ℝ
  /-- Exponential recovery slope `α`. -/
  α : ℝ
  /-- Recovery decay rate `γ`. -/
  γ : ℝ

/-- Standing positivity assumption `A > 0`, `α > 0`, `γ > 0` for the local parameters. -/
@[expose] def DMLParams.Positive (p : DMLParams) : Prop :=
  0 < p.A ∧ 0 < p.α ∧ 0 < p.γ

/-- Explicit defining formula for `DMLParams.Positive`. -/
theorem DMLParams.positive_def (p : DMLParams) :
    p.Positive = (0 < p.A ∧ 0 < p.α ∧ 0 < p.γ) := rfl

/-- Default parameter values `A = 0.0041`, `α = 5.276`, `γ = 0.3` from `\eqref{eq:param}`. -/
@[expose] def DMLParams.paperDefault : DMLParams :=
  ⟨0.0041, 5.276, 0.3⟩

/-- Explicit defining tuple for `DMLParams.paperDefault`. -/
theorem DMLParams.paperDefault_def :
    DMLParams.paperDefault = ⟨0.0041, 5.276, 0.3⟩ := rfl

/-- The default parameter triple `DMLParams.paperDefault` satisfies `Positive`. -/
theorem DMLParams.paperDefault_positive : DMLParams.paperDefault.Positive := by
  simp only [DMLParams.positive_def, DMLParams.paperDefault]
  norm_num

/-- Right-hand side vector field of the 2D single-cell denatured Morris–Lecar system
`\eqref{eq:DML_2D}` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def dml2DField (p : DMLParams) (I : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 ^ 2 * (1 - u 0) - u 1 + I, p.A * Real.exp (p.α * u 0) - p.γ * u 1]

@[simp]
theorem dml2DField_zero (p : DMLParams) (I : ℝ) (u : Fin 2 → ℝ) :
    dml2DField p I u 0 = u 0 ^ 2 * (1 - u 0) - u 1 + I := rfl

@[simp]
theorem dml2DField_one (p : DMLParams) (I : ℝ) (u : Fin 2 → ℝ) :
    dml2DField p I u 1 = p.A * Real.exp (p.α * u 0) - p.γ * u 1 := rfl

/-- Right-hand side vector field of the 4D linearly coupled dimer `\eqref{eq:DML_4D}` on
`Fin 4 → ℝ` with state `(x₁, y₁, x₂, y₂)`. -/
@[expose] noncomputable def dml4DLinearField (p : DMLParams) (I θ : ℝ)
    (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 0 ^ 2 * (1 - u 0) - u 1 + I + θ * (u 2 - u 0),
    p.A * Real.exp (p.α * u 0) - p.γ * u 1,
    u 2 ^ 2 * (1 - u 2) - u 3 + I + θ * (u 0 - u 2),
    p.A * Real.exp (p.α * u 2) - p.γ * u 3]

@[simp]
theorem dml4DLinearField_zero (p : DMLParams) (I θ : ℝ) (u : Fin 4 → ℝ) :
    dml4DLinearField p I θ u 0 = u 0 ^ 2 * (1 - u 0) - u 1 + I + θ * (u 2 - u 0) := rfl

@[simp]
theorem dml4DLinearField_one (p : DMLParams) (I θ : ℝ) (u : Fin 4 → ℝ) :
    dml4DLinearField p I θ u 1 = p.A * Real.exp (p.α * u 0) - p.γ * u 1 := rfl

@[simp]
theorem dml4DLinearField_two (p : DMLParams) (I θ : ℝ) (u : Fin 4 → ℝ) :
    dml4DLinearField p I θ u 2 = u 2 ^ 2 * (1 - u 2) - u 3 + I + θ * (u 0 - u 2) := rfl

@[simp]
theorem dml4DLinearField_three (p : DMLParams) (I θ : ℝ) (u : Fin 4 → ℝ) :
    dml4DLinearField p I θ u 3 = p.A * Real.exp (p.α * u 2) - p.γ * u 3 := rfl

/-- Sigmoidal synaptic activation function `ζ(x) = 1 / (1 + exp (-λ (x - q)))`. -/
@[expose] noncomputable def sigmoidCoupling (lam q x : ℝ) : ℝ :=
  Real.sigmoid (lam * (x - q))

/-- Explicit sigmoid activation formula for `sigmoidCoupling`. -/
theorem sigmoidCoupling_def (lam q x : ℝ) :
    sigmoidCoupling lam q x = Real.sigmoid (lam * (x - q)) := rfl

/-- Explicit fraction formula for `sigmoidCoupling`. -/
theorem sigmoidCoupling_eq (lam q x : ℝ) :
    sigmoidCoupling lam q x = 1 / (1 + Real.exp (-lam * (x - q))) := by
  rw [sigmoidCoupling, Real.sigmoid_def, one_div, neg_mul]

/-- Closed-form derivative `R(x) = λ exp (-λ (x - q)) / (1 + exp (-λ (x - q)))^2` of
`sigmoidCoupling`. -/
@[expose] noncomputable def sigmoidDerivR (lam q x : ℝ) : ℝ :=
  lam * Real.exp (-lam * (x - q)) / (1 + Real.exp (-lam * (x - q))) ^ 2

/-- Explicit derivative formula for `sigmoidDerivR`. -/
theorem sigmoidDerivR_def (lam q x : ℝ) :
    sigmoidDerivR lam q x =
      lam * Real.exp (-lam * (x - q)) / (1 + Real.exp (-lam * (x - q))) ^ 2 := rfl

/-- Sigmoid-product identity `R(x) = lam * ζ(x) * (1 - ζ(x))`. -/
theorem sigmoidDerivR_eq_sigmoid (lam q x : ℝ) :
    sigmoidDerivR lam q x =
      lam * (Real.sigmoid (lam * (x - q)) * (1 - Real.sigmoid (lam * (x - q)))) := by
  rw [sigmoidDerivR, Real.sigmoid_mul_one_sub_sigmoid, neg_mul, mul_div_assoc]

/-- Nonnegativity of `sigmoidDerivR lam q x` whenever `0 ≤ lam`. -/
theorem sigmoidDerivR_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (q x : ℝ) :
    0 ≤ sigmoidDerivR lam q x := by
  rw [sigmoidDerivR]
  positivity

/-- Exact real derivative of `x ↦ sigmoidCoupling lam q x` is `sigmoidDerivR lam q x`. -/
theorem hasDerivAt_sigmoidCoupling (lam q x : ℝ) :
    HasDerivAt (sigmoidCoupling lam q) (sigmoidDerivR lam q x) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * (t - q)) lam x := by
    simpa using ((hasDerivAt_id x).sub_const q).const_mul lam
  have hsig := (Real.hasDerivAt_sigmoid (lam * (x - q))).comp x hlin
  rw [mul_comm _ lam, ← sigmoidDerivR_eq_sigmoid] at hsig
  exact hsig

/-- Right-hand side vector field of the 4D sigmoidally coupled dimer `\eqref{eq:dML_4D_chemical}`
on `Fin 4 → ℝ` with state `(x₁, y₁, x₂, y₂)`. -/
@[expose] noncomputable def dml4DSigmoidField (p : DMLParams) (I σ lam q vs : ℝ)
    (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 0 ^ 2 * (1 - u 0) - u 1 + I + σ * (vs - u 0) * sigmoidCoupling lam q (u 2),
    p.A * Real.exp (p.α * u 0) - p.γ * u 1,
    u 2 ^ 2 * (1 - u 2) - u 3 + I + σ * (vs - u 2) * sigmoidCoupling lam q (u 0),
    p.A * Real.exp (p.α * u 2) - p.γ * u 3]

@[simp]
theorem dml4DSigmoidField_zero (p : DMLParams) (I σ lam q vs : ℝ) (u : Fin 4 → ℝ) :
    dml4DSigmoidField p I σ lam q vs u 0 =
      u 0 ^ 2 * (1 - u 0) - u 1 + I + σ * (vs - u 0) * sigmoidCoupling lam q (u 2) := rfl

@[simp]
theorem dml4DSigmoidField_one (p : DMLParams) (I σ lam q vs : ℝ) (u : Fin 4 → ℝ) :
    dml4DSigmoidField p I σ lam q vs u 1 =
      p.A * Real.exp (p.α * u 0) - p.γ * u 1 := rfl

@[simp]
theorem dml4DSigmoidField_two (p : DMLParams) (I σ lam q vs : ℝ) (u : Fin 4 → ℝ) :
    dml4DSigmoidField p I σ lam q vs u 2 =
      u 2 ^ 2 * (1 - u 2) - u 3 + I + σ * (vs - u 2) * sigmoidCoupling lam q (u 0) := rfl

@[simp]
theorem dml4DSigmoidField_three (p : DMLParams) (I σ lam q vs : ℝ) (u : Fin 4 → ℝ) :
    dml4DSigmoidField p I σ lam q vs u 3 =
      p.A * Real.exp (p.α * u 2) - p.γ * u 3 := rfl

/-- At `σ = 0`, the sigmoidally coupled dimer reduces to two uncoupled single-cell systems. -/
@[simp]
theorem dml4DSigmoidField_zero_coupling (p : DMLParams) (I lam q vs : ℝ) (u : Fin 4 → ℝ) :
    dml4DSigmoidField p I 0 lam q vs u = dml4DLinearField p I 0 u := by
  ext i
  fin_cases i <;> simp

end Fields

/-! ### 2. Nullcline Curves and Equilibria -/

section Equilibria

private lemma forall_fin_four_iff {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Recovery nullcline `y_∞(x) = (A / γ) exp (α x)`. -/
@[expose] noncomputable def yInf (p : DMLParams) (x : ℝ) : ℝ :=
  p.A * Real.exp (p.α * x) / p.γ

/-- Explicit defining formula for `yInf`. -/
theorem yInf_def (p : DMLParams) (x : ℝ) :
    yInf p x = p.A * Real.exp (p.α * x) / p.γ := rfl

/-- Equilibrium current parameterization `I_∞(x) = (A / γ) exp (α x) - x^2 (1 - x)`. -/
@[expose] noncomputable def IInf (p : DMLParams) (x : ℝ) : ℝ :=
  yInf p x - x ^ 2 * (1 - x)

/-- Explicit defining formula for `IInf`. -/
theorem IInf_def (p : DMLParams) (x : ℝ) :
    IInf p x = p.A * Real.exp (p.α * x) / p.γ - x ^ 2 * (1 - x) := rfl

/-- Equilibrium current parameterization for symmetric equilibria of the sigmoidally coupled
dimer: `I_{∞,σ}(x) = I_∞(x) - σ (v_s - x) ζ(x)`. -/
@[expose] noncomputable def IInfSigmoid (p : DMLParams) (σ lam q vs x : ℝ) : ℝ :=
  IInf p x - σ * (vs - x) * sigmoidCoupling lam q x

/-- Explicit defining formula for `IInfSigmoid`. -/
theorem IInfSigmoid_def (p : DMLParams) (σ lam q vs x : ℝ) :
    IInfSigmoid p σ lam q vs x = IInf p x - σ * (vs - x) * sigmoidCoupling lam q x := rfl

/-- Predicate characterizing equilibrium points `(x*, y*)` of the 2D single-cell system
`\eqref{eq:DML_2D}`. -/
@[expose] def IsEq2D (p : DMLParams) (I : ℝ) (u : Fin 2 → ℝ) : Prop :=
  dml2DField p I u = 0

/-- Componentwise characterization of `IsEq2D`. -/
theorem isEq2D_iff (p : DMLParams) (I : ℝ) (u : Fin 2 → ℝ) :
    IsEq2D p I u ↔
      u 0 ^ 2 * (1 - u 0) - u 1 + I = 0 ∧ p.A * Real.exp (p.α * u 0) - p.γ * u 1 = 0 := by
  rw [IsEq2D, funext_iff, Fin.forall_fin_two]
  simp

/-- Scalar reduction of 2D equilibria: when `γ ≠ 0`, `u` is an equilibrium if and only if
`u 1 = yInf p (u 0)` and `IInf p (u 0) = I`. -/
theorem isEq2D_iff_IInf {p : DMLParams} (hγ : p.γ ≠ 0) (I : ℝ) (u : Fin 2 → ℝ) :
    IsEq2D p I u ↔ u 1 = yInf p (u 0) ∧ IInf p (u 0) = I := by
  rw [isEq2D_iff]; constructor
  · rintro ⟨h1, h2⟩
    have hy : u 1 = yInf p (u 0) := by rw [yInf, eq_div_iff hγ]; linarith
    refine ⟨hy, ?_⟩; rw [IInf_def, ← yInf, ← hy]; linarith
  · rintro ⟨hy, hI⟩
    have h2 : p.A * Real.exp (p.α * u 0) - p.γ * u 1 = 0 := by
      rw [hy, yInf, mul_div_cancel₀ _ hγ, sub_self]
    refine ⟨?_, h2⟩; rw [IInf_def, ← yInf, ← hy] at hI; linarith

/-- Symmetric equilibrium predicate for `(x*, y*, x*, y*)` in the linearly coupled 4D dimer
`\eqref{eq:DML_4D}`. -/
@[expose] def IsSymmEq4DLinear (p : DMLParams) (I θ x y : ℝ) : Prop :=
  dml4DLinearField p I θ ![x, y, x, y] = 0

/-- A symmetric point `(x*, y*, x*, y*)` is an equilibrium of `\eqref{eq:DML_4D}` if and only if
`(x*, y*)` is an equilibrium of `\eqref{eq:DML_2D}` (independent of `θ`). -/
theorem isSymmEq4DLinear_iff (p : DMLParams) (I θ x y : ℝ) :
    IsSymmEq4DLinear p I θ x y ↔ IsEq2D p I ![x, y] := by
  have h0 : (![x, y, x, y] : Fin 4 → ℝ) 0 = x := rfl
  have h1 : (![x, y, x, y] : Fin 4 → ℝ) 1 = y := rfl
  have h2 : (![x, y, x, y] : Fin 4 → ℝ) 2 = x := rfl
  have h3 : (![x, y, x, y] : Fin 4 → ℝ) 3 = y := rfl
  have k0 : (![x, y] : Fin 2 → ℝ) 0 = x := rfl; have k1 : (![x, y] : Fin 2 → ℝ) 1 = y := rfl
  rw [IsSymmEq4DLinear, isEq2D_iff, funext_iff, forall_fin_four_iff]
  simp only [Pi.zero_apply, dml4DLinearField_zero, dml4DLinearField_one, dml4DLinearField_two,
    dml4DLinearField_three, h0, h1, h2, h3, k0, k1, sub_self, mul_zero, add_zero]
  tauto

/-- Scalar reduction of symmetric equilibria of `\eqref{eq:DML_4D}` via `IInf`. -/
theorem isSymmEq4DLinear_iff_IInf {p : DMLParams} (hγ : p.γ ≠ 0) (I θ x y : ℝ) :
    IsSymmEq4DLinear p I θ x y ↔ y = yInf p x ∧ IInf p x = I := by
  rw [isSymmEq4DLinear_iff, isEq2D_iff_IInf hγ]; rfl

/-- Symmetric equilibrium predicate for `(x*, y*, x*, y*)` in the sigmoidally coupled 4D dimer
`\eqref{eq:dML_4D_chemical}`. -/
@[expose] def IsSymmEq4DSigmoid (p : DMLParams) (I σ lam q vs x y : ℝ) : Prop :=
  dml4DSigmoidField p I σ lam q vs ![x, y, x, y] = 0

/-- Scalar reduction of symmetric equilibria of `\eqref{eq:dML_4D_chemical}` via `IInfSigmoid`. -/
theorem isSymmEq4DSigmoid_iff_IInfSigmoid {p : DMLParams} (hγ : p.γ ≠ 0)
    (I σ lam q vs x y : ℝ) :
    IsSymmEq4DSigmoid p I σ lam q vs x y ↔
      y = yInf p x ∧ IInfSigmoid p σ lam q vs x = I := by
  have h0 : (![x, y, x, y] : Fin 4 → ℝ) 0 = x := rfl
  have h1 : (![x, y, x, y] : Fin 4 → ℝ) 1 = y := rfl
  have h2 : (![x, y, x, y] : Fin 4 → ℝ) 2 = x := rfl
  have h3 : (![x, y, x, y] : Fin 4 → ℝ) 3 = y := rfl
  rw [IsSymmEq4DSigmoid, funext_iff, forall_fin_four_iff]
  simp only [Pi.zero_apply, dml4DSigmoidField_zero, dml4DSigmoidField_one,
    dml4DSigmoidField_two, dml4DSigmoidField_three, h0, h1, h2, h3]
  constructor
  · rintro ⟨h0', h1', _, _⟩
    have hy : y = yInf p x := by rw [yInf, eq_div_iff hγ]; linarith
    refine ⟨hy, ?_⟩; rw [IInfSigmoid, IInf_def, ← yInf, ← hy]; linarith
  · rintro ⟨hy, hI⟩
    have h1' : p.A * Real.exp (p.α * x) - p.γ * y = 0 := by
      rw [hy, yInf, mul_div_cancel₀ _ hγ, sub_self]
    rw [IInfSigmoid, IInf_def, ← yInf, ← hy] at hI
    refine ⟨by linarith, h1', by linarith, h1'⟩

end Equilibria

/-! ### 3. Caputo Fractional Systems, Constant Equilibria, and `β → 1⁻` Limit -/

section CaputoSystems

/-- Solution predicate on `[0, ∞)` for the 2D Caputo-type denatured Morris–Lecar neuron
`\eqref{eq:DML_2D}` anchored at `t₀ = 0`. -/
abbrev IsCaputo2DSol (p : DMLParams) (I β : ℝ) (X : ℝ → Fin 2 → ℝ) : Prop :=
  ODE.IsCaputoGlobalSol β (dml2DField p I) X

/-- Solution predicate on `[0, ∞)` for the 4D linearly coupled Caputo-type dimer
`\eqref{eq:DML_4D}` anchored at `t₀ = 0`. -/
abbrev IsCaputo4DLinearSol (p : DMLParams) (I θ β : ℝ) (X : ℝ → Fin 4 → ℝ) : Prop :=
  ODE.IsCaputoGlobalSol β (dml4DLinearField p I θ) X

/-- Solution predicate on `[0, ∞)` for the 4D sigmoidally coupled Caputo-type dimer
`\eqref{eq:dML_4D_chemical}` anchored at `t₀ = 0`. -/
abbrev IsCaputo4DSigmoidSol (p : DMLParams) (I σ lam q vs β : ℝ) (X : ℝ → Fin 4 → ℝ) : Prop :=
  ODE.IsCaputoGlobalSol β (dml4DSigmoidField p I σ lam q vs) X

/-- A constant trajectory `t ↦ u` solves `\eqref{eq:DML_2D}` if and only if `u` is an equilibrium
point. -/
theorem isCaputo2DSol_const_iff (p : DMLParams) (I β : ℝ) (u : Fin 2 → ℝ) :
    IsCaputo2DSol p I β (fun _ ↦ u) ↔ IsEq2D p I u :=
  ⟨fun h ↦ by simpa [IsEq2D, caputoDeriv_const] using (h.caputoDeriv_eq zero_lt_one).symm,
    fun h ↦ ODE.isCaputoGlobalSol_const h⟩

/-- A constant trajectory `t ↦ ![x, y, x, y]` solves `\eqref{eq:DML_4D}` if and only if
`(x, y, x, y)` is a symmetric equilibrium. -/
theorem isCaputo4DLinearSol_const_iff (p : DMLParams) (I θ β x y : ℝ) :
    IsCaputo4DLinearSol p I θ β (fun _ ↦ ![x, y, x, y]) ↔ IsSymmEq4DLinear p I θ x y :=
  ⟨fun h ↦ by
    simpa [IsSymmEq4DLinear, caputoDeriv_const] using (h.caputoDeriv_eq zero_lt_one).symm,
    fun h ↦ ODE.isCaputoGlobalSol_const h⟩

/-- A constant trajectory `t ↦ ![x, y, x, y]` solves `\eqref{eq:dML_4D_chemical}` if and only if
`(x, y, x, y)` is a symmetric equilibrium. -/
theorem isCaputo4DSigmoidSol_const_iff (p : DMLParams) (I σ lam q vs β x y : ℝ) :
    IsCaputo4DSigmoidSol p I σ lam q vs β (fun _ ↦ ![x, y, x, y]) ↔
      IsSymmEq4DSigmoid p I σ lam q vs x y :=
  ⟨fun h ↦ by
    simpa [IsSymmEq4DSigmoid, caputoDeriv_const] using (h.caputoDeriv_eq zero_lt_one).symm,
    fun h ↦ ODE.isCaputoGlobalSol_const h⟩

private lemma contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ (2 : WithTop ℕ∞) (fun u : Fin n → ℝ ↦ u i) :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).contDiff

private lemma contDiff_dmlBase {n : ℕ} (i j : Fin n) (I : ℝ) :
    ContDiff ℝ (2 : WithTop ℕ∞) (fun u : Fin n → ℝ ↦ u i ^ 2 * (1 - u i) - u j + I) :=
  ((((contDiff_coord i).pow 2).mul (contDiff_const.sub (contDiff_coord i))).sub
    (contDiff_coord j)).add contDiff_const

private lemma contDiff_dmlRec {n : ℕ} (i j : Fin n) (p : DMLParams) :
    ContDiff ℝ (2 : WithTop ℕ∞) (fun u : Fin n → ℝ ↦ p.A * Real.exp (p.α * u i) - p.γ * u j) :=
  (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord i)))).sub
    (contDiff_const.mul (contDiff_coord j))

/-- `C²` regularity of the 2D denatured Morris–Lecar vector field `dml2DField p I`. -/
theorem contDiff_dml2DField (p : DMLParams) (I : ℝ) :
    ContDiff ℝ (2 : WithTop ℕ∞) (dml2DField p I) := by
  rw [contDiff_pi]; intro i
  fin_cases i <;> [exact contDiff_dmlBase 0 1 I; exact contDiff_dmlRec 0 1 p]

/-- `C²` regularity of the 4D linearly coupled vector field `dml4DLinearField p I θ`. -/
theorem contDiff_dml4DLinearField (p : DMLParams) (I θ : ℝ) :
    ContDiff ℝ (2 : WithTop ℕ∞) (dml4DLinearField p I θ) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact (contDiff_dmlBase 0 1 I).add
      (contDiff_const.mul ((contDiff_coord 2).sub (contDiff_coord 0)))
  · exact contDiff_dmlRec 0 1 p
  · exact (contDiff_dmlBase 2 3 I).add
      (contDiff_const.mul ((contDiff_coord 0).sub (contDiff_coord 2)))
  · exact contDiff_dmlRec 2 3 p

/-- `C²` regularity of the 4D sigmoidally coupled vector field
`dml4DSigmoidField p I σ lam q vs`. -/
theorem contDiff_dml4DSigmoidField (p : DMLParams) (I σ lam q vs : ℝ) :
    ContDiff ℝ (2 : WithTop ℕ∞) (dml4DSigmoidField p I σ lam q vs) := by
  have hsig : ContDiff ℝ (2 : WithTop ℕ∞) Real.sigmoid := contDiff_sigmoid.of_le le_top
  rw [contDiff_pi]; intro i; fin_cases i
  · exact (contDiff_dmlBase 0 1 I).add
      ((contDiff_const.mul (contDiff_const.sub (contDiff_coord 0))).mul
        (hsig.comp (contDiff_const.mul ((contDiff_coord 2).sub contDiff_const))))
  · exact contDiff_dmlRec 0 1 p
  · exact (contDiff_dmlBase 2 3 I).add
      ((contDiff_const.mul (contDiff_const.sub (contDiff_coord 2))).mul
        (hsig.comp (contDiff_const.mul ((contDiff_coord 0).sub contDiff_const))))
  · exact contDiff_dmlRec 2 3 p

/-- Classical integer-order recovery (`β → 1⁻`) for a uniformly convergent family of 2D Caputo
solutions on `[0, T]`: the limit trajectory satisfies the integral equation on `[0, T]` and the
classical integer-order denatured Morris–Lecar ODE `\eqref{eq:dML}` on `(0, T)`. -/
theorem deriv_eq_dml2DField_of_caputo_nhdsLT_one (p : DMLParams) (I : ℝ) {T : ℝ} (hT : 0 < T)
    {X : ℝ → ℝ → Fin 2 → ℝ} {X₁ : ℝ → Fin 2 → ℝ}
    (hsol : ∀ᶠ β in 𝓝[<] (1 : ℝ), IsCaputo2DSol p I β (X β))
    (hlim : TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T)) :
    ContinuousOn X₁ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, X₁ t = X₁ 0 + ∫ s in (0 : ℝ)..t, dml2DField p I (X₁ s)) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt X₁ (dml2DField p I (X₁ t)) t ∧
        deriv X₁ t = dml2DField p I (X₁ t)) :=
  hasDerivAt_of_tendstoUniformlyOn_isCaputoLocalSol (contDiff_dml2DField p I).continuous hT
    (hsol.mono fun _ hβ ↦ hβ.restrict_Icc hT.le) hlim

/-- Classical integer-order recovery (`β → 1⁻`) for a uniformly convergent family of 4D linearly
coupled Caputo dimer solutions on `[0, T]`. -/
theorem deriv_eq_dml4DLinearField_of_caputo_nhdsLT_one (p : DMLParams) (I θ : ℝ) {T : ℝ}
    (hT : 0 < T) {X : ℝ → ℝ → Fin 4 → ℝ} {X₁ : ℝ → Fin 4 → ℝ}
    (hsol : ∀ᶠ β in 𝓝[<] (1 : ℝ), IsCaputo4DLinearSol p I θ β (X β))
    (hlim : TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T)) :
    ContinuousOn X₁ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, X₁ t = X₁ 0 + ∫ s in (0 : ℝ)..t, dml4DLinearField p I θ (X₁ s)) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt X₁ (dml4DLinearField p I θ (X₁ t)) t ∧
        deriv X₁ t = dml4DLinearField p I θ (X₁ t)) :=
  hasDerivAt_of_tendstoUniformlyOn_isCaputoLocalSol (contDiff_dml4DLinearField p I θ).continuous hT
    (hsol.mono fun _ hβ ↦ hβ.restrict_Icc hT.le) hlim

/-- Classical integer-order recovery (`β → 1⁻`) for a uniformly convergent family of 4D sigmoidally
coupled Caputo dimer solutions on `[0, T]`. -/
theorem deriv_eq_dml4DSigmoidField_of_caputo_nhdsLT_one (p : DMLParams) (I σ lam q vs : ℝ)
    {T : ℝ} (hT : 0 < T) {X : ℝ → ℝ → Fin 4 → ℝ} {X₁ : ℝ → Fin 4 → ℝ}
    (hsol : ∀ᶠ β in 𝓝[<] (1 : ℝ), IsCaputo4DSigmoidSol p I σ lam q vs β (X β))
    (hlim : TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T)) :
    ContinuousOn X₁ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, X₁ t = X₁ 0 + ∫ s in (0 : ℝ)..t, dml4DSigmoidField p I σ lam q vs (X₁ s)) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt X₁ (dml4DSigmoidField p I σ lam q vs (X₁ t)) t ∧
        deriv X₁ t = dml4DSigmoidField p I σ lam q vs (X₁ t)) :=
  hasDerivAt_of_tendstoUniformlyOn_isCaputoLocalSol
    (contDiff_dml4DSigmoidField p I σ lam q vs).continuous hT
    (hsol.mono fun _ hβ ↦ hβ.restrict_Icc hT.le) hlim

end CaputoSystems

/-! ### 4. Jacobians, Traces, Determinants, and Fréchet Derivatives -/

section Jacobians

/-- Jacobian matrix of `\eqref{eq:DML_2D}` at an equilibrium `(x*, y*)`. -/
@[expose] noncomputable def dml2DJacobian (p : DMLParams) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![x * (2 - 3 * x), -1], ![p.α * p.A * Real.exp (p.α * x), -p.γ]]

/-- Explicit matrix formula for `dml2DJacobian`. -/
theorem dml2DJacobian_def (p : DMLParams) (x : ℝ) :
    dml2DJacobian p x =
      Matrix.of ![![x * (2 - 3 * x), -1], ![p.α * p.A * Real.exp (p.α * x), -p.γ]] := rfl

/-- Trace `τ(x*) = x* (2 - 3 x*) - γ` of the 2D Jacobian (`\eqref{eq:trace2D}`). -/
@[expose] noncomputable def tau2D (p : DMLParams) (x : ℝ) : ℝ := x * (2 - 3 * x) - p.γ

/-- Explicit defining formula for `tau2D`. -/
theorem tau2D_def (p : DMLParams) (x : ℝ) : tau2D p x = x * (2 - 3 * x) - p.γ := rfl

/-- Determinant `δ(x*) = -γ x* (2 - 3 x*) + α A exp (α x*)` of the 2D Jacobian
(`\eqref{eq:deter2D}`). -/
@[expose] noncomputable def delta2D (p : DMLParams) (x : ℝ) : ℝ :=
  -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x)

/-- Explicit defining formula for `delta2D`. -/
theorem delta2D_def (p : DMLParams) (x : ℝ) :
    delta2D p x = -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) := rfl

@[simp]
theorem trace_dml2DJacobian (p : DMLParams) (x : ℝ) :
    (dml2DJacobian p x).trace = tau2D p x := by
  simp [dml2DJacobian, tau2D, Matrix.trace_fin_two, sub_eq_add_neg]

@[simp]
theorem det_dml2DJacobian (p : DMLParams) (x : ℝ) :
    (dml2DJacobian p x).det = delta2D p x := by
  simp [dml2DJacobian, delta2D, Matrix.det_fin_two]; ring

private abbrev pFin {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma hasFDerivAt_proj_fin {n : ℕ} (i : Fin n) (u : Fin n → ℝ) :
    HasFDerivAt (fun v : Fin n → ℝ ↦ v i) (pFin i) u := (pFin i).hasFDerivAt

private lemma hasFDerivAt_dmlBase {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) (I : ℝ) :
    HasFDerivAt (fun v : Fin n → ℝ ↦ v i ^ 2 * (1 - v i) - v j + I)
      ((u i * (2 - 3 * u i)) • pFin i + (-1 : ℝ) • pFin j) u := by
  have hi := hasFDerivAt_proj_fin i u; have hj := hasFDerivAt_proj_fin j u
  have hsq : HasFDerivAt (fun v : Fin n → ℝ ↦ v i ^ 2) ((2 * u i) • pFin i) u := by
    simpa [pow_one] using hi.pow 2
  have hsub : HasFDerivAt (fun v : Fin n → ℝ ↦ 1 - v i) (-pFin i) u :=
    ((hasFDerivAt_const (1 : ℝ) u).sub hi).congr_fderiv (by ext v; simp)
  refine (((hsq.mul hsub).sub hj).add (hasFDerivAt_const I u)).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, neg_apply, zero_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_exp_pair {n : ℕ} (p : DMLParams) (u : Fin n → ℝ) (i j : Fin n) :
    HasFDerivAt (fun v : Fin n → ℝ ↦ p.A * Real.exp (p.α * v i) - p.γ * v j)
      ((p.α * p.A * Real.exp (p.α * u i)) • pFin i + (-p.γ) • pFin j) u := by
  have hi := hasFDerivAt_proj_fin i u; have hj := hasFDerivAt_proj_fin j u
  refine (((hi.const_mul p.α).exp.const_mul p.A).sub (hj.const_mul p.γ)).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]; ring

/-- Exact Fréchet differentiability of `dml2DField p I` at any `u : Fin 2 → ℝ`, with derivative
represented by `dml2DJacobian p (u 0)`. -/
theorem hasFDerivAt_dml2DField (p : DMLParams) (I : ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (dml2DField p I) (dml2DJacobian p (u 0)).mulVecLin.toContinuousLinearMap u := by
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ := (u 0 * (2 - 3 * u 0)) • pFin 0 + (-1 : ℝ) • pFin 1
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (p.α * p.A * Real.exp (p.α * u 0)) • pFin 0 + (-p.γ) • pFin 1
  have hpi : HasFDerivAt (fun v : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ dml2DField p I v i)
      (ContinuousLinearMap.pi ![L0, L1]) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hasFDerivAt_dmlBase u 0 1 I
    · exact hasFDerivAt_exp_pair p u 0 1
  convert hpi using 1; ext v i; fin_cases i <;>
    simp [L0, L1, dml2DJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Diagonal `2 × 2` block `J₁` of the linearly coupled 4D Jacobian at `(x*, y*, x*, y*)`. -/
@[expose] noncomputable def dml4DLinearBlockDiag (p : DMLParams) (θ x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![x * (2 - 3 * x) - θ, -1], ![p.α * p.A * Real.exp (p.α * x), -p.γ]]

/-- Explicit matrix formula for `dml4DLinearBlockDiag`. -/
theorem dml4DLinearBlockDiag_def (p : DMLParams) (θ x : ℝ) :
    dml4DLinearBlockDiag p θ x =
      Matrix.of ![![x * (2 - 3 * x) - θ, -1], ![p.α * p.A * Real.exp (p.α * x), -p.γ]] := rfl

/-- Off-diagonal coupling `2 × 2` block `Θ` of the linearly coupled 4D Jacobian. -/
@[expose] def dml4DLinearBlockCoup (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![θ, 0], ![0, 0]]

/-- Explicit matrix formula for `dml4DLinearBlockCoup`. -/
theorem dml4DLinearBlockCoup_def (θ : ℝ) :
    dml4DLinearBlockCoup θ = Matrix.of ![![θ, 0], ![0, 0]] := rfl

/-- Full `4 × 4` Jacobian matrix of `\eqref{eq:DML_4D}` at `(x*, y*, x*, y*)`. -/
@[expose] noncomputable def dml4DLinearJacobian (p : DMLParams) (θ x : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.fromBlocks (dml4DLinearBlockDiag p θ x) (dml4DLinearBlockCoup θ)
    (dml4DLinearBlockCoup θ) (dml4DLinearBlockDiag p θ x)).reindex
      finSumFinEquiv finSumFinEquiv

/-- Block-matrix formula for `dml4DLinearJacobian`. -/
theorem dml4DLinearJacobian_def (p : DMLParams) (θ x : ℝ) :
    dml4DLinearJacobian p θ x =
      (Matrix.fromBlocks (dml4DLinearBlockDiag p θ x) (dml4DLinearBlockCoup θ)
        (dml4DLinearBlockCoup θ) (dml4DLinearBlockDiag p θ x)).reindex
          finSumFinEquiv finSumFinEquiv := rfl

/-- Sum of the diagonal and coupling blocks of `dml4DLinearJacobian` equals `dml2DJacobian`. -/
theorem dml4DLinearBlockDiag_add_coup (p : DMLParams) (θ x : ℝ) :
    dml4DLinearBlockDiag p θ x + dml4DLinearBlockCoup θ = dml2DJacobian p x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dml4DLinearBlockDiag, dml4DLinearBlockCoup, dml2DJacobian]

/-- Reduced `2 × 2` difference block `J₁ - Θ` for the linearly coupled 4D dimer. -/
@[expose] noncomputable def dml4DLinearDiffBlock (p : DMLParams) (θ x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![x * (2 - 3 * x) - 2 * θ, -1], ![p.α * p.A * Real.exp (p.α * x), -p.γ]]

/-- Explicit matrix formula for `dml4DLinearDiffBlock`. -/
theorem dml4DLinearDiffBlock_def (p : DMLParams) (θ x : ℝ) :
    dml4DLinearDiffBlock p θ x =
      Matrix.of ![![x * (2 - 3 * x) - 2 * θ, -1], ![p.α * p.A * Real.exp (p.α * x), -p.γ]] := rfl

/-- Difference of the diagonal and coupling blocks of `dml4DLinearJacobian` equals
`dml4DLinearDiffBlock`. -/
theorem dml4DLinearBlockDiag_sub_coup (p : DMLParams) (θ x : ℝ) :
    dml4DLinearBlockDiag p θ x - dml4DLinearBlockCoup θ = dml4DLinearDiffBlock p θ x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dml4DLinearBlockDiag, dml4DLinearBlockCoup, dml4DLinearDiffBlock]; ring

private lemma hasFDerivAt_cubic_pair (u : Fin 4 → ℝ) (i j k : Fin 4) (I θ : ℝ) :
    HasFDerivAt (fun v : Fin 4 → ℝ ↦ v i ^ 2 * (1 - v i) - v j + I + θ * (v k - v i))
      ((u i * (2 - 3 * u i) - θ) • pFin i + (-1 : ℝ) • pFin j + θ • pFin k) u := by
  refine ((hasFDerivAt_dmlBase u i j I).add
    (((hasFDerivAt_proj_fin k u).sub (hasFDerivAt_proj_fin i u)).const_mul θ)).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]; ring

private lemma fromBlocks_reindex_fin_four_mulVec (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 4 → ℝ) :
    ((Matrix.fromBlocks A B B A).reindex finSumFinEquiv finSumFinEquiv).mulVec v =
      ![A 0 0 * v 0 + A 0 1 * v 1 + B 0 0 * v 2 + B 0 1 * v 3,
        A 1 0 * v 0 + A 1 1 * v 1 + B 1 0 * v 2 + B 1 1 * v 3,
        B 0 0 * v 0 + B 0 1 * v 1 + A 0 0 * v 2 + A 0 1 * v 3,
        B 1 0 * v 0 + B 1 1 * v 1 + A 1 0 * v 2 + A 1 1 * v 3] := by
  have hs0 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 0 = Sum.inl 0 := rfl
  have hs1 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 1 = Sum.inl 1 := rfl
  have hs2 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 2 = Sum.inr 0 := rfl
  have hs3 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 3 = Sum.inr 1 := rfl
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hs0, hs1, hs2, hs3, add_assoc]

/-- Exact Fréchet differentiability of `dml4DLinearField p I θ` at a symmetric point
`![x, y, x, y]`, matching `dml4DLinearJacobian p θ x`. -/
theorem hasFDerivAt_dml4DLinearField_symm (p : DMLParams) (I θ x y : ℝ) :
    HasFDerivAt (dml4DLinearField p I θ)
      (dml4DLinearJacobian p θ x).mulVecLin.toContinuousLinearMap ![x, y, x, y] := by
  let u : Fin 4 → ℝ := ![x, y, x, y]
  let L0 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (u 0 * (2 - 3 * u 0) - θ) • pFin 0 + (-1 : ℝ) • pFin 1 + θ • pFin 2
  let L1 : (Fin 4 → ℝ) →L[ℝ] ℝ := (p.α * p.A * Real.exp (p.α * u 0)) • pFin 0 + (-p.γ) • pFin 1
  let L2 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (u 2 * (2 - 3 * u 2) - θ) • pFin 2 + (-1 : ℝ) • pFin 3 + θ • pFin 0
  let L3 : (Fin 4 → ℝ) →L[ℝ] ℝ := (p.α * p.A * Real.exp (p.α * u 2)) • pFin 2 + (-p.γ) • pFin 3
  have hpi : HasFDerivAt (fun v : Fin 4 → ℝ ↦ fun i : Fin 4 ↦ dml4DLinearField p I θ v i)
      (ContinuousLinearMap.pi ![L0, L1, L2, L3]) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hasFDerivAt_cubic_pair u 0 1 2 I θ
    · exact hasFDerivAt_exp_pair p u 0 1
    · exact hasFDerivAt_cubic_pair u 2 3 0 I θ
    · exact hasFDerivAt_exp_pair p u 2 3
  convert hpi using 1; ext v i
  change (dml4DLinearJacobian p θ x).mulVec v i = ContinuousLinearMap.pi ![L0, L1, L2, L3] v i
  rw [dml4DLinearJacobian, fromBlocks_reindex_fin_four_mulVec]
  fin_cases i <;> simp [u, L0, L1, L2, L3, dml4DLinearBlockDiag, dml4DLinearBlockCoup]; ring

/-- Diagonal `2 × 2` block `J₂` of the sigmoidally coupled 4D Jacobian at `(x*, y*, x*, y*)`. -/
@[expose] noncomputable def dml4DSigmoidBlockDiag (p : DMLParams) (σ lam q x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![x * (2 - 3 * x) - σ * sigmoidCoupling lam q x, -1],
    ![p.α * p.A * Real.exp (p.α * x), -p.γ]]

/-- Off-diagonal coupling `2 × 2` block `Σ` of the sigmoidally coupled 4D Jacobian at
`(x*, y*, x*, y*)`. -/
@[expose] noncomputable def dml4DSigmoidBlockCoup (σ lam q vs x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σ * (vs - x) * sigmoidDerivR lam q x, 0], ![0, 0]]

/-- Full `4 × 4` Jacobian matrix of `\eqref{eq:dML_4D_chemical}` at `(x*, y*, x*, y*)`. -/
@[expose] noncomputable def dml4DSigmoidJacobian (p : DMLParams) (σ lam q vs x : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.fromBlocks (dml4DSigmoidBlockDiag p σ lam q x) (dml4DSigmoidBlockCoup σ lam q vs x)
    (dml4DSigmoidBlockCoup σ lam q vs x) (dml4DSigmoidBlockDiag p σ lam q x)).reindex
      finSumFinEquiv finSumFinEquiv

/-- Block-matrix formula for `dml4DSigmoidJacobian`. -/
theorem dml4DSigmoidJacobian_def (p : DMLParams) (σ lam q vs x : ℝ) :
    dml4DSigmoidJacobian p σ lam q vs x =
      (Matrix.fromBlocks (dml4DSigmoidBlockDiag p σ lam q x)
        (dml4DSigmoidBlockCoup σ lam q vs x) (dml4DSigmoidBlockCoup σ lam q vs x)
        (dml4DSigmoidBlockDiag p σ lam q x)).reindex
          finSumFinEquiv finSumFinEquiv := rfl

/-- Scalar entry `S⁺(x*)` or `S⁻(x*)` (with sign `s = 1` or `s = -1`) in
`\eqref{eq:traceDet4DChemical}`. -/
@[expose] noncomputable def sigmoidS (σ lam q vs x s : ℝ) : ℝ :=
  x * (2 - 3 * x) - σ * sigmoidCoupling lam q x + s * (σ * (vs - x) * sigmoidDerivR lam q x)

/-- Explicit defining formula for `sigmoidS`. -/
theorem sigmoidS_def (σ lam q vs x s : ℝ) :
    sigmoidS σ lam q vs x s =
      x * (2 - 3 * x) - σ * sigmoidCoupling lam q x +
        s * (σ * (vs - x) * sigmoidDerivR lam q x) := rfl

/-- Reduced `2 × 2` block `J₂ + s • Σ` (`s = 1` or `s = -1`) for `\eqref{eq:dML_4D_chemical}`. -/
@[expose] noncomputable def dml4DSigmoidReducedBlock (p : DMLParams) (σ lam q vs x s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![sigmoidS σ lam q vs x s, -1], ![p.α * p.A * Real.exp (p.α * x), -p.γ]]

/-- Explicit matrix formula for `dml4DSigmoidReducedBlock`. -/
theorem dml4DSigmoidReducedBlock_def (p : DMLParams) (σ lam q vs x s : ℝ) :
    dml4DSigmoidReducedBlock p σ lam q vs x s =
      Matrix.of ![![sigmoidS σ lam q vs x s, -1], ![p.α * p.A * Real.exp (p.α * x), -p.γ]] := rfl

/-- Sum `J₂ + Σ` equals `dml4DSigmoidReducedBlock ... 1`. -/
theorem dml4DSigmoidBlockDiag_add_coup (p : DMLParams) (σ lam q vs x : ℝ) :
    dml4DSigmoidBlockDiag p σ lam q x + dml4DSigmoidBlockCoup σ lam q vs x =
      dml4DSigmoidReducedBlock p σ lam q vs x 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dml4DSigmoidBlockDiag, dml4DSigmoidBlockCoup, dml4DSigmoidReducedBlock, sigmoidS]

/-- Difference `J₂ - Σ` equals `dml4DSigmoidReducedBlock ... (-1)`. -/
theorem dml4DSigmoidBlockDiag_sub_coup (p : DMLParams) (σ lam q vs x : ℝ) :
    dml4DSigmoidBlockDiag p σ lam q x - dml4DSigmoidBlockCoup σ lam q vs x =
      dml4DSigmoidReducedBlock p σ lam q vs x (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dml4DSigmoidBlockDiag, dml4DSigmoidBlockCoup, dml4DSigmoidReducedBlock, sigmoidS]; ring

private lemma hasFDerivAt_sigmoid_coupling_coord (u : Fin 4 → ℝ) (i j k : Fin 4)
    (I σ lam q vs : ℝ) :
    HasFDerivAt
      (fun v : Fin 4 → ℝ ↦
        v i ^ 2 * (1 - v i) - v j + I + σ * (vs - v i) * sigmoidCoupling lam q (v k))
      ((u i * (2 - 3 * u i) - σ * sigmoidCoupling lam q (u k)) • pFin i +
        (-1 : ℝ) • pFin j + (σ * (vs - u i) * sigmoidDerivR lam q (u k)) • pFin k) u := by
  have hleft : HasFDerivAt (fun v : Fin 4 → ℝ ↦ σ * (vs - v i)) ((-σ) • pFin i) u := by
    convert ((hasFDerivAt_const vs u).sub (hasFDerivAt_proj_fin i u)).const_mul σ using 1
    ext v; simp
  have hsig : HasFDerivAt (fun v : Fin 4 → ℝ ↦ sigmoidCoupling lam q (v k))
      ((sigmoidDerivR lam q (u k)) • pFin k) u := by
    have h1 := ((hasDerivAt_sigmoidCoupling lam q (u k)).hasFDerivAt).comp u
      (hasFDerivAt_proj_fin k u)
    change HasFDerivAt (fun v : Fin 4 → ℝ ↦ sigmoidCoupling lam q (v k)) _ u at h1
    exact h1.congr_fderiv (by ext v; simp [mul_comm])
  refine ((hasFDerivAt_dmlBase u i j I).add (hleft.mul hsig)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

/-- Exact Fréchet differentiability of `dml4DSigmoidField p I σ lam q vs` at a symmetric point
`![x, y, x, y]`, matching `dml4DSigmoidJacobian p σ lam q vs x`. -/
theorem hasFDerivAt_dml4DSigmoidField_symm (p : DMLParams) (I σ lam q vs x y : ℝ) :
    HasFDerivAt (dml4DSigmoidField p I σ lam q vs)
      (dml4DSigmoidJacobian p σ lam q vs x).mulVecLin.toContinuousLinearMap ![x, y, x, y] := by
  let u : Fin 4 → ℝ := ![x, y, x, y]
  let L0 : (Fin 4 → ℝ) →L[ℝ] ℝ := (u 0 * (2 - 3 * u 0) - σ * sigmoidCoupling lam q (u 2)) •
    pFin 0 + (-1 : ℝ) • pFin 1 + (σ * (vs - u 0) * sigmoidDerivR lam q (u 2)) • pFin 2
  let L1 : (Fin 4 → ℝ) →L[ℝ] ℝ := (p.α * p.A * Real.exp (p.α * u 0)) • pFin 0 + (-p.γ) • pFin 1
  let L2 : (Fin 4 → ℝ) →L[ℝ] ℝ := (u 2 * (2 - 3 * u 2) - σ * sigmoidCoupling lam q (u 0)) •
    pFin 2 + (-1 : ℝ) • pFin 3 + (σ * (vs - u 2) * sigmoidDerivR lam q (u 0)) • pFin 0
  let L3 : (Fin 4 → ℝ) →L[ℝ] ℝ := (p.α * p.A * Real.exp (p.α * u 2)) • pFin 2 + (-p.γ) • pFin 3
  have hpi : HasFDerivAt
      (fun v : Fin 4 → ℝ ↦ fun i : Fin 4 ↦ dml4DSigmoidField p I σ lam q vs v i)
      (ContinuousLinearMap.pi ![L0, L1, L2, L3]) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hasFDerivAt_sigmoid_coupling_coord u 0 1 2 I σ lam q vs
    · exact hasFDerivAt_exp_pair p u 0 1
    · exact hasFDerivAt_sigmoid_coupling_coord u 2 3 0 I σ lam q vs
    · exact hasFDerivAt_exp_pair p u 2 3
  convert hpi using 1; ext v i
  change (dml4DSigmoidJacobian p σ lam q vs x).mulVec v i =
    ContinuousLinearMap.pi ![L0, L1, L2, L3] v i
  rw [dml4DSigmoidJacobian, fromBlocks_reindex_fin_four_mulVec]
  fin_cases i <;> simp [u, L0, L1, L2, L3, dml4DSigmoidBlockDiag, dml4DSigmoidBlockCoup]
  · ring

end Jacobians

end Papers.arxiv_2502_17798
