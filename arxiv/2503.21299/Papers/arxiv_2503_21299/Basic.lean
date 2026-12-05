module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Mickens and Talitha Washington, "Microscopic limits of PDEs modeling macroscopic heat
conduction", arXiv:2503.21299, https://arxiv.org/abs/2503.21299. Original paper copyright (c)
2025 Ronald Mickens and Talitha Washington, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuum PDE Operators, Solution Predicates, and Discrete Random Walks

Core continuum partial differential operators, classical 1D PDE solution predicates, space-time
lattice sampling, and discrete modified random walk operators for Ronald Mickens and Talitha
Washington, *Microscopic limits of PDEs modeling macroscopic heat conduction* (`arXiv:2503.21299`,
Sections 1–3 and the 1D wave equation of Section 5).

## Main declarations

- **1D space-time partial derivative operators**: `Papers.arxiv_2503_21299.partialT`,
  `Papers.arxiv_2503_21299.partialT_def`, `Papers.arxiv_2503_21299.partialTT`,
  `Papers.arxiv_2503_21299.partialTT_def`,
  `Papers.arxiv_2503_21299.partialTT_eq_deriv_deriv`,
  `Papers.arxiv_2503_21299.partialTT_eq_deriv_partialT`,
  `Papers.arxiv_2503_21299.partialXX`, `Papers.arxiv_2503_21299.partialXX_def`,
  `Papers.arxiv_2503_21299.partialXX_eq_deriv_deriv`,
  `Papers.arxiv_2503_21299.partialTXX`, `Papers.arxiv_2503_21299.partialTXX_def`,
  `Papers.arxiv_2503_21299.partialTXX_eq_deriv_partialXX`.
- **Classical 1D PDE solution predicates and smooth benchmarks**:
  `Papers.arxiv_2503_21299.IsStandardHeatSolution`,
  `Papers.arxiv_2503_21299.isStandardHeatSolution_iff`,
  `Papers.arxiv_2503_21299.IsMaxwellCattaneoSolution`,
  `Papers.arxiv_2503_21299.isMaxwellCattaneoSolution_iff`,
  `Papers.arxiv_2503_21299.IsSymmetryHeatSolution`,
  `Papers.arxiv_2503_21299.isSymmetryHeatSolution_iff`,
  `Papers.arxiv_2503_21299.IsWaveSolution`,
  `Papers.arxiv_2503_21299.isWaveSolution_iff`,
  `Papers.arxiv_2503_21299.isStandardHeatSolution_quadratic`,
  `Papers.arxiv_2503_21299.isStandardHeatSolution_dampedCos`,
  `Papers.arxiv_2503_21299.isMaxwellCattaneoSolution_dampedCos`,
  `Papers.arxiv_2503_21299.isSymmetryHeatSolution_dampedCos`,
  `Papers.arxiv_2503_21299.isWaveSolution_travelingCos`.
- **Space-time lattice sampling**: `Papers.arxiv_2503_21299.gridSample`,
  `Papers.arxiv_2503_21299.gridSample_def`, `Papers.arxiv_2503_21299.gridSample_apply`,
  `Papers.arxiv_2503_21299.gridSample_zero_left`,
  `Papers.arxiv_2503_21299.gridSample_succ_time`,
  `Papers.arxiv_2503_21299.gridSample_add_one_space`,
  `Papers.arxiv_2503_21299.gridSample_sub_one_space`.
- **Discrete random walk operators, predicates, and unique evolution**:
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_def`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_apply`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_zero`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_one_half`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_one_third`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_const`,
  `Papers.arxiv_2503_21299.IsModifiedRandomWalk`,
  `Papers.arxiv_2503_21299.isModifiedRandomWalk_iff`,
  `Papers.arxiv_2503_21299.IsStandardRandomWalk`,
  `Papers.arxiv_2503_21299.isStandardRandomWalk_iff`,
  `Papers.arxiv_2503_21299.isModifiedRandomWalk_one_half_iff`,
  `Papers.arxiv_2503_21299.IsUniformThreePointWalk`,
  `Papers.arxiv_2503_21299.isUniformThreePointWalk_iff`,
  `Papers.arxiv_2503_21299.isModifiedRandomWalk_one_third_iff`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkEvolution`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkEvolution_zero`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkEvolution_succ`,
  `Papers.arxiv_2503_21299.isModifiedRandomWalk_modifiedRandomWalkEvolution`,
  `Papers.arxiv_2503_21299.eq_modifiedRandomWalkEvolution_of_isModifiedRandomWalk`,
  `Papers.arxiv_2503_21299.existsUnique_isModifiedRandomWalk`.

## Source correspondence

`maina.tex`:
- Eq. `\label{2pt1}` and Eq. `\label{4pt5}`: `IsStandardRandomWalk`, `isStandardRandomWalk_iff`,
  `isModifiedRandomWalk_one_half_iff`.
- Eqs. `\label{2pt2a}`, `\label{2pt2c}` and `\label{4pt2a}`,
  `\label{4pt2c}`: `gridSample`, `gridSample_def`, `gridSample_apply`, `gridSample_zero_left`,
  `gridSample_succ_time`, `gridSample_add_one_space`, `gridSample_sub_one_space`.
- Eq. `\label{2pt8}` and Section 2.1 Comments (i), (iii): `modifiedRandomWalkStep`,
  `IsModifiedRandomWalk`, `modifiedRandomWalkEvolution`, `existsUnique_isModifiedRandomWalk`.
- Eqs. `\label{3pt1}`, `\label{3pt3}`: `partialT`, `partialTT`, `partialXX`,
  `partialTXX`, `IsStandardHeatSolution`, `IsMaxwellCattaneoSolution`, `IsSymmetryHeatSolution`,
  `isStandardHeatSolution_quadratic`, `isStandardHeatSolution_dampedCos`,
  `isMaxwellCattaneoSolution_dampedCos`, `isSymmetryHeatSolution_dampedCos`.
- Eq. `\label{4pt25}`: `IsUniformThreePointWalk`, `isUniformThreePointWalk_iff`,
  `isModifiedRandomWalk_one_third_iff`.
- Eq. `\label{5pt1}`: `IsWaveSolution`, `isWaveSolution_iff`, `isWaveSolution_travelingCos`.

## Formalization Notes

None in this foundational module; see `README.md#formalization-notes` and the companion
discretization modules for Eqs. `\label{4pt1}`, and `\label{5pt4}`.
-/

public section

namespace Papers.arxiv_2503_21299

/-! ### 1. 1D Space-Time Partial Derivative Operators -/

section PartialDerivatives

/-- First-order time partial derivative `u_t(x, t)` of a 1D space-time field `u : ℝ × ℝ → ℝ`,
where the first coordinate is space `x` and the second coordinate is time `t`. -/
noncomputable def partialT (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u (x, s)) t

/-- Definitional expansion of `partialT`. -/
theorem partialT_def (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT u x t = deriv (fun s ↦ u (x, s)) t := by rfl

/-- Second-order time partial derivative `u_{tt}(x, t)` of `u : ℝ × ℝ → ℝ`. -/
noncomputable def partialTT (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv 2 (fun s ↦ u (x, s)) t

/-- Definitional expansion of `partialTT`. -/
theorem partialTT_def (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialTT u x t = iteratedDeriv 2 (fun s ↦ u (x, s)) t := by rfl

/-- `partialTT` equals the nested one-dimensional time derivative `deriv (deriv (u(x, ·))) t`. -/
theorem partialTT_eq_deriv_deriv (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialTT u x t = deriv (deriv (fun s ↦ u (x, s))) t := by
  rw [partialTT_def, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- `partialTT` equals the time derivative of `s ↦ partialT u x s` at `t`. -/
theorem partialTT_eq_deriv_partialT (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialTT u x t = deriv (fun s ↦ partialT u x s) t :=
  partialTT_eq_deriv_deriv u x t

/-- Second-order spatial partial derivative `u_{xx}(x, t)` of `u : ℝ × ℝ → ℝ`. -/
noncomputable def partialXX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv 2 (fun y ↦ u (y, t)) x

/-- Definitional expansion of `partialXX`. -/
theorem partialXX_def (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = iteratedDeriv 2 (fun y ↦ u (y, t)) x := by rfl

/-- `partialXX` equals the nested one-dimensional spatial derivative `deriv (deriv (u(·, t))) x`. -/
theorem partialXX_eq_deriv_deriv (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = deriv (deriv (fun y ↦ u (y, t))) x := by
  rw [partialXX_def, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Mixed third-order partial derivative `u_{txx}(x, t) = ∂_t (∂_{xx} u)(x, t)` of
`u : ℝ × ℝ → ℝ`. -/
noncomputable def partialTXX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ u (y, s)) x) t

/-- Definitional expansion of `partialTXX`. -/
theorem partialTXX_def (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialTXX u x t = deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ u (y, s)) x) t := by rfl

/-- `partialTXX` equals the time derivative of `s ↦ partialXX u x s` at `t`. -/
theorem partialTXX_eq_deriv_partialXX (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialTXX u x t = deriv (fun s ↦ partialXX u x s) t := by rfl

end PartialDerivatives

/-! ### 2. Classical 1D PDE Solution Predicates and Smooth Benchmarks -/

section PDESolutions

/-- Classical global solution predicate for the 1D standard heat equation `u_t = D u_{xx}`,
requiring differentiability in time and `C^2` regularity in space at every slice. -/
def IsStandardHeatSolution (D : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ x, Differentiable ℝ (fun s ↦ u (x, s))) ∧
    (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
    ∀ x t, partialT u x t = D * partialXX u x t

/-- Definitional expansion of `IsStandardHeatSolution`. -/
theorem isStandardHeatSolution_def (D : ℝ) (u : ℝ × ℝ → ℝ) :
    IsStandardHeatSolution D u =
      ((∀ x, Differentiable ℝ (fun s ↦ u (x, s))) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
        ∀ x t, partialT u x t = D * partialXX u x t) := by rfl

@[simp, grind =] theorem isStandardHeatSolution_iff (D : ℝ) (u : ℝ × ℝ → ℝ) :
    IsStandardHeatSolution D u ↔
      (∀ x, Differentiable ℝ (fun s ↦ u (x, s))) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
        ∀ x t, partialT u x t = D * partialXX u x t := by rfl

/-- Classical global solution predicate for the 1D Maxwell-Cattaneo (damped wave) heat conduction
equation `τ u_{tt} + u_t = D u_{xx}`, with `C^2` regularity in both time and space. -/
def IsMaxwellCattaneoSolution (τ D : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ x, ContDiff ℝ 2 (fun s ↦ u (x, s))) ∧
    (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
    ∀ x t, τ * partialTT u x t + partialT u x t = D * partialXX u x t

/-- Definitional expansion of `IsMaxwellCattaneoSolution`. -/
theorem isMaxwellCattaneoSolution_def (τ D : ℝ) (u : ℝ × ℝ → ℝ) :
    IsMaxwellCattaneoSolution τ D u =
      ((∀ x, ContDiff ℝ 2 (fun s ↦ u (x, s))) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
        ∀ x t, τ * partialTT u x t + partialT u x t = D * partialXX u x t) := by rfl

@[simp, grind =] theorem isMaxwellCattaneoSolution_iff (τ D : ℝ) (u : ℝ × ℝ → ℝ) :
    IsMaxwellCattaneoSolution τ D u ↔
      (∀ x, ContDiff ℝ 2 (fun s ↦ u (x, s))) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
        ∀ x t, τ * partialTT u x t + partialT u x t = D * partialXX u x t := by rfl

/-- Classical global solution predicate for the 1D symmetry-derived heat equation
`u_t = D u_{xx} + (τ D) u_{txx}`, requiring differentiability in time of both `u` and `u_{xx}`
and `C^2` regularity in space. -/
def IsSymmetryHeatSolution (τ D : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ x, Differentiable ℝ (fun s ↦ u (x, s))) ∧
    (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
    (∀ x, Differentiable ℝ (fun s ↦ partialXX u x s)) ∧
    ∀ x t, partialT u x t = D * partialXX u x t + (τ * D) * partialTXX u x t

/-- Definitional expansion of `IsSymmetryHeatSolution`. -/
theorem isSymmetryHeatSolution_def (τ D : ℝ) (u : ℝ × ℝ → ℝ) :
    IsSymmetryHeatSolution τ D u =
      ((∀ x, Differentiable ℝ (fun s ↦ u (x, s))) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
        (∀ x, Differentiable ℝ (fun s ↦ partialXX u x s)) ∧
        ∀ x t, partialT u x t = D * partialXX u x t + (τ * D) * partialTXX u x t) := by rfl

@[simp, grind =] theorem isSymmetryHeatSolution_iff (τ D : ℝ) (u : ℝ × ℝ → ℝ) :
    IsSymmetryHeatSolution τ D u ↔
      (∀ x, Differentiable ℝ (fun s ↦ u (x, s))) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
        (∀ x, Differentiable ℝ (fun s ↦ partialXX u x s)) ∧
        ∀ x t, partialT u x t = D * partialXX u x t + (τ * D) * partialTXX u x t := by rfl

/-- Classical global solution predicate for the 1D linear wave equation `u_{tt} = c^2 u_{xx}`,
requiring `C^2` regularity in both time and space. -/
def IsWaveSolution (c : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ x, ContDiff ℝ 2 (fun s ↦ u (x, s))) ∧
    (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
    ∀ x t, partialTT u x t = c ^ 2 * partialXX u x t

/-- Definitional expansion of `IsWaveSolution`. -/
theorem isWaveSolution_def (c : ℝ) (u : ℝ × ℝ → ℝ) :
    IsWaveSolution c u =
      ((∀ x, ContDiff ℝ 2 (fun s ↦ u (x, s))) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
        ∀ x t, partialTT u x t = c ^ 2 * partialXX u x t) := by rfl

@[simp, grind =] theorem isWaveSolution_iff (c : ℝ) (u : ℝ × ℝ → ℝ) :
    IsWaveSolution c u ↔
      (∀ x, ContDiff ℝ 2 (fun s ↦ u (x, s))) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u (y, t))) ∧
        ∀ x t, partialTT u x t = c ^ 2 * partialXX u x t := by rfl

private lemma hasDerivAt_const_add_exp_mul (A r C t : ℝ) :
    HasDerivAt (fun s ↦ A + Real.exp (r * s) * C) (r * Real.exp (r * t) * C) t := by
  have h1 : HasDerivAt (fun s ↦ r * s) r t := by simpa using (hasDerivAt_id' t).const_mul r
  simpa [mul_comm, mul_left_comm, mul_assoc] using (h1.exp.mul_const C).const_add A

private lemma deriv_const_add_exp_mul (A r C t : ℝ) :
    deriv (fun s ↦ A + Real.exp (r * s) * C) t = r * Real.exp (r * t) * C :=
  (hasDerivAt_const_add_exp_mul A r C t).deriv

private lemma iteratedDeriv_two_const_add_exp_mul (A r C t : ℝ) :
    iteratedDeriv 2 (fun s ↦ A + Real.exp (r * s) * C) t = r ^ 2 * Real.exp (r * t) * C := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun s ↦ A + Real.exp (r * s) * C) =
      fun s ↦ 0 + Real.exp (r * s) * (r * C) := by
    ext s; rw [deriv_const_add_exp_mul]; ring
  rw [hfun, deriv_const_add_exp_mul]; ring

private lemma hasDerivAt_const_add_mul_cos (A B k φ x : ℝ) :
    HasDerivAt (fun y ↦ A + B * Real.cos (k * y + φ)) (-(B * k * Real.sin (k * x + φ))) x := by
  have h1 : HasDerivAt (fun y ↦ k * y + φ) k x := by
    simpa using ((hasDerivAt_id' x).const_mul k).add_const φ
  convert (h1.cos.const_mul B).const_add A using 1; ring

private lemma hasDerivAt_mul_sin (C k φ x : ℝ) :
    HasDerivAt (fun y ↦ C * Real.sin (k * y + φ)) (C * k * Real.cos (k * x + φ)) x := by
  have h1 : HasDerivAt (fun y ↦ k * y + φ) k x := by
    simpa using ((hasDerivAt_id' x).const_mul k).add_const φ
  convert h1.sin.const_mul C using 1; ring

private lemma iteratedDeriv_two_const_add_mul_cos (A B k φ x : ℝ) :
    iteratedDeriv 2 (fun y ↦ A + B * Real.cos (k * y + φ)) x =
      -(B * k ^ 2 * Real.cos (k * x + φ)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun y ↦ A + B * Real.cos (k * y + φ)) =
      fun y ↦ (-B * k) * Real.sin (k * y + φ) := by
    ext y; rw [(hasDerivAt_const_add_mul_cos A B k φ y).deriv]; ring
  rw [hfun, (hasDerivAt_mul_sin (-B * k) k φ x).deriv]; ring

private lemma two_add_exp_mul_cos_pos {r t : ℝ} (hr : r ≤ 0) (ht : 0 ≤ t) (θ : ℝ) :
    0 < 2 + Real.exp (r * t) * Real.cos θ := by
  have hrt : r * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr ht
  have hexp_pos : 0 < Real.exp (r * t) := Real.exp_pos _
  have hexp_le : Real.exp (r * t) ≤ 1 := Real.exp_le_one_iff.mpr hrt
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hmul : -Real.exp (r * t) ≤ Real.exp (r * t) * Real.cos θ := by nlinarith
  linarith

/-- For `0 < D`, the quadratic profile `u(x, t) = 1 + x^2 + 2 D t` is a strictly positive (for
`t ≥ 0`), non-constant classical solution of the standard 1D heat equation with `u_{xx} = 2`,
and satisfies the exact continuum random walk identity whenever `a^2 = 2 D τ`. -/
theorem isStandardHeatSolution_quadratic {D : ℝ} (hD : 0 < D) :
    let u : ℝ × ℝ → ℝ := fun p ↦ 1 + p.1 ^ 2 + 2 * D * p.2
    IsStandardHeatSolution D u ∧
      (∀ x t, 0 ≤ t → 0 < u (x, t)) ∧
      (∀ x t, partialXX u x t = 2) ∧
      ∀ x t a τ, a ^ 2 = 2 * D * τ →
        u (x, t + τ) = (1 / 2 : ℝ) * u (x + a, t) + (1 / 2 : ℝ) * u (x - a, t) := by
  intro u
  have hxx : ∀ x t, partialXX u x t = 2 := by
    intro x t
    rw [partialXX_eq_deriv_deriv]
    have hd1 : deriv (fun y : ℝ ↦ 1 + y ^ 2 + 2 * D * t) = fun y ↦ 2 * y := by
      ext y
      have hz2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (1 * y + y * 1) y := by
        simpa only [sq] using (hasDerivAt_id' y).fun_mul (hasDerivAt_id' y)
      have h : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 + 2 * D * t) (2 * y) y := by
        convert (hz2.const_add 1).add_const (2 * D * t) using 1
        ring
      exact h.deriv
    rw [hd1]
    have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    exact hd2.deriv
  refine ⟨⟨fun x ↦ by fun_prop, fun t ↦ by fun_prop, fun x t ↦ ?_⟩, ?_, hxx, ?_⟩
  · rw [partialT_def, hxx]
    have hdt : HasDerivAt (fun s : ℝ ↦ 1 + x ^ 2 + 2 * D * s) (2 * D) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * D)).const_add (1 + x ^ 2)
    rw [hdt.deriv]
    ring
  · intro x t ht
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  · intro x t a τ hscale
    dsimp [u]
    calc 1 + x ^ 2 + 2 * D * (t + τ)
        = 1 + x ^ 2 + (2 * D * τ) + 2 * D * t := by ring
      _ = 1 + x ^ 2 + a ^ 2 + 2 * D * t := by rw [← hscale]
      _ = (1 / 2 : ℝ) * (1 + (x + a) ^ 2 + 2 * D * t) +
            (1 / 2 : ℝ) * (1 + (x - a) ^ 2 + 2 * D * t) := by ring

/-- For `0 < D`, the damped Fourier profile `u(x, t) = 2 + exp(-D t) cos x` is a strictly positive
(for `t ≥ 0`), non-constant classical solution of the standard 1D heat equation. -/
theorem isStandardHeatSolution_dampedCos {D : ℝ} (hD : 0 < D) :
    let u : ℝ × ℝ → ℝ := fun p ↦ 2 + Real.exp (-D * p.2) * Real.cos p.1
    IsStandardHeatSolution D u ∧
      (∀ x t, 0 ≤ t → 0 < u (x, t)) ∧
      partialXX u 0 0 ≠ 0 := by
  intro u
  have hxx : ∀ x t, partialXX u x t = -Real.exp (-D * t) * Real.cos x := by
    intro x t
    rw [partialXX_def]
    have hfun : (fun y ↦ u (y, t)) = fun y ↦ 2 + Real.exp (-D * t) * Real.cos (1 * y + 0) := by
      ext y; simp [u]
    rw [hfun, iteratedDeriv_two_const_add_mul_cos]
    simp
  refine ⟨⟨fun x ↦ by fun_prop, fun t ↦ by fun_prop, fun x t ↦ ?_⟩, ?_, ?_⟩
  · rw [partialT_def, hxx]
    change deriv (fun s ↦ 2 + Real.exp (-D * s) * Real.cos x) t = _
    rw [deriv_const_add_exp_mul]
    ring
  · intro x t ht
    exact two_add_exp_mul_cos_pos (by linarith) ht x
  · rw [hxx]
    simp

/-- For `0 < τ` and `0 < D`, the damped Fourier profile
`u(x, t) = 2 + exp(-t / (2 τ)) cos(x / (2 √(τ D)))` is a strictly positive (for `t ≥ 0`)
classical solution of the 1D Maxwell-Cattaneo equation with `u_{tt}(0, 0) ≠ 0`. -/
theorem isMaxwellCattaneoSolution_dampedCos {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D) :
    let u : ℝ × ℝ → ℝ := fun p ↦
      2 + Real.exp (-p.2 / (2 * τ)) * Real.cos (p.1 / (2 * Real.sqrt (τ * D)))
    IsMaxwellCattaneoSolution τ D u ∧
      (∀ x t, 0 ≤ t → 0 < u (x, t)) ∧
      partialTT u 0 0 ≠ 0 := by
  intro u
  set r : ℝ := -(1 / (2 * τ))
  set k : ℝ := 1 / (2 * Real.sqrt (τ * D))
  have hut_fun : ∀ x, (fun s ↦ u (x, s)) = fun s ↦ 2 + Real.exp (r * s) * Real.cos (k * x + 0) := by
    intro x; ext s; dsimp [u, r, k]; ring_nf
  have hux_fun : ∀ t, (fun y ↦ u (y, t)) = fun y ↦ 2 + Real.exp (r * t) * Real.cos (k * y + 0) := by
    intro t; ext y; dsimp [u, r, k]; ring_nf
  have hutt : ∀ x t, partialTT u x t = r ^ 2 * Real.exp (r * t) * Real.cos (k * x + 0) := by
    intro x t
    rw [partialTT_def, hut_fun x, iteratedDeriv_two_const_add_exp_mul]
  refine ⟨⟨fun x ↦ by dsimp [u]; fun_prop, fun t ↦ by dsimp [u]; fun_prop, fun x t ↦ ?_⟩,
    ?_, ?_⟩
  · rw [hutt x t, partialT_def, hut_fun x, deriv_const_add_exp_mul,
      partialXX_def, hux_fun t, iteratedDeriv_two_const_add_mul_cos]
    have hsqrt_ne : Real.sqrt (τ * D) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hτ hD)).ne'
    have hτ_ne : τ ≠ 0 := hτ.ne'
    have hk2 : D * k ^ 2 = 1 / (4 * τ) := by
      dsimp [k]
      field_simp [hsqrt_ne, hτ_ne]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hr_rel : τ * r ^ 2 + r = -(1 / (4 * τ)) := by
      dsimp [r]
      field_simp [hτ_ne]
      ring
    calc τ * (r ^ 2 * Real.exp (r * t) * Real.cos (k * x + 0)) +
          r * Real.exp (r * t) * Real.cos (k * x + 0)
        = (τ * r ^ 2 + r) * (Real.exp (r * t) * Real.cos (k * x + 0)) := by ring
      _ = -(1 / (4 * τ)) * (Real.exp (r * t) * Real.cos (k * x + 0)) := by rw [hr_rel]
      _ = -(D * k ^ 2) * (Real.exp (r * t) * Real.cos (k * x + 0)) := by rw [hk2]
      _ = D * -(Real.exp (r * t) * k ^ 2 * Real.cos (k * x + 0)) := by ring
  · intro x t ht
    have hr_nonpos : r ≤ 0 := by
      dsimp [r]
      exact neg_nonpos.mpr (by positivity)
    have hrew : u (x, t) = 2 + Real.exp (r * t) * Real.cos (k * x + 0) :=
      congrFun (hut_fun x) t
    rw [hrew]
    exact two_add_exp_mul_cos_pos hr_nonpos ht (k * x + 0)
  · rw [hutt 0 0]
    simp only [mul_zero, Real.exp_zero, add_zero, Real.cos_zero, mul_one]
    have hr_ne : r ≠ 0 := by
      dsimp [r]
      exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hτ.ne'))
    exact pow_ne_zero 2 hr_ne

/-- For `0 < τ` and `0 < D`, the damped Fourier profile
`u(x, t) = 2 + exp(-(D / (1 + τ D)) t) cos x` is a strictly positive (for `t ≥ 0`) classical
solution of the 1D symmetry-derived heat equation with `u_{txx}(0, 0) ≠ 0`. -/
theorem isSymmetryHeatSolution_dampedCos {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D) :
    let u : ℝ × ℝ → ℝ := fun p ↦ 2 + Real.exp (-(D / (1 + τ * D)) * p.2) * Real.cos p.1
    IsSymmetryHeatSolution τ D u ∧
      (∀ x t, 0 ≤ t → 0 < u (x, t)) ∧
      partialTXX u 0 0 ≠ 0 := by
  intro u
  set r : ℝ := -(D / (1 + τ * D))
  have hden_pos : 0 < 1 + τ * D := by positivity
  have hxx : ∀ x t, partialXX u x t = -(Real.exp (r * t) * Real.cos x) := by
    intro x t
    rw [partialXX_def]
    have hfun : (fun y ↦ u (y, t)) = fun y ↦ 2 + Real.exp (r * t) * Real.cos (1 * y + 0) := by
      ext y; simp [u, r]
    rw [hfun, iteratedDeriv_two_const_add_mul_cos]
    simp
  have hxx_fun : ∀ x, (fun s ↦ partialXX u x s) = fun s ↦ 0 + Real.exp (r * s) * (-Real.cos x) := by
    intro x; ext s; rw [hxx]; ring
  have htxx : ∀ x t, partialTXX u x t = -r * Real.exp (r * t) * Real.cos x := by
    intro x t
    rw [partialTXX_eq_deriv_partialXX, hxx_fun x, deriv_const_add_exp_mul]
    ring
  refine ⟨⟨fun x ↦ by fun_prop, fun t ↦ by fun_prop,
    fun x ↦ by rw [hxx_fun]; fun_prop, fun x t ↦ ?_⟩, ?_, ?_⟩
  · rw [partialT_def, hxx, htxx]
    change deriv (fun s ↦ 2 + Real.exp (r * s) * Real.cos x) t = _
    rw [deriv_const_add_exp_mul]
    have hr_eq : r = -D + τ * D * (-r) := by
      dsimp [r]
      field_simp [hden_pos.ne']
      ring
    calc r * Real.exp (r * t) * Real.cos x
        = (-D + τ * D * (-r)) * Real.exp (r * t) * Real.cos x := by rw [← hr_eq]
      _ = D * -(Real.exp (r * t) * Real.cos x) +
            τ * D * (-r * Real.exp (r * t) * Real.cos x) := by ring
  · intro x t ht
    have hr_nonpos : r ≤ 0 := neg_nonpos.mpr (div_nonneg hD.le hden_pos.le)
    exact two_add_exp_mul_cos_pos hr_nonpos ht x
  · rw [htxx 0 0]
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, mul_one, r, neg_neg]
    exact div_ne_zero hD.ne' hden_pos.ne'

/-- For `0 < c`, the traveling wave `u(x, t) = cos(x - c t)` is a classical solution of the 1D
linear wave equation `u_{tt} = c^2 u_{xx}` with `u_{tt}(0, 0) ≠ 0`. -/
theorem isWaveSolution_travelingCos {c : ℝ} (hc : 0 < c) :
    let u : ℝ × ℝ → ℝ := fun p ↦ Real.cos (p.1 - c * p.2)
    IsWaveSolution c u ∧ partialTT u 0 0 ≠ 0 := by
  intro u
  have hut_fun : ∀ x, (fun s ↦ u (x, s)) = fun s ↦ 0 + 1 * Real.cos ((-c) * s + x) := by
    intro x; ext s; dsimp [u]; ring_nf
  have hux_fun : ∀ t, (fun y ↦ u (y, t)) = fun y ↦ 0 + 1 * Real.cos (1 * y + (-c * t)) := by
    intro t; ext y; dsimp [u]; ring_nf
  have hutt : ∀ x t, partialTT u x t = -(c ^ 2 * Real.cos (x - c * t)) := by
    intro x t
    rw [partialTT_def, hut_fun x, iteratedDeriv_two_const_add_mul_cos]
    congr 1; ring_nf
  refine ⟨⟨fun x ↦ by dsimp [u]; fun_prop, fun t ↦ by dsimp [u]; fun_prop, fun x t ↦ ?_⟩, ?_⟩
  · rw [hutt x t, partialXX_def, hux_fun t, iteratedDeriv_two_const_add_mul_cos]
    ring_nf
  · rw [hutt 0 0]
    simp [hc.ne']

end PDESolutions

/-! ### 3. Space-Time Lattice Sampling -/

section GridSampling

/-- Space-time lattice sampling `u_m^k = u(Δx · m, Δt · k)` of a continuum field `u : ℝ × ℝ → ℝ`
at discrete time step `k : ℕ` and spatial lattice index `m : ℤ`. -/
def gridSample (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (k : ℕ) (m : ℤ) : ℝ :=
  u (Δx * m, Δt * k)

/-- Definitional expansion of `gridSample`. -/
theorem gridSample_def (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (k : ℕ) (m : ℤ) :
    gridSample Δx Δt u k m = u (Δx * m, Δt * k) := by rfl

@[simp, grind =] theorem gridSample_apply (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (k : ℕ) (m : ℤ) :
    gridSample Δx Δt u k m = u (Δx * m, Δt * k) := by rfl

/-- Lattice sample at initial discrete time `k = 0`. -/
theorem gridSample_zero_left (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (m : ℤ) :
    gridSample Δx Δt u 0 m = u (Δx * m, 0) := by simp

/-- Lattice sample shifted forward by one time step `k + 1`. -/
theorem gridSample_succ_time (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (k : ℕ) (m : ℤ) :
    gridSample Δx Δt u (k + 1) m = u (Δx * m, Δt * k + Δt) := by simp [Nat.cast_add, mul_add]

/-- Lattice sample shifted right by one spatial step `m + 1`. -/
theorem gridSample_add_one_space (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (k : ℕ) (m : ℤ) :
    gridSample Δx Δt u k (m + 1) = u (Δx * m + Δx, Δt * k) := by simp [Int.cast_add, mul_add]

/-- Lattice sample shifted left by one spatial step `m - 1`. -/
theorem gridSample_sub_one_space (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (k : ℕ) (m : ℤ) :
    gridSample Δx Δt u k (m - 1) = u (Δx * m - Δx, Δt * k) := by simp [Int.cast_sub, mul_sub]

end GridSampling

/-! ### 4. Discrete Random Walk Operators and Iterative Evolution -/

section DiscreteRandomWalk

/-- One-step modified random walk operator `w ↦ m ↦ p (w(m + 1) + w(m - 1)) + (1 - 2p) w(m)`
on spatial profiles `w : ℤ → ℝ`. -/
def modifiedRandomWalkStep (p : ℝ) (w : ℤ → ℝ) (m : ℤ) : ℝ :=
  p * (w (m + 1) + w (m - 1)) + (1 - 2 * p) * w m

/-- Definitional expansion of `modifiedRandomWalkStep`. -/
theorem modifiedRandomWalkStep_def (p : ℝ) (w : ℤ → ℝ) (m : ℤ) :
    modifiedRandomWalkStep p w m = p * (w (m + 1) + w (m - 1)) + (1 - 2 * p) * w m := by rfl

@[simp, grind =] theorem modifiedRandomWalkStep_apply (p : ℝ) (w : ℤ → ℝ) (m : ℤ) :
    modifiedRandomWalkStep p w m = p * (w (m + 1) + w (m - 1)) + (1 - 2 * p) * w m := by rfl

/-- At jump parameter `p = 0`, `modifiedRandomWalkStep` is the identity operator. -/
theorem modifiedRandomWalkStep_zero (w : ℤ → ℝ) (m : ℤ) :
    modifiedRandomWalkStep 0 w m = w m := by simp

/-- At jump parameter `p = 1 / 2`, `modifiedRandomWalkStep` reduces to the symmetric two-point
average `(1 / 2) w(m + 1) + (1 / 2) w(m - 1)`. -/
theorem modifiedRandomWalkStep_one_half (w : ℤ → ℝ) (m : ℤ) :
    modifiedRandomWalkStep (1 / 2) w m = (1 / 2 : ℝ) * w (m + 1) + (1 / 2 : ℝ) * w (m - 1) := by
  simp; ring

/-- At jump parameter `p = 1 / 3`, `modifiedRandomWalkStep` reduces to the uniform three-point
average `(1 / 3) w(m + 1) + (1 / 3) w(m) + (1 / 3) w(m - 1)`. -/
theorem modifiedRandomWalkStep_one_third (w : ℤ → ℝ) (m : ℤ) :
    modifiedRandomWalkStep (1 / 3) w m =
      (1 / 3 : ℝ) * w (m + 1) + (1 / 3 : ℝ) * w m + (1 / 3 : ℝ) * w (m - 1) := by
  simp; ring

/-- Constant spatial profiles are fixed points of `modifiedRandomWalkStep` for every `p : ℝ`. -/
theorem modifiedRandomWalkStep_const (p c : ℝ) (m : ℤ) :
    modifiedRandomWalkStep p (fun _ ↦ c) m = c := by simp; ring

/-- Predicate stating that `u : ℕ → ℤ → ℝ` satisfies the modified random walk recurrence
`u^{k+1}_m = p (u^k_{m+1} + u^k_{m-1}) + (1 - 2p) u^k_m` for all `k : ℕ` and `m : ℤ`. -/
def IsModifiedRandomWalk (p : ℝ) (u : ℕ → ℤ → ℝ) : Prop :=
  ∀ k m, u (k + 1) m = modifiedRandomWalkStep p (u k) m

/-- Definitional expansion of `IsModifiedRandomWalk`. -/
theorem isModifiedRandomWalk_def (p : ℝ) (u : ℕ → ℤ → ℝ) :
    IsModifiedRandomWalk p u = ∀ k m, u (k + 1) m = modifiedRandomWalkStep p (u k) m := by rfl

@[simp, grind =] theorem isModifiedRandomWalk_iff (p : ℝ) (u : ℕ → ℤ → ℝ) :
    IsModifiedRandomWalk p u ↔ ∀ k m, u (k + 1) m = modifiedRandomWalkStep p (u k) m := by rfl

/-- Predicate stating that `u : ℕ → ℤ → ℝ` satisfies the standard symmetric random walk equation
`u^{k+1}_m = (1 / 2) u^k_{m+1} + (1 / 2) u^k_{m-1}`. -/
def IsStandardRandomWalk (u : ℕ → ℤ → ℝ) : Prop :=
  ∀ k m, u (k + 1) m = (1 / 2 : ℝ) * u k (m + 1) + (1 / 2 : ℝ) * u k (m - 1)

/-- Definitional expansion of `IsStandardRandomWalk`. -/
theorem isStandardRandomWalk_def (u : ℕ → ℤ → ℝ) :
    IsStandardRandomWalk u =
      ∀ k m, u (k + 1) m = (1 / 2 : ℝ) * u k (m + 1) + (1 / 2 : ℝ) * u k (m - 1) := by rfl

@[simp, grind =] theorem isStandardRandomWalk_iff (u : ℕ → ℤ → ℝ) :
    IsStandardRandomWalk u ↔
      ∀ k m, u (k + 1) m = (1 / 2 : ℝ) * u k (m + 1) + (1 / 2 : ℝ) * u k (m - 1) := by rfl

/-- The modified random walk with `p = 1 / 2` is equivalent to the standard symmetric random
walk. -/
theorem isModifiedRandomWalk_one_half_iff (u : ℕ → ℤ → ℝ) :
    IsModifiedRandomWalk (1 / 2) u ↔ IsStandardRandomWalk u := by
  simp only [isModifiedRandomWalk_iff, isStandardRandomWalk_iff, modifiedRandomWalkStep_one_half]

/-- Predicate stating that `u : ℕ → ℤ → ℝ` satisfies the uniform three-point random walk equation
`u^{k+1}_m = (1 / 3) u^k_{m+1} + (1 / 3) u^k_m + (1 / 3) u^k_{m-1}`. -/
def IsUniformThreePointWalk (u : ℕ → ℤ → ℝ) : Prop :=
  ∀ k m, u (k + 1) m = (1 / 3 : ℝ) * u k (m + 1) + (1 / 3 : ℝ) * u k m + (1 / 3 : ℝ) * u k (m - 1)

/-- Definitional expansion of `IsUniformThreePointWalk`. -/
theorem isUniformThreePointWalk_def (u : ℕ → ℤ → ℝ) :
    IsUniformThreePointWalk u =
      ∀ k m,
        u (k + 1) m =
          (1 / 3 : ℝ) * u k (m + 1) + (1 / 3 : ℝ) * u k m + (1 / 3 : ℝ) * u k (m - 1) := by rfl

@[simp, grind =] theorem isUniformThreePointWalk_iff (u : ℕ → ℤ → ℝ) :
    IsUniformThreePointWalk u ↔
      ∀ k m,
        u (k + 1) m =
          (1 / 3 : ℝ) * u k (m + 1) + (1 / 3 : ℝ) * u k m + (1 / 3 : ℝ) * u k (m - 1) := by rfl

/-- The modified random walk with `p = 1 / 3` is equivalent to the uniform three-point random
walk. -/
theorem isModifiedRandomWalk_one_third_iff (u : ℕ → ℤ → ℝ) :
    IsModifiedRandomWalk (1 / 3) u ↔ IsUniformThreePointWalk u := by
  simp only [isModifiedRandomWalk_iff, isUniformThreePointWalk_iff,
    modifiedRandomWalkStep_one_third]

/-- Iterative discrete time evolution of the modified random walk from a single initial lattice
profile `u₀ : ℤ → ℝ` without requiring any initial time-derivative datum. -/
def modifiedRandomWalkEvolution (p : ℝ) (u₀ : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => u₀
  | k + 1 => modifiedRandomWalkStep p (modifiedRandomWalkEvolution p u₀ k)

@[simp, grind =] theorem modifiedRandomWalkEvolution_zero (p : ℝ) (u₀ : ℤ → ℝ) :
    modifiedRandomWalkEvolution p u₀ 0 = u₀ := by rfl

@[simp, grind =] theorem modifiedRandomWalkEvolution_succ (p : ℝ) (u₀ : ℤ → ℝ) (k : ℕ) :
    modifiedRandomWalkEvolution p u₀ (k + 1) =
      modifiedRandomWalkStep p (modifiedRandomWalkEvolution p u₀ k) := by rfl

/-- `modifiedRandomWalkEvolution p u₀` satisfies `IsModifiedRandomWalk p`. -/
theorem isModifiedRandomWalk_modifiedRandomWalkEvolution (p : ℝ) (u₀ : ℤ → ℝ) :
    IsModifiedRandomWalk p (modifiedRandomWalkEvolution p u₀) := by intro _ _; rfl

/-- Any solution of `IsModifiedRandomWalk p u` with initial profile `u 0 = u₀` coincides at all
discrete times with `modifiedRandomWalkEvolution p u₀`. -/
theorem eq_modifiedRandomWalkEvolution_of_isModifiedRandomWalk {p : ℝ} {u : ℕ → ℤ → ℝ}
    {u₀ : ℤ → ℝ} (hu0 : u 0 = u₀) (hu : IsModifiedRandomWalk p u) :
    u = modifiedRandomWalkEvolution p u₀ := by
  funext k
  induction k with
  | zero => exact hu0
  | succ k ih =>
    funext m
    rw [modifiedRandomWalkEvolution_succ, ← ih, hu k m]

/-- Existence and uniqueness of the discrete modified random walk evolution determined solely by
the initial spatial profile `u₀ : ℤ → ℝ`. -/
theorem existsUnique_isModifiedRandomWalk (p : ℝ) (u₀ : ℤ → ℝ) :
    ∃! u : ℕ → ℤ → ℝ, u 0 = u₀ ∧ IsModifiedRandomWalk p u := by
  refine ⟨modifiedRandomWalkEvolution p u₀,
    ⟨by rfl, isModifiedRandomWalk_modifiedRandomWalkEvolution p u₀⟩, ?_⟩
  rintro u ⟨hu0, hu⟩
  exact eq_modifiedRandomWalkEvolution_of_isModifiedRandomWalk hu0 hu

end DiscreteRandomWalk

end Papers.arxiv_2503_21299
