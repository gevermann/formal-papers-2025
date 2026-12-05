/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Three-Component Linear Grad System: Equations, Operators, and Spectrum Definitions

This module defines the core mathematical objects of the one-dimensional three-component linear
Grad system studied in Kogelbauer--Karlin (`arXiv:2508.17370`, Sections 2--3):

1. **Physical-space PDEs**: `IsGradPDESolution`, `IsComplexGradPDESolution`,
   `IsEulerPDESolution`, and `IsComplexEulerPDESolution` on `\mathbb{R} \times \mathbb{R}`,
   defined directly via classical derivatives (`HasDerivAt`).
2. **Frequency-space operators and ODEs**: the `3 × 3` wave-number matrix `gradMatrix` (`L_k`),
   its non-normality for `k ≠ 0` (`gradMatrix_non_normal`), Hermitian reflection symmetry
   `gradMatrix_map_conj`, frequency-space ODE `IsGradFreqODESolution`, and the `2 × 2` Euler and
   Navier--Stokes reduction matrices `eulerMatrix` and `navierStokesMatrix`.
3. **Characteristic polynomial and explicit Cardano eigenvalues**: `gradCharPoly`, `gradCharFun`,
   the identity `charpoly_gradMatrix`, the depressed cubic reduction `gradDepressedP` /
   `gradDepressedQ` / `gradDiscPoly`, the explicit Cardano diffusion eigenvalue `lambdaDiff`
   matching the closed-form cubic root, and the acoustic conjugate pair `lambdaAc`, `lambdaAcConj`.

## Main declarations

* `Papers.arxiv_2508_17370.IsGradPDESolution`,
  `Papers.arxiv_2508_17370.IsComplexGradPDESolution`,
  `Papers.arxiv_2508_17370.isGradPDESolution_iff_ofReal`,
  `Papers.arxiv_2508_17370.IsEulerPDESolution`,
  `Papers.arxiv_2508_17370.IsComplexEulerPDESolution`
* `Papers.arxiv_2508_17370.gradMatrix`, `Papers.arxiv_2508_17370.gradMatrix_map_conj`,
  `Papers.arxiv_2508_17370.gradMatrix_non_normal`,
  `Papers.arxiv_2508_17370.IsGradFreqODESolution`
* `Papers.arxiv_2508_17370.eulerMatrix`, `Papers.arxiv_2508_17370.navierStokesMatrix`,
  `Papers.arxiv_2508_17370.IsEulerFreqODESolution`,
  `Papers.arxiv_2508_17370.IsNavierStokesFreqODESolution`
* `Papers.arxiv_2508_17370.gradCharPoly`, `Papers.arxiv_2508_17370.gradCharFun`,
  `Papers.arxiv_2508_17370.charpoly_gradMatrix`,
  `Papers.arxiv_2508_17370.det_gradMatrix_sub_smul_one`
* `Papers.arxiv_2508_17370.gradDepressedP`, `Papers.arxiv_2508_17370.gradDepressedQ`,
  `Papers.arxiv_2508_17370.gradDiscPoly`, `Papers.arxiv_2508_17370.lambdaDiff`,
  `Papers.arxiv_2508_17370.lambdaDiff_eq_cardanoRoot`, `Papers.arxiv_2508_17370.gradQuadB`,
  `Papers.arxiv_2508_17370.gradQuadC`, `Papers.arxiv_2508_17370.gradQuadDiscPos`,
  `Papers.arxiv_2508_17370.lambdaAc`, `Papers.arxiv_2508_17370.lambdaAcConj`

## Source correspondence

* `main.tex` (`arXiv:2508.17370`, staged 2025-10-21):
  - `\eqref{eqGrad}` (lines 73--79): `IsGradPDESolution`, `IsComplexGradPDESolution`
  - `\eqref{eqGradk}`, `\eqref{Lk}` (lines 86--104): `IsGradFreqODESolution`, `gradMatrix`
  - `\eqref{charAk}` (lines 106--108): `gradCharPoly`, `gradCharFun`, `charpoly_gradMatrix`
  - Section 2, line 122: `gradMatrix_non_normal`
  - `\eqref{lambda3explicit}` (lines 234--239): `lambdaDiff`, `lambdaDiff_eq_cardanoRoot`,
    `lambdaAc`, `lambdaAcConj`
  - Euler & Navier--Stokes analogues (lines 257--276): `eulerMatrix`, `navierStokesMatrix`

## Formalization Notes

* Line 272 omits the factor `k ^ 2` in the `(2, 2)` entry of the Navier--Stokes matrix;
  `navierStokesMatrix` uses the exact order-`\varepsilon` entry `-(4 / 3) * \varepsilon * k ^ 2`.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial

namespace Papers.arxiv_2508_17370

/-! ### 1. Physical-Space Grad and Euler PDEs -/

section PhysicalPDE

/-- Classical physical-space solution predicate for the real-valued 1D three-component linear
Grad system (`∂_t p = -(5/3) ∂_x u`, `∂_t u = -∂_x p - ∂_x σ`,
`∂_t σ = -(4/3) ∂_x u - ε⁻¹ σ`) with Knudsen number `ε`. -/
def IsGradPDESolution (ε : ℝ) (p u σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, ∃ px ux σx : ℝ,
    HasDerivAt (fun y ↦ p t y) px x ∧
    HasDerivAt (fun y ↦ u t y) ux x ∧
    HasDerivAt (fun y ↦ σ t y) σx x ∧
    HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℝ) * ux) t ∧
    HasDerivAt (fun s ↦ u s x) (-px - σx) t ∧
    HasDerivAt (fun s ↦ σ s x) (-(4 / 3 : ℝ) * ux - ε⁻¹ * σ t x) t

/-- Definitional expansion of `IsGradPDESolution`. -/
theorem isGradPDESolution_def (ε : ℝ) (p u σ : ℝ → ℝ → ℝ) :
    IsGradPDESolution ε p u σ =
      (∀ t x : ℝ, ∃ px ux σx : ℝ,
        HasDerivAt (fun y ↦ p t y) px x ∧
        HasDerivAt (fun y ↦ u t y) ux x ∧
        HasDerivAt (fun y ↦ σ t y) σx x ∧
        HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℝ) * ux) t ∧
        HasDerivAt (fun s ↦ u s x) (-px - σx) t ∧
        HasDerivAt (fun s ↦ σ s x) (-(4 / 3 : ℝ) * ux - ε⁻¹ * σ t x) t) := rfl

/-- Complex-valued classical solution predicate for the 1D three-component linear Grad system. -/
def IsComplexGradPDESolution (ε : ℝ) (p u σ : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x : ℝ, ∃ px ux σx : ℂ,
    HasDerivAt (fun y ↦ p t y) px x ∧
    HasDerivAt (fun y ↦ u t y) ux x ∧
    HasDerivAt (fun y ↦ σ t y) σx x ∧
    HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℂ) * ux) t ∧
    HasDerivAt (fun s ↦ u s x) (-px - σx) t ∧
    HasDerivAt (fun s ↦ σ s x) (-(4 / 3 : ℂ) * ux - (ε⁻¹ : ℂ) * σ t x) t

/-- Definitional expansion of `IsComplexGradPDESolution`. -/
theorem isComplexGradPDESolution_def (ε : ℝ) (p u σ : ℝ → ℝ → ℂ) :
    IsComplexGradPDESolution ε p u σ =
      (∀ t x : ℝ, ∃ px ux σx : ℂ,
        HasDerivAt (fun y ↦ p t y) px x ∧
        HasDerivAt (fun y ↦ u t y) ux x ∧
        HasDerivAt (fun y ↦ σ t y) σx x ∧
        HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℂ) * ux) t ∧
        HasDerivAt (fun s ↦ u s x) (-px - σx) t ∧
        HasDerivAt (fun s ↦ σ s x) (-(4 / 3 : ℂ) * ux - (ε⁻¹ : ℂ) * σ t x) t) := rfl

private lemma hasDerivAt_ofReal_iff {f : ℝ → ℝ} {f' x : ℝ} :
    HasDerivAt (fun y ↦ (f y : ℂ)) (f' : ℂ) x ↔ HasDerivAt f f' x := by
  constructor
  · intro h
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
    simpa [Function.comp_def, Complex.reCLM_apply] using hre
  · intro h
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using hc

/-- A real triple `(p, u, σ)` solves the Grad PDE if and only if its complexification does. -/
theorem isGradPDESolution_iff_ofReal (ε : ℝ) (p u σ : ℝ → ℝ → ℝ) :
    IsGradPDESolution ε p u σ ↔
      IsComplexGradPDESolution ε
        (fun t x ↦ (p t x : ℂ)) (fun t x ↦ (u t x : ℂ)) (fun t x ↦ (σ t x : ℂ)) := by
  constructor
  · intro h t x
    obtain ⟨px, ux, σx, hpx, hux, hσx, hpt, hut, hσt⟩ := h t x
    refine ⟨px, ux, σx, hasDerivAt_ofReal_iff.mpr hpx, hasDerivAt_ofReal_iff.mpr hux,
      hasDerivAt_ofReal_iff.mpr hσx, ?_, ?_, ?_⟩
    · have h1 := hasDerivAt_ofReal_iff.mpr hpt
      push_cast at h1; exact h1
    · have h1 := hasDerivAt_ofReal_iff.mpr hut
      push_cast at h1; exact h1
    · have h1 := hasDerivAt_ofReal_iff.mpr hσt
      push_cast at h1; exact h1
  · intro h t x
    obtain ⟨px, ux, σx, hpx, hux, hσx, hpt, hut, hσt⟩ := h t x
    have hpx_re : HasDerivAt (fun y ↦ p t y) px.re x := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hpx
      simpa [Function.comp_def] using this
    have hux_re : HasDerivAt (fun y ↦ u t y) ux.re x := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hux
      simpa [Function.comp_def] using this
    have hσx_re : HasDerivAt (fun y ↦ σ t y) σx.re x := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hσx
      simpa [Function.comp_def] using this
    have hpt_re : HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℝ) * ux.re) t := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hpt
      simpa [Function.comp_def] using this
    have hut_re : HasDerivAt (fun s ↦ u s x) (-px.re - σx.re) t := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hut
      simpa [Function.comp_def] using this
    have hσt_re : HasDerivAt (fun s ↦ σ s x) (-(4 / 3 : ℝ) * ux.re - ε⁻¹ * σ t x) t := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hσt
      simpa [Function.comp_def] using this
    exact ⟨px.re, ux.re, σx.re, hpx_re, hux_re, hσx_re, hpt_re, hut_re, hσt_re⟩

/-- Classical physical-space solution predicate for the real-valued 1D acoustic Euler analogue
(`∂_t p = -(5/3) ∂_x u`, `∂_t u = -∂_x p`). -/
def IsEulerPDESolution (p u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, ∃ px ux : ℝ,
    HasDerivAt (fun y ↦ p t y) px x ∧
    HasDerivAt (fun y ↦ u t y) ux x ∧
    HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℝ) * ux) t ∧
    HasDerivAt (fun s ↦ u s x) (-px) t

/-- Definitional expansion of `IsEulerPDESolution`. -/
theorem isEulerPDESolution_def (p u : ℝ → ℝ → ℝ) :
    IsEulerPDESolution p u =
      (∀ t x : ℝ, ∃ px ux : ℝ,
        HasDerivAt (fun y ↦ p t y) px x ∧
        HasDerivAt (fun y ↦ u t y) ux x ∧
        HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℝ) * ux) t ∧
        HasDerivAt (fun s ↦ u s x) (-px) t) := rfl

/-- Complex-valued classical solution predicate for the 1D acoustic Euler analogue. -/
def IsComplexEulerPDESolution (p u : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x : ℝ, ∃ px ux : ℂ,
    HasDerivAt (fun y ↦ p t y) px x ∧
    HasDerivAt (fun y ↦ u t y) ux x ∧
    HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℂ) * ux) t ∧
    HasDerivAt (fun s ↦ u s x) (-px) t

/-- Definitional expansion of `IsComplexEulerPDESolution`. -/
theorem isComplexEulerPDESolution_def (p u : ℝ → ℝ → ℂ) :
    IsComplexEulerPDESolution p u =
      (∀ t x : ℝ, ∃ px ux : ℂ,
        HasDerivAt (fun y ↦ p t y) px x ∧
        HasDerivAt (fun y ↦ u t y) ux x ∧
        HasDerivAt (fun s ↦ p s x) (-(5 / 3 : ℂ) * ux) t ∧
        HasDerivAt (fun s ↦ u s x) (-px) t) := rfl

end PhysicalPDE

/-! ### 2. Frequency-Space Matrices and ODEs -/

section FrequencyMatrices

/-- The `3 × 3` wave-number matrix `L_k` of the Fourier-transformed linear Grad system at Knudsen
number `ε` and wave number `k`. -/
def gradMatrix (ε k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
    | 1, 0 => -(Complex.I * (k : ℂ))
    | 1, 2 => -(Complex.I * (k : ℂ))
    | 2, 1 => -((4 / 3 : ℂ) * Complex.I * (k : ℂ))
    | 2, 2 => -((ε⁻¹ : ℝ) : ℂ)
    | _, _ => 0

/-- Definitional formula for `gradMatrix`. -/
theorem gradMatrix_def (ε k : ℝ) :
    gradMatrix ε k = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ))
      | 1, 2 => -(Complex.I * (k : ℂ))
      | 2, 1 => -((4 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 2, 2 => -((ε⁻¹ : ℝ) : ℂ)
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `gradMatrix`. -/
@[simp, grind =]
theorem gradMatrix_apply (ε k : ℝ) (i j : Fin 3) :
    gradMatrix ε k i j =
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ))
      | 1, 2 => -(Complex.I * (k : ℂ))
      | 2, 1 => -((4 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 2, 2 => -((ε⁻¹ : ℝ) : ℂ)
      | _, _ => 0 := rfl

/-- Entrywise complex conjugation of `gradMatrix ε k` negates the wave number `k`. -/
theorem gradMatrix_map_conj (ε k : ℝ) :
    (gradMatrix ε k).map (starRingEnd ℂ) = gradMatrix ε (-k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gradMatrix_apply, map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I]

/-- For every nonzero wave number `k ≠ 0` and any `ε : ℝ`, `gradMatrix ε k` is non-normal. -/
theorem gradMatrix_non_normal {ε k : ℝ} (hk : k ≠ 0) :
    gradMatrix ε k * (gradMatrix ε k)ᴴ ≠ (gradMatrix ε k)ᴴ * gradMatrix ε k := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) heq
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    gradMatrix_apply, Complex.star_def, zero_mul, mul_zero, add_zero, zero_add] at h00
  simp only [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal] at h00
  have hL : -(5 / 3 * Complex.I * (k : ℂ)) * -(5 / 3 * -Complex.I * (k : ℂ)) =
      (((25 / 9 : ℝ) * k ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -(25 / 9 : ℂ) * (k : ℂ) ^ 2 * Complex.I_sq
  have hR : -(-Complex.I * (k : ℂ)) * -(Complex.I * (k : ℂ)) = ((k ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -(k : ℂ) ^ 2 * Complex.I_sq
  rw [hL, hR] at h00
  have hre : (25 / 9 : ℝ) * k ^ 2 = k ^ 2 := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re h00
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have : (25 / 9 : ℝ) = 1 := mul_right_cancel₀ hk2 (by linarith)
  norm_num at this

/-- Solution predicate for the frequency-space linear Grad ODE `y'(t) = L_k y(t)`. -/
def IsGradFreqODESolution (ε k : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt y ((gradMatrix ε k) *ᵥ y t) t

/-- Definitional expansion of `IsGradFreqODESolution`. -/
theorem isGradFreqODESolution_def (ε k : ℝ) (y : ℝ → Fin 3 → ℂ) :
    IsGradFreqODESolution ε k y =
      (∀ t : ℝ, HasDerivAt y ((gradMatrix ε k) *ᵥ y t) t) := rfl

/-- The `2 × 2` Euler frequency-space matrix `[[0, -(5/3)ik], [-ik, 0]]`. -/
def eulerMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
    | 1, 0 => -(Complex.I * (k : ℂ))
    | _, _ => 0

/-- Definitional formula for `eulerMatrix`. -/
theorem eulerMatrix_def (k : ℝ) :
    eulerMatrix k = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ))
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `eulerMatrix`. -/
@[simp, grind =]
theorem eulerMatrix_apply (k : ℝ) (i j : Fin 2) :
    eulerMatrix k i j =
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ))
      | _, _ => 0 := rfl

/-- The `2 × 2` Navier--Stokes frequency-space matrix `[[0, -(5/3)ik], [-ik, -(4/3)ε k^2]]`. -/
def navierStokesMatrix (ε k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
    | 1, 0 => -(Complex.I * (k : ℂ))
    | 1, 1 => -((4 / 3 : ℂ) * (ε : ℂ) * (k : ℂ) ^ 2)
    | _, _ => 0

/-- Definitional formula for `navierStokesMatrix`. -/
theorem navierStokesMatrix_def (ε k : ℝ) :
    navierStokesMatrix ε k = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ))
      | 1, 1 => -((4 / 3 : ℂ) * (ε : ℂ) * (k : ℂ) ^ 2)
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `navierStokesMatrix`. -/
@[simp, grind =]
theorem navierStokesMatrix_apply (ε k : ℝ) (i j : Fin 2) :
    navierStokesMatrix ε k i j =
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ))
      | 1, 1 => -((4 / 3 : ℂ) * (ε : ℂ) * (k : ℂ) ^ 2)
      | _, _ => 0 := rfl

/-- Solution predicate for the frequency-space Euler ODE `y'(t) = E_k y(t)`. -/
def IsEulerFreqODESolution (k : ℝ) (y : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt y ((eulerMatrix k) *ᵥ y t) t

/-- Definitional expansion of `IsEulerFreqODESolution`. -/
theorem isEulerFreqODESolution_def (k : ℝ) (y : ℝ → Fin 2 → ℂ) :
    IsEulerFreqODESolution k y =
      (∀ t : ℝ, HasDerivAt y ((eulerMatrix k) *ᵥ y t) t) := rfl

/-- Solution predicate for the frequency-space Navier--Stokes ODE `y'(t) = NS_{ε,k} y(t)`. -/
def IsNavierStokesFreqODESolution (ε k : ℝ) (y : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt y ((navierStokesMatrix ε k) *ᵥ y t) t

/-- Definitional expansion of `IsNavierStokesFreqODESolution`. -/
theorem isNavierStokesFreqODESolution_def (ε k : ℝ) (y : ℝ → Fin 2 → ℂ) :
    IsNavierStokesFreqODESolution ε k y =
      (∀ t : ℝ, HasDerivAt y ((navierStokesMatrix ε k) *ᵥ y t) t) := rfl

end FrequencyMatrices

/-! ### 3. Characteristic Polynomial and Depressed Cubic Reduction -/

section CharacteristicPolynomial

/-- The monic real characteristic polynomial `λ^3 + ε⁻¹ λ^2 + 3k^2 λ + (5/3) k^2 ε⁻¹` of
`gradMatrix ε k`. -/
def gradCharPoly (ε k : ℝ) : ℝ[X] :=
  X ^ 3 + C ε⁻¹ * X ^ 2 + C (3 * k ^ 2) * X + C (5 / 3 * k ^ 2 * ε⁻¹)

/-- Definitional formula for `gradCharPoly`. -/
theorem gradCharPoly_def (ε k : ℝ) :
    gradCharPoly ε k =
      X ^ 3 + C ε⁻¹ * X ^ 2 + C (3 * k ^ 2) * X + C (5 / 3 * k ^ 2 * ε⁻¹) := rfl

/-- Evaluation of `gradCharPoly ε k` at `x : ℝ`. -/
@[simp, grind =]
theorem eval_gradCharPoly (ε k x : ℝ) :
    (gradCharPoly ε k).eval x = x ^ 3 + ε⁻¹ * x ^ 2 + 3 * k ^ 2 * x + 5 / 3 * k ^ 2 * ε⁻¹ := by
  rw [gradCharPoly_def]
  simp [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Negated characteristic function `P_k(λ) = -λ^3 - ε⁻¹ λ^2 - 3k^2 λ - (5/3) k^2 ε⁻¹`. -/
def gradCharFun (ε k : ℝ) (lam : ℂ) : ℂ :=
  -lam ^ 3 - (ε⁻¹ : ℂ) * lam ^ 2 - 3 * (k : ℂ) ^ 2 * lam -
    (5 / 3 : ℂ) * (k : ℂ) ^ 2 * (ε⁻¹ : ℂ)

/-- Definitional formula for `gradCharFun`. -/
theorem gradCharFun_def (ε k : ℝ) (lam : ℂ) :
    gradCharFun ε k lam =
      -lam ^ 3 - (ε⁻¹ : ℂ) * lam ^ 2 - 3 * (k : ℂ) ^ 2 * lam -
        (5 / 3 : ℂ) * (k : ℂ) ^ 2 * (ε⁻¹ : ℂ) := rfl

/-- The characteristic polynomial of `gradMatrix ε k` equals `gradCharPoly ε k` mapped to `ℂ[X]`. -/
theorem charpoly_gradMatrix (ε k : ℝ) :
    (gradMatrix ε k).charpoly = (gradCharPoly ε k).map (algebraMap ℝ ℂ) := by
  have htr : (gradMatrix ε k).trace = -((ε⁻¹ : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_three]; simp [gradMatrix_apply]
  have hm2 : (gradMatrix ε k).principalMinorSum 2 = (3 : ℂ) * (k : ℂ) ^ 2 := by
    rw [Matrix.principalMinorSum_two_fin_three]
    simp only [gradMatrix_apply, zero_mul, mul_zero, sub_zero, zero_sub]
    linear_combination -(3 : ℂ) * (k : ℂ) ^ 2 * Complex.I_sq
  have hd : (gradMatrix ε k).det = -((5 / 3 : ℂ) * (k : ℂ) ^ 2 * ((ε⁻¹ : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_three]
    simp only [gradMatrix_apply, zero_mul, mul_zero, sub_zero, add_zero]
    linear_combination ((5 / 3 : ℂ) * (k : ℂ) ^ 2 * ((ε⁻¹ : ℝ) : ℂ)) * Complex.I_sq
  rw [Matrix.charpoly_fin_three, htr, hm2, hd, gradCharPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Complex.coe_algebraMap, map_neg]
  push_cast
  ring

/-- `gradCharFun ε k lam` equals `-aeval lam (gradCharPoly ε k)`. -/
theorem gradCharFun_eq_neg_aeval (ε k : ℝ) (lam : ℂ) :
    gradCharFun ε k lam = -aeval lam (gradCharPoly ε k) := by
  rw [gradCharFun_def, gradCharPoly_def]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
  push_cast
  ring

/-- `gradCharFun ε k lam` equals `det (L_k - lam • 1)`. -/
theorem det_gradMatrix_sub_smul_one (ε k : ℝ) (lam : ℂ) :
    (gradMatrix ε k - lam • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = gradCharFun ε k lam := by
  have hneg : gradMatrix ε k - lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      -(lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - gradMatrix ε k) := by
    abel
  rw [hneg, Matrix.det_neg, Fintype.card_fin]
  have hchar : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - gradMatrix ε k).det =
      (gradMatrix ε k).charpoly.eval lam := by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal]
  rw [hchar, charpoly_gradMatrix, Polynomial.eval_map_algebraMap, gradCharFun_eq_neg_aeval]
  ring

end CharacteristicPolynomial

/-! ### 4. Cardano Diffusion Eigenvalue and Acoustic Conjugate Pair -/

section CardanoEigenvalues

/-- Depressed cubic linear coefficient `p = 3 (ε k)^2 - 1/3` for the scaled variable
`z = ε λ + 1/3`. -/
def gradDepressedP (ε k : ℝ) : ℝ :=
  3 * (ε * k) ^ 2 - 1 / 3

/-- Definitional formula for `gradDepressedP`. -/
theorem gradDepressedP_def (ε k : ℝ) : gradDepressedP ε k = 3 * (ε * k) ^ 2 - 1 / 3 := rfl

/-- Depressed cubic constant term `q = (2/3) (ε k)^2 + 2/27`. -/
def gradDepressedQ (ε k : ℝ) : ℝ :=
  2 / 3 * (ε * k) ^ 2 + 2 / 27

/-- Definitional formula for `gradDepressedQ`. -/
theorem gradDepressedQ_def (ε k : ℝ) : gradDepressedQ ε k = 2 / 3 * (ε * k) ^ 2 + 2 / 27 := rfl

/-- Radical polynomial `5 k^2 - 18 k^4 ε^2 + 81 k^6 ε^4` appearing under the inner square root
of Cardano's formula for `λ_3`. -/
def gradDiscPoly (ε k : ℝ) : ℝ :=
  5 * k ^ 2 - 18 * k ^ 4 * ε ^ 2 + 81 * k ^ 6 * ε ^ 4

/-- Definitional formula for `gradDiscPoly`. -/
theorem gradDiscPoly_def (ε k : ℝ) :
    gradDiscPoly ε k = 5 * k ^ 2 - 18 * k ^ 4 * ε ^ 2 + 81 * k ^ 6 * ε ^ 4 := rfl

/-- Factorization `5 k^2 - 18 k^4 ε^2 + 81 k^6 ε^4 = k^2 ((9 k^2 ε^2 - 1)^2 + 4)`. -/
theorem gradDiscPoly_eq (ε k : ℝ) :
    gradDiscPoly ε k = k ^ 2 * ((9 * k ^ 2 * ε ^ 2 - 1) ^ 2 + 4) := by
  rw [gradDiscPoly_def]; ring

/-- `gradDiscPoly ε k` is always nonnegative. -/
theorem gradDiscPoly_nonneg (ε k : ℝ) : 0 ≤ gradDiscPoly ε k := by
  rw [gradDiscPoly_eq]; positivity

/-- `gradDiscPoly ε k` is strictly positive whenever `k ≠ 0`. -/
theorem gradDiscPoly_pos {ε k : ℝ} (hk : k ≠ 0) : 0 < gradDiscPoly ε k := by
  rw [gradDiscPoly_eq]
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  positivity

/-- Scaling identity relating `Real.depressedCubic` at `ε * lam + 1 / 3` to `gradCharPoly`. -/
theorem gradDepressedCubic_eq_scaled {ε : ℝ} (hε : ε ≠ 0) (k lam : ℝ) :
    Real.depressedCubic (gradDepressedP ε k) (gradDepressedQ ε k) (ε * lam + 1 / 3) =
      ε ^ 3 * (gradCharPoly ε k).eval lam := by
  rw [Real.depressedCubic_def, gradDepressedP_def, gradDepressedQ_def, eval_gradCharPoly]
  field_simp [hε]
  ring

/-- Cardano radicand identity: `R = ε^2 * gradDiscPoly ε k / 81`. -/
theorem gradDepressedCubicRadicand_eq (ε k : ℝ) :
    Real.depressedCubicRadicand (gradDepressedP ε k) (gradDepressedQ ε k) =
      ε ^ 2 * gradDiscPoly ε k / 81 := by
  rw [Real.depressedCubicRadicand_def, gradDepressedP_def, gradDepressedQ_def, gradDiscPoly_def]
  ring

/-- For `ε > 0` and `k ≠ 0`, the depressed cubic discriminant is strictly negative, so the
characteristic cubic has a unique real root and a conjugate pair of non-real roots. -/
theorem gradDepressedCubicDiscriminant_neg {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    Real.depressedCubicDiscriminant (gradDepressedP ε k) (gradDepressedQ ε k) < 0 := by
  have hpos : 0 < Real.depressedCubicRadicand (gradDepressedP ε k) (gradDepressedQ ε k) := by
    rw [gradDepressedCubicRadicand_eq]
    have hdisc := gradDiscPoly_pos (ε := ε) hk
    positivity
  rw [Real.depressedCubicRadicand_eq_neg_discriminant_div] at hpos
  linarith

/-- Explicit Cardano formula for the real diffusion eigenvalue `λ_3(ε, k)`, using
`Real.signedCbrt` for the real cube root across negative arguments. -/
def lambdaDiff (ε k : ℝ) : ℝ :=
  (3 * ε)⁻¹ *
    (Real.signedCbrt (-1 - 9 * k ^ 2 * ε ^ 2 + 3 * ε * Real.sqrt (gradDiscPoly ε k)) +
      Real.signedCbrt (-1 - 9 * k ^ 2 * ε ^ 2 - 3 * ε * Real.sqrt (gradDiscPoly ε k)) - 1)

/-- Definitional formula for `lambdaDiff`. -/
theorem lambdaDiff_def (ε k : ℝ) :
    lambdaDiff ε k =
      (3 * ε)⁻¹ *
        (Real.signedCbrt (-1 - 9 * k ^ 2 * ε ^ 2 + 3 * ε * Real.sqrt (gradDiscPoly ε k)) +
          Real.signedCbrt (-1 - 9 * k ^ 2 * ε ^ 2 - 3 * ε * Real.sqrt (gradDiscPoly ε k)) -
          1) := rfl

/-- `lambdaDiff ε k` is even in `k`. -/
theorem lambdaDiff_neg_k (ε k : ℝ) : lambdaDiff ε (-k) = lambdaDiff ε k := by
  have hdisc : gradDiscPoly ε (-k) = gradDiscPoly ε k := by
    rw [gradDiscPoly_def, gradDiscPoly_def]; ring
  rw [lambdaDiff_def, lambdaDiff_def, hdisc, neg_sq]

/-- For `0 < ε`, `lambdaDiff ε k` equals
`ε⁻¹ * (Real.cardanoRoot (gradDepressedP ε k) (gradDepressedQ ε k) - 1 / 3)`. -/
theorem lambdaDiff_eq_cardanoRoot {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    lambdaDiff ε k =
      ε⁻¹ * (Real.cardanoRoot (gradDepressedP ε k) (gradDepressedQ ε k) - 1 / 3) := by
  rw [lambdaDiff_def, Real.cardanoRoot_def, gradDepressedCubicRadicand_eq, gradDepressedQ_def]
  have hsqrt : Real.sqrt (ε ^ 2 * gradDiscPoly ε k / 81) =
      ε * Real.sqrt (gradDiscPoly ε k) / 9 := by
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg ε) (gradDiscPoly_nonneg ε k)),
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le,
      show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have h1 : -(2 / 3 * (ε * k) ^ 2 + 2 / 27) / 2 + ε * Real.sqrt (gradDiscPoly ε k) / 9 =
      (1 / 27 : ℝ) * (-1 - 9 * k ^ 2 * ε ^ 2 + 3 * ε * Real.sqrt (gradDiscPoly ε k)) := by
    ring
  have h2 : -(2 / 3 * (ε * k) ^ 2 + 2 / 27) / 2 - ε * Real.sqrt (gradDiscPoly ε k) / 9 =
      (1 / 27 : ℝ) * (-1 - 9 * k ^ 2 * ε ^ 2 - 3 * ε * Real.sqrt (gradDiscPoly ε k)) := by
    ring
  have h27 : Real.signedCbrt (1 / 27 : ℝ) = 1 / 3 := by
    rw [show (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ 3 by norm_num, Real.signedCbrt_cube]
  rw [h1, h2, Real.signedCbrt_mul, Real.signedCbrt_mul, h27]
  field_simp [hε.ne']

/-- Linear coefficient `b = ε⁻¹ + λ_3` of the acoustic quadratic factor
`λ^2 + b λ + c`. -/
def gradQuadB (ε k : ℝ) : ℝ :=
  ε⁻¹ + lambdaDiff ε k

/-- Definitional formula for `gradQuadB`. -/
theorem gradQuadB_def (ε k : ℝ) : gradQuadB ε k = ε⁻¹ + lambdaDiff ε k := rfl

/-- Constant coefficient `c = 3 k^2 + λ_3 (ε⁻¹ + λ_3)` of the acoustic quadratic factor. -/
def gradQuadC (ε k : ℝ) : ℝ :=
  3 * k ^ 2 + lambdaDiff ε k * (ε⁻¹ + lambdaDiff ε k)

/-- Definitional formula for `gradQuadC`. -/
theorem gradQuadC_def (ε k : ℝ) :
    gradQuadC ε k = 3 * k ^ 2 + lambdaDiff ε k * (ε⁻¹ + lambdaDiff ε k) := rfl

/-- Negated discriminant `4 c - b^2` of the acoustic quadratic factor. -/
def gradQuadDiscPos (ε k : ℝ) : ℝ :=
  4 * gradQuadC ε k - gradQuadB ε k ^ 2

/-- Definitional formula for `gradQuadDiscPos`. -/
theorem gradQuadDiscPos_def (ε k : ℝ) :
    gradQuadDiscPos ε k = 4 * gradQuadC ε k - gradQuadB ε k ^ 2 := rfl

/-- `gradQuadB` is even in `k`. -/
theorem gradQuadB_neg_k (ε k : ℝ) : gradQuadB ε (-k) = gradQuadB ε k := by
  rw [gradQuadB_def, gradQuadB_def, lambdaDiff_neg_k]

/-- `gradQuadC` is even in `k`. -/
theorem gradQuadC_neg_k (ε k : ℝ) : gradQuadC ε (-k) = gradQuadC ε k := by
  rw [gradQuadC_def, gradQuadC_def, neg_sq, lambdaDiff_neg_k]

/-- `gradQuadDiscPos` is even in `k`. -/
theorem gradQuadDiscPos_neg_k (ε k : ℝ) :
    gradQuadDiscPos ε (-k) = gradQuadDiscPos ε k := by
  rw [gradQuadDiscPos_def, gradQuadDiscPos_def, gradQuadC_neg_k, gradQuadB_neg_k]

/-- Positivity of `gradQuadDiscPos ε k` for `0 < ε` and `k ≠ 0`, showing the acoustic roots are
strictly non-real complex conjugates. -/
theorem gradQuadDiscPos_pos {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    0 < gradQuadDiscPos ε k := by
  set p := gradDepressedP ε k
  set q := gradDepressedQ ε k
  set r := ε * lambdaDiff ε k + 1 / 3
  have hr_eq : r = Real.cardanoRoot p q := by
    have hl := lambdaDiff_eq_cardanoRoot hε k
    dsimp only [r, p, q]
    rw [hl]
    field_simp [hε.ne']
    ring
  have hΔ : Real.depressedCubicDiscriminant p q < 0 := gradDepressedCubicDiscriminant_neg hε hk
  have hr_root : Real.depressedCubic p q r = 0 := by
    rw [hr_eq]
    exact Real.depressedCubic_cardanoRoot hΔ.le
  have h4p3 : 0 < 4 * p ^ 3 + 27 * q ^ 2 := by
    rw [Real.depressedCubicDiscriminant_def] at hΔ
    linarith
  have hq : q = -(r ^ 3 + p * r) := by
    rw [Real.depressedCubic_def] at hr_root
    linarith
  have hfac : 4 * p ^ 3 + 27 * q ^ 2 = (3 * r ^ 2 + 4 * p) * (3 * r ^ 2 + p) ^ 2 := by
    rw [hq]; ring
  have hpos34 : 0 < 3 * r ^ 2 + 4 * p := by
    have hprod : 0 < (3 * r ^ 2 + 4 * p) * (3 * r ^ 2 + p) ^ 2 := hfac ▸ h4p3
    have hsq : 0 ≤ (3 * r ^ 2 + p) ^ 2 := sq_nonneg _
    rcases hsq.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hprod; exact (lt_irrefl 0 hprod).elim
    · exact pos_of_mul_pos_left hprod hpos.le
  have hscale : ε ^ 2 * gradQuadDiscPos ε k = 3 * r ^ 2 + 4 * p := by
    rw [gradQuadDiscPos_def, gradQuadC_def, gradQuadB_def]
    dsimp only [p, r]
    rw [gradDepressedP_def]
    field_simp [hε.ne']
    ring
  have hmul : 0 < ε ^ 2 * gradQuadDiscPos ε k := hscale.symm ▸ hpos34
  exact pos_of_mul_pos_right hmul (sq_nonneg ε)

/-- The upper-half-plane acoustic eigenvalue `λ_ac(ε, k)` of `gradMatrix ε k`. -/
def lambdaAc (ε k : ℝ) : ℂ :=
  ⟨-gradQuadB ε k / 2, Real.sqrt (gradQuadDiscPos ε k) / 2⟩

/-- Definitional formula for `lambdaAc`. -/
theorem lambdaAc_def (ε k : ℝ) :
    lambdaAc ε k = ⟨-gradQuadB ε k / 2, Real.sqrt (gradQuadDiscPos ε k) / 2⟩ := rfl

/-- Real part of `lambdaAc ε k`. -/
@[simp, grind =]
theorem lambdaAc_re (ε k : ℝ) : (lambdaAc ε k).re = -(ε⁻¹ + lambdaDiff ε k) / 2 := by
  rw [lambdaAc_def, gradQuadB_def]

/-- Imaginary part of `lambdaAc ε k`. -/
@[simp, grind =]
theorem lambdaAc_im (ε k : ℝ) : (lambdaAc ε k).im = Real.sqrt (gradQuadDiscPos ε k) / 2 := rfl

/-- The conjugate acoustic eigenvalue `λ_ac^*(ε, k)`. -/
def lambdaAcConj (ε k : ℝ) : ℂ :=
  starRingEnd ℂ (lambdaAc ε k)

/-- Definitional formula for `lambdaAcConj`. -/
theorem lambdaAcConj_def (ε k : ℝ) : lambdaAcConj ε k = starRingEnd ℂ (lambdaAc ε k) := rfl

/-- Real part of `lambdaAcConj ε k`. -/
@[simp, grind =]
theorem lambdaAcConj_re (ε k : ℝ) :
    (lambdaAcConj ε k).re = -(ε⁻¹ + lambdaDiff ε k) / 2 := by
  rw [lambdaAcConj_def, Complex.conj_re, lambdaAc_re]

/-- Imaginary part of `lambdaAcConj ε k`. -/
@[simp, grind =]
theorem lambdaAcConj_im (ε k : ℝ) :
    (lambdaAcConj ε k).im = -(Real.sqrt (gradQuadDiscPos ε k) / 2) := by
  rw [lambdaAcConj_def, Complex.conj_im, lambdaAc_im]

/-- `lambdaAc` is even in `k`. -/
theorem lambdaAc_neg_k (ε k : ℝ) : lambdaAc ε (-k) = lambdaAc ε k := by
  apply Complex.ext <;> simp [lambdaDiff_neg_k, gradQuadDiscPos_neg_k]

/-- `lambdaAcConj` is even in `k`. -/
theorem lambdaAcConj_neg_k (ε k : ℝ) : lambdaAcConj ε (-k) = lambdaAcConj ε k := by
  rw [lambdaAcConj_def, lambdaAcConj_def, lambdaAc_neg_k]

end CardanoEigenvalues

end Papers.arxiv_2508_17370
