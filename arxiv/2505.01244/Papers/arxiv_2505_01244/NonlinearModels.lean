module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Süleyman Yıldız,
   Peter Benner, Thomas Richter, "A CFL-type Condition and Theoretical Insights for
   Discrete-Time Sparse Full-Order Model Inference", arXiv:2505.01244,
   https://arxiv.org/abs/2505.01244v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01244.Formulation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Nonlinear Discrete-Time sFOM Models: 2D Viscous Burgers and Lid-Driven Cavity

This module formalizes the mathematical formulations in Section 4 of
Leonidas Gkimisis, Süleyman Yıldız, Peter Benner, and Thomas Richter, *A CFL-type Condition and
Theoretical Insights for Discrete-Time Sparse Full-Order Model Inference* (`arXiv:2505.01244`):

1. **2D viscous Burgers' equation (`\label{Burgers}`, Eqs. `\eqref{burgers_pde}`,
   `\eqref{ini_burg}`, `\eqref{2Dburg}`)**:
   - The continuous 2D scalar viscous Burgers' differential operator
     `\partial_t u = c\,u(u_x + u_y) + \nu(u_{xx} + u_{yy})`.
   - The parameterized Gaussian initial datum
     `u(x, y, 0) = \alpha e^{-\mu(x - 0.5)^2} e^{-\mu(y - 0.5)^2}` on `[0, 1]^2`.
   - The specialized Hadamard-quadratic discrete-time sFOM update
     `\mathbf{u}^{k+1} = \mathbf{A}\mathbf{u}^k + (\mathbf{H}\mathbf{u}^k) \circ \mathbf{u}^k`,
     together with the exact embedding proof showing it is a special case of the general
     Kronecker-quadratic discrete-time sFOM `\eqref{fom_structure_disc}` (`quadFomStep`).
2. **Incompressible lid-driven cavity (`\label{sec:num}` Subsection 4.2, Eqs. `\eqref{NS_incomp}`,
   `\eqref{sigF}`, `\eqref{lid_disc}`)**:
   - Oscillating lid boundary velocity `u_{\mathrm{top}}(t) = 2 \cos(\pi t)`.
   - Newtonian fluid stress tensor `\boldsymbol{\sigma}(\mathbf{u}, p) = -p\,\mathbb{I} +
     \rho_f \nu_f (\nabla \mathbf{u} + \nabla \mathbf{u}^\top)`, continuity equation
     `\nabla \cdot \mathbf{u} = 0`, and momentum equation residual.
   - Pressure-eliminated quadratic discrete-time sFOM `\eqref{lid_disc}` coinciding with
     `quadFomStep A H c u i`.

## Main declarations

- `Papers.arxiv_2505_01244.burgers2DRHS`, `Papers.arxiv_2505_01244.burgers2DInit`,
  `Papers.arxiv_2505_01244.burgers2DInit_center`,
  `Papers.arxiv_2505_01244.hadamardQuadFomStep`,
  `Papers.arxiv_2505_01244.hadamardToKroneckerOp`,
  `Papers.arxiv_2505_01244.hadamardQuadFomStep_eq_quadFomStep`.
- `Papers.arxiv_2505_01244.oscillatingLidVelocity`,
  `Papers.arxiv_2505_01244.newtonianStressTensor`,
  `Papers.arxiv_2505_01244.incompressibleDiv2D`,
  `Papers.arxiv_2505_01244.lidCavityQuadFomStep`.

## Source correspondence

- `sFOM_v2.tex` (`arXiv:2505.01244`):
  - Eqs. `\eqref{burgers_pde}`, `\eqref{ini_burg}`: `burgers2DRHS`, `burgers2DInit`,
    `burgers2DInit_center`.
  - Eq. `\eqref{2Dburg}`: `hadamardQuadFomStep`, `hadamardToKroneckerOp`,
    `hadamardQuadFomStep_eq_quadFomStep`.
  - Eqs. `\eqref{NS_incomp}`, `\eqref{sigF}`, `\eqref{lid_disc}`: `oscillatingLidVelocity`,
    `newtonianStressTensor`, `incompressibleDiv2D`, `lidCavityQuadFomStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01244

open scoped Matrix

/-! ### Subsection 4.1: 2D viscous Burgers' equation and Hadamard-quadratic sFOM -/

section Burgers2D

/-- Right-hand side of the single-variable 2D viscous Burgers' equation
`c\,u(u_x + u_y) + \nu(u_{xx} + u_{yy})` evaluated at `(x, y)` (Eq. `\eqref{burgers_pde}`). -/
@[expose] noncomputable def burgers2DRHS (c ν : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  let ux := deriv (fun ξ ↦ u ξ y) x
  let uy := deriv (fun η ↦ u x η) y
  let uxx := deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ y) ξ) x
  let uyy := deriv (fun η ↦ deriv (fun ζ ↦ u x ζ) η) y
  c * u x y * (ux + uy) + ν * (uxx + uyy)

/-- Definitional expansion of `burgers2DRHS`. -/
theorem burgers2DRHS_def (c ν : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    burgers2DRHS c ν u x y =
      c * u x y * (deriv (fun ξ ↦ u ξ y) x + deriv (fun η ↦ u x η) y) +
        ν * (deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ y) ξ) x +
          deriv (fun η ↦ deriv (fun ζ ↦ u x ζ) η) y) := rfl

/-- Parameterized Gaussian initial condition
`u_0(x, y) = \alpha e^{-\mu(x - 0.5)^2} e^{-\mu(y - 0.5)^2}` on `[0, 1] \times [0, 1]`
(Eq. `\eqref{ini_burg}`). -/
@[expose] noncomputable def burgers2DInit (α μ x y : ℝ) : ℝ :=
  α * Real.exp (-μ * (x - 1 / 2) ^ 2) * Real.exp (-μ * (y - 1 / 2) ^ 2)

/-- Definitional expansion of `burgers2DInit`. -/
theorem burgers2DInit_def (α μ x y : ℝ) :
    burgers2DInit α μ x y =
      α * Real.exp (-μ * (x - 1 / 2) ^ 2) * Real.exp (-μ * (y - 1 / 2) ^ 2) := rfl

/-- At the domain center `(x, y) = (0.5, 0.5)`, `burgers2DInit α μ (1/2) (1/2) = α`. -/
theorem burgers2DInit_center (α μ : ℝ) :
    burgers2DInit α μ (1 / 2) (1 / 2) = α := by
  simp [burgers2DInit]

/-- Specialized Hadamard-quadratic discrete-time sFOM update
`\mathbf{u}^{k+1} = \mathbf{A}\mathbf{u}^k + (\mathbf{H}\mathbf{u}^k) \circ \mathbf{u}^k`
for 2D Burgers' inference (Eq. `\eqref{2Dburg}`). -/
@[expose] def hadamardQuadFomStep {ι : Type*} [Fintype ι] (A H : Matrix ι ι ℝ) (u : ι → ℝ)
    (i : ι) : ℝ :=
  (A *ᵥ u) i + (H *ᵥ u) i * u i

/-- Definitional expansion of `hadamardQuadFomStep`. -/
theorem hadamardQuadFomStep_def {ι : Type*} [Fintype ι] (A H : Matrix ι ι ℝ) (u : ι → ℝ) (i : ι) :
    hadamardQuadFomStep A H u i = (∑ j : ι, A i j * u j) + (∑ j : ι, H i j * u j) * u i := rfl

/-- Kronecker lift `\mathbf{H}_d \in \mathbb{R}^{\iota \times (\iota \times \iota)}` of
`H : Matrix ι ι ℝ` representing `(\mathbf{H}\mathbf{u}) \circ \mathbf{u}` in row `i` by
placing `H i j` on Kronecker pairs `(i, j)` and `0` elsewhere. -/
@[expose] def hadamardToKroneckerOp {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℝ) :
    Matrix ι (ι × ι) ℝ :=
  Matrix.of fun i p ↦ if p.1 = i then H i p.2 else 0

/-- Coordinate evaluation of `hadamardToKroneckerOp`. -/
@[simp, grind =]
theorem hadamardToKroneckerOp_apply {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℝ)
    (i : ι) (p : ι × ι) :
    hadamardToKroneckerOp H i p = if p.1 = i then H i p.2 else 0 := rfl

/-- **Embedding of Eq. `\eqref{2Dburg}` into Eq. `\eqref{fom_structure_disc}`**:
the Hadamard-quadratic sFOM step `\mathbf{A}\mathbf{u} + (\mathbf{H}\mathbf{u}) \circ \mathbf{u}`
is an exact special case of the general Kronecker-quadratic discrete-time sFOM `quadFomStep`
with `\mathbf{H}_d = \mathrm{hadamardToKroneckerOp}\;\mathbf{H}` and `\mathbf{c}_d = 0`. -/
theorem hadamardQuadFomStep_eq_quadFomStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A H : Matrix ι ι ℝ) (u : ι → ℝ) (i : ι) :
    hadamardQuadFomStep A H u i = quadFomStep A (hadamardToKroneckerOp H) 0 u i := by
  rw [hadamardQuadFomStep_def, quadFomStep_def, Pi.zero_apply, add_zero]
  congr 1
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [hadamardToKroneckerOp_apply, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · intro k _ hki
    simp [hki]
  · intro h
    exact absurd (Finset.mem_univ i) h

end Burgers2D

/-! ### Subsection 4.2: Incompressible lid-driven cavity formulation -/

section LidDrivenCavity

/-- Prescribed oscillating horizontal lid velocity `u_{\mathrm{top}}(t) = 2 \cos(\pi t)`
(Section 4.2, line 585). -/
@[expose] noncomputable def oscillatingLidVelocity (t : ℝ) : ℝ :=
  2 * Real.cos (Real.pi * t)

/-- Definitional expansion of `oscillatingLidVelocity`. -/
theorem oscillatingLidVelocity_def (t : ℝ) :
    oscillatingLidVelocity t = 2 * Real.cos (Real.pi * t) := rfl

/-- At `t = 0`, the oscillating lid velocity equals `2`. -/
@[simp, grind =]
theorem oscillatingLidVelocity_zero : oscillatingLidVelocity 0 = 2 := by
  simp [oscillatingLidVelocity]

/-- Newtonian fluid stress tensor
`\boldsymbol{\sigma}(\mathbf{u}, p) = -p\,\mathbb{I} + \rho_f \nu_f (\nabla \mathbf{u} +
\nabla \mathbf{u}^\top)` in `d` spatial dimensions (Eq. `\eqref{sigF}`). -/
@[expose] def newtonianStressTensor {d : ℕ} (ρf νf p : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  -p • (1 : Matrix (Fin d) (Fin d) ℝ) + (ρf * νf) • (gradU + gradUᵀ)

/-- Definitional expansion of `newtonianStressTensor`. -/
theorem newtonianStressTensor_def {d : ℕ} (ρf νf p : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    newtonianStressTensor ρf νf p gradU =
      -p • (1 : Matrix (Fin d) (Fin d) ℝ) + (ρf * νf) • (gradU + gradUᵀ) := rfl

/-- The Newtonian stress tensor `\boldsymbol{\sigma}(\mathbf{u}, p)` is symmetric. -/
theorem newtonianStressTensor_transpose {d : ℕ} (ρf νf p : ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) :
    (newtonianStressTensor ρf νf p gradU)ᵀ = newtonianStressTensor ρf νf p gradU := by
  simp only [newtonianStressTensor_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_transpose]
  rw [add_comm gradUᵀ gradU]

/-- 2D velocity divergence `\nabla \cdot \mathbf{u} = \partial_x u_1 + \partial_y u_2` for the
incompressible continuity constraint `\nabla \cdot \mathbf{u} = 0` (Eq. `\eqref{NS_incomp}`). -/
@[expose] noncomputable def incompressibleDiv2D (u1 u2 : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun ξ ↦ u1 ξ y) x + deriv (fun η ↦ u2 x η) y

/-- Definitional expansion of `incompressibleDiv2D`. -/
theorem incompressibleDiv2D_def (u1 u2 : ℝ → ℝ → ℝ) (x y : ℝ) :
    incompressibleDiv2D u1 u2 x y = deriv (fun ξ ↦ u1 ξ y) x + deriv (fun η ↦ u2 x η) y := rfl

/-- Pressure-eliminated quadratic discrete-time sFOM update
`\mathbf{u}^{k+1} = \mathbf{A}\mathbf{u}^k + \mathbf{H}(\mathbf{u}^k \otimes \mathbf{u}^k) +
\mathbf{c}` for the lid-driven cavity (Eq. `\eqref{lid_disc}`). -/
@[expose] def lidCavityQuadFomStep {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (H : Matrix ι (ι × ι) ℝ) (c : ι → ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  quadFomStep A H c u i

/-- Definitional equivalence between `lidCavityQuadFomStep` (Eq. `\eqref{lid_disc}`) and
`quadFomStep` (Eq. `\eqref{fom_structure_disc}`). -/
theorem lidCavityQuadFomStep_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (H : Matrix ι (ι × ι) ℝ) (c : ι → ℝ) (u : ι → ℝ) (i : ι) :
    lidCavityQuadFomStep A H c u i = quadFomStep A H c u i := rfl

end LidDrivenCavity

end Papers.arxiv_2505_01244
