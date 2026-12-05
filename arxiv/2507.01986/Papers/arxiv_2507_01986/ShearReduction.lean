module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Balitactac, C. Rodriguez, "Inclined flow
   of a second-gradient incompressible fluid with pressure-dependent viscosity",
   arXiv:2507.01986 (v1), https://arxiv.org/abs/2507.01986v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2507_01986.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 3D-to-1D Shear-Flow Reduction and ODE Integration

Reduction of the 3D incompressible second-gradient fluid equations with Barus pressure-dependent
viscosity under the steady planar shear-flow ansatz `\mathbf{v}(x, y, z) = v(y)\mathbf{e}_x`,
`p(x, y, z) = p(y)`, evaluation of Cauchy stress, hyperstress, traction, and hypertraction on
the inclined plane boundaries `y = 0` and `y = h`, and vertical integration of the field equations
to the coupled 1D boundary value problems.

## Main declarations

* Shear kinematic and gradient tensors: `shearStretching`, `shearGradP`, `shearHessV`, `shearLapV`.
* Incompressibility and convective vanishing: `shear_incompressible`, `shear_convective_zero`.
* Hypertraction, traction, and momentum balance: `shear_hypertraction`,
  `shear_hypertraction_eq_zero_iff`, `shear_traction`, `shear_traction_top_iff`,
  `shear_fieldEqns_iff`.
* ODE boundary value problem integrations: `pressure_ode_of_fieldEqn`, `velocity_ode_of_fieldEqn`.

## Source correspondence

`main.tex` (`arXiv:2507.01986v1`):
- `\label{eq:Gequations}`: `shearStretching`, `shearGradP`, `shearHessV`, `shearLapV`,
  `shear_hypertraction`.
- `\label{eq:vbdrycnd}`–`\label{eq:bdrycnd}`: `shear_incompressible`, `shear_convective_zero`,
  `shear_hypertraction_eq_zero_iff`, `shear_traction`, `shear_traction_top_iff`,
  `shear_fieldEqns_iff`.
- `\label{eq:pressureeqn}`: `pressure_ode_of_fieldEqn`.
- `\label{eq:velocitypressuredep}`: `velocity_ode_of_fieldEqn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_01986

open scoped Matrix

/-! ### 1. Shear-Flow Kinematic and Gradient Tensors -/

/-- Symmetric stretching tensor `\mathbf{D} = \frac{1}{2}(\nabla\mathbf{v} + \nabla\mathbf{v}^T)`
for the 3D shear velocity field `\mathbf{v}(x, y, z) = v(y)\mathbf{e}_x`. -/
noncomputable def shearStretching (v : ℝ → ℝ) (y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, (1 / 2) * deriv v y, 0], ![(1 / 2) * deriv v y, 0, 0], ![0, 0, 0]]

theorem shearStretching_def (v : ℝ → ℝ) (y : ℝ) :
    shearStretching v y =
      ![![0, (1 / 2) * deriv v y, 0], ![(1 / 2) * deriv v y, 0, 0], ![0, 0, 0]] := by
  rfl

/-- Spatial pressure gradient `\nabla p = (0, p'(y), 0)` for `p(x, y, z) = p(y)`. -/
noncomputable def shearGradP (p : ℝ → ℝ) (y : ℝ) : Fin 3 → ℝ :=
  ![0, deriv p y, 0]

theorem shearGradP_def (p : ℝ → ℝ) (y : ℝ) :
    shearGradP p y = ![0, deriv p y, 0] := by
  rfl

@[simp] theorem shearGradP_zero (p : ℝ → ℝ) (y : ℝ) : shearGradP p y 0 = 0 := by rfl

@[simp] theorem shearGradP_one (p : ℝ → ℝ) (y : ℝ) : shearGradP p y 1 = deriv p y := by rfl

@[simp] theorem shearGradP_two (p : ℝ → ℝ) (y : ℝ) : shearGradP p y 2 = 0 := by rfl

/-- Velocity Hessian tensor `(\nabla\nabla\mathbf{v})_{ijk} = \partial_k\partial_j v_i` for
`\mathbf{v}(x, y, z) = v(y)\mathbf{e}_x`, nonzero only at `(0, 1, 1)` where it equals `v''(y)`. -/
noncomputable def shearHessV (v : ℝ → ℝ) (y : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 1 then iteratedDeriv 2 v y else 0

theorem shearHessV_def (v : ℝ → ℝ) (y : ℝ) :
    shearHessV v y = fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 1 then iteratedDeriv 2 v y else 0 := by
  rfl

@[simp] theorem shearHessV_zero_one_one (v : ℝ → ℝ) (y : ℝ) :
    shearHessV v y 0 1 1 = iteratedDeriv 2 v y := by
  simp [shearHessV]

/-- Velocity Laplacian `\Delta\mathbf{v} = (v''(y), 0, 0)` for
`\mathbf{v}(x, y, z) = v(y)\mathbf{e}_x`. -/
noncomputable def shearLapV (v : ℝ → ℝ) (y : ℝ) : Fin 3 → ℝ :=
  ![iteratedDeriv 2 v y, 0, 0]

theorem shearLapV_def (v : ℝ → ℝ) (y : ℝ) :
    shearLapV v y = ![iteratedDeriv 2 v y, 0, 0] := by
  rfl

@[simp] theorem shearLapV_zero (v : ℝ → ℝ) (y : ℝ) :
    shearLapV v y 0 = iteratedDeriv 2 v y := by
  rfl

@[simp] theorem shearLapV_one (v : ℝ → ℝ) (y : ℝ) : shearLapV v y 1 = 0 := by rfl

@[simp] theorem shearLapV_two (v : ℝ → ℝ) (y : ℝ) : shearLapV v y 2 = 0 := by rfl

/-! ### 2. Incompressibility, Convective Term, Hypertraction, and Traction -/

/-- Exact incompressibility `\mathrm{div}\mathbf{v} = 0` of the 3D shear velocity field
`\mathbf{v}(x, y, z) = v(y)\mathbf{e}_x` at every point `x \in \mathbb{R}^3`. -/
theorem shear_incompressible (v : ℝ → ℝ) (x : Fin 3 → ℝ) :
    ∑ i : Fin 3, deriv (fun s ↦ shearVelocity v (Function.update x i s) i) (x i) = 0 := by
  rw [Fin.sum_univ_three]
  have h0 : (fun s ↦ shearVelocity v (Function.update x 0 s) 0) = fun _ ↦ v (x 1) := by
    ext s; simp
  have h1 : (fun s ↦ shearVelocity v (Function.update x 1 s) 1) = fun _ ↦ (0 : ℝ) := by
    ext s; simp
  have h2 : (fun s ↦ shearVelocity v (Function.update x 2 s) 2) = fun _ ↦ (0 : ℝ) := by
    ext s; simp
  rw [h0, h1, h2]
  simp

/-- Vanishing of the convective acceleration `(\mathbf{v}\cdot\nabla)\mathbf{v} = \mathbf{0}`
for the steady 3D shear velocity field `\mathbf{v}(x, y, z) = v(y)\mathbf{e}_x`. -/
theorem shear_convective_zero (v : ℝ → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j : Fin 3,
      shearVelocity v x j *
        deriv (fun s ↦ shearVelocity v (Function.update x j s) i) (x j) = 0 := by
  rw [Fin.sum_univ_three]
  have h0 : (fun s ↦ shearVelocity v (Function.update x 0 s) i) =
      fun _ ↦ shearVelocity v x i := by
    ext s
    fin_cases i <;> simp
  rw [h0]
  simp

/-- Evaluation of the normal hypertraction `\mathbf{m} = \mathbb{G}[\mathbf{e}_y \otimes
\mathbf{e}_y]` under `\ell_1^2 = \frac{3}{4}\ell_2^2 + \frac{1}{2}\ell_3^2 + 2\ell_4^2`. -/
theorem shear_hypertraction {μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ℝ}
    (hℓ : ℓ₁ ^ 2 = (3 / 4) * ℓ₂ ^ 2 + (1 / 2) * ℓ₃ ^ 2 + 2 * ℓ₄ ^ 2)
    (p v : ℝ → ℝ) (y : ℝ) (i : Fin 3) :
    hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p y) (shearHessV v y) (shearLapV v y) i 1 1 =
      ![μ₀ * ℓ₁ ^ 2 * iteratedDeriv 2 v y, -(ℓ₁ ^ 2 * deriv p y), 0] i := by
  rw [hyperstress_def]
  fin_cases i
  · simp [shearGradP, shearHessV, shearLapV]
    linear_combination μ₀ * iteratedDeriv 2 v y * (-hℓ)
  · simp [shearGradP, shearHessV, shearLapV, Matrix.one_apply, Fin.isValue]
    ring
  · simp [shearGradP, shearHessV, shearLapV]

/-- On planes normal to `\mathbf{e}_y`, `\mathbf{m} = \mathbf{0}` is equivalent to
`v''(y) = 0` and `p'(y) = 0` whenever `\mu_0 \neq 0` and `\ell_1 \neq 0`. -/
theorem shear_hypertraction_eq_zero_iff {μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ℝ}
    (hℓ : ℓ₁ ^ 2 = (3 / 4) * ℓ₂ ^ 2 + (1 / 2) * ℓ₃ ^ 2 + 2 * ℓ₄ ^ 2)
    (hμ₀ : μ₀ ≠ 0) (hℓ₁ : ℓ₁ ≠ 0) (p v : ℝ → ℝ) (y : ℝ) :
    (∀ i : Fin 3,
      hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p y) (shearHessV v y) (shearLapV v y) i 1 1 = 0) ↔
      iteratedDeriv 2 v y = 0 ∧ deriv p y = 0 := by
  simp_rw [shear_hypertraction hℓ p v y]
  have hℓ₁sq : ℓ₁ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ₁
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero,
      neg_eq_zero] at h0 h1
    refine ⟨?_, ?_⟩
    · rcases h0 with h0' | hv2
      · exfalso
        rcases h0' with hμ | hℓ'
        · exact hμ₀ hμ
        · exact hℓ₁sq hℓ'
      · exact hv2
    · rcases h1 with hℓ' | hp1
      · exact False.elim (hℓ₁sq hℓ')
      · exact hp1
  · rintro ⟨hv2, hp1⟩ i
    fin_cases i <;> simp [hv2, hp1]

private lemma contDiffAt_deriv_of_succ {n : ℕ} {f : ℝ → ℝ} {y : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f y) : ContDiffAt ℝ n (deriv f) y := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp y hf'
    ).congr_of_eventuallyEq
      (Filter.eventually_of_mem hu fun s hs ↦ (hff' s hs).hasDerivAt.deriv)

private lemma contDiffAt_iteratedDeriv_two_of_three {v : ℝ → ℝ} {y : ℝ}
    (hv : ContDiffAt ℝ 3 v y) : ContDiffAt ℝ 1 (iteratedDeriv 2 v) y := by
  have h1 : ContDiffAt ℝ 2 (deriv v) y := contDiffAt_deriv_of_succ (n := 2) hv
  have h2 : ContDiffAt ℝ 1 (deriv (deriv v)) y := contDiffAt_deriv_of_succ (n := 1) h1
  have heq : iteratedDeriv 2 v = deriv (deriv v) := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rwa [heq]

private lemma contDiffAt_iteratedDeriv_three_of_four {v : ℝ → ℝ} {y : ℝ}
    (hv : ContDiffAt ℝ 4 v y) : ContDiffAt ℝ 1 (iteratedDeriv 3 v) y := by
  have h2 : ContDiffAt ℝ 2 (iteratedDeriv 2 v) y := by
    have h1 : ContDiffAt ℝ 3 (deriv v) y := contDiffAt_deriv_of_succ (n := 3) hv
    have h1' : ContDiffAt ℝ 2 (deriv (deriv v)) y := contDiffAt_deriv_of_succ (n := 2) h1
    have heq : iteratedDeriv 2 v = deriv (deriv v) := by
      ext s
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [heq]
  have h3 : ContDiffAt ℝ 1 (deriv (iteratedDeriv 2 v)) y := contDiffAt_deriv_of_succ (n := 1) h2
  have heq3 : iteratedDeriv 3 v = deriv (iteratedDeriv 2 v) := by
    ext s
    rw [iteratedDeriv_succ]
  rwa [heq3]

/-- Evaluation of the flat-plane surface traction
`\mathbf{t}(y) = \mathbf{T}(y)\mathbf{e}_y - (\mathrm{div}\mathbb{G})(y)\mathbf{e}_y`
for `C^2` pressure `p` and `C^3` shear velocity `v`. -/
theorem shear_traction {μ₀ β ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ℝ}
    (hℓ : ℓ₁ ^ 2 = (3 / 4) * ℓ₂ ^ 2 + (1 / 2) * ℓ₃ ^ 2 + 2 * ℓ₄ ^ 2)
    {p v : ℝ → ℝ} {y : ℝ} (hp : ContDiffAt ℝ 2 p y) (hv : ContDiffAt ℝ 3 v y) :
    (cauchyStress μ₀ β (p y) (shearStretching v y) *ᵥ ![0, 1, 0]) -
      ![deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
          (shearHessV v s) (shearLapV v s) 0 1 1) y,
        deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
          (shearHessV v s) (shearLapV v s) 1 1 1) y,
        deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
          (shearHessV v s) (shearLapV v s) 2 1 1) y] =
      ![barusViscosity μ₀ β (p y) * deriv v y - μ₀ * ℓ₁ ^ 2 * iteratedDeriv 3 v y,
        ℓ₁ ^ 2 * iteratedDeriv 2 p y - p y, 0] := by
  have hd0 : deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
      (shearHessV v s) (shearLapV v s) 0 1 1) y = μ₀ * ℓ₁ ^ 2 * iteratedDeriv 3 v y := by
    have hfun : (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
        (shearHessV v s) (shearLapV v s) 0 1 1) =
        fun s ↦ (μ₀ * ℓ₁ ^ 2) * iteratedDeriv 2 v s := by
      ext s
      rw [shear_hypertraction hℓ p v s 0]
      simp
    have hdiff : DifferentiableAt ℝ (iteratedDeriv 2 v) y :=
      (contDiffAt_iteratedDeriv_two_of_three hv).differentiableAt (by decide)
    rw [hfun, deriv_const_mul _ hdiff, ← iteratedDeriv_succ]
  have hd1 : deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
      (shearHessV v s) (shearLapV v s) 1 1 1) y = -(ℓ₁ ^ 2 * iteratedDeriv 2 p y) := by
    have hfun : (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
        (shearHessV v s) (shearLapV v s) 1 1 1) =
        fun s ↦ -(ℓ₁ ^ 2 * deriv p s) := by
      ext s
      rw [shear_hypertraction hℓ p v s 1]
      simp
    have hdiff : DifferentiableAt ℝ (deriv p) y :=
      (contDiffAt_deriv_of_succ (n := 1) hp).differentiableAt (by decide)
    have hder : deriv (fun s ↦ -(ℓ₁ ^ 2 * deriv p s)) y = -(ℓ₁ ^ 2 * deriv (deriv p) y) :=
      ((hdiff.hasDerivAt.const_mul (ℓ₁ ^ 2)).neg).deriv
    have hp2 : iteratedDeriv 2 p y = deriv (deriv p) y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hfun, hder, ← hp2]
  have hd2 : deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
      (shearHessV v s) (shearLapV v s) 2 1 1) y = 0 := by
    have hfun : (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
        (shearHessV v s) (shearLapV v s) 2 1 1) = fun _ ↦ (0 : ℝ) := by
      ext s
      rw [shear_hypertraction hℓ p v s 2]
      simp
    rw [hfun, deriv_const]
  rw [hd0, hd1, hd2]
  ext i
  fin_cases i
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, cauchyStress_apply]
    simp [shearStretching, Matrix.one_apply, Fin.isValue]
    ring
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, cauchyStress_apply]
    simp [shearStretching, Matrix.one_apply, Fin.isValue]
    ring
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, cauchyStress_apply]
    simp [shearStretching, Matrix.one_apply, Fin.isValue]

/-- Equivalence between the free-surface ambient pressure condition `\mathbf{t}(h) = -p_1
\mathbf{e}_y` and the scalar boundary conditions at `y = h`. -/
theorem shear_traction_top_iff {μ₀ β ℓ₁ ℓ₂ ℓ₃ ℓ₄ p₁ : ℝ}
    (hℓ : ℓ₁ ^ 2 = (3 / 4) * ℓ₂ ^ 2 + (1 / 2) * ℓ₃ ^ 2 + 2 * ℓ₄ ^ 2)
    {p v : ℝ → ℝ} {h : ℝ} (hp : ContDiffAt ℝ 2 p h) (hv : ContDiffAt ℝ 3 v h) :
    ((cauchyStress μ₀ β (p h) (shearStretching v h) *ᵥ ![0, 1, 0]) -
      ![deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
          (shearHessV v s) (shearLapV v s) 0 1 1) h,
        deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
          (shearHessV v s) (shearLapV v s) 1 1 1) h,
        deriv (fun s ↦ hyperstress μ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ (shearGradP p s)
          (shearHessV v s) (shearLapV v s) 2 1 1) h] = ![(0 : ℝ), -p₁, 0]) ↔
      (barusViscosity μ₀ β (p h) * deriv v h - μ₀ * ℓ₁ ^ 2 * iteratedDeriv 3 v h = 0 ∧
        ℓ₁ ^ 2 * iteratedDeriv 2 p h - p h = -p₁) := by
  rw [shear_traction hℓ hp hv]
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · simpa using congr_fun heq 0
    · simpa using congr_fun heq 1
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- Equivalence between the 3D shear-flow momentum balance vector equation and the coupled 1D
system of ordinary differential equations (`\ell = \ell_1`). -/
theorem shear_fieldEqns_iff (μ₀ β ℓ₁ ρ g α : ℝ) (p v : ℝ → ℝ) (y : ℝ) :
    ![deriv (fun s ↦ barusViscosity μ₀ β (p s) * deriv v s) y, 0, 0] -
      ![0, deriv p y - ℓ₁ ^ 2 * iteratedDeriv 3 p y, 0] -
      ![μ₀ * ℓ₁ ^ 2 * iteratedDeriv 4 v y, 0, 0] + shearBodyForce ρ g α = 0 ↔
    (0 = deriv (fun s ↦ barusViscosity μ₀ β (p s) * deriv v s) y -
        μ₀ * ℓ₁ ^ 2 * iteratedDeriv 4 v y + ρ * g * Real.sin α ∧
      0 = -(deriv p y - ℓ₁ ^ 2 * iteratedDeriv 3 p y) - ρ * g * Real.cos α) := by
  constructor
  · intro heq
    have h0 : deriv (fun s ↦ barusViscosity μ₀ β (p s) * deriv v s) y -
        μ₀ * ℓ₁ ^ 2 * iteratedDeriv 4 v y + ρ * g * Real.sin α = 0 := by
      simpa using congr_fun heq 0
    have h1 : -(deriv p y - ℓ₁ ^ 2 * iteratedDeriv 3 p y) - ρ * g * Real.cos α = 0 := by
      simpa [sub_eq_add_neg] using congr_fun heq 1
    exact ⟨h0.symm, h1.symm⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp <;> linarith

/-! ### 3. Integration of the Field Equations on `[0, h]` -/

private lemma eq_of_hasDerivAt_eq_zero_Icc {F F' : ℝ → ℝ} {y h : ℝ} (hyh : y ≤ h)
    (hderiv : ∀ s ∈ Set.Icc y h, HasDerivAt F (F' s) s)
    (hzero : ∀ s ∈ Set.Icc y h, F' s = 0) : F h = F y := by
  have huIcc : Set.uIcc y h = Set.Icc y h := Set.uIcc_of_le hyh
  have hcont : ContinuousOn F' (Set.uIcc y h) := by
    rw [huIcc]
    exact continuousOn_const.congr fun s hs ↦ hzero s hs
  have hint : IntervalIntegrable F' MeasureTheory.volume y h := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (huIcc ▸ hs)) hint
  have hIntZero : ∫ s in y..h, F' s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ hzero s (huIcc ▸ hs))]
    exact intervalIntegral.integral_zero
  linarith

/-- Integrating the vertical momentum ODE `0 = -(p' - \ell^2 p''') - \rho g \cos\alpha` from `y`
to `h` with `\ell^2 p''(h) - p(h) = -p_1` yields the second-order pressure boundary value problem
`IsDimPressureSol`. -/
theorem pressure_ode_of_fieldEqn {ℓ ρ g α p₁ h : ℝ} {p : ℝ → ℝ}
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 3 p s)
    (hode : ∀ s ∈ Set.Icc (0 : ℝ) h,
      0 = -(deriv p s - ℓ ^ 2 * iteratedDeriv 3 p s) - ρ * g * Real.cos α)
    (hbc0 : deriv p 0 = 0) (hbch : deriv p h = 0)
    (hbc_top : ℓ ^ 2 * iteratedDeriv 2 p h - p h = -p₁) :
    IsDimPressureSol ℓ ρ g α p₁ h p := by
  rw [isDimPressureSol_iff]
  refine ⟨fun y hy ↦ (hp y hy).of_le (by decide), fun y hy ↦ ?_, hbc0, hbch⟩
  let F : ℝ → ℝ := fun s ↦ -(p s - ℓ ^ 2 * iteratedDeriv 2 p s) - ρ * g * Real.cos α * s
  let F' : ℝ → ℝ := fun s ↦ -(deriv p s - ℓ ^ 2 * iteratedDeriv 3 p s) - ρ * g * Real.cos α
  have hFeq : F h = F y := by
    refine eq_of_hasDerivAt_eq_zero_Icc (F' := F') hy.2 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs0h : s ∈ Set.Icc (0 : ℝ) h := ⟨le_trans hy.1 hs.1, hs.2⟩
      have hdp : HasDerivAt p (deriv p s) s :=
        ((hp s hs0h).differentiableAt (by decide)).hasDerivAt
      have hdp2 : HasDerivAt (iteratedDeriv 2 p) (iteratedDeriv 3 p s) s := by
        have hd := ((contDiffAt_iteratedDeriv_two_of_three (hp s hs0h)).differentiableAt
          (by decide)).hasDerivAt
        rwa [← iteratedDeriv_succ] at hd
      have hlin : HasDerivAt (fun τ ↦ ρ * g * Real.cos α * τ) (ρ * g * Real.cos α) s := by
        simpa using (hasDerivAt_id' s).const_mul (ρ * g * Real.cos α)
      have hcomb := ((hdp.sub (hdp2.const_mul (ℓ ^ 2))).neg).sub hlin
      convert hcomb using 1
    · have hs0h : s ∈ Set.Icc (0 : ℝ) h := ⟨le_trans hy.1 hs.1, hs.2⟩
      exact (hode s hs0h).symm
  dsimp only [F] at hFeq
  linarith

/-- Integrating the horizontal momentum ODE `0 = (\hat{\mu}(p) v')' - \mu_0 \ell^2 v'''' +
\rho g \sin\alpha` from `y` to `h` with `\hat{\mu}(p(h)) v'(h) - \mu_0 \ell^2 v'''(h) = 0` yields
the third-order velocity boundary value problem `IsDimVelocitySol`. -/
theorem velocity_ode_of_fieldEqn {μ₀ β ℓ ρ g α h : ℝ} {p v : ℝ → ℝ}
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 1 p s)
    (hv : ∀ s ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 4 v s)
    (hode : ∀ s ∈ Set.Icc (0 : ℝ) h,
      0 = deriv (fun τ ↦ barusViscosity μ₀ β (p τ) * deriv v τ) s -
        μ₀ * ℓ ^ 2 * iteratedDeriv 4 v s + ρ * g * Real.sin α)
    (hv0 : v 0 = 0) (hv2_0 : iteratedDeriv 2 v 0 = 0) (hv2_h : iteratedDeriv 2 v h = 0)
    (hbc_top : barusViscosity μ₀ β (p h) * deriv v h - μ₀ * ℓ ^ 2 * iteratedDeriv 3 v h = 0) :
    IsDimVelocitySol μ₀ β ℓ ρ g α h p v := by
  rw [isDimVelocitySol_iff]
  refine ⟨fun y hy ↦ (hv y hy).of_le (by decide), fun y hy ↦ ?_, hv0, hv2_0, hv2_h⟩
  let G : ℝ → ℝ := fun s ↦
    barusViscosity μ₀ β (p s) * deriv v s - μ₀ * ℓ ^ 2 * iteratedDeriv 3 v s +
      ρ * g * Real.sin α * s
  let G' : ℝ → ℝ := fun s ↦
    deriv (fun τ ↦ barusViscosity μ₀ β (p τ) * deriv v τ) s -
      μ₀ * ℓ ^ 2 * iteratedDeriv 4 v s + ρ * g * Real.sin α
  have hGeq : G h = G y := by
    refine eq_of_hasDerivAt_eq_zero_Icc (F' := G') hy.2 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs0h : s ∈ Set.Icc (0 : ℝ) h := ⟨le_trans hy.1 hs.1, hs.2⟩
      have hμcd : ContDiffAt ℝ 1 (fun τ ↦ barusViscosity μ₀ β (p τ)) s := by
        have hfun : (fun τ ↦ barusViscosity μ₀ β (p τ)) = fun τ ↦ μ₀ * Real.exp (β * p τ) := by
          ext τ
          rw [barusViscosity_def]
        rw [hfun]
        exact contDiffAt_const.mul ((contDiffAt_const.mul (hp s hs0h)).exp)
      have hdvcd : ContDiffAt ℝ 1 (deriv v) s :=
        (contDiffAt_deriv_of_succ (n := 3) (hv s hs0h)).of_le (by decide)
      have hd1 : HasDerivAt (fun τ ↦ barusViscosity μ₀ β (p τ) * deriv v τ)
          (deriv (fun τ ↦ barusViscosity μ₀ β (p τ) * deriv v τ) s) s :=
        ((hμcd.mul hdvcd).differentiableAt (by decide)).hasDerivAt
      have hd3 : HasDerivAt (iteratedDeriv 3 v) (iteratedDeriv 4 v s) s := by
        have hd := ((contDiffAt_iteratedDeriv_three_of_four (hv s hs0h)).differentiableAt
          (by decide)).hasDerivAt
        rwa [← iteratedDeriv_succ] at hd
      have hlin : HasDerivAt (fun τ ↦ ρ * g * Real.sin α * τ) (ρ * g * Real.sin α) s := by
        simpa using (hasDerivAt_id' s).const_mul (ρ * g * Real.sin α)
      have hcomb := (hd1.sub (hd3.const_mul (μ₀ * ℓ ^ 2))).add hlin
      convert hcomb using 1
    · have hs0h : s ∈ Set.Icc (0 : ℝ) h := ⟨le_trans hy.1 hs.1, hs.2⟩
      exact (hode s hs0h).symm
  dsimp only [G] at hGeq
  linarith

end Papers.arxiv_2507_01986
