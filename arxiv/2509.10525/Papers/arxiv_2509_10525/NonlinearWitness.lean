module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Pere, "On the compatibility
   conditions of finite deformations", arXiv:2509.10525 (v1), https://arxiv.org/abs/2509.10525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_10525.LinearizedCompatibility

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Inhomogeneous Warping-Bending Deformation Witness

Non-vacuity and finite-vs-linearized compatibility separation witness on the explicit smooth
3D displacement field `u(x) = ((1/2) x₀ x₁² + x₁ x₂, 0, 0)`:
- Exact coordinate-derivative verification of the displacement gradient `H = ∂u`, second
  derivatives, and third-order partial derivatives `∂³u`.
- Vanishing of the linearized Saint–Venant incompatibility operator `∇ × ∂²A × ∇ = 0` for the
  infinitesimal strain Hessian `∂²A`, contrasted with the strict non-vanishing
  `∇ × ∂²(Hᵀ H) × ∇ ≠ 0` and `∇ × ∂²E × ∇ ≠ 0` of the quadratic and Green–Lagrange strain
  Hessians at `x = 0`.
- Exact vanishing of the nonlinear Christoffel–Riemann curvature
  `riemannOfJet (1, ∂C(0), ∂²C(0)) = 0` through cancellation against the nonzero Christoffel
  symbols `Γ⁰₁₂ = Γ⁰₂₁ = 1`.
-/

public section

namespace Papers.arxiv_2509_10525

open Matrix

/-! ### 5. Non-Vacuous 3D Inhomogeneous Warping-Bending Deformation Witness -/

section NonlinearWitness

/-- Coordinate partial derivative `∂_a f(x)` of `f : (Fin 3 → ℝ) → ℝ` along axis `a : Fin 3`. -/
noncomputable def coordPartial (a : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update x a t)) (x a)

/-- Defining formula for `coordPartial`. -/
theorem coordPartial_def (a : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    coordPartial a f x = deriv (fun t : ℝ ↦ f (Function.update x a t)) (x a) := by
  rfl

private theorem deriv_cubic_poly (a₃ a₂ a₁ a₀ t₀ : ℝ) :
    deriv (fun t : ℝ ↦ a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) t₀ =
      3 * a₃ * t₀ ^ 2 + 2 * a₂ * t₀ + a₁ := by
  have h : HasDerivAt (fun t : ℝ ↦ a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀)
      (a₃ * ((3 : ℕ) * t₀ ^ (3 - 1)) + a₂ * ((2 : ℕ) * t₀ ^ (2 - 1)) + a₁ * 1 + 0) t₀ :=
    (((((hasDerivAt_pow 3 t₀).const_mul a₃).add
      ((hasDerivAt_pow 2 t₀).const_mul a₂)).add
      ((hasDerivAt_id t₀).const_mul a₁)).add
      (hasDerivAt_const t₀ a₀))
  rw [h.deriv]
  ring

private theorem deriv_quartic_poly (a₄ a₃ a₂ a₁ a₀ t₀ : ℝ) :
    deriv (fun t : ℝ ↦ a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) t₀ =
      4 * a₄ * t₀ ^ 3 + 3 * a₃ * t₀ ^ 2 + 2 * a₂ * t₀ + a₁ := by
  have h : HasDerivAt (fun t : ℝ ↦ a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀)
      (a₄ * ((4 : ℕ) * t₀ ^ (4 - 1)) + a₃ * ((3 : ℕ) * t₀ ^ (3 - 1)) +
        a₂ * ((2 : ℕ) * t₀ ^ (2 - 1)) + a₁ * 1 + 0) t₀ :=
    ((((((hasDerivAt_pow 4 t₀).const_mul a₄).add
      ((hasDerivAt_pow 3 t₀).const_mul a₃)).add
      ((hasDerivAt_pow 2 t₀).const_mul a₂)).add
      ((hasDerivAt_id t₀).const_mul a₁)).add
      (hasDerivAt_const t₀ a₀))
  rw [h.deriv]
  ring

/-- Inhomogeneous 3D warping-bending displacement field
`u(x) = ((1/2) x₀ x₁² + x₁ x₂, 0, 0)` on `Fin 3 → ℝ`. -/
noncomputable def warpingDisplacement (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * x 0 * x 1 ^ 2 + x 1 * x 2, 0, 0]

/-- Defining formula for `warpingDisplacement`. -/
theorem warpingDisplacement_def (x : Fin 3 → ℝ) :
    warpingDisplacement x = ![(1 / 2 : ℝ) * x 0 * x 1 ^ 2 + x 1 * x 2, 0, 0] := by
  rfl

/-- Displacement gradient matrix `H(x)_{ij} = ∂_j u_i(x)` of `warpingDisplacement`. -/
noncomputable def warpingDispGrad (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (1 / 2 : ℝ) * x 1 ^ 2
    | 0, 1 => x 0 * x 1 + x 2
    | 0, 2 => x 1
    | _, _ => 0

/-- Defining formula for `warpingDispGrad`. -/
theorem warpingDispGrad_def (x : Fin 3 → ℝ) :
    warpingDispGrad x =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => (1 / 2 : ℝ) * x 1 ^ 2
        | 0, 1 => x 0 * x 1 + x 2
        | 0, 2 => x 1
        | _, _ => 0 := by
  rfl

/-- Exact coordinate-derivative verification `∂_j u_i(x) = H(x)_{ij}` for `warpingDisplacement`
and `warpingDispGrad`. -/
theorem coordPartial_warpingDisplacement (x : Fin 3 → ℝ) (i j : Fin 3) :
    coordPartial j (fun y ↦ warpingDisplacement y i) x = warpingDispGrad x i j := by
  rw [coordPartial_def]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hf : (fun t : ℝ ↦ warpingDisplacement (Function.update x 0 t) 0) =
        fun t : ℝ ↦ 0 * t ^ 3 + 0 * t ^ 2 + ((1 / 2 : ℝ) * x 1 ^ 2) * t + x 1 * x 2 := by
      ext t; simp only [warpingDisplacement_def, Function.update_self, Function.update_of_ne
        (by decide : (1 : Fin 3) ≠ 0), Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Matrix.cons_val_zero]; ring
    rw [congrArg (fun g ↦ deriv g (x 0)) hf, deriv_cubic_poly]
    simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero]; ring
  · have hf : (fun t : ℝ ↦ warpingDisplacement (Function.update x 1 t) 0) =
        fun t : ℝ ↦ 0 * t ^ 3 + ((1 / 2 : ℝ) * x 0) * t ^ 2 + x 2 * t + 0 := by
      ext t; simp only [warpingDisplacement_def, Function.update_self, Function.update_of_ne
        (by decide : (0 : Fin 3) ≠ 1), Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Matrix.cons_val_zero]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_cubic_poly]
    simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDisplacement (Function.update x 2 t) 0) =
        fun t : ℝ ↦ 0 * t ^ 3 + 0 * t ^ 2 + x 1 * t + (1 / 2 : ℝ) * x 0 * x 1 ^ 2 := by
      ext t; simp only [warpingDisplacement_def, Function.update_self, Function.update_of_ne
        (by decide : (0 : Fin 3) ≠ 2), Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Matrix.cons_val_zero]; ring
    rw [congrArg (fun g ↦ deriv g (x 2)) hf, deriv_cubic_poly]
    simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_two]; ring
  all_goals simp [warpingDisplacement_def, warpingDispGrad_def]

/-- `warpingDispGrad` is genuinely non-zero. -/
theorem warpingDispGrad_ne_zero : warpingDispGrad ![0, 1, 0] ≠ 0 := by
  intro h
  have h02 : warpingDispGrad ![0, 1, 0] 0 2 = 0 := by rw [h]; rfl
  norm_num [warpingDispGrad_def] at h02

/-- Constant third-order partial derivative array `dddu b e j i = ∂_b ∂_e ∂_j u_i` of
`warpingDisplacement`, taking value `1` on permutations of `(0, 1, 1)` for `i = 0`. -/
def warpingDispThirdDeriv (b e j i : Fin 3) : ℝ :=
  match i.val, b.val, e.val, j.val with
  | 0, 0, 1, 1 | 0, 1, 0, 1 | 0, 1, 1, 0 => 1
  | _, _, _, _ => 0

/-- Defining formula for `warpingDispThirdDeriv`. -/
theorem warpingDispThirdDeriv_def (b e j i : Fin 3) :
    warpingDispThirdDeriv b e j i =
      match i.val, b.val, e.val, j.val with
      | 0, 0, 1, 1 | 0, 1, 0, 1 | 0, 1, 1, 0 => 1
      | _, _, _, _ => 0 := by
  rfl

private def warpingDispSecondDeriv (x : Fin 3 → ℝ) (e j i : Fin 3) : ℝ :=
  match i.val, e.val, j.val with
  | 0, 1, 0 | 0, 0, 1 => x 1
  | 0, 1, 1 => x 0
  | 0, 2, 1 | 0, 1, 2 => 1
  | _, _, _ => 0

private theorem coordPartial_warpingDispGrad (x : Fin 3 → ℝ) (e j i : Fin 3) :
    coordPartial e (fun y ↦ warpingDispGrad y i j) x = warpingDispSecondDeriv x e j i := by
  rw [coordPartial_def]
  fin_cases i <;> fin_cases e <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp [warpingDispGrad_def, warpingDispSecondDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 0 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 3 + 0 * t ^ 2 + x 1 * t + x 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [congrArg (fun g ↦ deriv g (x 0)) hf, deriv_cubic_poly]
    simp only [warpingDispSecondDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · simp [warpingDispGrad_def, warpingDispSecondDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 0) =
        fun t : ℝ ↦ 0 * t ^ 3 + (1 / 2 : ℝ) * t ^ 2 + 0 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Function.update_self]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_cubic_poly]
    simp only [warpingDispSecondDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 3 + 0 * t ^ 2 + x 0 * t + x 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_cubic_poly]
    simp only [warpingDispSecondDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 2) =
        fun t : ℝ ↦ 0 * t ^ 3 + 0 * t ^ 2 + 1 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_two, Function.update_self]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_cubic_poly]
    simp only [warpingDispSecondDeriv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  · simp [warpingDispGrad_def, warpingDispSecondDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 2 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 3 + 0 * t ^ 2 + 1 * t + x 0 * x 1 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
    rw [congrArg (fun g ↦ deriv g (x 2)) hf, deriv_cubic_poly]
    simp only [warpingDispSecondDeriv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  all_goals simp [warpingDispGrad_def, warpingDispSecondDeriv]

/-- Exact third-order coordinate-derivative verification
`∂_b ∂_e ∂_j u_i(x) = warpingDispThirdDeriv b e j i`. -/
theorem coordPartial3_warpingDisplacement (x : Fin 3 → ℝ) (b e j i : Fin 3) :
    coordPartial b (coordPartial e (coordPartial j (fun y ↦ warpingDisplacement y i))) x =
      warpingDispThirdDeriv b e j i := by
  have h1 : coordPartial j (fun y ↦ warpingDisplacement y i) = fun y ↦ warpingDispGrad y i j := by
    ext y; exact coordPartial_warpingDisplacement y i j
  have h2 : coordPartial e (fun y ↦ warpingDispGrad y i j) =
      fun y ↦ warpingDispSecondDeriv y e j i := by
    ext y; exact coordPartial_warpingDispGrad y e j i
  rw [h1, h2, coordPartial_def]
  have hid : deriv (fun t : ℝ ↦ t) = fun _ ↦ 1 := by
    ext t₀
    have hf : (fun t : ℝ ↦ t) = fun t : ℝ ↦ 0 * t ^ 3 + 0 * t ^ 2 + 1 * t + 0 := by
      ext t; ring
    rw [hf, deriv_cubic_poly]; ring
  fin_cases i <;> fin_cases b <;> fin_cases e <;> fin_cases j <;>
    simp [warpingDispSecondDeriv, warpingDispThirdDeriv_def, hid]

/-- Infinitesimal strain Hessian `ddA b e = ∂_b ∂_e A` of `warpingDisplacement`. -/
noncomputable def warpingLinearStrainHessian : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun b e ↦ Matrix.infinitesimalStrain (Matrix.of fun i j ↦ warpingDispThirdDeriv b e j i)

/-- Defining formula for `warpingLinearStrainHessian`. -/
theorem warpingLinearStrainHessian_def :
    warpingLinearStrainHessian =
      fun b e ↦ Matrix.infinitesimalStrain (Matrix.of fun i j ↦ warpingDispThirdDeriv b e j i) := by
  rfl

/-- The infinitesimal strain Hessian `warpingLinearStrainHessian` is non-zero (`∂₁² A_{00} = 1`). -/
theorem warpingLinearStrainHessian_ne_zero : warpingLinearStrainHessian ≠ 0 := by
  intro h
  have hval : warpingLinearStrainHessian 1 1 0 0 = 0 := by rw [h]; rfl
  norm_num [warpingLinearStrainHessian_def, warpingDispThirdDeriv_def,
    Matrix.infinitesimalStrain_apply] at hval

/-- Despite `warpingLinearStrainHessian ≠ 0`, its Saint–Venant double-curl vanishes identically. -/
theorem incompatibilityCurl_warpingLinearStrainHessian :
    incompatibilityCurl warpingLinearStrainHessian = 0 := by
  rw [warpingLinearStrainHessian_def]
  refine incompatibilityCurl_infinitesimalStrain_eq_zero warpingDispThirdDeriv ?_ ?_
  · intro a b c i
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> rfl
  · intro a b c i
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> rfl

/-- Hessian `ddQuad b e = ∂_b ∂_e (Hᵀ H)|_{x=0}` of the quadratic strain remainder `Hᵀ H` for
`warpingDispGrad` at the origin `x = 0`. -/
def warpingQuadHessian : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun b e ↦ Matrix.of fun c f ↦
    match b.val, e.val, c.val, f.val with
    | 1, 1, 2, 2 => 2
    | 2, 2, 1, 1 => 2
    | 1, 2, 1, 2 | 1, 2, 2, 1 | 2, 1, 1, 2 | 2, 1, 2, 1 => 1
    | _, _, _, _ => 0

/-- Defining formula for `warpingQuadHessian`. -/
theorem warpingQuadHessian_def :
    warpingQuadHessian =
      fun b e ↦ Matrix.of fun c f ↦
        match b.val, e.val, c.val, f.val with
        | 1, 1, 2, 2 => 2
        | 2, 2, 1, 1 => 2
        | 1, 2, 1, 2 | 1, 2, 2, 1 | 2, 1, 1, 2 | 2, 1, 2, 1 => 1
        | _, _, _, _ => 0 := by
  rfl

private theorem warpingQuad_entry (y : Fin 3 → ℝ) (c f : Fin 3) :
    ((warpingDispGrad y)ᵀ * warpingDispGrad y) c f =
      warpingDispGrad y 0 c * warpingDispGrad y 0 f := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  fin_cases c <;> fin_cases f <;> simp [warpingDispGrad_def]

private noncomputable def warpingQuadFirstDeriv (x : Fin 3 → ℝ) (e c f : Fin 3) : ℝ :=
  match e.val, c.val, f.val with
  | 1, 0, 0 => x 1 ^ 3
  | 0, 0, 1 | 0, 1, 0 => (1 / 2 : ℝ) * x 1 ^ 3
  | 1, 0, 1 | 1, 1, 0 => (3 / 2 : ℝ) * x 0 * x 1 ^ 2 + x 1 * x 2
  | 2, 0, 1 | 2, 1, 0 => (1 / 2 : ℝ) * x 1 ^ 2
  | 1, 0, 2 | 1, 2, 0 => (3 / 2 : ℝ) * x 1 ^ 2
  | 0, 1, 1 => 2 * x 1 * (x 0 * x 1 + x 2)
  | 1, 1, 1 => 2 * x 0 * (x 0 * x 1 + x 2)
  | 2, 1, 1 => 2 * (x 0 * x 1 + x 2)
  | 0, 1, 2 | 0, 2, 1 => x 1 ^ 2
  | 1, 1, 2 | 1, 2, 1 => 2 * x 0 * x 1 + x 2
  | 2, 1, 2 | 2, 2, 1 => x 1
  | 1, 2, 2 => 2 * x 1
  | _, _, _ => 0

private theorem coordPartial_warpingQuad (x : Fin 3 → ℝ) (e c f : Fin 3) :
    coordPartial e (fun y ↦ ((warpingDispGrad y)ᵀ * warpingDispGrad y) c f) x =
      warpingQuadFirstDeriv x e c f := by
  have hfun : (fun y ↦ ((warpingDispGrad y)ᵀ * warpingDispGrad y) c f) =
      fun y ↦ warpingDispGrad y 0 c * warpingDispGrad y 0 f := by
    ext y; exact warpingQuad_entry y c f
  rw [hfun, coordPartial_def]
  fin_cases e <;> fin_cases c <;> fin_cases f <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp [warpingDispGrad_def, warpingQuadFirstDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 0 t) 0 0 *
          warpingDispGrad (Function.update x 0 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + ((1 / 2 : ℝ) * x 1 ^ 3) * t +
          (1 / 2 : ℝ) * x 1 ^ 2 * x 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [congrArg (fun g ↦ deriv g (x 0)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · simp [warpingDispGrad_def, warpingQuadFirstDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 0 t) 0 1 *
          warpingDispGrad (Function.update x 0 t) 0 0) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + ((1 / 2 : ℝ) * x 1 ^ 3) * t +
          (1 / 2 : ℝ) * x 1 ^ 2 * x 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [congrArg (fun g ↦ deriv g (x 0)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 0 t) 0 1 *
          warpingDispGrad (Function.update x 0 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + x 1 ^ 2 * t ^ 2 + (2 * x 1 * x 2) * t + x 2 ^ 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [congrArg (fun g ↦ deriv g (x 0)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 0 t) 0 1 *
          warpingDispGrad (Function.update x 0 t) 0 2) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + x 1 ^ 2 * t + x 1 * x 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [congrArg (fun g ↦ deriv g (x 0)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  · simp [warpingDispGrad_def, warpingQuadFirstDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 0 t) 0 2 *
          warpingDispGrad (Function.update x 0 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + x 1 ^ 2 * t + x 1 * x 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [congrArg (fun g ↦ deriv g (x 0)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  · simp [warpingDispGrad_def, warpingQuadFirstDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 0 *
          warpingDispGrad (Function.update x 1 t) 0 0) =
        fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Function.update_self]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 0 *
          warpingDispGrad (Function.update x 1 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + ((1 / 2 : ℝ) * x 0) * t ^ 3 + ((1 / 2 : ℝ) * x 2) * t ^ 2 +
          0 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 0 *
          warpingDispGrad (Function.update x 1 t) 0 2) =
        fun t : ℝ ↦ 0 * t ^ 4 + (1 / 2 : ℝ) * t ^ 3 + 0 * t ^ 2 + 0 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_two, Function.update_self]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 1 *
          warpingDispGrad (Function.update x 1 t) 0 0) =
        fun t : ℝ ↦ 0 * t ^ 4 + ((1 / 2 : ℝ) * x 0) * t ^ 3 + ((1 / 2 : ℝ) * x 2) * t ^ 2 +
          0 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 1 *
          warpingDispGrad (Function.update x 1 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + x 0 ^ 2 * t ^ 2 + (2 * x 0 * x 2) * t + x 2 ^ 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_one]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 1 *
          warpingDispGrad (Function.update x 1 t) 0 2) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + x 0 * t ^ 2 + x 2 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_one, Fin.val_two]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 2 *
          warpingDispGrad (Function.update x 1 t) 0 0) =
        fun t : ℝ ↦ 0 * t ^ 4 + (1 / 2 : ℝ) * t ^ 3 + 0 * t ^ 2 + 0 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_two, Function.update_self]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 2 *
          warpingDispGrad (Function.update x 1 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + x 0 * t ^ 2 + x 2 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_one, Fin.val_two]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 1 t) 0 2 *
          warpingDispGrad (Function.update x 1 t) 0 2) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 1 * t ^ 2 + 0 * t + 0 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_two, Function.update_self]; ring
    rw [congrArg (fun g ↦ deriv g (x 1)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_one, Fin.val_two]; ring
  · simp [warpingDispGrad_def, warpingQuadFirstDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 2 t) 0 0 *
          warpingDispGrad (Function.update x 2 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + ((1 / 2 : ℝ) * x 1 ^ 2) * t +
          (1 / 2 : ℝ) * x 0 * x 1 ^ 3 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
    rw [congrArg (fun g ↦ deriv g (x 2)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  · simp [warpingDispGrad_def, warpingQuadFirstDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 2 t) 0 1 *
          warpingDispGrad (Function.update x 2 t) 0 0) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + ((1 / 2 : ℝ) * x 1 ^ 2) * t +
          (1 / 2 : ℝ) * x 0 * x 1 ^ 3 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
    rw [congrArg (fun g ↦ deriv g (x 2)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 2 t) 0 1 *
          warpingDispGrad (Function.update x 2 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 1 * t ^ 2 + (2 * x 0 * x 1) * t +
          (x 0 * x 1) ^ 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
    rw [congrArg (fun g ↦ deriv g (x 2)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_one, Fin.val_two]; ring
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 2 t) 0 1 *
          warpingDispGrad (Function.update x 2 t) 0 2) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + x 1 * t + x 0 * x 1 ^ 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
    rw [congrArg (fun g ↦ deriv g (x 2)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_one, Fin.val_two]; ring
  · simp [warpingDispGrad_def, warpingQuadFirstDeriv]
  · have hf : (fun t : ℝ ↦ warpingDispGrad (Function.update x 2 t) 0 2 *
          warpingDispGrad (Function.update x 2 t) 0 1) =
        fun t : ℝ ↦ 0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + x 1 * t + x 0 * x 1 ^ 2 := by
      ext t; simp only [warpingDispGrad_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
    rw [congrArg (fun g ↦ deriv g (x 2)) hf, deriv_quartic_poly]
    simp only [warpingQuadFirstDeriv, Fin.isValue, Fin.val_one, Fin.val_two]; ring
  · simp [warpingDispGrad_def, warpingQuadFirstDeriv]

/-- Exact second-order coordinate-derivative verification at `x = 0`:
`∂_b ∂_e ((Hᵀ H)_{cf})|_{x=0} = warpingQuadHessian b e c f`. -/
theorem coordPartial2_warpingQuad_zero (b e c f : Fin 3) :
    coordPartial b (coordPartial e (fun y ↦ ((warpingDispGrad y)ᵀ * warpingDispGrad y) c f)) 0 =
      warpingQuadHessian b e c f := by
  have h1 : coordPartial e (fun y ↦ ((warpingDispGrad y)ᵀ * warpingDispGrad y) c f) =
      fun y ↦ warpingQuadFirstDeriv y e c f := by
    ext y; exact coordPartial_warpingQuad y e c f
  rw [h1, coordPartial_def]
  have hlin (k : ℝ) : deriv (fun t : ℝ ↦ k * t) 0 = k := by
    have hf : (fun t : ℝ ↦ k * t) = fun t : ℝ ↦ 0 * t ^ 3 + 0 * t ^ 2 + k * t + 0 := by
      ext t; ring
    rw [hf, deriv_cubic_poly]; ring
  have hid : deriv (fun t : ℝ ↦ t) 0 = 1 := by
    simpa only [one_mul] using hlin 1
  have hpow2 (k : ℝ) : deriv (fun t : ℝ ↦ k * t ^ 2) 0 = 0 := by
    have hf : (fun t : ℝ ↦ k * t ^ 2) = fun t : ℝ ↦ 0 * t ^ 3 + k * t ^ 2 + 0 * t + 0 := by
      ext t; ring
    rw [hf, deriv_cubic_poly]; ring
  have hpow2_bare : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by
    simpa only [one_mul] using hpow2 1
  have hpow3 (k : ℝ) : deriv (fun t : ℝ ↦ k * t ^ 3) 0 = 0 := by
    have hf : (fun t : ℝ ↦ k * t ^ 3) = fun t : ℝ ↦ k * t ^ 3 + 0 * t ^ 2 + 0 * t + 0 := by
      ext t; ring
    rw [hf, deriv_cubic_poly]; ring
  fin_cases b <;> fin_cases e <;> fin_cases c <;> fin_cases f <;>
    simp [warpingQuadFirstDeriv, warpingQuadHessian_def, hlin, hid, hpow2, hpow2_bare, hpow3]

/-- Exact `(0, 0)` component of the quadratic residual double-curl:
`(∇ × (Hᵀ H) × ∇)_{00} = 2 - 1 - 1 + 2 = 2`. -/
theorem incompatibilityCurl_warpingQuadHessian_00 :
    incompatibilityCurl warpingQuadHessian 0 0 = 2 := by
  rw [incompatibilityCurl_apply_eq_alternating]
  norm_num [warpingQuadHessian_def]

/-- The quadratic strain remainder `Hᵀ H` has non-vanishing `incompatibilityCurl` when `H` is
inhomogeneous, demonstrating that neglecting higher-order terms is essential to recover linear
Saint–Venant compatibility. -/
theorem incompatibilityCurl_warpingQuadHessian_ne_zero :
    incompatibilityCurl warpingQuadHessian ≠ 0 := by
  intro h
  have h00 := incompatibilityCurl_warpingQuadHessian_00
  rw [h] at h00
  norm_num at h00

/-- Full Green–Lagrange strain Hessian `ddE = ddA + (1/2) • ddQuad` of `warpingDisplacement`
at `x = 0`. -/
noncomputable def warpingGreenStVenantHessian : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun b e ↦ warpingLinearStrainHessian b e + (1 / 2 : ℝ) • warpingQuadHessian b e

/-- Defining formula for `warpingGreenStVenantHessian`. -/
theorem warpingGreenStVenantHessian_def :
    warpingGreenStVenantHessian =
      fun b e ↦ warpingLinearStrainHessian b e + (1 / 2 : ℝ) • warpingQuadHessian b e := by
  rfl

/-- The full nonlinear Green–Lagrange strain `E = A + (1/2) Hᵀ H` has `(∇ × E × ∇)_{00} = 1 ≠ 0`
at `x = 0` because the linearized double-curl omits the quadratic Christoffel products. -/
theorem incompatibilityCurl_warpingGreenStVenantHessian_00 :
    incompatibilityCurl warpingGreenStVenantHessian 0 0 = 1 := by
  have hdecomp := incompatibilityCurl_greenStVenant_decomp
    (ddE := warpingGreenStVenantHessian)
    (fun b e ↦ congrFun (congrFun warpingGreenStVenantHessian_def b) e)
  rw [hdecomp, incompatibilityCurl_warpingLinearStrainHessian, zero_add, Matrix.smul_apply,
    incompatibilityCurl_warpingQuadHessian_00, smul_eq_mul]
  norm_num

/-- Non-vanishing of `∇ × E × ∇` for the finite warping-bending deformation prior to dropping
higher-order terms. -/
theorem incompatibilityCurl_warpingGreenStVenantHessian_ne_zero :
    incompatibilityCurl warpingGreenStVenantHessian ≠ 0 := by
  intro h
  have h00 := incompatibilityCurl_warpingGreenStVenantHessian_00
  rw [h] at h00
  norm_num at h00

/-- First-derivative jet `dg k i j = ∂_k C_{ij}(0)` of the right Cauchy–Green metric
`C(x) = (1 + H(x))ᵀ (1 + H(x))` at `x = 0`. -/
def warpingMetricFirstDeriv (k i j : Fin 3) : ℝ :=
  match k.val, i.val, j.val with
  | 1, 0, 2 | 1, 2, 0 => 1
  | 2, 0, 1 | 2, 1, 0 => 1
  | _, _, _ => 0

/-- Defining formula for `warpingMetricFirstDeriv`. -/
theorem warpingMetricFirstDeriv_def (k i j : Fin 3) :
    warpingMetricFirstDeriv k i j =
      match k.val, i.val, j.val with
      | 1, 0, 2 | 1, 2, 0 => 1
      | 2, 0, 1 | 2, 1, 0 => 1
      | _, _, _ => 0 := by
  rfl

/-- Second-derivative jet `ddC b e c f = 2 * ddE b e c f = ∂_b ∂_e C_{cf}(0)` of the right
Cauchy–Green metric at `x = 0`. -/
noncomputable def warpingMetricSecondDeriv (b e c f : Fin 3) : ℝ :=
  2 * warpingGreenStVenantHessian b e c f

/-- Defining formula for `warpingMetricSecondDeriv`. -/
theorem warpingMetricSecondDeriv_def (b e c f : Fin 3) :
    warpingMetricSecondDeriv b e c f = 2 * warpingGreenStVenantHessian b e c f := by
  rfl

private def warpingChristoffel (i j k : Fin 3) : ℝ :=
  match k.val, i.val, j.val with
  | 0, 1, 2 | 0, 2, 1 => 1
  | _, _, _ => 0

private theorem warpingChristoffel_one (i j : Fin 3) : warpingChristoffel i j 1 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem warpingChristoffel_two (i j : Fin 3) : warpingChristoffel i j 2 = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem warpingChristoffel_zero_mid (i k : Fin 3) : warpingChristoffel i 0 k = 0 := by
  fin_cases i <;> fin_cases k <;> rfl

private theorem inv_one_matrix3 : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private theorem christoffelOfJet_warping (i j k : Fin 3) :
    TauCeti.Manifold.christoffelOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
      warpingMetricFirstDeriv i j k = warpingChristoffel i j k := by
  rw [TauCeti.Manifold.christoffelOfJet_def, inv_one_matrix3]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_three, Matrix.one_apply, warpingMetricFirstDeriv_def,
      warpingChristoffel]

private theorem warpingQuadHessian_apply (b e c f : Fin 3) :
    warpingQuadHessian b e c f =
      match b.val, e.val, c.val, f.val with
      | 1, 1, 2, 2 => 2
      | 2, 2, 1, 1 => 2
      | 1, 2, 1, 2 | 1, 2, 2, 1 | 2, 1, 1, 2 | 2, 1, 2, 1 => 1
      | _, _, _, _ => 0 := by
  rw [warpingQuadHessian_def]
  rfl

private theorem warpingMetricSecondDeriv_eq (b e c f : Fin 3) :
    warpingMetricSecondDeriv b e c f =
      warpingDispThirdDeriv b e f c + warpingDispThirdDeriv b e c f +
        warpingQuadHessian b e c f := by
  simp only [warpingMetricSecondDeriv_def, warpingGreenStVenantHessian_def,
    warpingLinearStrainHessian_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.infinitesimalStrain_apply, Matrix.of_apply, smul_eq_mul]
  ring

private theorem christoffelDerivOfJet_warping (a b c d : Fin 3) :
    TauCeti.Manifold.christoffelDerivOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
      warpingMetricFirstDeriv warpingMetricSecondDeriv a b c d =
      (2⁻¹ : ℝ) *
        (warpingMetricSecondDeriv a b c d + warpingMetricSecondDeriv a c b d -
          warpingMetricSecondDeriv a d b c) -
        warpingMetricFirstDeriv a 0 d * warpingChristoffel b c 0 := by
  rw [TauCeti.Manifold.christoffelDerivOfJet_def, inv_one_matrix3]
  simp [christoffelOfJet_warping, Matrix.one_apply, Fin.sum_univ_three,
    warpingChristoffel_one, warpingChristoffel_two]

private theorem riemannOfJet_warping_expand (p i l m : Fin 3) :
    TauCeti.Manifold.riemannOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
      warpingMetricFirstDeriv warpingMetricSecondDeriv p i l m =
      TauCeti.Manifold.christoffelDerivOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
        warpingMetricFirstDeriv warpingMetricSecondDeriv p i l m -
      TauCeti.Manifold.christoffelDerivOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
        warpingMetricFirstDeriv warpingMetricSecondDeriv i p l m := by
  have hquad_zero :
      (∑ q : Fin 3,
        (TauCeti.Manifold.christoffelOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
            warpingMetricFirstDeriv i l q *
          TauCeti.Manifold.christoffelOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
            warpingMetricFirstDeriv p q m -
        TauCeti.Manifold.christoffelOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
            warpingMetricFirstDeriv p l q *
          TauCeti.Manifold.christoffelOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
            warpingMetricFirstDeriv i q m)) = 0 := by
    simp [christoffelOfJet_warping, Fin.sum_univ_three, warpingChristoffel_zero_mid,
      warpingChristoffel_one, warpingChristoffel_two]
  rw [TauCeti.Manifold.riemannOfJet_def, hquad_zero, add_zero]

private theorem riemannOfJet_warping_swap (p i l m : Fin 3) :
    TauCeti.Manifold.riemannOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
      warpingMetricFirstDeriv warpingMetricSecondDeriv p i l m =
      -TauCeti.Manifold.riemannOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
        warpingMetricFirstDeriv warpingMetricSecondDeriv i p l m := by
  rw [riemannOfJet_warping_expand, riemannOfJet_warping_expand, neg_sub]

private theorem riemannOfJet_warping_01 (l m : Fin 3) :
    TauCeti.Manifold.riemannOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
      warpingMetricFirstDeriv warpingMetricSecondDeriv 0 1 l m = 0 := by
  rw [riemannOfJet_warping_expand, christoffelDerivOfJet_warping, christoffelDerivOfJet_warping]
  simp only [warpingMetricSecondDeriv_eq, warpingQuadHessian_apply]
  fin_cases l <;> fin_cases m <;>
    norm_num [warpingDispThirdDeriv_def, warpingMetricFirstDeriv_def, warpingChristoffel]

private theorem riemannOfJet_warping_02 (l m : Fin 3) :
    TauCeti.Manifold.riemannOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
      warpingMetricFirstDeriv warpingMetricSecondDeriv 0 2 l m = 0 := by
  rw [riemannOfJet_warping_expand, christoffelDerivOfJet_warping, christoffelDerivOfJet_warping]
  simp only [warpingMetricSecondDeriv_eq, warpingQuadHessian_apply]
  fin_cases l <;> fin_cases m <;>
    norm_num [warpingDispThirdDeriv_def, warpingMetricFirstDeriv_def, warpingChristoffel]

private theorem riemannOfJet_warping_12 (l m : Fin 3) :
    TauCeti.Manifold.riemannOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
      warpingMetricFirstDeriv warpingMetricSecondDeriv 1 2 l m = 0 := by
  rw [riemannOfJet_warping_expand, christoffelDerivOfJet_warping, christoffelDerivOfJet_warping]
  simp only [warpingMetricSecondDeriv_eq, warpingQuadHessian_apply]
  fin_cases l <;> fin_cases m <;>
    norm_num [warpingDispThirdDeriv_def, warpingMetricFirstDeriv_def, warpingChristoffel]

/-- Although the linearized double-curl of the deformed Cauchy–Green metric is non-zero, the exact
nonlinear Christoffel–Riemann curvature `TauCeti.Manifold.riemannOfJet` of `(1, ∂C(0), ∂²C(0))`
vanishes identically in all components because the nonzero Christoffel symbols `Γ⁰₁₂ = Γ⁰₂₁ = 1`
cancel the quadratic strain residual. -/
theorem riemannOfJet_warpingMetric_eq_zero (p i l m : Fin 3) :
    TauCeti.Manifold.riemannOfJet (1 : Matrix (Fin 3) (Fin 3) ℝ)
      warpingMetricFirstDeriv warpingMetricSecondDeriv p i l m = 0 := by
  fin_cases p <;> fin_cases i
  · rw [riemannOfJet_warping_expand, sub_self]
  · exact riemannOfJet_warping_01 l m
  · exact riemannOfJet_warping_02 l m
  · rw [riemannOfJet_warping_swap]; exact neg_eq_zero.mpr (riemannOfJet_warping_01 l m)
  · rw [riemannOfJet_warping_expand, sub_self]
  · exact riemannOfJet_warping_12 l m
  · rw [riemannOfJet_warping_swap]; exact neg_eq_zero.mpr (riemannOfJet_warping_02 l m)
  · rw [riemannOfJet_warping_swap]; exact neg_eq_zero.mpr (riemannOfJet_warping_12 l m)
  · rw [riemannOfJet_warping_expand, sub_self]

end NonlinearWitness

end Papers.arxiv_2509_10525
