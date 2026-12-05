module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.LinearizedMHD

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two-Dimensional Tangential Reduction and Exponentially Damped Linearized MHD

This module formalizes the $x_2$-independent two-dimensional reduction of the linearized
compressible MHD system and second-order pressure-magnetic wave-jump system (`(2.10)`–`(2.12)`),
together with the exponentially damped $e^{-\gamma t}$-conjugated system (`(3.5*)`–`(3.6*)`), from
Subsection 2.1 of Binqiang Xie, Yueyang Feng, and Ying Zhang, *"The stability of current vortex
sheets with transverse magnetic field"*, `arXiv:2504.18303v1`, under standard Lean axioms.

## Main declarations

- **Transverse $x_2$-independence and lifting constructors**:
  `IsX2IndependentFront`, `IsX2IndependentScalar`, `IsX2IndependentVec`,
  `tangentialPartial_one_of_isX2IndependentFront`,
  `tangentialPartial_one_iter2_of_isX2IndependentFront`,
  `partialDeriv_one_of_isX2IndependentScalar`,
  `partialDeriv_one_iter2_of_isX2IndependentScalar`,
  `spatialLaplacian_eq_xz_of_isX2IndependentScalar`,
  `partialDeriv_one_of_isX2IndependentVec`, `spatialDiv_eq_of_isX2IndependentVec`,
  `liftFront1D`, `tangentialPartial_zero_liftFront1D`, `liftScalar2D`,
  `partialDeriv_zero_liftScalar2D`, `partialDeriv_two_liftScalar2D`,
  `partialDeriv3_liftScalar2D`, `liftVec2D`.
- **Two-dimensional reduced linearized MHD and wave-jump systems (`(2.10)`–`(2.12)`)**:
  `IsLinearizedMHDBulk2D`, `SatisfiesLinearizedJump2D`, `SatisfiesLinearizedFrontEq2D`,
  `IsLinearizedWaveJump2D`, `isLinearizedMHDBulk3D_iff_2d_of_x2Independent`,
  `satisfiesLinearizedJump3D_iff_2d_of_x2Independent`,
  `satisfiesLinearizedFrontEq3D_iff_2d_of_x2Independent`,
  `isLinearizedWaveJump3D_iff_2d_of_x2Independent`, `linearized_front_and_wave_jump_2d`.
- **Exponentially damped two-dimensional wave-jump system (`(3.5*)`–`(3.6*)`)**:
  `dampedTimeOp`, `dampedConvectiveOp`, `SatisfiesDampedFrontEq2D`, `IsDampedWaveJump2D`,
  `dampedTimeOp_exp_neg_mul`, `dampedTimeOp_iter2_exp_neg_mul`,
  `dampedConvectiveOp_exp_neg_mul`, `dampedConvectiveOp_iter2_exp_neg_mul`,
  `dampedFrontEq2D_iff_undamped`, `dampedWaveJump2D_iff_undamped`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Subsection 2.1, $x_2$-independent reduction and Equations `(2.10)`–`(2.12)` (lines 623–650):
  `IsX2IndependentFront`, `IsX2IndependentScalar`, `IsX2IndependentVec`,
  `IsLinearizedMHDBulk2D`, `SatisfiesLinearizedJump2D`, `SatisfiesLinearizedFrontEq2D`,
  `IsLinearizedWaveJump2D`, `isLinearizedMHDBulk3D_iff_2d_of_x2Independent`,
  `satisfiesLinearizedJump3D_iff_2d_of_x2Independent`,
  `satisfiesLinearizedFrontEq3D_iff_2d_of_x2Independent`,
  `isLinearizedWaveJump3D_iff_2d_of_x2Independent`, `linearized_front_and_wave_jump_2d`.
- Subsection 2.1, exponential time-damping substitution $\tilde{\varphi} = e^{-\gamma t} \varphi$
  and Equations `(3.5*)`–`(3.6*)` (lines 654–670):
  `dampedTimeOp`, `dampedConvectiveOp`, `SatisfiesDampedFrontEq2D`, `IsDampedWaveJump2D`,
  `dampedTimeOp_exp_neg_mul`, `dampedTimeOp_iter2_exp_neg_mul`,
  `dampedConvectiveOp_exp_neg_mul`, `dampedConvectiveOp_iter2_exp_neg_mul`,
  `dampedFrontEq2D_iff_undamped`, `dampedWaveJump2D_iff_undamped`.

## Formalization Notes

In Equation `(3.6*)` (`main.tex` line 667), the fourth line prints
$[c^2 \partial_2 \tilde{h} + \dot{\varrho}^{-1} \dot{B}_2 \partial_3 \tilde{B}_2] =
-4 \dot{v}_1^+ (\gamma + \partial_t) \partial_1 \tilde{f}$ on $\Gamma$, with $\partial_2 \tilde{h}$
in place of the normal derivative $\partial_3 \tilde{h}$. Comparing with Equations `(2.8)` (line
616), `(2.12)` (line 647), and the Fourier-transformed jump condition `(4.2*)` (line 848), and
noting that $\partial_2 \tilde{h} = 0$ on $x_2$-independent fields, $\partial_2 \tilde{h}$ is a
subscript typo for $\partial_3 \tilde{h}$. `IsDampedWaveJump2D` uses the intended normal derivative
`partialDeriv3 (hTildePos t) x` and `partialDeriv3 (hTildeNeg t) x`, under which
`dampedWaveJump2D_iff_undamped` holds as an exact equivalence.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Set
open scoped ContDiff Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Transverse Independence, Vanishing Derivatives, and Lifting Constructors -/

/-- Independence of an interface front profile $f(t, x_1, x_2)$ from the second tangential
coordinate $x_2$. -/
def IsX2IndependentFront (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t x₀ x₁ y₁, f t (vec2 x₀ x₁) = f t (vec2 x₀ y₁)

lemma isX2IndependentFront_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsX2IndependentFront f ↔ ∀ t x₀ x₁ y₁, f t (vec2 x₀ x₁) = f t (vec2 x₀ y₁) := by
  unfold IsX2IndependentFront; rfl

@[simp, grind =]
lemma isX2IndependentFront_iff (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsX2IndependentFront f ↔ ∀ t x₀ x₁ y₁, f t (vec2 x₀ x₁) = f t (vec2 x₀ y₁) :=
  isX2IndependentFront_def f

/-- Vanishing of the transverse tangential partial derivative $\partial_2 f$ for an
$x_2$-independent front profile. -/
theorem tangentialPartial_one_of_isX2IndependentFront
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsX2IndependentFront f) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    tangentialPartial 1 (f t) x' = 0 := by
  rw [isX2IndependentFront_iff] at hf
  have hconst : (fun s : ℝ ↦ f t (x' + s • EuclideanSpace.single 1 1)) = fun _ ↦ f t x' := by
    ext s
    have hv : x' + s • EuclideanSpace.single 1 (1 : ℝ) = vec2 (x' 0) (x' 1 + s) := by
      ext i; fin_cases i <;> simp
    rw [hv, hf t (x' 0) (x' 1 + s) (x' 1), vec2_coords]
  rw [tangentialPartial_def, hconst, deriv_const]

/-- Vanishing of the second-order transverse tangential derivative $\partial_{22}^2 f$ for an
$x_2$-independent front profile. -/
theorem tangentialPartial_one_iter2_of_isX2IndependentFront
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsX2IndependentFront f) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    tangentialPartial 1 (tangentialPartial 1 (f t)) x' = 0 := by
  have hz : tangentialPartial 1 (f t) = 0 :=
    funext fun y' ↦ tangentialPartial_one_of_isX2IndependentFront hf t y'
  rw [hz, tangentialPartial_def]
  exact deriv_const 0 (0 : ℝ)

/-- Independence of a space-time scalar field $\varphi(t, x_1, x_2, x_3)$ from $x_2$. -/
def IsX2IndependentScalar (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ t x₀ x₁ y₁ x₂, φ t (vec3 x₀ x₁ x₂) = φ t (vec3 x₀ y₁ x₂)

lemma isX2IndependentScalar_def (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsX2IndependentScalar φ ↔
      ∀ t x₀ x₁ y₁ x₂, φ t (vec3 x₀ x₁ x₂) = φ t (vec3 x₀ y₁ x₂) := by
  unfold IsX2IndependentScalar; rfl

@[simp, grind =]
lemma isX2IndependentScalar_iff (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsX2IndependentScalar φ ↔
      ∀ t x₀ x₁ y₁ x₂, φ t (vec3 x₀ x₁ x₂) = φ t (vec3 x₀ y₁ x₂) :=
  isX2IndependentScalar_def φ

/-- Vanishing of $\partial_2 \varphi$ for an $x_2$-independent scalar field. -/
theorem partialDeriv_one_of_isX2IndependentScalar
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : IsX2IndependentScalar φ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 1 (φ t) x = 0 := by
  rw [isX2IndependentScalar_iff] at hφ
  have hconst : (fun s : ℝ ↦ φ t (x + s • EuclideanSpace.single 1 1)) = fun _ ↦ φ t x := by
    ext s
    have hv : x + s • EuclideanSpace.single 1 (1 : ℝ) = vec3 (x 0) (x 1 + s) (x 2) := by
      ext i; fin_cases i <;> simp
    rw [hv, hφ t (x 0) (x 1 + s) (x 1) (x 2), vec3_coords]
  rw [partialDeriv_def, hconst, deriv_const]

/-- Vanishing of $\partial_{22}^2 \varphi$ for an $x_2$-independent scalar field. -/
theorem partialDeriv_one_iter2_of_isX2IndependentScalar
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : IsX2IndependentScalar φ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 1 (partialDeriv 1 (φ t)) x = 0 := by
  have hz : partialDeriv 1 (φ t) = 0 :=
    funext fun y ↦ partialDeriv_one_of_isX2IndependentScalar hφ t y
  rw [hz, partialDeriv_def]
  exact deriv_const 0 (0 : ℝ)

/-- Reduction of the three-dimensional spatial Laplacian to $(\partial_{11}^2 + \partial_{33}^2)$
on $x_2$-independent scalar fields. -/
theorem spatialLaplacian_eq_xz_of_isX2IndependentScalar
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : IsX2IndependentScalar φ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian (φ t) x = spatialLaplacian_xz (φ t) x := by
  rw [spatialLaplacian_apply, spatialLaplacian_xz_apply, Fin.sum_univ_three,
    partialDeriv_one_iter2_of_isX2IndependentScalar hφ]
  ring

/-- Independence of a space-time vector field $V(t, x_1, x_2, x_3)$ from $x_2$. -/
def IsX2IndependentVec
    (V : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t x₀ x₁ y₁ x₂, V t (vec3 x₀ x₁ x₂) = V t (vec3 x₀ y₁ x₂)

lemma isX2IndependentVec_def
    (V : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsX2IndependentVec V ↔
      ∀ t x₀ x₁ y₁ x₂, V t (vec3 x₀ x₁ x₂) = V t (vec3 x₀ y₁ x₂) := by
  unfold IsX2IndependentVec; rfl

@[simp, grind =]
lemma isX2IndependentVec_iff
    (V : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsX2IndependentVec V ↔
      ∀ t x₀ x₁ y₁ x₂, V t (vec3 x₀ x₁ x₂) = V t (vec3 x₀ y₁ x₂) :=
  isX2IndependentVec_def V

/-- Coordinatewise $x_2$-independence of an $x_2$-independent vector field. -/
theorem IsX2IndependentVec.coord
    {V : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV : IsX2IndependentVec V) (i : Fin 3) :
    IsX2IndependentScalar fun t x ↦ V t x i := by
  rw [isX2IndependentScalar_iff]
  rw [isX2IndependentVec_iff] at hV
  intro t x₀ x₁ y₁ x₂
  exact congr_arg (fun u : E3 ↦ u i) (hV t x₀ x₁ y₁ x₂)

/-- Characterization of `IsX2IndependentVec` via scalar $x_2$-independence of all coordinates. -/
theorem isX2IndependentVec_iff_coord
    (V : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsX2IndependentVec V ↔ ∀ i : Fin 3, IsX2IndependentScalar fun t x ↦ V t x i := by
  refine ⟨fun hV i ↦ hV.coord i, fun h ↦ ?_⟩
  rw [isX2IndependentVec_iff]
  intro t x₀ x₁ y₁ x₂
  ext i
  exact (isX2IndependentScalar_iff _).mp (h i) t x₀ x₁ y₁ x₂

/-- Vanishing of $\partial_2 V$ for an $x_2$-independent spatial vector field. -/
theorem partialDeriv_one_of_isX2IndependentVec
    {V : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV : IsX2IndependentVec V) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 1 (V t) x = 0 := by
  rw [isX2IndependentVec_iff] at hV
  have hconst : (fun s : ℝ ↦ V t (x + s • EuclideanSpace.single 1 1)) = fun _ ↦ V t x := by
    ext s i
    have hv : x + s • EuclideanSpace.single 1 (1 : ℝ) = vec3 (x 0) (x 1 + s) (x 2) := by
      ext j; fin_cases j <;> simp
    rw [hv, hV t (x 0) (x 1 + s) (x 1) (x 2), vec3_coords]
  rw [partialDeriv_def, hconst, deriv_const]

/-- Reduction of spatial divergence to $\partial_1 V_1 + \partial_3 V_3$ for differentiable
$x_2$-independent vector fields. -/
theorem spatialDiv_eq_of_isX2IndependentVec
    {V : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV : IsX2IndependentVec V) {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hVt : DifferentiableAt ℝ (V t) x) :
    spatialDiv (V t) x =
      partialDeriv 0 (fun y ↦ V t y 0) x + partialDeriv 2 (fun y ↦ V t y 2) x := by
  have hcoord : ∀ i : Fin 3,
      fderiv ℝ (V t) x (EuclideanSpace.single i 1) i =
        partialDeriv i (fun y ↦ V t y i) x := fun i ↦ by
    have hi : HasFDerivAt (fun y ↦ V t y i) ((EuclideanSpace.proj i).comp (fderiv ℝ (V t) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hVt.hasFDerivAt
    rw [partialDeriv_eq_fderiv hi.differentiableAt, hi.fderiv]
    rfl
  rw [spatialDiv_apply, Fin.sum_univ_three, hcoord 0, hcoord 1, hcoord 2,
    partialDeriv_one_of_isX2IndependentScalar (hV.coord 1) t x]
  ring

/-- Canonical lift of a one-dimensional tangential profile $f_0(t, x_1)$ to an $x_2$-independent
front on $\mathbb{R} \times \mathbb{R}^2$. -/
def liftFront1D (f₀ : ℝ → ℝ → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f₀ t (x' 0)

lemma liftFront1D_def (f₀ : ℝ → ℝ → ℝ) :
    liftFront1D f₀ = fun t x' ↦ f₀ t (x' 0) := by
  unfold liftFront1D; rfl

@[simp, grind =]
lemma liftFront1D_apply (f₀ : ℝ → ℝ → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    liftFront1D f₀ t x' = f₀ t (x' 0) := by
  rw [liftFront1D_def]

/-- Every lifted one-dimensional front `liftFront1D f₀` satisfies `IsX2IndependentFront`. -/
theorem isX2IndependentFront_liftFront1D (f₀ : ℝ → ℝ → ℝ) :
    IsX2IndependentFront (liftFront1D f₀) := by
  rw [isX2IndependentFront_iff]
  intro t x₀ x₁ y₁
  simp

/-- Smoothness preservation of `liftFront1D` on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem contDiff_uncurry_liftFront1D {n : WithTop ℕ∞} {f₀ : ℝ → ℝ → ℝ}
    (hf₀ : ContDiff ℝ n (Function.uncurry f₀)) :
    ContDiff ℝ n (Function.uncurry (liftFront1D f₀)) := by
  have heq : Function.uncurry (liftFront1D f₀) =
      Function.uncurry f₀ ∘ fun p : ℝ × E2 ↦ (p.1, p.2 0) := by
    ext ⟨t, x'⟩; simp
  rw [heq]
  exact hf₀.comp (contDiff_fst.prodMk ((contDiff_piLp_apply 2).comp contDiff_snd))

/-- First tangential derivative of `liftFront1D f₀` agrees with the one-variable derivative in
$x_1$. -/
@[simp]
theorem tangentialPartial_zero_liftFront1D (f₀ : ℝ → ℝ → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    tangentialPartial 0 (liftFront1D f₀ t) x' = deriv (f₀ t) (x' 0) := by
  have hfn : (fun s : ℝ ↦ liftFront1D f₀ t (x' + s • EuclideanSpace.single 0 1)) =
      fun s : ℝ ↦ f₀ t (x' 0 + s) := by
    ext s; simp
  rw [tangentialPartial_def, hfn, deriv_comp_const_add, add_zero]

/-- Canonical lift of a two-dimensional $(t, x_1, x_3)$ scalar profile to an $x_2$-independent
scalar field on $\mathbb{R} \times \mathbb{R}^3$. -/
def liftScalar2D (φ₀ : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  φ₀ t (x 0) (x 2)

lemma liftScalar2D_def (φ₀ : ℝ → ℝ → ℝ → ℝ) :
    liftScalar2D φ₀ = fun t x ↦ φ₀ t (x 0) (x 2) := by
  unfold liftScalar2D; rfl

@[simp, grind =]
lemma liftScalar2D_apply (φ₀ : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    liftScalar2D φ₀ t x = φ₀ t (x 0) (x 2) := by
  rw [liftScalar2D_def]

/-- Every lifted two-dimensional scalar field `liftScalar2D φ₀` satisfies
`IsX2IndependentScalar`. -/
theorem isX2IndependentScalar_liftScalar2D (φ₀ : ℝ → ℝ → ℝ → ℝ) :
    IsX2IndependentScalar (liftScalar2D φ₀) := by
  rw [isX2IndependentScalar_iff]
  intro t x₀ x₁ y₁ x₂
  simp

/-- Smoothness preservation of `liftScalar2D` on $\mathbb{R} \times \mathbb{R}^3$. -/
theorem contDiff_uncurry_liftScalar2D {n : WithTop ℕ∞} {φ₀ : ℝ → ℝ → ℝ → ℝ}
    (hφ₀ : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ φ₀ p.1 p.2.1 p.2.2)) :
    ContDiff ℝ n (Function.uncurry (liftScalar2D φ₀)) := by
  have heq : Function.uncurry (liftScalar2D φ₀) =
      (fun p : ℝ × ℝ × ℝ ↦ φ₀ p.1 p.2.1 p.2.2) ∘ fun q : ℝ × E3 ↦ (q.1, q.2 0, q.2 2) := by
    ext ⟨t, x⟩; simp
  rw [heq]
  exact hφ₀.comp (contDiff_fst.prodMk
    (((contDiff_piLp_apply 2).comp contDiff_snd).prodMk
      ((contDiff_piLp_apply 2).comp contDiff_snd)))

/-- Streamwise partial derivative $\partial_1$ of `liftScalar2D φ₀`. -/
@[simp]
theorem partialDeriv_zero_liftScalar2D (φ₀ : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 0 (liftScalar2D φ₀ t) x = deriv (fun s ↦ φ₀ t s (x 2)) (x 0) := by
  have hfn : (fun s : ℝ ↦ liftScalar2D φ₀ t (x + s • EuclideanSpace.single 0 1)) =
      fun s : ℝ ↦ φ₀ t (x 0 + s) (x 2) := by
    ext s; simp
  rw [partialDeriv_def, hfn, deriv_comp_const_add (a := x 0) (f := fun r ↦ φ₀ t r (x 2)), add_zero]

/-- Third-coordinate partial derivative $\partial_3$ of `liftScalar2D φ₀` via `partialDeriv 2`. -/
@[simp]
theorem partialDeriv_two_liftScalar2D (φ₀ : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 2 (liftScalar2D φ₀ t) x = deriv (φ₀ t (x 0)) (x 2) := by
  have hfn : (fun s : ℝ ↦ liftScalar2D φ₀ t (x + s • EuclideanSpace.single 2 1)) =
      fun s : ℝ ↦ φ₀ t (x 0) (x 2 + s) := by
    ext s; simp
  rw [partialDeriv_def, hfn, deriv_comp_const_add, add_zero]

/-- Normal partial derivative $\partial_3$ of `liftScalar2D φ₀`. -/
theorem partialDeriv3_liftScalar2D (φ₀ : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv3 (liftScalar2D φ₀ t) x = deriv (φ₀ t (x 0)) (x 2) := by
  rw [partialDeriv3_apply, partialDeriv_two_liftScalar2D]

/-- Canonical lift of a two-dimensional $(t, x_1, x_3)$ vector profile to an $x_2$-independent
vector field on $\mathbb{R} \times \mathbb{R}^3$. -/
def liftVec2D (V₀ : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  V₀ t (x 0) (x 2)

lemma liftVec2D_def (V₀ : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    liftVec2D V₀ = fun t x ↦ V₀ t (x 0) (x 2) := by
  unfold liftVec2D; rfl

@[simp, grind =]
lemma liftVec2D_apply (V₀ : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    liftVec2D V₀ t x = V₀ t (x 0) (x 2) := by
  rw [liftVec2D_def]

/-- Every lifted two-dimensional vector field `liftVec2D V₀` satisfies `IsX2IndependentVec`. -/
theorem isX2IndependentVec_liftVec2D (V₀ : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsX2IndependentVec (liftVec2D V₀) := by
  rw [isX2IndependentVec_iff]
  intro t x₀ x₁ y₁ x₂
  simp

/-- Smoothness preservation of `liftVec2D` on $\mathbb{R} \times \mathbb{R}^3$. -/
theorem contDiff_uncurry_liftVec2D {n : WithTop ℕ∞}
    {V₀ : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hV₀ : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ V₀ p.1 p.2.1 p.2.2)) :
    ContDiff ℝ n (Function.uncurry (liftVec2D V₀)) := by
  have heq : Function.uncurry (liftVec2D V₀) =
      (fun p : ℝ × ℝ × ℝ ↦ V₀ p.1 p.2.1 p.2.2) ∘ fun q : ℝ × E3 ↦ (q.1, q.2 0, q.2 2) := by
    ext ⟨t, x⟩ i; simp
  rw [heq]
  exact hV₀.comp (contDiff_fst.prodMk
    (((contDiff_piLp_apply 2).comp contDiff_snd).prodMk
      ((contDiff_piLp_apply 2).comp contDiff_snd)))

/-! ### 2. Two-Dimensional Reduced Linearized MHD and Wave-Jump Systems -/

/-- Interior constant-coefficient two-dimensional reduced linearized MHD equations on $I \times U$
around background velocity $(\dot{v}_1, 0, 0)$ and transverse magnetic field $(0, \dot{B}_2, 0)$. -/
def IsLinearizedMHDBulk2D (cfg : RectilinearConfig) (v₁ B₂ : ℝ) (I : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U,
    linearConvectiveOp v₁ h t x + spatialDiv (v t) x = 0 ∧
    linearConvectiveOp v₁ v t x + cfg.c ^ 2 • spatialGrad (h t) x +
      (B₂ / cfg.ρ₀) • spatialGrad (fun y ↦ B t y 1) x = 0 ∧
    linearConvectiveOp v₁ B t x + spatialDiv (v t) x • vec3 0 B₂ 0 = 0 ∧
    spatialDiv (B t) x = 0

lemma isLinearizedMHDBulk2D_def (cfg : RectilinearConfig) (v₁ B₂ : ℝ) (I : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsLinearizedMHDBulk2D cfg v₁ B₂ I U h v B ↔
      ∀ t ∈ I, ∀ x ∈ U,
        linearConvectiveOp v₁ h t x + spatialDiv (v t) x = 0 ∧
        linearConvectiveOp v₁ v t x + cfg.c ^ 2 • spatialGrad (h t) x +
          (B₂ / cfg.ρ₀) • spatialGrad (fun y ↦ B t y 1) x = 0 ∧
        linearConvectiveOp v₁ B t x + spatialDiv (v t) x • vec3 0 B₂ 0 = 0 ∧
        spatialDiv (B t) x = 0 := by
  unfold IsLinearizedMHDBulk2D; rfl

@[simp, grind =]
lemma isLinearizedMHDBulk2D_iff (cfg : RectilinearConfig) (v₁ B₂ : ℝ) (I : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsLinearizedMHDBulk2D cfg v₁ B₂ I U h v B ↔
      ∀ t ∈ I, ∀ x ∈ U,
        linearConvectiveOp v₁ h t x + spatialDiv (v t) x = 0 ∧
        linearConvectiveOp v₁ v t x + cfg.c ^ 2 • spatialGrad (h t) x +
          (B₂ / cfg.ρ₀) • spatialGrad (fun y ↦ B t y 1) x = 0 ∧
        linearConvectiveOp v₁ B t x + spatialDiv (v t) x • vec3 0 B₂ 0 = 0 ∧
        spatialDiv (B t) x = 0 :=
  isLinearizedMHDBulk2D_def cfg v₁ B₂ I U h v B

/-- Two-dimensional reduced linearized kinematic and Rankine–Hugoniot/Kelvin–Helmholtz boundary
conditions on `flatInterface` with vanishing normal magnetic perturbation $B_3^\pm = 0$. -/
def SatisfiesLinearizedJump2D (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ flatInterface,
    let x' := tangentialProj x
    deriv (fun s ↦ f s x') t = vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
    deriv (fun s ↦ f s x') t = vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) x' ∧
    interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1)
      (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1) = 0 ∧
    interfaceJump (vPos t x 2) (vNeg t x 2) = 2 * cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
    BPos t x 2 = 0 ∧
    BNeg t x 2 = 0

lemma satisfiesLinearizedJump2D_def (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedJump2D cfg f t hPos hNeg vPos vNeg BPos BNeg ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        deriv (fun s ↦ f s x') t = vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
        deriv (fun s ↦ f s x') t = vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) x' ∧
        interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1)
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1) = 0 ∧
        interfaceJump (vPos t x 2) (vNeg t x 2) = 2 * cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
        BPos t x 2 = 0 ∧
        BNeg t x 2 = 0 := by
  unfold SatisfiesLinearizedJump2D; rfl

@[simp, grind =]
lemma satisfiesLinearizedJump2D_iff (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedJump2D cfg f t hPos hNeg vPos vNeg BPos BNeg ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        deriv (fun s ↦ f s x') t = vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
        deriv (fun s ↦ f s x') t = vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) x' ∧
        interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1)
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1) = 0 ∧
        interfaceJump (vPos t x 2) (vNeg t x 2) = 2 * cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
        BPos t x 2 = 0 ∧
        BNeg t x 2 = 0 :=
  satisfiesLinearizedJump2D_def cfg f t hPos hNeg vPos vNeg BPos BNeg

/-- Second-order two-dimensional reduced linearized front evolution equation on `flatInterface`. -/
def SatisfiesLinearizedFrontEq2D (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg B₂PosField B₂NegField : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ x ∈ flatInterface,
    let x' := tangentialProj x
    deriv (deriv fun s ↦ f s x') t +
      cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) x' +
      (1 / 2 : ℝ) * cfg.c ^ 2 * (partialDeriv3 (hPos t) x + partialDeriv3 (hNeg t) x) +
      (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (B₂PosField t) x +
        (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (B₂NegField t) x) = 0

lemma satisfiesLinearizedFrontEq2D_def (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg B₂PosField B₂NegField : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesLinearizedFrontEq2D cfg f t hPos hNeg B₂PosField B₂NegField ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        deriv (deriv fun s ↦ f s x') t +
          cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) x' +
          (1 / 2 : ℝ) * cfg.c ^ 2 * (partialDeriv3 (hPos t) x + partialDeriv3 (hNeg t) x) +
          (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (B₂PosField t) x +
            (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (B₂NegField t) x) = 0 := by
  unfold SatisfiesLinearizedFrontEq2D; rfl

@[simp, grind =]
lemma satisfiesLinearizedFrontEq2D_iff (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg B₂PosField B₂NegField : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesLinearizedFrontEq2D cfg f t hPos hNeg B₂PosField B₂NegField ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        deriv (deriv fun s ↦ f s x') t +
          cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) x' +
          (1 / 2 : ℝ) * cfg.c ^ 2 * (partialDeriv3 (hPos t) x + partialDeriv3 (hNeg t) x) +
          (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (B₂PosField t) x +
            (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (B₂NegField t) x) = 0 :=
  satisfiesLinearizedFrontEq2D_def cfg f t hPos hNeg B₂PosField B₂NegField

/-- Second-order two-dimensional reduced pressure-magnetic wave-jump system with interior source
terms `KPos`, `KNeg` and $(\partial_{11}^2 + \partial_{33}^2)$ Laplacian `spatialLaplacian_xz`. -/
def IsLinearizedWaveJump2D (cfg : RectilinearConfig) (I : Set ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hPos hNeg B₂PosField B₂NegField KPos KNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
    linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x -
      cfg.c ^ 2 * spatialLaplacian_xz (hPos t) x -
      (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian_xz (B₂PosField t) x = KPos t x ∧
    linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos B₂PosField) t x -
      cfg.B₂Pos * linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
    linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x -
      cfg.c ^ 2 * spatialLaplacian_xz (hNeg t) x -
      (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian_xz (B₂NegField t) x = KNeg t x ∧
    linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg B₂NegField) t x -
      cfg.B₂Neg * linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ flatInterface,
    interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂PosField t x)
      (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂NegField t x) = 0 ∧
    interfaceJump
      (cfg.c ^ 2 * partialDeriv3 (hPos t) x +
        cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂PosField t) x)
      (cfg.c ^ 2 * partialDeriv3 (hNeg t) x +
        cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂NegField t) x) =
      -4 * cfg.v₁Pos * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t)

lemma isLinearizedWaveJump2D_def (cfg : RectilinearConfig) (I : Set ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hPos hNeg B₂PosField B₂NegField KPos KNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsLinearizedWaveJump2D cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg ↔
      (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
        linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hPos t) x -
          (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian_xz (B₂PosField t) x = KPos t x ∧
        linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos B₂PosField) t x -
          cfg.B₂Pos * linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
        linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hNeg t) x -
          (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian_xz (B₂NegField t) x = KNeg t x ∧
        linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg B₂NegField) t x -
          cfg.B₂Neg * linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ flatInterface,
        interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂PosField t x)
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂NegField t x) = 0 ∧
        interfaceJump
          (cfg.c ^ 2 * partialDeriv3 (hPos t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂PosField t) x)
          (cfg.c ^ 2 * partialDeriv3 (hNeg t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂NegField t) x) =
          -4 * cfg.v₁Pos * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t) := by
  unfold IsLinearizedWaveJump2D; rfl

@[simp, grind =]
lemma isLinearizedWaveJump2D_iff (cfg : RectilinearConfig) (I : Set ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hPos hNeg B₂PosField B₂NegField KPos KNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsLinearizedWaveJump2D cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg ↔
      (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
        linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hPos t) x -
          (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian_xz (B₂PosField t) x = KPos t x ∧
        linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos B₂PosField) t x -
          cfg.B₂Pos * linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
        linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hNeg t) x -
          (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian_xz (B₂NegField t) x = KNeg t x ∧
        linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg B₂NegField) t x -
          cfg.B₂Neg * linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ flatInterface,
        interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂PosField t x)
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂NegField t x) = 0 ∧
        interfaceJump
          (cfg.c ^ 2 * partialDeriv3 (hPos t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂PosField t) x)
          (cfg.c ^ 2 * partialDeriv3 (hNeg t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂NegField t) x) =
          -4 * cfg.v₁Pos * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t) :=
  isLinearizedWaveJump2D_def cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg

/-- Equivalence of the 3D and 2D interior linearized MHD systems for $x_2$-independent velocity
and magnetic perturbations. -/
theorem isLinearizedMHDBulk3D_iff_2d_of_x2Independent (cfg : RectilinearConfig) (v₁ B₂ : ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    {v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsX2IndependentVec v) (hB : IsX2IndependentVec B) :
    IsLinearizedMHDBulk3D cfg v₁ B₂ I U h v B ↔
      IsLinearizedMHDBulk2D cfg v₁ B₂ I U h v B := by
  rw [isLinearizedMHDBulk3D_iff, isLinearizedMHDBulk2D_iff]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [partialDeriv_one_of_isX2IndependentVec hB t x,
    partialDeriv_one_of_isX2IndependentVec hv t x, smul_zero, smul_zero]

/-- Equivalence of the 3D and 2D linearized interface jump conditions for an $x_2$-independent
front perturbation. -/
theorem satisfiesLinearizedJump3D_iff_2d_of_x2Independent (cfg : RectilinearConfig)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsX2IndependentFront f) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedJump3D cfg f t hPos hNeg vPos vNeg BPos BNeg ↔
      SatisfiesLinearizedJump2D cfg f t hPos hNeg vPos vNeg BPos BNeg := by
  rw [satisfiesLinearizedJump3D_iff, satisfiesLinearizedJump2D_iff]
  refine forall₂_congr fun x _ ↦ ?_
  dsimp only
  rw [tangentialPartial_one_of_isX2IndependentFront hf t (tangentialProj x),
    mul_zero, sub_zero, mul_zero, sub_zero]

/-- Equivalence of the 3D and 2D second-order linearized front evolution equations for an
$x_2$-independent front perturbation. -/
theorem satisfiesLinearizedFrontEq3D_iff_2d_of_x2Independent (cfg : RectilinearConfig)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsX2IndependentFront f) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedFrontEq3D cfg f t hPos hNeg BPos BNeg ↔
      SatisfiesLinearizedFrontEq2D cfg f t hPos hNeg
        (fun s y ↦ BPos s y 1) (fun s y ↦ BNeg s y 1) := by
  rw [satisfiesLinearizedFrontEq3D_iff, satisfiesLinearizedFrontEq2D_iff]
  refine forall₂_congr fun x _ ↦ ?_
  dsimp only
  rw [tangentialPartial_one_iter2_of_isX2IndependentFront hf t (tangentialProj x), mul_zero]

/-- Equivalence of the 3D and 2D second-order pressure-magnetic wave-jump systems for
$x_2$-independent scalar pressure and transverse magnetic perturbations. -/
theorem isLinearizedWaveJump3D_iff_2d_of_x2Independent (cfg : RectilinearConfig) (I : Set ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    {hPos hNeg B₂PosField B₂NegField : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (KPos KNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hhPos : IsX2IndependentScalar hPos) (hhNeg : IsX2IndependentScalar hNeg)
    (hB₂Pos : IsX2IndependentScalar B₂PosField) (hB₂Neg : IsX2IndependentScalar B₂NegField) :
    IsLinearizedWaveJump3D cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg ↔
      IsLinearizedWaveJump2D cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg := by
  rw [isLinearizedWaveJump3D_iff, isLinearizedWaveJump2D_iff]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
    rw [spatialLaplacian_eq_xz_of_isX2IndependentScalar hhPos t x,
      spatialLaplacian_eq_xz_of_isX2IndependentScalar hB₂Pos t x,
      partialDeriv_one_iter2_of_isX2IndependentScalar hhPos t x, mul_zero, add_zero]
  · refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
    rw [spatialLaplacian_eq_xz_of_isX2IndependentScalar hhNeg t x,
      spatialLaplacian_eq_xz_of_isX2IndependentScalar hB₂Neg t x,
      partialDeriv_one_iter2_of_isX2IndependentScalar hhNeg t x, mul_zero, add_zero]

/-- Derivation of the two-dimensional second-order front evolution equation and homogeneous
pressure-magnetic wave-jump system from the two-dimensional linearized MHD bulk and jump system
for $C^2$ $x_2$-independent fields. -/
theorem linearized_front_and_wave_jump_2d (cfg : RectilinearConfig)
    {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hhPos : ContDiff ℝ 2 (Function.uncurry hPos))
    (hhNeg : ContDiff ℝ 2 (Function.uncurry hNeg))
    (hvPos : ContDiff ℝ 2 (Function.uncurry vPos))
    (hvNeg : ContDiff ℝ 2 (Function.uncurry vNeg))
    (hBPos : ContDiff ℝ 2 (Function.uncurry BPos))
    (hBNeg : ContDiff ℝ 2 (Function.uncurry BNeg))
    (hfX2 : IsX2IndependentFront f)
    (hhPosX2 : IsX2IndependentScalar hPos)
    (hhNegX2 : IsX2IndependentScalar hNeg)
    (hvPosX2 : IsX2IndependentVec vPos)
    (hvNegX2 : IsX2IndependentVec vNeg)
    (hBPosX2 : IsX2IndependentVec BPos)
    (hBNegX2 : IsX2IndependentVec BNeg)
    (hBulkPos : IsLinearizedMHDBulk2D cfg cfg.v₁Pos cfg.B₂Pos I upperHalfSpace hPos vPos BPos)
    (hBulkNeg : IsLinearizedMHDBulk2D cfg cfg.v₁Neg cfg.B₂Neg I lowerHalfSpace hNeg vNeg BNeg)
    (hJump : ∀ t ∈ I, SatisfiesLinearizedJump2D cfg f t hPos hNeg vPos vNeg BPos BNeg) :
    (∀ t ∈ I, SatisfiesLinearizedFrontEq2D cfg f t hPos hNeg
      (fun s y ↦ BPos s y 1) (fun s y ↦ BNeg s y 1)) ∧
    IsLinearizedWaveJump2D cfg I f hPos hNeg
      (fun t x ↦ BPos t x 1) (fun t x ↦ BNeg t x 1) 0 0 := by
  have hBulkPos3D := (isLinearizedMHDBulk3D_iff_2d_of_x2Independent cfg cfg.v₁Pos cfg.B₂Pos
    I upperHalfSpace hPos hvPosX2 hBPosX2).mpr hBulkPos
  have hBulkNeg3D := (isLinearizedMHDBulk3D_iff_2d_of_x2Independent cfg cfg.v₁Neg cfg.B₂Neg
    I lowerHalfSpace hNeg hvNegX2 hBNegX2).mpr hBulkNeg
  have hJump3D : ∀ t ∈ I, SatisfiesLinearizedJump3D cfg f t hPos hNeg vPos vNeg BPos BNeg :=
    fun t ht ↦ (satisfiesLinearizedJump3D_iff_2d_of_x2Independent cfg hfX2 t hPos hNeg
      vPos vNeg BPos BNeg).mpr (hJump t ht)
  obtain ⟨hFront3D, hWave3D⟩ := linearized_front_and_wave_jump_3d cfg hI hf hhPos hhNeg
    hvPos hvNeg hBPos hBNeg hBulkPos3D hBulkNeg3D hJump3D
  exact ⟨fun t ht ↦ (satisfiesLinearizedFrontEq3D_iff_2d_of_x2Independent cfg hfX2 t
      hPos hNeg BPos BNeg).mp (hFront3D t ht),
    (isLinearizedWaveJump3D_iff_2d_of_x2Independent cfg I f 0 0 hhPosX2 hhNegX2
      (hBPosX2.coord 1) (hBNegX2.coord 1)).mp hWave3D⟩

/-! ### 3. Exponentially Damped Two-Dimensional Wave-Jump System and Conjugate Identities -/

/-- Exponentially damped time differential operator $(\gamma + \partial_t) f$ on tangential
interface profiles. -/
def dampedTimeOp (γ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  γ * f t x' + deriv (fun s ↦ f s x') t

lemma dampedTimeOp_def (γ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    dampedTimeOp γ f = fun t x' ↦ γ * f t x' + deriv (fun s ↦ f s x') t := by
  unfold dampedTimeOp; rfl

@[simp, grind =]
lemma dampedTimeOp_apply (γ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    dampedTimeOp γ f t x' = γ * f t x' + deriv (fun s ↦ f s x') t := by
  rw [dampedTimeOp_def]

/-- Exponentially damped linearized convective differential operator
$(\gamma + \partial_t + \dot{v}_1 \partial_1) \Phi$ on space-time scalar fields. -/
def dampedConvectiveOp (γ v₁ : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  γ * Φ t x + linearConvectiveOp v₁ Φ t x

lemma dampedConvectiveOp_def (γ v₁ : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    dampedConvectiveOp γ v₁ Φ = fun t x ↦ γ * Φ t x + linearConvectiveOp v₁ Φ t x := by
  unfold dampedConvectiveOp; rfl

@[simp, grind =]
lemma dampedConvectiveOp_apply (γ v₁ : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dampedConvectiveOp γ v₁ Φ t x = γ * Φ t x + linearConvectiveOp v₁ Φ t x := by
  rw [dampedConvectiveOp_def]

/-- Exponentially damped second-order two-dimensional front evolution equation on `flatInterface`
for $\tilde{f}, \tilde{h}^\pm, \tilde{B}_2^\pm$. -/
def SatisfiesDampedFrontEq2D (cfg : RectilinearConfig) (γ : ℝ)
    (fTilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hTildePos hTildeNeg B₂TildePos B₂TildeNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ x ∈ flatInterface,
    let x' := tangentialProj x
    dampedTimeOp γ (dampedTimeOp γ fTilde) t x' +
      cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (fTilde t)) x' +
      (1 / 2 : ℝ) * cfg.c ^ 2 *
        (partialDeriv3 (hTildePos t) x + partialDeriv3 (hTildeNeg t) x) +
      (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (B₂TildePos t) x +
        (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (B₂TildeNeg t) x) = 0

lemma satisfiesDampedFrontEq2D_def (cfg : RectilinearConfig) (γ : ℝ)
    (fTilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hTildePos hTildeNeg B₂TildePos B₂TildeNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesDampedFrontEq2D cfg γ fTilde t hTildePos hTildeNeg B₂TildePos B₂TildeNeg ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        dampedTimeOp γ (dampedTimeOp γ fTilde) t x' +
          cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (fTilde t)) x' +
          (1 / 2 : ℝ) * cfg.c ^ 2 *
            (partialDeriv3 (hTildePos t) x + partialDeriv3 (hTildeNeg t) x) +
          (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (B₂TildePos t) x +
            (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (B₂TildeNeg t) x) = 0 := by
  unfold SatisfiesDampedFrontEq2D; rfl

@[simp, grind =]
lemma satisfiesDampedFrontEq2D_iff (cfg : RectilinearConfig) (γ : ℝ)
    (fTilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hTildePos hTildeNeg B₂TildePos B₂TildeNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesDampedFrontEq2D cfg γ fTilde t hTildePos hTildeNeg B₂TildePos B₂TildeNeg ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        dampedTimeOp γ (dampedTimeOp γ fTilde) t x' +
          cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (fTilde t)) x' +
          (1 / 2 : ℝ) * cfg.c ^ 2 *
            (partialDeriv3 (hTildePos t) x + partialDeriv3 (hTildeNeg t) x) +
          (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (B₂TildePos t) x +
            (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (B₂TildeNeg t) x) = 0 :=
  satisfiesDampedFrontEq2D_def cfg γ fTilde t hTildePos hTildeNeg B₂TildePos B₂TildeNeg

/-- Exponentially damped second-order two-dimensional pressure-magnetic wave-jump system on
`upperHalfSpace`, `lowerHalfSpace`, and `flatInterface` with normal derivative `partialDeriv3`. -/
def IsDampedWaveJump2D (cfg : RectilinearConfig) (γ : ℝ) (I : Set ℝ)
    (fTilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hTildePos hTildeNeg B₂TildePos B₂TildeNeg
      KTildePos KTildeNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
    dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos hTildePos) t x -
      cfg.c ^ 2 * spatialLaplacian_xz (hTildePos t) x -
      (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian_xz (B₂TildePos t) x = KTildePos t x ∧
    dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos B₂TildePos) t x -
      cfg.B₂Pos *
        dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos hTildePos) t x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
    dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg hTildeNeg) t x -
      cfg.c ^ 2 * spatialLaplacian_xz (hTildeNeg t) x -
      (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian_xz (B₂TildeNeg t) x = KTildeNeg t x ∧
    dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg B₂TildeNeg) t x -
      cfg.B₂Neg *
        dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg hTildeNeg) t x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ flatInterface,
    interfaceJump (cfg.c ^ 2 * hTildePos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂TildePos t x)
      (cfg.c ^ 2 * hTildeNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂TildeNeg t x) = 0 ∧
    interfaceJump
      (cfg.c ^ 2 * partialDeriv3 (hTildePos t) x +
        cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂TildePos t) x)
      (cfg.c ^ 2 * partialDeriv3 (hTildeNeg t) x +
        cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂TildeNeg t) x) =
      -4 * cfg.v₁Pos *
        dampedTimeOp γ (fun s y' ↦ tangentialPartial 0 (fTilde s) y') t (tangentialProj x))

lemma isDampedWaveJump2D_def (cfg : RectilinearConfig) (γ : ℝ) (I : Set ℝ)
    (fTilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hTildePos hTildeNeg B₂TildePos B₂TildeNeg
      KTildePos KTildeNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsDampedWaveJump2D cfg γ I fTilde hTildePos hTildeNeg B₂TildePos B₂TildeNeg
      KTildePos KTildeNeg ↔
      (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
        dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos hTildePos) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hTildePos t) x -
          (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian_xz (B₂TildePos t) x = KTildePos t x ∧
        dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos B₂TildePos) t x -
          cfg.B₂Pos *
            dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos hTildePos) t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
        dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg hTildeNeg) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hTildeNeg t) x -
          (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian_xz (B₂TildeNeg t) x = KTildeNeg t x ∧
        dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg B₂TildeNeg) t x -
          cfg.B₂Neg *
            dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg hTildeNeg) t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ flatInterface,
        interfaceJump (cfg.c ^ 2 * hTildePos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂TildePos t x)
          (cfg.c ^ 2 * hTildeNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂TildeNeg t x) = 0 ∧
        interfaceJump
          (cfg.c ^ 2 * partialDeriv3 (hTildePos t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂TildePos t) x)
          (cfg.c ^ 2 * partialDeriv3 (hTildeNeg t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂TildeNeg t) x) =
          -4 * cfg.v₁Pos *
            dampedTimeOp γ (fun s y' ↦ tangentialPartial 0 (fTilde s) y') t
              (tangentialProj x)) := by
  unfold IsDampedWaveJump2D; rfl

@[simp, grind =]
lemma isDampedWaveJump2D_iff (cfg : RectilinearConfig) (γ : ℝ) (I : Set ℝ)
    (fTilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hTildePos hTildeNeg B₂TildePos B₂TildeNeg
      KTildePos KTildeNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsDampedWaveJump2D cfg γ I fTilde hTildePos hTildeNeg B₂TildePos B₂TildeNeg
      KTildePos KTildeNeg ↔
      (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
        dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos hTildePos) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hTildePos t) x -
          (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian_xz (B₂TildePos t) x = KTildePos t x ∧
        dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos B₂TildePos) t x -
          cfg.B₂Pos *
            dampedConvectiveOp γ cfg.v₁Pos (dampedConvectiveOp γ cfg.v₁Pos hTildePos) t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
        dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg hTildeNeg) t x -
          cfg.c ^ 2 * spatialLaplacian_xz (hTildeNeg t) x -
          (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian_xz (B₂TildeNeg t) x = KTildeNeg t x ∧
        dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg B₂TildeNeg) t x -
          cfg.B₂Neg *
            dampedConvectiveOp γ cfg.v₁Neg (dampedConvectiveOp γ cfg.v₁Neg hTildeNeg) t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ flatInterface,
        interfaceJump (cfg.c ^ 2 * hTildePos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂TildePos t x)
          (cfg.c ^ 2 * hTildeNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂TildeNeg t x) = 0 ∧
        interfaceJump
          (cfg.c ^ 2 * partialDeriv3 (hTildePos t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂TildePos t) x)
          (cfg.c ^ 2 * partialDeriv3 (hTildeNeg t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂TildeNeg t) x) =
          -4 * cfg.v₁Pos *
            dampedTimeOp γ (fun s y' ↦ tangentialPartial 0 (fTilde s) y') t
              (tangentialProj x)) :=
  isDampedWaveJump2D_def cfg γ I fTilde hTildePos hTildeNeg B₂TildePos B₂TildeNeg
    KTildePos KTildeNeg

private lemma deriv_const_mul_real (c : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    deriv (fun s ↦ c * u s) r = c * deriv u r := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hu : DifferentiableAt ℝ u r
    · exact (hu.hasDerivAt.const_mul c).deriv
    · have hcu : ¬ DifferentiableAt ℝ (fun s ↦ c * u s) r := fun h ↦
        hu (by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      rw [deriv_zero_of_not_differentiableAt hcu, deriv_zero_of_not_differentiableAt hu, mul_zero]

private lemma damped_deriv_1d (γ : ℝ) {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    γ * (Real.exp (-γ * t) * g t) + deriv (fun s ↦ Real.exp (-γ * s) * g s) t =
      Real.exp (-γ * t) * deriv g t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (Real.exp (-γ * t) * (-γ)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -γ * s) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    exact hlin.exp
  have hmul : HasDerivAt (fun s ↦ Real.exp (-γ * s) * g s)
      (Real.exp (-γ * t) * (-γ) * g t + Real.exp (-γ * t) * deriv g t) t :=
    hexp.mul hg.hasDerivAt
  rw [hmul.deriv]
  ring

private lemma tangentialPartial_const_mul (i : Fin 2) (c : ℝ) (g : E2 → ℝ) (x' : E2) :
    tangentialPartial i (fun y' ↦ c * g y') x' = c * tangentialPartial i g x' := by
  rw [tangentialPartial_def, tangentialPartial_def, deriv_const_mul_real]

private lemma tangentialPartial_iter2_const_mul (i : Fin 2) (c : ℝ) (g : E2 → ℝ) (x' : E2) :
    tangentialPartial i (tangentialPartial i (fun y' ↦ c * g y')) x' =
      c * tangentialPartial i (tangentialPartial i g) x' := by
  have h1 : tangentialPartial i (fun y' ↦ c * g y') = fun y' ↦ c * tangentialPartial i g y' :=
    funext fun y' ↦ tangentialPartial_const_mul i c g y'
  rw [h1, tangentialPartial_const_mul]

private lemma partialDeriv_const_mul (i : Fin 3) (c : ℝ) (φ : E3 → ℝ) (x : E3) :
    partialDeriv i (fun y ↦ c * φ y) x = c * partialDeriv i φ x := by
  rw [partialDeriv_def, partialDeriv_def, deriv_const_mul_real]

private lemma partialDeriv3_const_mul (c : ℝ) (φ : E3 → ℝ) (x : E3) :
    partialDeriv3 (fun y ↦ c * φ y) x = c * partialDeriv3 φ x := by
  rw [partialDeriv3_apply, partialDeriv3_apply, partialDeriv_const_mul]

private lemma spatialLaplacian_xz_const_mul (c : ℝ) (φ : E3 → ℝ) (x : E3) :
    spatialLaplacian_xz (fun y ↦ c * φ y) x = c * spatialLaplacian_xz φ x := by
  have h0 : partialDeriv 0 (fun y ↦ c * φ y) = fun y ↦ c * partialDeriv 0 φ y :=
    funext fun y ↦ partialDeriv_const_mul 0 c φ y
  have h2 : partialDeriv 2 (fun y ↦ c * φ y) = fun y ↦ c * partialDeriv 2 φ y :=
    funext fun y ↦ partialDeriv_const_mul 2 c φ y
  rw [spatialLaplacian_xz_apply, spatialLaplacian_xz_apply, h0, h2,
    partialDeriv_const_mul, partialDeriv_const_mul]
  ring

private lemma diffAt_time_of_contDiff_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (t : ℝ) (x : E) :
    DifferentiableAt ℝ (fun s ↦ Φ s x) t := by
  have hcomp : ContDiff ℝ 1 (fun s : ℝ ↦ Function.uncurry Φ (s, x)) :=
    hΦ.comp (contDiff_id.prodMk contDiff_const)
  exact hcomp.differentiable one_ne_zero t

private lemma contDiff_one_tangentialPartial_uncurry {f : ℝ → E2 → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (i : Fin 2) :
    ContDiff ℝ 1 (Function.uncurry fun s y' ↦ tangentialPartial i (f s) y') := by
  have hdf : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by norm_num)
  have heq : (Function.uncurry fun s y' ↦ tangentialPartial i (f s) y') =
      (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i 1)) ∘
        fderiv ℝ (Function.uncurry f) := by
    ext ⟨s, y'⟩
    have hl : HasDerivAt (fun r : ℝ ↦ (s, y') + r • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
        (0, EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))).const_add (s, y')
    have hf0 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (s, y'))
        ((s, y') + (0 : ℝ) • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) := by
      simpa using (hdf (s, y')).hasFDerivAt
    have hfn : (fun r : ℝ ↦ f s (y' + r • EuclideanSpace.single i 1)) =
        (Function.uncurry f) ∘ fun r : ℝ ↦ (s, y') + r • (0, EuclideanSpace.single i 1) := by
      ext r; simp
    rw [Function.uncurry_apply_pair, tangentialPartial_def, hfn, (hf0.comp_hasDerivAt 0 hl).deriv]
    rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))

private lemma contDiff_one_linearConvectiveOp_uncurry (v₁ : ℝ) {Φ : ℝ → E3 → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) :
    ContDiff ℝ 1 (Function.uncurry (linearConvectiveOp v₁ Φ)) := by
  have hdΦ : Differentiable ℝ (Function.uncurry Φ) := hΦ.differentiable (by norm_num)
  have heq : Function.uncurry (linearConvectiveOp v₁ Φ) =
      (ContinuousLinearMap.apply ℝ ℝ (1, v₁ • EuclideanSpace.single 0 1)) ∘
        fderiv ℝ (Function.uncurry Φ) := by
    ext ⟨s, y⟩
    have ht : deriv (fun r ↦ Φ r y) s = fderiv ℝ (Function.uncurry Φ) (s, y) (1, 0) := by
      have hp : HasDerivAt (fun r : ℝ ↦ (r, y)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
      exact ((hdΦ (s, y)).hasFDerivAt.comp_hasDerivAt s hp).deriv
    have hx : partialDeriv 0 (Φ s) y =
        fderiv ℝ (Function.uncurry Φ) (s, y) (0, EuclideanSpace.single 0 1) := by
      have hl : HasDerivAt (fun r : ℝ ↦ (s, y) + r • ((0 : ℝ), EuclideanSpace.single 0 (1 : ℝ)))
          (0, EuclideanSpace.single 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          ((0 : ℝ), EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add (s, y)
      have hf0 : HasFDerivAt (Function.uncurry Φ) (fderiv ℝ (Function.uncurry Φ) (s, y))
          ((s, y) + (0 : ℝ) • ((0 : ℝ), EuclideanSpace.single 0 (1 : ℝ))) := by
        simpa using (hdΦ (s, y)).hasFDerivAt
      have hfn : (fun r : ℝ ↦ Φ s (y + r • EuclideanSpace.single 0 1)) =
          (Function.uncurry Φ) ∘ fun r : ℝ ↦ (s, y) + r • (0, EuclideanSpace.single 0 1) := by
        ext r; simp
      rw [partialDeriv_def, hfn, (hf0.comp_hasDerivAt 0 hl).deriv]
    have hw : ((1 : ℝ), v₁ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        (1, 0) + v₁ • (0, EuclideanSpace.single 0 1) := by simp
    rw [Function.uncurry_apply_pair, linearConvectiveOp_apply, smul_eq_mul, ht, hx,
      Function.comp_apply, ContinuousLinearMap.apply_apply, hw, map_add, map_smul, smul_eq_mul]
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hΦ.fderiv_right (m := 1) (by norm_num))

/-- First-order exponential conjugation identity
$(\gamma + \partial_t)(e^{-\gamma t} f) = e^{-\gamma t} \partial_t f$. -/
theorem dampedTimeOp_exp_neg_mul (γ : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {x' : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (fun s ↦ f s x') t) :
    dampedTimeOp γ (fun s y' ↦ Real.exp (-γ * s) * f s y') t x' =
      Real.exp (-γ * t) * deriv (fun s ↦ f s x') t := by
  rw [dampedTimeOp_apply]
  exact damped_deriv_1d γ hf

/-- Second-order exponential conjugation identity
$(\gamma + \partial_t)^2(e^{-\gamma t} f) = e^{-\gamma t} \partial_{tt}^2 f$ for $C^2$ fronts. -/
theorem dampedTimeOp_iter2_exp_neg_mul (γ : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    dampedTimeOp γ (dampedTimeOp γ (fun s y' ↦ Real.exp (-γ * s) * f s y')) t x' =
      Real.exp (-γ * t) * deriv (deriv fun s ↦ f s x') t := by
  have hg : ContDiff ℝ 2 (fun s : ℝ ↦ f s x') :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hgd : Differentiable ℝ (fun s : ℝ ↦ f s x') := hg.differentiable (by norm_num)
  have hg' : ContDiff ℝ 1 (deriv fun s : ℝ ↦ f s x') :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  have h1 : (fun s ↦ dampedTimeOp γ (fun r y' ↦ Real.exp (-γ * r) * f r y') s x') =
      fun s ↦ Real.exp (-γ * s) * deriv (fun r ↦ f r x') s :=
    funext fun s ↦ dampedTimeOp_exp_neg_mul γ (hgd s)
  rw [dampedTimeOp_apply, dampedTimeOp_exp_neg_mul γ (hgd t), h1]
  exact damped_deriv_1d γ (hg'.differentiable one_ne_zero t)

/-- First-order exponential conjugation identity
$(\gamma + \partial_t + \dot{v}_1 \partial_1)(e^{-\gamma t} \Phi) =
e^{-\gamma t} (\partial_t + \dot{v}_1 \partial_1) \Phi$. -/
theorem dampedConvectiveOp_exp_neg_mul (γ v₁ : ℝ) {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hΦ : DifferentiableAt ℝ (fun s ↦ Φ s x) t) :
    dampedConvectiveOp γ v₁ (fun s y ↦ Real.exp (-γ * s) * Φ s y) t x =
      Real.exp (-γ * t) * linearConvectiveOp v₁ Φ t x := by
  rw [dampedConvectiveOp_apply, linearConvectiveOp_apply, linearConvectiveOp_apply,
    smul_eq_mul, smul_eq_mul, partialDeriv_const_mul]
  have hd := damped_deriv_1d γ hΦ
  linarith

/-- Second-order exponential conjugation identity
$(\gamma + \partial_t + \dot{v}_1 \partial_1)^2(e^{-\gamma t} \Phi) =
e^{-\gamma t} (\partial_t + \dot{v}_1 \partial_1)^2 \Phi$ for $C^2$ scalar fields. -/
theorem dampedConvectiveOp_iter2_exp_neg_mul (γ v₁ : ℝ) {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dampedConvectiveOp γ v₁
        (dampedConvectiveOp γ v₁ (fun s y ↦ Real.exp (-γ * s) * Φ s y)) t x =
      Real.exp (-γ * t) * linearConvectiveOp v₁ (linearConvectiveOp v₁ Φ) t x := by
  have hΦ1 : ContDiff ℝ 1 (Function.uncurry Φ) := hΦ.of_le (by norm_num)
  have h1 : dampedConvectiveOp γ v₁ (fun s y ↦ Real.exp (-γ * s) * Φ s y) =
      fun s y ↦ Real.exp (-γ * s) * linearConvectiveOp v₁ Φ s y := by
    ext s y
    exact dampedConvectiveOp_exp_neg_mul γ v₁ (diffAt_time_of_contDiff_one hΦ1 s y)
  have hLΦ : ContDiff ℝ 1 (Function.uncurry (linearConvectiveOp v₁ Φ)) :=
    contDiff_one_linearConvectiveOp_uncurry v₁ hΦ
  rw [h1]
  exact dampedConvectiveOp_exp_neg_mul γ v₁ (diffAt_time_of_contDiff_one hLΦ t x)

private lemma eq_iff_of_mul_factor {e lhs₁ rhs₁ lhs₂ rhs₂ : ℝ} (he : e ≠ 0)
    (hl : lhs₁ = e * lhs₂) (hr : rhs₁ = e * rhs₂) :
    (lhs₁ = rhs₁) ↔ (lhs₂ = rhs₂) := by
  rw [hl, hr]; exact mul_right_inj' he

private lemma eq_zero_iff_of_mul_factor {e lhs₁ lhs₂ : ℝ} (he : e ≠ 0) (hl : lhs₁ = e * lhs₂) :
    (lhs₁ = 0) ↔ (lhs₂ = 0) := by
  rw [hl, mul_eq_zero]; exact or_iff_right he

/-- Exact equivalence between the damped two-dimensional front equation for $e^{-\gamma t}$-scaled
fields and the undamped two-dimensional front equation for $C^2$ front perturbations. -/
theorem dampedFrontEq2D_iff_undamped (cfg : RectilinearConfig) (γ : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (t : ℝ)
    (hPos hNeg B₂PosField B₂NegField : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesDampedFrontEq2D cfg γ
        (fun s y' ↦ Real.exp (-γ * s) * f s y') t
        (fun s y ↦ Real.exp (-γ * s) * hPos s y)
        (fun s y ↦ Real.exp (-γ * s) * hNeg s y)
        (fun s y ↦ Real.exp (-γ * s) * B₂PosField s y)
        (fun s y ↦ Real.exp (-γ * s) * B₂NegField s y) ↔
      SatisfiesLinearizedFrontEq2D cfg f t hPos hNeg B₂PosField B₂NegField := by
  rw [satisfiesDampedFrontEq2D_iff, satisfiesLinearizedFrontEq2D_iff]
  refine forall₂_congr fun x _ ↦ ?_
  dsimp only
  rw [dampedTimeOp_iter2_exp_neg_mul γ hf t (tangentialProj x),
    tangentialPartial_iter2_const_mul, partialDeriv3_const_mul, partialDeriv3_const_mul,
    partialDeriv3_const_mul, partialDeriv3_const_mul]
  exact eq_zero_iff_of_mul_factor (Real.exp_ne_zero _) (by ring)

/-- Exact equivalence between the damped two-dimensional pressure-magnetic wave-jump system for
$e^{-\gamma t}$-scaled fields and the undamped two-dimensional wave-jump system for $C^2$ fields. -/
theorem dampedWaveJump2D_iff_undamped (cfg : RectilinearConfig) (γ : ℝ) (I : Set ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {hPos hNeg B₂PosField B₂NegField : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (KPos KNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hhPos : ContDiff ℝ 2 (Function.uncurry hPos))
    (hhNeg : ContDiff ℝ 2 (Function.uncurry hNeg))
    (hB₂Pos : ContDiff ℝ 2 (Function.uncurry B₂PosField))
    (hB₂Neg : ContDiff ℝ 2 (Function.uncurry B₂NegField)) :
    IsDampedWaveJump2D cfg γ I
        (fun s y' ↦ Real.exp (-γ * s) * f s y')
        (fun s y ↦ Real.exp (-γ * s) * hPos s y)
        (fun s y ↦ Real.exp (-γ * s) * hNeg s y)
        (fun s y ↦ Real.exp (-γ * s) * B₂PosField s y)
        (fun s y ↦ Real.exp (-γ * s) * B₂NegField s y)
        (fun s y ↦ Real.exp (-γ * s) * KPos s y)
        (fun s y ↦ Real.exp (-γ * s) * KNeg s y) ↔
      IsLinearizedWaveJump2D cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg := by
  rw [isDampedWaveJump2D_iff, isLinearizedWaveJump2D_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
    have hene : Real.exp (-γ * t) ≠ 0 := Real.exp_ne_zero _
    rw [dampedConvectiveOp_iter2_exp_neg_mul γ cfg.v₁Pos hhPos t x,
      dampedConvectiveOp_iter2_exp_neg_mul γ cfg.v₁Pos hB₂Pos t x,
      spatialLaplacian_xz_const_mul, spatialLaplacian_xz_const_mul]
    exact and_congr (eq_iff_of_mul_factor hene (by ring) rfl)
      (eq_zero_iff_of_mul_factor hene (by ring))
  · refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
    have hene : Real.exp (-γ * t) ≠ 0 := Real.exp_ne_zero _
    rw [dampedConvectiveOp_iter2_exp_neg_mul γ cfg.v₁Neg hhNeg t x,
      dampedConvectiveOp_iter2_exp_neg_mul γ cfg.v₁Neg hB₂Neg t x,
      spatialLaplacian_xz_const_mul, spatialLaplacian_xz_const_mul]
    exact and_congr (eq_iff_of_mul_factor hene (by ring) rfl)
      (eq_zero_iff_of_mul_factor hene (by ring))
  · refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
    have hene : Real.exp (-γ * t) ≠ 0 := Real.exp_ne_zero _
    have htp : (fun s y' ↦ tangentialPartial 0 (fun z' ↦ Real.exp (-γ * s) * f s z') y') =
        fun s y' ↦ Real.exp (-γ * s) * tangentialPartial 0 (f s) y' := by
      ext s y'; exact tangentialPartial_const_mul 0 (Real.exp (-γ * s)) (f s) y'
    have htp_diff : DifferentiableAt ℝ
        (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t :=
      diffAt_time_of_contDiff_one (contDiff_one_tangentialPartial_uncurry hf 0) t
        (tangentialProj x)
    rw [interfaceJump_apply, interfaceJump_apply, interfaceJump_apply, interfaceJump_apply,
      partialDeriv3_const_mul, partialDeriv3_const_mul, partialDeriv3_const_mul,
      partialDeriv3_const_mul, htp, dampedTimeOp_exp_neg_mul γ htp_diff]
    exact and_congr (eq_zero_iff_of_mul_factor hene (by ring))
      (eq_iff_of_mul_factor hene (by ring) (by ring))

end Papers.arxiv_2504_18303
