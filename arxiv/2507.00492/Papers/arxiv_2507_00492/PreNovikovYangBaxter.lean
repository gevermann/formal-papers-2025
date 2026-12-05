module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Li, Yanyong Hong, "Infinite-dimensional
   pre-Lie bialgebras via affinization of pre-Novikov bialgebras", arXiv:2507.00492,
   https://arxiv.org/abs/2507.00492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2507_00492.PreNovikovBialgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Pre-Novikov Yang-Baxter Equation and Coboundary Pre-Novikov Bialgebras

First part of Section 4 of `arXiv:2507.00492v1` (*Infinite-dimensional pre-Lie bialgebras via
affinization of pre-Novikov bialgebras* by Yue Li and Yanyong Hong), proved under standard Lean
axioms over arbitrary commutative base rings:

- **Main declarations**:
  - Symmetric 2-tensors `IsSymmTensor` and bilinear tensor-leg operators `leg12_13`, `leg13_23`,
    `leg12_23`, `leg23_13`, `leg13_12` with `S₃` permutation and diagonal-flip identities.
  - Pre-Novikov Yang-Baxter equation: `preNovikovYBELHS`, `IsPreNovikovYBESolution`,
    unbundled counterparts `preNovikovYBELHSOfMaps` and `IsPreNovikovYBESolutionOfMaps`, and the
    symmetric p-NYBE auxiliary identities `preNovikovYBE_aux1` and `preNovikovYBE_aux2` used in
    `\label{pro:p-NYBE}`.
  - Coboundary pre-Novikov bialgebras:
    `coboundaryAlpha`, `coboundaryBeta`, `isPreNovikovBialgebraCompat_coboundary`,
    `isPreNovikovCoalgebra_coboundary`, and `isPreNovikovBialgebra_coboundary`.
  - Four-dimensional pre-Novikov algebra `FourDimPreNovikov R` and its nontrivial symmetric p-NYBE
    solution `fourDimR R = e₂ ⊗ₜ e₃ + e₃ ⊗ₜ e₂` (`isPreNovikovYBESolution_fourDimR`,
    `isPreNovikovBialgebra_fourDim`, `coboundaryAlpha_fourDimR_e₄`).
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open scoped TensorProduct

/-! ### 1. Symmetric 2-Tensors and Tensor-Leg Bilinear Operators -/

section TensorLegs
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A 2-tensor `r : V ⊗[R] V` is *symmetric* if `TensorProduct.comm R V V r = r`. -/
def IsSymmTensor (r : V ⊗[R] V) : Prop := TensorProduct.comm R V V r = r

@[simp, grind =] theorem isSymmTensor_iff (r : V ⊗[R] V) :
    IsSymmTensor r ↔ TensorProduct.comm R V V r = r := Iff.rfl
alias isSymmTensor_def := isSymmTensor_iff

theorem IsSymmTensor.zero : IsSymmTensor (0 : V ⊗[R] V) := map_zero _
theorem IsSymmTensor.add {r₁ r₂ : V ⊗[R] V} (h₁ : IsSymmTensor r₁) (h₂ : IsSymmTensor r₂) :
    IsSymmTensor (r₁ + r₂) := by rw [isSymmTensor_iff, map_add, h₁, h₂]
theorem IsSymmTensor.smul (c : R) {r : V ⊗[R] V} (hr : IsSymmTensor r) :
    IsSymmTensor (c • r) := by rw [isSymmTensor_iff, map_smul, hr]

/-- Tensor-leg bilinear operator `r₁₂ * r'₁₃` sending `(x ⊗ₜ y)` and `(x' ⊗ₜ y')` to
`μ x x' ⊗ₜ (y ⊗ₜ y')`. -/
def leg12_13 (μ : V →ₗ[R] V →ₗ[R] V) :
    (V ⊗[R] V) →ₗ[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V) :=
  TensorProduct.curry (TensorProduct.map (TensorProduct.lift μ) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm R V V V V).toLinearMap)

/-- Tensor-leg bilinear operator `r₁₃ * r'₂₃` sending `(x ⊗ₜ y)` and `(x' ⊗ₜ y')` to
`x ⊗ₜ (x' ⊗ₜ μ y y')`. -/
def leg13_23 (μ : V →ₗ[R] V →ₗ[R] V) :
    (V ⊗[R] V) →ₗ[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V) :=
  TensorProduct.curry ((TensorProduct.assoc R V V V).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.lift μ) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R V V V V).toLinearMap)

/-- Tensor-leg bilinear operator `r₁₂ * r'₂₃` sending `(x ⊗ₜ y)` and `(x' ⊗ₜ y')` to
`x ⊗ₜ (μ y x' ⊗ₜ y')`. -/
def leg12_23 (μ : V →ₗ[R] V →ₗ[R] V) :
    (V ⊗[R] V) →ₗ[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V) :=
  (leg12_13 μ ∘ₗ (TensorProduct.comm R V V).toLinearMap).compr₂ (swap12 R V).toLinearMap

/-- Tensor-leg bilinear operator `r₂₃ * r'₁₃` sending `(x ⊗ₜ y)` and `(x' ⊗ₜ y')` to
`x' ⊗ₜ (x ⊗ₜ μ y y')`. -/
def leg23_13 (μ : V →ₗ[R] V →ₗ[R] V) :
    (V ⊗[R] V) →ₗ[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V) :=
  (leg13_23 μ).compr₂ (swap12 R V).toLinearMap

/-- Tensor-leg bilinear operator `r₁₃ * r'₁₂` sending `(x ⊗ₜ y)` and `(x' ⊗ₜ y')` to
`μ x x' ⊗ₜ (y' ⊗ₜ y)`. -/
def leg13_12 (μ : V →ₗ[R] V →ₗ[R] V) :
    (V ⊗[R] V) →ₗ[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V) :=
  (leg12_13 μ).compr₂ (swap23 R V).toLinearMap

@[simp, grind =] theorem leg12_13_tmul (μ : V →ₗ[R] V →ₗ[R] V) (x y x' y' : V) :
    leg12_13 μ (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = μ x x' ⊗ₜ[R] (y ⊗ₜ[R] y') := rfl
@[simp, grind =] theorem leg13_23_tmul (μ : V →ₗ[R] V →ₗ[R] V) (x y x' y' : V) :
    leg13_23 μ (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x ⊗ₜ[R] (x' ⊗ₜ[R] μ y y') := rfl
@[simp, grind =] theorem leg12_23_tmul (μ : V →ₗ[R] V →ₗ[R] V) (x y x' y' : V) :
    leg12_23 μ (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x ⊗ₜ[R] (μ y x' ⊗ₜ[R] y') := rfl
@[simp, grind =] theorem leg23_13_tmul (μ : V →ₗ[R] V →ₗ[R] V) (x y x' y' : V) :
    leg23_13 μ (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x' ⊗ₜ[R] (x ⊗ₜ[R] μ y y') := rfl
@[simp, grind =] theorem leg13_12_tmul (μ : V →ₗ[R] V →ₗ[R] V) (x y x' y' : V) :
    leg13_12 μ (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = μ x x' ⊗ₜ[R] (y' ⊗ₜ[R] y) := rfl

private theorem bilin_tensor2_ext
    {B₁ B₂ : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V)}
    (h : ∀ x y x' y' : V, B₁ (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = B₂ (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y')) :
    B₁ = B₂ :=
  TensorProduct.ext' fun x y ↦ TensorProduct.ext' fun x' y' ↦ h x y x' y'

@[simp] theorem leg12_13_zero :
    leg12_13 (0 : V →ₗ[R] V →ₗ[R] V) = 0 := bilin_tensor2_ext fun _ _ _ _ ↦ by simp
@[simp] theorem leg12_13_add (μ ν : V →ₗ[R] V →ₗ[R] V) :
    leg12_13 (μ + ν) = leg12_13 μ + leg12_13 ν :=
  bilin_tensor2_ext fun _ _ _ _ ↦ by simp [add_tmul]
@[simp] theorem leg12_13_sub (μ ν : V →ₗ[R] V →ₗ[R] V) :
    leg12_13 (μ - ν) = leg12_13 μ - leg12_13 ν :=
  bilin_tensor2_ext fun _ _ _ _ ↦ by simp [sub_tmul]
@[simp] theorem leg12_13_neg (μ : V →ₗ[R] V →ₗ[R] V) :
    leg12_13 (-μ) = -leg12_13 μ := bilin_tensor2_ext fun _ _ _ _ ↦ by simp [neg_tmul]

@[simp] theorem leg13_23_zero :
    leg13_23 (0 : V →ₗ[R] V →ₗ[R] V) = 0 := bilin_tensor2_ext fun _ _ _ _ ↦ by simp
@[simp] theorem leg13_23_add (μ ν : V →ₗ[R] V →ₗ[R] V) :
    leg13_23 (μ + ν) = leg13_23 μ + leg13_23 ν :=
  bilin_tensor2_ext fun _ _ _ _ ↦ by simp [tmul_add]
@[simp] theorem leg13_23_sub (μ ν : V →ₗ[R] V →ₗ[R] V) :
    leg13_23 (μ - ν) = leg13_23 μ - leg13_23 ν :=
  bilin_tensor2_ext fun _ _ _ _ ↦ by simp [tmul_sub]
@[simp] theorem leg13_23_neg (μ : V →ₗ[R] V →ₗ[R] V) :
    leg13_23 (-μ) = -leg13_23 μ := bilin_tensor2_ext fun _ _ _ _ ↦ by simp [tmul_neg]

@[simp] theorem leg12_23_zero :
    leg12_23 (0 : V →ₗ[R] V →ₗ[R] V) = 0 := bilin_tensor2_ext fun _ _ _ _ ↦ by simp
@[simp] theorem leg12_23_add (μ ν : V →ₗ[R] V →ₗ[R] V) :
    leg12_23 (μ + ν) = leg12_23 μ + leg12_23 ν :=
  bilin_tensor2_ext fun _ _ _ _ ↦ by simp [add_tmul, tmul_add]
@[simp] theorem leg12_23_sub (μ ν : V →ₗ[R] V →ₗ[R] V) :
    leg12_23 (μ - ν) = leg12_23 μ - leg12_23 ν :=
  bilin_tensor2_ext fun _ _ _ _ ↦ by simp [sub_tmul, tmul_sub]
@[simp] theorem leg12_23_neg (μ : V →ₗ[R] V →ₗ[R] V) :
    leg12_23 (-μ) = -leg12_23 μ := bilin_tensor2_ext fun _ _ _ _ ↦ by simp [neg_tmul, tmul_neg]

theorem leg12_23_eq_swap12 (μ : V →ₗ[R] V →ₗ[R] V) (r₁ r₂ : V ⊗[R] V) :
    leg12_23 μ r₁ r₂ = swap12 R V (leg12_13 μ (TensorProduct.comm R V V r₁) r₂) := rfl
theorem leg23_13_eq_swap12 (μ : V →ₗ[R] V →ₗ[R] V) (r₁ r₂ : V ⊗[R] V) :
    leg23_13 μ r₁ r₂ = swap12 R V (leg13_23 μ r₁ r₂) := rfl
theorem leg13_12_eq_swap23 (μ : V →ₗ[R] V →ₗ[R] V) (r₁ r₂ : V ⊗[R] V) :
    leg13_12 μ r₁ r₂ = swap23 R V (leg12_13 μ r₁ r₂) := rfl

theorem swap23_leg12_13 (μ : V →ₗ[R] V →ₗ[R] V) (r₁ r₂ : V ⊗[R] V) :
    swap23 R V (leg12_13 μ r₁ r₂) = leg12_13 μ.flip r₂ r₁ :=
  DFunLike.congr_fun (DFunLike.congr_fun
    (bilin_tensor2_ext (B₁ := (leg12_13 μ).compr₂ (swap23 R V).toLinearMap)
      (B₂ := (leg12_13 μ.flip).flip) fun _ _ _ _ ↦ rfl) r₁) r₂

theorem swap12_leg13_23 (μ : V →ₗ[R] V →ₗ[R] V) (r₁ r₂ : V ⊗[R] V) :
    swap12 R V (leg13_23 μ r₁ r₂) = leg13_23 μ.flip r₂ r₁ :=
  DFunLike.congr_fun (DFunLike.congr_fun
    (bilin_tensor2_ext (B₁ := (leg13_23 μ).compr₂ (swap12 R V).toLinearMap)
      (B₂ := (leg13_23 μ.flip).flip) fun _ _ _ _ ↦ rfl) r₁) r₂

theorem swap23_leg12_23 (μ : V →ₗ[R] V →ₗ[R] V) (r₁ r₂ : V ⊗[R] V) :
    swap23 R V (leg12_23 μ r₁ r₂) = leg13_23 μ r₁ (TensorProduct.comm R V V r₂) :=
  DFunLike.congr_fun (DFunLike.congr_fun
    (bilin_tensor2_ext (B₁ := (leg12_23 μ).compr₂ (swap23 R V).toLinearMap)
      (B₂ := (leg13_23 μ).compl₂ (TensorProduct.comm R V V).toLinearMap) fun _ _ _ _ ↦ rfl) r₁) r₂

/-- Diagonal flip identity `r₁₃ * r₁₂ = r₁₂ *ᵀ r₁₃` for any `r : V ⊗[R] V`. -/
theorem leg13_12_self (μ : V →ₗ[R] V →ₗ[R] V) (r : V ⊗[R] V) :
    leg13_12 μ r r = leg12_13 μ.flip r r := swap23_leg12_13 μ r r

/-- Diagonal flip identity `r₂₃ * r₁₃ = r₁₃ *ᵀ r₂₃` for any `r : V ⊗[R] V`. -/
theorem leg23_13_self (μ : V →ₗ[R] V →ₗ[R] V) (r : V ⊗[R] V) :
    leg23_13 μ r r = leg13_23 μ.flip r r := swap12_leg13_23 μ r r

/-- On a symmetric 2-tensor `r`, `swap12` sends `leg12_13 μ r r` to `leg12_23 μ r r`. -/
theorem swap12_leg12_13_self (μ : V →ₗ[R] V →ₗ[R] V) {r : V ⊗[R] V} (hr : IsSymmTensor r) :
    swap12 R V (leg12_13 μ r r) = leg12_23 μ r r := by
  rw [leg12_23_eq_swap12, hr]

/-- On a symmetric 2-tensor `r`, `swap12` sends `leg12_23 μ r r` to `leg12_13 μ r r`. -/
theorem swap12_leg12_23_self (μ : V →ₗ[R] V →ₗ[R] V) {r : V ⊗[R] V} (hr : IsSymmTensor r) :
    swap12 R V (leg12_23 μ r r) = leg12_13 μ r r := by
  rw [← swap12_leg12_13_self μ hr, swap12_swap12]

/-- On the diagonal `(r, r)`, `swap12` sends `leg13_23 μ r r` to `leg13_23 μ.flip r r`. -/
theorem swap12_leg13_23_self (μ : V →ₗ[R] V →ₗ[R] V) (r : V ⊗[R] V) :
    swap12 R V (leg13_23 μ r r) = leg13_23 μ.flip r r := swap12_leg13_23 μ r r

/-- On the diagonal `(r, r)`, `swap23` sends `leg12_13 μ r r` to `leg12_13 μ.flip r r`. -/
theorem swap23_leg12_13_self (μ : V →ₗ[R] V →ₗ[R] V) (r : V ⊗[R] V) :
    swap23 R V (leg12_13 μ r r) = leg12_13 μ.flip r r := swap23_leg12_13 μ r r

/-- On a symmetric 2-tensor `r`, `swap23` sends `leg12_23 μ r r` to `leg13_23 μ r r`. -/
theorem swap23_leg12_23_self (μ : V →ₗ[R] V →ₗ[R] V) {r : V ⊗[R] V} (hr : IsSymmTensor r) :
    swap23 R V (leg12_23 μ r r) = leg13_23 μ r r := by
  rw [swap23_leg12_23, hr]

/-- On a symmetric 2-tensor `r`, `swap23` sends `leg13_23 μ r r` to `leg12_23 μ r r`. -/
theorem swap23_leg13_23_self (μ : V →ₗ[R] V →ₗ[R] V) {r : V ⊗[R] V} (hr : IsSymmTensor r) :
    swap23 R V (leg13_23 μ r r) = leg12_23 μ r r := by
  rw [← swap23_leg12_23_self μ hr, swap23_swap23]

end TensorLegs

/-! ### 2. Pre-Novikov Yang-Baxter Equation and Auxiliary Identities -/

section PreNovikovYBEOfMaps
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Unbundled left-hand side `r₁₂ ∘ r₁₃ + r₂₃ ⊙ r₁₃ - r₁₂ ◁ r₂₃` of the pre-Novikov Yang-Baxter
equation for explicit bilinear maps `precMap` and `succMap`. -/
def preNovikovYBELHSOfMaps (precMap succMap : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    A ⊗[R] (A ⊗[R] A) :=
  leg12_13 (precMap + succMap) r r + leg23_13 (succMap + precMap.flip) r r -
    leg12_23 precMap r r

theorem preNovikovYBELHSOfMaps_def (precMap succMap : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    preNovikovYBELHSOfMaps precMap succMap r =
      leg12_13 (precMap + succMap) r r + leg23_13 (succMap + precMap.flip) r r -
        leg12_23 precMap r r := rfl

/-- Unbundled pre-Novikov Yang-Baxter equation predicate `preNovikovYBELHSOfMaps precMap succMap r =
0`. -/
def IsPreNovikovYBESolutionOfMaps (precMap succMap : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : Prop :=
  preNovikovYBELHSOfMaps precMap succMap r = 0

@[simp, grind =] theorem isPreNovikovYBESolutionOfMaps_iff
    (precMap succMap : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    IsPreNovikovYBESolutionOfMaps precMap succMap r ↔
      preNovikovYBELHSOfMaps precMap succMap r = 0 := Iff.rfl
alias isPreNovikovYBESolutionOfMaps_def := isPreNovikovYBESolutionOfMaps_iff

end PreNovikovYBEOfMaps

section PreNovikovYBE
variable {R A : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]

/-- Left-hand side `r₁₂ ∘ r₁₃ + r₂₃ ⊙ r₁₃ - r₁₂ ◁ r₂₃` of the pre-Novikov Yang-Baxter equation. -/
def preNovikovYBELHS (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg12_13 (circBilin R A) r r + leg23_13 (symmDotBilin R A) r r - leg12_23 (precBilin R A) r r

theorem preNovikovYBELHS_def (r : A ⊗[R] A) :
    preNovikovYBELHS r = leg12_13 (circBilin R A) r r + leg23_13 (symmDotBilin R A) r r -
      leg12_23 (precBilin R A) r r := rfl

/-- A 2-tensor `r : A ⊗[R] A` is a *solution of the pre-Novikov Yang-Baxter equation*
if `preNovikovYBELHS r = 0`. -/
def IsPreNovikovYBESolution (r : A ⊗[R] A) : Prop := preNovikovYBELHS r = 0

@[simp, grind =] theorem isPreNovikovYBESolution_iff (r : A ⊗[R] A) :
    IsPreNovikovYBESolution r ↔ preNovikovYBELHS r = 0 := Iff.rfl
alias isPreNovikovYBESolution_def := isPreNovikovYBESolution_iff

@[simp, grind =] theorem preNovikovYBELHSOfMaps_precBilin_succBilin (r : A ⊗[R] A) :
    preNovikovYBELHSOfMaps (precBilin R A) (succBilin R A) r = preNovikovYBELHS r := rfl

@[grind =] theorem isPreNovikovYBESolutionOfMaps_precBilin_succBilin (r : A ⊗[R] A) :
    IsPreNovikovYBESolutionOfMaps (precBilin R A) (succBilin R A) r ↔
      IsPreNovikovYBESolution r := Iff.rfl

private theorem swap12_preNovikovYBELHS {r : A ⊗[R] A} (hr : IsSymmTensor r) :
    swap12 R A (preNovikovYBELHS r) =
      leg12_23 (circBilin R A) r r + leg13_23 (symmDotBilin R A) r r -
        leg12_13 (precBilin R A) r r := by
  rw [preNovikovYBELHS_def, map_sub, map_add, swap12_leg12_13_self _ hr, leg23_13_eq_swap12,
    swap12_swap12, swap12_leg12_23_self _ hr]

/-- First auxiliary p-NYBE identity `r₁₃ ◁ r₁₂ - r₁₂ ⊙ r₂₃ - r₁₃ ▷ r₂₃ - r₁₃ ◁ r₂₃ = 0` for any
symmetric solution `r` of `\label{yb}` (used in `\label{pro:p-NYBE}`). -/
theorem preNovikovYBE_aux1 {r : A ⊗[R] A} (hr : IsSymmTensor r)
    (hybe : IsPreNovikovYBESolution r) :
    leg13_12 (precBilin R A) r r - leg12_23 (symmDotBilin R A) r r -
      leg13_23 (succBilin R A) r r - leg13_23 (precBilin R A) r r = 0 := by
  have h0 : -swap23 R A (swap12 R A (preNovikovYBELHS r)) = 0 := by
    rw [hybe, map_zero, map_zero, neg_zero]
  rw [swap12_preNovikovYBELHS hr, map_sub, map_add, swap23_leg12_23_self _ hr,
    swap23_leg13_23_self _ hr, ← leg13_12_eq_swap23, circBilin_def, leg13_23_add] at h0
  simp only [LinearMap.add_apply] at h0
  abel_nf at h0 ⊢
  exact h0

/-- Second auxiliary p-NYBE identity `r₁₂ ▷ r₁₃ + r₁₂ ▷ r₂₃ + r₁₃ ⋆ r₂₃ = 0` for any symmetric
solution `r` of `\label{yb}` (used in `\label{pro:p-NYBE}`). -/
theorem preNovikovYBE_aux2 {r : A ⊗[R] A} (hr : IsSymmTensor r)
    (hybe : IsPreNovikovYBESolution r) :
    leg12_13 (succBilin R A) r r + leg12_23 (succBilin R A) r r +
      leg13_23 (symmStarBilin R A) r r = 0 := by
  have h0 : preNovikovYBELHS r + swap12 R A (preNovikovYBELHS r) = 0 := by
    rw [hybe, map_zero, add_zero]
  have hstar : (symmDotBilin R A).flip + symmDotBilin R A = symmStarBilin R A := by
    ext u v; simp [symmDot_def, symmStar_def, circ_def]; abel
  rw [swap12_preNovikovYBELHS hr, preNovikovYBELHS_def, leg23_13_self] at h0
  have hlin : leg12_13 (circBilin R A - precBilin R A) r r +
      leg12_23 (circBilin R A - precBilin R A) r r +
      leg13_23 ((symmDotBilin R A).flip + symmDotBilin R A) r r =
      (leg12_13 (circBilin R A) r r + leg13_23 (symmDotBilin R A).flip r r -
        leg12_23 (precBilin R A) r r) +
      (leg12_23 (circBilin R A) r r + leg13_23 (symmDotBilin R A) r r -
        leg12_13 (precBilin R A) r r) := by
    simp only [leg12_13_sub, leg12_23_sub, leg13_23_add, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  have hcs : circBilin R A - precBilin R A = succBilin R A := by
    rw [circBilin_def, add_sub_cancel_left]
  rw [← hlin, hcs, hstar] at h0
  exact h0

end PreNovikovYBE

/-! ### 3. Coboundary Pre-Novikov Bialgebras -/

section CoboundaryBialgebra
variable {R A : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]

private def opPair (S₁ S₂ : Module.End R A) : Module.End R (A ⊗[R] A) :=
  S₁.rTensor A + S₂.lTensor A

private theorem opPair_tmul (S₁ S₂ : Module.End R A) (x y : A) :
    opPair S₁ S₂ (x ⊗ₜ[R] y) = S₁ x ⊗ₜ[R] y + x ⊗ₜ[R] S₂ y := rfl

private theorem opPair_add (S₁ S₂ T₁ T₂ : Module.End R A) :
    opPair S₁ S₂ + opPair T₁ T₂ = opPair (S₁ + T₁) (S₂ + T₂) :=
  TensorProduct.ext' fun x y ↦ by simp [opPair]; abel

private theorem opPair_sub (S₁ S₂ T₁ T₂ : Module.End R A) :
    opPair S₁ S₂ - opPair T₁ T₂ = opPair (S₁ - T₁) (S₂ - T₂) :=
  TensorProduct.ext' fun x y ↦ by simp [opPair]; abel

private theorem opPair_neg (S₁ S₂ : Module.End R A) :
    -opPair S₁ S₂ = opPair (-S₁) (-S₂) :=
  TensorProduct.ext' fun x y ↦ by simp [opPair]; abel

private theorem opPair_smul (c : R) (S₁ S₂ : Module.End R A) :
    c • opPair S₁ S₂ = opPair (c • S₁) (c • S₂) :=
  TensorProduct.ext' fun x y ↦ by simp [opPair, smul_add]

private theorem comm_opPair (S₁ S₂ : Module.End R A) (t : A ⊗[R] A) :
    TensorProduct.comm R A A (opPair S₁ S₂ t) = opPair S₂ S₁ (TensorProduct.comm R A A t) :=
  DFunLike.congr_fun
    (f := (TensorProduct.comm R A A).toLinearMap ∘ₗ opPair S₁ S₂)
    (g := opPair S₂ S₁ ∘ₗ (TensorProduct.comm R A A).toLinearMap)
    (TensorProduct.ext' fun x y ↦ by simp [opPair, add_comm]) t

private def opPairLinear (P Q : A →ₗ[R] Module.End R A) :
    (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A where
  toFun t :=
    { toFun := fun a ↦ opPair (P a) (Q a) t
      map_add' := fun a b ↦ by rw [map_add, map_add, ← opPair_add, LinearMap.add_apply]
      map_smul' := fun c a ↦ by
        rw [map_smul, map_smul, ← opPair_smul, LinearMap.smul_apply, RingHom.id_apply] }
  map_add' t₁ t₂ := LinearMap.ext fun a ↦ map_add (opPair (P a) (Q a)) t₁ t₂
  map_smul' c t := LinearMap.ext fun a ↦ map_smul (opPair (P a) (Q a)) c t

@[simp] private theorem opPairLinear_apply (P Q : A →ₗ[R] Module.End R A) (t : A ⊗[R] A)
    (a : A) : opPairLinear P Q t a = opPair (P a) (Q a) t := rfl

/-- First coboundary coproduct `α(a) = (L_∘(a) ⊗ id + id ⊗ (L_▷(a) + R_◁(a))) (τ r)`. -/
def coboundaryAlpha (r : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun a := ((lCirc R A a).rTensor A + (lSucc R A a + rPrec R A a).lTensor A)
    (TensorProduct.comm R A A r)
  map_add' a b := DFunLike.congr_fun
    (f := (lCirc R A (a + b)).rTensor A + (lSucc R A (a + b) + rPrec R A (a + b)).lTensor A)
    (g := ((lCirc R A a).rTensor A + (lSucc R A a + rPrec R A a).lTensor A) +
      ((lCirc R A b).rTensor A + (lSucc R A b + rPrec R A b).lTensor A))
    (TensorProduct.ext' fun x y ↦ by simp; abel)
    (TensorProduct.comm R A A r)
  map_smul' c a := DFunLike.congr_fun
    (f := (lCirc R A (c • a)).rTensor A + (lSucc R A (c • a) + rPrec R A (c • a)).lTensor A)
    (g := c • ((lCirc R A a).rTensor A + (lSucc R A a + rPrec R A a).lTensor A))
    (TensorProduct.ext' fun x y ↦ by simp [smul_add])
    (TensorProduct.comm R A A r)

/-- Second coboundary coproduct `β(a) = -(L_▷(a) ⊗ id + id ⊗ (L_∘(a) + R_∘(a))) r`. -/
def coboundaryBeta (r : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun a := -(((lSucc R A a).rTensor A + (lCirc R A a + rCirc R A a).lTensor A) r)
  map_add' a b := DFunLike.congr_fun
    (f := -((lSucc R A (a + b)).rTensor A + (lCirc R A (a + b) + rCirc R A (a + b)).lTensor A))
    (g := -((lSucc R A a).rTensor A + (lCirc R A a + rCirc R A a).lTensor A) +
      -((lSucc R A b).rTensor A + (lCirc R A b + rCirc R A b).lTensor A))
    (TensorProduct.ext' fun x y ↦ by simp; abel) r
  map_smul' c a := DFunLike.congr_fun
    (f := -((lSucc R A (c • a)).rTensor A + (lCirc R A (c • a) + rCirc R A (c • a)).lTensor A))
    (g := c • -((lSucc R A a).rTensor A + (lCirc R A a + rCirc R A a).lTensor A))
    (TensorProduct.ext' fun x y ↦ by simp [smul_add]) r

@[simp, grind =] theorem coboundaryAlpha_apply (r : A ⊗[R] A) (a : A) :
    coboundaryAlpha r a = ((lCirc R A a).rTensor A + (lSucc R A a + rPrec R A a).lTensor A)
      (TensorProduct.comm R A A r) := rfl

@[simp, grind =] theorem coboundaryBeta_apply (r : A ⊗[R] A) (a : A) :
    coboundaryBeta r a =
      -(((lSucc R A a).rTensor A + (lCirc R A a + rCirc R A a).lTensor A) r) := rfl

private theorem coboundaryAlpha_of_symm {r : A ⊗[R] A} (hr : IsSymmTensor r) (c : A) :
    coboundaryAlpha r c = opPair (lCirc R A c) (lSucc R A c + rPrec R A c) r := by
  rw [coboundaryAlpha_apply, hr]; rfl

private theorem comm_coboundaryAlpha_of_symm {r : A ⊗[R] A} (hr : IsSymmTensor r) (c : A) :
    TensorProduct.comm R A A (coboundaryAlpha r c) =
      opPair (lSucc R A c + rPrec R A c) (lCirc R A c) r := by
  rw [coboundaryAlpha_of_symm hr, comm_opPair, hr]

private theorem coboundaryBeta_eq_opPair (r : A ⊗[R] A) (c : A) :
    coboundaryBeta r c = opPair (-lSucc R A c) (-(lCirc R A c + rCirc R A c)) r := by
  rw [coboundaryBeta_apply, ← opPair_neg]; rfl

private theorem comm_coboundaryBeta_of_symm {r : A ⊗[R] A} (hr : IsSymmTensor r) (c : A) :
    TensorProduct.comm R A A (coboundaryBeta r c) =
      opPair (-(lCirc R A c + rCirc R A c)) (-lSucc R A c) r := by
  rw [coboundaryBeta_eq_opPair, comm_opPair, hr]

private theorem tau_alpha_add_beta_of_symm {r : A ⊗[R] A} (hr : IsSymmTensor r) (c : A) :
    TensorProduct.comm R A A (coboundaryAlpha r c) + coboundaryBeta r c =
      opPair (rPrec R A c) (-rCirc R A c) r := by
  rw [comm_coboundaryAlpha_of_symm hr, coboundaryBeta_eq_opPair, ← LinearMap.add_apply, opPair_add]
  congr 2 <;> ext u <;> simp

private theorem alpha_add_tau_beta_of_symm {r : A ⊗[R] A} (hr : IsSymmTensor r) (c : A) :
    coboundaryAlpha r c + TensorProduct.comm R A A (coboundaryBeta r c) =
      opPair (-rCirc R A c) (rPrec R A c) r := by
  rw [coboundaryAlpha_of_symm hr, comm_coboundaryBeta_of_symm hr, ← LinearMap.add_apply, opPair_add]
  congr 2 <;> ext u <;> simp

private theorem alpha_add_beta_of_symm {r : A ⊗[R] A} (hr : IsSymmTensor r) (c : A) :
    coboundaryAlpha r c + coboundaryBeta r c =
      opPair (lPrec R A c) (-(lPrec R A c + rSucc R A c)) r := by
  rw [coboundaryAlpha_of_symm hr, coboundaryBeta_eq_opPair, ← LinearMap.add_apply, opPair_add]
  congr 2
  · ext u; simp [circ_def]
  · ext u; simp [circ_def]; abel

private theorem tau_alpha_add_tau_beta_of_symm {r : A ⊗[R] A} (hr : IsSymmTensor r) (c : A) :
    TensorProduct.comm R A A (coboundaryAlpha r c) +
      TensorProduct.comm R A A (coboundaryBeta r c) =
      opPair (-(lPrec R A c + rSucc R A c)) (lPrec R A c) r := by
  rw [comm_coboundaryAlpha_of_symm hr, comm_coboundaryBeta_of_symm hr, ← LinearMap.add_apply,
    opPair_add]
  congr 2
  · ext u; simp [circ_def]; abel
  · ext u; simp [circ_def]

private theorem two_tau_alpha_add_beta_of_symm {r : A ⊗[R] A} (hr : IsSymmTensor r) (c : A) :
    (2 : ℕ) • TensorProduct.comm R A A (coboundaryAlpha r c) + coboundaryBeta r c =
      opPair (lSucc R A c + (2 : ℕ) • rPrec R A c) (lCirc R A c - rCirc R A c) r := by
  rw [two_nsmul, add_assoc, tau_alpha_add_beta_of_symm hr, comm_coboundaryAlpha_of_symm hr,
    ← LinearMap.add_apply, opPair_add]
  congr 2
  · ext u; simp [two_nsmul]; abel
  · ext u; simp [sub_eq_add_neg]

private theorem tensor2_eq_of_tmul {L₁ L₂ : A ⊗[R] A →ₗ[R] A ⊗[R] A}
    (h : ∀ x y : A, L₁ (x ⊗ₜ[R] y) = L₂ (x ⊗ₜ[R] y)) (r : A ⊗[R] A) : L₁ r = L₂ r :=
  DFunLike.congr_fun (TensorProduct.ext' h) r

/-- For any symmetric 2-tensor `r : A ⊗[R] A`, `(coboundaryAlpha r, coboundaryBeta r)` satisfies
all eight pre-Novikov bialgebra compatibility equations (`\label{lfd1}`–`\label{lfd8}`, part 1 of
`\label{pN-coboundary}`). -/
theorem isPreNovikovBialgebraCompat_coboundary {r : A ⊗[R] A} (hr : IsSymmTensor r) :
    IsPreNovikovBialgebraCompat (coboundaryAlpha r) (coboundaryBeta r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Lfd1
    intro a b
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [tau_alpha_add_beta_of_symm hr, tau_alpha_add_beta_of_symm hr,
      two_tau_alpha_add_beta_of_symm hr, comm_coboundaryAlpha_of_symm hr]
    refine tensor2_eq_of_tmul (L₁ := opPair (rPrec R A (circ a b)) (-rCirc R A (circ a b)))
      (L₂ := ((lSucc R A a + (2 : ℕ) • rPrec R A a).rTensor A + (lCirc R A a).lTensor A) ∘ₗ
          opPair (rPrec R A b) (-rCirc R A b) +
        (rCirc R A b).lTensor A ∘ₗ
          opPair (lSucc R A a + (2 : ℕ) • rPrec R A a) (lCirc R A a - rCirc R A a) -
        (rPrec R A b).rTensor A ∘ₗ opPair (lSucc R A a + rPrec R A a) (lCirc R A a))
      (fun x y ↦ ?_) r
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, opPair_tmul, map_add, map_neg, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.neg_apply, rPrec_apply, lSucc_apply, lCirc_apply,
      rCirc_apply, tmul_neg]
    have h1 : prec x (circ a b) = succ a (prec x b) + (2 : ℕ) • prec (prec x b) a -
        prec (succ a x + prec x a) b := by
      have hsp := succ_prec a x b; have hrc := prec_right_comm x b a
      rw [← circ_def] at hsp; rw [hrc, two_nsmul]; grind
    have h2 : circ y (circ a b) = circ a (circ y b) - circ (circ a y - circ y a) b := by
      have has := circ_assoc_symm a y b; simp only [sub_circ]; grind
    rw [h1, h2]
    simp only [add_prec, two_nsmul, add_tmul, sub_tmul, tmul_sub]
    abel
  · -- Lfd2
    intro a b
    simp only [LinearEquiv.coe_coe]
    rw [comm_coboundaryAlpha_of_symm hr, comm_coboundaryAlpha_of_symm hr,
      comm_coboundaryAlpha_of_symm hr]
    refine tensor2_eq_of_tmul
      (L₁ := opPair (lSucc R A (circ a b - circ b a) + rPrec R A (circ a b - circ b a))
        (lCirc R A (circ a b - circ b a)))
      (L₂ := ((lSucc R A a + rPrec R A a).rTensor A + (lCirc R A a).lTensor A) ∘ₗ
          opPair (lSucc R A b + rPrec R A b) (lCirc R A b) -
        ((lSucc R A b + rPrec R A b).rTensor A + (lCirc R A b).lTensor A) ∘ₗ
          opPair (lSucc R A a + rPrec R A a) (lCirc R A a))
      (fun x y ↦ ?_) r
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, opPair_tmul,
      map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, lSucc_apply, rPrec_apply,
      lCirc_apply]
    have h1 : succ (circ a b - circ b a) x + prec x (circ a b - circ b a) =
        (succ a (succ b x + prec x b) + prec (succ b x + prec x b) a) -
          (succ b (succ a x + prec x a) + prec (succ a x + prec x a) b) := by
      have hs := succ_succ a b x; have hp1 := succ_prec a x b; have hp2 := succ_prec b x a
      have hr1 := prec_right_comm x b a
      simp only [← circ_def] at hs hp1 hp2
      simp only [sub_succ, prec_sub, succ_add, add_prec]; grind
    have h2 : circ (circ a b - circ b a) y = circ a (circ b y) - circ b (circ a y) := by
      have has := circ_assoc_symm a b y; simp only [sub_circ]; grind
    rw [h1, h2]
    simp only [succ_add, add_prec, add_tmul, sub_tmul, tmul_sub]
    abel
  · -- Lfd3
    intro a b
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [alpha_add_beta_of_symm hr, alpha_add_beta_of_symm hr, two_tau_alpha_add_beta_of_symm hr,
      coboundaryAlpha_of_symm hr]
    refine tensor2_eq_of_tmul
      (L₁ := opPair (lPrec R A (succ a b + prec b a))
        (-(lPrec R A (succ a b + prec b a) + rSucc R A (succ a b + prec b a))))
      (L₂ := (rSucc R A b + lPrec R A b).lTensor A ∘ₗ
          opPair (lSucc R A a + (2 : ℕ) • rPrec R A a) (lCirc R A a - rCirc R A a) -
        (lPrec R A b).rTensor A ∘ₗ opPair (lCirc R A a) (lSucc R A a + rPrec R A a) +
        ((lSucc R A a + (2 : ℕ) • rPrec R A a).rTensor A +
          (lSucc R A a + rPrec R A a).lTensor A) ∘ₗ
          opPair (lPrec R A b) (-(lPrec R A b + rSucc R A b)))
      (fun x y ↦ ?_) r
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, opPair_tmul, map_add, map_neg, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.neg_apply, lPrec_apply, rSucc_apply, lSucc_apply,
      rPrec_apply, lCirc_apply, rCirc_apply, tmul_neg]
    have hcomm : succ y b + prec b y = prec b y + succ y b := add_comm _ _
    have h1 : prec (succ a b) x + prec (prec b a) x =
        -prec b (circ a x) + (succ a (prec b x) + (2 : ℕ) • prec (prec b x) a) := by
      have hsp := succ_prec a b x; have hrc := prec_right_comm b x a
      rw [← circ_def] at hsp; rw [two_nsmul]; grind
    have h2 : prec (succ a b) y + prec (prec b a) y + (succ y (succ a b) + succ y (prec b a)) =
        (succ a (prec b y + succ y b) + prec (prec b y + succ y b) a) -
          (succ (circ a y - circ y a) b + prec b (circ a y - circ y a)) := by
      have hs := succ_succ y a b; have hp1 := succ_prec y b a; have hp2 := succ_prec a b y
      have hr1 := prec_right_comm b a y
      rw [← circ_def, ← circ_def] at hs; rw [← circ_def] at hp1 hp2
      simp only [add_prec, succ_add, sub_succ, prec_sub]; grind
    rw [hcomm, h1, h2]
    simp only [two_nsmul, succ_add, add_prec, add_tmul, neg_tmul, tmul_add, tmul_sub]
    abel
  · -- Lfd4
    intro a b
    have hdiff (c : A) :
        (coboundaryAlpha r + coboundaryBeta r -
          (TensorProduct.comm R A A).toLinearMap ∘ₗ coboundaryAlpha r -
          (TensorProduct.comm R A A).toLinearMap ∘ₗ coboundaryBeta r) c =
        opPair ((2 : ℕ) • lPrec R A c + rSucc R A c)
          (-((2 : ℕ) • lPrec R A c + rSucc R A c)) r := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      rw [sub_sub, alpha_add_beta_of_symm hr, tau_alpha_add_tau_beta_of_symm hr,
        ← LinearMap.sub_apply, opPair_sub]
      congr 2 <;> ext u <;> simp [two_nsmul] <;> abel
    rw [hdiff]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [tau_alpha_add_beta_of_symm hr, alpha_add_tau_beta_of_symm hr, alpha_add_beta_of_symm hr,
      tau_alpha_add_tau_beta_of_symm hr]
    refine tensor2_eq_of_tmul
      (L₁ := opPair ((2 : ℕ) • lPrec R A (prec b a) + rSucc R A (prec b a))
        (-((2 : ℕ) • lPrec R A (prec b a) + rSucc R A (prec b a))))
      (L₂ := (lPrec R A b).lTensor A ∘ₗ opPair (rPrec R A a) (-rCirc R A a) -
        (lPrec R A b).rTensor A ∘ₗ opPair (-rCirc R A a) (rPrec R A a) +
        (rPrec R A a).lTensor A ∘ₗ opPair (lPrec R A b) (-(lPrec R A b + rSucc R A b)) -
        (rPrec R A a).rTensor A ∘ₗ opPair (-(lPrec R A b + rSucc R A b)) (lPrec R A b))
      (fun x y ↦ ?_) r
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, opPair_tmul, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.neg_apply, lPrec_apply, rSucc_apply, rPrec_apply, rCirc_apply, map_neg, neg_tmul,
      tmul_neg]
    have hslot (z : A) : (2 : ℕ) • prec (prec b a) z + succ z (prec b a) =
        prec b (circ z a) + prec (prec b z + succ z b) a := by
      have hsp := succ_prec z b a; have hrc := prec_right_comm b a z
      rw [← circ_def] at hsp; rw [two_nsmul, add_prec]; grind
    rw [hslot x, hslot y]
    simp only [add_prec, add_tmul, tmul_add]
    abel
  · -- Lfd5
    intro a b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [tau_alpha_add_beta_of_symm hr, tau_alpha_add_beta_of_symm hr]
    refine tensor2_eq_of_tmul
      (L₁ := ((rCirc R A b).lTensor A - (rPrec R A b).rTensor A) ∘ₗ
        opPair (rPrec R A a) (-rCirc R A a))
      (L₂ := ((rCirc R A a).lTensor A - (rPrec R A a).rTensor A) ∘ₗ
        opPair (rPrec R A b) (-rCirc R A b))
      (fun x y ↦ ?_) r
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, opPair_tmul, map_add,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.neg_apply, rPrec_apply,
      rCirc_apply, map_neg, tmul_neg]
    rw [prec_right_comm x a b, circ_right_comm y a b]
    abel
  · -- Lfd6
    intro a b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [comm_coboundaryAlpha_of_symm hr, comm_coboundaryAlpha_of_symm hr,
      tau_alpha_add_beta_of_symm hr]
    refine tensor2_eq_of_tmul
      (L₁ := opPair (lSucc R A (circ a b) + rPrec R A (circ a b)) (lCirc R A (circ a b)))
      (L₂ := (rCirc R A b).lTensor A ∘ₗ opPair (lSucc R A a + rPrec R A a) (lCirc R A a) +
        (lSucc R A a + rPrec R A a).rTensor A ∘ₗ opPair (rPrec R A b) (-rCirc R A b))
      (fun x y ↦ ?_) r
    simp only [LinearMap.add_apply, LinearMap.comp_apply, opPair_tmul, map_add, map_neg,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.neg_apply, lSucc_apply,
      rPrec_apply, lCirc_apply, rCirc_apply, tmul_neg]
    have h1 : succ (circ a b) x + prec x (circ a b) =
        succ a (prec x b) + prec (prec x b) a := by
      have hsp := succ_prec a x b; have hcs := circ_succ_eq_succ_prec a b x
      have hrc := prec_right_comm x b a
      rw [← circ_def] at hsp hcs; grind
    rw [h1, circ_right_comm a b y]
    abel
  · -- Lfd7
    intro a b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [comm_coboundaryAlpha_of_symm hr, coboundaryAlpha_of_symm hr,
      tau_alpha_add_tau_beta_of_symm hr, alpha_add_beta_of_symm hr]
    refine tensor2_eq_of_tmul
      (L₁ := (rSucc R A b + lPrec R A b).lTensor A ∘ₗ
        opPair (lSucc R A a + rPrec R A a) (lCirc R A a))
      (L₂ := (rSucc R A b + lPrec R A b).rTensor A ∘ₗ
          opPair (lCirc R A a) (lSucc R A a + rPrec R A a) +
        (lSucc R A a + rPrec R A a).lTensor A ∘ₗ
          opPair (-(lPrec R A b + rSucc R A b)) (lPrec R A b) -
        (lSucc R A a + rPrec R A a).rTensor A ∘ₗ
          opPair (lPrec R A b) (-(lPrec R A b + rSucc R A b)))
      (fun x y ↦ ?_) r
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, opPair_tmul,
      map_add, map_neg, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.neg_apply,
      rSucc_apply, lPrec_apply, lSucc_apply, rPrec_apply, lCirc_apply, neg_tmul, tmul_neg]
    have hcomm1 : succ x b + prec b x = prec b x + succ x b := add_comm _ _
    have hcomm2 : succ y b + prec b y = prec b y + succ y b := add_comm _ _
    have hslot (z : A) : succ a (prec b z) + prec (prec b z) a =
        succ (circ a z) b + prec b (circ a z) := by
      have hsp := succ_prec a b z; have hcs := circ_succ_eq_succ_prec a z b
      have hrc := prec_right_comm b z a
      rw [← circ_def] at hsp hcs; grind
    rw [hcomm1, hcomm2, hslot x, hslot y]
    abel
  · -- Lfd8
    intro a b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [alpha_add_beta_of_symm hr, alpha_add_beta_of_symm hr, tau_alpha_add_beta_of_symm hr]
    refine tensor2_eq_of_tmul
      (L₁ := opPair (lPrec R A (prec b a)) (-(lPrec R A (prec b a) + rSucc R A (prec b a))))
      (L₂ := (rSucc R A b + lPrec R A b).lTensor A ∘ₗ opPair (rPrec R A a) (-rCirc R A a) +
        (rPrec R A a).rTensor A ∘ₗ opPair (lPrec R A b) (-(lPrec R A b + rSucc R A b)))
      (fun x y ↦ ?_) r
    simp only [LinearMap.add_apply, LinearMap.comp_apply, opPair_tmul, map_add,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.neg_apply, lPrec_apply,
      rSucc_apply, rPrec_apply, rCirc_apply, map_neg, tmul_neg]
    have hcomm : succ y b + prec b y = prec b y + succ y b := add_comm _ _
    have h2 : prec (prec b a) y + succ y (prec b a) = succ (circ y a) b + prec b (circ y a) := by
      have hsp := succ_prec y b a; have hcs := circ_succ_eq_succ_prec y a b
      have hrc := prec_right_comm b a y
      rw [← circ_def] at hsp hcs; grind
    rw [hcomm, prec_right_comm b a x, h2]
    abel

/-! #### 3B. Pre-Novikov Coalgebra Structure via 3-Slot Normal Form -/

private def legs3 (M₁ M₂ M₃ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg12_13 M₁ r r + leg12_23 M₂ r r + leg13_23 M₃ r r

private theorem legs3_add (M₁ M₂ M₃ N₁ N₂ N₃ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    legs3 M₁ M₂ M₃ r + legs3 N₁ N₂ N₃ r = legs3 (M₁ + N₁) (M₂ + N₂) (M₃ + N₃) r := by
  simp only [legs3, leg12_13_add, leg12_23_add, leg13_23_add, LinearMap.add_apply]; abel

private theorem legs3_sub (M₁ M₂ M₃ N₁ N₂ N₃ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    legs3 M₁ M₂ M₃ r - legs3 N₁ N₂ N₃ r = legs3 (M₁ - N₁) (M₂ - N₂) (M₃ - N₃) r := by
  simp only [legs3, leg12_13_sub, leg12_23_sub, leg13_23_sub, LinearMap.sub_apply]; abel

private theorem swap12_legs3 (M₁ M₂ M₃ : A →ₗ[R] A →ₗ[R] A) {r : A ⊗[R] A}
    (hr : IsSymmTensor r) :
    swap12 R A (legs3 M₁ M₂ M₃ r) = legs3 M₂ M₁ M₃.flip r := by
  simp only [legs3, map_add, swap12_leg12_13_self _ hr, swap12_leg12_23_self _ hr,
    swap12_leg13_23_self]; abel

private theorem swap23_legs3 (M₁ M₂ M₃ : A →ₗ[R] A →ₗ[R] A) {r : A ⊗[R] A}
    (hr : IsSymmTensor r) :
    swap23 R A (legs3 M₁ M₂ M₃ r) = legs3 M₁.flip M₃ M₂ r := by
  simp only [legs3, map_add, swap23_leg12_13_self, swap23_leg12_23_self _ hr,
    swap23_leg13_23_self _ hr]; abel

private theorem legs3_eq_zero {M₁ M₂ M₃ : A →ₗ[R] A →ₗ[R] A} (r : A ⊗[R] A)
    (h₁ : ∀ u v : A, M₁ u v = 0) (h₂ : ∀ u v : A, M₂ u v = 0) (h₃ : ∀ u v : A, M₃ u v = 0) :
    legs3 M₁ M₂ M₃ r = 0 := by
  have hm₁ : M₁ = 0 := by ext u v; exact h₁ u v
  have hm₂ : M₂ = 0 := by ext u v; exact h₂ u v
  have hm₃ : M₃ = 0 := by ext u v; exact h₃ u v
  simp [legs3, hm₁, hm₂, hm₃]

private structure IsCoboundaryRep (r : A ⊗[R] A) (γ : A →ₗ[R] A ⊗[R] A)
    (P Q K : A →ₗ[R] A →ₗ[R] A) : Prop where
  apply_eq : ∀ a : A, γ a = opPair (P a) (Q a) r
  left_collapse : leg12_13 P.flip r r + leg12_23 Q.flip r r = leg13_23 K r r
  right_collapse : leg12_23 P r r + leg13_23 Q r r = leg12_13 K r r

private theorem IsCoboundaryRep.add {r : A ⊗[R] A} {γ₁ γ₂ : A →ₗ[R] A ⊗[R] A}
    {P₁ Q₁ K₁ P₂ Q₂ K₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsCoboundaryRep r γ₁ P₁ Q₁ K₁) (h₂ : IsCoboundaryRep r γ₂ P₂ Q₂ K₂) :
    IsCoboundaryRep r (γ₁ + γ₂) (P₁ + P₂) (Q₁ + Q₂) (K₁ + K₂) where
  apply_eq a := by rw [LinearMap.add_apply, h₁.1 a, h₂.1 a, ← LinearMap.add_apply, opPair_add]; rfl
  left_collapse := by
    have hflip (M N : A →ₗ[R] A →ₗ[R] A) : (M + N).flip = M.flip + N.flip := rfl
    rw [hflip, hflip, leg12_13_add, leg12_23_add, leg13_23_add]
    simp only [LinearMap.add_apply]
    have e₁ := h₁.2; have e₂ := h₂.2; grind
  right_collapse := by
    rw [leg12_23_add, leg13_23_add, leg12_13_add]
    simp only [LinearMap.add_apply]
    have e₁ := h₁.3; have e₂ := h₂.3; grind

private theorem map3_leg13_23 (S : Module.End R A) (K : A →ₗ[R] A →ₗ[R] A) (r₁ r₂ : A ⊗[R] A) :
    (S.lTensor A).lTensor A (leg13_23 K r₁ r₂) = leg13_23 (K.compr₂ S) r₁ r₂ :=
  DFunLike.congr_fun (DFunLike.congr_fun
    (bilin_tensor2_ext (B₁ := (leg13_23 K).compr₂ ((S.lTensor A).lTensor A))
      (B₂ := leg13_23 (K.compr₂ S)) fun _ _ _ _ ↦ rfl) r₁) r₂

private theorem map1_leg12_13 (S : Module.End R A) (K : A →ₗ[R] A →ₗ[R] A) (r₁ r₂ : A ⊗[R] A) :
    S.rTensor (A ⊗[R] A) (leg12_13 K r₁ r₂) = leg12_13 (K.compr₂ S) r₁ r₂ :=
  DFunLike.congr_fun (DFunLike.congr_fun
    (bilin_tensor2_ext (B₁ := (leg12_13 K).compr₂ (S.rTensor (A ⊗[R] A)))
      (B₂ := leg12_13 (K.compr₂ S)) fun _ _ _ _ ↦ rfl) r₁) r₂

private theorem coassocLeft_legs3 {r : A ⊗[R] A} {γ₁ γ₂ : A →ₗ[R] A ⊗[R] A}
    {P₁ Q₁ K₁ P₂ Q₂ K₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsCoboundaryRep r γ₁ P₁ Q₁ K₁) (h₂ : IsCoboundaryRep r γ₂ P₂ Q₂ K₂) (a : A) :
    coassocLeft γ₁ γ₂ a =
      legs3 (P₁.comp (P₂ a)).flip (Q₁.comp (P₂ a)).flip (K₁.compr₂ (Q₂ a)) r := by
  have hγ₁ : γ₁ = opPairLinear P₁ Q₁ r := LinearMap.ext h₁.1
  rw [coassocLeft_apply, h₂.1 a, hγ₁]
  let B_lhs : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    { toFun := fun r₁ ↦ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (opPairLinear P₁ Q₁ r₁).rTensor A ∘ₗ opPair (P₂ a) (Q₂ a)
      map_add' := fun t₁ t₂ ↦ TensorProduct.ext' fun x y ↦ by simp [opPair_tmul]
      map_smul' := fun s t ↦ TensorProduct.ext' fun x y ↦ by
        simp [opPair_tmul, smul_add] }
  let B_rhs : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    leg12_13 (P₁.comp (P₂ a)).flip + leg12_23 (Q₁.comp (P₂ a)).flip +
      (leg12_13 P₁.flip + leg12_23 Q₁.flip).compr₂ (((Q₂ a).lTensor A).lTensor A)
  have hB : B_lhs = B_rhs := bilin_tensor2_ext fun x' y' x y ↦ by
    simp [B_lhs, B_rhs, opPair_tmul, add_tmul]
  have hrr := DFunLike.congr_fun (DFunLike.congr_fun hB r) r
  change B_lhs r r = _
  rw [hrr]
  simp only [B_rhs, LinearMap.add_apply, LinearMap.compr₂_apply, h₁.2, map3_leg13_23, legs3]

private theorem coassocRight_legs3 {r : A ⊗[R] A} {γ₁ γ₂ : A →ₗ[R] A ⊗[R] A}
    {P₁ Q₁ K₁ P₂ Q₂ K₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsCoboundaryRep r γ₁ P₁ Q₁ K₁) (h₂ : IsCoboundaryRep r γ₂ P₂ Q₂ K₂) (a : A) :
    coassocRight γ₁ γ₂ a =
      legs3 (K₁.compr₂ (P₂ a)) (P₁.comp (Q₂ a)) (Q₁.comp (Q₂ a)) r := by
  have hγ₁ : γ₁ = opPairLinear P₁ Q₁ r := LinearMap.ext h₁.1
  rw [coassocRight_apply, h₂.1 a, hγ₁]
  let B_lhs : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    { toFun := fun r₂ ↦
        { toFun := fun r₁ ↦ (opPairLinear P₁ Q₁ r₁).lTensor A (opPair (P₂ a) (Q₂ a) r₂)
          map_add' := fun t₁ t₂ ↦ by
            rw [map_add, LinearMap.lTensor, TensorProduct.map_add_right, LinearMap.add_apply]; rfl
          map_smul' := fun s t ↦ by
            rw [map_smul, LinearMap.lTensor, TensorProduct.map_smul_right, LinearMap.smul_apply]
            rfl }
      map_add' := fun t₁ t₂ ↦ LinearMap.ext fun r₁ ↦
        map_add ((opPairLinear P₁ Q₁ r₁).lTensor A ∘ₗ opPair (P₂ a) (Q₂ a)) t₁ t₂
      map_smul' := fun s t ↦ LinearMap.ext fun r₁ ↦
        map_smul ((opPairLinear P₁ Q₁ r₁).lTensor A ∘ₗ opPair (P₂ a) (Q₂ a)) s t }
  let B_rhs : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    (leg12_23 P₁ + leg13_23 Q₁).compr₂ ((P₂ a).rTensor (A ⊗[R] A)) +
      leg12_23 (P₁.comp (Q₂ a)) + leg13_23 (Q₁.comp (Q₂ a))
  have hB : B_lhs = B_rhs := bilin_tensor2_ext fun x y x' y' ↦ by
    simp [B_lhs, B_rhs, opPair_tmul, tmul_add]; abel
  have hrr := DFunLike.congr_fun (DFunLike.congr_fun hB r) r
  change B_lhs r r = _
  rw [hrr]
  simp only [B_rhs, LinearMap.add_apply, LinearMap.compr₂_apply, h₁.3, map1_leg12_13, legs3]

private theorem isCoboundaryRep_alpha {r : A ⊗[R] A} (hr : IsSymmTensor r)
    (hybe : IsPreNovikovYBESolution r) :
    IsCoboundaryRep r (coboundaryAlpha r) (circBilin R A) (symmDotBilin R A) (precBilin R A) where
  apply_eq c := coboundaryAlpha_of_symm hr c
  left_collapse := by
    have h0 : swap23 R A (preNovikovYBELHS r) = 0 := by rw [hybe, map_zero]
    rw [preNovikovYBELHS_def, map_sub, map_add, swap23_leg12_13_self, leg23_13_self,
      swap23_leg13_23_self _ hr, swap23_leg12_23_self _ hr, sub_eq_zero] at h0
    exact h0
  right_collapse := by
    have h0 := swap12_preNovikovYBELHS hr
    rw [hybe, map_zero] at h0
    exact sub_eq_zero.mp h0.symm

private theorem isCoboundaryRep_beta {r : A ⊗[R] A} (hr : IsSymmTensor r)
    (hybe : IsPreNovikovYBESolution r) :
    IsCoboundaryRep r (coboundaryBeta r) (-succBilin R A) (-symmStarBilin R A)
      (succBilin R A) where
  apply_eq c := coboundaryBeta_eq_opPair r c
  left_collapse := by
    have h0 : swap23 R A (leg12_13 (succBilin R A) r r + leg12_23 (succBilin R A) r r +
        leg13_23 (symmStarBilin R A) r r) = 0 := by
      rw [preNovikovYBE_aux2 hr hybe, map_zero]
    have hflip_star : (symmStarBilin R A).flip = symmStarBilin R A := by
      ext u v; exact symmStar_comm v u
    have hneg_flip (M : A →ₗ[R] A →ₗ[R] A) : (-M).flip = -M.flip := rfl
    rw [map_add, map_add, swap23_leg12_13_self, swap23_leg12_23_self _ hr,
      swap23_leg13_23_self _ hr] at h0
    rw [hneg_flip, hneg_flip, hflip_star, leg12_13_neg, leg12_23_neg]
    simp only [LinearMap.neg_apply]
    grind
  right_collapse := by
    have h0 := preNovikovYBE_aux2 hr hybe
    rw [leg12_23_neg, leg13_23_neg]
    simp only [LinearMap.neg_apply]
    grind

private theorem isCoboundaryRep_alpha_add_beta {r : A ⊗[R] A} (hr : IsSymmTensor r)
    (hybe : IsPreNovikovYBESolution r) :
    IsCoboundaryRep r (coboundaryAlpha r + coboundaryBeta r)
      (precBilin R A) (-(symmDotBilin R A).flip) (circBilin R A) := by
  have hsum := (isCoboundaryRep_alpha hr hybe).add (isCoboundaryRep_beta hr hybe)
  have hp : circBilin R A + -succBilin R A = precBilin R A := by ext u v; simp [circ_def]
  have hq : symmDotBilin R A + -symmStarBilin R A = -(symmDotBilin R A).flip := by
    ext u v; simp [symmDot_def, symmStar_def, circ_def]; abel
  rwa [hp, hq] at hsum

/-- For any symmetric solution `r` of `\label{yb}`, `(coboundaryAlpha r, coboundaryBeta r)` is a
pre-Novikov `R`-coalgebra (part 2 of `\label{pN-coboundary}`). -/
theorem isPreNovikovCoalgebra_coboundary {r : A ⊗[R] A} (hr : IsSymmTensor r)
    (hybe : IsPreNovikovYBESolution r) :
    IsPreNovikovCoalgebra (coboundaryAlpha r) (coboundaryBeta r) := by
  have hα := isCoboundaryRep_alpha hr hybe
  have hβ := isCoboundaryRep_beta hr hybe
  have hαβ := isCoboundaryRep_alpha_add_beta hr hybe
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · -- Coidentity 1
    rw [coassocLeft_legs3 hα hα, coassocRight_legs3 hα hβ, swap12_legs3 _ _ _ hr,
      coassocRight_legs3 hαβ hα, coassocLeft_legs3 hβ hα, swap12_legs3 _ _ _ hr,
      legs3_add, legs3_sub, legs3_sub]
    refine legs3_eq_zero r (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_)
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
        LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.neg_apply, circBilin_apply,
        symmStarBilin_apply, symmStar_def]
      have has := circ_assoc_symm a u v
      rw [circ_right_comm a v u]; grind
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
        LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.neg_apply, circBilin_apply,
        symmDotBilin_apply, precBilin_apply, succBilin_apply, symmDot_def]
      have hsp := succ_prec a u v; have hcs := circ_succ_eq_succ_prec a v u
      have hrc := prec_right_comm u a v
      rw [← circ_def] at hsp hcs; grind
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
        LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.neg_apply,
        symmDotBilin_apply, precBilin_apply, succBilin_apply, symmStarBilin_apply, symmDot_def,
        symmStar_def]
      have hs := succ_succ v a u; have hp1 := succ_prec v u a; have hp2 := succ_prec a u v
      have hcs := circ_succ_eq_succ_prec a v u; have hrc := prec_right_comm u v a
      rw [← circ_def, ← circ_def] at hs; rw [← circ_def] at hp1 hp2 hcs; grind
  · -- Coidentity 2
    rw [coassocRight_legs3 hβ hβ, coassocLeft_legs3 hαβ hβ, swap12_legs3 _ _ _ hr,
      swap12_legs3 _ _ _ hr, legs3_add, legs3_sub, legs3_sub]
    refine legs3_eq_zero r (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_)
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
        LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.neg_apply, precBilin_apply,
        succBilin_apply, symmDotBilin_apply, symmStarBilin_apply, symmDot_def, symmStar_def]
      have hs := succ_succ a u v; have hcs := circ_succ_eq_succ_prec a u v
      rw [← circ_def, ← circ_def] at hs; rw [← circ_def] at hcs; grind
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
        LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.neg_apply, precBilin_apply,
        succBilin_apply, symmDotBilin_apply, symmStarBilin_apply, symmDot_def, symmStar_def]
      have hs := succ_succ a u v; have hcs := circ_succ_eq_succ_prec a u v
      rw [← circ_def, ← circ_def] at hs; rw [← circ_def] at hcs; grind
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
        LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.neg_apply, circBilin_apply,
        symmStarBilin_apply, symmStar_def]
      have h1 := circ_assoc_symm a u v; have h2 := circ_assoc_symm a v u
      have h3 := circ_assoc_symm u v a; have h4 := circ_right_comm a u v
      have h5 := circ_right_comm u a v; have h6 := circ_right_comm v a u
      grind
  · -- Coidentity 3
    rw [coassocLeft_legs3 hβ hα, swap23_legs3 _ _ _ hr, coassocLeft_legs3 hαβ hβ, legs3_sub]
    refine legs3_eq_zero r (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_)
    · simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, circBilin_apply, precBilin_apply, succBilin_apply]
      have hcs := circ_succ_eq_succ_prec a u v; rw [← circ_def] at hcs; grind
    · simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
        LinearMap.compr₂_apply, LinearMap.neg_apply, symmDotBilin_apply, succBilin_apply,
        symmDot_def]
      have hs := succ_succ a u v; have hcs1 := circ_succ_eq_succ_prec a u v
      have hcs2 := circ_succ_eq_succ_prec u a v
      rw [← circ_def, ← circ_def] at hs; rw [← circ_def] at hcs1 hcs2; grind
    · simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
        LinearMap.compr₂_apply, LinearMap.neg_apply, circBilin_apply, symmStarBilin_apply,
        symmStar_def]
      have h1 := circ_assoc_symm a u v
      rw [circ_right_comm a u v, circ_right_comm u a v] at h1; grind
  · -- Coidentity 4
    rw [coassocLeft_legs3 hα hα, swap23_legs3 _ _ _ hr, legs3_sub]
    refine legs3_eq_zero r (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_)
    · simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
        circBilin_apply, circ_right_comm a u v, sub_self]
    · simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
        LinearMap.compr₂_apply, circBilin_apply, symmDotBilin_apply, precBilin_apply, symmDot_def]
      have hsp := succ_prec a u v; have hcs := circ_succ_eq_succ_prec a v u
      have hrc := prec_right_comm u v a
      rw [← circ_def] at hsp hcs; grind
    · simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
        LinearMap.compr₂_apply, circBilin_apply, symmDotBilin_apply, precBilin_apply, symmDot_def]
      have hsp := succ_prec a u v; have hcs := circ_succ_eq_succ_prec a v u
      have hrc := prec_right_comm u v a
      rw [← circ_def] at hsp hcs; grind

/-- Every symmetric solution `r` of the pre-Novikov Yang-Baxter equation `\label{yb}` induces a
coboundary pre-Novikov `R`-bialgebra `(A, coboundaryAlpha r, coboundaryBeta r)`. -/
theorem isPreNovikovBialgebra_coboundary {r : A ⊗[R] A} (hr : IsSymmTensor r)
    (hybe : IsPreNovikovYBESolution r) :
    IsPreNovikovBialgebra (coboundaryAlpha r) (coboundaryBeta r) :=
  ⟨isPreNovikovCoalgebra_coboundary hr hybe, isPreNovikovBialgebraCompat_coboundary hr⟩

end CoboundaryBialgebra

/-! ### 4. Four-Dimensional Pre-Novikov Algebra and Symmetric p-NYBE Solution -/

/-- Four-dimensional pre-Novikov carrier `R e₁ ⊕ R e₂ ⊕ R e₃ ⊕ R e₄`. -/
@[ext] structure FourDimPreNovikov (R : Type*) where
  /-- Coordinate along `e₁`. -/
  c₁ : R
  /-- Coordinate along `e₂`. -/
  c₂ : R
  /-- Coordinate along `e₃`. -/
  c₃ : R
  /-- Coordinate along `e₄`. -/
  c₄ : R

namespace FourDimPreNovikov

section BasicOps
variable {R S : Type*}

instance [Zero R] : Zero (FourDimPreNovikov R) := ⟨⟨0, 0, 0, 0⟩⟩
instance [Zero R] : Inhabited (FourDimPreNovikov R) := ⟨0⟩
instance [Add R] : Add (FourDimPreNovikov R) :=
  ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃, x.c₄ + y.c₄⟩⟩
instance [Neg R] : Neg (FourDimPreNovikov R) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂, -x.c₃, -x.c₄⟩⟩
instance [Sub R] : Sub (FourDimPreNovikov R) :=
  ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃, x.c₄ - y.c₄⟩⟩
instance [SMul S R] : SMul S (FourDimPreNovikov R) :=
  ⟨fun s x ↦ ⟨s • x.c₁, s • x.c₂, s • x.c₃, s • x.c₄⟩⟩

@[simp] theorem zero_c₁ [Zero R] : (0 : FourDimPreNovikov R).c₁ = 0 := rfl
@[simp] theorem zero_c₂ [Zero R] : (0 : FourDimPreNovikov R).c₂ = 0 := rfl
@[simp] theorem zero_c₃ [Zero R] : (0 : FourDimPreNovikov R).c₃ = 0 := rfl
@[simp] theorem zero_c₄ [Zero R] : (0 : FourDimPreNovikov R).c₄ = 0 := rfl
@[simp] theorem add_c₁ [Add R] (x y : FourDimPreNovikov R) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem add_c₂ [Add R] (x y : FourDimPreNovikov R) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp] theorem add_c₃ [Add R] (x y : FourDimPreNovikov R) : (x + y).c₃ = x.c₃ + y.c₃ := rfl
@[simp] theorem add_c₄ [Add R] (x y : FourDimPreNovikov R) : (x + y).c₄ = x.c₄ + y.c₄ := rfl
@[simp] theorem neg_c₁ [Neg R] (x : FourDimPreNovikov R) : (-x).c₁ = -x.c₁ := rfl
@[simp] theorem neg_c₂ [Neg R] (x : FourDimPreNovikov R) : (-x).c₂ = -x.c₂ := rfl
@[simp] theorem neg_c₃ [Neg R] (x : FourDimPreNovikov R) : (-x).c₃ = -x.c₃ := rfl
@[simp] theorem neg_c₄ [Neg R] (x : FourDimPreNovikov R) : (-x).c₄ = -x.c₄ := rfl
@[simp] theorem sub_c₁ [Sub R] (x y : FourDimPreNovikov R) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp] theorem sub_c₂ [Sub R] (x y : FourDimPreNovikov R) : (x - y).c₂ = x.c₂ - y.c₂ := rfl
@[simp] theorem sub_c₃ [Sub R] (x y : FourDimPreNovikov R) : (x - y).c₃ = x.c₃ - y.c₃ := rfl
@[simp] theorem sub_c₄ [Sub R] (x y : FourDimPreNovikov R) : (x - y).c₄ = x.c₄ - y.c₄ := rfl
@[simp] theorem smul_c₁ [SMul S R] (s : S) (x : FourDimPreNovikov R) : (s • x).c₁ = s • x.c₁ := rfl
@[simp] theorem smul_c₂ [SMul S R] (s : S) (x : FourDimPreNovikov R) : (s • x).c₂ = s • x.c₂ := rfl
@[simp] theorem smul_c₃ [SMul S R] (s : S) (x : FourDimPreNovikov R) : (s • x).c₃ = s • x.c₃ := rfl
@[simp] theorem smul_c₄ [SMul S R] (s : S) (x : FourDimPreNovikov R) : (s • x).c₄ = s • x.c₄ := rfl

end BasicOps

section RingAndModule
variable {R : Type*} [CommRing R]

instance : AddCommGroup (FourDimPreNovikov R) :=
  Function.Injective.addCommGroup
    (fun x : FourDimPreNovikov R ↦ ((x.c₁, x.c₂), (x.c₃, x.c₄)))
    (fun _ _ h ↦ FourDimPreNovikov.ext (congrArg (Prod.fst ∘ Prod.fst) h)
      (congrArg (Prod.snd ∘ Prod.fst) h) (congrArg (Prod.fst ∘ Prod.snd) h)
      (congrArg (Prod.snd ∘ Prod.snd) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module R (FourDimPreNovikov R) :=
  Function.Injective.module R
    ⟨⟨fun x : FourDimPreNovikov R ↦ ((x.c₁, x.c₂), (x.c₃, x.c₄)), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ FourDimPreNovikov.ext (congrArg (Prod.fst ∘ Prod.fst) h)
      (congrArg (Prod.snd ∘ Prod.fst) h) (congrArg (Prod.fst ∘ Prod.snd) h)
      (congrArg (Prod.snd ∘ Prod.snd) h))
    (fun _ _ ↦ rfl)

section ExplicitR
variable (R)

/-- First standard basis element `e₁ = (1, 0, 0, 0)` of `FourDimPreNovikov R`. -/
def e₁ : FourDimPreNovikov R := ⟨1, 0, 0, 0⟩
/-- Second standard basis element `e₂ = (0, 1, 0, 0)` of `FourDimPreNovikov R`. -/
def e₂ : FourDimPreNovikov R := ⟨0, 1, 0, 0⟩
/-- Third standard basis element `e₃ = (0, 0, 1, 0)` of `FourDimPreNovikov R`. -/
def e₃ : FourDimPreNovikov R := ⟨0, 0, 1, 0⟩
/-- Fourth standard basis element `e₄ = (0, 0, 0, 1)` of `FourDimPreNovikov R`. -/
def e₄ : FourDimPreNovikov R := ⟨0, 0, 0, 1⟩

/-- Standard four-element `R`-basis `{e₁, e₂, e₃, e₄}` of `FourDimPreNovikov R`. -/
noncomputable def basis : Module.Basis (Fin 4) R (FourDimPreNovikov R) :=
  (Pi.basisFun R (Fin 4)).map
    { toFun := fun f ↦ ⟨f 0, f 1, f 2, f 3⟩
      invFun := fun x ↦ ![x.c₁, x.c₂, x.c₃, x.c₄]
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl }

end ExplicitR

@[simp] theorem e₁_c₁ : (e₁ R).c₁ = 1 := rfl
@[simp] theorem e₁_c₂ : (e₁ R).c₂ = 0 := rfl
@[simp] theorem e₁_c₃ : (e₁ R).c₃ = 0 := rfl
@[simp] theorem e₁_c₄ : (e₁ R).c₄ = 0 := rfl
@[simp] theorem e₂_c₁ : (e₂ R).c₁ = 0 := rfl
@[simp] theorem e₂_c₂ : (e₂ R).c₂ = 1 := rfl
@[simp] theorem e₂_c₃ : (e₂ R).c₃ = 0 := rfl
@[simp] theorem e₂_c₄ : (e₂ R).c₄ = 0 := rfl
@[simp] theorem e₃_c₁ : (e₃ R).c₁ = 0 := rfl
@[simp] theorem e₃_c₂ : (e₃ R).c₂ = 0 := rfl
@[simp] theorem e₃_c₃ : (e₃ R).c₃ = 1 := rfl
@[simp] theorem e₃_c₄ : (e₃ R).c₄ = 0 := rfl
@[simp] theorem e₄_c₁ : (e₄ R).c₁ = 0 := rfl
@[simp] theorem e₄_c₂ : (e₄ R).c₂ = 0 := rfl
@[simp] theorem e₄_c₃ : (e₄ R).c₃ = 0 := rfl
@[simp] theorem e₄_c₄ : (e₄ R).c₄ = 1 := rfl

@[simp] theorem basis_zero : basis R 0 = e₁ R := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]; rfl
@[simp] theorem basis_one : basis R 1 = e₂ R := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]; rfl
@[simp] theorem basis_two : basis R 2 = e₃ R := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]; rfl
@[simp] theorem basis_three : basis R 3 = e₄ R := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]; rfl

instance [Nontrivial R] : Nontrivial (FourDimPreNovikov R) :=
  ⟨⟨0, e₁ R, fun h ↦ zero_ne_one (congrArg c₁ h)⟩⟩

instance : Module.Free R (FourDimPreNovikov R) := Module.Free.of_basis (basis R)
instance : Module.Finite R (FourDimPreNovikov R) := Module.Finite.of_basis (basis R)

/-- Over any commutative ring `R` satisfying `StrongRankCondition`, `FourDimPreNovikov R` has
`finrank` equal to `4`. -/
theorem finrank_eq_four [StrongRankCondition R] :
    Module.finrank R (FourDimPreNovikov R) = 4 := by
  rw [Module.finrank_eq_card_basis (basis R), Fintype.card_fin]

instance : PreNovikovRing (FourDimPreNovikov R) :=
  { (inferInstance : AddCommGroup (FourDimPreNovikov R)) with
    prec := fun x y ↦
      ⟨x.c₁ * y.c₁,
        x.c₁ * y.c₂ + x.c₂ * y.c₁,
        x.c₁ * y.c₃ + x.c₂ * y.c₄ + x.c₃ * y.c₁ + x.c₄ * y.c₂,
        x.c₁ * y.c₄ + x.c₄ * y.c₁⟩
    succ := fun x y ↦
      ⟨0, 0, -2 * x.c₁ * y.c₃ - 2 * x.c₂ * y.c₄, -2 * x.c₁ * y.c₄⟩
    add_prec := fun _ _ _ ↦ by ext <;> dsimp <;> ring
    prec_add := fun _ _ _ ↦ by ext <;> dsimp <;> ring
    add_succ := fun _ _ _ ↦ by ext <;> dsimp <;> ring
    succ_add := fun _ _ _ ↦ by ext <;> dsimp <;> ring
    succ_succ := fun _ _ _ ↦ by ext <;> dsimp <;> ring
    succ_prec := fun _ _ _ ↦ by ext <;> dsimp <;> ring
    circ_succ_eq_succ_prec := fun _ _ _ ↦ by ext <;> dsimp <;> ring
    prec_right_comm := fun _ _ _ ↦ by ext <;> dsimp <;> ring }

@[simp] theorem prec_c₁ (x y : FourDimPreNovikov R) : (prec x y).c₁ = x.c₁ * y.c₁ := rfl
@[simp] theorem prec_c₂ (x y : FourDimPreNovikov R) :
    (prec x y).c₂ = x.c₁ * y.c₂ + x.c₂ * y.c₁ := rfl
@[simp] theorem prec_c₃ (x y : FourDimPreNovikov R) :
    (prec x y).c₃ = x.c₁ * y.c₃ + x.c₂ * y.c₄ + x.c₃ * y.c₁ + x.c₄ * y.c₂ := rfl
@[simp] theorem prec_c₄ (x y : FourDimPreNovikov R) :
    (prec x y).c₄ = x.c₁ * y.c₄ + x.c₄ * y.c₁ := rfl

@[simp] theorem succ_c₁ (x y : FourDimPreNovikov R) : (succ x y).c₁ = 0 := rfl
@[simp] theorem succ_c₂ (x y : FourDimPreNovikov R) : (succ x y).c₂ = 0 := rfl
@[simp] theorem succ_c₃ (x y : FourDimPreNovikov R) :
    (succ x y).c₃ = -2 * x.c₁ * y.c₃ - 2 * x.c₂ * y.c₄ := rfl
@[simp] theorem succ_c₄ (x y : FourDimPreNovikov R) : (succ x y).c₄ = -2 * x.c₁ * y.c₄ := rfl

instance : PreNovikovAlgebra R (FourDimPreNovikov R) :=
  { (inferInstance : Module R (FourDimPreNovikov R)) with
    smul_prec := fun _ _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring
    prec_smul := fun _ _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring
    smul_succ := fun _ _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring
    succ_smul := fun _ _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring }

@[simp] theorem prec_e₁_e₁ : prec (e₁ R) (e₁ R) = e₁ R := by ext <;> simp
@[simp] theorem prec_e₁_e₂ : prec (e₁ R) (e₂ R) = e₂ R := by ext <;> simp
@[simp] theorem prec_e₁_e₃ : prec (e₁ R) (e₃ R) = e₃ R := by ext <;> simp
@[simp] theorem prec_e₁_e₄ : prec (e₁ R) (e₄ R) = e₄ R := by ext <;> simp
@[simp] theorem prec_e₂_e₁ : prec (e₂ R) (e₁ R) = e₂ R := by ext <;> simp
@[simp] theorem prec_e₂_e₂ : prec (e₂ R) (e₂ R) = 0 := by ext <;> simp
@[simp] theorem prec_e₂_e₃ : prec (e₂ R) (e₃ R) = 0 := by ext <;> simp
@[simp] theorem prec_e₂_e₄ : prec (e₂ R) (e₄ R) = e₃ R := by ext <;> simp
@[simp] theorem prec_e₃_e₁ : prec (e₃ R) (e₁ R) = e₃ R := by ext <;> simp
@[simp] theorem prec_e₃_e₂ : prec (e₃ R) (e₂ R) = 0 := by ext <;> simp
@[simp] theorem prec_e₃_e₃ : prec (e₃ R) (e₃ R) = 0 := by ext <;> simp
@[simp] theorem prec_e₃_e₄ : prec (e₃ R) (e₄ R) = 0 := by ext <;> simp
@[simp] theorem prec_e₄_e₁ : prec (e₄ R) (e₁ R) = e₄ R := by ext <;> simp
@[simp] theorem prec_e₄_e₂ : prec (e₄ R) (e₂ R) = e₃ R := by ext <;> simp
@[simp] theorem prec_e₄_e₃ : prec (e₄ R) (e₃ R) = 0 := by ext <;> simp
@[simp] theorem prec_e₄_e₄ : prec (e₄ R) (e₄ R) = 0 := by ext <;> simp

@[simp] theorem succ_e₁_e₁ : succ (e₁ R) (e₁ R) = 0 := by ext <;> simp
@[simp] theorem succ_e₁_e₂ : succ (e₁ R) (e₂ R) = 0 := by ext <;> simp
@[simp] theorem succ_e₁_e₃ : succ (e₁ R) (e₃ R) = (-2 : R) • e₃ R := by ext <;> simp
@[simp] theorem succ_e₁_e₄ : succ (e₁ R) (e₄ R) = (-2 : R) • e₄ R := by ext <;> simp
@[simp] theorem succ_e₂_e₁ : succ (e₂ R) (e₁ R) = 0 := by ext <;> simp
@[simp] theorem succ_e₂_e₂ : succ (e₂ R) (e₂ R) = 0 := by ext <;> simp
@[simp] theorem succ_e₂_e₃ : succ (e₂ R) (e₃ R) = 0 := by ext <;> simp
@[simp] theorem succ_e₂_e₄ : succ (e₂ R) (e₄ R) = (-2 : R) • e₃ R := by ext <;> simp
@[simp] theorem succ_e₃_y (y : FourDimPreNovikov R) : succ (e₃ R) y = 0 := by ext <;> simp
@[simp] theorem succ_e₄_y (y : FourDimPreNovikov R) : succ (e₄ R) y = 0 := by ext <;> simp

end RingAndModule
end FourDimPreNovikov

section FourDimYBE
variable (R : Type*) [CommRing R]

/-- Symmetric 2-tensor `r = e₂ ⊗ₜ e₃ + e₃ ⊗ₜ e₂` on `FourDimPreNovikov R`. -/
def fourDimR : FourDimPreNovikov R ⊗[R] FourDimPreNovikov R :=
  FourDimPreNovikov.e₂ R ⊗ₜ[R] FourDimPreNovikov.e₃ R +
    FourDimPreNovikov.e₃ R ⊗ₜ[R] FourDimPreNovikov.e₂ R

theorem fourDimR_def : fourDimR R =
    FourDimPreNovikov.e₂ R ⊗ₜ[R] FourDimPreNovikov.e₃ R +
      FourDimPreNovikov.e₃ R ⊗ₜ[R] FourDimPreNovikov.e₂ R := rfl

/-- `fourDimR R` is a symmetric 2-tensor on `FourDimPreNovikov R`. -/
theorem isSymmTensor_fourDimR : IsSymmTensor (fourDimR R) := by
  simp [IsSymmTensor, fourDimR, add_comm]

/-- `fourDimR R = e₂ ⊗ₜ e₃ + e₃ ⊗ₜ e₂` solves the pre-Novikov Yang-Baxter equation on
`FourDimPreNovikov R`. -/
theorem isPreNovikovYBESolution_fourDimR : IsPreNovikovYBESolution (fourDimR R) := by
  simp [IsPreNovikovYBESolution, preNovikovYBELHS, fourDimR, circ_def, symmDot_def]

/-- `(FourDimPreNovikov R, coboundaryAlpha (fourDimR R), coboundaryBeta (fourDimR R))` is a
pre-Novikov `R`-bialgebra. -/
theorem isPreNovikovBialgebra_fourDim :
    IsPreNovikovBialgebra (coboundaryAlpha (fourDimR R)) (coboundaryBeta (fourDimR R)) :=
  isPreNovikovBialgebra_coboundary (isSymmTensor_fourDimR R) (isPreNovikovYBESolution_fourDimR R)

/-- Explicit nontrivial coboundary value `α(e₄) = 2 • (e₃ ⊗ₜ e₃)` on `FourDimPreNovikov R`. -/
theorem coboundaryAlpha_fourDimR_e₄ :
    coboundaryAlpha (fourDimR R) (FourDimPreNovikov.e₄ R) =
      (2 : R) • (FourDimPreNovikov.e₃ R ⊗ₜ[R] FourDimPreNovikov.e₃ R) := by
  rw [coboundaryAlpha_apply, isSymmTensor_fourDimR R, fourDimR_def]
  simp [circ_def, two_smul]

end FourDimYBE

end Papers.arxiv_2507_00492
