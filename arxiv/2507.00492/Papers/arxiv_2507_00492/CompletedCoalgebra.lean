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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Papers.arxiv_2507_00492.Defs

/-!
# Completed Tensor Products, Completed Right Novikov Coalgebras, and Coalgebra Affinization

Completed tensor products of `ℤ`-graded modules, finite-dimensional coalgebra-algebra duality,
completed right Novikov codialgebras and coalgebras, the Laurent completed right Novikov coalgebra,
and completed pre-Lie coalgebra affinization for `arXiv:2507.00492`, proved under standard Lean
axioms (`Aff-pre-Nov-bialgebra-Li-Hong-7-1.tex`, Section 2.2, lines 619–945).
-/

@[expose] public section
namespace Papers.arxiv_2507_00492
open TensorProduct
open scoped TensorProduct DirectSum LaurentPolynomial

/-- Elimination principle for right-associated triple tensor products `M₁ ⊗[R] (M₂ ⊗[R] M₃)`. -/
theorem tripleTensor_inductionOn {R M₁ M₂ M₃ : Type*} [CommSemiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃]
    {motive : M₁ ⊗[R] (M₂ ⊗[R] M₃) → Prop} (z : M₁ ⊗[R] (M₂ ⊗[R] M₃))
    (tmul : ∀ a b c, motive (a ⊗ₜ[R] (b ⊗ₜ[R] c)))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive z := by
  induction z using TensorProduct.inductionOn with
  | tmul x u => induction u using TensorProduct.inductionOn with
    | tmul y w => exact tmul x y w
    | add _ _ h₁ h₂ => rw [tmul_add]; exact add _ _ h₁ h₂
  | add _ _ h₁ h₂ => exact add _ _ h₁ h₂

/-! ### 1. Finite-Dimensional Coalgebra-Algebra Duality -/
section CoalgebraDuality
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
/-- Linear form `(f ⊗ g) : A ⊗[R] A →ₗ[R] R` sending `x ⊗ₜ y` to `f x * g y`. -/
def dualPairForm (f g : Module.Dual R A) : A ⊗[R] A →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂ f g)
@[simp, grind =] theorem dualPairForm_tmul (f g : Module.Dual R A) (x y : A) :
    dualPairForm f g (x ⊗ₜ[R] y) = f x * g y := rfl
/-- Canonical `R`-bilinear multiplication on `Module.Dual R A` dual to `γ : A →ₗ[R] A ⊗[R] A`. -/
def dualMulOfComul (γ : A →ₗ[R] A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  LinearMap.mk₂ R (fun f g ↦ (dualPairForm f g).comp γ)
    (fun f₁ f₂ g ↦ LinearMap.ext fun a ↦ DFunLike.congr_fun (TensorProduct.ext'
      (fun _ _ ↦ add_mul _ _ _) : dualPairForm (f₁ + f₂) g = dualPairForm f₁ g + dualPairForm f₂ g)
      (γ a))
    (fun r f g ↦ LinearMap.ext fun a ↦ DFunLike.congr_fun (TensorProduct.ext'
      (fun _ _ ↦ mul_assoc _ _ _) : dualPairForm (r • f) g = r • dualPairForm f g) (γ a))
    (fun f g₁ g₂ ↦ LinearMap.ext fun a ↦ DFunLike.congr_fun (TensorProduct.ext'
      (fun _ _ ↦ mul_add _ _ _) : dualPairForm f (g₁ + g₂) = dualPairForm f g₁ + dualPairForm f g₂)
      (γ a))
    (fun r f g ↦ LinearMap.ext fun a ↦ DFunLike.congr_fun (TensorProduct.ext'
      (fun _ _ ↦ mul_left_comm _ _ _) : dualPairForm f (r • g) = r • dualPairForm f g) (γ a))
theorem dualMulOfComul_def (γ : A →ₗ[R] A ⊗[R] A) (f g : Module.Dual R A) (a : A) :
    dualMulOfComul γ f g a = dualPairForm f g (γ a) := by simp [dualMulOfComul]
@[simp, grind =] theorem dualMulOfComul_apply (γ : A →ₗ[R] A ⊗[R] A) (f g : Module.Dual R A)
    (a : A) : dualMulOfComul γ f g a = TensorProduct.lift ((LinearMap.mul R R).compl₁₂ f g) (γ a) :=
  by simp [dualMulOfComul, dualPairForm]
@[simp, grind =] theorem dualMulOfComul_add (γ₁ γ₂ : A →ₗ[R] A ⊗[R] A) :
    dualMulOfComul (γ₁ + γ₂) = dualMulOfComul γ₁ + dualMulOfComul γ₂ := by ext; simp
/-- Triple linear form `(f ⊗ (g ⊗ h)) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R`. -/
def dualTripleForm (f g h : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂ f (dualPairForm g h))
section DualTripleSimp
variable (ϕ ψ : A →ₗ[R] A ⊗[R] A) (f g h : Module.Dual R A)
@[simp, grind =] theorem dualTripleForm_tmul (x y z : A) :
    dualTripleForm f g h (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = f x * (g y * h z) := rfl
@[simp, grind =] theorem dualTripleForm_swap12 (t : A ⊗[R] (A ⊗[R] A)) :
    dualTripleForm f g h (swap12 R A t) = dualTripleForm g f h t := by
  induction t using tripleTensor_inductionOn <;> simp_all [mul_left_comm]
@[simp, grind =] theorem dualTripleForm_swap23 (t : A ⊗[R] (A ⊗[R] A)) :
    dualTripleForm f g h (swap23 R A t) = dualTripleForm f h g t := by
  induction t using tripleTensor_inductionOn <;> simp_all [mul_comm]
@[grind =] theorem dualTripleForm_coassocLeft (a : A) :
    dualTripleForm f g h (coassocLeft ϕ ψ a) = dualMulOfComul ψ (dualMulOfComul ϕ f g) h a := by
  rw [coassocLeft_apply, dualMulOfComul_def]; induction ψ a using TensorProduct.inductionOn with
  | tmul x _ => simp only [LinearMap.rTensor_tmul, dualPairForm_tmul, dualMulOfComul_def]
                induction ϕ x using TensorProduct.inductionOn <;>
                  simp_all [add_tmul, add_mul, mul_assoc]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
@[grind =] theorem dualTripleForm_coassocRight (a : A) :
    dualTripleForm f g h (coassocRight ϕ ψ a) = dualMulOfComul ψ f (dualMulOfComul ϕ g h) a := by
  rw [coassocRight_apply, dualMulOfComul_def]; induction ψ a using TensorProduct.inductionOn with
  | tmul _ y => simp only [LinearMap.lTensor_tmul, dualPairForm_tmul, dualMulOfComul_def]
                induction ϕ y using TensorProduct.inductionOn <;> simp_all [tmul_add, mul_add]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
end DualTripleSimp
theorem eq_zero_of_dualTripleForm_eq_zero {ι : Type*} (b : Module.Basis ι R A)
    {t : A ⊗[R] (A ⊗[R] A)} (ht : ∀ f g h : Module.Dual R A, dualTripleForm f g h t = 0) :
    t = 0 := by
  let B3 := b.tensorProduct (b.tensorProduct b); apply B3.repr.injective; rw [map_zero]
  ext ⟨i, j, l⟩; rw [Finsupp.zero_apply, ← ht (b.coord i) (b.coord j) (b.coord l)]; clear ht
  induction t using tripleTensor_inductionOn with
  | tmul _ _ _ => simp only [B3, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
      dualTripleForm_tmul, Module.Basis.coord_apply]; ring
  | add _ _ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]
theorem isPreNovikovCoalgebra_iff_isPreNovikovPair_dual_of_free [Module.Free R A]
    (α β : A →ₗ[R] A ⊗[R] A) :
    IsPreNovikovCoalgebra α β ↔ IsPreNovikovPair (dualMulOfComul α) (dualMulOfComul β) := by
  let b := Module.Free.chooseBasis R A
  have h0 (t : A → A ⊗[R] (A ⊗[R] A)) :
      (∀ a, t a = 0) ↔ ∀ f g h : Module.Dual R A, ∀ a, dualTripleForm f g h (t a) = 0 :=
    ⟨fun H _ _ _ a ↦ by rw [H a, map_zero],
      fun H a ↦ eq_zero_of_dualTripleForm_eq_zero b fun f g h ↦ H f g h a⟩
  rw [isPreNovikovCoalgebra_iff, isPreNovikovPair_iff, h0, h0, h0, h0]
  simp only [LinearMap.ext_iff, map_add, map_sub, dualTripleForm_coassocRight,
    dualTripleForm_coassocLeft, dualTripleForm_swap12, dualTripleForm_swap23, dualMulOfComul_add,
    LinearMap.add_apply, LinearMap.sub_apply]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun f g h a ↦ sub_eq_zero.mp (by rw [← h2 f g h a]; abel),
      fun f g h a ↦ sub_eq_zero.mp (by rw [← h1 g f h a]; abel),
      fun f g h a ↦ (sub_eq_zero.mp (h3 f g h a)).symm,
      fun f g h a ↦ (sub_eq_zero.mp (h4 f g h a)).symm⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun f g h a ↦ by rw [← sub_eq_zero.mpr (h2 g f h a)]; abel,
      fun f g h a ↦ by rw [← sub_eq_zero.mpr (h1 f g h a)]; abel,
      fun f g h a ↦ sub_eq_zero.mpr (h3 f g h a).symm,
      fun f g h a ↦ sub_eq_zero.mpr (h4 f g h a).symm⟩⟩
theorem isPreLieCoalgebra_iff_isLeftSymmetric_dual_of_free [Module.Free R A]
    (δ : A →ₗ[R] A ⊗[R] A) :
    IsPreLieCoalgebra δ ↔ LinearMap.IsLeftSymmetric (dualMulOfComul δ) := by
  let b := Module.Free.chooseBasis R A; rw [isPreLieCoalgebra_iff, LinearMap.isLeftSymmetric_iff]
  refine ⟨fun h f g l ↦ LinearMap.ext fun a ↦ ?_,
    fun h a ↦ sub_eq_zero.mp <| eq_zero_of_dualTripleForm_eq_zero b fun f g l ↦ ?_⟩
  · have H := sub_eq_zero.mpr (congrArg (dualTripleForm f g l) (h a))
    simp only [map_sub, dualTripleForm_coassocRight, dualTripleForm_coassocLeft,
      dualTripleForm_swap12, LinearMap.sub_apply] at H ⊢
    exact sub_eq_zero.mp (by rw [← neg_eq_zero, ← H]; abel)
  · have H := sub_eq_zero.mpr (DFunLike.congr_fun (h f g l) a)
    simp only [map_sub, dualTripleForm_coassocRight, dualTripleForm_coassocLeft,
      dualTripleForm_swap12, LinearMap.sub_apply] at H ⊢; rw [← neg_eq_zero, ← H]; abel
end CoalgebraDuality
theorem isPreNovikovCoalgebra_iff_isPreNovikovPair_dual {k A : Type*} [Field k] [AddCommGroup A]
    [Module k A] (α β : A →ₗ[k] A ⊗[k] A) :
    IsPreNovikovCoalgebra α β ↔ IsPreNovikovPair (dualMulOfComul α) (dualMulOfComul β) :=
  isPreNovikovCoalgebra_iff_isPreNovikovPair_dual_of_free α β
theorem isPreLieCoalgebra_iff_isLeftSymmetric_dual {k A : Type*} [Field k] [AddCommGroup A]
    [Module k A] (δ : A →ₗ[k] A ⊗[k] A) :
    IsPreLieCoalgebra δ ↔ LinearMap.IsLeftSymmetric (dualMulOfComul δ) :=
  isPreLieCoalgebra_iff_isLeftSymmetric_dual_of_free δ

/-! ### 2. Completed Tensor Products, Row-Col Finiteness, Controlled Maps, and Bullet Products -/
/-- Completed tensor product `∏_{i, j ∈ ℤ} (𝒞 i ⊗[R] 𝒟 j)` of two `ℤ`-graded `R`-modules. -/
abbrev CompletedTensor (R : Type*) {C D : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] (𝒞 : ℤ → Submodule R C) (𝒟 : ℤ → Submodule R D) :=
  ∀ (i j : ℤ), 𝒞 i ⊗[R] 𝒟 j
/-- Completed triple tensor product `∏_{i, j, l ∈ ℤ} (𝒞 i ⊗[R] (𝒞 j ⊗[R] 𝒞 l))`. -/
abbrev CompletedTripleTensor (R : Type*) {C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    (𝒞 : ℤ → Submodule R C) := ∀ (i j l : ℤ), 𝒞 i ⊗[R] (𝒞 j ⊗[R] 𝒞 l)

section CompletedPermutations
variable (R : Type*) {C D : Type*} [CommRing R] [AddCommGroup C] [Module R C]
variable [AddCommGroup D] [Module R D] (𝒞 : ℤ → Submodule R C) (𝒟 : ℤ → Submodule R D)
/-- Completed twist equivalence `C \hat⊗ D ≃ₗ[R] D \hat⊗ C` sending `(t j i)` to `τ(t j i)`. -/
def completedFlip : CompletedTensor R 𝒞 𝒟 ≃ₗ[R] CompletedTensor R 𝒟 𝒞 :=
  { toFun := fun t i j ↦ TensorProduct.comm R (𝒞 j) (𝒟 i) (t j i)
    invFun := fun t i j ↦ TensorProduct.comm R (𝒟 j) (𝒞 i) (t j i)
    left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
    map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
@[simp, grind =] theorem completedFlip_apply (t : CompletedTensor R 𝒞 𝒟) (i j : ℤ) :
    completedFlip R 𝒞 𝒟 t i j = TensorProduct.comm R (𝒞 j) (𝒟 i) (t j i) := rfl
@[simp] theorem completedFlip_completedFlip (t : CompletedTensor R 𝒞 𝒟) :
    completedFlip R 𝒟 𝒞 (completedFlip R 𝒞 𝒟 t) = t := (completedFlip R 𝒞 𝒟).symm_apply_apply t
/-- Homogeneous `(i, j, l)`-piece equivalence swapping the first two tensor factors. -/
def swap12Piece (i j l : ℤ) : 𝒞 j ⊗[R] (𝒞 i ⊗[R] 𝒞 l) ≃ₗ[R] 𝒞 i ⊗[R] (𝒞 j ⊗[R] 𝒞 l) :=
  (TensorProduct.assoc R (𝒞 j) (𝒞 i) (𝒞 l)).symm ≪≫ₗ
    (TensorProduct.comm R (𝒞 j) (𝒞 i)).rTensor (𝒞 l) ≪≫ₗ TensorProduct.assoc R (𝒞 i) (𝒞 j) (𝒞 l)
/-- Completed permutation `\hatτ \hat⊗ id` swapping the first two tensor factors. -/
def completedSwap12 : CompletedTripleTensor R 𝒞 ≃ₗ[R] CompletedTripleTensor R 𝒞 :=
  let f (t : CompletedTripleTensor R 𝒞) (i j l : ℤ) := swap12Piece R 𝒞 i j l (t j i l)
  have hinv (t : CompletedTripleTensor R 𝒞) : f (f t) = t := funext₃ fun i j l ↦ by
    dsimp only [f, swap12Piece]; induction t i j l using tripleTensor_inductionOn <;> simp_all
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv
    map_add' := fun _ _ ↦ by ext; simp [f], map_smul' := fun _ _ ↦ by ext; simp [f] }
@[simp, grind =] theorem completedSwap12_apply (t : CompletedTripleTensor R 𝒞) (i j l : ℤ) :
    completedSwap12 R 𝒞 t i j l = TensorProduct.assoc R (𝒞 i) (𝒞 j) (𝒞 l)
      ((TensorProduct.comm R (𝒞 j) (𝒞 i)).rTensor (𝒞 l)
        ((TensorProduct.assoc R (𝒞 j) (𝒞 i) (𝒞 l)).symm (t j i l))) := rfl
@[simp] theorem completedSwap12_completedSwap12 (t : CompletedTripleTensor R 𝒞) :
    completedSwap12 R 𝒞 (completedSwap12 R 𝒞 t) = t := (completedSwap12 R 𝒞).symm_apply_apply t
/-- Completed permutation `id \hat⊗ \hatτ` swapping the last two tensor factors. -/
def completedSwap23 : CompletedTripleTensor R 𝒞 ≃ₗ[R] CompletedTripleTensor R 𝒞 :=
  let f (t : CompletedTripleTensor R 𝒞) (i j l : ℤ) :=
    (TensorProduct.comm R (𝒞 l) (𝒞 j)).lTensor (𝒞 i) (t i l j)
  have hinv (t : CompletedTripleTensor R 𝒞) : f (f t) = t := funext₃ fun i j l ↦ by
    dsimp only [f]; induction t i j l using tripleTensor_inductionOn <;> simp_all
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv
    map_add' := fun _ _ ↦ by ext; simp [f], map_smul' := fun _ _ ↦ by ext; simp [f] }
@[simp, grind =] theorem completedSwap23_apply (t : CompletedTripleTensor R 𝒞) (i j l : ℤ) :
    completedSwap23 R 𝒞 t i j l = (TensorProduct.comm R (𝒞 l) (𝒞 j)).lTensor (𝒞 i) (t i l j) := rfl
@[simp] theorem completedSwap23_completedSwap23 (t : CompletedTripleTensor R 𝒞) :
    completedSwap23 R 𝒞 (completedSwap23 R 𝒞 t) = t := (completedSwap23 R 𝒞).symm_apply_apply t
/-- Completed permutation `(1 3)` swapping the first and third tensor factors. -/
def completedSwap13 : CompletedTripleTensor R 𝒞 ≃ₗ[R] CompletedTripleTensor R 𝒞 :=
  completedSwap12 R 𝒞 ≪≫ₗ completedSwap23 R 𝒞 ≪≫ₗ completedSwap12 R 𝒞
theorem completedSwap13_def :
    completedSwap13 R 𝒞 = completedSwap12 R 𝒞 ≪≫ₗ completedSwap23 R 𝒞 ≪≫ₗ completedSwap12 R 𝒞 := rfl
theorem completedSwap23_completedSwap12_completedSwap23 (t : CompletedTripleTensor R 𝒞) :
    completedSwap23 R 𝒞 (completedSwap12 R 𝒞 (completedSwap23 R 𝒞 t)) = completedSwap13 R 𝒞 t := by
  ext i j l; simp only [completedSwap13_def, LinearEquiv.trans_apply, completedSwap12_apply,
    completedSwap23_apply]; induction t l j i using tripleTensor_inductionOn <;> simp_all
end CompletedPermutations

section RowColFiniteAndControlled
variable {R C C' D D' B L : Type*} [CommRing R] [AddCommGroup C] [Module R C]
variable [AddCommGroup C'] [Module R C'] [AddCommGroup D] [Module R D]
variable [AddCommGroup D'] [Module R D'] [AddCommGroup B] [Module R B] [AddCommGroup L] [Module R L]
private theorem finite_ne_zero_add {α : Type*} {M : α → Type*} [∀ x, AddZeroClass (M x)]
    {f g : ∀ x, M x} (hf : { x | f x ≠ 0 }.Finite) (hg : { x | g x ≠ 0 }.Finite) :
    { x | f x + g x ≠ 0 }.Finite := (hf.union hg).subset fun _ hx ↦ by
  by_contra h; simp only [Set.mem_union, Set.mem_ofPred, not_or, not_not] at h
  exact hx (by rw [h.1, h.2, add_zero])
private theorem finite_ne_zero_single {M : ℤ → Type*} [∀ i, Zero (M i)] (k : ℤ) {f : ∀ i, M i}
    (h : ∀ i, i ≠ k → f i = 0) : { i : ℤ | f i ≠ 0 }.Finite :=
  (Set.finite_singleton k).subset fun i hi ↦ by
    by_contra hik; rw [Set.mem_singleton_iff] at hik; exact hi (h i hik)

/-- A completed tensor is *row-and-column finite* if each row and column has finite support. -/
def IsRowColFinite {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
    (t : CompletedTensor R 𝒞 𝒟) : Prop :=
  (∀ j : ℤ, { i : ℤ | t i j ≠ 0 }.Finite) ∧ (∀ i : ℤ, { j : ℤ | t i j ≠ 0 }.Finite)
@[simp, grind =] theorem isRowColFinite_iff {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
    (t : CompletedTensor R 𝒞 𝒟) : IsRowColFinite t ↔
      (∀ j : ℤ, { i : ℤ | t i j ≠ 0 }.Finite) ∧ (∀ i : ℤ, { j : ℤ | t i j ≠ 0 }.Finite) := Iff.rfl
alias isRowColFinite_def := isRowColFinite_iff
namespace IsRowColFinite
variable {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
theorem zero : IsRowColFinite (0 : CompletedTensor R 𝒞 𝒟) := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
theorem add {t₁ t₂ : CompletedTensor R 𝒞 𝒟} (h₁ : IsRowColFinite t₁) (h₂ : IsRowColFinite t₂) :
    IsRowColFinite (t₁ + t₂) :=
  ⟨fun j ↦ finite_ne_zero_add (f := (t₁ · j)) (g := (t₂ · j)) (h₁.1 j) (h₂.1 j),
    fun i ↦ finite_ne_zero_add (f := t₁ i) (g := t₂ i) (h₁.2 i) (h₂.2 i)⟩
theorem neg {t : CompletedTensor R 𝒞 𝒟} (h : IsRowColFinite t) : IsRowColFinite (-t) :=
  ⟨fun j ↦ (h.1 j).subset fun _ hi ↦ by simpa using hi,
    fun i ↦ (h.2 i).subset fun _ hj ↦ by simpa using hj⟩
theorem sub {t₁ t₂ : CompletedTensor R 𝒞 𝒟} (h₁ : IsRowColFinite t₁) (h₂ : IsRowColFinite t₂) :
    IsRowColFinite (t₁ - t₂) := sub_eq_add_neg t₁ t₂ ▸ h₁.add h₂.neg
theorem smul (r : R) {t : CompletedTensor R 𝒞 𝒟} (h : IsRowColFinite t) : IsRowColFinite (r • t) :=
  ⟨fun j ↦ (h.1 j).subset fun _ hi h0 ↦ hi (by simp [h0]),
    fun i ↦ (h.2 i).subset fun _ hj h0 ↦ hj (by simp [h0])⟩
theorem completedFlip {t : CompletedTensor R 𝒞 𝒟} (h : IsRowColFinite t) :
    IsRowColFinite (Papers.arxiv_2507_00492.completedFlip R 𝒞 𝒟 t) :=
  ⟨fun j ↦ (h.2 j).subset fun _ hi h0 ↦ hi (by simp [completedFlip_apply, h0]),
    fun i ↦ (h.1 i).subset fun _ hj h0 ↦ hj (by simp [completedFlip_apply, h0])⟩
end IsRowColFinite
theorem isRowColFinite_completedFlip_iff {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
    (t : CompletedTensor R 𝒞 𝒟) : IsRowColFinite (completedFlip R 𝒞 𝒟 t) ↔ IsRowColFinite t :=
  ⟨fun h ↦ completedFlip_completedFlip R 𝒞 𝒟 t ▸ h.completedFlip, IsRowColFinite.completedFlip⟩

/-- A linear map `Δ` is a *completed coproduct* if every `Δ x` is row-and-column finite. -/
def IsCompletedCoproduct (ℬ : ℤ → Submodule R B) (Δ : B →ₗ[R] CompletedTensor R ℬ ℬ) : Prop :=
  ∀ x : B, IsRowColFinite (Δ x)
@[simp, grind =] theorem isCompletedCoproduct_iff (ℬ : ℤ → Submodule R B)
    (Δ : B →ₗ[R] CompletedTensor R ℬ ℬ) :
    IsCompletedCoproduct ℬ Δ ↔ ∀ x : B, IsRowColFinite (Δ x) := Iff.rfl
alias isCompletedCoproduct_def := isCompletedCoproduct_iff
theorem IsCompletedCoproduct.sub {ℬ : ℤ → Submodule R B} {Δ₁ Δ₂ : B →ₗ[R] CompletedTensor R ℬ ℬ}
    (h₁ : IsCompletedCoproduct ℬ Δ₁) (h₂ : IsCompletedCoproduct ℬ Δ₂) :
    IsCompletedCoproduct ℬ (Δ₁ - Δ₂) := fun x ↦ (h₁ x).sub (h₂ x)
theorem IsCompletedCoproduct.completedFlip {ℬ : ℤ → Submodule R B}
    {Δ : B →ₗ[R] CompletedTensor R ℬ ℬ} (h : IsCompletedCoproduct ℬ Δ) : IsCompletedCoproduct ℬ
      ((Papers.arxiv_2507_00492.completedFlip R (C := B) (D := B) ℬ ℬ).toLinearMap ∘ₗ Δ) :=
  fun x ↦ (h x).completedFlip

/-- A linear map `f : C →ₗ[R] C'` is *controlled* if each target degree receives nonzero
contributions from finitely many source degrees. -/
def IsControlledLinearMap (𝒞 : ℤ → Submodule R C) (𝒞' : ℤ → Submodule R C')
    [DirectSum.Decomposition 𝒞'] (f : C →ₗ[R] C') : Prop :=
  ∀ p : ℤ, { i : ℤ | (gradedProj 𝒞' p).comp (f.comp (𝒞 i).subtype) ≠ 0 }.Finite
@[simp, grind =] theorem isControlledLinearMap_iff (𝒞 : ℤ → Submodule R C)
    (𝒞' : ℤ → Submodule R C') [DirectSum.Decomposition 𝒞'] (f : C →ₗ[R] C') :
    IsControlledLinearMap 𝒞 𝒞' f ↔
      ∀ p : ℤ, { i : ℤ | (gradedProj 𝒞' p).comp (f.comp (𝒞 i).subtype) ≠ 0 }.Finite := Iff.rfl
alias isControlledLinearMap_def := isControlledLinearMap_iff
namespace IsControlledLinearMap
theorem id (𝒞 : ℤ → Submodule R C) [DirectSum.Decomposition 𝒞] :
    IsControlledLinearMap 𝒞 𝒞 LinearMap.id :=
  fun p ↦ finite_ne_zero_single p fun _ hi ↦ LinearMap.ext fun x ↦ gradedProj_coe_of_ne 𝒞 x hi
theorem zero (𝒞 : ℤ → Submodule R C) (𝒞' : ℤ → Submodule R C') [DirectSum.Decomposition 𝒞'] :
    IsControlledLinearMap 𝒞 𝒞' (0 : C →ₗ[R] C') := fun _ ↦ by simp
section
variable {𝒞 : ℤ → Submodule R C} {𝒞' : ℤ → Submodule R C'} [DirectSum.Decomposition 𝒞']
theorem add {f g : C →ₗ[R] C'} (hf : IsControlledLinearMap 𝒞 𝒞' f)
    (hg : IsControlledLinearMap 𝒞 𝒞' g) : IsControlledLinearMap 𝒞 𝒞' (f + g) := fun p ↦ by
  simpa only [LinearMap.add_comp, LinearMap.comp_add] using finite_ne_zero_add (hf p) (hg p)
theorem neg {f : C →ₗ[R] C'} (hf : IsControlledLinearMap 𝒞 𝒞' f) :
    IsControlledLinearMap 𝒞 𝒞' (-f) :=
  fun p ↦ (hf p).subset fun _ hi h0 ↦ hi (by simp [LinearMap.neg_comp, LinearMap.comp_neg, h0])
theorem sub {f g : C →ₗ[R] C'} (hf : IsControlledLinearMap 𝒞 𝒞' f)
    (hg : IsControlledLinearMap 𝒞 𝒞' g) : IsControlledLinearMap 𝒞 𝒞' (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
theorem smul (r : R) {f : C →ₗ[R] C'} (hf : IsControlledLinearMap 𝒞 𝒞' f) :
    IsControlledLinearMap 𝒞 𝒞' (r • f) := fun p ↦
  (hf p).subset fun _ hi h0 ↦ hi (by rw [LinearMap.smul_comp, LinearMap.comp_smul, h0, smul_zero])
end
theorem of_graded_mul_left (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : ∀ i j : ℤ, ∀ {u : L}, u ∈ ℒ i → ∀ {v : L}, v ∈ ℒ j → mul u v ∈ ℒ (i + j)) (u : L) :
    IsControlledLinearMap ℒ ℒ (mul u) := by
  induction u using DirectSum.Decomposition.inductionOn ℒ with
  | zero => rw [map_zero]; exact zero ℒ ℒ
  | @homogeneous k x =>
    exact fun p ↦ finite_ne_zero_single (p - k) fun i _ ↦
      LinearMap.ext fun y ↦ gradedProj_of_mem_ne ℒ (hmul k i x.2 y.2) (by omega)
  | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
theorem of_graded_mul_right (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : ∀ i j : ℤ, ∀ {u : L}, u ∈ ℒ i → ∀ {v : L}, v ∈ ℒ j → mul u v ∈ ℒ (i + j)) (u : L) :
    IsControlledLinearMap ℒ ℒ (mul.flip u) :=
  of_graded_mul_left ℒ (fun i j {_} hx {_} hy ↦ add_comm j i ▸ hmul j i hy hx) u
end IsControlledLinearMap

/-- Completed left map action `(f \hat⊗ id)`. -/
noncomputable def completedMapLeft (𝒞 : ℤ → Submodule R C) (𝒞' : ℤ → Submodule R C')
    (𝒟 : ℤ → Submodule R D) [DirectSum.Decomposition 𝒞']
    (f : C →ₗ[R] C') (t : CompletedTensor R 𝒞 𝒟) : CompletedTensor R 𝒞' 𝒟 :=
  fun p q ↦ ∑ᶠ i : ℤ, ((gradedProj 𝒞' p ∘ₗ f ∘ₗ (𝒞 i).subtype).rTensor (𝒟 q)) (t i q)
/-- Completed right map action `(id \hat⊗ g)`. -/
noncomputable def completedMapRight (𝒞 : ℤ → Submodule R C) (𝒟 : ℤ → Submodule R D)
    (𝒟' : ℤ → Submodule R D') [DirectSum.Decomposition 𝒟']
    (g : D →ₗ[R] D') (t : CompletedTensor R 𝒞 𝒟) : CompletedTensor R 𝒞 𝒟' :=
  fun p q ↦ ∑ᶠ j : ℤ, ((gradedProj 𝒟' q ∘ₗ g ∘ₗ (𝒟 j).subtype).lTensor (𝒞 p)) (t p j)

section MapLeftProps
variable (𝒞 : ℤ → Submodule R C) (𝒞' : ℤ → Submodule R C') (𝒟 : ℤ → Submodule R D)
variable [DirectSum.Decomposition 𝒞'] (f : C →ₗ[R] C')
theorem completedMapLeft_apply (t : CompletedTensor R 𝒞 𝒟) (p q : ℤ) :
    completedMapLeft 𝒞 𝒞' 𝒟 f t p q =
      ∑ᶠ i : ℤ, ((gradedProj 𝒞' p ∘ₗ f ∘ₗ (𝒞 i).subtype).rTensor (𝒟 q)) (t i q) := rfl
@[simp] theorem completedFlip_completedMapLeft (t : CompletedTensor R 𝒞 𝒟) :
    completedFlip R 𝒞' 𝒟 (completedMapLeft 𝒞 𝒞' 𝒟 f t) =
      completedMapRight 𝒟 𝒞 𝒞' f (completedFlip R 𝒞 𝒟 t) := by
  ext p q; simp only [completedFlip_apply, completedMapLeft_apply, completedMapRight]
  rw [AddEquivClass.map_finsum]; refine finsum_congr fun i ↦ ?_
  induction t i p using TensorProduct.inductionOn <;> simp_all
theorem completedMapLeft_add_of_rowColFinite {t₁ t₂ : CompletedTensor R 𝒞 𝒟}
    (ht₁ : IsRowColFinite t₁) (ht₂ : IsRowColFinite t₂) :
    completedMapLeft 𝒞 𝒞' 𝒟 f (t₁ + t₂) =
      completedMapLeft 𝒞 𝒞' 𝒟 f t₁ + completedMapLeft 𝒞 𝒞' 𝒟 f t₂ := by
  ext p q; simp only [completedMapLeft_apply, Pi.add_apply, map_add]
  exact finsum_add_distrib ((ht₁.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))
    ((ht₂.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))
end MapLeftProps
section MapRightProps
variable (𝒞 : ℤ → Submodule R C) (𝒟 : ℤ → Submodule R D) (𝒟' : ℤ → Submodule R D')
variable [DirectSum.Decomposition 𝒟'] (g : D →ₗ[R] D')
theorem completedMapRight_apply (t : CompletedTensor R 𝒞 𝒟) (p q : ℤ) :
    completedMapRight 𝒞 𝒟 𝒟' g t p q =
      ∑ᶠ j : ℤ, ((gradedProj 𝒟' q ∘ₗ g ∘ₗ (𝒟 j).subtype).lTensor (𝒞 p)) (t p j) := rfl
@[simp] theorem completedFlip_completedMapRight (t : CompletedTensor R 𝒞 𝒟) :
    completedFlip R 𝒞 𝒟' (completedMapRight 𝒞 𝒟 𝒟' g t) =
      completedMapLeft 𝒟 𝒟' 𝒞 g (completedFlip R 𝒞 𝒟 t) :=
  (completedFlip R 𝒟' 𝒞).injective <| by
    rw [completedFlip_completedFlip, completedFlip_completedMapLeft, completedFlip_completedFlip]
theorem completedMapRight_add_of_rowColFinite {t₁ t₂ : CompletedTensor R 𝒞 𝒟}
    (ht₁ : IsRowColFinite t₁) (ht₂ : IsRowColFinite t₂) : completedMapRight 𝒞 𝒟 𝒟' g (t₁ + t₂) =
      completedMapRight 𝒞 𝒟 𝒟' g t₁ + completedMapRight 𝒞 𝒟 𝒟' g t₂ :=
  (completedFlip R 𝒞 𝒟').injective <| by
    simpa only [map_add, completedFlip_completedMapRight] using
      completedMapLeft_add_of_rowColFinite 𝒟 𝒟' 𝒞 g ht₁.completedFlip ht₂.completedFlip
end MapRightProps

section MapBundledAndFinite
variable {𝒞 : ℤ → Submodule R C} {𝒞' : ℤ → Submodule R C'} [DirectSum.Decomposition 𝒞']
/-- Bundled `R`-linear map induced on the left by a controlled linear map `f`. -/
noncomputable def completedMapLeftLinear (𝒟 : ℤ → Submodule R D) {f : C →ₗ[R] C'}
    (hf : IsControlledLinearMap 𝒞 𝒞' f) : CompletedTensor R 𝒞 𝒟 →ₗ[R] CompletedTensor R 𝒞' 𝒟 where
  toFun := completedMapLeft 𝒞 𝒞' 𝒟 f
  map_add' _ _ := by
    ext p q; simp only [completedMapLeft_apply, Pi.add_apply, map_add]
    exact finsum_add_distrib ((hf p).subset fun _ hi h0 ↦ hi (by simp [h0]))
      ((hf p).subset fun _ hi h0 ↦ hi (by simp [h0]))
  map_smul' r _ := by
    ext p q; simp only [completedMapLeft_apply, Pi.smul_apply, map_smul, RingHom.id_apply]
    exact (smul_finsum' r ((hf p).subset fun _ hi h0 ↦ hi (by simp [h0]))).symm
@[simp, grind =] theorem completedMapLeftLinear_apply (𝒟 : ℤ → Submodule R D) {f : C →ₗ[R] C'}
    (hf : IsControlledLinearMap 𝒞 𝒞' f) (t : CompletedTensor R 𝒞 𝒟) :
    completedMapLeftLinear 𝒟 hf t = completedMapLeft 𝒞 𝒞' 𝒟 f t := rfl
private theorem finite_gradedProj_rTensor {𝒟 : ℤ → Submodule R D} (f : C →ₗ[R] C') (i q : ℤ)
    (u : 𝒞 i ⊗[R] 𝒟 q) :
    { p : ℤ | ((gradedProj 𝒞' p ∘ₗ f ∘ₗ (𝒞 i).subtype).rTensor (𝒟 q)) u ≠ 0 }.Finite := by
  classical
  induction u using TensorProduct.inductionOn with
  | tmul c _ => refine (DirectSum.decompose 𝒞' (f c.val)).support.finite_toSet.subset fun p hp ↦ ?_
                rw [Finset.mem_coe, DFinsupp.mem_support_toFun]
                exact fun h0 ↦ hp (by simp [gradedProj_apply, h0])
  | add _ _ ih₁ ih₂ => simpa only [map_add] using finite_ne_zero_add ih₁ ih₂
theorem IsRowColFinite.completedMapLeft {𝒟 : ℤ → Submodule R D} {f : C →ₗ[R] C'}
    (hf : IsControlledLinearMap 𝒞 𝒞' f) {t : CompletedTensor R 𝒞 𝒟} (ht : IsRowColFinite t) :
    IsRowColFinite (Papers.arxiv_2507_00492.completedMapLeft 𝒞 𝒞' 𝒟 f t) :=
  ⟨fun q ↦ ((ht.1 q).biUnion fun i _ ↦ finite_gradedProj_rTensor f i q (t i q)).subset fun _ hp ↦ by
      by_contra h; apply hp; refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      by_cases hi : t i q = 0 <;> [simp [hi]; (by_contra hne; exact h (Set.mem_biUnion hi hne))],
    fun p ↦ ((hf p).biUnion fun i _ ↦ ht.2 i).subset fun q hq ↦ by
      by_contra h; apply hq; refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      by_cases hi : gradedProj 𝒞' p ∘ₗ f ∘ₗ (𝒞 i).subtype = 0
      · simp [hi]
      · have h0 : t i q = 0 := by by_contra hne; exact h (Set.mem_biUnion hi hne)
        rw [h0, map_zero]⟩
end MapBundledAndFinite
section MapRightBundled
variable (𝒞 : ℤ → Submodule R C) {𝒟 : ℤ → Submodule R D} {𝒟' : ℤ → Submodule R D'}
variable [DirectSum.Decomposition 𝒟'] {g : D →ₗ[R] D'}
/-- Bundled `R`-linear map induced on the right by a controlled linear map `g`. -/
noncomputable def completedMapRightLinear (hg : IsControlledLinearMap 𝒟 𝒟' g) :
    CompletedTensor R 𝒞 𝒟 →ₗ[R] CompletedTensor R 𝒞 𝒟' :=
  (completedFlip R 𝒟' 𝒞).toLinearMap ∘ₗ completedMapLeftLinear 𝒞 hg ∘ₗ
    (completedFlip R 𝒞 𝒟).toLinearMap
@[simp, grind =] theorem completedMapRightLinear_apply (hg : IsControlledLinearMap 𝒟 𝒟' g)
    (t : CompletedTensor R 𝒞 𝒟) :
    completedMapRightLinear 𝒞 hg t = completedMapRight 𝒞 𝒟 𝒟' g t := by
  simp [completedMapRightLinear]
theorem IsRowColFinite.completedMapRight {𝒞 : ℤ → Submodule R C} (hg : IsControlledLinearMap 𝒟 𝒟' g)
    {t : CompletedTensor R 𝒞 𝒟} (ht : IsRowColFinite t) :
    IsRowColFinite (Papers.arxiv_2507_00492.completedMapRight 𝒞 𝒟 𝒟' g t) := by
  rw [← isRowColFinite_completedFlip_iff (𝒞 := 𝒞) (𝒟 := 𝒟'), completedFlip_completedMapRight]
  exact ht.completedFlip.completedMapLeft hg
end MapRightBundled
end RowColFiniteAndControlled

/-! ### 2B. Completed Coassociators, Bullet Products, and Trivial-Grading Bridges -/
section CompletedCoassocAndBullet
variable {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

section CoassocOps
variable {𝒞 : ℤ → Submodule R C}
/-- Homogeneous bidegree-`(p, q)` projection on `CompletedTensor R 𝒞 𝒞`. -/
def completedEntry (p q : ℤ) : CompletedTensor R 𝒞 𝒞 →ₗ[R] 𝒞 p ⊗[R] 𝒞 q :=
  LinearMap.proj q ∘ₗ LinearMap.proj p
@[simp, grind =] theorem completedEntry_apply (p q : ℤ) (t : CompletedTensor R 𝒞 𝒞) :
    completedEntry p q t = t p q := rfl
/-- Left completed coassociative composition `(Δ₁ \hat⊗ id)(Δ₂ x)`. -/
noncomputable def completedCoassocLeft (Δ₁ Δ₂ : C →ₗ[R] CompletedTensor R 𝒞 𝒞) (x : C) :
    CompletedTripleTensor R 𝒞 := fun p q r ↦ ∑ᶠ i : ℤ, TensorProduct.assoc R (𝒞 p) (𝒞 q) (𝒞 r)
      (((completedEntry p q ∘ₗ Δ₁ ∘ₗ (𝒞 i).subtype).rTensor (𝒞 r)) (Δ₂ x i r))
/-- Right completed coassociative composition `(id \hat⊗ Δ₁)(Δ₂ x)`. -/
noncomputable def completedCoassocRight (Δ₁ Δ₂ : C →ₗ[R] CompletedTensor R 𝒞 𝒞) (x : C) :
    CompletedTripleTensor R 𝒞 :=
  fun p q r ↦ ∑ᶠ j : ℤ, ((completedEntry q r ∘ₗ Δ₁ ∘ₗ (𝒞 j).subtype).lTensor (𝒞 p)) (Δ₂ x p j)
theorem completedCoassocLeft_apply (Δ₁ Δ₂ : C →ₗ[R] CompletedTensor R 𝒞 𝒞) (x : C) (p q r : ℤ) :
    completedCoassocLeft Δ₁ Δ₂ x p q r = ∑ᶠ i : ℤ, TensorProduct.assoc R (𝒞 p) (𝒞 q) (𝒞 r)
      (((completedEntry p q ∘ₗ Δ₁ ∘ₗ (𝒞 i).subtype).rTensor (𝒞 r)) (Δ₂ x i r)) := rfl
theorem completedCoassocRight_apply (Δ₁ Δ₂ : C →ₗ[R] CompletedTensor R 𝒞 𝒞) (x : C) (p q r : ℤ) :
    completedCoassocRight Δ₁ Δ₂ x p q r =
      ∑ᶠ j : ℤ, ((completedEntry q r ∘ₗ Δ₁ ∘ₗ (𝒞 j).subtype).lTensor (𝒞 p)) (Δ₂ x p j) := rfl
private theorem hasFiniteSupport_coassocLeft (Δ₁ : C →ₗ[R] CompletedTensor R 𝒞 𝒞)
    {t : CompletedTensor R 𝒞 𝒞} (ht : IsRowColFinite t) (p q r : ℤ) :
    Function.HasFiniteSupport fun i : ℤ ↦ TensorProduct.assoc R (𝒞 p) (𝒞 q) (𝒞 r)
      (((completedEntry p q ∘ₗ Δ₁ ∘ₗ (𝒞 i).subtype).rTensor (𝒞 r)) (t i r)) :=
  (ht.1 r).subset fun _ hi h0 ↦ hi (by simp [h0])
private theorem hasFiniteSupport_coassocRight (Δ₁ : C →ₗ[R] CompletedTensor R 𝒞 𝒞)
    {t : CompletedTensor R 𝒞 𝒞} (ht : IsRowColFinite t) (p q r : ℤ) :
    Function.HasFiniteSupport fun j : ℤ ↦
      ((completedEntry q r ∘ₗ Δ₁ ∘ₗ (𝒞 j).subtype).lTensor (𝒞 p)) (t p j) :=
  (ht.2 p).subset fun _ hj h0 ↦ hj (by simp [h0])

section CoassocBundled
variable (Δ₁ : C →ₗ[R] CompletedTensor R 𝒞 𝒞) {Δ₂ : C →ₗ[R] CompletedTensor R 𝒞 𝒞}
variable (h₂ : IsCompletedCoproduct 𝒞 Δ₂)
/-- Bundled `R`-linear map `x ↦ completedCoassocLeft Δ₁ Δ₂ x` for a completed coproduct `Δ₂`. -/
noncomputable def completedCoassocLeftLinear : C →ₗ[R] CompletedTripleTensor R 𝒞 where
  toFun := completedCoassocLeft Δ₁ Δ₂
  map_add' x y := funext₃ fun p q r ↦ by
    simpa only [completedCoassocLeft_apply, map_add, Pi.add_apply] using finsum_add_distrib
      (hasFiniteSupport_coassocLeft Δ₁ (h₂ x) p q r) (hasFiniteSupport_coassocLeft Δ₁ (h₂ y) p q r)
  map_smul' s x := funext₃ fun p q r ↦ by
    simpa only [completedCoassocLeft_apply, map_smul, Pi.smul_apply, RingHom.id_apply] using
      (smul_finsum' s (hasFiniteSupport_coassocLeft Δ₁ (h₂ x) p q r)).symm
/-- Bundled `R`-linear map `x ↦ completedCoassocRight Δ₁ Δ₂ x` for a completed coproduct `Δ₂`. -/
noncomputable def completedCoassocRightLinear : C →ₗ[R] CompletedTripleTensor R 𝒞 where
  toFun := completedCoassocRight Δ₁ Δ₂
  map_add' x y := funext₃ fun p q r ↦ by
    simpa only [completedCoassocRight_apply, map_add, Pi.add_apply] using finsum_add_distrib
      (hasFiniteSupport_coassocRight Δ₁ (h₂ x) p q r)
      (hasFiniteSupport_coassocRight Δ₁ (h₂ y) p q r)
  map_smul' s x := funext₃ fun p q r ↦ by
    simpa only [completedCoassocRight_apply, map_smul, Pi.smul_apply, RingHom.id_apply] using
      (smul_finsum' s (hasFiniteSupport_coassocRight Δ₁ (h₂ x) p q r)).symm
@[simp, grind =] theorem completedCoassocLeftLinear_apply (x : C) :
    completedCoassocLeftLinear Δ₁ h₂ x = completedCoassocLeft Δ₁ Δ₂ x := rfl
@[simp, grind =] theorem completedCoassocRightLinear_apply (x : C) :
    completedCoassocRightLinear Δ₁ h₂ x = completedCoassocRight Δ₁ Δ₂ x := rfl
end CoassocBundled

section CoassocAlgebraic
variable (Δ₁ Δ₁' Δ₂ Δ₂' : C →ₗ[R] CompletedTensor R 𝒞 𝒞)
theorem completedCoassocLeft_sub_left {x : C} (hx : IsRowColFinite (Δ₂ x)) :
    completedCoassocLeft (Δ₁ - Δ₁') Δ₂ x =
      completedCoassocLeft Δ₁ Δ₂ x - completedCoassocLeft Δ₁' Δ₂ x := funext₃ fun p q r ↦ by
  simpa only [completedCoassocLeft_apply, Pi.sub_apply, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.rTensor_sub, LinearMap.sub_apply, map_sub] using finsum_sub_distrib
      (hasFiniteSupport_coassocLeft Δ₁ hx p q r) (hasFiniteSupport_coassocLeft Δ₁' hx p q r)
theorem completedCoassocLeft_sub_right {x : C} (hx : IsRowColFinite (Δ₂ x))
    (hx' : IsRowColFinite (Δ₂' x)) : completedCoassocLeft Δ₁ (Δ₂ - Δ₂') x =
      completedCoassocLeft Δ₁ Δ₂ x - completedCoassocLeft Δ₁ Δ₂' x := funext₃ fun p q r ↦ by
  simpa only [completedCoassocLeft_apply, LinearMap.sub_apply, Pi.sub_apply, map_sub] using
    finsum_sub_distrib (hasFiniteSupport_coassocLeft Δ₁ hx p q r)
      (hasFiniteSupport_coassocLeft Δ₁ hx' p q r)
theorem completedCoassocRight_sub_left {x : C} (hx : IsRowColFinite (Δ₂ x)) :
    completedCoassocRight (Δ₁ - Δ₁') Δ₂ x =
      completedCoassocRight Δ₁ Δ₂ x - completedCoassocRight Δ₁' Δ₂ x := funext₃ fun p q r ↦ by
  simpa only [completedCoassocRight_apply, Pi.sub_apply, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.lTensor_sub, LinearMap.sub_apply] using finsum_sub_distrib
      (hasFiniteSupport_coassocRight Δ₁ hx p q r) (hasFiniteSupport_coassocRight Δ₁' hx p q r)
theorem completedCoassocRight_sub_right {x : C} (hx : IsRowColFinite (Δ₂ x))
    (hx' : IsRowColFinite (Δ₂' x)) : completedCoassocRight Δ₁ (Δ₂ - Δ₂') x =
      completedCoassocRight Δ₁ Δ₂ x - completedCoassocRight Δ₁ Δ₂' x := funext₃ fun p q r ↦ by
  simpa only [completedCoassocRight_apply, LinearMap.sub_apply, Pi.sub_apply, map_sub] using
    finsum_sub_distrib (hasFiniteSupport_coassocRight Δ₁ hx p q r)
      (hasFiniteSupport_coassocRight Δ₁ hx' p q r)
theorem completedCoassocLeft_comp_completedFlip (x : C) :
    completedCoassocLeft Δ₁ ((completedFlip R 𝒞 𝒞).toLinearMap ∘ₗ Δ₂) x =
      completedSwap23 R 𝒞 (completedSwap12 R 𝒞 (completedCoassocRight Δ₁ Δ₂ x)) := by
  ext p q r; simp only [completedCoassocLeft_apply, completedCoassocRight_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, completedFlip_apply, completedSwap23_apply,
    completedSwap12_apply]
  rw [AddEquivClass.map_finsum, AddEquivClass.map_finsum, AddEquivClass.map_finsum,
    AddEquivClass.map_finsum]; refine finsum_congr fun i ↦ ?_
  induction Δ₂ x r i using TensorProduct.inductionOn with
  | tmul _ v =>
    simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, completedEntry_apply, Submodule.coe_subtype]
    induction Δ₁ v p q using TensorProduct.inductionOn <;> [rfl; simp_all [add_tmul, tmul_add]]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
theorem completedCoassocRight_comp_completedFlip (x : C) :
    completedCoassocRight Δ₁ ((completedFlip R 𝒞 𝒞).toLinearMap ∘ₗ Δ₂) x =
      completedSwap12 R 𝒞 (completedSwap23 R 𝒞 (completedCoassocLeft Δ₁ Δ₂ x)) := by
  have h := completedCoassocLeft_comp_completedFlip Δ₁ ((completedFlip R 𝒞 𝒞).toLinearMap ∘ₗ Δ₂) x
  have hf : (completedFlip R 𝒞 𝒞).toLinearMap ∘ₗ (completedFlip R 𝒞 𝒞).toLinearMap ∘ₗ Δ₂ = Δ₂ := by
    ext; simp
  rw [hf] at h; simpa using congrArg (completedSwap12 R 𝒞) (congrArg (completedSwap23 R 𝒞) h.symm)
theorem completedCoassocLeft_completedFlip_comp (x : C) :
    completedCoassocLeft ((completedFlip R 𝒞 𝒞).toLinearMap ∘ₗ Δ₁) Δ₂ x =
      completedSwap12 R 𝒞 (completedCoassocLeft Δ₁ Δ₂ x) := by
  ext p q r; simp only [completedCoassocLeft_apply, completedSwap12_apply]
  rw [AddEquivClass.map_finsum, AddEquivClass.map_finsum, AddEquivClass.map_finsum]
  refine finsum_congr fun i ↦ ?_; induction Δ₂ x i r using TensorProduct.inductionOn with
  | tmul u _ => simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
                  completedEntry_apply, completedFlip_apply, Submodule.coe_subtype]
                induction Δ₁ u q p using TensorProduct.inductionOn <;> [rfl; simp_all [add_tmul]]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
theorem completedCoassocRight_completedFlip_comp (x : C) :
    completedCoassocRight ((completedFlip R 𝒞 𝒞).toLinearMap ∘ₗ Δ₁) Δ₂ x =
      completedSwap23 R 𝒞 (completedCoassocRight Δ₁ Δ₂ x) := by
  ext p q r; simp only [completedCoassocRight_apply, completedSwap23_apply]
  rw [AddEquivClass.map_finsum]; refine finsum_congr fun j ↦ ?_
  induction Δ₂ x p j using TensorProduct.inductionOn <;> simp_all
end CoassocAlgebraic
end CoassocOps

section BulletProducts
variable (A : Type*) [AddCommGroup A] [Module R A]
variable (ℬ : ℤ → Submodule R B) [DirectSum.Decomposition ℬ]
/-- Piece-level `R`-linear equivalence underlying the binary bullet product. -/
def bullet2PieceEquiv (i j : ℤ) :
    (A ⊗[R] A) ⊗[R] (ℬ i ⊗[R] ℬ j) ≃ₗ[R] tensorGrading A ℬ i ⊗[R] tensorGrading A ℬ j :=
  TensorProduct.tensorTensorTensorComm R A A (ℬ i) (ℬ j) ≪≫ₗ
    TensorProduct.congr (tensorGradingPieceEquiv A ℬ i) (tensorGradingPieceEquiv A ℬ j)
@[simp] theorem bullet2PieceEquiv_tmul (i j : ℤ) (a₁ a₂ : A) (b₁ : ℬ i) (b₂ : ℬ j) :
    bullet2PieceEquiv A ℬ i j ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (b₁ ⊗ₜ[R] b₂)) =
      tensorGradingPieceEquiv A ℬ i (a₁ ⊗ₜ[R] b₁) ⊗ₜ[R]
        tensorGradingPieceEquiv A ℬ j (a₂ ⊗ₜ[R] b₂) := rfl
/-- Piece-level `R`-linear equivalence underlying the ternary bullet product. -/
def bullet3PieceEquiv (i j l : ℤ) :
    (A ⊗[R] (A ⊗[R] A)) ⊗[R] (ℬ i ⊗[R] (ℬ j ⊗[R] ℬ l)) ≃ₗ[R]
      tensorGrading A ℬ i ⊗[R] (tensorGrading A ℬ j ⊗[R] tensorGrading A ℬ l) :=
  TensorProduct.tensorTensorTensorComm R A (A ⊗[R] A) (ℬ i) (ℬ j ⊗[R] ℬ l) ≪≫ₗ
    TensorProduct.congr (tensorGradingPieceEquiv A ℬ i) (bullet2PieceEquiv A ℬ j l)
/-- Binary bullet product `(A ⊗ A) →ₗ CompletedTensor R ℬ ℬ →ₗ CompletedTensor R ...`. -/
def bullet2 : (A ⊗[R] A) →ₗ[R] CompletedTensor R ℬ ℬ →ₗ[R]
    CompletedTensor R (tensorGrading A ℬ) (tensorGrading A ℬ) :=
  LinearMap.mk₂ R (fun u t i j ↦ bullet2PieceEquiv A ℬ i j (u ⊗ₜ[R] t i j))
    (fun _ _ _ ↦ by ext; simp [add_tmul]) (fun _ _ _ ↦ by ext; simp [smul_tmul])
    (fun _ _ _ ↦ by ext; simp [tmul_add]) (fun _ _ _ ↦ by ext; simp [tmul_smul])
/-- Ternary bullet product `(A ⊗ (A ⊗ A)) →ₗ CompletedTripleTensor R ℬ →ₗ ...`. -/
def bullet3 : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] CompletedTripleTensor R ℬ →ₗ[R]
    CompletedTripleTensor R (tensorGrading A ℬ) :=
  LinearMap.mk₂ R (fun w s i j l ↦ bullet3PieceEquiv A ℬ i j l (w ⊗ₜ[R] s i j l))
    (fun _ _ _ ↦ by ext; simp [add_tmul]) (fun _ _ _ ↦ by ext; simp [smul_tmul])
    (fun _ _ _ ↦ by ext; simp [tmul_add]) (fun _ _ _ ↦ by ext; simp [tmul_smul])
@[simp, grind =] theorem bullet2_apply (u : A ⊗[R] A) (t : CompletedTensor R ℬ ℬ) (i j : ℤ) :
    bullet2 A ℬ u t i j = bullet2PieceEquiv A ℬ i j (u ⊗ₜ[R] t i j) := by simp [bullet2]
@[simp, grind =] theorem bullet3_apply (w : A ⊗[R] (A ⊗[R] A)) (s : CompletedTripleTensor R ℬ)
    (i j l : ℤ) : bullet3 A ℬ w s i j l = bullet3PieceEquiv A ℬ i j l (w ⊗ₜ[R] s i j l) := by
  simp [bullet3]
/-- Inverse tridegree-`(p, q, r)` piece projection onto `(A ⊗ (A ⊗ A)) ⊗ (ℬ p ⊗ (ℬ q ⊗ ℬ r))`. -/
def unbullet3 (p q r : ℤ) : CompletedTripleTensor R (tensorGrading A ℬ) →ₗ[R]
    (A ⊗[R] (A ⊗[R] A)) ⊗[R] (ℬ p ⊗[R] (ℬ q ⊗[R] ℬ r)) :=
  (bullet3PieceEquiv A ℬ p q r).symm.toLinearMap ∘ₗ
    LinearMap.proj r ∘ₗ LinearMap.proj q ∘ₗ LinearMap.proj p
@[simp] theorem unbullet3_bullet3 (p q r : ℤ) (w : A ⊗[R] (A ⊗[R] A))
    (s : CompletedTripleTensor R ℬ) : unbullet3 A ℬ p q r (bullet3 A ℬ w s) = w ⊗ₜ[R] s p q r := by
  simp [unbullet3]
@[simp] theorem unbullet3_completedSwap12 (p q r : ℤ)
    (S : CompletedTripleTensor R (tensorGrading A ℬ)) :
    unbullet3 A ℬ p q r (completedSwap12 R (tensorGrading A ℬ) S) =
      TensorProduct.congr (swap12 R A) (swap12Piece R ℬ p q r) (unbullet3 A ℬ q p r S) := by
  obtain ⟨u, hu⟩ := (bullet3PieceEquiv A ℬ q p r).surjective (S q p r)
  apply (bullet3PieceEquiv A ℬ p q r).injective
  simp only [unbullet3, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
    completedSwap12_apply, ← hu, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  clear hu; induction u using TensorProduct.inductionOn with
  | tmul w s => induction w using tripleTensor_inductionOn with
    | tmul _ _ _ => induction s using tripleTensor_inductionOn <;> [rfl; simp_all [tmul_add]]
    | add _ _ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
@[simp, grind =] theorem completedFlip_bullet2 (u : A ⊗[R] A) (t : CompletedTensor R ℬ ℬ) :
    completedFlip R (tensorGrading A ℬ) (tensorGrading A ℬ) (bullet2 A ℬ u t) =
      bullet2 A ℬ (TensorProduct.comm R A A u) (completedFlip R ℬ ℬ t) := by
  ext i j; simp only [completedFlip_apply, bullet2_apply]
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => induction t j i using TensorProduct.inductionOn <;> [rfl; simp_all [tmul_add]]
  | add _ _ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
@[simp, grind =] theorem completedSwap23_bullet3 (w : A ⊗[R] (A ⊗[R] A))
    (s : CompletedTripleTensor R ℬ) :
    completedSwap23 R (tensorGrading A ℬ) (bullet3 A ℬ w s) =
      bullet3 A ℬ (swap23 R A w) (completedSwap23 R ℬ s) := by
  ext i j l; simp only [completedSwap23_apply, bullet3_apply]
  induction w using tripleTensor_inductionOn with
  | tmul _ _ _ => induction s i l j using tripleTensor_inductionOn <;> [rfl; simp_all [tmul_add]]
  | add _ _ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
end BulletProducts
theorem completedTripleTensor_tensorGrading_ext {A : Type*} [AddCommGroup A] [Module R A]
    {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition ℬ]
    {S₁ S₂ : CompletedTripleTensor R (tensorGrading A ℬ)}
    (h : ∀ p q r : ℤ, unbullet3 A ℬ p q r S₁ = unbullet3 A ℬ p q r S₂) : S₁ = S₂ :=
  funext₃ fun p q r ↦ (bullet3PieceEquiv A ℬ p q r).symm.injective (h p q r)
theorem IsRowColFinite.bullet2 {A : Type*} [AddCommGroup A] [Module R A] {ℬ : ℤ → Submodule R B}
    [DirectSum.Decomposition ℬ] (u : A ⊗[R] A) {t : CompletedTensor R ℬ ℬ} (ht : IsRowColFinite t) :
    IsRowColFinite (Papers.arxiv_2507_00492.bullet2 A ℬ u t) :=
  ⟨fun j ↦ (ht.1 j).subset fun _ hi h0 ↦ hi (by simp [h0]),
    fun i ↦ (ht.2 i).subset fun _ hj h0 ↦ hj (by simp [h0])⟩
@[simp, grind =] theorem completedSwap12_bullet3 (A : Type*) [AddCommGroup A] [Module R A]
    (ℬ : ℤ → Submodule R B) [DirectSum.Decomposition ℬ] (w : A ⊗[R] (A ⊗[R] A))
    (s : CompletedTripleTensor R ℬ) :
    completedSwap12 R (tensorGrading A ℬ) (bullet3 A ℬ w s) =
      bullet3 A ℬ (swap12 R A w) (completedSwap12 R ℬ s) :=
  completedTripleTensor_tensorGrading_ext fun _ _ _ ↦ by
    rw [unbullet3_completedSwap12, unbullet3_bullet3, unbullet3_bullet3]; rfl

section TensorCompletedComul
variable {A : Type*} [AddCommGroup A] [Module R A]
private theorem coassocLeft_comp_comm (ϕ ψ : A →ₗ[R] A ⊗[R] A) (a : A) :
    coassocLeft ϕ ((TensorProduct.comm R A A).toLinearMap ∘ₗ ψ) a =
      swap23 R A (swap12 R A (coassocRight ϕ ψ a)) := by
  rw [coassocLeft_apply, coassocRight_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction ψ a using TensorProduct.inductionOn with
  | tmul _ y => simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
                induction ϕ y using TensorProduct.inductionOn <;> simp_all [add_tmul, tmul_add]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
/-- Completed tensor comultiplication `a ⊗ₜ x ↦ bullet2 A ℬ (γ a) (Δ x)` on `A ⊗[R] B`. -/
def tensorCompletedComul (ℬ : ℤ → Submodule R B) [DirectSum.Decomposition ℬ]
    (γ : A →ₗ[R] A ⊗[R] A) (Δ : B →ₗ[R] CompletedTensor R ℬ ℬ) :
    (A ⊗[R] B) →ₗ[R] CompletedTensor R (tensorGrading A ℬ) (tensorGrading A ℬ) :=
  TensorProduct.lift ((bullet2 A ℬ).compl₁₂ γ Δ)
@[simp, grind =] theorem tensorCompletedComul_tmul (ℬ : ℤ → Submodule R B)
    [DirectSum.Decomposition ℬ] (γ : A →ₗ[R] A ⊗[R] A) (Δ : B →ₗ[R] CompletedTensor R ℬ ℬ)
    (a : A) (x : B) : tensorCompletedComul ℬ γ Δ (a ⊗ₜ[R] x) = bullet2 A ℬ (γ a) (Δ x) := rfl
theorem IsCompletedCoproduct.tensorCompletedComul {ℬ : ℤ → Submodule R B}
    [DirectSum.Decomposition ℬ] (γ : A →ₗ[R] A ⊗[R] A)
    {Δ : B →ₗ[R] CompletedTensor R ℬ ℬ} (hΔ : IsCompletedCoproduct ℬ Δ) :
    IsCompletedCoproduct (tensorGrading A ℬ)
      (Papers.arxiv_2507_00492.tensorCompletedComul ℬ γ Δ) := fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul a x => exact (hΔ x).bullet2 (γ a)
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
section CoassocTensorComul
variable {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition ℬ]
variable (γ₁ γ₂ : A →ₗ[R] A ⊗[R] A) (Δ₁ Δ₂ : B →ₗ[R] CompletedTensor R ℬ ℬ) (a : A)
theorem completedCoassocLeft_tensorCompletedComul {x : B} (hx : IsRowColFinite (Δ₂ x)) :
    completedCoassocLeft (tensorCompletedComul ℬ γ₁ Δ₁) (tensorCompletedComul ℬ γ₂ Δ₂) (a ⊗ₜ[R] x) =
      bullet3 A ℬ (coassocLeft γ₁ γ₂ a) (completedCoassocLeft Δ₁ Δ₂ x) := by
  ext p q r; simp only [completedCoassocLeft_apply, tensorCompletedComul_tmul, bullet2_apply,
    bullet3_apply, coassocLeft_apply]
  let mkL := (bullet3PieceEquiv A ℬ p q r).toLinearMap ∘ₗ
    TensorProduct.mk R _ _ (TensorProduct.assoc R A A A (γ₁.rTensor A (γ₂ a)))
  change _ = mkL (∑ᶠ i : ℤ, TensorProduct.assoc R (ℬ p) (ℬ q) (ℬ r)
    (((completedEntry p q ∘ₗ Δ₁ ∘ₗ (ℬ i).subtype).rTensor (ℬ r)) (Δ₂ x i r)))
  rw [map_finsum mkL (hasFiniteSupport_coassocLeft Δ₁ hx p q r)]; refine finsum_congr fun i ↦ ?_
  dsimp only [mkL]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mk_apply]
  induction γ₂ a using TensorProduct.inductionOn with
  | tmul a₁ _ => induction Δ₂ x i r using TensorProduct.inductionOn with
    | tmul b₁ _ =>
      simp only [bullet2PieceEquiv, LinearEquiv.trans_apply, tensorTensorTensorComm_tmul,
        TensorProduct.congr_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        completedEntry_apply, Submodule.coe_subtype, val_tensorGradingPieceEquiv_tmul,
        tensorCompletedComul_tmul, bullet2_apply]
      induction γ₁ a₁ using TensorProduct.inductionOn with
      | tmul _ _ => induction Δ₁ (b₁ : B) p q using TensorProduct.inductionOn <;>
          [rfl; simp_all [tmul_add, add_tmul]]
      | add _ _ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
theorem completedCoassocRight_tensorCompletedComul {x : B} (hx : IsRowColFinite (Δ₂ x)) :
    completedCoassocRight (tensorCompletedComul ℬ γ₁ Δ₁) (tensorCompletedComul ℬ γ₂ Δ₂)
        (a ⊗ₜ[R] x) = bullet3 A ℬ (coassocRight γ₁ γ₂ a) (completedCoassocRight Δ₁ Δ₂ x) := by
  have hf : (completedFlip R _ _).toLinearMap ∘ₗ tensorCompletedComul ℬ γ₂ Δ₂ =
      tensorCompletedComul ℬ ((TensorProduct.comm R A A).toLinearMap ∘ₗ γ₂)
        ((completedFlip R ℬ ℬ).toLinearMap ∘ₗ Δ₂) :=
    TensorProduct.ext' fun _ _ ↦ completedFlip_bullet2 _ _ _ _
  apply (completedSwap12 R _).injective; apply (completedSwap23 R _).injective
  rw [← completedCoassocLeft_comp_completedFlip, hf,
    completedCoassocLeft_tensorCompletedComul _ _ _ _ a hx.completedFlip, completedSwap12_bullet3,
    completedSwap23_bullet3, coassocLeft_comp_comm, completedCoassocLeft_comp_completedFlip]
end CoassocTensorComul
end TensorCompletedComul
end CompletedCoassocAndBullet

section TrivialGradingEquiv
variable (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B]
/-- Under `trivialGrading R B`, `CompletedTensor` is linearly equivalent to `B ⊗[R] B`. -/
def completedTensorTrivialEquiv :
    CompletedTensor R (trivialGrading R B) (trivialGrading R B) ≃ₗ[R] B ⊗[R] B :=
  let e0 := TensorProduct.congr (trivialGradingPieceZeroEquiv R B)
    (trivialGradingPieceZeroEquiv R B)
  { toFun := fun t ↦ e0.symm (t 0 0), invFun := fun | u, 0, 0 => e0 u | _, _, _ => 0
    left_inv := fun t ↦ funext₂ fun i j ↦ by
      obtain rfl | hi := eq_or_ne i 0; swap
      · have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hi; exact Subsingleton.elim _ _
      obtain rfl | hj := eq_or_ne j 0; · exact e0.apply_symm_apply (t 0 0)
      have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hj; exact Subsingleton.elim _ _
    right_inv := e0.symm_apply_apply, map_add' := fun t₁ t₂ ↦ e0.symm.map_add (t₁ 0 0) (t₂ 0 0)
    map_smul' := fun r t ↦ e0.symm.map_smul r (t 0 0) }
@[simp] theorem completedTensorTrivialEquiv_apply
    (t : CompletedTensor R (trivialGrading R B) (trivialGrading R B)) :
    completedTensorTrivialEquiv R B t =
      (TensorProduct.congr (trivialGradingPieceZeroEquiv R B)
        (trivialGradingPieceZeroEquiv R B)).symm (t 0 0) := rfl
@[simp] theorem completedTensorTrivialEquiv_symm_apply (u : B ⊗[R] B) :
    (completedTensorTrivialEquiv R B).symm u 0 0 =
      TensorProduct.congr (trivialGradingPieceZeroEquiv R B)
        (trivialGradingPieceZeroEquiv R B) u := rfl
@[simp] theorem completedTensorTrivialEquiv_symm_of_ne {u : B ⊗[R] B} {i j : ℤ}
    (h : i ≠ 0 ∨ j ≠ 0) : (completedTensorTrivialEquiv R B).symm u i j = 0 := by
  rcases h with hi | hj
  · have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hi; exact Subsingleton.elim _ _
  · have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hj; exact Subsingleton.elim _ _
/-- Under `trivialGrading R B`, `CompletedTripleTensor` is equivalent to `B ⊗[R] (B ⊗[R] B)`. -/
def completedTripleTensorTrivialEquiv :
    CompletedTripleTensor R (trivialGrading R B) ≃ₗ[R] B ⊗[R] (B ⊗[R] B) :=
  let e3 := TensorProduct.congr (trivialGradingPieceZeroEquiv R B)
    (TensorProduct.congr (trivialGradingPieceZeroEquiv R B) (trivialGradingPieceZeroEquiv R B))
  { toFun := fun s ↦ e3.symm (s 0 0 0), invFun := fun | w, 0, 0, 0 => e3 w | _, _, _, _ => 0
    left_inv := fun s ↦ funext₃ fun i j l ↦ by
      obtain rfl | hi := eq_or_ne i 0; swap
      · have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hi; exact Subsingleton.elim _ _
      obtain rfl | hj := eq_or_ne j 0; swap
      · have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hj; exact Subsingleton.elim _ _
      obtain rfl | hl := eq_or_ne l 0; · exact e3.apply_symm_apply (s 0 0 0)
      have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hl; exact Subsingleton.elim _ _
    right_inv := e3.symm_apply_apply, map_add' := fun s₁ s₂ ↦ e3.symm.map_add (s₁ 0 0 0) (s₂ 0 0 0)
    map_smul' := fun r s ↦ e3.symm.map_smul r (s 0 0 0) }
theorem isRowColFinite_trivialGrading
    (t : CompletedTensor R (trivialGrading R B) (trivialGrading R B)) : IsRowColFinite t :=
  ⟨fun _ ↦ finite_ne_zero_single 0 fun _ hi ↦
      have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hi; Subsingleton.elim _ 0,
    fun _ ↦ finite_ne_zero_single 0 fun _ hj ↦
      have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hj; Subsingleton.elim _ 0⟩
end TrivialGradingEquiv

/-! ### 3. Completed Coalgebras, Laurent Completed Coproduct, and Coalgebra Affinization -/
section CompletedCoalgebras
variable {R B B' L : Type*} [CommRing R] [AddCommGroup B] [Module R B]
variable [AddCommGroup B'] [Module R B'] [AddCommGroup L] [Module R L]

/-- Completed right Novikov `R`-codialgebra predicate on `(B, Δa, Δb)`. -/
def IsCompletedRightNovikovCodialgebra (ℬ : ℤ → Submodule R B)
    (Δa Δb : B →ₗ[R] CompletedTensor R ℬ ℬ) : Prop :=
  IsCompletedCoproduct ℬ Δa ∧ IsCompletedCoproduct ℬ Δb ∧
    (∀ x, completedCoassocRight Δb Δb x = completedSwap12 R ℬ (completedCoassocRight Δb Δb x)) ∧
    (∀ x, completedCoassocRight Δa Δb x = completedSwap12 R ℬ (completedCoassocRight Δa Δa x)) ∧
    (∀ x, completedCoassocLeft Δb Δb x = completedCoassocLeft Δa Δb x) ∧
    (∀ x, completedCoassocRight Δb Δa x = completedCoassocRight Δa Δa x) ∧
    (∀ x, completedCoassocRight Δb Δb x - completedSwap23 R ℬ (completedCoassocRight Δa Δb x) =
      completedCoassocLeft Δb Δb x - completedSwap23 R ℬ (completedCoassocLeft Δb Δa x)) ∧
    (∀ x, completedCoassocRight Δb Δa x - completedSwap23 R ℬ (completedCoassocRight Δa Δa x) =
      completedCoassocLeft Δa Δa x - completedSwap23 R ℬ (completedCoassocLeft Δa Δa x))
@[simp, grind =] theorem isCompletedRightNovikovCodialgebra_iff (ℬ : ℤ → Submodule R B)
    (Δa Δb : B →ₗ[R] CompletedTensor R ℬ ℬ) : IsCompletedRightNovikovCodialgebra ℬ Δa Δb ↔
      IsCompletedCoproduct ℬ Δa ∧ IsCompletedCoproduct ℬ Δb ∧
        (∀ x, completedCoassocRight Δb Δb x = completedSwap12 R ℬ (completedCoassocRight Δb Δb x)) ∧
        (∀ x, completedCoassocRight Δa Δb x = completedSwap12 R ℬ (completedCoassocRight Δa Δa x)) ∧
        (∀ x, completedCoassocLeft Δb Δb x = completedCoassocLeft Δa Δb x) ∧
        (∀ x, completedCoassocRight Δb Δa x = completedCoassocRight Δa Δa x) ∧
        (∀ x, completedCoassocRight Δb Δb x - completedSwap23 R ℬ (completedCoassocRight Δa Δb x) =
          completedCoassocLeft Δb Δb x - completedSwap23 R ℬ (completedCoassocLeft Δb Δa x)) ∧
        (∀ x, completedCoassocRight Δb Δa x - completedSwap23 R ℬ (completedCoassocRight Δa Δa x) =
          completedCoassocLeft Δa Δa x - completedSwap23 R ℬ (completedCoassocLeft Δa Δa x)) :=
  Iff.rfl
alias isCompletedRightNovikovCodialgebra_def := isCompletedRightNovikovCodialgebra_iff

/-- Completed right Novikov `R`-coalgebra predicate on `(B, Δ)`. -/
def IsCompletedRightNovikovCoalgebra (ℬ : ℤ → Submodule R B)
    (Δ : B →ₗ[R] CompletedTensor R ℬ ℬ) : Prop :=
  IsCompletedCoproduct ℬ Δ ∧
    (∀ x, completedCoassocLeft Δ Δ x - completedSwap23 R ℬ (completedCoassocLeft Δ Δ x) =
      completedCoassocRight Δ Δ x - completedSwap23 R ℬ (completedCoassocRight Δ Δ x)) ∧
    (∀ x, completedCoassocRight Δ Δ x = completedSwap12 R ℬ (completedCoassocRight Δ Δ x))
@[simp, grind =] theorem isCompletedRightNovikovCoalgebra_iff (ℬ : ℤ → Submodule R B)
    (Δ : B →ₗ[R] CompletedTensor R ℬ ℬ) :
    IsCompletedRightNovikovCoalgebra ℬ Δ ↔ IsCompletedCoproduct ℬ Δ ∧
      (∀ x, completedCoassocLeft Δ Δ x - completedSwap23 R ℬ (completedCoassocLeft Δ Δ x) =
        completedCoassocRight Δ Δ x - completedSwap23 R ℬ (completedCoassocRight Δ Δ x)) ∧
      (∀ x, completedCoassocRight Δ Δ x = completedSwap12 R ℬ (completedCoassocRight Δ Δ x)) :=
  Iff.rfl
alias isCompletedRightNovikovCoalgebra_def := isCompletedRightNovikovCoalgebra_iff
@[grind =] theorem isCompletedRightNovikovCodialgebra_same_iff (ℬ : ℤ → Submodule R B)
    (Δ : B →ₗ[R] CompletedTensor R ℬ ℬ) :
    IsCompletedRightNovikovCodialgebra ℬ Δ Δ ↔ IsCompletedRightNovikovCoalgebra ℬ Δ :=
  ⟨fun ⟨hΔ, _, h1, _, _, _, h5, _⟩ ↦ ⟨hΔ, fun x ↦ (h5 x).symm, h1⟩, fun ⟨hΔ, h1, h2⟩ ↦
    ⟨hΔ, hΔ, h2, h2, fun _ ↦ rfl, fun _ ↦ rfl, fun x ↦ (h1 x).symm, fun x ↦ (h1 x).symm⟩⟩

/-- Completed left pre-Lie `R`-coalgebra predicate on `(L, δ)`. -/
def IsCompletedPreLieCoalgebra (ℒ : ℤ → Submodule R L) (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) : Prop :=
  IsCompletedCoproduct ℒ δ ∧
    ∀ a, completedCoassocRight δ δ a - completedSwap12 R ℒ (completedCoassocRight δ δ a) =
      completedCoassocLeft δ δ a - completedSwap12 R ℒ (completedCoassocLeft δ δ a)
@[simp, grind =] theorem isCompletedPreLieCoalgebra_iff (ℒ : ℤ → Submodule R L)
    (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) : IsCompletedPreLieCoalgebra ℒ δ ↔
      IsCompletedCoproduct ℒ δ ∧
        ∀ a, completedCoassocRight δ δ a - completedSwap12 R ℒ (completedCoassocRight δ δ a) =
          completedCoassocLeft δ δ a - completedSwap12 R ℒ (completedCoassocLeft δ δ a) := Iff.rfl
alias isCompletedPreLieCoalgebra_def := isCompletedPreLieCoalgebra_iff

section TrivialGradingBridges
/-- Completed coproduct on `trivialGrading R B` associated to `Δ : B →ₗ[R] B ⊗[R] B`. -/
def trivialCompletedCoproduct (Δ : B →ₗ[R] B ⊗[R] B) :
    B →ₗ[R] CompletedTensor R (trivialGrading R B) (trivialGrading R B) :=
  (completedTensorTrivialEquiv R B).symm.toLinearMap ∘ₗ Δ
@[simp, grind =] theorem trivialCompletedCoproduct_apply (Δ : B →ₗ[R] B ⊗[R] B) (x : B) :
    trivialCompletedCoproduct Δ x = (completedTensorTrivialEquiv R B).symm (Δ x) := rfl
private theorem trivialCompletedCoproduct_zero (Δ : B →ₗ[R] B ⊗[R] B) (x : B) :
    trivialCompletedCoproduct Δ x 0 0 = TensorProduct.congr (trivialGradingPieceZeroEquiv R B)
      (trivialGradingPieceZeroEquiv R B) (Δ x) := rfl
private theorem trivialTripleEquiv_def (s : CompletedTripleTensor R (trivialGrading R B)) :
    completedTripleTensorTrivialEquiv R B s =
      (TensorProduct.congr (trivialGradingPieceZeroEquiv R B) (TensorProduct.congr
        (trivialGradingPieceZeroEquiv R B) (trivialGradingPieceZeroEquiv R B))).symm (s 0 0 0) :=
  rfl
private theorem trivialEquiv_coassocLeft (Δ₁ Δ₂ : B →ₗ[R] B ⊗[R] B) (x : B) :
    completedTripleTensorTrivialEquiv R B
        (completedCoassocLeft (trivialCompletedCoproduct Δ₁) (trivialCompletedCoproduct Δ₂) x) =
      coassocLeft Δ₁ Δ₂ x := by
  rw [trivialTripleEquiv_def, completedCoassocLeft_apply, finsum_eq_single _ 0 (fun i hi ↦ by
    have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hi
    rw [Subsingleton.elim (trivialCompletedCoproduct Δ₂ x i 0) 0, map_zero, map_zero]),
    trivialCompletedCoproduct_zero, coassocLeft_apply]
  induction Δ₂ x using TensorProduct.inductionOn with
  | tmul b₁ _ => simp only [TensorProduct.congr_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      completedEntry_apply, Submodule.coe_subtype, val_trivialGradingPieceZeroEquiv,
      trivialCompletedCoproduct_zero]
                 induction Δ₁ b₁ using TensorProduct.inductionOn <;> simp_all [add_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
private theorem trivialEquiv_coassocRight (Δ₁ Δ₂ : B →ₗ[R] B ⊗[R] B) (x : B) :
    completedTripleTensorTrivialEquiv R B
        (completedCoassocRight (trivialCompletedCoproduct Δ₁) (trivialCompletedCoproduct Δ₂) x) =
      coassocRight Δ₁ Δ₂ x := by
  rw [trivialTripleEquiv_def, completedCoassocRight_apply, finsum_eq_single _ 0 (fun j hj ↦ by
    have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hj
    rw [Subsingleton.elim (trivialCompletedCoproduct Δ₂ x 0 j) 0, map_zero]),
    trivialCompletedCoproduct_zero, coassocRight_apply]
  induction Δ₂ x using TensorProduct.inductionOn with
  | tmul _ b₂ => simp only [TensorProduct.congr_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      completedEntry_apply, Submodule.coe_subtype, val_trivialGradingPieceZeroEquiv,
      trivialCompletedCoproduct_zero]
                 induction Δ₁ b₂ using TensorProduct.inductionOn <;> simp_all [tmul_add]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
private theorem trivialEquiv_swap12 (s : CompletedTripleTensor R (trivialGrading R B)) :
    completedTripleTensorTrivialEquiv R B (completedSwap12 R (trivialGrading R B) s) =
      swap12 R B (completedTripleTensorTrivialEquiv R B s) := by
  rw [trivialTripleEquiv_def, trivialTripleEquiv_def, completedSwap12_apply]
  induction s 0 0 0 using tripleTensor_inductionOn <;> simp_all
private theorem trivialEquiv_swap23 (s : CompletedTripleTensor R (trivialGrading R B)) :
    completedTripleTensorTrivialEquiv R B (completedSwap23 R (trivialGrading R B) s) =
      swap23 R B (completedTripleTensorTrivialEquiv R B s) := by
  rw [trivialTripleEquiv_def, trivialTripleEquiv_def, completedSwap23_apply]
  induction s 0 0 0 using tripleTensor_inductionOn <;> simp_all
@[grind =] theorem isCompletedRightNovikovCodialgebra_trivialGrading_iff
    (Δa Δb : B →ₗ[R] B ⊗[R] B) : IsCompletedRightNovikovCodialgebra (trivialGrading R B)
      (trivialCompletedCoproduct Δa) (trivialCompletedCoproduct Δb) ↔
      IsRightNovikovCodialgebra Δa Δb := by
  rw [isCompletedRightNovikovCodialgebra_iff, isRightNovikovCodialgebra_iff]
  simp only [IsCompletedCoproduct, isRowColFinite_trivialGrading, implies_true, true_and,
    ← (completedTripleTensorTrivialEquiv R B).injective.eq_iff, map_sub, trivialEquiv_coassocLeft,
    trivialEquiv_coassocRight, trivialEquiv_swap12, trivialEquiv_swap23]
@[grind =] theorem isCompletedRightNovikovCoalgebra_trivialGrading_iff
    (Δ : B →ₗ[R] B ⊗[R] B) :
    IsCompletedRightNovikovCoalgebra (trivialGrading R B) (trivialCompletedCoproduct Δ) ↔
      IsRightNovikovCoalgebra Δ := by
  rw [← isCompletedRightNovikovCodialgebra_same_iff,
    isCompletedRightNovikovCodialgebra_trivialGrading_iff, isRightNovikovCodialgebra_same_iff]
@[grind =] theorem isCompletedPreLieCoalgebra_trivialGrading_iff (δ : L →ₗ[R] L ⊗[R] L) :
    IsCompletedPreLieCoalgebra (trivialGrading R L) (trivialCompletedCoproduct δ) ↔
      IsPreLieCoalgebra δ := by
  rw [isCompletedPreLieCoalgebra_iff, isPreLieCoalgebra_iff]
  simp only [IsCompletedCoproduct, isRowColFinite_trivialGrading, implies_true, true_and,
    ← (completedTripleTensorTrivialEquiv R L).injective.eq_iff, map_sub, trivialEquiv_coassocLeft,
    trivialEquiv_coassocRight, trivialEquiv_swap12]
end TrivialGradingBridges

section GradedTransport
variable {ℬ : ℤ → Submodule R B} {ℬ' : ℤ → Submodule R B'} (ePiece : ∀ i : ℤ, ℬ i ≃ₗ[R] ℬ' i)
/-- `CompletedTensor` equivalence induced by homogeneous piece equivalences. -/
def completedTensorCongr : CompletedTensor R ℬ ℬ ≃ₗ[R] CompletedTensor R ℬ' ℬ' :=
  let e2 (i j : ℤ) := TensorProduct.congr (ePiece i) (ePiece j)
  { toFun := fun t i j ↦ e2 i j (t i j), invFun := fun t i j ↦ (e2 i j).symm (t i j)
    left_inv := fun _ ↦ funext₂ fun i j ↦ (e2 i j).symm_apply_apply _
    right_inv := fun _ ↦ funext₂ fun i j ↦ (e2 i j).apply_symm_apply _
    map_add' := fun _ _ ↦ by ext; simp [e2], map_smul' := fun _ _ ↦ by ext; simp [e2] }
@[simp] theorem completedTensorCongr_apply (t : CompletedTensor R ℬ ℬ) (i j : ℤ) :
    completedTensorCongr ePiece t i j = TensorProduct.congr (ePiece i) (ePiece j) (t i j) := rfl
private def completedTripleTensorCongr :
    CompletedTripleTensor R ℬ ≃ₗ[R] CompletedTripleTensor R ℬ' :=
  let e3 (i j l : ℤ) := TensorProduct.congr (ePiece i) (TensorProduct.congr (ePiece j) (ePiece l))
  { toFun := fun s i j l ↦ e3 i j l (s i j l), invFun := fun s i j l ↦ (e3 i j l).symm (s i j l)
    left_inv := fun _ ↦ funext₃ fun i j l ↦ (e3 i j l).symm_apply_apply _
    right_inv := fun _ ↦ funext₃ fun i j l ↦ (e3 i j l).apply_symm_apply _
    map_add' := fun _ _ ↦ by ext; simp [e3], map_smul' := fun _ _ ↦ by ext; simp [e3] }
@[simp] private theorem completedTripleTensorCongr_apply (s : CompletedTripleTensor R ℬ)
    (i j l : ℤ) : completedTripleTensorCongr ePiece s i j l =
      TensorProduct.congr (ePiece i) (TensorProduct.congr (ePiece j) (ePiece l)) (s i j l) := rfl
private theorem congr_completedFlip (t : CompletedTensor R ℬ ℬ) :
    completedTensorCongr ePiece (completedFlip R ℬ ℬ t) =
      completedFlip R ℬ' ℬ' (completedTensorCongr ePiece t) := by
  ext i j; simp only [completedTensorCongr_apply, completedFlip_apply]
  induction t j i using TensorProduct.inductionOn <;> simp_all
private theorem isRowColFinite_completedTensorCongr_iff (t : CompletedTensor R ℬ ℬ) :
    IsRowColFinite (completedTensorCongr ePiece t) ↔ IsRowColFinite t :=
  have heq (i j : ℤ) : completedTensorCongr ePiece t i j = 0 ↔ t i j = 0 :=
    map_eq_zero_iff (TensorProduct.congr (ePiece i) (ePiece j))
      (TensorProduct.congr (ePiece i) (ePiece j)).injective
  by simp only [isRowColFinite_iff, ne_eq, heq]
section TransportAux
variable (e : B ≃ₗ[R] B')
local notation "tc2" => completedTensorCongr ePiece
local notation "tc3" => completedTripleTensorCongr ePiece
private theorem congr_coassocLeft (he : ∀ i (u : ℬ i), (ePiece i u : B') = e (u : B))
    (Δ₁ Δ₂ : B →ₗ[R] CompletedTensor R ℬ ℬ) (x : B) :
    completedCoassocLeft ((tc2).toLinearMap ∘ₗ Δ₁ ∘ₗ e.symm.toLinearMap)
        ((tc2).toLinearMap ∘ₗ Δ₂ ∘ₗ e.symm.toLinearMap) (e x) =
      tc3 (completedCoassocLeft Δ₁ Δ₂ x) := by
  ext p q r; simp only [completedTripleTensorCongr_apply, completedCoassocLeft_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, completedTensorCongr_apply]
  rw [AddEquivClass.map_finsum]; refine finsum_congr fun i ↦ ?_
  induction Δ₂ x i r using TensorProduct.inductionOn with
  | tmul u _ => have hu : e.symm (ePiece i u : B') = (u : B) := by rw [he, e.symm_apply_apply]
                simp only [TensorProduct.congr_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
                  LinearEquiv.coe_coe, completedEntry_apply, Submodule.coe_subtype, hu,
                  completedTensorCongr_apply]
                induction Δ₁ u p q using TensorProduct.inductionOn <;> simp_all [add_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
private theorem congr_swap12 (s : CompletedTripleTensor R ℬ) :
    completedSwap12 R ℬ' (tc3 s) = tc3 (completedSwap12 R ℬ s) := by
  ext i j l; simp only [completedTripleTensorCongr_apply, completedSwap12_apply]
  induction s j i l using tripleTensor_inductionOn <;> simp_all
private theorem congr_swap23 (s : CompletedTripleTensor R ℬ) :
    completedSwap23 R ℬ' (tc3 s) = tc3 (completedSwap23 R ℬ s) := by
  ext i j l; simp only [completedTripleTensorCongr_apply, completedSwap23_apply]
  induction s i l j using tripleTensor_inductionOn <;> simp_all
private theorem congr_coassocRight (he : ∀ i (u : ℬ i), (ePiece i u : B') = e (u : B))
    (Δ₁ Δ₂ : B →ₗ[R] CompletedTensor R ℬ ℬ) (x : B) :
    completedCoassocRight ((tc2).toLinearMap ∘ₗ Δ₁ ∘ₗ e.symm.toLinearMap)
        ((tc2).toLinearMap ∘ₗ Δ₂ ∘ₗ e.symm.toLinearMap) (e x) =
      tc3 (completedCoassocRight Δ₁ Δ₂ x) := by
  have hf : (completedFlip R ℬ' ℬ').toLinearMap ∘ₗ
      ((tc2).toLinearMap ∘ₗ Δ₂ ∘ₗ e.symm.toLinearMap) =
      (tc2).toLinearMap ∘ₗ ((completedFlip R ℬ ℬ).toLinearMap ∘ₗ Δ₂) ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun _ ↦ (congr_completedFlip ePiece _).symm
  apply (completedSwap12 R ℬ').injective; apply (completedSwap23 R ℬ').injective
  rw [← completedCoassocLeft_comp_completedFlip, hf, congr_coassocLeft ePiece e he,
    congr_swap12, congr_swap23, ← completedCoassocLeft_comp_completedFlip]
theorem isCompletedRightNovikovCoalgebra_transport_iff
    (he : ∀ i (u : ℬ i), (ePiece i u : B') = e (u : B)) (Δ : B →ₗ[R] CompletedTensor R ℬ ℬ) :
    IsCompletedRightNovikovCoalgebra ℬ' ((tc2).toLinearMap ∘ₗ Δ ∘ₗ e.symm.toLinearMap) ↔
      IsCompletedRightNovikovCoalgebra ℬ Δ := by
  rw [isCompletedRightNovikovCoalgebra_iff, isCompletedRightNovikovCoalgebra_iff]
  simp only [isCompletedCoproduct_iff, e.surjective.forall, congr_coassocLeft ePiece e he,
    congr_coassocRight ePiece e he, congr_swap12, congr_swap23, ← map_sub, (tc3).injective.eq_iff,
    LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
    isRowColFinite_completedTensorCongr_iff]
theorem isCompletedPreLieCoalgebra_transport_iff
    (he : ∀ i (u : ℬ i), (ePiece i u : B') = e (u : B)) (δ : B →ₗ[R] CompletedTensor R ℬ ℬ) :
    IsCompletedPreLieCoalgebra ℬ' ((tc2).toLinearMap ∘ₗ δ ∘ₗ e.symm.toLinearMap) ↔
      IsCompletedPreLieCoalgebra ℬ δ := by
  rw [isCompletedPreLieCoalgebra_iff, isCompletedPreLieCoalgebra_iff]
  simp only [isCompletedCoproduct_iff, e.surjective.forall, congr_coassocLeft ePiece e he,
    congr_coassocRight ePiece e he, congr_swap12, ← map_sub, (tc3).injective.eq_iff,
    LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
    isRowColFinite_completedTensorCongr_iff]
end TransportAux
end GradedTransport
end CompletedCoalgebras

/-! ### 3B. Laurent Completed Right Novikov Coalgebra -/
noncomputable section LaurentCompletedCoalgebra
section LaurentDefs
variable (R : Type*) [CommRing R]
/-- Basis element `t^{p+1} ⊗ₜ t^{q+1}` of `laurentGrading R p ⊗[R] laurentGrading R q`. -/
abbrev laurentBasisTensor2 (p q : ℤ) : laurentGrading R p ⊗[R] laurentGrading R q :=
  laurentGradingEquiv R p 1 ⊗ₜ[R] laurentGradingEquiv R q 1
/-- Basis element `t^{p+1} ⊗ₜ (t^{q+1} ⊗ₜ t^{r+1})`. -/
abbrev laurentBasisTensor3 (p q r : ℤ) :
    laurentGrading R p ⊗[R] (laurentGrading R q ⊗[R] laurentGrading R r) :=
  laurentGradingEquiv R p 1 ⊗ₜ[R] (laurentGradingEquiv R q 1 ⊗ₜ[R] laurentGradingEquiv R r 1)
/-- Completed right Novikov coproduct on `R[T;T⁻¹]` with respect to `laurentGrading R`. -/
def laurentCompletedCoproduct :
    R[T;T⁻¹] →ₗ[R] CompletedTensor R (laurentGrading R) (laurentGrading R) :=
  (AddMonoidAlgebra.basis ℤ R).constr R fun k p q ↦
    if p + q = k - 4 then (-(p + 2) : R) • laurentBasisTensor2 R p q else 0
/-- Completed right Novikov coproduct on `LaurentRightNovikov R`. -/
def laurentRightNovikovCompletedCoproduct : LaurentRightNovikov R →ₗ[R]
    CompletedTensor R (laurentRightNovikovGrading R) (laurentRightNovikovGrading R) :=
  (completedTensorCongr (laurentGradingEquivRightNovikov R)).toLinearMap ∘ₗ
    laurentCompletedCoproduct R ∘ₗ (ofLaurentRightNovikov R).symm.toLinearMap
end LaurentDefs

section LaurentProps
variable {R : Type*} [CommRing R]
@[simp, grind =] theorem laurentCompletedCoproduct_T (k p q : ℤ) :
    laurentCompletedCoproduct R (LaurentPolynomial.T k) p q = if p + q = k - 4 then
      (-(p + 2) : R) • (laurentGradingEquiv R p 1 ⊗ₜ[R] laurentGradingEquiv R q 1) else 0 :=
  congrFun (congrFun (Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ R) R
    (fun m i j ↦ if i + j = m - 4 then (-(i + 2) : R) • laurentBasisTensor2 R i j else 0) k) p) q
theorem laurentCompletedCoproduct_T_at (k i : ℤ) :
    laurentCompletedCoproduct R (LaurentPolynomial.T k) (-i - 3) (k + i - 1) = (i + 1 : ℤ) •
      (laurentGradingEquiv R (-i - 3) 1 ⊗ₜ[R] laurentGradingEquiv R (k + i - 1) 1) := by
  rw [laurentCompletedCoproduct_T]; split_ifs
  · rw [← Int.cast_smul_eq_zsmul R (i + 1)]; congr 1; push_cast; ring
  · omega
theorem laurentRightNovikovCompletedCoproduct_T_at (k i : ℤ) :
    laurentRightNovikovCompletedCoproduct R (LaurentRightNovikov.T R k) (-i - 3) (k + i - 1) =
      (i + 1 : ℤ) • (laurentRightNovikovGradingEquiv R (-i - 3) 1 ⊗ₜ[R]
        laurentRightNovikovGradingEquiv R (k + i - 1) 1) := by
  change TensorProduct.congr (laurentGradingEquivRightNovikov R (-i - 3))
    (laurentGradingEquivRightNovikov R (k + i - 1))
    (laurentCompletedCoproduct R (LaurentPolynomial.T k) (-i - 3) (k + i - 1)) = _
  rw [laurentCompletedCoproduct_T_at, map_zsmul]; rfl
theorem isCompletedCoproduct_laurentCompletedCoproduct :
    IsCompletedCoproduct (laurentGrading R) (laurentCompletedCoproduct R) := by
  have hT (k : ℤ) : IsRowColFinite (laurentCompletedCoproduct R (LaurentPolynomial.T k)) :=
    ⟨fun q ↦ finite_ne_zero_single (k - 4 - q) fun _ _ ↦ by
        rw [laurentCompletedCoproduct_T]; split_ifs <;> [omega; rfl],
      fun p ↦ finite_ne_zero_single (k - 4 - p) fun _ _ ↦ by
        rw [laurentCompletedCoproduct_T]; split_ifs <;> [omega; rfl]⟩
  intro x; induction x using DirectSum.Decomposition.inductionOn (laurentGrading R) with
  | zero => rw [map_zero]; exact IsRowColFinite.zero
  | @homogeneous i u => obtain ⟨r, rfl⟩ := (laurentGradingEquiv R i).surjective u
                        rw [val_laurentGradingEquiv, map_smul]; exact (hT (i + 1)).smul r
  | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂

section LaurentCoassocAux
local notation "ΔL" => laurentCompletedCoproduct R
private theorem completedCoassocRight_laurent_T (k p q r : ℤ) :
    completedCoassocRight ΔL ΔL (LaurentPolynomial.T k) p q r =
      if p + q + r = k - 7 then (((p + 2) * (q + 2) : R) • laurentBasisTensor3 R p q r) else 0 := by
  rw [completedCoassocRight_apply, finsum_eq_single _ (k - 4 - p) (fun _ _ ↦ by
    rw [laurentCompletedCoproduct_T]; split_ifs <;> [omega; exact map_zero _])]
  have hp0 : p + (k - 4 - p) = k - 4 := by omega
  have he : k - 4 - p + 1 = k - 3 - p := by omega
  have hqr : (q + r = k - 3 - p - 4) ↔ (p + q + r = k - 7) := by omega
  simp only [laurentCompletedCoproduct_T, hp0, ↓reduceIte, map_smul, LinearMap.lTensor_tmul,
    LinearMap.comp_apply, completedEntry_apply, Submodule.coe_subtype, val_laurentGradingEquiv,
    one_smul, he, hqr]
  by_cases hsum : p + q + r = k - 7 <;>
    simp only [hsum, ↓reduceIte, tmul_smul, smul_smul, tmul_zero, smul_zero]; congr 1; ring
private theorem completedCoassocLeft_laurent_T (k p q r : ℤ) :
    completedCoassocLeft ΔL ΔL (LaurentPolynomial.T k) p q r =
      if p + q + r = k - 7 then
        ((-(p + 2) * (r - k + 2) : R) • laurentBasisTensor3 R p q r) else 0 := by
  rw [completedCoassocLeft_apply, finsum_eq_single _ (k - 4 - r) (fun _ _ ↦ by
    rw [laurentCompletedCoproduct_T]; split_ifs <;> [omega; simp])]
  have hr0 : k - 4 - r + r = k - 4 := by omega
  have he : k - 4 - r + 1 = k - 3 - r := by omega
  have hpq : (p + q = k - 3 - r - 4) ↔ (p + q + r = k - 7) := by omega
  simp only [laurentCompletedCoproduct_T, hr0, ↓reduceIte, map_smul, LinearMap.rTensor_tmul,
    LinearMap.comp_apply, completedEntry_apply, Submodule.coe_subtype, val_laurentGradingEquiv,
    one_smul, he, hpq]
  by_cases hsum : p + q + r = k - 7
  · simp only [hsum, ↓reduceIte]
    rw [← smul_tmul', map_smul, TensorProduct.assoc_tmul, smul_smul]; congr 1; push_cast; ring
  · simp only [hsum, ↓reduceIte, zero_tmul, map_zero, smul_zero]
end LaurentCoassocAux
end LaurentProps

theorem isCompletedRightNovikovCoalgebra_laurentCompletedCoproduct (R : Type*) [CommRing R] :
    IsCompletedRightNovikovCoalgebra (laurentGrading R) (laurentCompletedCoproduct R) := by
  have hfin := isCompletedCoproduct_laurentCompletedCoproduct (R := R)
  refine ⟨hfin, fun x ↦ ?_, fun x ↦ ?_⟩
  · let L := completedCoassocLeftLinear (laurentCompletedCoproduct R) hfin
    let Rmap := completedCoassocRightLinear (laurentCompletedCoproduct R) hfin
    let S23 := (completedSwap23 R (laurentGrading R)).toLinearMap
    suffices H : L - S23 ∘ₗ L = Rmap - S23 ∘ₗ Rmap from DFunLike.congr_fun H x
    refine laurent_lhom_ext fun k ↦ funext₃ fun p q r ↦ ?_
    simp only [L, Rmap, S23, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      completedCoassocLeftLinear_apply, completedCoassocRightLinear_apply, Pi.sub_apply,
      completedSwap23_apply, completedCoassocLeft_laurent_T, completedCoassocRight_laurent_T]
    split_ifs <;> try omega
    · obtain rfl : k = p + q + r + 7 := by omega
      rw [map_smul, map_smul, LinearEquiv.lTensor_tmul, TensorProduct.comm_tmul, ← sub_smul,
        ← sub_smul]; congr 1; push_cast; ring
    · simp only [map_zero, sub_zero]
  · let Rmap := completedCoassocRightLinear (laurentCompletedCoproduct R) hfin
    suffices H : Rmap = (completedSwap12 R (laurentGrading R)).toLinearMap ∘ₗ Rmap from
      DFunLike.congr_fun H x
    refine laurent_lhom_ext fun k ↦ funext₃ fun p q r ↦ ?_
    simp only [Rmap, LinearMap.comp_apply, LinearEquiv.coe_coe, completedCoassocRightLinear_apply,
      completedSwap12_apply, completedCoassocRight_laurent_T]
    split_ifs <;> try omega
    · rw [map_smul, map_smul, map_smul, assoc_symm_tmul, LinearEquiv.rTensor_tmul,
        TensorProduct.comm_tmul, assoc_tmul]; congr 1; ring
    · simp only [map_zero]
theorem isCompletedRightNovikovCoalgebra_laurentRightNovikovCompletedCoproduct
    (R : Type*) [CommRing R] : IsCompletedRightNovikovCoalgebra (laurentRightNovikovGrading R)
      (laurentRightNovikovCompletedCoproduct R) :=
  (isCompletedRightNovikovCoalgebra_transport_iff (laurentGradingEquivRightNovikov R)
    (ofLaurentRightNovikov R) (fun _ _ ↦ rfl) (laurentCompletedCoproduct R)).mpr
    (isCompletedRightNovikovCoalgebra_laurentCompletedCoproduct R)
end LaurentCompletedCoalgebra

/-! ### 3C. Induced Completed Pre-Lie Coproduct and Laurent Affinization -/
noncomputable section InducedCompletedPreLie
section GeneralInduced
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition ℬ]

/-- Induced completed coproduct `δ(a ⊗ₜ x) = β(a) • Δb(x) - τ(α(a)) • \hatτ(Δa(x))`. -/
def inducedCompletedCoproduct (α β : A →ₗ[R] A ⊗[R] A)
    (Δa Δb : B →ₗ[R] CompletedTensor R ℬ ℬ) :
    (A ⊗[R] B) →ₗ[R] CompletedTensor R (tensorGrading A ℬ) (tensorGrading A ℬ) :=
  tensorCompletedComul ℬ β Δb -
    tensorCompletedComul ℬ ((TensorProduct.comm R A A).toLinearMap ∘ₗ α)
      ((completedFlip R ℬ ℬ).toLinearMap ∘ₗ Δa)
theorem inducedCompletedCoproduct_def (α β : A →ₗ[R] A ⊗[R] A)
    (Δa Δb : B →ₗ[R] CompletedTensor R ℬ ℬ) : inducedCompletedCoproduct α β Δa Δb =
      tensorCompletedComul ℬ β Δb -
        tensorCompletedComul ℬ ((TensorProduct.comm R A A).toLinearMap ∘ₗ α)
          ((completedFlip R ℬ ℬ).toLinearMap ∘ₗ Δa) := rfl
@[simp, grind =] theorem inducedCompletedCoproduct_tmul (α β : A →ₗ[R] A ⊗[R] A)
    (Δa Δb : B →ₗ[R] CompletedTensor R ℬ ℬ) (a : A) (x : B) :
    inducedCompletedCoproduct α β Δa Δb (a ⊗ₜ[R] x) = bullet2 A ℬ (β a) (Δb x) -
      bullet2 A ℬ (TensorProduct.comm R A A (α a)) (completedFlip R ℬ ℬ (Δa x)) := rfl
theorem isCompletedCoproduct_inducedCompletedCoproduct (α β : A →ₗ[R] A ⊗[R] A)
    {Δa Δb : B →ₗ[R] CompletedTensor R ℬ ℬ}
    (ha : IsCompletedCoproduct ℬ Δa) (hb : IsCompletedCoproduct ℬ Δb) :
    IsCompletedCoproduct (tensorGrading A ℬ) (inducedCompletedCoproduct α β Δa Δb) :=
  (hb.tensorCompletedComul β).sub
    (ha.completedFlip.tensorCompletedComul ((TensorProduct.comm R A A).toLinearMap ∘ₗ α))

section DefectProof
local notation "cL" => completedCoassocLeft
local notation "cR" => completedCoassocRight
local notation "s12" => completedSwap12 R ℬ
local notation "s23" => completedSwap23 R ℬ
local notation "s13" => completedSwap13 R ℬ
local notation "τ12" => swap12 R A
local notation "τ23" => swap23 R A
local notation "τ13" => swap13 R A
private def preNovCo1 (α β : A →ₗ[R] A ⊗[R] A) (a : A) : A ⊗[R] (A ⊗[R] A) :=
  coassocLeft α α a + τ12 (coassocRight α β a) - coassocRight (α + β) α a - τ12 (coassocLeft β α a)
private def preNovCo2 (α β : A →ₗ[R] A ⊗[R] A) (a : A) : A ⊗[R] (A ⊗[R] A) :=
  coassocRight β β a + τ12 (coassocLeft (α + β) β a) -
    coassocLeft (α + β) β a - τ12 (coassocRight β β a)
private def preNovCo3 (α β : A →ₗ[R] A ⊗[R] A) (a : A) : A ⊗[R] (A ⊗[R] A) :=
  τ23 (coassocLeft β α a) - coassocLeft (α + β) β a
private def preNovCo4 (α : A →ₗ[R] A ⊗[R] A) (a : A) : A ⊗[R] (A ⊗[R] A) :=
  τ23 (coassocLeft α α a) - coassocLeft α α a
private theorem coassocRight_comp_comm (ϕ ψ : A →ₗ[R] A ⊗[R] A) (a : A) :
    coassocRight ϕ ((TensorProduct.comm R A A).toLinearMap ∘ₗ ψ) a =
      τ12 (τ23 (coassocLeft ϕ ψ a)) := by
  have h := coassocLeft_comp_comm ϕ ((TensorProduct.comm R A A).toLinearMap ∘ₗ ψ) a
  have hc : (TensorProduct.comm R A A).toLinearMap ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ ψ =
      ψ := by ext; simp
  rw [hc] at h; simpa using congrArg τ12 (congrArg τ23 h.symm)
private theorem coassocLeft_comm_comp (ϕ ψ : A →ₗ[R] A ⊗[R] A) (a : A) :
    coassocLeft ((TensorProduct.comm R A A).toLinearMap ∘ₗ ϕ) ψ a = τ12 (coassocLeft ϕ ψ a) := by
  rw [coassocLeft_apply, coassocLeft_apply]; induction ψ a using TensorProduct.inductionOn with
  | tmul x _ => simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
                induction ϕ x using TensorProduct.inductionOn <;> simp_all [add_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
private theorem coassocRight_comm_comp (ϕ ψ : A →ₗ[R] A ⊗[R] A) (a : A) :
    coassocRight ((TensorProduct.comm R A A).toLinearMap ∘ₗ ϕ) ψ a = τ23 (coassocRight ϕ ψ a) := by
  rw [coassocRight_apply, coassocRight_apply]; induction ψ a using TensorProduct.inductionOn with
  | tmul _ y => simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
                induction ϕ y using TensorProduct.inductionOn <;> simp_all [tmul_add]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
private theorem swap13_eq (w : A ⊗[R] (A ⊗[R] A)) : τ13 w = τ12 (τ23 (τ12 w)) := by
  induction w using tripleTensor_inductionOn <;> simp_all
private theorem swap23_swap12_swap23 (w : A ⊗[R] (A ⊗[R] A)) : τ23 (τ12 (τ23 w)) = τ13 w := by
  induction w using tripleTensor_inductionOn <;> simp_all
private theorem eq_of_sub_eq_sub {G : Type*} [AddCommGroup G] {a b c d : G}
    (h : a - b = c - d) : d = c + b - a :=
  sub_eq_zero.mp (by rw [← sub_eq_zero] at h; rw [← h]; abel)
private theorem sum6_congr {G : Type*} [AddCommMonoid G] {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : G}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) (h₅ : a₅ = b₅) (h₆ : a₆ = b₆) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ = b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := by subst_vars; rfl
private theorem preLie_defect_collect_tmul {W G : Type*} [AddCommGroup W] [Module R W]
    [AddCommGroup G] [Module R G]
    (r1 r2 r3 r4 l1 l2 l3 l4 s1 s2 s3 s4 s2' s3' s4' s5' : W) (T₁ T₂ T₃ T₄ T₅ T₆ : G) :
    ((r1 ⊗ₜ[R] T₁ - r2 ⊗ₜ[R] T₂) - (r3 ⊗ₜ[R] (T₅ + T₃ - T₁) - r4 ⊗ₜ[R] (T₆ + T₃ - T₂)) -
        ((s1 ⊗ₜ[R] T₁ - s2 ⊗ₜ[R] T₃) - (s3 ⊗ₜ[R] (T₄ + T₂ - T₁) - s4 ⊗ₜ[R] T₆))) -
      (((l1 ⊗ₜ[R] T₄ - l2 ⊗ₜ[R] T₅) - (l3 ⊗ₜ[R] T₂ - l4 ⊗ₜ[R] T₃)) -
        ((s2' ⊗ₜ[R] T₅ - s3' ⊗ₜ[R] T₄) - (s4' ⊗ₜ[R] T₃ - s5' ⊗ₜ[R] T₂))) =
      (r1 + r3 - s1 - s3) ⊗ₜ[R] T₁ + (-r2 - r4 + s3 + l3 + s5') ⊗ₜ[R] T₂ +
        (-r3 + r4 + s2 - l4 - s4') ⊗ₜ[R] T₃ + (s3 - l1 - s3') ⊗ₜ[R] T₄ +
        (-r3 + l2 + s2') ⊗ₜ[R] T₅ + (r4 - s4) ⊗ₜ[R] T₆ := by
  simp only [add_tmul, sub_tmul, neg_tmul, tmul_add, tmul_sub]; abel
omit [DirectSum.Decomposition ℬ] in
private theorem congr_tmul_swap12 (p q r : ℤ) (w : A ⊗[R] (A ⊗[R] A))
    (s : CompletedTripleTensor R ℬ) :
    TensorProduct.congr τ12 (swap12Piece R ℬ p q r) (w ⊗ₜ[R] s q p r) =
      τ12 w ⊗ₜ[R] s12 s p q r := rfl

variable (α β : A →ₗ[R] A ⊗[R] A) {Δa Δb : B →ₗ[R] CompletedTensor R ℬ ℬ}
private theorem unbullet3_coassocRight_induced (hΔa : IsCompletedCoproduct ℬ Δa)
    (hΔb : IsCompletedCoproduct ℬ Δb) (a : A) (x : B) (p q r : ℤ) :
    unbullet3 A ℬ p q r (cR (inducedCompletedCoproduct α β Δa Δb)
        (inducedCompletedCoproduct α β Δa Δb) (a ⊗ₜ[R] x)) =
      (coassocRight β β a ⊗ₜ[R] cR Δb Δb x p q r -
        τ23 (coassocRight α β a) ⊗ₜ[R] s23 (cR Δa Δb x) p q r) -
      (τ12 (τ23 (coassocLeft β α a)) ⊗ₜ[R] s12 (s23 (cL Δb Δa x)) p q r -
        τ13 (coassocLeft α α a) ⊗ₜ[R] s13 (cL Δa Δa x) p q r) := by
  have h1f := (hΔb.tensorCompletedComul β) (a ⊗ₜ[R] x)
  have h2f := (hΔa.completedFlip.tensorCompletedComul
    ((TensorProduct.comm R A A).toLinearMap ∘ₗ α)) (a ⊗ₜ[R] x)
  rw [inducedCompletedCoproduct_def, completedCoassocRight_sub_right _ _ _ h1f h2f,
    completedCoassocRight_sub_left _ _ _ h1f, completedCoassocRight_sub_left _ _ _ h2f, map_sub,
    map_sub, map_sub, completedCoassocRight_tensorCompletedComul β β Δb Δb a (hΔb x),
    completedCoassocRight_tensorCompletedComul _ β _ Δb a (hΔb x),
    completedCoassocRight_tensorCompletedComul β _ Δb _ a (hΔa.completedFlip x),
    completedCoassocRight_tensorCompletedComul _ _ _ _ a (hΔa.completedFlip x)]
  simp only [unbullet3_bullet3, coassocRight_comm_comp, coassocRight_comp_comm,
    coassocLeft_comm_comp, ← swap13_eq, completedCoassocRight_completedFlip_comp,
    completedCoassocRight_comp_completedFlip, completedCoassocLeft_completedFlip_comp,
    completedSwap13_def, LinearEquiv.trans_apply]
private theorem unbullet3_coassocLeft_induced (hΔa : IsCompletedCoproduct ℬ Δa)
    (hΔb : IsCompletedCoproduct ℬ Δb) (a : A) (x : B) (p q r : ℤ) :
    unbullet3 A ℬ p q r (cL (inducedCompletedCoproduct α β Δa Δb)
        (inducedCompletedCoproduct α β Δa Δb) (a ⊗ₜ[R] x)) =
      (coassocLeft β β a ⊗ₜ[R] cL Δb Δb x p q r -
        τ12 (coassocLeft α β a) ⊗ₜ[R] s12 (cL Δa Δb x) p q r) -
      (τ23 (τ12 (coassocRight β α a)) ⊗ₜ[R] s23 (s12 (cR Δb Δa x)) p q r -
        τ13 (coassocRight α α a) ⊗ₜ[R] s13 (cR Δa Δa x) p q r) := by
  have h1f := (hΔb.tensorCompletedComul β) (a ⊗ₜ[R] x)
  have h2f := (hΔa.completedFlip.tensorCompletedComul
    ((TensorProduct.comm R A A).toLinearMap ∘ₗ α)) (a ⊗ₜ[R] x)
  rw [inducedCompletedCoproduct_def, completedCoassocLeft_sub_right _ _ _ h1f h2f,
    completedCoassocLeft_sub_left _ _ _ h1f, completedCoassocLeft_sub_left _ _ _ h2f, map_sub,
    map_sub, map_sub, completedCoassocLeft_tensorCompletedComul β β Δb Δb a (hΔb x),
    completedCoassocLeft_tensorCompletedComul _ β _ Δb a (hΔb x),
    completedCoassocLeft_tensorCompletedComul β _ Δb _ a (hΔa.completedFlip x),
    completedCoassocLeft_tensorCompletedComul _ _ _ _ a (hΔa.completedFlip x)]
  simp only [unbullet3_bullet3, coassocLeft_comm_comp, coassocLeft_comp_comm,
    coassocRight_comm_comp, swap23_swap12_swap23, completedCoassocLeft_completedFlip_comp,
    completedCoassocLeft_comp_completedFlip, completedCoassocRight_completedFlip_comp,
    completedSwap23_completedSwap12_completedSwap23]
private theorem unbullet3_preLieDefect_tmul (hB : IsCompletedRightNovikovCodialgebra ℬ Δa Δb)
    (a : A) (x : B) (p q r : ℤ) :
    let δ := inducedCompletedCoproduct α β Δa Δb
    let R0 := cR δ δ (a ⊗ₜ[R] x); let L0 := cL δ δ (a ⊗ₜ[R] x)
    unbullet3 A ℬ p q r ((R0 - completedSwap12 R _ R0) - (L0 - completedSwap12 R _ L0)) =
      (preNovCo2 α β a + τ12 (preNovCo3 α β a) - preNovCo3 α β a) ⊗ₜ[R] cR Δb Δb x p q r +
        (-τ23 (τ12 (preNovCo1 α β a + preNovCo4 α a))) ⊗ₜ[R] s23 (cR Δa Δb x) p q r +
        τ13 (preNovCo1 α β a) ⊗ₜ[R] s12 (s23 (cR Δa Δb x)) p q r +
        preNovCo3 α β a ⊗ₜ[R] cL Δb Δb x p q r +
        (-τ12 (preNovCo3 α β a)) ⊗ₜ[R] s12 (cL Δb Δb x) p q r +
        τ23 (τ12 (preNovCo4 α a)) ⊗ₜ[R] s23 (s12 (cL Δa Δa x)) p q r := by
  dsimp only; obtain ⟨hΔa, hΔb, hb1, hb2, hb3, hb4, hb5, hb6⟩ := hB
  have eqS12_1 := (hb1 x).symm; have eq_ba := eq_of_sub_eq_sub (hb5 x)
  have eq_s12_aa := (hb2 x).symm
  have eq_L4 : s13 (cR Δa Δa x) = s12 (s23 (cR Δa Δb x)) := by simp [completedSwap13_def, eq_s12_aa]
  have eq_13_aa : s13 (cL Δa Δa x) =
      s23 (s12 (cL Δa Δa x)) + s12 (s23 (cR Δa Δb x)) - s23 (cR Δa Δb x) := by
    have h6 := congrArg s23 (congrArg s12 (hb6 x))
    simp only [map_sub, hb4 x, eq_s12_aa] at h6
    rw [completedSwap23_completedSwap12_completedSwap23,
      completedSwap23_completedSwap12_completedSwap23, eq_L4] at h6; exact eq_of_sub_eq_sub h6
  have eq_s12_13_aa : s12 (s13 (cL Δa Δa x)) = s23 (s12 (cL Δa Δa x)) := by
    simp [completedSwap13_def]
  have eq_L3 : s23 (s12 (cR Δb Δa x)) = s23 (cR Δa Δb x) := by rw [hb4 x, eq_s12_aa]
  have eq_s12_ba : s12 (cL Δb Δb x + s23 (cR Δa Δb x) - cR Δb Δb x) =
      s12 (cL Δb Δb x) + s12 (s23 (cR Δa Δb x)) - cR Δb Δb x := by simp [map_add, map_sub, eqS12_1]
  rw [map_sub, map_sub, map_sub, unbullet3_completedSwap12, unbullet3_completedSwap12,
    unbullet3_coassocRight_induced α β hΔa hΔb, unbullet3_coassocRight_induced α β hΔa hΔb,
    unbullet3_coassocLeft_induced α β hΔa hΔb, unbullet3_coassocLeft_induced α β hΔa hΔb]
  simp only [map_sub, congr_tmul_swap12, completedSwap12_completedSwap12, eq_s12_13_aa]
  rw [eq_ba, eq_s12_ba, ← hb3 x, eq_L3, eq_L4, eqS12_1, eq_13_aa]
  simp only [Pi.add_apply, Pi.sub_apply, completedSwap12_completedSwap12]
  rw [preLie_defect_collect_tmul]
  have haddL (ϕ₁ ϕ₂ ψ : A →ₗ[R] A ⊗[R] A) :
      coassocLeft (ϕ₁ + ϕ₂) ψ a = coassocLeft ϕ₁ ψ a + coassocLeft ϕ₂ ψ a := by
    simp [coassocLeft_apply, LinearMap.rTensor_add]
  have haddR (ϕ₁ ϕ₂ ψ : A →ₗ[R] A ⊗[R] A) :
      coassocRight (ϕ₁ + ϕ₂) ψ a = coassocRight ϕ₁ ψ a + coassocRight ϕ₂ ψ a := by
    simp [coassocRight_apply, LinearMap.lTensor_add]
  refine sum6_congr (congrArg (· ⊗ₜ _) ?_) (congrArg (· ⊗ₜ _) ?_) (congrArg (· ⊗ₜ _) ?_)
    (congrArg (· ⊗ₜ _) ?_) (congrArg (· ⊗ₜ _) ?_) (congrArg (· ⊗ₜ _) ?_)
  · simp only [preNovCo2, preNovCo3, map_sub, swap12_swap12]; abel
  · simp only [preNovCo1, preNovCo4, haddR, swap23_swap12_swap23, swap13_eq, map_add, map_sub,
      swap12_swap12]; abel
  · simp only [preNovCo1, haddR, swap13_eq, map_add, map_sub, swap12_swap12]; abel
  · simp only [preNovCo3, haddL, swap12_swap12]; abel
  · simp only [preNovCo3, haddL, map_add, map_sub]; abel
  · simp only [preNovCo4, map_sub, swap23_swap12_swap23]; simp only [swap13_eq, swap12_swap12]
end DefectProof

theorem isCompletedPreLieCoalgebra_inducedCompletedCoproduct
    {α β : A →ₗ[R] A ⊗[R] A} {Δa Δb : B →ₗ[R] CompletedTensor R ℬ ℬ}
    (hA : IsPreNovikovCoalgebra α β) (hB : IsCompletedRightNovikovCodialgebra ℬ Δa Δb) :
    IsCompletedPreLieCoalgebra (tensorGrading A ℬ) (inducedCompletedCoproduct α β Δa Δb) := by
  have hfin := isCompletedCoproduct_inducedCompletedCoproduct α β hB.1 hB.2.1
  refine ⟨hfin, fun z ↦ completedTripleTensor_tensorGrading_ext fun p q r ↦ ?_⟩
  let δ := inducedCompletedCoproduct α β Δa Δb
  let Rmap := unbullet3 A ℬ p q r ∘ₗ completedCoassocRightLinear δ hfin
  let Lmap := unbullet3 A ℬ p q r ∘ₗ completedCoassocLeftLinear δ hfin
  let S12 := unbullet3 A ℬ p q r ∘ₗ (completedSwap12 R (tensorGrading A ℬ)).toLinearMap
  rw [map_sub, map_sub]
  change (Rmap - S12 ∘ₗ completedCoassocRightLinear δ hfin) z =
    (Lmap - S12 ∘ₗ completedCoassocLeftLinear δ hfin) z
  suffices H : Rmap - S12 ∘ₗ completedCoassocRightLinear δ hfin =
      Lmap - S12 ∘ₗ completedCoassocLeftLinear δ hfin from DFunLike.congr_fun H z
  refine TensorProduct.ext' fun a x ↦ sub_eq_zero.mp ?_
  simp only [Rmap, Lmap, S12, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    completedCoassocRightLinear_apply, completedCoassocLeftLinear_apply, ← map_sub]
  rw [unbullet3_preLieDefect_tmul α β hB a x p q r]
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hA
  have e1 : preNovCo1 α β a = 0 := ha1 a; have e2 : preNovCo2 α β a = 0 := ha2 a
  have e3 : preNovCo3 α β a = 0 := ha3 a; have e4 : preNovCo4 α a = 0 := ha4 a
  simp [e1, e2, e3, e4]
theorem isCompletedPreLieCoalgebra_inducedCompletedCoproduct_of_coalgebra
    {α β : A →ₗ[R] A ⊗[R] A} {Δ : B →ₗ[R] CompletedTensor R ℬ ℬ}
    (hA : IsPreNovikovCoalgebra α β) (hB : IsCompletedRightNovikovCoalgebra ℬ Δ) :
    IsCompletedPreLieCoalgebra (tensorGrading A ℬ) (inducedCompletedCoproduct α β Δ Δ) :=
  isCompletedPreLieCoalgebra_inducedCompletedCoproduct hA
    ((isCompletedRightNovikovCodialgebra_same_iff ℬ Δ).mpr hB)
end GeneralInduced

section LaurentAffinizationCharacterization
private def laurentTripleScalar (R : Type*) [CommRing R] (p q r : ℤ) :
    laurentGrading R p ⊗[R] (laurentGrading R q ⊗[R] laurentGrading R r) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap ∘ₗ (TensorProduct.lid R R).toLinearMap.lTensor R ∘ₗ
    (TensorProduct.congr (laurentGradingEquiv R p).symm (TensorProduct.congr
      (laurentGradingEquiv R q).symm (laurentGradingEquiv R r).symm)).toLinearMap
section LaurentCoeffLemmas
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
local notation "L3" => laurentTripleScalar R
@[simp] private theorem laurentTripleScalar_basis (p q r : ℤ) :
    L3 p q r (laurentBasisTensor3 R p q r) = 1 := by simp [laurentTripleScalar, laurentBasisTensor3]
@[simp] private theorem laurentTripleScalar_tmul (p q r : ℤ) (w : A ⊗[R] (A ⊗[R] A))
    (x : laurentGrading R p ⊗[R] (laurentGrading R q ⊗[R] laurentGrading R r)) :
    TensorProduct.rid R (A ⊗[R] (A ⊗[R] A)) ((L3 p q r).lTensor (A ⊗[R] (A ⊗[R] A)) (w ⊗ₜ[R] x)) =
      L3 p q r x • w := by simp
private theorem laurentTripleScalar_swap12 (p q r : ℤ)
    (S : CompletedTripleTensor R (laurentGrading R)) :
    L3 p q r (completedSwap12 R (laurentGrading R) S p q r) = L3 q p r (S q p r) := by
  rw [completedSwap12_apply]; induction S q p r using tripleTensor_inductionOn with
  | tmul _ _ _ => simp only [laurentTripleScalar, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.congr_tmul, LinearMap.lTensor_tmul, lid_tmul, smul_eq_mul, assoc_symm_tmul,
      LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul, assoc_tmul]; ring
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
private theorem laurentTripleScalar_swap23 (p q r : ℤ)
    (S : CompletedTripleTensor R (laurentGrading R)) :
    L3 p q r (completedSwap23 R (laurentGrading R) S p q r) = L3 p r q (S p r q) := by
  rw [completedSwap23_apply]; induction S p r q using tripleTensor_inductionOn with
  | tmul _ _ _ => simp only [laurentTripleScalar, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.congr_tmul, LinearMap.lTensor_tmul, lid_tmul, smul_eq_mul,
      LinearEquiv.lTensor_tmul, TensorProduct.comm_tmul]; ring
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
@[simp] private theorem laurentTripleScalar_coassocRight (k p q r : ℤ) :
    L3 p q r (completedCoassocRight (laurentCompletedCoproduct R) (laurentCompletedCoproduct R)
      (LaurentPolynomial.T k) p q r) = if p + q + r = k - 7 then (p + 2) * (q + 2) else 0 := by
  rw [completedCoassocRight_laurent_T]; split_ifs <;> simp
@[simp] private theorem laurentTripleScalar_coassocLeft (k p q r : ℤ) :
    L3 p q r (completedCoassocLeft (laurentCompletedCoproduct R) (laurentCompletedCoproduct R)
      (LaurentPolynomial.T k) p q r) = if p + q + r = k - 7 then -(p + 2) * (r - k + 2) else 0 := by
  rw [completedCoassocLeft_laurent_T]; split_ifs <;> simp
end LaurentCoeffLemmas

theorem isCompletedPreLieCoalgebra_inducedCompletedCoproduct_laurent_iff
    {k A : Type*} [Field k] [CharZero k] [AddCommGroup A] [Module k A] (α β : A →ₗ[k] A ⊗[k] A) :
    IsCompletedPreLieCoalgebra (tensorGrading A (laurentGrading k))
      (inducedCompletedCoproduct α β (laurentCompletedCoproduct k) (laurentCompletedCoproduct k)) ↔
      IsPreNovikovCoalgebra α β := by
  have hB : IsCompletedRightNovikovCodialgebra (laurentGrading k)
      (laurentCompletedCoproduct k) (laurentCompletedCoproduct k) :=
    (isCompletedRightNovikovCodialgebra_same_iff _ _).mpr
      (isCompletedRightNovikovCoalgebra_laurentCompletedCoproduct k)
  refine ⟨fun hL ↦ ?_, fun hA ↦ isCompletedPreLieCoalgebra_inducedCompletedCoproduct hA hB⟩
  have hdef (a : A) (m p q r : ℤ) := congrArg
    ((TensorProduct.rid k (A ⊗[k] (A ⊗[k] A))).toLinearMap ∘ₗ
      (laurentTripleScalar k p q r).lTensor (A ⊗[k] (A ⊗[k] A)))
    ((unbullet3_preLieDefect_tmul α β hB a (LaurentPolynomial.T m) p q r).symm.trans
      (by rw [sub_eq_zero.mpr (hL.2 (a ⊗ₜ[k] LaurentPolynomial.T m)), map_zero]))
  simp only [map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, laurentTripleScalar_tmul,
    laurentTripleScalar_swap12, laurentTripleScalar_swap23, laurentTripleScalar_coassocRight,
    laurentTripleScalar_coassocLeft] at hdef
  have h4 (a : A) : preNovCo4 α a = 0 := by
    have H := hdef a 2 (-2) (-2) (-1); norm_num at H; exact H
  have h3 (a : A) : preNovCo3 α β a = 0 := by
    have H := hdef a 2 (-1) (-2) (-2); norm_num [h4 a] at H; exact H
  have h1 (a : A) : preNovCo1 α β a = 0 := by
    have H := hdef a 0 (-2) (-4) (-1); norm_num [h3 a, h4 a] at H; exact H
  have h2 (a : A) : preNovCo2 α β a = 0 := by
    have H := hdef a 0 (-1) (-4) (-2); norm_num [h1 a, h3 a, h4 a] at H; exact H
  exact ⟨h1, h2, h3, h4⟩
theorem isCompletedPreLieCoalgebra_inducedCompletedCoproduct_laurentRightNovikov_iff
    {k A : Type*} [Field k] [CharZero k] [AddCommGroup A] [Module k A] (α β : A →ₗ[k] A ⊗[k] A) :
    IsCompletedPreLieCoalgebra (tensorGrading A (laurentRightNovikovGrading k))
      (inducedCompletedCoproduct α β
        (laurentRightNovikovCompletedCoproduct k) (laurentRightNovikovCompletedCoproduct k)) ↔
      IsPreNovikovCoalgebra α β := by
  let e := (ofLaurentRightNovikov k).lTensor A
  let ePiece (i : ℤ) := (tensorGradingPieceEquiv A (laurentGrading k) i).symm ≪≫ₗ
    (laurentGradingEquivRightNovikov k i).lTensor A ≪≫ₗ
    tensorGradingPieceEquiv A (laurentRightNovikovGrading k) i
  have he (i : ℤ) (u : tensorGrading A (laurentGrading k) i) :
      (ePiece i u : A ⊗[k] LaurentRightNovikov k) = e (u : A ⊗[k] k[T;T⁻¹]) := by
    obtain ⟨v, rfl⟩ := (tensorGradingPieceEquiv A (laurentGrading k) i).surjective u
    simp only [ePiece, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    induction v using TensorProduct.inductionOn <;> [rfl; simp_all [Submodule.coe_add]]
  have hbul (u : A ⊗[k] A) (t : CompletedTensor k (laurentGrading k) (laurentGrading k)) :
      completedTensorCongr ePiece (bullet2 A (laurentGrading k) u t) =
        bullet2 A (laurentRightNovikovGrading k) u
          (completedTensorCongr (laurentGradingEquivRightNovikov k) t) := by
    ext p q; simp only [completedTensorCongr_apply, bullet2_apply]
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => induction t p q using TensorProduct.inductionOn <;>
        simp_all [bullet2PieceEquiv, ePiece, tmul_add]
    | add _ _ _ _ => simp_all [add_tmul]
  have hind : inducedCompletedCoproduct α β
        (laurentRightNovikovCompletedCoproduct k) (laurentRightNovikovCompletedCoproduct k) =
      (completedTensorCongr ePiece).toLinearMap ∘ₗ
        inducedCompletedCoproduct α β (laurentCompletedCoproduct k) (laurentCompletedCoproduct k) ∘ₗ
        e.symm.toLinearMap := TensorProduct.ext' fun a y ↦ by
    obtain ⟨x, rfl⟩ := (ofLaurentRightNovikov k).surjective y
    have hsymm : e.symm (a ⊗ₜ[k] ofLaurentRightNovikov k x) = a ⊗ₜ[k] x := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm, inducedCompletedCoproduct_tmul,
      map_sub, hbul, congr_completedFlip]; rfl
  rw [hind, isCompletedPreLieCoalgebra_transport_iff ePiece e he,
    isCompletedPreLieCoalgebra_inducedCompletedCoproduct_laurent_iff]
end LaurentAffinizationCharacterization
end InducedCompletedPreLie
end Papers.arxiv_2507_00492
