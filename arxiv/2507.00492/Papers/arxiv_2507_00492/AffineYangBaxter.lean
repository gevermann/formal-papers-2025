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

public import Papers.arxiv_2507_00492.CanonicalCasimir
public import Papers.arxiv_2507_00492.CompletedSEquation
import Mathlib.Tactic.Abel

/-!
# Affinization of Solutions of the p-NYBE (Theorem 4.4)

Theorem 4.4 from Section 4 of `arXiv:2507.00492v1` (*Infinite-dimensional pre-Lie bialgebras via
affinization of pre-Novikov bialgebras* by Yue Li and Yanyong Hong), proved under standard Lean
axioms:

- **Theorem 4.4**:
  - `inducedTensorCasimir`, `inducedCasimirTensor`,
    `isSymmCompletedTensor_inducedCasimirTensor`,
    `isCompletedSEquationSolution_inducedCasimirTensor`: from any symmetric solution `r` of the
    p-NYBE in a pre-Novikov algebra `A` and any piece-finite quadratic `ℤ`-graded right Novikov
    algebra `(B, ℬ, form)`, the tensor `r_L = r • Ω` is a symmetric completed solution of the
    `S`-equation in `InducedPreLieRightNovikov k A B`.
  - `laurentInducedCasimir`, `isSymmCompletedTensor_laurentInducedCasimir_iff`,
    `isCompletedSEquationSolution_laurentInducedCasimir_iff`: for `B = LaurentRightNovikov k`,
    `r_L = ∑_i (r_1 ⊗ t^i) ⊗ (r_2 ⊗ t^{-i-1})` is a symmetric completed solution of the
    `S`-equation if and only if `r` is a symmetric solution of the p-NYBE in `A`.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open scoped TensorProduct DirectSum LaurentPolynomial

/-! ### 1. Induced Casimir Tensor and Theorem 4.4 -/

section InducedCasimir
variable {k A B : Type*} [Field k]
variable [PreNovikovRing A] [PreNovikovAlgebra k A] [RightNovikovRing B] [RightNovikovAlgebra k B]
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [∀ i, FiniteDimensional k (ℬ i)]
variable {form : LinearMap.BilinForm k B}

/-- Unbundled induced completed 2-tensor `r • Ω` on `(A ⊗ B, tensorGrading A ℬ)`. -/
noncomputable def inducedTensorCasimir (r : A ⊗[k] A)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    CompletedTensor k (tensorGrading A ℬ) (tensorGrading A ℬ) :=
  bullet2 A ℬ r (canonicalCasimir ℬ form hB)

/-- Bundled induced completed 2-tensor `r_L ∈ L \hat⊗ L` on `InducedPreLieRightNovikov k A B`. -/
noncomputable def inducedCasimirTensor (r : A ⊗[k] A)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    CompletedTensor k (inducedPreLieGrading k A ℬ) (inducedPreLieGrading k A ℬ) :=
  completedTensorCongr (inducedPreLiePieceEquiv k A ℬ) (inducedTensorCasimir r hB)

theorem inducedTensorCasimir_def (r : A ⊗[k] A) (hB : IsQuadraticGradedRightNovikov ℬ form) :
    inducedTensorCasimir r hB = bullet2 A ℬ r (canonicalCasimir ℬ form hB) := rfl

theorem inducedCasimirTensor_def (r : A ⊗[k] A) (hB : IsQuadraticGradedRightNovikov ℬ form) :
    inducedCasimirTensor r hB =
      completedTensorCongr (inducedPreLiePieceEquiv k A ℬ) (inducedTensorCasimir r hB) := rfl

theorem isShiftSupported_inducedTensorCasimir (r : A ⊗[k] A)
    {hB : IsQuadraticGradedRightNovikov ℬ form} {m : ℤ}
    (hm : IsGradedBilinFormOfShift m ℬ form) :
    IsShiftSupported m (inducedTensorCasimir r hB) := fun p q hpq ↦ by
  rw [inducedTensorCasimir_def, bullet2_apply, isShiftSupported_canonicalCasimir hm p q hpq,
    tmul_zero, map_zero]

theorem isRowColFinite_inducedTensorCasimir (r : A ⊗[k] A)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    IsRowColFinite (inducedTensorCasimir r hB) :=
  (isRowColFinite_canonicalCasimir (hB := hB)).bullet2 r

theorem isRowColFinite_inducedCasimirTensor (r : A ⊗[k] A)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    IsRowColFinite (inducedCasimirTensor r hB) := by
  have heq (i j : ℤ) :
      inducedCasimirTensor r hB i j = 0 ↔ inducedTensorCasimir r hB i j = 0 :=
    map_eq_zero_iff (TensorProduct.congr (inducedPreLiePieceEquiv k A ℬ i)
      (inducedPreLiePieceEquiv k A ℬ j))
      (TensorProduct.congr (inducedPreLiePieceEquiv k A ℬ i)
        (inducedPreLiePieceEquiv k A ℬ j)).injective
  simpa only [isRowColFinite_iff, ne_eq, heq] using isRowColFinite_inducedTensorCasimir r hB

theorem isSymmCompletedTensor_inducedTensorCasimir {r : A ⊗[k] A} (hr : IsSymmTensor r)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    IsSymmCompletedTensor (inducedTensorCasimir r hB) := by
  rw [isSymmCompletedTensor_iff, inducedTensorCasimir_def, completedFlip_bullet2, hr,
    isSymmCompletedTensor_canonicalCasimir]

/-- Symmetry part of Theorem 4.4: if `r` is symmetric then `r_L` is a
symmetric completed 2-tensor on `InducedPreLieRightNovikov k A B`. -/
theorem isSymmCompletedTensor_inducedCasimirTensor {r : A ⊗[k] A} (hr : IsSymmTensor r)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    IsSymmCompletedTensor (inducedCasimirTensor r hB) :=
  (isSymmCompletedTensor_completedTensorCongr_iff (inducedPreLiePieceEquiv k A ℬ)
    (inducedTensorCasimir r hB)).mpr (isSymmCompletedTensor_inducedTensorCasimir hr hB)
end InducedCasimir

section SEquationFactorizationAbstract
variable {k A B : Type*} [Field k]
variable [PreNovikovRing A] [PreNovikovAlgebra k A] [RightNovikovRing B] [RightNovikovAlgebra k B]
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [SetLike.GradedMul ℬ]

private theorem inducedPreLieMul_eq_sub :
    inducedPreLieMulRightNovikov k A B =
      TensorProduct.map₂ (succBilin k A) (LinearMap.mul k B) -
        TensorProduct.map₂ (precBilin k A).flip (LinearMap.mul k B).flip := by
  refine TensorProduct.ext' fun a₁ b₁ ↦ TensorProduct.ext' fun a₂ b₂ ↦ ?_
  simp [inducedPreLieMulRightNovikov_tmul]

private theorem inducedPreLieBracket_eq_sub :
    inducedPreLieMulRightNovikov k A B - (inducedPreLieMulRightNovikov k A B).flip =
      TensorProduct.map₂ (circBilin k A) (LinearMap.mul k B) -
        TensorProduct.map₂ (circBilin k A).flip (LinearMap.mul k B).flip := by
  refine TensorProduct.ext' fun a₁ b₁ ↦ TensorProduct.ext' fun a₂ b₂ ↦ ?_
  change inducedPreLieMulRightNovikov k A B (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) -
      inducedPreLieMulRightNovikov k A B (a₂ ⊗ₜ[k] b₂) (a₁ ⊗ₜ[k] b₁) =
    circ a₁ a₂ ⊗ₜ[k] (b₁ * b₂) - circ a₂ a₁ ⊗ₜ[k] (b₂ * b₁)
  rw [inducedPreLieMulRightNovikov_tmul, inducedPreLieMulRightNovikov_tmul, circ_def, circ_def,
    add_tmul, add_tmul]
  abel

private theorem preNovikovAux1_eq (r : A ⊗[k] A) :
    leg13_12 (precBilin k A) r r - leg12_23 (symmDotBilin k A) r r -
        leg13_23 (succBilin k A) r r - leg13_23 (precBilin k A) r r =
      leg12_13 (precBilin k A).flip r r - leg12_23 (succBilin k A) r r -
        leg12_23 (precBilin k A).flip r r - leg13_23 (circBilin k A) r r := by
  rw [leg13_12_self, symmDotBilin_def, leg12_23_add, circBilin_def, leg13_23_add]
  simp only [LinearMap.add_apply]; abel

private theorem preNovikovAux2_eq (r : A ⊗[k] A) :
    leg12_13 (succBilin k A) r r + leg12_23 (succBilin k A) r r +
        leg13_23 (symmStarBilin k A) r r =
      leg12_13 (succBilin k A) r r + leg12_23 (succBilin k A) r r +
        leg13_23 (circBilin k A) r r + leg13_23 (circBilin k A).flip r r := by
  have hstar : symmStarBilin k A = circBilin k A + (circBilin k A).flip := by
    ext u v; simp [symmStar_def, circ_def]
  rw [hstar, leg13_23_add]; simp only [LinearMap.add_apply, add_assoc]

private theorem addHom_combine_aux {U M : Type*} [AddCommGroup U] [AddCommGroup M]
    (F₁ F₂ : U →+ M) {x₁ x₂ x₃ x₄ y₁ y₂ z₁ z₂ : U}
    (hz₁ : z₁ = y₁ - x₂ - y₂ - x₃) (hz₂ : z₂ = x₁ + x₂ + x₃ + x₄) :
    -(F₁ x₁ - F₂ y₁) + (-(F₁ x₂ + F₂ x₂) - F₂ y₂) + (-(F₂ x₃ + F₁ x₃) - F₁ x₄) =
      F₂ z₁ - F₁ z₂ := by
  subst hz₁ hz₂
  simp only [map_sub, map_add]
  abel

private theorem slot2_bullet2_factor (r : A ⊗[k] A)
    (Ω : CompletedTensor k ℬ ℬ) (hΩ : IsRowColFinite Ω)
    (hMul : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → LinearMap.mul k B x y ∈ ℬ (i + j + 0))
    (hFlip : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j →
      (LinearMap.mul k B).flip x y ∈ ℬ (i + j + 0))
    (h2 : completedSlot2OfShift 0 (LinearMap.mul k B) hMul Ω Ω =
      -(completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω +
        completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω))
    (h2F : completedSlot2OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω =
      completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) :
    completedLeg12_23Maps (mul := inducedPreLieMulRightNovikov k A B)
        (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
        (bullet2 A ℬ r Ω) (bullet2 A ℬ r Ω) =
      -(bullet3 A ℬ (leg12_23 (succBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) +
          bullet3 A ℬ (leg12_23 (succBilin k A) r r)
            (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω)) -
        bullet3 A ℬ (leg12_23 (precBilin k A).flip r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) := by
  have hrT : IsRowColFinite (bullet2 A ℬ r Ω) := hΩ.bullet2 r
  have hμ₁ := map₂_mem_tensorGrading (succBilin k A) (LinearMap.mul k B) hMul
  have hμ₂ := map₂_mem_tensorGrading (precBilin k A).flip (LinearMap.mul k B).flip hFlip
  have hμsub : ∀ (i j : ℤ) {x y : A ⊗[k] B}, x ∈ tensorGrading A ℬ i → y ∈ tensorGrading A ℬ j →
      (TensorProduct.map₂ (succBilin k A) (LinearMap.mul k B) -
        TensorProduct.map₂ (precBilin k A).flip (LinearMap.mul k B).flip) x y ∈
        tensorGrading A ℬ (i + j + 0) :=
    fun i j {_ _} hx hy ↦ (tensorGrading A ℬ (i + j + 0)).sub_mem (hμ₁ i j hx hy) (hμ₂ i j hx hy)
  have hstep1 := completedSlot2OfShift_congr 0 inducedPreLieMul_eq_sub
    (fun _ _ {_ _} hu hv ↦ by
      simpa only [add_zero] using inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
    hμsub (bullet2 A ℬ r Ω) (bullet2 A ℬ r Ω)
  have hstep2 := completedSlot2OfShift_sub 0 hμ₁ hμ₂ hμsub hrT (bullet2 A ℬ r Ω)
  have e1 := completedSlot2OfShift_map₂_bullet2 0 (succBilin k A) (LinearMap.mul k B) hMul r r hΩ Ω
  have e2 := completedSlot2OfShift_map₂_bullet2 0 (precBilin k A).flip (LinearMap.mul k B).flip
    hFlip r r hΩ Ω
  have f1 : bullet3 A ℬ (leg12_23 (succBilin k A) r r)
      (completedSlot2OfShift 0 (LinearMap.mul k B) hMul Ω Ω) =
      -(bullet3 A ℬ (leg12_23 (succBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) +
        bullet3 A ℬ (leg12_23 (succBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω)) := by
    rw [h2, map_neg, map_add]
  have f2 : bullet3 A ℬ (leg12_23 (precBilin k A).flip r r)
      (completedSlot2OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) =
      bullet3 A ℬ (leg12_23 (precBilin k A).flip r r)
        (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) := by
    rw [h2F]
  exact hstep1.trans (hstep2.trans ((congrArg₂ (· - ·) e1 e2).trans (congrArg₂ (· - ·) f1 f2)))

private theorem slot3_bullet2_factor (r : A ⊗[k] A)
    (Ω : CompletedTensor k ℬ ℬ) (hΩ : IsRowColFinite Ω)
    (hMul : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → LinearMap.mul k B x y ∈ ℬ (i + j + 0))
    (hFlip : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j →
      (LinearMap.mul k B).flip x y ∈ ℬ (i + j + 0))
    (h3 : completedSlot3OfShift 0 (LinearMap.mul k B) hMul Ω Ω =
      -(completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω +
        completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω))
    (h3F : completedSlot3OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω =
      completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) :
    completedBracket13_23Maps (mul := inducedPreLieMulRightNovikov k A B)
        (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
        (bullet2 A ℬ r Ω) (bullet2 A ℬ r Ω) =
      -(bullet3 A ℬ (leg13_23 (circBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) +
          bullet3 A ℬ (leg13_23 (circBilin k A) r r)
            (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω)) -
        bullet3 A ℬ (leg13_23 (circBilin k A).flip r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) := by
  have hrT : IsRowColFinite (bullet2 A ℬ r Ω) := hΩ.bullet2 r
  have hν₁ := map₂_mem_tensorGrading (circBilin k A) (LinearMap.mul k B) hMul
  have hν₂ := map₂_mem_tensorGrading (circBilin k A).flip (LinearMap.mul k B).flip hFlip
  have hνsub : ∀ (i j : ℤ) {x y : A ⊗[k] B}, x ∈ tensorGrading A ℬ i → y ∈ tensorGrading A ℬ j →
      (TensorProduct.map₂ (circBilin k A) (LinearMap.mul k B) -
        TensorProduct.map₂ (circBilin k A).flip (LinearMap.mul k B).flip) x y ∈
        tensorGrading A ℬ (i + j + 0) :=
    fun i j {_ _} hx hy ↦ (tensorGrading A ℬ (i + j + 0)).sub_mem (hν₁ i j hx hy) (hν₂ i j hx hy)
  have hstep1 := completedSlot3OfShift_congr 0 inducedPreLieBracket_eq_sub
    (fun _ _ {_ _} hu hv ↦ by
      simpa only [add_zero, LinearMap.sub_apply] using (tensorGrading A ℬ _).sub_mem
        (inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
        (by simpa only [LinearMap.flip_apply, add_comm] using
          inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hv hu))
    hνsub (bullet2 A ℬ r Ω) (bullet2 A ℬ r Ω)
  have hstep2 := completedSlot3OfShift_sub 0 hν₁ hν₂ hνsub hrT (bullet2 A ℬ r Ω)
  have e1 := completedSlot3OfShift_map₂_bullet2 0 (circBilin k A) (LinearMap.mul k B) hMul r r hΩ Ω
  have e2 := completedSlot3OfShift_map₂_bullet2 0 (circBilin k A).flip (LinearMap.mul k B).flip
    hFlip r r hΩ Ω
  have f1 : bullet3 A ℬ (leg13_23 (circBilin k A) r r)
      (completedSlot3OfShift 0 (LinearMap.mul k B) hMul Ω Ω) =
      -(bullet3 A ℬ (leg13_23 (circBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) +
        bullet3 A ℬ (leg13_23 (circBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω)) := by
    rw [h3, map_neg, map_add]
  have f2 : bullet3 A ℬ (leg13_23 (circBilin k A).flip r r)
      (completedSlot3OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) =
      bullet3 A ℬ (leg13_23 (circBilin k A).flip r r)
        (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) := by
    rw [h3F]
  exact hstep1.trans (hstep2.trans ((congrArg₂ (· - ·) e1 e2).trans (congrArg₂ (· - ·) f1 f2)))

private theorem slot1_bullet2_factor (r : A ⊗[k] A)
    (Ω : CompletedTensor k ℬ ℬ) (hΩ : IsRowColFinite Ω)
    (hMul : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → LinearMap.mul k B x y ∈ ℬ (i + j + 0))
    (hFlip : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j →
      (LinearMap.mul k B).flip x y ∈ ℬ (i + j + 0)) :
    completedLeg12_13Maps (mul := inducedPreLieMulRightNovikov k A B)
        (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
        (bullet2 A ℬ r Ω) (bullet2 A ℬ r Ω) =
      bullet3 A ℬ (leg12_13 (succBilin k A) r r)
        (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) -
        bullet3 A ℬ (leg12_13 (precBilin k A).flip r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) := by
  have hrT : IsRowColFinite (bullet2 A ℬ r Ω) := hΩ.bullet2 r
  have hμ₁ := map₂_mem_tensorGrading (succBilin k A) (LinearMap.mul k B) hMul
  have hμ₂ := map₂_mem_tensorGrading (precBilin k A).flip (LinearMap.mul k B).flip hFlip
  have hμsub : ∀ (i j : ℤ) {x y : A ⊗[k] B}, x ∈ tensorGrading A ℬ i → y ∈ tensorGrading A ℬ j →
      (TensorProduct.map₂ (succBilin k A) (LinearMap.mul k B) -
        TensorProduct.map₂ (precBilin k A).flip (LinearMap.mul k B).flip) x y ∈
        tensorGrading A ℬ (i + j + 0) :=
    fun i j {_ _} hx hy ↦ (tensorGrading A ℬ (i + j + 0)).sub_mem (hμ₁ i j hx hy) (hμ₂ i j hx hy)
  have hstep1 := completedSlot1OfShift_congr 0 inducedPreLieMul_eq_sub
    (fun _ _ {_ _} hu hv ↦ by
      simpa only [add_zero] using inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
    hμsub (bullet2 A ℬ r Ω) (bullet2 A ℬ r Ω)
  have hstep2 := completedSlot1OfShift_sub 0 hμ₁ hμ₂ hμsub hrT (bullet2 A ℬ r Ω)
  have e1 := completedSlot1OfShift_map₂_bullet2 0 (succBilin k A) (LinearMap.mul k B) hMul r r hΩ Ω
  have e2 := completedSlot1OfShift_map₂_bullet2 0 (precBilin k A).flip (LinearMap.mul k B).flip
    hFlip r r hΩ Ω
  exact hstep1.trans (hstep2.trans (congrArg₂ (· - ·) e1 e2))

omit [SetLike.GradedMul ℬ] in
private theorem bullet3_combine_aux (r : A ⊗[k] A) (S₁ S₁' : CompletedTripleTensor k ℬ) :
    -(bullet3 A ℬ (leg12_13 (succBilin k A) r r) S₁ -
        bullet3 A ℬ (leg12_13 (precBilin k A).flip r r) S₁') +
      (-(bullet3 A ℬ (leg12_23 (succBilin k A) r r) S₁ +
          bullet3 A ℬ (leg12_23 (succBilin k A) r r) S₁') -
        bullet3 A ℬ (leg12_23 (precBilin k A).flip r r) S₁') +
      (-(bullet3 A ℬ (leg13_23 (circBilin k A) r r) S₁' +
          bullet3 A ℬ (leg13_23 (circBilin k A) r r) S₁) -
        bullet3 A ℬ (leg13_23 (circBilin k A).flip r r) S₁) =
      bullet3 A ℬ
        (leg13_12 (precBilin k A) r r - leg12_23 (symmDotBilin k A) r r -
          leg13_23 (succBilin k A) r r - leg13_23 (precBilin k A) r r) S₁' -
      bullet3 A ℬ
        (leg12_13 (succBilin k A) r r + leg12_23 (succBilin k A) r r +
          leg13_23 (symmStarBilin k A) r r) S₁ := by
  exact addHom_combine_aux
    ((bullet3 A ℬ).flip S₁).toAddMonoidHom ((bullet3 A ℬ).flip S₁').toAddMonoidHom
    (preNovikovAux1_eq r) (preNovikovAux2_eq r)

private theorem completedSEquationLHSMaps_bullet2_factor (r : A ⊗[k] A)
    (Ω : CompletedTensor k ℬ ℬ) (hΩ : IsRowColFinite Ω)
    (hMul : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → LinearMap.mul k B x y ∈ ℬ (i + j + 0))
    (hFlip : ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j →
      (LinearMap.mul k B).flip x y ∈ ℬ (i + j + 0))
    (h2 : completedSlot2OfShift 0 (LinearMap.mul k B) hMul Ω Ω =
      -(completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω +
        completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω))
    (h2F : completedSlot2OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω =
      completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω)
    (h3 : completedSlot3OfShift 0 (LinearMap.mul k B) hMul Ω Ω =
      -(completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω +
        completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω))
    (h3F : completedSlot3OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω =
      completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) :
    completedSEquationLHSMaps
        (mul := inducedPreLieMulRightNovikov k A B)
        (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
        (bullet2 A ℬ r Ω) =
      bullet3 A ℬ
        (leg13_12 (precBilin k A) r r - leg12_23 (symmDotBilin k A) r r -
          leg13_23 (succBilin k A) r r - leg13_23 (precBilin k A) r r)
        (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) -
      bullet3 A ℬ
        (leg12_13 (succBilin k A) r r + leg12_23 (succBilin k A) r r +
          leg13_23 (symmStarBilin k A) r r)
        (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) := by
  have h1 := slot1_bullet2_factor r Ω hΩ hMul hFlip
  have h2' := slot2_bullet2_factor r Ω hΩ hMul hFlip h2 h2F
  have h3' := slot3_bullet2_factor r Ω hΩ hMul hFlip h3 h3F
  have hsum : completedSEquationLHSMaps
      (mul := inducedPreLieMulRightNovikov k A B)
      (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
      (bullet2 A ℬ r Ω) =
      -(bullet3 A ℬ (leg12_13 (succBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) -
        bullet3 A ℬ (leg12_13 (precBilin k A).flip r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω)) +
      (-(bullet3 A ℬ (leg12_23 (succBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω) +
        bullet3 A ℬ (leg12_23 (succBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω)) -
        bullet3 A ℬ (leg12_23 (precBilin k A).flip r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω)) +
      (-(bullet3 A ℬ (leg13_23 (circBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B).flip hFlip Ω Ω) +
        bullet3 A ℬ (leg13_23 (circBilin k A) r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω)) -
        bullet3 A ℬ (leg13_23 (circBilin k A).flip r r)
          (completedSlot1OfShift 0 (LinearMap.mul k B) hMul Ω Ω)) :=
    congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (-·) h1) h2') h3'
  exact hsum.trans (bullet3_combine_aux r _ _)
end SEquationFactorizationAbstract

section InducedCasimirFactorization
variable {k A B : Type*} [Field k]
variable [PreNovikovRing A] [PreNovikovAlgebra k A] [RightNovikovRing B] [RightNovikovAlgebra k B]
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [∀ i, FiniteDimensional k (ℬ i)]
variable {form : LinearMap.BilinForm k B} [SetLike.GradedMul ℬ]

/-- Key factorization of the completed `S`-equation LHS on `r • Ω` (TeX L1644–L1656):
`-r_{12} ∘ r_{13} + r_{12} ∘ r_{23} + [r_{13}, r_{23}] = aux₁ • S₁' - aux₂ • S₁`. -/
theorem completedSEquationLHSMaps_inducedTensorCasimir (r : A ⊗[k] A)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    completedSEquationLHSMaps
        (mul := inducedPreLieMulRightNovikov k A B)
        (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
        (inducedTensorCasimir r hB) =
      bullet3 A ℬ
        (leg13_12 (precBilin k A) r r - leg12_23 (symmDotBilin k A) r r -
          leg13_23 (succBilin k A) r r - leg13_23 (precBilin k A) r r)
        (completedSlot1OfShift 0 (LinearMap.mul k B).flip
          (fun _ _ {_ _} hx hy ↦ by
            simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm] using
              SetLike.GradedMul.mul_mem hy hx)
          (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB)) -
      bullet3 A ℬ
        (leg12_13 (succBilin k A) r r + leg12_23 (succBilin k A) r r +
          leg13_23 (symmStarBilin k A) r r)
        (completedSlot1OfShift 0 (LinearMap.mul k B)
          (fun _ _ {_ _} hx hy ↦ by
            simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
          (canonicalCasimir ℬ form hB) (canonicalCasimir ℬ form hB)) := by
  rw [inducedTensorCasimir_def]
  exact completedSEquationLHSMaps_bullet2_factor r (canonicalCasimir ℬ form hB)
    (isRowColFinite_canonicalCasimir (hB := hB))
    (fun _ _ {_ _} hx hy ↦ by
      simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
    (fun _ _ {_ _} hx hy ↦ by
      simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm] using
        SetLike.GradedMul.mul_mem hy hx)
    (completedSlot2OfShift_mul_canonicalCasimir hB)
    (completedSlot2OfShift_mulFlip_canonicalCasimir hB)
    (completedSlot3OfShift_mul_canonicalCasimir hB)
    (completedSlot3OfShift_mulFlip_canonicalCasimir hB)

/-- Unbundled forward direction of Theorem 4.4. -/
theorem isCompletedSEquationSolutionMaps_inducedTensorCasimir {r : A ⊗[k] A}
    (hr : IsSymmTensor r) (hybe : IsPreNovikovYBESolution r)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    IsCompletedSEquationSolutionMaps
      (mul := inducedPreLieMulRightNovikov k A B)
      (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
      (inducedTensorCasimir r hB) := by
  refine ⟨isRowColFinite_inducedTensorCasimir r hB, ?_⟩
  simp only [completedSEquationLHSMaps_inducedTensorCasimir r hB,
    preNovikovYBE_aux1 hr hybe, preNovikovYBE_aux2 hr hybe, map_zero, LinearMap.zero_apply,
    sub_zero]

/-- **Theorem 4.4 (`\label{pro:p-NYBE}`, forward direction)**: if `r ∈ A ⊗ A` is a symmetric
solution of the p-NYBE in a pre-Novikov algebra `A` and `(B, ℬ, form)` is a piece-finite quadratic
`ℤ`-graded right Novikov algebra, then `r_L = inducedCasimirTensor r hB` is a completed solution of
the `S`-equation in `InducedPreLieRightNovikov k A B`. -/
theorem isCompletedSEquationSolution_inducedCasimirTensor {r : A ⊗[k] A}
    (hr : IsSymmTensor r) (hybe : IsPreNovikovYBESolution r)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    IsCompletedSEquationSolution (inducedPreLieGrading k A ℬ) (inducedCasimirTensor r hB) := by
  rw [inducedCasimirTensor_def]
  exact (isCompletedSEquationSolutionMaps_transport_iff
    (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A B))
    (inducedPreLiePieceEquiv k A ℬ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv)
    (fun _ _ {_ _} hu hv ↦ SetLike.GradedMul.mul_mem hu hv)
    (inducedTensorCasimir r hB)).mpr
      (isCompletedSEquationSolutionMaps_inducedTensorCasimir hr hybe hB)
end InducedCasimirFactorization

/-! ### 2. Laurent Affinization `iff` Characterization -/

section LaurentAffinizationYBE
variable {k A : Type*} [Field k] [PreNovikovRing A] [PreNovikovAlgebra k A]

/-- Unbundled Laurent affinization tensor `r_L = ∑_i (r_1 ⊗ t^i) ⊗ (r_2 ⊗ t^{-i-1})` on
`A ⊗[k] LaurentRightNovikov k`. -/
noncomputable def laurentInducedTensor (r : A ⊗[k] A) :
    CompletedTensor k (tensorGrading A (laurentRightNovikovGrading k))
      (tensorGrading A (laurentRightNovikovGrading k)) :=
  inducedTensorCasimir r (isQuadraticGradedRightNovikov_laurentRightNovikov k)

/-- Bundled Laurent affinization tensor `r_L = ∑_i (r_1 ⊗ t^i) ⊗ (r_2 ⊗ t^{-i-1})` on
`InducedPreLieRightNovikov k A (LaurentRightNovikov k)`. -/
noncomputable def laurentInducedCasimir (r : A ⊗[k] A) :
    CompletedTensor k (inducedPreLieGrading k A (laurentRightNovikovGrading k))
      (inducedPreLieGrading k A (laurentRightNovikovGrading k)) :=
  inducedCasimirTensor r (isQuadraticGradedRightNovikov_laurentRightNovikov k)

/-- Explicit bidegree-`(p, q)` entry of `laurentInducedTensor r`: nonzero iff `p + q + 3 = 0`,
matching `∑_i (x_α ⊗ t^i) ⊗ (y_α ⊗ t^{-i-1})` with `i = p + 1`. -/
theorem laurentInducedTensor_apply (r : A ⊗[k] A) (p q : ℤ) :
    laurentInducedTensor r p q =
      if p + q + 3 = 0 then
        bullet2PieceEquiv A (laurentRightNovikovGrading k) p q
          (r ⊗ₜ[k] (laurentRightNovikovGradingEquiv k p 1 ⊗ₜ[k]
            laurentRightNovikovGradingEquiv k q 1))
      else 0 := by
  rw [laurentInducedTensor, inducedTensorCasimir_def, bullet2_apply,
    canonicalCasimir_laurentRightNovikov]
  split_ifs with h <;> simp

private theorem laurent_symm_of_induced (r : A ⊗[k] A)
    (hsymm : IsSymmCompletedTensor (laurentInducedTensor r)) : IsSymmTensor r := by
  have hEntry : completedFlip k (tensorGrading A (laurentRightNovikovGrading k))
      (tensorGrading A (laurentRightNovikovGrading k)) (laurentInducedTensor r) (-1) (-2) =
      laurentInducedTensor r (-1) (-2) :=
    congrFun (congrFun hsymm (-1)) (-2)
  rw [laurentInducedTensor, inducedTensorCasimir_def, completedFlip_bullet2,
    isSymmCompletedTensor_canonicalCasimir, bullet2_apply, bullet2_apply,
    canonicalCasimir_laurentRightNovikov] at hEntry
  have h0 : (-1 : ℤ) + (-2) + 3 = 0 := by omega
  simp only [h0, ↓reduceIte] at hEntry
  have h1 := (bullet2PieceEquiv A (laurentRightNovikovGrading k) (-1) (-2)).injective hEntry
  let sc := (TensorProduct.lid k k).toLinearMap ∘ₗ
    (TensorProduct.congr (laurentRightNovikovGradingEquiv k (-1)).symm
      (laurentRightNovikovGradingEquiv k (-2)).symm).toLinearMap
  have h2 := congrArg ((TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ sc.lTensor (A ⊗[k] A)) h1
  simpa [sc] using h2

/-- Symmetry equivalence for Laurent affinization: `laurentInducedCasimir r`
is a symmetric completed 2-tensor if and only if `r` is symmetric. -/
theorem isSymmCompletedTensor_laurentInducedCasimir_iff (r : A ⊗[k] A) :
    IsSymmCompletedTensor (laurentInducedCasimir r) ↔ IsSymmTensor r := by
  rw [laurentInducedCasimir, inducedCasimirTensor_def,
    isSymmCompletedTensor_completedTensorCongr_iff]
  exact ⟨laurent_symm_of_induced r, fun hr ↦
    isSymmCompletedTensor_inducedTensorCasimir hr
      (isQuadraticGradedRightNovikov_laurentRightNovikov k)⟩

private theorem laurent_slot1_mul_neg1_neg2_neg3 :
    completedSlot1OfShift 0 (LinearMap.mul k (LaurentRightNovikov k))
        (fun _ _ {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.mul_apply'] using SetLike.GradedMul.mul_mem hx hy)
        (canonicalCasimir (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k))
        (canonicalCasimir (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k)) (-1) (-2) (-3) = 0 := by
  rw [completedSlot1OfShift_apply, finsum_eq_single _ (-1) fun i hi ↦ by
    rw [canonicalCasimir_laurentRightNovikov k i (-2)]
    split_ifs with h
    · omega
    · rw [zero_tmul, map_zero]]
  rw [canonicalCasimir_laurentRightNovikov k (-1) (-2)]
  split_ifs with h1
  · rw [canonicalCasimir_laurentRightNovikov k (-1 - 0 - -1) (-3)]
    split_ifs with h2
    · rw [completedSlot1Piece_tmul]
      have h0 : (⟨LinearMap.mul k (LaurentRightNovikov k)
          (laurentRightNovikovGradingEquiv k (-1) 1).val
          (laurentRightNovikovGradingEquiv k (-1 - 0 - -1) 1).val,
          by
            rw [show (-1 : ℤ) = (-1 : ℤ) + (-1 - 0 - -1) by omega]
            exact SetLike.GradedMul.mul_mem (laurentRightNovikovGradingEquiv k (-1) 1).2
              (laurentRightNovikovGradingEquiv k (-1 - 0 - -1) 1).2⟩ :
          laurentRightNovikovGrading k (-1)) = 0 := by
        apply Subtype.ext
        simp only [LinearMap.mul_apply', val_laurentRightNovikovGradingEquiv,
          show (-1 : ℤ) + 1 = 0 by omega, show (-1 : ℤ) - 0 - -1 + 1 = 1 by omega,
          one_smul, LaurentRightNovikov.T_mul_T, zero_zsmul, Submodule.coe_zero]
      rw [h0, zero_tmul]
    · omega
  · omega

private theorem laurent_slot1_mulFlip_neg1_neg2_neg3 :
    completedSlot1OfShift 0 (LinearMap.mul k (LaurentRightNovikov k)).flip
        (fun _ _ {_ _} hx hy ↦ by
          simpa only [add_zero, LinearMap.flip_apply, LinearMap.mul_apply', add_comm] using
            SetLike.GradedMul.mul_mem hy hx)
        (canonicalCasimir (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k))
        (canonicalCasimir (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k)) (-1) (-2) (-3) =
      laurentRightNovikovGradingEquiv k (-1) 1 ⊗ₜ[k]
        (laurentRightNovikovGradingEquiv k (-2) 1 ⊗ₜ[k]
          laurentRightNovikovGradingEquiv k (-3) 1) := by
  rw [completedSlot1OfShift_apply, finsum_eq_single _ (-1) fun i hi ↦ by
    rw [canonicalCasimir_laurentRightNovikov k i (-2)]
    split_ifs with h
    · omega
    · rw [zero_tmul, map_zero]]
  rw [canonicalCasimir_laurentRightNovikov k (-1) (-2)]
  split_ifs with h1
  · rw [canonicalCasimir_laurentRightNovikov k (-1 - 0 - -1) (-3)]
    split_ifs with h2
    · rw [completedSlot1Piece_tmul]
      congr 1; apply Subtype.ext
      simp only [LinearMap.flip_apply, LinearMap.mul_apply', val_laurentRightNovikovGradingEquiv,
        show (-1 : ℤ) + 1 = 0 by omega, show (-1 : ℤ) - 0 - -1 + 1 = 1 by omega,
        one_smul, LaurentRightNovikov.T_mul_T]
      rfl
    · omega
  · omega

/-- **Theorem 4.4 (`\label{pro:p-NYBE}`, Laurent `iff` characterization)**:
for `B = LaurentRightNovikov k` over any field `k`, `laurentInducedCasimir r` is a symmetric
completed solution of the `S`-equation in `InducedPreLieRightNovikov k A (LaurentRightNovikov k)`
if and only if `r` is a symmetric solution of the p-NYBE in `A`. -/
theorem isCompletedSEquationSolution_laurentInducedCasimir_iff (r : A ⊗[k] A) :
    (IsSymmCompletedTensor (laurentInducedCasimir r) ∧
        IsCompletedSEquationSolution (inducedPreLieGrading k A (laurentRightNovikovGrading k))
          (laurentInducedCasimir r)) ↔
      (IsSymmTensor r ∧ IsPreNovikovYBESolution r) := by
  refine ⟨fun ⟨hsymmL, hsolL⟩ ↦ ?_, fun ⟨hr, hybe⟩ ↦
    ⟨(isSymmCompletedTensor_laurentInducedCasimir_iff r).mpr hr,
      isCompletedSEquationSolution_inducedCasimirTensor hr hybe
        (isQuadraticGradedRightNovikov_laurentRightNovikov k)⟩⟩
  have hr : IsSymmTensor r := (isSymmCompletedTensor_laurentInducedCasimir_iff r).mp hsymmL
  refine ⟨hr, ?_⟩
  have hsolM : IsCompletedSEquationSolutionMaps
      (mul := inducedPreLieMulRightNovikov k A (LaurentRightNovikov k))
      (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading
        (laurentRightNovikovGrading k) hu hv)
      (laurentInducedTensor r) :=
    (isCompletedSEquationSolutionMaps_transport_iff
      (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A (LaurentRightNovikov k)))
      (inducedPreLiePieceEquiv k A (laurentRightNovikovGrading k)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading
        (laurentRightNovikovGrading k) hu hv)
      (fun _ _ {_ _} hu hv ↦ SetLike.GradedMul.mul_mem hu hv)
      (laurentInducedTensor r)).mp hsolL
  have hlhs : completedSEquationLHSMaps
      (mul := inducedPreLieMulRightNovikov k A (LaurentRightNovikov k))
      (fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading
        (laurentRightNovikovGrading k) hu hv)
      (laurentInducedTensor r) = 0 := hsolM.2
  rw [laurentInducedTensor, completedSEquationLHSMaps_inducedTensorCasimir r
    (isQuadraticGradedRightNovikov_laurentRightNovikov k)] at hlhs
  have hEntry := congrArg (unbullet3 A (laurentRightNovikovGrading k) (-1) (-2) (-3)) hlhs
  rw [map_sub, map_zero, unbullet3_bullet3, unbullet3_bullet3,
    laurent_slot1_mul_neg1_neg2_neg3, laurent_slot1_mulFlip_neg1_neg2_neg3,
    tmul_zero, sub_zero] at hEntry
  let sc3 := (TensorProduct.lid k k).toLinearMap ∘ₗ
    (TensorProduct.lid k k).toLinearMap.lTensor k ∘ₗ
    (TensorProduct.congr (laurentRightNovikovGradingEquiv k (-1)).symm
      (TensorProduct.congr (laurentRightNovikovGradingEquiv k (-2)).symm
        (laurentRightNovikovGradingEquiv k (-3)).symm)).toLinearMap
  have haux : leg13_12 (precBilin k A) r r - leg12_23 (symmDotBilin k A) r r -
      leg13_23 (succBilin k A) r r - leg13_23 (precBilin k A) r r = 0 := by
    have h0 := congrArg ((TensorProduct.rid k (A ⊗[k] (A ⊗[k] A))).toLinearMap ∘ₗ
      sc3.lTensor (A ⊗[k] (A ⊗[k] A))) hEntry
    simpa [sc3] using h0
  have hswap : preNovikovYBELHS r = -swap12 k A (swap23 k A
      (leg13_12 (precBilin k A) r r - leg12_23 (symmDotBilin k A) r r -
        leg13_23 (succBilin k A) r r - leg13_23 (precBilin k A) r r)) := by
    rw [map_sub, map_sub, map_sub, map_sub, map_sub, map_sub,
      leg13_12_eq_swap23, swap23_swap23, swap12_leg12_13_self _ hr,
      swap23_leg12_23_self _ hr, swap23_leg13_23_self _ hr, swap23_leg13_23_self _ hr,
      swap12_leg12_23_self _ hr, swap12_leg12_23_self _ hr, ← leg23_13_eq_swap12,
      preNovikovYBELHS_def, circBilin_def, leg12_13_add]
    simp only [LinearMap.add_apply]; abel
  rw [isPreNovikovYBESolution_iff, hswap, haux, map_zero, map_zero, neg_zero]
end LaurentAffinizationYBE

end Papers.arxiv_2507_00492

