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

public import Papers.arxiv_2507_00492.AlgebraAffinization
public import Papers.arxiv_2507_00492.QuadraticRightNovikov
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Completed Pre-Lie Bialgebras and Tensor Compatibility Expansions

Second part of Section 3.2 of `arXiv:2507.00492v1` (*Infinite-dimensional pre-Lie bialgebras via
affinization of pre-Novikov bialgebras* by Yue Li and Yanyong Hong), proved under standard Lean
axioms:

- **Main declarations**:
  - `IsCompletedPreLieBialgebraCompat1Maps`, `IsCompletedPreLieBialgebraCompat2Maps`,
    `IsCompletedPreLieBialgebraMaps`, `IsCompletedPreLieBialgebraCompat1`,
    `IsCompletedPreLieBialgebraCompat2`, `IsCompletedPreLieBialgebra`, and the finite-dimensional
    specialization `isCompletedPreLieBialgebra_trivialGrading_iff`.
  - Compatibility residual tensors `lfdRes1`–`lfdRes8` and pure-tensor / bilinear compatibility
    expansions `compat1_induced_tmul`, `compat2_induced_tmul`, `compat1_induced_of_lfd`,
    `compat2_induced_of_lfd` for `\label{thm-bi}`.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open scoped TensorProduct DirectSum

/-! ### 4. Completed Pre-Lie Bialgebras -/

section CompletedPreLieBialgebras
variable {R L : Type*} [CommRing R]

/-- First completed pre-Lie bialgebra compatibility for explicit maps. -/
def IsCompletedPreLieBialgebraCompat1Maps [AddCommGroup L] [Module R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    (mul : L →ₗ[R] L →ₗ[R] L) (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) : Prop :=
  let τ := (completedFlip R ℒ ℒ).toLinearMap
  ∀ a b : L, (δ - τ ∘ₗ δ) (mul a b) - completedMapLeft ℒ ℒ ℒ (mul a) ((δ - τ ∘ₗ δ) b) -
    completedMapRight ℒ ℒ ℒ (mul a) ((δ - τ ∘ₗ δ) b) - completedMapRight ℒ ℒ ℒ (mul.flip b) (δ a) +
    completedMapLeft ℒ ℒ ℒ (mul.flip b) (τ (δ a)) = 0

/-- Second completed pre-Lie bialgebra compatibility for explicit maps. -/
def IsCompletedPreLieBialgebraCompat2Maps [AddCommGroup L] [Module R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    (mul : L →ₗ[R] L →ₗ[R] L) (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) : Prop :=
  ∀ a b : L, δ (mul a b - mul b a) - completedMapRight ℒ ℒ ℒ (mul.flip b - mul b) (δ a) -
    completedMapRight ℒ ℒ ℒ (mul a - mul.flip a) (δ b) - completedMapLeft ℒ ℒ ℒ (mul a) (δ b) +
    completedMapLeft ℒ ℒ ℒ (mul b) (δ a) = 0

/-- Unbundled completed pre-Lie bialgebra predicate for explicit graded `mul` and coproduct `δ`. -/
def IsCompletedPreLieBialgebraMaps [AddCommGroup L] [Module R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    (mul : L →ₗ[R] L →ₗ[R] L) (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) : Prop :=
  LinearMap.IsLeftSymmetric mul ∧
    (∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j)) ∧
    IsCompletedPreLieCoalgebra ℒ δ ∧
    IsCompletedPreLieBialgebraCompat1Maps ℒ mul δ ∧
    IsCompletedPreLieBialgebraCompat2Maps ℒ mul δ

@[simp, grind =] theorem isCompletedPreLieBialgebraMaps_iff [AddCommGroup L] [Module R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    (mul : L →ₗ[R] L →ₗ[R] L) (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) :
    IsCompletedPreLieBialgebraMaps ℒ mul δ ↔
      LinearMap.IsLeftSymmetric mul ∧
        (∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j)) ∧
        IsCompletedPreLieCoalgebra ℒ δ ∧
        IsCompletedPreLieBialgebraCompat1Maps ℒ mul δ ∧
        IsCompletedPreLieBialgebraCompat2Maps ℒ mul δ := Iff.rfl
alias isCompletedPreLieBialgebraMaps_def := isCompletedPreLieBialgebraMaps_iff

/-- First completed pre-Lie bialgebra compatibility equation. -/
def IsCompletedPreLieBialgebraCompat1 [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ] (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) :
    Prop := IsCompletedPreLieBialgebraCompat1Maps ℒ (LinearMap.mul R L) δ

/-- Second completed pre-Lie bialgebra compatibility equation. -/
def IsCompletedPreLieBialgebraCompat2 [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ] (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) :
    Prop := IsCompletedPreLieBialgebraCompat2Maps ℒ (LinearMap.mul R L) δ

/-- A *completed pre-Lie `R`-bialgebra*. -/
def IsCompletedPreLieBialgebra [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ] (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) :
    Prop := IsCompletedPreLieCoalgebra ℒ δ ∧
      IsCompletedPreLieBialgebraCompat1 ℒ δ ∧ IsCompletedPreLieBialgebraCompat2 ℒ δ

@[simp, grind =] theorem isCompletedPreLieBialgebra_iff [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ] (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) :
    IsCompletedPreLieBialgebra ℒ δ ↔ IsCompletedPreLieCoalgebra ℒ δ ∧
      IsCompletedPreLieBialgebraCompat1 ℒ δ ∧ IsCompletedPreLieBialgebraCompat2 ℒ δ := Iff.rfl
alias isCompletedPreLieBialgebra_def := isCompletedPreLieBialgebra_iff

theorem isCompletedPreLieBialgebra_iff_maps [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ] [SetLike.GradedMul ℒ]
    (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) :
    IsCompletedPreLieBialgebra ℒ δ ↔ IsCompletedPreLieBialgebraMaps ℒ (LinearMap.mul R L) δ :=
  ⟨fun h ↦ ⟨LeftPreLieAlgebra.isLeftSymmetric_mul, fun _ _ _ _ hx hy ↦
      SetLike.GradedMul.mul_mem hx hy, h⟩, fun h ↦ h.2.2⟩

section TrivialGradingBialgebra
variable [AddCommGroup L] [Module R L]

private theorem trivialEquiv_def (t : CompletedTensor R (trivialGrading R L) (trivialGrading R L)) :
    completedTensorTrivialEquiv R L t =
      (TensorProduct.congr (trivialGradingPieceZeroEquiv R L)
        (trivialGradingPieceZeroEquiv R L)).symm (t 0 0) := rfl

private theorem trivialEquiv_completedFlip
    (t : CompletedTensor R (trivialGrading R L) (trivialGrading R L)) :
    completedTensorTrivialEquiv R L (completedFlip R (trivialGrading R L) (trivialGrading R L) t) =
      TensorProduct.comm R L L (completedTensorTrivialEquiv R L t) := by
  rw [trivialEquiv_def, trivialEquiv_def, completedFlip_apply]
  induction t 0 0 using TensorProduct.inductionOn <;> simp_all

private theorem trivialEquiv_completedMapLeft (f : L →ₗ[R] L)
    (t : CompletedTensor R (trivialGrading R L) (trivialGrading R L)) :
    completedTensorTrivialEquiv R L
        (completedMapLeft (trivialGrading R L) (trivialGrading R L) (trivialGrading R L) f t) =
      f.rTensor L (completedTensorTrivialEquiv R L t) := by
  rw [trivialEquiv_def, trivialEquiv_def, completedMapLeft_apply, finsum_eq_single _ 0 fun i hi ↦ by
    have := subsingleton_trivialGrading_of_ne (R := R) (B := L) hi
    rw [Subsingleton.elim (t i 0) 0, map_zero]]
  induction t 0 0 using TensorProduct.inductionOn with
  | tmul u _ =>
    have hmem : f u.val ∈ trivialGrading R L 0 := Submodule.mem_top
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, Submodule.coe_subtype,
      TensorProduct.congr_symm, TensorProduct.congr_tmul, trivialGradingPieceZeroEquiv_symm_apply,
      gradedProj_of_mem_same (trivialGrading R L) hmem]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem trivialEquiv_completedMapRight (g : L →ₗ[R] L)
    (t : CompletedTensor R (trivialGrading R L) (trivialGrading R L)) :
    completedTensorTrivialEquiv R L
        (completedMapRight (trivialGrading R L) (trivialGrading R L) (trivialGrading R L) g t) =
      g.lTensor L (completedTensorTrivialEquiv R L t) := by
  apply (TensorProduct.comm R L L).injective
  rw [← trivialEquiv_completedFlip, completedFlip_completedMapRight, trivialEquiv_completedMapLeft,
    trivialEquiv_completedFlip]
  induction completedTensorTrivialEquiv R L t using TensorProduct.inductionOn <;> simp_all

/-- Under `trivialGrading R L`, a completed pre-Lie bialgebra is equivalent to an ordinary pre-Lie
bialgebra. -/
@[grind =] theorem isCompletedPreLieBialgebra_trivialGrading_iff
    {L : Type*} [LeftPreLieRing L] [LeftPreLieAlgebra R L] (δ : L →ₗ[R] L ⊗[R] L) :
    IsCompletedPreLieBialgebra (trivialGrading R L) (trivialCompletedCoproduct δ) ↔
      IsPreLieBialgebra δ := by
  rw [isCompletedPreLieBialgebra_iff, isPreLieBialgebra_iff,
    isCompletedPreLieCoalgebra_trivialGrading_iff]
  have htriv (x : L) : completedTensorTrivialEquiv R L (trivialCompletedCoproduct δ x) = δ x :=
    (completedTensorTrivialEquiv R L).apply_symm_apply (δ x)
  have hc1 : IsCompletedPreLieBialgebraCompat1 (trivialGrading R L) (trivialCompletedCoproduct δ) ↔
      IsPreLieBialgebraCompat1 δ := forall₂_congr fun a b ↦ by
    rw [← (completedTensorTrivialEquiv R L).injective.eq_iff, map_zero]
    simp only [map_add, map_sub, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      trivialEquiv_completedMapLeft, trivialEquiv_completedMapRight, trivialEquiv_completedFlip,
      htriv]
  have hc2 : IsCompletedPreLieBialgebraCompat2 (trivialGrading R L) (trivialCompletedCoproduct δ) ↔
      IsPreLieBialgebraCompat2 δ := forall₂_congr fun a b ↦ by
    rw [← (completedTensorTrivialEquiv R L).injective.eq_iff, map_zero]
    simp only [map_add, map_sub, trivialEquiv_completedMapLeft, trivialEquiv_completedMapRight,
      htriv]
  rw [hc1, hc2]
end TrivialGradingBialgebra
end CompletedPreLieBialgebras

/-! ### 5. Tensor Bullet & Compatibility Expansions -/

section BulletMapIdentities
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition ℬ]

private theorem gradedProj_tensorGrading_map (f : A →ₗ[R] A) (g : B →ₗ[R] B) (p i : ℤ)
    (w : tensorGrading A ℬ i) :
    gradedProj (tensorGrading A ℬ) p (TensorProduct.map f g w.val) =
      tensorGradingPieceEquiv A ℬ p
        (TensorProduct.map f (gradedProj ℬ p ∘ₗ g ∘ₗ (ℬ i).subtype)
          ((tensorGradingPieceEquiv A ℬ i).symm w)) := by
  obtain ⟨u, rfl⟩ := (tensorGradingPieceEquiv A ℬ i).surjective w
  rw [LinearEquiv.symm_apply_apply]
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    change gradedProj (tensorGrading A ℬ) p (f a ⊗ₜ[R] g x.val) =
      tensorGradingPieceEquiv A ℬ p (f a ⊗ₜ[R] gradedProj ℬ p (g x.val))
    induction g x.val using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp [tmul_zero]
    | @homogeneous r v =>
      by_cases hr : r = p
      · subst hr; rw [gradedProj_coe,
          gradedProj_of_mem_same (tensorGrading A ℬ) (tmul_mem_tensorGrading A ℬ (f a) v.2)]; rfl
      · rw [gradedProj_coe_of_ne ℬ v hr, tmul_zero, map_zero,
          gradedProj_of_mem_ne (tensorGrading A ℬ) (tmul_mem_tensorGrading A ℬ (f a) v.2) hr]
    | add _ _ ih₁ ih₂ => rw [tmul_add, map_add, map_add, tmul_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => rw [map_add, Submodule.coe_add, map_add, map_add, map_add, map_add, ih₁, ih₂]

private theorem completedMapLeft_bullet2 (f : A →ₗ[R] A) (g : B →ₗ[R] B) (u : A ⊗[R] A)
    {t : CompletedTensor R ℬ ℬ} (ht : IsRowColFinite t) :
    completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (TensorProduct.map f g) (bullet2 A ℬ u t) =
      bullet2 A ℬ (f.rTensor A u) (completedMapLeft ℬ ℬ ℬ g t) := by
  ext p q; simp only [completedMapLeft_apply, bullet2_apply]
  let mkL := (bullet2PieceEquiv A ℬ p q).toLinearMap ∘ₗ TensorProduct.mk R _ _ (f.rTensor A u)
  change _ = mkL (∑ᶠ i : ℤ, ((gradedProj ℬ p ∘ₗ g ∘ₗ (ℬ i).subtype).rTensor (ℬ q)) (t i q))
  rw [map_finsum mkL ((ht.1 q).subset fun _ hi h0 ↦ hi (by rw [h0, map_zero]))]
  refine finsum_congr fun i ↦ ?_; dsimp only [mkL]; simp only [LinearMap.comp_apply,
    LinearEquiv.coe_coe, mk_apply]
  induction u using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    induction t i q using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      simp only [bullet2PieceEquiv_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        Submodule.coe_subtype, gradedProj_tensorGrading_map, LinearEquiv.symm_apply_apply,
        TensorProduct.map_tmul]
    | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]

private theorem completedMapRight_bullet2 (f : A →ₗ[R] A) (g : B →ₗ[R] B) (u : A ⊗[R] A)
    {t : CompletedTensor R ℬ ℬ} (ht : IsRowColFinite t) :
    completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (TensorProduct.map f g) (bullet2 A ℬ u t) =
      bullet2 A ℬ (f.lTensor A u) (completedMapRight ℬ ℬ ℬ g t) := by
  apply (completedFlip R (tensorGrading A ℬ) (tensorGrading A ℬ)).injective
  rw [completedFlip_completedMapRight, completedFlip_bullet2,
    completedMapLeft_bullet2 f g _ ht.completedFlip, completedFlip_bullet2,
    completedFlip_completedMapRight]
  congr 1; induction u using TensorProduct.inductionOn <;> simp_all

private theorem completedMapLeft_add_fn {𝒞 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒞]
    (f₁ f₂ : A →ₗ[R] A) {t : CompletedTensor R 𝒞 𝒞} (ht : IsRowColFinite t) :
    completedMapLeft 𝒞 𝒞 𝒞 (f₁ + f₂) t =
      completedMapLeft 𝒞 𝒞 𝒞 f₁ t + completedMapLeft 𝒞 𝒞 𝒞 f₂ t := by
  ext p q; simp only [completedMapLeft_apply, Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.rTensor_add, LinearMap.add_apply]
  exact finsum_add_distrib ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))
    ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))

private theorem completedMapLeft_sub_fn {𝒞 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒞]
    (f₁ f₂ : A →ₗ[R] A) {t : CompletedTensor R 𝒞 𝒞} (ht : IsRowColFinite t) :
    completedMapLeft 𝒞 𝒞 𝒞 (f₁ - f₂) t =
      completedMapLeft 𝒞 𝒞 𝒞 f₁ t - completedMapLeft 𝒞 𝒞 𝒞 f₂ t := by
  ext p q; simp only [completedMapLeft_apply, Pi.sub_apply, LinearMap.comp_sub, LinearMap.sub_comp,
    LinearMap.rTensor_sub, LinearMap.sub_apply]
  exact finsum_sub_distrib ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))
    ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))

private theorem completedMapLeft_sub_tensor {𝒞 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒞]
    (f : A →ₗ[R] A) {t₁ t₂ : CompletedTensor R 𝒞 𝒞}
    (ht₁ : IsRowColFinite t₁) (ht₂ : IsRowColFinite t₂) :
    completedMapLeft 𝒞 𝒞 𝒞 f (t₁ - t₂) =
      completedMapLeft 𝒞 𝒞 𝒞 f t₁ - completedMapLeft 𝒞 𝒞 𝒞 f t₂ := by
  ext p q; simp only [completedMapLeft_apply, Pi.sub_apply, map_sub]
  exact finsum_sub_distrib ((ht₁.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))
    ((ht₂.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))

private theorem completedMapRight_add_fn {𝒞 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒞]
    (g₁ g₂ : A →ₗ[R] A) {t : CompletedTensor R 𝒞 𝒞} (ht : IsRowColFinite t) :
    completedMapRight 𝒞 𝒞 𝒞 (g₁ + g₂) t =
      completedMapRight 𝒞 𝒞 𝒞 g₁ t + completedMapRight 𝒞 𝒞 𝒞 g₂ t :=
  (completedFlip R 𝒞 𝒞).injective <| by
    simpa only [map_add, completedFlip_completedMapRight] using
      completedMapLeft_add_fn g₁ g₂ ht.completedFlip

private theorem completedMapRight_sub_fn {𝒞 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒞]
    (g₁ g₂ : A →ₗ[R] A) {t : CompletedTensor R 𝒞 𝒞} (ht : IsRowColFinite t) :
    completedMapRight 𝒞 𝒞 𝒞 (g₁ - g₂) t =
      completedMapRight 𝒞 𝒞 𝒞 g₁ t - completedMapRight 𝒞 𝒞 𝒞 g₂ t :=
  (completedFlip R 𝒞 𝒞).injective <| by
    simpa only [map_sub, completedFlip_completedMapRight] using
      completedMapLeft_sub_fn g₁ g₂ ht.completedFlip

private theorem completedMapRight_sub_tensor {𝒞 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒞]
    (g : A →ₗ[R] A) {t₁ t₂ : CompletedTensor R 𝒞 𝒞}
    (ht₁ : IsRowColFinite t₁) (ht₂ : IsRowColFinite t₂) :
    completedMapRight 𝒞 𝒞 𝒞 g (t₁ - t₂) =
      completedMapRight 𝒞 𝒞 𝒞 g t₁ - completedMapRight 𝒞 𝒞 𝒞 g t₂ :=
  (completedFlip R 𝒞 𝒞).injective <| by
    simpa only [map_sub, completedFlip_completedMapRight] using
      completedMapLeft_sub_tensor g ht₁.completedFlip ht₂.completedFlip
end BulletMapIdentities

section CompatibilityExpansion
variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
variable [RightNovikovRing B] [RightNovikovAlgebra k B]

section Residuals
variable (P S : A →ₗ[k] A →ₗ[k] A) (α β : A →ₗ[k] A ⊗[k] A)
local notation "τA" => LinearEquiv.toLinearMap (TensorProduct.comm k A A)

/-- Auxiliary residual tensor for pre-Novikov bialgebra compatibility expansion. -/
def lfdRes1 (a b : A) : A ⊗[k] A :=
  let C := P + S
  (τA ∘ₗ α + β) (C a b) - (((S a + (2 : ℕ) • P.flip a).rTensor A + (C a).lTensor A)
    ((τA ∘ₗ α + β) b) + (C.flip b).lTensor A (((2 : ℕ) • (τA ∘ₗ α) + β) a) -
    (P.flip b).rTensor A (τA (α a)))
/-- Auxiliary residual tensor for pre-Novikov bialgebra compatibility expansion. -/
def lfdRes2 (a b : A) : A ⊗[k] A :=
  let C := P + S
  τA (α (C a b - C b a)) - (((S a + P.flip a).rTensor A + (C a).lTensor A) (τA (α b)) -
    ((S b + P.flip b).rTensor A + (C b).lTensor A) (τA (α a)))
/-- Auxiliary residual tensor for pre-Novikov bialgebra compatibility expansion. -/
def lfdRes3 (a b : A) : A ⊗[k] A :=
  (α + β) (S a b + P b a) - ((S.flip b + P b).lTensor A (((2 : ℕ) • (τA ∘ₗ α) + β) a) -
    (P b).rTensor A (α a) + ((S a + (2 : ℕ) • P.flip a).rTensor A +
      (S a + P.flip a).lTensor A) ((α + β) b))
/-- Auxiliary residual tensor for pre-Novikov bialgebra compatibility expansion. -/
def lfdRes4 (a b : A) : A ⊗[k] A :=
  (α + β - τA ∘ₗ α - τA ∘ₗ β) (P b a) - ((P b).lTensor A ((τA ∘ₗ α + β) a) -
    (P b).rTensor A ((α + τA ∘ₗ β) a) + (P.flip a).lTensor A ((α + β) b) -
    (P.flip a).rTensor A ((τA ∘ₗ α + τA ∘ₗ β) b))
/-- Auxiliary residual tensor for pre-Novikov bialgebra compatibility expansion. -/
def lfdRes5 (a b : A) : A ⊗[k] A :=
  let C := P + S
  ((C.flip b).lTensor A - (P.flip b).rTensor A) ((τA ∘ₗ α + β) a) -
    ((C.flip a).lTensor A - (P.flip a).rTensor A) ((τA ∘ₗ α + β) b)
/-- Auxiliary residual tensor for pre-Novikov bialgebra compatibility expansion. -/
def lfdRes6 (a b : A) : A ⊗[k] A :=
  let C := P + S
  τA (α (C a b)) - ((C.flip b).lTensor A (τA (α a)) + (S a + P.flip a).rTensor A ((τA ∘ₗ α + β) b))
/-- Auxiliary residual tensor for pre-Novikov bialgebra compatibility expansion. -/
def lfdRes7 (a b : A) : A ⊗[k] A :=
  (S.flip b + P b).lTensor A (τA (α a)) - ((S.flip b + P b).rTensor A (α a) +
    (S a + P.flip a).lTensor A ((τA ∘ₗ α + τA ∘ₗ β) b) -
    (S a + P.flip a).rTensor A ((α + β) b))
/-- Auxiliary residual tensor for pre-Novikov bialgebra compatibility expansion. -/
def lfdRes8 (a b : A) : A ⊗[k] A :=
  (α + β) (P b a) - ((S.flip b + P b).lTensor A ((τA ∘ₗ α + β) a) +
    (P.flip a).rTensor A ((α + β) b))

private theorem comm_rTensor (f : A →ₗ[k] A) (u : A ⊗[k] A) :
    TensorProduct.comm k A A (f.rTensor A u) = f.lTensor A (TensorProduct.comm k A A u) := by
  induction u using TensorProduct.inductionOn <;> simp_all
private theorem comm_lTensor (f : A →ₗ[k] A) (u : A ⊗[k] A) :
    TensorProduct.comm k A A (f.lTensor A u) = f.rTensor A (TensorProduct.comm k A A u) := by
  induction u using TensorProduct.inductionOn <;> simp_all

private theorem comm_comm (u : A ⊗[k] A) :
    TensorProduct.comm k A A (TensorProduct.comm k A A u) = u := by
  induction u using TensorProduct.inductionOn <;> simp_all

private theorem flip_add_apply (f g : A →ₗ[k] A →ₗ[k] A) (x : A) :
    (f + g).flip x = f.flip x + g.flip x := rfl

private theorem sum6_eq {G : Type*} [AddCommMonoid G] {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : G}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) (h₅ : a₅ = b₅) (h₆ : a₆ = b₆) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ = b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := by subst_vars; rfl

private theorem add_split5 {G : Type*} [AddCommGroup G]
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : G}
    (h₁ : a₁ - b₁ - c₁ - d₁ + e₁ = 0) (h₂ : a₂ - b₂ - c₂ - d₂ + e₂ = 0) :
    (a₁ + a₂) - (b₁ + b₂) - (c₁ + c₂) - (d₁ + d₂) + (e₁ + e₂) = 0 := by
  calc (a₁ + a₂) - (b₁ + b₂) - (c₁ + c₂) - (d₁ + d₂) + (e₁ + e₂)
      = (a₁ - b₁ - c₁ - d₁ + e₁) + (a₂ - b₂ - c₂ - d₂ + e₂) := by abel
    _ = 0 + 0 := by rw [h₁, h₂]
    _ = 0 := add_zero 0

private theorem collect32 {W H G : Type*} [AddCommGroup W] [Module k W]
    [AddCommGroup H] [Module k H] [AddCommGroup G] [Module k G] (Bop : W →ₗ[k] H →ₗ[k] G)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 : W}
    {D1 tD1 D2 tD2 G0 K0 : H} :
    ((Bop a1 D1 - Bop a2 tD1 - (Bop a5 tD1 - Bop a6 D1)) -
      (Bop a3 D2 - Bop a4 tD2 - (Bop a7 tD2 - Bop a8 D2))) -
    ((Bop a9 (-tD1 + G0) - Bop a10 tD1 - (Bop a11 tD1 - Bop a12 (-tD1 + G0))) -
      (Bop a13 (tD1 - G0 + D2 + K0) - Bop a14 (-tD1 - K0) -
        (Bop a15 (-tD1 - K0) - Bop a16 (tD1 - G0 + D2 + K0)))) -
    ((Bop a17 D1 - Bop a18 (-D1 + G0) - (Bop a19 (-D1 + G0) - Bop a20 D1)) -
      (Bop a21 (-D1 - K0) - Bop a22 (D1 - G0 + tD2 + K0) -
        (Bop a23 (D1 - G0 + tD2 + K0) - Bop a24 (-D1 - K0)))) -
    ((Bop a25 (-D2 - K0) - Bop a26 (D2 - G0 + tD1 + K0)) -
      (Bop a27 D2 - Bop a28 (-D2 + G0))) +
    ((Bop a29 (-tD2 - K0) - Bop a30 (tD2 - G0 + D1 + K0)) -
      (Bop a31 tD2 - Bop a32 (-tD2 + G0))) =
    Bop (a1 + a6 - a17 - a18 - a19 - a20 - a21 - a22 - a23 - a24 - a30) D1 +
    Bop (-a2 - a5 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a26) tD1 +
    Bop (-a3 - a8 + a13 + a16 + a25 + a26 + a27 + a28) D2 +
    Bop (a4 + a7 - a22 - a23 - a29 - a30 - a31 - a32) tD2 +
    Bop (-a9 - a12 - a13 - a16 + a18 + a19 + a22 + a23 - a26 - a28 + a30 + a32) G0 +
    Bop (a13 + a14 + a15 + a16 - a21 - a22 - a23 - a24 + a25 + a26 - a29 - a30) K0 := by
  simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply]; abel_nf

private theorem collect24 {W H G : Type*} [AddCommGroup W] [Module k W]
    [AddCommGroup H] [Module k H] [AddCommGroup G] [Module k G] (Bop : W →ₗ[k] H →ₗ[k] G)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 : W} {D1 tD1 D2 tD2 G0 K0 : H} :
    ((Bop a1 D1 - Bop a2 tD1 - (Bop a3 D2 - Bop a4 tD2)) -
      ((Bop a5 D2 - Bop a6 tD2) - (Bop a7 D1 - Bop a8 tD1))) -
    ((Bop a9 (-D2 - K0) - Bop a10 (D2 - G0 + tD1 + K0)) -
      (Bop a11 D2 - Bop a12 (-D2 + G0))) -
    ((Bop a13 D1 - Bop a14 (-D1 + G0)) -
      (Bop a15 (-D1 - K0) - Bop a16 (D1 - G0 + tD2 + K0))) -
    ((Bop a17 (-tD1 + G0) - Bop a18 tD1) -
      (Bop a19 (tD1 - G0 + D2 + K0) - Bop a20 (-tD1 - K0))) +
    ((Bop a21 (-tD2 + G0) - Bop a22 tD2) -
      (Bop a23 (tD2 - G0 + D1 + K0) - Bop a24 (-tD2 - K0))) =
    Bop (a1 + a7 - a13 - a14 - a15 - a16 - a23) D1 +
    Bop (-a2 - a8 + a10 + a17 + a18 + a19 + a20) tD1 +
    Bop (-a3 - a5 + a9 + a10 + a11 + a12 + a19) D2 +
    Bop (a4 + a6 - a16 - a21 - a22 - a23 - a24) tD2 +
    Bop (-a10 - a12 + a14 + a16 - a17 - a19 + a21 + a23) G0 +
    Bop (a9 + a10 - a15 - a16 + a19 + a20 - a23 - a24) K0 := by
  simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply]; abel_nf

section GradedExpansion
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [SetLike.GradedMul ℬ]
variable [∀ i, FiniteDimensional k (ℬ i)] {form : LinearMap.BilinForm k B}
variable (hB : IsQuadraticGradedRightNovikov ℬ form)
local notation "𝒢" => tensorGrading A ℬ

theorem compat1_induced_tmul (a b : A) (x y : B) :
    let Δ := dualCompletedCoproduct ℬ form hB
    let δ := inducedCompletedCoproduct α β Δ Δ
    let M := inducedPreLieMulOfMaps P S (LinearMap.mul k B) (LinearMap.mul k B)
    let τ := (completedFlip k (tensorGrading A ℬ) (tensorGrading A ℬ)).toLinearMap
    let τB := completedFlip k ℬ ℬ
    (δ - τ ∘ₗ δ) (M (a ⊗ₜ[k] x) (b ⊗ₜ[k] y)) -
      completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (M (a ⊗ₜ[k] x)) ((δ - τ ∘ₗ δ) (b ⊗ₜ[k] y)) -
      completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (M (a ⊗ₜ[k] x)) ((δ - τ ∘ₗ δ) (b ⊗ₜ[k] y)) -
      completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (M.flip (b ⊗ₜ[k] y)) (δ (a ⊗ₜ[k] x)) +
      completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (M.flip (b ⊗ₜ[k] y)) (τ (δ (a ⊗ₜ[k] x))) =
      bullet2 A ℬ (lfdRes3 P S α β a b + lfdRes7 P S α β a b - lfdRes8 P S α β a b) (Δ (x * y)) +
      bullet2 A ℬ (-τA (lfdRes3 P S α β a b) + lfdRes7 P S α β a b + τA (lfdRes8 P S α β a b))
        (τB (Δ (x * y))) +
      bullet2 A ℬ (-lfdRes8 P S α β a b) (Δ (y * x)) +
      bullet2 A ℬ (τA (lfdRes8 P S α β a b)) (τB (Δ (y * x))) +
      bullet2 A ℬ (-lfdRes7 P S α β a b) (quadHelperG hB x y) +
      bullet2 A ℬ (lfdRes4 P α β a b - lfdRes8 P S α β a b + τA (lfdRes8 P S α β a b))
        (quadHelperK hB x y) := by
  intro Δ δ M τ τB
  have hfin := isCompletedCoproduct_dualCompletedCoproduct hB
  have hf_ax1 := (hfin x).bullet2 (β a)
  have hf_ax2 := (hfin x).completedFlip.bullet2 (TensorProduct.comm k A A (α a))
  have hf_by1 := (hfin y).bullet2 (β b)
  have hf_by2 := (hfin y).completedFlip.bullet2 (TensorProduct.comm k A A (α b))
  have hf_tby1 := (hfin y).completedFlip.bullet2 (TensorProduct.comm k A A (β b))
  have hf_tby2 := (hfin y).bullet2 (TensorProduct.comm k A A (TensorProduct.comm k A A (α b)))
  have hf_tax1 := (hfin x).completedFlip.bullet2 (TensorProduct.comm k A A (β a))
  have hf_tax2 := (hfin x).bullet2 (TensorProduct.comm k A A (TensorProduct.comm k A A (α a)))
  have hML_D (f : A →ₗ[k] A) (g : B →ₗ[k] B) (u : A ⊗[k] A) (z : B) :=
    completedMapLeft_bullet2 f g u (hfin z)
  have hML_tD (f : A →ₗ[k] A) (g : B →ₗ[k] B) (u : A ⊗[k] A) (z : B) :=
    completedMapLeft_bullet2 f g u (hfin z).completedFlip
  have hMR_D (f : A →ₗ[k] A) (g : B →ₗ[k] B) (u : A ⊗[k] A) (z : B) :=
    completedMapRight_bullet2 f g u (hfin z)
  have hMR_tD (f : A →ₗ[k] A) (g : B →ₗ[k] B) (u : A ⊗[k] A) (z : B) :=
    completedMapRight_bullet2 f g u (hfin z).completedFlip
  have hMab : M (a ⊗ₜ[k] x) (b ⊗ₜ[k] y) = S a b ⊗ₜ[k] (x * y) - P b a ⊗ₜ[k] (y * x) :=
    inducedPreLieMulOfMaps_tmul P S (LinearMap.mul k B) (LinearMap.mul k B) a b x y
  have hL_ax : M (a ⊗ₜ[k] x) = TensorProduct.map (S a) (LinearMap.mulLeft k x) -
      TensorProduct.map (P.flip a) (LinearMap.mulRight k x) := TensorProduct.ext' fun _ _ ↦ rfl
  have hR_by : M.flip (b ⊗ₜ[k] y) = TensorProduct.map (S.flip b) (LinearMap.mulRight k y) -
      TensorProduct.map (P b) (LinearMap.mulLeft k y) := TensorProduct.ext' fun _ _ ↦ rfl
  rw [hMab, hL_ax, hR_by]
  conv_lhs =>
    simp only [δ, τ, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub,
      inducedCompletedCoproduct_tmul, completedFlip_bullet2, completedFlip_completedFlip]
  dsimp only [Δ, τB]
  conv_lhs =>
    simp only [completedMapLeft_sub_fn (𝒞 := 𝒢) _ _ ((hf_by1.sub hf_by2).sub (hf_tby1.sub hf_tby2)),
      completedMapRight_sub_fn (𝒞 := 𝒢) _ _ ((hf_by1.sub hf_by2).sub (hf_tby1.sub hf_tby2)),
      completedMapRight_sub_fn (𝒞 := 𝒢) _ _ (hf_ax1.sub hf_ax2),
      completedMapLeft_sub_fn (𝒞 := 𝒢) _ _ (hf_tax1.sub hf_tax2),
      completedMapLeft_sub_tensor (𝒞 := 𝒢) _ (hf_by1.sub hf_by2) (hf_tby1.sub hf_tby2),
      completedMapLeft_sub_tensor (𝒞 := 𝒢) _ hf_by1 hf_by2,
      completedMapLeft_sub_tensor (𝒞 := 𝒢) _ hf_tby1 hf_tby2,
      completedMapRight_sub_tensor (𝒞 := 𝒢) _ (hf_by1.sub hf_by2) (hf_tby1.sub hf_tby2),
      completedMapRight_sub_tensor (𝒞 := 𝒢) _ hf_by1 hf_by2,
      completedMapRight_sub_tensor (𝒞 := 𝒢) _ hf_tby1 hf_tby2,
      completedMapRight_sub_tensor (𝒞 := 𝒢) _ hf_ax1 hf_ax2,
      completedMapLeft_sub_tensor (𝒞 := 𝒢) _ hf_tax1 hf_tax2,
      hML_D, hML_tD, hMR_D, hMR_tD,
      completedMapLeft_mulLeft_dualCompletedCoproduct,
      completedMapRight_mulLeft_dualCompletedCoproduct,
      completedMapRight_mulRight_dualCompletedCoproduct,
      completedMapLeft_mulRight_dualCompletedCoproduct,
      completedMapLeft_mulLeft_flip_dualCompletedCoproduct,
      completedMapLeft_mulRight_flip_dualCompletedCoproduct,
      completedMapRight_mulLeft_flip_dualCompletedCoproduct,
      completedMapRight_mulRight_flip_dualCompletedCoproduct,
      quadHelperG_comm hB y x, quadHelperK_comm hB y x]
  ((refine (collect32 (bullet2 A ℬ)).trans (sum6_eq (congrArg (bullet2 A ℬ · _) ?_)
    (congrArg (bullet2 A ℬ · _) ?_) (congrArg (bullet2 A ℬ · _) ?_)
    (congrArg (bullet2 A ℬ · _) ?_) (congrArg (bullet2 A ℬ · _) ?_)
    (congrArg (bullet2 A ℬ · _) ?_))) <;>
    simp only [lfdRes3, lfdRes4, lfdRes7, lfdRes8, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_add, LinearMap.lTensor_add,
      map_add, map_sub, two_nsmul, comm_rTensor, comm_lTensor, comm_comm]) <;> abel

theorem compat2_induced_tmul (a b : A) (x y : B) :
    let Δ := dualCompletedCoproduct ℬ form hB
    let δ := inducedCompletedCoproduct α β Δ Δ
    let M := inducedPreLieMulOfMaps P S (LinearMap.mul k B) (LinearMap.mul k B)
    let τB := completedFlip k ℬ ℬ
    δ (M (a ⊗ₜ[k] x) (b ⊗ₜ[k] y) - M (b ⊗ₜ[k] y) (a ⊗ₜ[k] x)) -
      completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (M.flip (b ⊗ₜ[k] y) - M (b ⊗ₜ[k] y)) (δ (a ⊗ₜ[k] x)) -
      completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (M (a ⊗ₜ[k] x) - M.flip (a ⊗ₜ[k] x)) (δ (b ⊗ₜ[k] y)) -
      completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (M (a ⊗ₜ[k] x)) (δ (b ⊗ₜ[k] y)) +
      completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ)
        (M (b ⊗ₜ[k] y)) (δ (a ⊗ₜ[k] x)) =
      bullet2 A ℬ (lfdRes1 P S α β a b + lfdRes5 P S α β a b - lfdRes6 P S α β a b) (Δ (x * y)) +
      bullet2 A ℬ (-lfdRes6 P S α β a b) (τB (Δ (x * y))) +
      bullet2 A ℬ (-lfdRes1 P S α β b a + lfdRes5 P S α β a b + lfdRes6 P S α β b a) (Δ (y * x)) +
      bullet2 A ℬ (lfdRes6 P S α β b a) (τB (Δ (y * x))) +
      bullet2 A ℬ (-lfdRes2 P S α a b + lfdRes6 P S α β a b - lfdRes6 P S α β b a)
        (quadHelperG hB x y) +
      bullet2 A ℬ (lfdRes5 P S α β a b) (quadHelperK hB x y) := by
  intro Δ δ M τB
  have hfin := isCompletedCoproduct_dualCompletedCoproduct hB
  have hf_ax1 := (hfin x).bullet2 (β a)
  have hf_ax2 := (hfin x).completedFlip.bullet2 (TensorProduct.comm k A A (α a))
  have hf_by1 := (hfin y).bullet2 (β b)
  have hf_by2 := (hfin y).completedFlip.bullet2 (TensorProduct.comm k A A (α b))
  have hML_D (f : A →ₗ[k] A) (g : B →ₗ[k] B) (u : A ⊗[k] A) (z : B) :=
    completedMapLeft_bullet2 f g u (hfin z)
  have hML_tD (f : A →ₗ[k] A) (g : B →ₗ[k] B) (u : A ⊗[k] A) (z : B) :=
    completedMapLeft_bullet2 f g u (hfin z).completedFlip
  have hMR_D (f : A →ₗ[k] A) (g : B →ₗ[k] B) (u : A ⊗[k] A) (z : B) :=
    completedMapRight_bullet2 f g u (hfin z)
  have hMR_tD (f : A →ₗ[k] A) (g : B →ₗ[k] B) (u : A ⊗[k] A) (u' : B) :=
    completedMapRight_bullet2 f g u (hfin u').completedFlip
  have hMab : M (a ⊗ₜ[k] x) (b ⊗ₜ[k] y) = S a b ⊗ₜ[k] (x * y) - P b a ⊗ₜ[k] (y * x) :=
    inducedPreLieMulOfMaps_tmul P S (LinearMap.mul k B) (LinearMap.mul k B) a b x y
  have hMba : M (b ⊗ₜ[k] y) (a ⊗ₜ[k] x) = S b a ⊗ₜ[k] (y * x) - P a b ⊗ₜ[k] (x * y) :=
    inducedPreLieMulOfMaps_tmul P S (LinearMap.mul k B) (LinearMap.mul k B) b a y x
  have hL_ax : M (a ⊗ₜ[k] x) = TensorProduct.map (S a) (LinearMap.mulLeft k x) -
      TensorProduct.map (P.flip a) (LinearMap.mulRight k x) := TensorProduct.ext' fun _ _ ↦ rfl
  have hL_by : M (b ⊗ₜ[k] y) = TensorProduct.map (S b) (LinearMap.mulLeft k y) -
      TensorProduct.map (P.flip b) (LinearMap.mulRight k y) := TensorProduct.ext' fun _ _ ↦ rfl
  have hR_ax : M.flip (a ⊗ₜ[k] x) = TensorProduct.map (S.flip a) (LinearMap.mulRight k x) -
      TensorProduct.map (P a) (LinearMap.mulLeft k x) := TensorProduct.ext' fun _ _ ↦ rfl
  have hR_by : M.flip (b ⊗ₜ[k] y) = TensorProduct.map (S.flip b) (LinearMap.mulRight k y) -
      TensorProduct.map (P b) (LinearMap.mulLeft k y) := TensorProduct.ext' fun _ _ ↦ rfl
  have hRmL_by : M.flip (b ⊗ₜ[k] y) - M (b ⊗ₜ[k] y) =
      TensorProduct.map (S.flip b + P.flip b) (LinearMap.mulRight k y) -
        TensorProduct.map (P b + S b) (LinearMap.mulLeft k y) := by
    rw [hR_by, hL_by, TensorProduct.map_add_left, TensorProduct.map_add_left]; abel
  have hLmR_ax : M (a ⊗ₜ[k] x) - M.flip (a ⊗ₜ[k] x) =
      TensorProduct.map (S a + P a) (LinearMap.mulLeft k x) -
        TensorProduct.map (P.flip a + S.flip a) (LinearMap.mulRight k x) := by
    rw [hL_ax, hR_ax, TensorProduct.map_add_left, TensorProduct.map_add_left]; abel
  rw [hMab, hMba, hRmL_by, hLmR_ax, hL_ax, hL_by]
  conv_lhs =>
    simp only [δ, map_sub, inducedCompletedCoproduct_tmul, LinearMap.sub_apply]
  dsimp only [Δ, τB]
  conv_lhs =>
    simp only [completedMapRight_sub_fn (𝒞 := 𝒢) _ _ (hf_ax1.sub hf_ax2),
      completedMapRight_sub_fn (𝒞 := 𝒢) _ _ (hf_by1.sub hf_by2),
      completedMapLeft_sub_fn (𝒞 := 𝒢) _ _ (hf_by1.sub hf_by2),
      completedMapLeft_sub_fn (𝒞 := 𝒢) _ _ (hf_ax1.sub hf_ax2),
      completedMapRight_sub_tensor (𝒞 := 𝒢) _ hf_ax1 hf_ax2,
      completedMapRight_sub_tensor (𝒞 := 𝒢) _ hf_by1 hf_by2,
      completedMapLeft_sub_tensor (𝒞 := 𝒢) _ hf_by1 hf_by2,
      completedMapLeft_sub_tensor (𝒞 := 𝒢) _ hf_ax1 hf_ax2,
      hML_D, hML_tD, hMR_D, hMR_tD,
      completedMapLeft_mulLeft_dualCompletedCoproduct,
      completedMapRight_mulLeft_dualCompletedCoproduct,
      completedMapRight_mulRight_dualCompletedCoproduct,
      completedMapLeft_mulRight_dualCompletedCoproduct,
      completedMapLeft_mulLeft_flip_dualCompletedCoproduct,
      completedMapLeft_mulRight_flip_dualCompletedCoproduct,
      completedMapRight_mulLeft_flip_dualCompletedCoproduct,
      completedMapRight_mulRight_flip_dualCompletedCoproduct,
      quadHelperG_comm hB y x, quadHelperK_comm hB y x]
  ((refine (collect24 (bullet2 A ℬ)).trans (sum6_eq (congrArg (bullet2 A ℬ · _) ?_)
    (congrArg (bullet2 A ℬ · _) ?_) (congrArg (bullet2 A ℬ · _) ?_)
    (congrArg (bullet2 A ℬ · _) ?_) (congrArg (bullet2 A ℬ · _) ?_)
    (congrArg (bullet2 A ℬ · _) ?_))) <;>
    simp only [lfdRes1, lfdRes2, lfdRes5, lfdRes6, flip_add_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_add,
      LinearMap.lTensor_add, map_add, map_sub, two_nsmul]) <;> abel

theorem compat1_induced_of_lfd (h1 : ∀ a b, lfdRes3 P S α β a b = 0)
    (h2 : ∀ a b, lfdRes4 P α β a b = 0) (h3 : ∀ a b, lfdRes7 P S α β a b = 0)
    (h4 : ∀ a b, lfdRes8 P S α β a b = 0) :
    IsCompletedPreLieBialgebraCompat1Maps (tensorGrading A ℬ)
      (inducedPreLieMulOfMaps P S (LinearMap.mul k B) (LinearMap.mul k B))
      (inducedCompletedCoproduct α β (dualCompletedCoproduct ℬ form hB)
        (dualCompletedCoproduct ℬ form hB)) := by
  let Δ := dualCompletedCoproduct ℬ form hB
  let δ := inducedCompletedCoproduct α β Δ Δ
  let M := inducedPreLieMulOfMaps P S (LinearMap.mul k B) (LinearMap.mul k B)
  let τ := (completedFlip k (tensorGrading A ℬ) (tensorGrading A ℬ)).toLinearMap
  have hfin : ∀ w, IsRowColFinite (δ w) := isCompletedCoproduct_inducedCompletedCoproduct α β
    (isCompletedCoproduct_dualCompletedCoproduct hB)
    (isCompletedCoproduct_dualCompletedCoproduct hB)
  have hft (w : A ⊗[k] B) : IsRowColFinite (τ (δ w)) := (hfin w).completedFlip
  have hd (w : A ⊗[k] B) : IsRowColFinite ((δ - τ ∘ₗ δ) w) := (hfin w).sub (hft w)
  intro u v
  change (δ - τ ∘ₗ δ) (M u v) -
      completedMapLeft 𝒢 𝒢 𝒢 (M u) ((δ - τ ∘ₗ δ) v) -
      completedMapRight 𝒢 𝒢 𝒢 (M u) ((δ - τ ∘ₗ δ) v) -
      completedMapRight 𝒢 𝒢 𝒢 (M.flip v) (δ u) +
      completedMapLeft 𝒢 𝒢 𝒢 (M.flip v) (τ (δ u)) = 0
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y =>
      rw [compat1_induced_tmul P S α β hB a b x y, h1 a b, h2 a b, h3 a b, h4 a b]; simp
    | add v₁ v₂ ih₁ ih₂ =>
      have hm1 : (δ - τ ∘ₗ δ) (M (a ⊗ₜ[k] x) (v₁ + v₂)) =
          (δ - τ ∘ₗ δ) (M (a ⊗ₜ[k] x) v₁) + (δ - τ ∘ₗ δ) (M (a ⊗ₜ[k] x) v₂) := by
        rw [map_add, map_add]
      have hm2 : completedMapLeft 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) ((δ - τ ∘ₗ δ) (v₁ + v₂)) =
          completedMapLeft 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) ((δ - τ ∘ₗ δ) v₁) +
            completedMapLeft 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) ((δ - τ ∘ₗ δ) v₂) := by
        rw [map_add]; exact completedMapLeft_add_of_rowColFinite 𝒢 𝒢 𝒢 _ (hd v₁) (hd v₂)
      have hm3 : completedMapRight 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) ((δ - τ ∘ₗ δ) (v₁ + v₂)) =
          completedMapRight 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) ((δ - τ ∘ₗ δ) v₁) +
            completedMapRight 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) ((δ - τ ∘ₗ δ) v₂) := by
        rw [map_add]; exact completedMapRight_add_of_rowColFinite 𝒢 𝒢 𝒢 _ (hd v₁) (hd v₂)
      have hm4 : completedMapRight 𝒢 𝒢 𝒢 (M.flip (v₁ + v₂)) (δ (a ⊗ₜ[k] x)) =
          completedMapRight 𝒢 𝒢 𝒢 (M.flip v₁) (δ (a ⊗ₜ[k] x)) +
            completedMapRight 𝒢 𝒢 𝒢 (M.flip v₂) (δ (a ⊗ₜ[k] x)) := by
        rw [map_add]; exact completedMapRight_add_fn (𝒞 := 𝒢) _ _ (hfin (a ⊗ₜ[k] x))
      have hm5 : completedMapLeft 𝒢 𝒢 𝒢 (M.flip (v₁ + v₂)) (τ (δ (a ⊗ₜ[k] x))) =
          completedMapLeft 𝒢 𝒢 𝒢 (M.flip v₁) (τ (δ (a ⊗ₜ[k] x))) +
            completedMapLeft 𝒢 𝒢 𝒢 (M.flip v₂) (τ (δ (a ⊗ₜ[k] x))) := by
        rw [map_add]; exact completedMapLeft_add_fn (𝒞 := 𝒢) _ _ (hft (a ⊗ₜ[k] x))
      exact (congrArg₂ (· + ·)
        (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) hm1 hm2) hm3) hm4) hm5).trans
        (add_split5 ih₁ ih₂)
  | add u₁ u₂ ih₁ ih₂ =>
    have hm1 : (δ - τ ∘ₗ δ) (M (u₁ + u₂) v) = (δ - τ ∘ₗ δ) (M u₁ v) + (δ - τ ∘ₗ δ) (M u₂ v) := by
      rw [map_add M u₁ u₂, LinearMap.add_apply, map_add]
    have hm2 : completedMapLeft 𝒢 𝒢 𝒢 (M (u₁ + u₂)) ((δ - τ ∘ₗ δ) v) =
        completedMapLeft 𝒢 𝒢 𝒢 (M u₁) ((δ - τ ∘ₗ δ) v) +
          completedMapLeft 𝒢 𝒢 𝒢 (M u₂) ((δ - τ ∘ₗ δ) v) := by
      rw [map_add]; exact completedMapLeft_add_fn (𝒞 := 𝒢) _ _ (hd v)
    have hm3 : completedMapRight 𝒢 𝒢 𝒢 (M (u₁ + u₂)) ((δ - τ ∘ₗ δ) v) =
        completedMapRight 𝒢 𝒢 𝒢 (M u₁) ((δ - τ ∘ₗ δ) v) +
          completedMapRight 𝒢 𝒢 𝒢 (M u₂) ((δ - τ ∘ₗ δ) v) := by
      rw [map_add]; exact completedMapRight_add_fn (𝒞 := 𝒢) _ _ (hd v)
    have hm4 : completedMapRight 𝒢 𝒢 𝒢 (M.flip v) (δ (u₁ + u₂)) =
        completedMapRight 𝒢 𝒢 𝒢 (M.flip v) (δ u₁) +
          completedMapRight 𝒢 𝒢 𝒢 (M.flip v) (δ u₂) := by
      rw [map_add]; exact completedMapRight_add_of_rowColFinite 𝒢 𝒢 𝒢 _ (hfin u₁) (hfin u₂)
    have hm5 : completedMapLeft 𝒢 𝒢 𝒢 (M.flip v) (τ (δ (u₁ + u₂))) =
        completedMapLeft 𝒢 𝒢 𝒢 (M.flip v) (τ (δ u₁)) +
          completedMapLeft 𝒢 𝒢 𝒢 (M.flip v) (τ (δ u₂)) := by
      rw [map_add, map_add]
      exact completedMapLeft_add_of_rowColFinite 𝒢 𝒢 𝒢 _ (hft u₁) (hft u₂)
    exact (congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) hm1 hm2) hm3) hm4) hm5).trans
      (add_split5 ih₁ ih₂)

theorem compat2_induced_of_lfd (h1 : ∀ a b, lfdRes1 P S α β a b = 0)
    (h2 : ∀ a b, lfdRes2 P S α a b = 0) (h5 : ∀ a b, lfdRes5 P S α β a b = 0)
    (h6 : ∀ a b, lfdRes6 P S α β a b = 0) :
    IsCompletedPreLieBialgebraCompat2Maps (tensorGrading A ℬ)
      (inducedPreLieMulOfMaps P S (LinearMap.mul k B) (LinearMap.mul k B))
      (inducedCompletedCoproduct α β (dualCompletedCoproduct ℬ form hB)
        (dualCompletedCoproduct ℬ form hB)) := by
  let Δ := dualCompletedCoproduct ℬ form hB
  let δ := inducedCompletedCoproduct α β Δ Δ
  let M := inducedPreLieMulOfMaps P S (LinearMap.mul k B) (LinearMap.mul k B)
  have hfin : ∀ w, IsRowColFinite (δ w) := isCompletedCoproduct_inducedCompletedCoproduct α β
    (isCompletedCoproduct_dualCompletedCoproduct hB)
    (isCompletedCoproduct_dualCompletedCoproduct hB)
  intro u v
  change δ (M u v - M v u) -
      completedMapRight 𝒢 𝒢 𝒢 (M.flip v - M v) (δ u) -
      completedMapRight 𝒢 𝒢 𝒢 (M u - M.flip u) (δ v) -
      completedMapLeft 𝒢 𝒢 𝒢 (M u) (δ v) +
      completedMapLeft 𝒢 𝒢 𝒢 (M v) (δ u) = 0
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y =>
      rw [compat2_induced_tmul P S α β hB a b x y, h1 a b, h1 b a, h2 a b, h5 a b, h6 a b, h6 b a]
      simp
    | add v₁ v₂ ih₁ ih₂ =>
      have hm1 : δ (M (a ⊗ₜ[k] x) (v₁ + v₂) - M (v₁ + v₂) (a ⊗ₜ[k] x)) =
          δ (M (a ⊗ₜ[k] x) v₁ - M v₁ (a ⊗ₜ[k] x)) +
            δ (M (a ⊗ₜ[k] x) v₂ - M v₂ (a ⊗ₜ[k] x)) := by
        rw [map_add (M (a ⊗ₜ[k] x)) v₁ v₂, map_add M v₁ v₂, LinearMap.add_apply, ← map_add δ]
        congr 1; abel
      have hm2 : completedMapRight 𝒢 𝒢 𝒢 (M.flip (v₁ + v₂) - M (v₁ + v₂)) (δ (a ⊗ₜ[k] x)) =
          completedMapRight 𝒢 𝒢 𝒢 (M.flip v₁ - M v₁) (δ (a ⊗ₜ[k] x)) +
            completedMapRight 𝒢 𝒢 𝒢 (M.flip v₂ - M v₂) (δ (a ⊗ₜ[k] x)) := by
        have h := completedMapRight_add_fn (𝒞 := 𝒢) (M.flip v₁ - M v₁) (M.flip v₂ - M v₂)
          (hfin (a ⊗ₜ[k] x))
        rw [show M.flip (v₁ + v₂) - M (v₁ + v₂) = (M.flip v₁ - M v₁) + (M.flip v₂ - M v₂) by
          rw [map_add, map_add]; abel]; exact h
      have hm3 : completedMapRight 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x) - M.flip (a ⊗ₜ[k] x)) (δ (v₁ + v₂)) =
          completedMapRight 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x) - M.flip (a ⊗ₜ[k] x)) (δ v₁) +
            completedMapRight 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x) - M.flip (a ⊗ₜ[k] x)) (δ v₂) := by
        rw [map_add]; exact completedMapRight_add_of_rowColFinite 𝒢 𝒢 𝒢 _ (hfin v₁) (hfin v₂)
      have hm4 : completedMapLeft 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) (δ (v₁ + v₂)) =
          completedMapLeft 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) (δ v₁) +
            completedMapLeft 𝒢 𝒢 𝒢 (M (a ⊗ₜ[k] x)) (δ v₂) := by
        rw [map_add]; exact completedMapLeft_add_of_rowColFinite 𝒢 𝒢 𝒢 _ (hfin v₁) (hfin v₂)
      have hm5 : completedMapLeft 𝒢 𝒢 𝒢 (M (v₁ + v₂)) (δ (a ⊗ₜ[k] x)) =
          completedMapLeft 𝒢 𝒢 𝒢 (M v₁) (δ (a ⊗ₜ[k] x)) +
            completedMapLeft 𝒢 𝒢 𝒢 (M v₂) (δ (a ⊗ₜ[k] x)) := by
        rw [map_add]; exact completedMapLeft_add_fn (𝒞 := 𝒢) _ _ (hfin (a ⊗ₜ[k] x))
      exact (congrArg₂ (· + ·)
        (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) hm1 hm2) hm3) hm4) hm5).trans
        (add_split5 ih₁ ih₂)
  | add u₁ u₂ ih₁ ih₂ =>
    have hm1 : δ (M (u₁ + u₂) v - M v (u₁ + u₂)) =
        δ (M u₁ v - M v u₁) + δ (M u₂ v - M v u₂) := by
      rw [map_add M u₁ u₂, LinearMap.add_apply, map_add (M v) u₁ u₂, ← map_add δ]; congr 1; abel
    have hm2 : completedMapRight 𝒢 𝒢 𝒢 (M.flip v - M v) (δ (u₁ + u₂)) =
        completedMapRight 𝒢 𝒢 𝒢 (M.flip v - M v) (δ u₁) +
          completedMapRight 𝒢 𝒢 𝒢 (M.flip v - M v) (δ u₂) := by
      rw [map_add]; exact completedMapRight_add_of_rowColFinite 𝒢 𝒢 𝒢 _ (hfin u₁) (hfin u₂)
    have hm3 : completedMapRight 𝒢 𝒢 𝒢 (M (u₁ + u₂) - M.flip (u₁ + u₂)) (δ v) =
        completedMapRight 𝒢 𝒢 𝒢 (M u₁ - M.flip u₁) (δ v) +
          completedMapRight 𝒢 𝒢 𝒢 (M u₂ - M.flip u₂) (δ v) := by
      have h := completedMapRight_add_fn (𝒞 := 𝒢) (M u₁ - M.flip u₁) (M u₂ - M.flip u₂) (hfin v)
      rw [show M (u₁ + u₂) - M.flip (u₁ + u₂) = (M u₁ - M.flip u₁) + (M u₂ - M.flip u₂) by
        rw [map_add, map_add]; abel]; exact h
    have hm4 : completedMapLeft 𝒢 𝒢 𝒢 (M (u₁ + u₂)) (δ v) =
        completedMapLeft 𝒢 𝒢 𝒢 (M u₁) (δ v) + completedMapLeft 𝒢 𝒢 𝒢 (M u₂) (δ v) := by
      rw [map_add]; exact completedMapLeft_add_fn (𝒞 := 𝒢) _ _ (hfin v)
    have hm5 : completedMapLeft 𝒢 𝒢 𝒢 (M v) (δ (u₁ + u₂)) =
        completedMapLeft 𝒢 𝒢 𝒢 (M v) (δ u₁) + completedMapLeft 𝒢 𝒢 𝒢 (M v) (δ u₂) := by
      rw [map_add]; exact completedMapLeft_add_of_rowColFinite 𝒢 𝒢 𝒢 _ (hfin u₁) (hfin u₂)
    exact (congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) hm1 hm2) hm3) hm4) hm5).trans
      (add_split5 ih₁ ih₂)
end GradedExpansion
end Residuals
end CompatibilityExpansion

end Papers.arxiv_2507_00492
