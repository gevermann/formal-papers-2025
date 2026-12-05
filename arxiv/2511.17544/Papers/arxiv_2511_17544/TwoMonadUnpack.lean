module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi, "The Strict
   2-Category Structure of Distorted Monoidal Categories", arXiv:2511.17544,
   https://arxiv.org/abs/2511.17544. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17544.TwoMonadSlices

/-!
# Unpacking `T_σ`-Pseudo-Algebras into Distorted Monoidal Categories

This module constructs the backward object map `pseudoAlgebraToDistMonObj` for Proposition 6.1
(`T1.tex`, Section 6.1) of Joaquim Reizi Higuchi, *The Strict 2-Category Structure of Distorted
Monoidal Categories* (`arXiv:2511.17544`), over standard Lean axioms, together with the
comparison isomorphism `psiIso` and its structural naturality equations needed to build the
roundtrip action comparison in `Papers.arxiv_2511_17544.TwoMonadPresentation`.

Given any pseudo-algebra `A : tsigmaTwoMonad.{u}.PseudoAlgebra`, we transport the free monoidal
and distorted structure along `ψ_W : liftObjA A W ≅ A.act.obj W` constructed inductively from
`A.unit` and `A.mul` (using the triangle and pentagon slices in
`Papers.arxiv_2511_17544.TwoMonadSlices`) to obtain a distorted monoidal category
`pseudoAlgebraToDistMonObj A : DistMon.{u, u}`.

## Main declarations

* `Papers.arxiv_2511_17544.pseudoAlgebraMonoidal`,
  `Papers.arxiv_2511_17544.pseudoAlgebraDistorted`,
  `Papers.arxiv_2511_17544.pseudoAlgebraToDistMonObj`: unpacks any `T_σ`-pseudo-algebra `A`
  into a distorted monoidal category `DistMon.{u, u}`.
* `Papers.arxiv_2511_17544.psiIso`: inductively defined comparison isomorphism
  `liftObjA A W ≅ (actFunctor A).obj W` together with structural naturality equations
  (`assoc_psi_hom`, `leftUnitor_psi_hom`, `rightUnitor_psi_hom`, `distortion_psi_hom`,
  `unitDist_psi_hom`).

## Source correspondence

`T1.tex`, Section 6.1 (`\label{sec:2monad-presentation}`,
`T1.tex:1077-1092`), Proposition 6.1: unpacking a
`T_σ`-pseudo-algebra into a distorted monoidal category.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal DistortedMonoidalCategory

universe u

section UnpackDistMon

/-- Binary tensor product on `A.carrier` unpacked from a `T_σ`-pseudo-algebra `A`. -/
noncomputable abbrev tensorObjA (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X Y : A.carrier) :
    A.carrier :=
  (actFunctor A).obj (FreeDistorted.of X ⊗ FreeDistorted.of Y)

/-- Tensor unit on `A.carrier` unpacked from a `T_σ`-pseudo-algebra `A`. -/
noncomputable abbrev tensorUnitA (A : tsigmaTwoMonad.{u}.PseudoAlgebra) : A.carrier :=
  (actFunctor A).obj (𝟙_ (FreeDistorted A.carrier))

/-- Image of a morphism `f : X ⟶ Y` in `A.carrier` under the free generator embedding. -/
abbrev ofHomA (A : tsigmaTwoMonad.{u}.PseudoAlgebra) {X Y : A.carrier}
    (f : X ⟶ Y) : FreeDistorted.of X ⟶ FreeDistorted.of Y :=
  FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom f)

private noncomputable def ofHomIsoA (A : tsigmaTwoMonad.{u}.PseudoAlgebra) {X Y : A.carrier}
    (e : X ≅ Y) : FreeDistorted.of X ≅ FreeDistorted.of Y where
  hom := ofHomA A e.hom
  inv := ofHomA A e.inv
  hom_inv_id := by
    rw [← FreeDistorted.homMk_ofHom_comp, e.hom_inv_id, FreeDistorted.homMk_ofHom_id]
  inv_hom_id := by
    rw [← FreeDistorted.homMk_ofHom_comp, e.inv_hom_id, FreeDistorted.homMk_ofHom_id]

/-- Tensor product of morphisms in `A.carrier` induced by `A.act`. -/
noncomputable def tensorHomA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X₁ Y₁ X₂ Y₂ : A.carrier} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObjA A X₁ X₂ ⟶ tensorObjA A Y₁ Y₂ :=
  (actFunctor A).map (ofHomA A f ⊗ₘ ofHomA A g)

/-- Definitional expansion of `tensorHomA`. -/
theorem tensorHomA_def (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X₁ Y₁ X₂ Y₂ : A.carrier} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHomA A f g = (actFunctor A).map (ofHomA A f ⊗ₘ ofHomA A g) := by
  rfl

/-- Left whiskering in `A.carrier` induced by `A.act`. -/
noncomputable def whiskerLeftA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X : A.carrier) {Y₁ Y₂ : A.carrier} (g : Y₁ ⟶ Y₂) :
    tensorObjA A X Y₁ ⟶ tensorObjA A X Y₂ :=
  (actFunctor A).map (FreeDistorted.of X ◁ ofHomA A g)

/-- Right whiskering in `A.carrier` induced by `A.act`. -/
noncomputable def whiskerRightA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X₁ X₂ : A.carrier} (f : X₁ ⟶ X₂) (Y : A.carrier) :
    tensorObjA A X₁ Y ⟶ tensorObjA A X₂ Y :=
  (actFunctor A).map (ofHomA A f ▷ FreeDistorted.of Y)

private noncomputable def tensorIsoA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X₁ Y₁ X₂ Y₂ : A.carrier} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    tensorObjA A X₁ X₂ ≅ tensorObjA A Y₁ Y₂ :=
  (actFunctor A).mapIso (ofHomIsoA A e₁ ⊗ᵢ ofHomIsoA A e₂)

/-- Functoriality of `tensorHomA` with respect to morphism composition. -/
theorem tensorHomA_comp (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : A.carrier}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorHomA A f₁ f₂ ≫ tensorHomA A g₁ g₂ = tensorHomA A (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  dsimp only [tensorHomA]
  rw [← (actFunctor A).map_comp, MonoidalCategory.tensorHom_comp_tensorHom,
    ← FreeDistorted.homMk_ofHom_comp, ← FreeDistorted.homMk_ofHom_comp]

private lemma tensorHomA_id_id (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X Y : A.carrier) :
    tensorHomA A (𝟙 X) (𝟙 Y) = 𝟙 (tensorObjA A X Y) := by
  dsimp only [tensorHomA, ofHomA]
  rw [FreeDistorted.homMk_ofHom_id, FreeDistorted.homMk_ofHom_id,
    MonoidalCategory.id_tensorHom_id, (actFunctor A).map_id]

/-- Expresses `whiskerLeftA` in terms of `tensorHomA`. -/
theorem whiskerLeftA_eq (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X : A.carrier) {Y₁ Y₂ : A.carrier} (g : Y₁ ⟶ Y₂) :
    whiskerLeftA A X g = tensorHomA A (𝟙 X) g := by
  dsimp only [whiskerLeftA, tensorHomA, ofHomA]
  rw [FreeDistorted.homMk_ofHom_id, MonoidalCategory.id_tensorHom]

/-- Expresses `whiskerRightA` in terms of `tensorHomA`. -/
theorem whiskerRightA_eq (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X₁ X₂ : A.carrier} (f : X₁ ⟶ X₂) (Y : A.carrier) :
    whiskerRightA A f Y = tensorHomA A f (𝟙 Y) := by
  dsimp only [whiskerRightA, tensorHomA, ofHomA]
  rw [FreeDistorted.homMk_ofHom_id, MonoidalCategory.tensorHom_id]

/-- Component at `X` of the pseudo-algebra unit isomorphism `ηIso A`. -/
@[expose]
noncomputable def ηApp (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    X ⟶ (actFunctor A).obj (FreeDistorted.of X) :=
  (ηIso A).hom.app X

private noncomputable def ηInv (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    (actFunctor A).obj (FreeDistorted.of X) ⟶ X :=
  (ηIso A).inv.app X

/-- Binary component of the pseudo-algebra multiplication isomorphism `μIso A`. -/
@[expose]
noncomputable def μApp2 (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U V : FreeDistorted A.carrier) :
    tensorObjA A ((actFunctor A).obj U) ((actFunctor A).obj V) ⟶ (actFunctor A).obj (U ⊗ V) :=
  (μIso A).hom.app (FreeDistorted.of U ⊗ FreeDistorted.of V)

private noncomputable def μApp3L (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U₁ U₂ U₃ : FreeDistorted A.carrier) :
    (actFunctor A).obj ((FreeDistorted.of ((actFunctor A).obj U₁) ⊗
        FreeDistorted.of ((actFunctor A).obj U₂)) ⊗ FreeDistorted.of ((actFunctor A).obj U₃)) ⟶
      (actFunctor A).obj ((U₁ ⊗ U₂) ⊗ U₃) :=
  (μIso A).hom.app ((FreeDistorted.of U₁ ⊗ FreeDistorted.of U₂) ⊗ FreeDistorted.of U₃)

private noncomputable def μApp3R (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U₁ U₂ U₃ : FreeDistorted A.carrier) :
    (actFunctor A).obj (FreeDistorted.of ((actFunctor A).obj U₁) ⊗
        (FreeDistorted.of ((actFunctor A).obj U₂) ⊗ FreeDistorted.of ((actFunctor A).obj U₃))) ⟶
      (actFunctor A).obj (U₁ ⊗ (U₂ ⊗ U₃)) :=
  (μIso A).hom.app (FreeDistorted.of U₁ ⊗ (FreeDistorted.of U₂ ⊗ FreeDistorted.of U₃))

/-- Recursive evaluation of a formal monoidal word `W : FreeDistorted A.carrier` using
`tensorUnitA A` and `tensorObjA A`. -/
@[expose]
noncomputable def liftObjA (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    FreeDistorted A.carrier → A.carrier :=
  fun W ↦ FreeDistorted.monoidalRecOn (motive := fun _ ↦ A.carrier)
    W id (tensorUnitA A) (fun _ _ x y ↦ tensorObjA A x y)

/-- `liftObjA` on a generator object is the identity. -/
@[simp]
theorem liftObjA_of (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    liftObjA A (FreeDistorted.of X) = X := rfl

/-- `liftObjA` on the monoidal unit is `tensorUnitA A`. -/
@[simp]
theorem liftObjA_tensorUnit (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    liftObjA A (𝟙_ (FreeDistorted A.carrier)) = tensorUnitA A := rfl

/-- `liftObjA` on a tensor product is `tensorObjA A`. -/
@[simp]
theorem liftObjA_tensor (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U V : FreeDistorted A.carrier) :
    liftObjA A (U ⊗ V) = tensorObjA A (liftObjA A U) (liftObjA A V) := rfl

/-- Inductively constructed comparison isomorphism `liftObjA A W ≅ (actFunctor A).obj W`. -/
noncomputable def psiIso (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (W : FreeDistorted A.carrier) : liftObjA A W ≅ (actFunctor A).obj W :=
  FreeDistorted.monoidalRecOn (motive := fun W ↦ liftObjA A W ≅ (actFunctor A).obj W) W
    (fun X ↦ (ηIso A).app X)
    (Iso.refl (tensorUnitA A))
    (fun U V eU eV ↦ tensorIsoA A eU eV ≪≫ (μIso A).app (FreeDistorted.of U ⊗ FreeDistorted.of V))

/-- Value of `psiIso` on a generator object. -/
@[simp]
theorem psiIso_of (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    psiIso A (FreeDistorted.of X) = (ηIso A).app X := by rfl

/-- Value of `psiIso` on the monoidal unit. -/
@[simp]
theorem psiIso_tensorUnit (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    psiIso A (𝟙_ (FreeDistorted A.carrier)) = Iso.refl (tensorUnitA A) := by rfl

/-- Value of `(psiIso A (U ⊗ V)).hom` as a composite of `tensorHomA` and `μApp2`. -/
theorem psiIso_tensor_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U V : FreeDistorted A.carrier) :
    (psiIso A (U ⊗ V)).hom =
      tensorHomA A (psiIso A U).hom (psiIso A V).hom ≫ μApp2 A U V := by rfl

private noncomputable abbrev psiTensorL (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U₁ U₂ U₃ : FreeDistorted A.carrier) :
    tensorObjA A (tensorObjA A (liftObjA A U₁) (liftObjA A U₂)) (liftObjA A U₃) ≅
      (actFunctor A).obj ((U₁ ⊗ U₂) ⊗ U₃) :=
  psiIso A ((U₁ ⊗ U₂) ⊗ U₃)

private noncomputable abbrev psiTensorR (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U₁ U₂ U₃ : FreeDistorted A.carrier) :
    tensorObjA A (liftObjA A U₁) (tensorObjA A (liftObjA A U₂) (liftObjA A U₃)) ≅
      (actFunctor A).obj (U₁ ⊗ (U₂ ⊗ U₃)) :=
  psiIso A (U₁ ⊗ (U₂ ⊗ U₃))

private noncomputable def psiAssocL (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (L₁ L₂ L₃ : A.carrier) :
    tensorObjA A (tensorObjA A L₁ L₂) L₃ ≅
      (actFunctor A).obj ((FreeDistorted.of L₁ ⊗ FreeDistorted.of L₂) ⊗ FreeDistorted.of L₃) :=
  psiIso A ((FreeDistorted.of L₁ ⊗ FreeDistorted.of L₂) ⊗ FreeDistorted.of L₃)

private noncomputable def psiAssocR (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (L₁ L₂ L₃ : A.carrier) :
    tensorObjA A L₁ (tensorObjA A L₂ L₃) ≅
      (actFunctor A).obj (FreeDistorted.of L₁ ⊗ (FreeDistorted.of L₂ ⊗ FreeDistorted.of L₃)) :=
  psiIso A (FreeDistorted.of L₁ ⊗ (FreeDistorted.of L₂ ⊗ FreeDistorted.of L₃))

private lemma psiIso_of_tensor_of_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X Y : A.carrier) :
    (psiIso A (FreeDistorted.of X ⊗ FreeDistorted.of Y)).hom = 𝟙 (tensorObjA A X Y) :=
  unit_right_of_tensor_of A X Y

/-- Naturality of `μApp2` with respect to tensor products of morphisms in `FreeDistorted`. -/
theorem mul_nat_tensor (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {U₁ U₂ V₁ V₂ : FreeDistorted A.carrier} (φ : U₁ ⟶ U₂) (ψ : V₁ ⟶ V₂) :
    tensorHomA A ((actFunctor A).map φ) ((actFunctor A).map ψ) ≫ μApp2 A U₂ V₂ =
      μApp2 A U₁ V₁ ≫ (actFunctor A).map (φ ⊗ₘ ψ) := by
  have hnat := (μIso A).hom.naturality
    (FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom φ) ⊗ₘ
      FreeDistorted.homMk (FreeDistorted.HomRaw.ofHom ψ))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [mapFunctor_map_tensor, mapFunctor_map_ofHom, mapFunctor_map_ofHom,
    muFunctor_map_tensor, muFunctor_map_ofHom, muFunctor_map_ofHom] at hnat
  exact hnat

private lemma psiIso_tensorHom_natural (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {U₁ U₂ V₁ V₂ : FreeDistorted A.carrier}
    (φ : U₁ ⟶ U₂) (ψ : V₁ ⟶ V₂)
    {g₁ : liftObjA A U₁ ⟶ liftObjA A U₂} {g₂ : liftObjA A V₁ ⟶ liftObjA A V₂}
    (hg₁ : g₁ ≫ (psiIso A U₂).hom = (psiIso A U₁).hom ≫ (actFunctor A).map φ)
    (hg₂ : g₂ ≫ (psiIso A V₂).hom = (psiIso A V₁).hom ≫ (actFunctor A).map ψ) :
    tensorHomA A g₁ g₂ ≫ (psiIso A (U₂ ⊗ V₂)).hom =
      (psiIso A (U₁ ⊗ V₁)).hom ≫ (actFunctor A).map (φ ⊗ₘ ψ) := by
  rw [psiIso_tensor_hom, psiIso_tensor_hom, ← Category.assoc, tensorHomA_comp, hg₁, hg₂,
    ← tensorHomA_comp, Category.assoc, mul_nat_tensor, ← Category.assoc]
  rfl

private lemma psiIso_whiskerLeft_natural (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) {V₁ V₂ : FreeDistorted A.carrier}
    (ψ : V₁ ⟶ V₂) {g : liftObjA A V₁ ⟶ liftObjA A V₂}
    (hg : g ≫ (psiIso A V₂).hom = (psiIso A V₁).hom ≫ (actFunctor A).map ψ) :
    tensorHomA A (𝟙 (liftObjA A U)) g ≫ (psiIso A (U ⊗ V₂)).hom =
      (psiIso A (U ⊗ V₁)).hom ≫ (actFunctor A).map (U ◁ ψ) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact psiIso_tensorHom_natural A (𝟙 U) ψ (by simp) hg

private lemma psiIso_whiskerRight_natural (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {U₁ U₂ : FreeDistorted A.carrier} (φ : U₁ ⟶ U₂) (V : FreeDistorted A.carrier)
    {g : liftObjA A U₁ ⟶ liftObjA A U₂}
    (hg : g ≫ (psiIso A U₂).hom = (psiIso A U₁).hom ≫ (actFunctor A).map φ) :
    tensorHomA A g (𝟙 (liftObjA A V)) ≫ (psiIso A (U₂ ⊗ V)).hom =
      (psiIso A (U₁ ⊗ V)).hom ≫ (actFunctor A).map (φ ▷ V) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact psiIso_tensorHom_natural A φ (𝟙 V) hg (by simp)

private lemma psiIso_ofHom_natural (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X Y : A.carrier} (f : X ⟶ Y) :
    f ≫ (psiIso A (FreeDistorted.of Y)).hom =
      (psiIso A (FreeDistorted.of X)).hom ≫ (actFunctor A).map (ofHomA A f) :=
  (ηIso A).hom.naturality f

/-- Associator on `A.carrier` transported from `FreeDistorted A.carrier` along `psiIso A`. -/
noncomputable def associatorA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X Y Z : A.carrier) :
    tensorObjA A (tensorObjA A X Y) Z ≅ tensorObjA A X (tensorObjA A Y Z) :=
  psiAssocL A X Y Z ≪≫
    (actFunctor A).mapIso
      (α_ (FreeDistorted.of X) (FreeDistorted.of Y) (FreeDistorted.of Z)) ≪≫
    (psiAssocR A X Y Z).symm

private noncomputable def psiOf (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    X ≅ (actFunctor A).obj (FreeDistorted.of X) :=
  psiIso A (FreeDistorted.of X)

private noncomputable def psiUnitL (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    tensorObjA A (tensorUnitA A) X ≅
      (actFunctor A).obj (𝟙_ (FreeDistorted A.carrier) ⊗ FreeDistorted.of X) :=
  psiIso A (𝟙_ (FreeDistorted A.carrier) ⊗ FreeDistorted.of X)

private noncomputable def psiUnitR (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    tensorObjA A X (tensorUnitA A) ≅
      (actFunctor A).obj (FreeDistorted.of X ⊗ 𝟙_ (FreeDistorted A.carrier)) :=
  psiIso A (FreeDistorted.of X ⊗ 𝟙_ (FreeDistorted A.carrier))

/-- Left unitor on `A.carrier` transported from `FreeDistorted A.carrier` along `psiIso A`. -/
noncomputable def leftUnitorA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X : A.carrier) : tensorObjA A (tensorUnitA A) X ≅ X :=
  psiUnitL A X ≪≫ (actFunctor A).mapIso (λ_ (FreeDistorted.of X)) ≪≫ (psiOf A X).symm

/-- Right unitor on `A.carrier` transported from `FreeDistorted A.carrier` along `psiIso A`. -/
noncomputable def rightUnitorA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X : A.carrier) : tensorObjA A X (tensorUnitA A) ≅ X :=
  psiUnitR A X ≪≫ (actFunctor A).mapIso (ρ_ (FreeDistorted.of X)) ≪≫ (psiOf A X).symm

/-- Unit-distortion endomorphism on `A.carrier` transported along `ηIso A`. -/
noncomputable def unitDistortionAppA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X : A.carrier) : X ⟶ X :=
  ηApp A X ≫
    (actFunctor A).map ((unitDistortion (FreeDistorted A.carrier)).app (FreeDistorted.of X)) ≫
    ηInv A X

/-- Distortion morphism on `A.carrier` induced by `A.act`. -/
noncomputable def distortionA (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X Y : A.carrier) : tensorObjA A X Y ⟶ tensorObjA A Y X :=
  (actFunctor A).map (distortion (FreeDistorted.of X) (FreeDistorted.of Y))

private lemma psiAssocL_hom_eq (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (L₁ L₂ L₃ : A.carrier) :
    (psiAssocL A L₁ L₂ L₃).hom =
      tensorHomA A (𝟙 (tensorObjA A L₁ L₂)) (ηApp A L₃) ≫
        μApp2 A (FreeDistorted.of L₁ ⊗ FreeDistorted.of L₂) (FreeDistorted.of L₃) := by
  change tensorHomA A (psiIso A (FreeDistorted.of L₁ ⊗ FreeDistorted.of L₂)).hom
      (ηApp A L₃) ≫
      μApp2 A (FreeDistorted.of L₁ ⊗ FreeDistorted.of L₂) (FreeDistorted.of L₃) = _
  rw [psiIso_of_tensor_of_hom]
  rfl

private lemma psiAssocR_hom_eq (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (L₁ L₂ L₃ : A.carrier) :
    (psiAssocR A L₁ L₂ L₃).hom =
      tensorHomA A (ηApp A L₁) (𝟙 (tensorObjA A L₂ L₃)) ≫
        μApp2 A (FreeDistorted.of L₁) (FreeDistorted.of L₂ ⊗ FreeDistorted.of L₃) := by
  change tensorHomA A (ηApp A L₁)
      (psiIso A (FreeDistorted.of L₂ ⊗ FreeDistorted.of L₃)).hom ≫
      μApp2 A (FreeDistorted.of L₁) (FreeDistorted.of L₂ ⊗ FreeDistorted.of L₃) = _
  rw [psiIso_of_tensor_of_hom]
  rfl

private lemma psiTensorL_factor (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U₁ U₂ U₃ : FreeDistorted A.carrier) :
    (psiTensorL A U₁ U₂ U₃).hom =
      (psiAssocL A (liftObjA A U₁) (liftObjA A U₂) (liftObjA A U₃)).hom ≫
        (actFunctor A).map
          ((ofHomA A (psiIso A U₁).hom ⊗ₘ ofHomA A (psiIso A U₂).hom) ⊗ₘ
            ofHomA A (psiIso A U₃).hom) ≫
        μApp3L A U₁ U₂ U₃ := by
  let L₁ := liftObjA A U₁
  let L₂ := liftObjA A U₂
  let L₃ := liftObjA A U₃
  let p₁ := (psiIso A U₁).hom
  let p₂ := (psiIso A U₂).hom
  let p₃ := (psiIso A U₃).hom
  let u₁₂ := tensorHomA A p₁ p₂
  have hmul :
      μApp2 A ((FreeDistorted.of ((actFunctor A).obj U₁) ⊗
          FreeDistorted.of ((actFunctor A).obj U₂))) (FreeDistorted.of ((actFunctor A).obj U₃)) ≫
        μApp3L A U₁ U₂ U₃ =
      tensorHomA A (μApp2 A U₁ U₂) ((μIso A).hom.app (FreeDistorted.of U₃)) ≫
        μApp2 A (U₁ ⊗ U₂) U₃ := by
    exact assoc_mul_tensor A (FreeDistorted.of U₁ ⊗ FreeDistorted.of U₂) (FreeDistorted.of U₃)
  have hpre := congrArg (tensorHomA A u₁₂ (p₃ ≫ ηApp A ((actFunctor A).obj U₃)) ≫ ·) hmul
  erw [← Category.assoc, ← Category.assoc] at hpre
  replace hpre :
      (tensorHomA A u₁₂ (p₃ ≫ ηApp A ((actFunctor A).obj U₃)) ≫
          μApp2 A (FreeDistorted.of ((actFunctor A).obj U₁) ⊗
            FreeDistorted.of ((actFunctor A).obj U₂))
            (FreeDistorted.of ((actFunctor A).obj U₃))) ≫
        μApp3L A U₁ U₂ U₃ =
      (psiTensorL A U₁ U₂ U₃).hom := by
    refine hpre.trans ?_
    erw [tensorHomA_comp, Category.assoc, unit_left_app A U₃, Category.comp_id]
    rfl
  have hnat3 : p₃ ≫ ηApp A ((actFunctor A).obj U₃) =
      ηApp A L₃ ≫ (actFunctor A).map (ofHomA A p₃) :=
    (ηIso A).hom.naturality p₃
  have hsplit :
      tensorHomA A u₁₂ (ηApp A L₃ ≫ (actFunctor A).map (ofHomA A p₃)) =
        tensorHomA A (𝟙 (tensorObjA A L₁ L₂)) (ηApp A L₃) ≫
          tensorHomA A u₁₂ ((actFunctor A).map (ofHomA A p₃)) := by
    rw [tensorHomA_comp, Category.id_comp]
  have hnat_mid :
      tensorHomA A u₁₂ ((actFunctor A).map (ofHomA A p₃)) ≫
          μApp2 A (FreeDistorted.of ((actFunctor A).obj U₁) ⊗
            FreeDistorted.of ((actFunctor A).obj U₂)) (FreeDistorted.of ((actFunctor A).obj U₃)) =
        μApp2 A (FreeDistorted.of L₁ ⊗ FreeDistorted.of L₂) (FreeDistorted.of L₃) ≫
          (actFunctor A).map ((ofHomA A p₁ ⊗ₘ ofHomA A p₂) ⊗ₘ ofHomA A p₃) :=
    mul_nat_tensor A (ofHomA A p₁ ⊗ₘ ofHomA A p₂) (ofHomA A p₃)
  rw [← hpre, hnat3, hsplit]
  simp only [Category.assoc]
  rw [reassoc_of% hnat_mid, ← Category.assoc, psiAssocL_hom_eq]

private lemma psiTensorR_factor (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U₁ U₂ U₃ : FreeDistorted A.carrier) :
    (psiTensorR A U₁ U₂ U₃).hom =
      (psiAssocR A (liftObjA A U₁) (liftObjA A U₂) (liftObjA A U₃)).hom ≫
        (actFunctor A).map
          (ofHomA A (psiIso A U₁).hom ⊗ₘ
            (ofHomA A (psiIso A U₂).hom ⊗ₘ ofHomA A (psiIso A U₃).hom)) ≫
        μApp3R A U₁ U₂ U₃ := by
  let L₁ := liftObjA A U₁
  let L₂ := liftObjA A U₂
  let L₃ := liftObjA A U₃
  let p₁ := (psiIso A U₁).hom
  let p₂ := (psiIso A U₂).hom
  let p₃ := (psiIso A U₃).hom
  let u₂₃ := tensorHomA A p₂ p₃
  have hmul :
      μApp2 A (FreeDistorted.of ((actFunctor A).obj U₁))
          (FreeDistorted.of ((actFunctor A).obj U₂) ⊗ FreeDistorted.of ((actFunctor A).obj U₃)) ≫
        μApp3R A U₁ U₂ U₃ =
      tensorHomA A ((μIso A).hom.app (FreeDistorted.of U₁)) (μApp2 A U₂ U₃) ≫
        μApp2 A U₁ (U₂ ⊗ U₃) := by
    exact assoc_mul_tensor A (FreeDistorted.of U₁) (FreeDistorted.of U₂ ⊗ FreeDistorted.of U₃)
  have hpre := congrArg (tensorHomA A (p₁ ≫ ηApp A ((actFunctor A).obj U₁)) u₂₃ ≫ ·) hmul
  erw [← Category.assoc, ← Category.assoc] at hpre
  replace hpre :
      (tensorHomA A (p₁ ≫ ηApp A ((actFunctor A).obj U₁)) u₂₃ ≫
          μApp2 A (FreeDistorted.of ((actFunctor A).obj U₁))
            (FreeDistorted.of ((actFunctor A).obj U₂) ⊗
              FreeDistorted.of ((actFunctor A).obj U₃))) ≫
        μApp3R A U₁ U₂ U₃ =
      (psiTensorR A U₁ U₂ U₃).hom := by
    refine hpre.trans ?_
    erw [tensorHomA_comp, Category.assoc, unit_left_app A U₁, Category.comp_id]
    rfl
  have hnat1 : p₁ ≫ ηApp A ((actFunctor A).obj U₁) =
      ηApp A L₁ ≫ (actFunctor A).map (ofHomA A p₁) :=
    (ηIso A).hom.naturality p₁
  have hsplit :
      tensorHomA A (ηApp A L₁ ≫ (actFunctor A).map (ofHomA A p₁)) u₂₃ =
        tensorHomA A (ηApp A L₁) (𝟙 (tensorObjA A L₂ L₃)) ≫
          tensorHomA A ((actFunctor A).map (ofHomA A p₁)) u₂₃ := by
    rw [tensorHomA_comp, Category.id_comp]
  have hnat_mid :
      tensorHomA A ((actFunctor A).map (ofHomA A p₁)) u₂₃ ≫
          μApp2 A (FreeDistorted.of ((actFunctor A).obj U₁))
            (FreeDistorted.of ((actFunctor A).obj U₂) ⊗
              FreeDistorted.of ((actFunctor A).obj U₃)) =
        μApp2 A (FreeDistorted.of L₁) (FreeDistorted.of L₂ ⊗ FreeDistorted.of L₃) ≫
          (actFunctor A).map (ofHomA A p₁ ⊗ₘ (ofHomA A p₂ ⊗ₘ ofHomA A p₃)) :=
    mul_nat_tensor A (ofHomA A p₁) (ofHomA A p₂ ⊗ₘ ofHomA A p₃)
  rw [← hpre, hnat1, hsplit]
  simp only [Category.assoc]
  rw [reassoc_of% hnat_mid, ← Category.assoc, psiAssocR_hom_eq]

/-- Compatibility of `associatorA` (forward map) with `psiIso`. -/
theorem assoc_psi_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U₁ U₂ U₃ : FreeDistorted A.carrier) :
    (associatorA A (liftObjA A U₁) (liftObjA A U₂) (liftObjA A U₃)).hom ≫
        (psiIso A (U₁ ⊗ (U₂ ⊗ U₃))).hom =
      (psiIso A ((U₁ ⊗ U₂) ⊗ U₃)).hom ≫ (actFunctor A).map (α_ U₁ U₂ U₃).hom := by
  have hnat_mu :
      (actFunctor A).map
          (α_ (FreeDistorted.of ((actFunctor A).obj U₁))
              (FreeDistorted.of ((actFunctor A).obj U₂))
              (FreeDistorted.of ((actFunctor A).obj U₃))).hom ≫
        μApp3R A U₁ U₂ U₃ =
      μApp3L A U₁ U₂ U₃ ≫ (actFunctor A).map (α_ U₁ U₂ U₃).hom := by
    have hnat := (μIso A).hom.naturality
      (α_ (FreeDistorted.of U₁) (FreeDistorted.of U₂) (FreeDistorted.of U₃)).hom
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    erw [mapFunctor_map_α_hom, muFunctor_map_α_hom] at hnat
    exact hnat
  have hassoc_map := congrArg (actFunctor A).map
    (MonoidalCategory.associator_naturality
      (ofHomA A (psiIso A U₁).hom) (ofHomA A (psiIso A U₂).hom) (ofHomA A (psiIso A U₃).hom))
  rw [(actFunctor A).map_comp, (actFunctor A).map_comp] at hassoc_map
  have hleft := psiTensorL_factor A U₁ U₂ U₃
  have hright := psiTensorR_factor A U₁ U₂ U₃
  change (associatorA A (liftObjA A U₁) (liftObjA A U₂) (liftObjA A U₃)).hom ≫
      (psiTensorR A U₁ U₂ U₃).hom =
    (psiTensorL A U₁ U₂ U₃).hom ≫ (actFunctor A).map (α_ U₁ U₂ U₃).hom
  rw [hright, hleft]
  dsimp only [associatorA, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc _ ((actFunctor A).map (ofHomA A (psiIso A U₁).hom ⊗ₘ _)), ← hassoc_map,
    Category.assoc, Category.assoc, Category.assoc, hnat_mu]

/-- Compatibility of `associatorA` (inverse map) with `psiIso`. -/
theorem assoc_psi_inv (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U₁ U₂ U₃ : FreeDistorted A.carrier) :
    (associatorA A (liftObjA A U₁) (liftObjA A U₂) (liftObjA A U₃)).inv ≫
        (psiIso A ((U₁ ⊗ U₂) ⊗ U₃)).hom =
      (psiIso A (U₁ ⊗ (U₂ ⊗ U₃))).hom ≫ (actFunctor A).map (α_ U₁ U₂ U₃).inv := by
  erw [Iso.inv_comp_eq, ← Category.assoc, assoc_psi_hom, Category.assoc,
    ← (actFunctor A).map_comp, Iso.hom_inv_id, (actFunctor A).map_id, Category.comp_id]

private noncomputable def μAppUnitL (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (actFunctor A).obj (𝟙_ (FreeDistorted A.carrier) ⊗
        FreeDistorted.of ((actFunctor A).obj U)) ⟶
      (actFunctor A).obj (𝟙_ (FreeDistorted A.carrier) ⊗ U) :=
  (μIso A).hom.app
    (𝟙_ (FreeDistorted (FreeDistorted A.carrier)) ⊗ FreeDistorted.of U)

private noncomputable def μAppUnitR (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (actFunctor A).obj (FreeDistorted.of ((actFunctor A).obj U) ⊗
        𝟙_ (FreeDistorted A.carrier)) ⟶
      (actFunctor A).obj (U ⊗ 𝟙_ (FreeDistorted A.carrier)) :=
  (μIso A).hom.app
    (FreeDistorted.of U ⊗ 𝟙_ (FreeDistorted (FreeDistorted A.carrier)))

/-- Compatibility of `leftUnitorA` (forward map) with `psiIso`. -/
theorem leftUnitor_psi_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (leftUnitorA A (liftObjA A U)).hom ≫ (psiIso A U).hom =
      (psiIso A (𝟙_ (FreeDistorted A.carrier) ⊗ U)).hom ≫
        (actFunctor A).map (λ_ U).hom := by
  let L := liftObjA A U
  let p := (psiIso A U).hom
  have hmul :
      μApp2 A (𝟙_ (FreeDistorted A.carrier)) (FreeDistorted.of ((actFunctor A).obj U)) ≫
          μAppUnitL A U =
        tensorHomA A (𝟙 (tensorUnitA A)) ((μIso A).hom.app (FreeDistorted.of U)) ≫
          μApp2 A (𝟙_ (FreeDistorted A.carrier)) U := by
    have h := assoc_mul_tensor A (𝟙_ (FreeDistorted (FreeDistorted A.carrier)))
      (FreeDistorted.of U)
    erw [unit_right_tensorUnit A] at h
    exact h
  have hpre := congrArg
    (tensorHomA A (𝟙 (tensorUnitA A)) (p ≫ ηApp A ((actFunctor A).obj U)) ≫ ·) hmul
  erw [← Category.assoc, ← Category.assoc] at hpre
  replace hpre :
      (tensorHomA A (𝟙 (tensorUnitA A)) (p ≫ ηApp A ((actFunctor A).obj U)) ≫
          μApp2 A (𝟙_ (FreeDistorted A.carrier)) (FreeDistorted.of ((actFunctor A).obj U))) ≫
        μAppUnitL A U =
      (psiIso A (𝟙_ (FreeDistorted A.carrier) ⊗ U)).hom := by
    refine hpre.trans ?_
    erw [tensorHomA_comp, Category.id_comp, Category.assoc, unit_left_app A U, Category.comp_id]
    rfl
  have hnat : p ≫ ηApp A ((actFunctor A).obj U) = ηApp A L ≫ (actFunctor A).map (ofHomA A p) :=
    (ηIso A).hom.naturality p
  have hsplit :
      tensorHomA A (𝟙 (tensorUnitA A)) (ηApp A L ≫ (actFunctor A).map (ofHomA A p)) =
        tensorHomA A (𝟙 (tensorUnitA A)) (ηApp A L) ≫
          tensorHomA A (𝟙 (tensorUnitA A)) ((actFunctor A).map (ofHomA A p)) := by
    rw [tensorHomA_comp, Category.id_comp]
  have hnat_mul :
      tensorHomA A (𝟙 (tensorUnitA A)) ((actFunctor A).map (ofHomA A p)) ≫
          μApp2 A (𝟙_ (FreeDistorted A.carrier)) (FreeDistorted.of ((actFunctor A).obj U)) =
        μApp2 A (𝟙_ (FreeDistorted A.carrier)) (FreeDistorted.of L) ≫
          (actFunctor A).map (𝟙 (𝟙_ (FreeDistorted A.carrier)) ⊗ₘ ofHomA A p) := by
    have hn := mul_nat_tensor A (𝟙 (𝟙_ (FreeDistorted A.carrier))) (ofHomA A p)
    rwa [(actFunctor A).map_id] at hn
  have hfactor :
      (psiIso A (𝟙_ (FreeDistorted A.carrier) ⊗ FreeDistorted.of L)).hom ≫
          (actFunctor A).map (𝟙 (𝟙_ (FreeDistorted A.carrier)) ⊗ₘ ofHomA A p) ≫
          μAppUnitL A U =
        (psiIso A (𝟙_ (FreeDistorted A.carrier) ⊗ U)).hom := by
    have hpsi :
        (psiIso A (𝟙_ (FreeDistorted A.carrier) ⊗ FreeDistorted.of L)).hom =
          tensorHomA A (𝟙 (tensorUnitA A)) (ηApp A L) ≫
            μApp2 A (𝟙_ (FreeDistorted A.carrier)) (FreeDistorted.of L) := by
      rw [psiIso_tensor_hom, psiIso_tensorUnit, Iso.refl_hom, psiIso_of]
      rfl
    refine (congrArg (· ≫ _) hpsi).trans ?_
    calc (tensorHomA A (𝟙 (tensorUnitA A)) (ηApp A L) ≫
            μApp2 A (𝟙_ (FreeDistorted A.carrier)) (FreeDistorted.of L)) ≫
          (actFunctor A).map (𝟙 (𝟙_ (FreeDistorted A.carrier)) ⊗ₘ ofHomA A p) ≫ μAppUnitL A U
      _ = (tensorHomA A (𝟙 (tensorUnitA A)) (ηApp A L) ≫
            tensorHomA A (𝟙 (tensorUnitA A)) ((actFunctor A).map (ofHomA A p))) ≫
            μApp2 A (𝟙_ (FreeDistorted A.carrier)) (FreeDistorted.of ((actFunctor A).obj U)) ≫
            μAppUnitL A U := by
        simp only [Category.assoc, reassoc_of% hnat_mul]
      _ = _ := by
        erw [← hsplit, ← hnat, ← Category.assoc]
        exact hpre
  have hnat_l :
      (actFunctor A).map (λ_ (FreeDistorted.of ((actFunctor A).obj U))).hom ≫
          ηInv A ((actFunctor A).obj U) =
        μAppUnitL A U ≫ (actFunctor A).map (λ_ U).hom := by
    have hn := (μIso A).hom.naturality (λ_ (FreeDistorted.of U)).hom
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn
    erw [mapFunctor_map_l_hom, muFunctor_map_l_hom, μIso_hom_of A U] at hn
    exact hn
  have hlinv :
      (actFunctor A).map (𝟙 (𝟙_ (FreeDistorted A.carrier)) ⊗ₘ ofHomA A p) ≫
          (actFunctor A).map (λ_ (FreeDistorted.of ((actFunctor A).obj U))).hom =
        (actFunctor A).map (λ_ (FreeDistorted.of L)).hom ≫ (actFunctor A).map (ofHomA A p) := by
    rw [← (actFunctor A).map_comp, ← (actFunctor A).map_comp, MonoidalCategory.id_tensorHom,
      MonoidalCategory.leftUnitor_naturality]
  have hηinv : (actFunctor A).map (ofHomA A p) ≫ ηInv A ((actFunctor A).obj U) = ηInv A L ≫ p :=
    (ηIso A).inv.naturality p
  have hstart :
      (leftUnitorA A L).hom ≫ p =
        (psiIso A (𝟙_ (FreeDistorted A.carrier) ⊗ FreeDistorted.of L)).hom ≫
          (actFunctor A).map (λ_ (FreeDistorted.of L)).hom ≫ ηInv A L ≫ p := by
    dsimp only [leftUnitorA, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [Category.assoc]
    rfl
  have hstep :
      (actFunctor A).map (λ_ (FreeDistorted.of L)).hom ≫ ηInv A L ≫ p =
        (actFunctor A).map (𝟙 (𝟙_ (FreeDistorted A.carrier)) ⊗ₘ ofHomA A p) ≫
          μAppUnitL A U ≫ (actFunctor A).map (λ_ U).hom := by
    rw [← hηinv, ← Category.assoc, ← hlinv, Category.assoc, hnat_l]
  rw [hstart, hstep, ← Category.assoc ((actFunctor A).map _), ← Category.assoc (psiIso A _).hom,
    hfactor]
  rfl

/-- Compatibility of `leftUnitorA` (inverse map) with `psiIso`. -/
theorem leftUnitor_psi_inv (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (leftUnitorA A (liftObjA A U)).inv ≫
        (psiIso A (𝟙_ (FreeDistorted A.carrier) ⊗ U)).hom =
      (psiIso A U).hom ≫ (actFunctor A).map (λ_ U).inv := by
  erw [Iso.inv_comp_eq, ← Category.assoc, leftUnitor_psi_hom, Category.assoc,
    ← (actFunctor A).map_comp, Iso.hom_inv_id, (actFunctor A).map_id, Category.comp_id]

/-- Compatibility of `rightUnitorA` (forward map) with `psiIso`. -/
theorem rightUnitor_psi_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (rightUnitorA A (liftObjA A U)).hom ≫ (psiIso A U).hom =
      (psiIso A (U ⊗ 𝟙_ (FreeDistorted A.carrier))).hom ≫
        (actFunctor A).map (ρ_ U).hom := by
  let L := liftObjA A U
  let p := (psiIso A U).hom
  have hmul :
      μApp2 A (FreeDistorted.of ((actFunctor A).obj U)) (𝟙_ (FreeDistorted A.carrier)) ≫
          μAppUnitR A U =
        tensorHomA A ((μIso A).hom.app (FreeDistorted.of U)) (𝟙 (tensorUnitA A)) ≫
          μApp2 A U (𝟙_ (FreeDistorted A.carrier)) := by
    have h := assoc_mul_tensor A (FreeDistorted.of U)
      (𝟙_ (FreeDistorted (FreeDistorted A.carrier)))
    erw [unit_right_tensorUnit A] at h
    exact h
  have hpre := congrArg
    (tensorHomA A (p ≫ ηApp A ((actFunctor A).obj U)) (𝟙 (tensorUnitA A)) ≫ ·) hmul
  erw [← Category.assoc, ← Category.assoc] at hpre
  replace hpre :
      (tensorHomA A (p ≫ ηApp A ((actFunctor A).obj U)) (𝟙 (tensorUnitA A)) ≫
          μApp2 A (FreeDistorted.of ((actFunctor A).obj U)) (𝟙_ (FreeDistorted A.carrier))) ≫
        μAppUnitR A U =
      (psiIso A (U ⊗ 𝟙_ (FreeDistorted A.carrier))).hom := by
    refine hpre.trans ?_
    erw [tensorHomA_comp, Category.id_comp, Category.assoc, unit_left_app A U, Category.comp_id]
    rfl
  have hnat : p ≫ ηApp A ((actFunctor A).obj U) = ηApp A L ≫ (actFunctor A).map (ofHomA A p) :=
    (ηIso A).hom.naturality p
  have hsplit :
      tensorHomA A (ηApp A L ≫ (actFunctor A).map (ofHomA A p)) (𝟙 (tensorUnitA A)) =
        tensorHomA A (ηApp A L) (𝟙 (tensorUnitA A)) ≫
          tensorHomA A ((actFunctor A).map (ofHomA A p)) (𝟙 (tensorUnitA A)) := by
    rw [tensorHomA_comp, Category.id_comp]
  have hnat_mul :
      tensorHomA A ((actFunctor A).map (ofHomA A p)) (𝟙 (tensorUnitA A)) ≫
          μApp2 A (FreeDistorted.of ((actFunctor A).obj U)) (𝟙_ (FreeDistorted A.carrier)) =
        μApp2 A (FreeDistorted.of L) (𝟙_ (FreeDistorted A.carrier)) ≫
          (actFunctor A).map (ofHomA A p ⊗ₘ 𝟙 (𝟙_ (FreeDistorted A.carrier))) := by
    have hn := mul_nat_tensor A (ofHomA A p) (𝟙 (𝟙_ (FreeDistorted A.carrier)))
    rwa [(actFunctor A).map_id] at hn
  have hfactor :
      (psiIso A (FreeDistorted.of L ⊗ 𝟙_ (FreeDistorted A.carrier))).hom ≫
          (actFunctor A).map (ofHomA A p ⊗ₘ 𝟙 (𝟙_ (FreeDistorted A.carrier))) ≫
          μAppUnitR A U =
        (psiIso A (U ⊗ 𝟙_ (FreeDistorted A.carrier))).hom := by
    have hpsi :
        (psiIso A (FreeDistorted.of L ⊗ 𝟙_ (FreeDistorted A.carrier))).hom =
          tensorHomA A (ηApp A L) (𝟙 (tensorUnitA A)) ≫
            μApp2 A (FreeDistorted.of L) (𝟙_ (FreeDistorted A.carrier)) := by
      rw [psiIso_tensor_hom, psiIso_of, psiIso_tensorUnit, Iso.refl_hom]
      rfl
    refine (congrArg (· ≫ _) hpsi).trans ?_
    calc (tensorHomA A (ηApp A L) (𝟙 (tensorUnitA A)) ≫
            μApp2 A (FreeDistorted.of L) (𝟙_ (FreeDistorted A.carrier))) ≫
          (actFunctor A).map (ofHomA A p ⊗ₘ 𝟙 (𝟙_ (FreeDistorted A.carrier))) ≫ μAppUnitR A U
      _ = (tensorHomA A (ηApp A L) (𝟙 (tensorUnitA A)) ≫
            tensorHomA A ((actFunctor A).map (ofHomA A p)) (𝟙 (tensorUnitA A))) ≫
            μApp2 A (FreeDistorted.of ((actFunctor A).obj U)) (𝟙_ (FreeDistorted A.carrier)) ≫
            μAppUnitR A U := by
        simp only [Category.assoc, reassoc_of% hnat_mul]
      _ = _ := by
        erw [← hsplit, ← hnat, ← Category.assoc]
        exact hpre
  have hnat_r :
      (actFunctor A).map (ρ_ (FreeDistorted.of ((actFunctor A).obj U))).hom ≫
          ηInv A ((actFunctor A).obj U) =
        μAppUnitR A U ≫ (actFunctor A).map (ρ_ U).hom := by
    have hn := (μIso A).hom.naturality (ρ_ (FreeDistorted.of U)).hom
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn
    erw [mapFunctor_map_ρ_hom, muFunctor_map_ρ_hom, μIso_hom_of A U] at hn
    exact hn
  have hrinv :
      (actFunctor A).map (ofHomA A p ⊗ₘ 𝟙 (𝟙_ (FreeDistorted A.carrier))) ≫
          (actFunctor A).map (ρ_ (FreeDistorted.of ((actFunctor A).obj U))).hom =
        (actFunctor A).map (ρ_ (FreeDistorted.of L)).hom ≫ (actFunctor A).map (ofHomA A p) := by
    rw [← (actFunctor A).map_comp, ← (actFunctor A).map_comp, MonoidalCategory.tensorHom_id,
      MonoidalCategory.rightUnitor_naturality]
  have hηinv : (actFunctor A).map (ofHomA A p) ≫ ηInv A ((actFunctor A).obj U) = ηInv A L ≫ p :=
    (ηIso A).inv.naturality p
  have hstart :
      (rightUnitorA A L).hom ≫ p =
        (psiIso A (FreeDistorted.of L ⊗ 𝟙_ (FreeDistorted A.carrier))).hom ≫
          (actFunctor A).map (ρ_ (FreeDistorted.of L)).hom ≫ ηInv A L ≫ p := by
    dsimp only [rightUnitorA, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [Category.assoc]
    rfl
  have hstep :
      (actFunctor A).map (ρ_ (FreeDistorted.of L)).hom ≫ ηInv A L ≫ p =
        (actFunctor A).map (ofHomA A p ⊗ₘ 𝟙 (𝟙_ (FreeDistorted A.carrier))) ≫
          μAppUnitR A U ≫ (actFunctor A).map (ρ_ U).hom := by
    rw [← hηinv, ← Category.assoc, ← hrinv, Category.assoc, hnat_r]
  rw [hstart, hstep, ← Category.assoc ((actFunctor A).map _), ← Category.assoc (psiIso A _).hom,
    hfactor]
  rfl

/-- Compatibility of `rightUnitorA` (inverse map) with `psiIso`. -/
theorem rightUnitor_psi_inv (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U : FreeDistorted A.carrier) :
    (rightUnitorA A (liftObjA A U)).inv ≫
        (psiIso A (U ⊗ 𝟙_ (FreeDistorted A.carrier))).hom =
      (psiIso A U).hom ≫ (actFunctor A).map (ρ_ U).inv := by
  erw [Iso.inv_comp_eq, ← Category.assoc, rightUnitor_psi_hom, Category.assoc,
    ← (actFunctor A).map_comp, Iso.hom_inv_id, (actFunctor A).map_id, Category.comp_id]

/-- Compatibility of `distortionA` with `psiIso`. -/
theorem distortion_psi_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (U V : FreeDistorted A.carrier) :
    distortionA A (liftObjA A U) (liftObjA A V) ≫ (psiIso A (V ⊗ U)).hom =
      (psiIso A (U ⊗ V)).hom ≫ (actFunctor A).map (distortion U V) := by
  let L₁ := liftObjA A U
  let L₂ := liftObjA A V
  let p₁ := (psiIso A U).hom
  let p₂ := (psiIso A V).hom
  have hnat_d := congrArg (actFunctor A).map
    (DistortedMonoidalCategory.distortion_naturality (ofHomA A p₁) (ofHomA A p₂))
  rw [(actFunctor A).map_comp, (actFunctor A).map_comp] at hnat_d
  have hnat_mu :
      (actFunctor A).map
          (distortion (FreeDistorted.of ((actFunctor A).obj U))
            (FreeDistorted.of ((actFunctor A).obj V))) ≫
          μApp2 A V U =
        μApp2 A U V ≫ (actFunctor A).map (distortion U V) := by
    have hn := (μIso A).hom.naturality (distortion (FreeDistorted.of U) (FreeDistorted.of V))
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn
    erw [mapFunctor_map_distortion, muFunctor_map_distortion] at hn
    exact hn
  erw [psiIso_tensor_hom, psiIso_tensor_hom]
  dsimp only [distortionA, tensorHomA]
  erw [← Category.assoc, ← hnat_d, Category.assoc, hnat_mu, Category.assoc]
  rfl

private lemma unitDistortionAppA_naturality (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X Y : A.carrier} (f : X ⟶ Y) :
    f ≫ unitDistortionAppA A Y = unitDistortionAppA A X ≫ f := by
  dsimp only [unitDistortionAppA]
  have h1 : f ≫ ηApp A Y = ηApp A X ≫ (actFunctor A).map (ofHomA A f) :=
    (ηIso A).hom.naturality f
  have h2 :
      (actFunctor A).map (ofHomA A f) ≫
          (actFunctor A).map ((unitDistortion (FreeDistorted A.carrier)).app (FreeDistorted.of Y)) =
        (actFunctor A).map ((unitDistortion (FreeDistorted A.carrier)).app (FreeDistorted.of X)) ≫
          (actFunctor A).map (ofHomA A f) := by
    rw [← (actFunctor A).map_comp, ← (actFunctor A).map_comp,
      DistortedMonoidalCategory.unitDistortion_naturality]
  have h3 : (actFunctor A).map (ofHomA A f) ≫ ηInv A Y = ηInv A X ≫ f :=
    (ηIso A).inv.naturality f
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((actFunctor A).map _), h2,
    Category.assoc, Category.assoc, h3]
  simp only [Category.assoc]

private lemma unitDistortionAppA_eta (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    unitDistortionAppA A X ≫ (psiIso A (FreeDistorted.of X)).hom =
      (psiIso A (FreeDistorted.of X)).hom ≫
        (actFunctor A).map
          ((unitDistortion (FreeDistorted A.carrier)).app (FreeDistorted.of X)) := by
  dsimp only [unitDistortionAppA, psiIso_of]
  change (ηApp A X ≫ _ ≫ ηInv A X) ≫ (ηIso A).hom.app X = _
  simp only [Category.assoc]
  erw [(ηIso A).inv_hom_id_app X, Category.comp_id]
  rfl

private lemma unitDistortionAppA_tensorUnit (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    unitDistortionAppA A (tensorUnitA A) = 𝟙 (tensorUnitA A) := by
  have hnat := (μIso A).hom.naturality
    ((unitDistortion (FreeDistorted (FreeDistorted A.carrier))).app
      (FreeDistorted.of (𝟙_ (FreeDistorted A.carrier))))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  erw [mapFunctor_map_unitDistortion, muFunctor_map_unitDistortion,
    DistortedMonoidalCategory.unitDistortion_tensorUnit, (actFunctor A).map_id,
    Category.comp_id, μIso_hom_of A (𝟙_ (FreeDistorted A.carrier))] at hnat
  have h := congrArg (ηApp A (tensorUnitA A) ≫ ·) hnat
  dsimp only [unitDistortionAppA]
  erw [h]
  exact (ηIso A).hom_inv_id_app (tensorUnitA A)

private lemma unitDistortionAppA_tensor (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (X Y : A.carrier) :
    unitDistortionAppA A (tensorObjA A X Y) =
      tensorHomA A (unitDistortionAppA A X) (unitDistortionAppA A Y) := by
  let U : FreeDistorted A.carrier := FreeDistorted.of X ⊗ FreeDistorted.of Y
  have hnat := (μIso A).hom.naturality
    ((unitDistortion (FreeDistorted (FreeDistorted A.carrier))).app (FreeDistorted.of U))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  erw [mapFunctor_map_unitDistortion, muFunctor_map_unitDistortion,
    DistortedMonoidalCategory.unitDistortion_tensor, μIso_hom_of A U] at hnat
  have h1 :
      unitDistortionAppA A (tensorObjA A X Y) =
        (actFunctor A).map
          ((unitDistortion (FreeDistorted A.carrier)).app (FreeDistorted.of X) ⊗ₘ
            (unitDistortion (FreeDistorted A.carrier)).app (FreeDistorted.of Y)) := by
    have h := congrArg (ηApp A (tensorObjA A X Y) ≫ ·) hnat
    dsimp only [unitDistortionAppA]
    erw [h, (ηIso A).hom_inv_id_app_assoc (tensorObjA A X Y)]
    rfl
  have hten := psiIso_tensorHom_natural A
    ((unitDistortion (FreeDistorted A.carrier)).app (FreeDistorted.of X))
    ((unitDistortion (FreeDistorted A.carrier)).app (FreeDistorted.of Y))
    (unitDistortionAppA_eta A X) (unitDistortionAppA_eta A Y)
  erw [psiIso_of_tensor_of_hom A X Y, Category.comp_id, Category.id_comp] at hten
  exact h1.trans hten.symm

/-- Compatibility of `unitDistortionAppA` with `psiIso`. -/
theorem unitDist_psi_hom (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (W : FreeDistorted A.carrier) :
    unitDistortionAppA A (liftObjA A W) ≫ (psiIso A W).hom =
      (psiIso A W).hom ≫
        (actFunctor A).map ((unitDistortion (FreeDistorted A.carrier)).app W) := by
  induction W using FreeDistorted.induction with
  | of X => exact unitDistortionAppA_eta A X
  | unit =>
      erw [psiIso_tensorUnit, Iso.refl_hom, Category.comp_id, Category.id_comp,
        unitDistortionAppA_tensorUnit, DistortedMonoidalCategory.unitDistortion_tensorUnit,
        (actFunctor A).map_id]
      rfl
  | tensor U V hU hV =>
      change unitDistortionAppA A (tensorObjA A (liftObjA A U) (liftObjA A V)) ≫
          (psiIso A (U ⊗ V)).hom =
        (psiIso A (U ⊗ V)).hom ≫
          (actFunctor A).map ((unitDistortion (FreeDistorted A.carrier)).app (U ⊗ V))
      rw [unitDistortionAppA_tensor, DistortedMonoidalCategory.unitDistortion_tensor]
      exact psiIso_tensorHom_natural A _ _ hU hV

private lemma associatorA_naturality (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : A.carrier} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorHomA A (tensorHomA A f₁ f₂) f₃ ≫ (associatorA A Y₁ Y₂ Y₃).hom =
      (associatorA A X₁ X₂ X₃).hom ≫ tensorHomA A f₁ (tensorHomA A f₂ f₃) := by
  have h1 :
      tensorHomA A (tensorHomA A f₁ f₂) f₃ ≫ (psiAssocL A Y₁ Y₂ Y₃).hom =
        (psiAssocL A X₁ X₂ X₃).hom ≫
          (actFunctor A).map ((ofHomA A f₁ ⊗ₘ ofHomA A f₂) ⊗ₘ ofHomA A f₃) := by
    dsimp only [psiAssocL]
    exact psiIso_tensorHom_natural A (ofHomA A f₁ ⊗ₘ ofHomA A f₂) (ofHomA A f₃)
      (psiIso_tensorHom_natural A (ofHomA A f₁) (ofHomA A f₂)
        (psiIso_ofHom_natural A f₁) (psiIso_ofHom_natural A f₂))
      (psiIso_ofHom_natural A f₃)
  have h2 :
      tensorHomA A f₁ (tensorHomA A f₂ f₃) ≫ (psiAssocR A Y₁ Y₂ Y₃).hom =
        (psiAssocR A X₁ X₂ X₃).hom ≫
          (actFunctor A).map (ofHomA A f₁ ⊗ₘ (ofHomA A f₂ ⊗ₘ ofHomA A f₃)) := by
    dsimp only [psiAssocR]
    exact psiIso_tensorHom_natural A (ofHomA A f₁) (ofHomA A f₂ ⊗ₘ ofHomA A f₃)
      (psiIso_ofHom_natural A f₁)
      (psiIso_tensorHom_natural A (ofHomA A f₂) (ofHomA A f₃)
        (psiIso_ofHom_natural A f₂) (psiIso_ofHom_natural A f₃))
  have hnat := congrArg (actFunctor A).map
    (MonoidalCategory.associator_naturality (ofHomA A f₁) (ofHomA A f₂) (ofHomA A f₃))
  rw [(actFunctor A).map_comp, (actFunctor A).map_comp] at hnat
  dsimp only [associatorA, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, h1]
  simp only [Category.assoc]
  rw [← Category.assoc _ ((actFunctor A).map (α_ _ _ _).hom), hnat]
  refine (cancel_mono (psiAssocR A Y₁ Y₂ Y₃).hom).mp ?_
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h2, Iso.inv_hom_id_assoc]

private lemma leftUnitorA_naturality (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X Y : A.carrier} (f : X ⟶ Y) :
    whiskerLeftA A (tensorUnitA A) f ≫ (leftUnitorA A Y).hom =
      (leftUnitorA A X).hom ≫ f := by
  have hten :
      whiskerLeftA A (tensorUnitA A) f ≫ (psiUnitL A Y).hom =
        (psiUnitL A X).hom ≫
          (actFunctor A).map (𝟙_ (FreeDistorted A.carrier) ◁ ofHomA A f) := by
    rw [whiskerLeftA_eq]
    exact psiIso_whiskerLeft_natural A (𝟙_ (FreeDistorted A.carrier)) (ofHomA A f)
      (psiIso_ofHom_natural A f)
  have hnat := congrArg (actFunctor A).map
    (MonoidalCategory.leftUnitor_naturality (ofHomA A f))
  rw [(actFunctor A).map_comp, (actFunctor A).map_comp] at hnat
  dsimp only [leftUnitorA, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, hten]
  simp only [Category.assoc]
  rw [← Category.assoc _ ((actFunctor A).map (λ_ _).hom), hnat]
  have hinv := (ηIso A).inv.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at hinv
  change (actFunctor A).map (ofHomA A f) ≫ (psiOf A Y).inv = (psiOf A X).inv ≫ f at hinv
  simp only [Category.assoc, hinv]

private lemma rightUnitorA_naturality (A : tsigmaTwoMonad.{u}.PseudoAlgebra)
    {X Y : A.carrier} (f : X ⟶ Y) :
    whiskerRightA A f (tensorUnitA A) ≫ (rightUnitorA A Y).hom =
      (rightUnitorA A X).hom ≫ f := by
  have hten :
      whiskerRightA A f (tensorUnitA A) ≫ (psiUnitR A Y).hom =
        (psiUnitR A X).hom ≫
          (actFunctor A).map (ofHomA A f ▷ 𝟙_ (FreeDistorted A.carrier)) := by
    rw [whiskerRightA_eq]
    exact psiIso_whiskerRight_natural A (ofHomA A f) (𝟙_ (FreeDistorted A.carrier))
      (psiIso_ofHom_natural A f)
  have hnat := congrArg (actFunctor A).map
    (MonoidalCategory.rightUnitor_naturality (ofHomA A f))
  rw [(actFunctor A).map_comp, (actFunctor A).map_comp] at hnat
  dsimp only [rightUnitorA, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, hten]
  simp only [Category.assoc]
  rw [← Category.assoc _ ((actFunctor A).map (ρ_ _).hom), hnat]
  have hinv := (ηIso A).inv.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at hinv
  change (actFunctor A).map (ofHomA A f) ≫ (psiOf A Y).inv = (psiOf A X).inv ≫ f at hinv
  simp only [Category.assoc, hinv]

private lemma comp2_psi {C : Type*} [Category C]
    {a₁ a₂ a₃ b₁ b₂ b₃ : C} {f₁ : a₁ ⟶ a₂} {f₂ : a₂ ⟶ a₃}
    {p₃ : a₃ ⟶ b₃} {p₂ : a₂ ⟶ b₂} {p₁ : a₁ ⟶ b₁} {m₂ : b₂ ⟶ b₃} {m₁ : b₁ ⟶ b₂}
    (h2 : f₂ ≫ p₃ = p₂ ≫ m₂) (h1 : f₁ ≫ p₂ = p₁ ≫ m₁) :
    (f₁ ≫ f₂) ≫ p₃ = p₁ ≫ m₁ ≫ m₂ := by
  rw [Category.assoc, h2, reassoc_of% h1]

private lemma comp3_psi {C : Type*} [Category C]
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : C} {f₁ : a₁ ⟶ a₂} {f₂ : a₂ ⟶ a₃} {f₃ : a₃ ⟶ a₄}
    {p₄ : a₄ ⟶ b₄} {p₃ : a₃ ⟶ b₃} {p₂ : a₂ ⟶ b₂} {p₁ : a₁ ⟶ b₁}
    {m₃ : b₃ ⟶ b₄} {m₂ : b₂ ⟶ b₃} {m₁ : b₁ ⟶ b₂}
    (h3 : f₃ ≫ p₄ = p₃ ≫ m₃) (h2 : f₂ ≫ p₃ = p₂ ≫ m₂) (h1 : f₁ ≫ p₂ = p₁ ≫ m₁) :
    (f₁ ≫ f₂ ≫ f₃) ≫ p₄ = p₁ ≫ m₁ ≫ m₂ ≫ m₃ := by
  rw [Category.assoc, Category.assoc, h3, reassoc_of% h2, reassoc_of% h1]

private lemma comp5_psi {C : Type*} [Category C]
    {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : C}
    {f₁ : a₁ ⟶ a₂} {f₂ : a₂ ⟶ a₃} {f₃ : a₃ ⟶ a₄} {f₄ : a₄ ⟶ a₅} {f₅ : a₅ ⟶ a₆}
    {p₆ : a₆ ⟶ b₆} {p₅ : a₅ ⟶ b₅} {p₄ : a₄ ⟶ b₄} {p₃ : a₃ ⟶ b₃} {p₂ : a₂ ⟶ b₂} {p₁ : a₁ ⟶ b₁}
    {m₅ : b₅ ⟶ b₆} {m₄ : b₄ ⟶ b₅} {m₃ : b₃ ⟶ b₄} {m₂ : b₂ ⟶ b₃} {m₁ : b₁ ⟶ b₂}
    (h5 : f₅ ≫ p₆ = p₅ ≫ m₅) (h4 : f₄ ≫ p₅ = p₄ ≫ m₄) (h3 : f₃ ≫ p₄ = p₃ ≫ m₃)
    (h2 : f₂ ≫ p₃ = p₂ ≫ m₂) (h1 : f₁ ≫ p₂ = p₁ ≫ m₁) :
    (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ p₆ = p₁ ≫ m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅ := by
  simp only [Category.assoc]
  rw [h5, reassoc_of% h4, reassoc_of% h3, reassoc_of% h2, reassoc_of% h1]

private lemma pentagonA (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (W X Y Z : A.carrier) :
    whiskerRightA A (associatorA A W X Y).hom Z ≫
        (associatorA A W (tensorObjA A X Y) Z).hom ≫
        whiskerLeftA A W (associatorA A X Y Z).hom =
      (associatorA A (tensorObjA A W X) Y Z).hom ≫
        (associatorA A W X (tensorObjA A Y Z)).hom := by
  let U_W := FreeDistorted.of W
  let U_X := FreeDistorted.of X
  let U_Y := FreeDistorted.of Y
  let U_Z := FreeDistorted.of Z
  refine (cancel_mono (psiIso A (U_W ⊗ (U_X ⊗ (U_Y ⊗ U_Z)))).hom).mp ?_
  have h1 :
      whiskerLeftA A W (associatorA A X Y Z).hom ≫
          (psiIso A (U_W ⊗ (U_X ⊗ (U_Y ⊗ U_Z)))).hom =
        (psiIso A (U_W ⊗ ((U_X ⊗ U_Y) ⊗ U_Z))).hom ≫
          (actFunctor A).map (U_W ◁ (α_ U_X U_Y U_Z).hom) := by
    rw [whiskerLeftA_eq]
    exact psiIso_whiskerLeft_natural A U_W (α_ U_X U_Y U_Z).hom (assoc_psi_hom A U_X U_Y U_Z)
  have h2 :
      (associatorA A W (tensorObjA A X Y) Z).hom ≫
          (psiIso A (U_W ⊗ ((U_X ⊗ U_Y) ⊗ U_Z))).hom =
        (psiIso A ((U_W ⊗ (U_X ⊗ U_Y)) ⊗ U_Z)).hom ≫
          (actFunctor A).map (α_ U_W (U_X ⊗ U_Y) U_Z).hom :=
    assoc_psi_hom A U_W (U_X ⊗ U_Y) U_Z
  have h3 :
      whiskerRightA A (associatorA A W X Y).hom Z ≫
          (psiIso A ((U_W ⊗ (U_X ⊗ U_Y)) ⊗ U_Z)).hom =
        (psiIso A (((U_W ⊗ U_X) ⊗ U_Y) ⊗ U_Z)).hom ≫
          (actFunctor A).map ((α_ U_W U_X U_Y).hom ▷ U_Z) := by
    rw [whiskerRightA_eq]
    exact psiIso_whiskerRight_natural A (α_ U_W U_X U_Y).hom U_Z (assoc_psi_hom A U_W U_X U_Y)
  have h4 :
      (associatorA A W X (tensorObjA A Y Z)).hom ≫
          (psiIso A (U_W ⊗ (U_X ⊗ (U_Y ⊗ U_Z)))).hom =
        (psiIso A ((U_W ⊗ U_X) ⊗ (U_Y ⊗ U_Z))).hom ≫
          (actFunctor A).map (α_ U_W U_X (U_Y ⊗ U_Z)).hom :=
    assoc_psi_hom A U_W U_X (U_Y ⊗ U_Z)
  have h5 :
      (associatorA A (tensorObjA A W X) Y Z).hom ≫
          (psiIso A ((U_W ⊗ U_X) ⊗ (U_Y ⊗ U_Z))).hom =
        (psiIso A (((U_W ⊗ U_X) ⊗ U_Y) ⊗ U_Z)).hom ≫
          (actFunctor A).map (α_ (U_W ⊗ U_X) U_Y U_Z).hom :=
    assoc_psi_hom A (U_W ⊗ U_X) U_Y U_Z
  have hL := comp3_psi h1 h2 h3
  have hR := comp2_psi h4 h5
  refine hL.trans (Eq.trans ?_ hR.symm)
  congr 1
  simp only [← (actFunctor A).map_comp, MonoidalCategory.pentagon]

private lemma triangleA (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X Y : A.carrier) :
    (associatorA A X (tensorUnitA A) Y).hom ≫ whiskerLeftA A X (leftUnitorA A Y).hom =
      whiskerRightA A (rightUnitorA A X).hom Y := by
  let U_X := FreeDistorted.of X
  let U_Y := FreeDistorted.of Y
  refine (cancel_mono (psiIso A (U_X ⊗ U_Y)).hom).mp ?_
  have h1 :
      whiskerLeftA A X (leftUnitorA A Y).hom ≫ (psiIso A (U_X ⊗ U_Y)).hom =
        (psiIso A (U_X ⊗ (𝟙_ (FreeDistorted A.carrier) ⊗ U_Y))).hom ≫
          (actFunctor A).map (U_X ◁ (λ_ U_Y).hom) := by
    rw [whiskerLeftA_eq]
    exact psiIso_whiskerLeft_natural A U_X (λ_ U_Y).hom (leftUnitor_psi_hom A U_Y)
  have h2 :
      (associatorA A X (tensorUnitA A) Y).hom ≫
          (psiIso A (U_X ⊗ (𝟙_ (FreeDistorted A.carrier) ⊗ U_Y))).hom =
        (psiIso A ((U_X ⊗ 𝟙_ (FreeDistorted A.carrier)) ⊗ U_Y)).hom ≫
          (actFunctor A).map (α_ U_X (𝟙_ (FreeDistorted A.carrier)) U_Y).hom :=
    assoc_psi_hom A U_X (𝟙_ (FreeDistorted A.carrier)) U_Y
  have h3 :
      whiskerRightA A (rightUnitorA A X).hom Y ≫ (psiIso A (U_X ⊗ U_Y)).hom =
        (psiIso A ((U_X ⊗ 𝟙_ (FreeDistorted A.carrier)) ⊗ U_Y)).hom ≫
          (actFunctor A).map ((ρ_ U_X).hom ▷ U_Y) := by
    rw [whiskerRightA_eq]
    exact psiIso_whiskerRight_natural A (ρ_ U_X).hom U_Y (rightUnitor_psi_hom A U_X)
  have hL := comp2_psi h1 h2
  refine hL.trans (Eq.trans ?_ h3.symm)
  congr 1
  rw [← (actFunctor A).map_comp, MonoidalCategory.triangle]

/-- Monoidal structure on `A.carrier` unpacked from a `T_σ`-pseudo-algebra `A`. -/
@[expose, instance_reducible]
noncomputable def pseudoAlgebraMonoidal (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    MonoidalCategory.{u} A.carrier where
  tensorObj := tensorObjA A
  whiskerLeft := whiskerLeftA A
  whiskerRight := whiskerRightA A
  tensorHom := tensorHomA A
  tensorUnit := tensorUnitA A
  associator := associatorA A
  leftUnitor := leftUnitorA A
  rightUnitor := rightUnitorA A
  tensorHom_def f g := by
    dsimp only [tensorHomA, whiskerRightA, whiskerLeftA]
    rw [← (actFunctor A).map_comp, MonoidalCategory.tensorHom_def]
  id_tensorHom_id X Y := by exact tensorHomA_id_id A X Y
  tensorHom_comp_tensorHom := tensorHomA_comp A
  whiskerLeft_id X Y := by
    dsimp only [whiskerLeftA, ofHomA]
    rw [FreeDistorted.homMk_ofHom_id, MonoidalCategory.whiskerLeft_id, (actFunctor A).map_id]
  id_whiskerRight X Y := by
    dsimp only [whiskerRightA, ofHomA]
    rw [FreeDistorted.homMk_ofHom_id, MonoidalCategory.id_whiskerRight, (actFunctor A).map_id]
  associator_naturality f₁ f₂ f₃ := by exact associatorA_naturality A f₁ f₂ f₃
  leftUnitor_naturality f := by exact leftUnitorA_naturality A f
  rightUnitor_naturality f := by exact rightUnitorA_naturality A f
  pentagon W X Y Z := by exact pentagonA A W X Y Z
  triangle X Y := by exact triangleA A X Y

private lemma distortionA_tensorUnit_right (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    distortionA A X (tensorUnitA A) =
      (rightUnitorA A X).hom ≫ (leftUnitorA A X).inv := by
  let U_X := FreeDistorted.of X
  rw [Iso.eq_comp_inv]
  refine (cancel_mono (psiIso A U_X).hom).mp ?_
  erw [Category.assoc, leftUnitor_psi_hom A U_X, rightUnitor_psi_hom A U_X, ← Category.assoc,
    distortion_psi_hom A U_X (𝟙_ (FreeDistorted A.carrier)), Category.assoc,
    ← (actFunctor A).map_comp, DistortedMonoidalCategory.distortion_comp_leftUnitor_hom]
  rfl

private lemma distortionA_tensorUnit_left (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X : A.carrier) :
    distortionA A (tensorUnitA A) X =
      (leftUnitorA A X).hom ≫ (rightUnitorA A X).inv := by
  let U_X := FreeDistorted.of X
  rw [Iso.eq_comp_inv]
  refine (cancel_mono (psiIso A U_X).hom).mp ?_
  erw [Category.assoc, rightUnitor_psi_hom A U_X, leftUnitor_psi_hom A U_X, ← Category.assoc,
    distortion_psi_hom A (𝟙_ (FreeDistorted A.carrier)) U_X, Category.assoc,
    ← (actFunctor A).map_comp, DistortedMonoidalCategory.distortion_comp_rightUnitor_hom]
  rfl

private lemma hexagonA_left (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X Y Z : A.carrier) :
    distortionA A (tensorObjA A X Y) Z =
      (associatorA A X Y Z).hom ≫ whiskerLeftA A X (distortionA A Y Z) ≫
        (associatorA A X Z Y).inv ≫ whiskerRightA A (distortionA A X Z) Y ≫
        (associatorA A Z X Y).hom := by
  let U_X := FreeDistorted.of X
  let U_Y := FreeDistorted.of Y
  let U_Z := FreeDistorted.of Z
  refine (cancel_mono (psiIso A (U_Z ⊗ (U_X ⊗ U_Y))).hom).mp ?_
  have hL :
      distortionA A (tensorObjA A X Y) Z ≫ (psiIso A (U_Z ⊗ (U_X ⊗ U_Y))).hom =
        (psiIso A ((U_X ⊗ U_Y) ⊗ U_Z)).hom ≫
          (actFunctor A).map (distortion (U_X ⊗ U_Y) U_Z) :=
    distortion_psi_hom A (U_X ⊗ U_Y) U_Z
  have h5 :
      (associatorA A Z X Y).hom ≫ (psiIso A (U_Z ⊗ (U_X ⊗ U_Y))).hom =
        (psiIso A ((U_Z ⊗ U_X) ⊗ U_Y)).hom ≫ (actFunctor A).map (α_ U_Z U_X U_Y).hom :=
    assoc_psi_hom A U_Z U_X U_Y
  have h4 :
      whiskerRightA A (distortionA A X Z) Y ≫ (psiIso A ((U_Z ⊗ U_X) ⊗ U_Y)).hom =
        (psiIso A ((U_X ⊗ U_Z) ⊗ U_Y)).hom ≫
          (actFunctor A).map (distortion U_X U_Z ▷ U_Y) := by
    rw [whiskerRightA_eq]
    exact psiIso_whiskerRight_natural A (distortion U_X U_Z) U_Y (distortion_psi_hom A U_X U_Z)
  have h3 :
      (associatorA A X Z Y).inv ≫ (psiIso A ((U_X ⊗ U_Z) ⊗ U_Y)).hom =
        (psiIso A (U_X ⊗ (U_Z ⊗ U_Y))).hom ≫ (actFunctor A).map (α_ U_X U_Z U_Y).inv :=
    assoc_psi_inv A U_X U_Z U_Y
  have h2 :
      whiskerLeftA A X (distortionA A Y Z) ≫ (psiIso A (U_X ⊗ (U_Z ⊗ U_Y))).hom =
        (psiIso A (U_X ⊗ (U_Y ⊗ U_Z))).hom ≫ (actFunctor A).map (U_X ◁ distortion U_Y U_Z) := by
    rw [whiskerLeftA_eq]
    exact psiIso_whiskerLeft_natural A U_X (distortion U_Y U_Z) (distortion_psi_hom A U_Y U_Z)
  have h1 :
      (associatorA A X Y Z).hom ≫ (psiIso A (U_X ⊗ (U_Y ⊗ U_Z))).hom =
        (psiIso A ((U_X ⊗ U_Y) ⊗ U_Z)).hom ≫ (actFunctor A).map (α_ U_X U_Y U_Z).hom :=
    assoc_psi_hom A U_X U_Y U_Z
  have hR := comp5_psi h5 h4 h3 h2 h1
  refine hL.trans (Eq.trans ?_ hR.symm)
  congr 1
  simp only [← (actFunctor A).map_comp, DistortedMonoidalCategory.hexagon_left]

private lemma hexagonA_right (A : tsigmaTwoMonad.{u}.PseudoAlgebra) (X Y Z : A.carrier) :
    distortionA A X (tensorObjA A Y Z) =
      (associatorA A X Y Z).inv ≫ whiskerRightA A (distortionA A X Y) Z ≫
        (associatorA A Y X Z).hom ≫ whiskerLeftA A Y (distortionA A X Z) ≫
        (associatorA A Y Z X).inv := by
  let U_X := FreeDistorted.of X
  let U_Y := FreeDistorted.of Y
  let U_Z := FreeDistorted.of Z
  refine (cancel_mono (psiIso A ((U_Y ⊗ U_Z) ⊗ U_X)).hom).mp ?_
  have hL :
      distortionA A X (tensorObjA A Y Z) ≫ (psiIso A ((U_Y ⊗ U_Z) ⊗ U_X)).hom =
        (psiIso A (U_X ⊗ (U_Y ⊗ U_Z))).hom ≫
          (actFunctor A).map (distortion U_X (U_Y ⊗ U_Z)) :=
    distortion_psi_hom A U_X (U_Y ⊗ U_Z)
  have h5 :
      (associatorA A Y Z X).inv ≫ (psiIso A ((U_Y ⊗ U_Z) ⊗ U_X)).hom =
        (psiIso A (U_Y ⊗ (U_Z ⊗ U_X))).hom ≫ (actFunctor A).map (α_ U_Y U_Z U_X).inv :=
    assoc_psi_inv A U_Y U_Z U_X
  have h4 :
      whiskerLeftA A Y (distortionA A X Z) ≫ (psiIso A (U_Y ⊗ (U_Z ⊗ U_X))).hom =
        (psiIso A (U_Y ⊗ (U_X ⊗ U_Z))).hom ≫ (actFunctor A).map (U_Y ◁ distortion U_X U_Z) := by
    rw [whiskerLeftA_eq]
    exact psiIso_whiskerLeft_natural A U_Y (distortion U_X U_Z) (distortion_psi_hom A U_X U_Z)
  have h3 :
      (associatorA A Y X Z).hom ≫ (psiIso A (U_Y ⊗ (U_X ⊗ U_Z))).hom =
        (psiIso A ((U_Y ⊗ U_X) ⊗ U_Z)).hom ≫ (actFunctor A).map (α_ U_Y U_X U_Z).hom :=
    assoc_psi_hom A U_Y U_X U_Z
  have h2 :
      whiskerRightA A (distortionA A X Y) Z ≫ (psiIso A ((U_Y ⊗ U_X) ⊗ U_Z)).hom =
        (psiIso A ((U_X ⊗ U_Y) ⊗ U_Z)).hom ≫
          (actFunctor A).map (distortion U_X U_Y ▷ U_Z) := by
    rw [whiskerRightA_eq]
    exact psiIso_whiskerRight_natural A (distortion U_X U_Y) U_Z (distortion_psi_hom A U_X U_Y)
  have h1 :
      (associatorA A X Y Z).inv ≫ (psiIso A ((U_X ⊗ U_Y) ⊗ U_Z)).hom =
        (psiIso A (U_X ⊗ (U_Y ⊗ U_Z))).hom ≫ (actFunctor A).map (α_ U_X U_Y U_Z).inv :=
    assoc_psi_inv A U_X U_Y U_Z
  have hR := comp5_psi h5 h4 h3 h2 h1
  refine hL.trans (Eq.trans ?_ hR.symm)
  congr 1
  simp only [← (actFunctor A).map_comp, DistortedMonoidalCategory.hexagon_right]

/-- Distorted monoidal structure on `A.carrier` unpacked from a `T_σ`-pseudo-algebra `A`. -/
@[expose, instance_reducible]
noncomputable def pseudoAlgebraDistorted (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    @DistortedMonoidalCategory A.carrier A.carrier.str (pseudoAlgebraMonoidal A) :=
  @DistortedMonoidalCategory.mk A.carrier A.carrier.str (pseudoAlgebraMonoidal A)
    { app := unitDistortionAppA A
      naturality := fun {_ _} f ↦ by dsimp; exact unitDistortionAppA_naturality A f }
    (distortionA A)
    (fun f g ↦ by
      dsimp only [distortionA]
      change tensorHomA A f g ≫ _ = _ ≫ tensorHomA A g f
      dsimp only [tensorHomA]
      rw [← (actFunctor A).map_comp, ← (actFunctor A).map_comp,
        DistortedMonoidalCategory.distortion_naturality])
    (fun X ↦ by exact distortionA_tensorUnit_right A X)
    (fun X ↦ by exact distortionA_tensorUnit_left A X)
    (by exact unitDistortionAppA_tensorUnit A)
    (fun X Y Z ↦ by exact hexagonA_left A X Y Z)
    (fun X Y Z ↦ by exact hexagonA_right A X Y Z)
    (fun X Y ↦ by exact unitDistortionAppA_tensor A X Y)

/-- Unpacks any `T_σ`-pseudo-algebra `A` into a distorted monoidal category `DistMon.{u, u}`. -/
@[expose]
noncomputable def pseudoAlgebraToDistMonObj (A : tsigmaTwoMonad.{u}.PseudoAlgebra) :
    DistMon.{u, u} :=
  @DistMon.mk A.carrier A.carrier.str (pseudoAlgebraMonoidal A) (pseudoAlgebraDistorted A)

end UnpackDistMon

end Papers.arxiv_2511_17544
