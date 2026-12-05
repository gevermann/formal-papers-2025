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

public import PaperLib.CategoryTheory.HigherDimensional.TwoMonad.Basic
public import PaperLib.CategoryTheory.HigherDimensional.TwoMonad.PseudoAlgebra
public import Papers.arxiv_2511_17544.FreeDistorted
public import Papers.arxiv_2511_17544.StrictTwoCategory

/-!
# The Strict 2-Monad `T_σ` and Forward Pseudofunctor into `T_σ`-Pseudo-Algebras

This module assembles the strict `2`-monad `tsigmaTwoMonad : TwoMonad Cat.{u, u}` from the
operations constructed in `Papers.arxiv_2511_17544.FreeDistorted` and constructs the canonical
strict pseudofunctor `distMonToPseudoAlgebra : StrictPseudofunctor DistMon.{u, u}
tsigmaTwoMonad.{u}.PseudoAlgebra`, formalizing the forward functor part of Proposition 6.1
(`\label{prop:Tsigmaalgebras}`, `T1.tex:1077-1084`) of Joaquim Reizi Higuchi, *The Strict
2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`), over standard Lean
axioms. The local equivalence of hom-categories is established in
`Papers.arxiv_2511_17544.TwoMonadLocalEquiv`.

## Main declarations

* `Papers.arxiv_2511_17544.tsigmaEta`,
  `Papers.arxiv_2511_17544.tsigmaMu`,
  `Papers.arxiv_2511_17544.tsigmaTwoMonad`: the strict `2`-monad `T_σ` on `Cat.{u, u}`.
* `Papers.arxiv_2511_17544.distMonToPseudoAlgebraObj`,
  `Papers.arxiv_2511_17544.distMonToPseudoAlgebraMap`,
  `Papers.arxiv_2511_17544.distMonToPseudoAlgebraMap₂`,
  `Papers.arxiv_2511_17544.distMonToPseudoAlgebra`: strict pseudofunctor embedding
  `DistMon.{u, u}` into `tsigmaTwoMonad.{u}.PseudoAlgebra`.
* `Papers.arxiv_2511_17544.strict_unit_coh_iff`,
  `Papers.arxiv_2511_17544.strict_mul_coh_iff`: componentwise coherence characterizations for
  lax morphisms between strict `T_σ`-pseudo-algebras.

## Source correspondence

`T1.tex`, Section 6.1:

* Algebraic `2`-monad `T_σ` on `Cat` (`T1.tex:1068-1075`): `tsigmaEta`, `tsigmaMu`,
  `tsigmaTwoMonad`.
* Proposition 6.1 (`\label{prop:Tsigmaalgebras}`, `T1.tex:1077-1092`), forward strict pseudofunctor
  into `T_σ`-pseudo-algebras: `distMonToPseudoAlgebraObj`, `distMonToPseudoAlgebraMap`,
  `distMonToPseudoAlgebraMap₂`, `distMonToPseudoAlgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17544

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal DistortedMonoidalCategory
open CategoryTheory.Bicategory

universe w₁ v v₁ u u₁

/-! ### 1. Assembly of `tsigmaTwoMonad : TwoMonad Cat.{u, u}` -/

section TwoMonadAssembly

private theorem cat_hom₂_eq_comp_eqToHom {C D : Cat.{u, u}} {F G H K : C ⟶ D}
    {η₁ : F ⟶ G} {η₂ : H ⟶ K} (p : F = H) (q : G = K)
    (h : η₁.toNatTrans = eqToHom congr(($p).toFunctor) ≫ η₂.toNatTrans ≫
      eqToHom congr(($q.symm).toFunctor)) :
    η₁ ≫ eqToHom q = eqToHom p ≫ η₂ := by
  subst p q
  apply Cat.Hom₂.ext
  simpa using h

/-- Unit strict `2`-natural transformation `η : Id_Cat ⟹ T_σ` on `Cat.{u, u}`. -/
@[expose]
noncomputable def tsigmaEta :
    StrictTwoNatTrans (StrictPseudofunctor.id Cat.{u, u}) tsigmaStrictPseudofunctor.{u} where
  app C := (etaFunctor C).toCatHom
  naturality F := Cat.ext (etaFunctor_naturality F.toFunctor)
  naturality₂ {C D F G} θ := by
    apply cat_hom₂_eq_comp_eqToHom
    simp only [tsigmaStrictPseudofunctor_map₂, tsigmaStrictPseudofunctor_map]
    exact etaFunctor_naturality₂ θ.toNatTrans

/-- Multiplication strict `2`-natural transformation `μ : T_σ ∘ T_σ ⟹ T_σ` on `Cat.{u, u}`. -/
@[expose]
noncomputable def tsigmaMu :
    StrictTwoNatTrans (tsigmaStrictPseudofunctor.{u}.comp tsigmaStrictPseudofunctor.{u})
      tsigmaStrictPseudofunctor.{u} where
  app C := (muFunctor C).toCatHom
  naturality F := Cat.ext (muFunctor_naturality F.toFunctor)
  naturality₂ {C D F G} θ := by
    apply cat_hom₂_eq_comp_eqToHom
    simp only [tsigmaStrictPseudofunctor_map₂, tsigmaStrictPseudofunctor_map]
    exact muFunctor_naturality₂ θ.toNatTrans

/-- The strict `2`-monad `T_σ` on `Cat.{u, u}` whose algebras are distorted monoidal
categories (`T1.tex:1068-1075`). -/
@[expose]
noncomputable def tsigmaTwoMonad : CategoryTheory.TwoMonad Cat.{u, u} where
  toFunctor := tsigmaStrictPseudofunctor.{u}
  η := tsigmaEta.{u}
  μ := tsigmaMu.{u}
  unit_left C := Cat.ext (eta_mu_left C)
  unit_right C := Cat.ext (eta_mu_right C)
  mul_assoc C := Cat.ext (mu_assoc C)

@[simp]
theorem tsigmaTwoMonad_toFunctor :
    tsigmaTwoMonad.{u}.toFunctor = tsigmaStrictPseudofunctor.{u} := rfl

@[simp]
theorem tsigmaTwoMonad_obj (C : Cat.{u, u}) :
    tsigmaTwoMonad.{u}.obj C = Cat.of (FreeDistorted C) := rfl

@[simp]
theorem tsigmaTwoMonad_map {C D : Cat.{u, u}} (F : C ⟶ D) :
    tsigmaTwoMonad.{u}.map F = (mapFunctor F.toFunctor).toCatHom := rfl

@[simp]
theorem tsigmaTwoMonad_map₂ {C D : Cat.{u, u}} {F G : C ⟶ D} (θ : F ⟶ G) :
    tsigmaTwoMonad.{u}.map₂ θ = (mapNatTrans θ.toNatTrans).toCatHom₂ := rfl

@[simp]
theorem tsigmaTwoMonad_η_app (C : Cat.{u, u}) :
    tsigmaTwoMonad.{u}.η.app C = (etaFunctor C).toCatHom := rfl

@[simp]
theorem tsigmaTwoMonad_μ_app (C : Cat.{u, u}) :
    tsigmaTwoMonad.{u}.μ.app C = (muFunctor C).toCatHom := rfl

end TwoMonadAssembly

/-! ### 2. Strict Pseudofunctor `DistMon.{u, u} ⥤ᵖ tsigmaTwoMonad.{u}.PseudoAlgebra` -/

section ForwardFunctor

private theorem eq_eqToHom_of_heq_id {E : Type u₁} [Category.{v₁} E] {X Y : E}
    (p : X = Y) {f : X ⟶ Y} (h : HEq f (𝟙 X)) : f = eqToHom p := by
  subst p
  exact (eq_of_heq h).trans (eqToHom_refl X rfl).symm

private theorem lift_id_comp_strict (C : Type u) [Category.{u} C] [MonoidalCategory.{u} C]
    [DistortedMonoidalCategory.{u} C] :
    mapFunctor (FreeDistorted.lift (𝟭 C)) ⋙ FreeDistorted.lift (𝟭 C) =
      muFunctor C ⋙ FreeDistorted.lift (𝟭 C) := by
  have : IsLaxDistorted (mapFunctor (FreeDistorted.lift (𝟭 C)) ⋙ FreeDistorted.lift (𝟭 C)) :=
    { map_unitDistortion := fun Z ↦ by simp [IsLaxDistorted.map_unitDistortion]
      map_distortion := fun X Y ↦ by simp }
  have : IsLaxDistorted (muFunctor C ⋙ FreeDistorted.lift (𝟭 C)) :=
    { map_unitDistortion := fun Z ↦ by simp [IsLaxDistorted.map_unitDistortion]
      map_distortion := fun X Y ↦ by simp }
  have h1 :
      mapFunctor (FreeDistorted.lift (𝟭 C)) ⋙ FreeDistorted.lift (𝟭 C) =
        FreeDistorted.lift (FreeDistorted.lift (𝟭 C)) := by
    have hu :
        (mapFunctor (FreeDistorted.lift (𝟭 C)) ⋙ FreeDistorted.lift (𝟭 C)).obj
            (𝟙_ (FreeDistorted (FreeDistorted C))) =
          𝟙_ C := rfl
    have ht : ∀ U V : FreeDistorted (FreeDistorted C),
        (mapFunctor (FreeDistorted.lift (𝟭 C)) ⋙ FreeDistorted.lift (𝟭 C)).obj (U ⊗ V) =
          (mapFunctor (FreeDistorted.lift (𝟭 C)) ⋙ FreeDistorted.lift (𝟭 C)).obj U ⊗
            (mapFunctor (FreeDistorted.lift (𝟭 C)) ⋙ FreeDistorted.lift (𝟭 C)).obj V :=
      fun _ _ ↦ rfl
    apply lift_unique _ hu ht
      (eq_eqToHom_of_heq_id hu.symm (heq_of_eq (by simp)))
      (fun _ _ ↦ eq_eqToHom_of_heq_id (ht _ _).symm (heq_of_eq (by simp)))
    rw [← Functor.assoc, ← etaFunctor_naturality (FreeDistorted.lift (𝟭 C)), Functor.assoc,
      etaFunctor_comp_lift (𝟭 C), Functor.comp_id]
  have h2 :
      muFunctor C ⋙ FreeDistorted.lift (𝟭 C) =
        FreeDistorted.lift (FreeDistorted.lift (𝟭 C)) := by
    have hu :
        (muFunctor C ⋙ FreeDistorted.lift (𝟭 C)).obj
            (𝟙_ (FreeDistorted (FreeDistorted C))) =
          𝟙_ C := rfl
    have ht : ∀ U V : FreeDistorted (FreeDistorted C),
        (muFunctor C ⋙ FreeDistorted.lift (𝟭 C)).obj (U ⊗ V) =
          (muFunctor C ⋙ FreeDistorted.lift (𝟭 C)).obj U ⊗
            (muFunctor C ⋙ FreeDistorted.lift (𝟭 C)).obj V :=
      fun _ _ ↦ rfl
    apply lift_unique _ hu ht
      (eq_eqToHom_of_heq_id hu.symm (heq_of_eq (by simp)))
      (fun _ _ ↦ eq_eqToHom_of_heq_id (ht _ _).symm (heq_of_eq (by simp)))
    rw [← Functor.assoc, eta_mu_left, Functor.id_comp]
  exact h1.trans h2.symm

/-- Object action of `distMonToPseudoAlgebra`: sends a distorted monoidal category `C` to the
strict `T_σ`-pseudo-algebra `(Cat.of C, FreeDistorted.lift (𝟭 C))`. -/
@[expose]
noncomputable def distMonToPseudoAlgebraObj (C : DistMon.{u, u}) :
    tsigmaTwoMonad.{u}.PseudoAlgebra :=
  TwoMonad.PseudoAlgebra.ofStrict (Cat.of C) (FreeDistorted.lift (𝟭 C)).toCatHom
    (by exact Cat.ext (etaFunctor_comp_lift (𝟭 C)))
    (by exact Cat.ext (lift_id_comp_strict C))

@[simp]
theorem distMonToPseudoAlgebraObj_carrier (C : DistMon.{u, u}) :
    (distMonToPseudoAlgebraObj C).carrier = Cat.of C := rfl

@[simp]
theorem distMonToPseudoAlgebraObj_act (C : DistMon.{u, u}) :
    (distMonToPseudoAlgebraObj C).act = (FreeDistorted.lift (𝟭 C)).toCatHom := rfl

/-- Strict unit law for `distMonToPseudoAlgebraObj C`. -/
theorem distMonToPseudoAlgebraObj_unit_eq_raw (C : DistMon.{u, u}) :
    tsigmaTwoMonad.{u}.η.app (distMonToPseudoAlgebraObj C).carrier ≫
        (distMonToPseudoAlgebraObj C).act =
      𝟙 (distMonToPseudoAlgebraObj C).carrier :=
  Cat.ext (etaFunctor_comp_lift (𝟭 C))

/-- Unit `2`-isomorphism equation for `distMonToPseudoAlgebraObj C`. -/
theorem distMonToPseudoAlgebraObj_unit_eq (C : DistMon.{u, u}) :
    (distMonToPseudoAlgebraObj C).unit =
      eqToIso (distMonToPseudoAlgebraObj_unit_eq_raw C).symm := rfl

/-- Strict multiplication law for `distMonToPseudoAlgebraObj C`. -/
theorem distMonToPseudoAlgebraObj_mul_eq_raw (C : DistMon.{u, u}) :
    tsigmaTwoMonad.{u}.map (distMonToPseudoAlgebraObj C).act ≫
        (distMonToPseudoAlgebraObj C).act =
      tsigmaTwoMonad.{u}.μ.app (distMonToPseudoAlgebraObj C).carrier ≫
        (distMonToPseudoAlgebraObj C).act :=
  Cat.ext (lift_id_comp_strict C)

/-- Multiplication `2`-isomorphism equation for `distMonToPseudoAlgebraObj C`. -/
theorem distMonToPseudoAlgebraObj_mul_eq (C : DistMon.{u, u}) :
    (distMonToPseudoAlgebraObj C).mul =
      eqToIso (distMonToPseudoAlgebraObj_mul_eq_raw C) := rfl

section OneCells

variable {C D : DistMon.{u, u}}

/-- Object-indexed components of the lax compatibility `2`-cell associated with a `σ`-lax
monoidal functor `F : C ⟶ D`. -/
@[expose]
def toPseudoAlgebraLaxApp (F : LaxDistortedFunctor C D) (W : FreeDistorted C) :
    (mapFunctor F.toFunctor ⋙ FreeDistorted.lift (𝟭 D)).obj W ⟶
      (FreeDistorted.lift (𝟭 C) ⋙ F.toFunctor).obj W :=
  FreeDistorted.monoidalRecOn
    (motive := fun W ↦ (mapFunctor F.toFunctor ⋙ FreeDistorted.lift (𝟭 D)).obj W ⟶
      (FreeDistorted.lift (𝟭 C) ⋙ F.toFunctor).obj W) W
    (fun X ↦ 𝟙 (F.obj X))
    F.ε
    (fun U V a b ↦ (a ⊗ₘ b) ≫ F.μ (FreeDistorted.liftObj (𝟭 C) U)
      (FreeDistorted.liftObj (𝟭 C) V))

@[simp]
theorem toPseudoAlgebraLaxApp_of (F : LaxDistortedFunctor C D) (X : C) :
    toPseudoAlgebraLaxApp F (FreeDistorted.of X) = 𝟙 (F.obj X) := rfl

@[simp]
theorem toPseudoAlgebraLaxApp_tensorUnit (F : LaxDistortedFunctor C D) :
    toPseudoAlgebraLaxApp F (𝟙_ (FreeDistorted C)) = F.ε := rfl

@[simp]
theorem toPseudoAlgebraLaxApp_tensor (F : LaxDistortedFunctor C D)
    (U V : FreeDistorted C) :
    toPseudoAlgebraLaxApp F (U ⊗ V) =
      (toPseudoAlgebraLaxApp F U ⊗ₘ toPseudoAlgebraLaxApp F V) ≫
        F.μ ((FreeDistorted.lift (𝟭 C)).obj U) ((FreeDistorted.lift (𝟭 C)).obj V) := rfl

private theorem toPseudoAlgebraLaxNat_raw (F : LaxDistortedFunctor C D)
    {X Y : FreeDistorted C} (f : FreeDistorted.HomRaw C X Y) :
    (mapFunctor F.toFunctor ⋙ FreeDistorted.lift (𝟭 D)).map (FreeDistorted.homMk f) ≫
        toPseudoAlgebraLaxApp F Y =
      toPseudoAlgebraLaxApp F X ≫
        (FreeDistorted.lift (𝟭 C) ⋙ F.toFunctor).map (FreeDistorted.homMk f) := by
  induction f with
  | ofHom g => simp
  | id => simp
  | α_hom U V W =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.mk_α_hom, mapFunctor_obj_tensor, mapFunctor_map_α_hom,
        FreeDistorted.lift_obj_tensor, FreeDistorted.lift_map_α_hom,
        toPseudoAlgebraLaxApp_tensor]
      have hL :
          toPseudoAlgebraLaxApp F U ⊗ₘ
              ((toPseudoAlgebraLaxApp F V ⊗ₘ toPseudoAlgebraLaxApp F W) ≫
                F.μ ((FreeDistorted.lift (𝟭 C)).obj V) ((FreeDistorted.lift (𝟭 C)).obj W)) =
            (toPseudoAlgebraLaxApp F U ⊗ₘ
                toPseudoAlgebraLaxApp F V ⊗ₘ toPseudoAlgebraLaxApp F W) ≫
              (F.obj ((FreeDistorted.lift (𝟭 C)).obj U) ◁
                F.μ ((FreeDistorted.lift (𝟭 C)).obj V) ((FreeDistorted.lift (𝟭 C)).obj W)) := by
        nth_rw 1 [← Category.comp_id (toPseudoAlgebraLaxApp F U)]
        rw [← MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
        rfl
      have hR :
          ((toPseudoAlgebraLaxApp F U ⊗ₘ toPseudoAlgebraLaxApp F V) ≫
              F.μ ((FreeDistorted.lift (𝟭 C)).obj U) ((FreeDistorted.lift (𝟭 C)).obj V)) ⊗ₘ
              toPseudoAlgebraLaxApp F W =
            ((toPseudoAlgebraLaxApp F U ⊗ₘ toPseudoAlgebraLaxApp F V) ⊗ₘ
                toPseudoAlgebraLaxApp F W) ≫
              (F.μ ((FreeDistorted.lift (𝟭 C)).obj U) ((FreeDistorted.lift (𝟭 C)).obj V) ▷
                F.obj ((FreeDistorted.lift (𝟭 C)).obj W)) := by
        nth_rw 1 [← Category.comp_id (toPseudoAlgebraLaxApp F W)]
        rw [← MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_id]
        rfl
      rw [hL, hR, Category.assoc, Category.assoc, ← MonoidalCategory.associator_naturality_assoc]
      dsimp only [Functor.comp_obj]
      rw [← F.associativity]
      simp only [Category.assoc]
  | α_inv U V W =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.mk_α_inv, mapFunctor_obj_tensor, mapFunctor_map_α_inv,
        FreeDistorted.lift_obj_tensor, FreeDistorted.lift_map_α_inv,
        toPseudoAlgebraLaxApp_tensor]
      have hL :
          toPseudoAlgebraLaxApp F U ⊗ₘ
              ((toPseudoAlgebraLaxApp F V ⊗ₘ toPseudoAlgebraLaxApp F W) ≫
                F.μ ((FreeDistorted.lift (𝟭 C)).obj V) ((FreeDistorted.lift (𝟭 C)).obj W)) =
            (toPseudoAlgebraLaxApp F U ⊗ₘ
                toPseudoAlgebraLaxApp F V ⊗ₘ toPseudoAlgebraLaxApp F W) ≫
              (F.obj ((FreeDistorted.lift (𝟭 C)).obj U) ◁
                F.μ ((FreeDistorted.lift (𝟭 C)).obj V) ((FreeDistorted.lift (𝟭 C)).obj W)) := by
        nth_rw 1 [← Category.comp_id (toPseudoAlgebraLaxApp F U)]
        rw [← MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
        rfl
      have hR :
          ((toPseudoAlgebraLaxApp F U ⊗ₘ toPseudoAlgebraLaxApp F V) ≫
              F.μ ((FreeDistorted.lift (𝟭 C)).obj U) ((FreeDistorted.lift (𝟭 C)).obj V)) ⊗ₘ
              toPseudoAlgebraLaxApp F W =
            ((toPseudoAlgebraLaxApp F U ⊗ₘ toPseudoAlgebraLaxApp F V) ⊗ₘ
                toPseudoAlgebraLaxApp F W) ≫
              (F.μ ((FreeDistorted.lift (𝟭 C)).obj U) ((FreeDistorted.lift (𝟭 C)).obj V) ▷
                F.obj ((FreeDistorted.lift (𝟭 C)).obj W)) := by
        nth_rw 1 [← Category.comp_id (toPseudoAlgebraLaxApp F W)]
        rw [← MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_id]
        rfl
      rw [hL, hR, Category.assoc, Category.assoc,
        ← MonoidalCategory.associator_inv_naturality_assoc]
      dsimp only [Functor.comp_obj]
      simp only [Category.assoc]
      rw [← F.associativity_inv]
  | l_hom U =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.unit_eq_unit, FreeDistorted.mk_l_hom, mapFunctor_obj_tensor,
        mapFunctor_obj_tensorUnit, mapFunctor_map_l_hom, FreeDistorted.lift_obj_tensor,
        FreeDistorted.lift_obj_tensorUnit, FreeDistorted.lift_map_l_hom,
        toPseudoAlgebraLaxApp_tensor, toPseudoAlgebraLaxApp_tensorUnit]
      have hten :
          F.ε ⊗ₘ toPseudoAlgebraLaxApp F U =
            (𝟙_ D ◁ toPseudoAlgebraLaxApp F U) ≫
              (F.ε ▷ F.obj ((FreeDistorted.lift (𝟭 C)).obj U)) := by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id,
          MonoidalCategory.tensorHom_comp_tensorHom]
        erw [Category.id_comp, Category.comp_id]
      rw [hten, Category.assoc, Category.assoc, ← F.left_unitality,
        MonoidalCategory.leftUnitor_naturality]
      rfl
  | l_inv U =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.unit_eq_unit, FreeDistorted.mk_l_inv, mapFunctor_obj_tensor,
        mapFunctor_obj_tensorUnit, mapFunctor_map_l_inv, FreeDistorted.lift_obj_tensor,
        FreeDistorted.lift_obj_tensorUnit, FreeDistorted.lift_map_l_inv,
        toPseudoAlgebraLaxApp_tensor, toPseudoAlgebraLaxApp_tensorUnit]
      have hten :
          F.ε ⊗ₘ toPseudoAlgebraLaxApp F U =
            (𝟙_ D ◁ toPseudoAlgebraLaxApp F U) ≫
              (F.ε ▷ F.obj ((FreeDistorted.lift (𝟭 C)).obj U)) := by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id,
          MonoidalCategory.tensorHom_comp_tensorHom]
        erw [Category.id_comp, Category.comp_id]
      have hlu :
          F.ε ▷ F.obj ((FreeDistorted.lift (𝟭 C)).obj U) ≫
              F.μ (𝟙_ C) ((FreeDistorted.lift (𝟭 C)).obj U) =
            (λ_ (F.obj ((FreeDistorted.lift (𝟭 C)).obj U))).hom ≫
              F.map (λ_ ((FreeDistorted.lift (𝟭 C)).obj U)).inv := by
        have h := congrArg (· ≫ F.map (λ_ ((FreeDistorted.lift (𝟭 C)).obj U)).inv)
          (F.left_unitality ((FreeDistorted.lift (𝟭 C)).obj U))
        rw [Category.assoc, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
          Category.comp_id] at h
        exact h.symm
      have hnat := (MonoidalCategory.leftUnitor_inv_naturality (toPseudoAlgebraLaxApp F U)).symm
      dsimp only [Functor.comp_obj] at hnat
      rw [hten, Category.assoc, hlu, ← Category.assoc, hnat, Category.assoc, Iso.inv_hom_id_assoc]
  | ρ_hom U =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.unit_eq_unit, FreeDistorted.mk_ρ_hom, mapFunctor_obj_tensor,
        mapFunctor_obj_tensorUnit, mapFunctor_map_ρ_hom, FreeDistorted.lift_obj_tensor,
        FreeDistorted.lift_obj_tensorUnit, FreeDistorted.lift_map_ρ_hom,
        toPseudoAlgebraLaxApp_tensor, toPseudoAlgebraLaxApp_tensorUnit]
      have hten :
          toPseudoAlgebraLaxApp F U ⊗ₘ F.ε =
            (toPseudoAlgebraLaxApp F U ▷ 𝟙_ D) ≫
              (F.obj ((FreeDistorted.lift (𝟭 C)).obj U) ◁ F.ε) := by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom]
        erw [Category.comp_id, Category.id_comp]
      rw [hten, Category.assoc, Category.assoc, ← F.right_unitality,
        MonoidalCategory.rightUnitor_naturality]
      rfl
  | ρ_inv U =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.unit_eq_unit, FreeDistorted.mk_ρ_inv, mapFunctor_obj_tensor,
        mapFunctor_obj_tensorUnit, mapFunctor_map_ρ_inv, FreeDistorted.lift_obj_tensor,
        FreeDistorted.lift_obj_tensorUnit, FreeDistorted.lift_map_ρ_inv,
        toPseudoAlgebraLaxApp_tensor, toPseudoAlgebraLaxApp_tensorUnit]
      have hten :
          toPseudoAlgebraLaxApp F U ⊗ₘ F.ε =
            (toPseudoAlgebraLaxApp F U ▷ 𝟙_ D) ≫
              (F.obj ((FreeDistorted.lift (𝟭 C)).obj U) ◁ F.ε) := by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom]
        erw [Category.comp_id, Category.id_comp]
      have hru :
          F.obj ((FreeDistorted.lift (𝟭 C)).obj U) ◁ F.ε ≫
              F.μ ((FreeDistorted.lift (𝟭 C)).obj U) (𝟙_ C) =
            (ρ_ (F.obj ((FreeDistorted.lift (𝟭 C)).obj U))).hom ≫
              F.map (ρ_ ((FreeDistorted.lift (𝟭 C)).obj U)).inv := by
        have h := congrArg (· ≫ F.map (ρ_ ((FreeDistorted.lift (𝟭 C)).obj U)).inv)
          (F.right_unitality ((FreeDistorted.lift (𝟭 C)).obj U))
        rw [Category.assoc, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
          Category.comp_id] at h
        exact h.symm
      have hnat := (MonoidalCategory.rightUnitor_inv_naturality (toPseudoAlgebraLaxApp F U)).symm
      dsimp only [Functor.comp_obj] at hnat
      rw [hten, Category.assoc, hru, ← Category.assoc, hnat, Category.assoc, Iso.inv_hom_id_assoc]
  | unitDist U =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.mk_unitDist,
        mapFunctor_map_unitDistortion, FreeDistorted.lift_map_unitDistortion,
        F.map_unitDistortion]
      exact (DistortedMonoidalCategory.unitDistortion_naturality _).symm
  | dist U V =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.mk_dist, mapFunctor_obj_tensor, mapFunctor_map_distortion,
        FreeDistorted.lift_obj_tensor, FreeDistorted.lift_map_distortion,
        toPseudoAlgebraLaxApp_tensor]
      rw [Category.assoc, F.map_distortion, ← Category.assoc, ← Category.assoc,
        DistortedMonoidalCategory.distortion_naturality]
  | comp f g ihf ihg =>
      simp only [FreeDistorted.mk_comp, Functor.comp_map, Functor.map_comp, Category.assoc]
      have hihf :
          (FreeDistorted.lift (𝟭 D)).map ((mapFunctor F.toFunctor).map (FreeDistorted.homMk f)) ≫
              toPseudoAlgebraLaxApp F _ =
            toPseudoAlgebraLaxApp F _ ≫
              F.map ((FreeDistorted.lift (𝟭 C)).map (FreeDistorted.homMk f)) := ihf
      have hihg :
          (FreeDistorted.lift (𝟭 D)).map ((mapFunctor F.toFunctor).map (FreeDistorted.homMk g)) ≫
              toPseudoAlgebraLaxApp F _ =
            toPseudoAlgebraLaxApp F _ ≫
              F.map ((FreeDistorted.lift (𝟭 C)).map (FreeDistorted.homMk g)) := ihg
      rw [hihg, reassoc_of% hihf]
  | @whiskerLeft X Y₁ Y₂ f ih =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.mk_whiskerLeft, mapFunctor_obj_tensor, mapFunctor_map_whiskerLeft,
        FreeDistorted.lift_obj_tensor, FreeDistorted.lift_map_whiskerLeft,
        toPseudoAlgebraLaxApp_tensor]
      dsimp only [Functor.comp_obj, Functor.comp_map] at ih
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.id_comp, ih]
      nth_rw 1 [← Category.comp_id (toPseudoAlgebraLaxApp F X)]
      rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
        MonoidalCategory.id_tensorHom, Category.assoc]
      erw [F.μ_natural_right]
  | @whiskerRight X₁ X₂ f Y ih =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.mk_whiskerRight, mapFunctor_obj_tensor, mapFunctor_map_whiskerRight,
        FreeDistorted.lift_obj_tensor, FreeDistorted.lift_map_whiskerRight,
        toPseudoAlgebraLaxApp_tensor]
      dsimp only [Functor.comp_obj, Functor.comp_map] at ih
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.id_comp, ih]
      nth_rw 1 [← Category.comp_id (toPseudoAlgebraLaxApp F Y)]
      rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
        MonoidalCategory.tensorHom_id, Category.assoc]
      erw [F.μ_natural_left]
  | @tensor W X Y Z f g ihf ihg =>
      simp only [Functor.comp_obj, Functor.comp_map, FreeDistorted.tensor_eq_tensor,
        FreeDistorted.mk_tensor, mapFunctor_obj_tensor, mapFunctor_map_tensor,
        FreeDistorted.lift_obj_tensor, FreeDistorted.lift_map_tensor,
        toPseudoAlgebraLaxApp_tensor]
      dsimp only [Functor.comp_obj, Functor.comp_map] at ihf ihg
      rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, ihf, ihg,
        ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
        F.μ_natural]

/-- Lax compatibility natural transformation `T_σ(F) ⋙ a_D ⟶ a_C ⋙ F` induced by `F`. -/
@[expose]
def toPseudoAlgebraLaxNatTrans (F : LaxDistortedFunctor C D) :
    mapFunctor F.toFunctor ⋙ FreeDistorted.lift (𝟭 D) ⟶
      FreeDistorted.lift (𝟭 C) ⋙ F.toFunctor where
  app := toPseudoAlgebraLaxApp F
  naturality := by rintro _ _ ⟨f⟩; exact toPseudoAlgebraLaxNat_raw F f

private theorem heq_eqToHom_id {E : Type u₁} [Category.{v₁} E] {a b c : E}
    (p : a = b) (hc : a = c) : HEq (eqToHom p) (𝟙 c) := by
  subst p hc; rfl

private theorem id_heq_id {E : Type u₁} [Category.{v₁} E] {x y : E} (h : x = y) :
    HEq (𝟙 x) (𝟙 y) := by
  subst h; rfl

private theorem heq_eqToHom_left {E : Type u₁} [Category.{v₁} E] {a b c d e : E}
    {f : b ⟶ c} {g : d ⟶ e} (p : a = b) (h : HEq f g) : HEq (eqToHom p ≫ f) g :=
  (eqToHom_comp_heq f p).trans h

private theorem heq_eqToHom_right {E : Type u₁} [Category.{v₁} E] {a b c d e : E}
    {f : a ⟶ b} {g : d ⟶ e} (p : b = c) (h : HEq f g) : HEq (f ≫ eqToHom p) g :=
  (comp_eqToHom_heq f p).trans h

private theorem heq_eqToHom_left_target {E : Type u₁} [Category.{v₁} E] {a b c d e : E}
    {f : a ⟶ b} {g : d ⟶ e} (p : c = d) (h : HEq f g) : HEq f (eqToHom p ≫ g) :=
  h.trans (eqToHom_comp_heq g p).symm

private theorem heq_comp_eqToHom_id_left {E : Type u₁} [Category.{v₁} E]
    {a b c d : E} {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {x y : E} {g' : x ⟶ y}
    (hab : a = b) (hx : a = x) (hd : d = y) (hf : HEq f (𝟙 a)) (hg : HEq g g') :
    HEq (f ≫ eqToHom p ≫ g) g' := by
  subst p hab hx hd
  rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, Category.id_comp, eq_of_heq hg]

private theorem heq_comp_eqToHom_id_right {E : Type u₁} [Category.{v₁} E]
    {a b c d : E} {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {x y : E} {f' : x ⟶ y}
    (ha : a = x) (hb : b = y) (hcd : c = d) (hf : HEq f f') (hg : HEq g (𝟙 c)) :
    HEq (f ≫ eqToHom p ≫ g) f' := by
  subst p ha hb hcd
  rw [eqToHom_refl, Category.id_comp, eq_of_heq hg, Category.comp_id, eq_of_heq hf]

private theorem heq_comp_eqToHom_ids {E : Type u₁} [Category.{v₁} E]
    {a b c d x : E} {f : a ⟶ b} (p : b = c) {g : c ⟶ d}
    (hx : a = x) (hab : a = b) (hcd : c = d) (hf : HEq f (𝟙 a)) (hg : HEq g (𝟙 c)) :
    HEq (f ≫ eqToHom p ≫ g) (𝟙 x) := by
  subst hx hab p hcd
  rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, eq_of_heq hg, Category.id_comp]

private theorem heq_whiskerLeft_eqToIso_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h) (p : g = h) (he : e = eqToIso p) :
    HEq (f ◁ e.hom) (𝟙 (f ≫ g)) := by
  subst he p
  simp [Bicategory.whiskerLeft_id]

private theorem heq_eqToIso_whiskerRight_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {a b c : B} {f g : a ⟶ b} (e : f ≅ g) (p : f = g) (he : e = eqToIso p) (h : b ⟶ c) :
    HEq (e.hom ▷ h) (𝟙 (f ≫ h)) := by
  subst he p
  simp [Bicategory.id_whiskerRight]

private theorem cat_hom₂_app_heq {A B : Cat.{u, u}} {F₁ G₁ F₂ G₂ : A ⟶ B}
    {η₁ : F₁ ⟶ G₁} {η₂ : F₂ ⟶ G₂} (hF : F₁ = F₂) (hG : G₁ = G₂)
    (h : HEq η₁ η₂) (X : A) :
    HEq (η₁.toNatTrans.app X) (η₂.toNatTrans.app X) := by
  subst hF hG; cases h; rfl

/-- Pointwise heterogeneous equality criterion for `2`-cells in `Cat.{u, u}`. -/
theorem cat_hom₂_heq_of_app {A B : Cat.{u, u}} {F₁ G₁ F₂ G₂ : A ⟶ B}
    (η₁ : F₁ ⟶ G₁) (η₂ : F₂ ⟶ G₂) (hF : F₁ = F₂) (hG : G₁ = G₂)
    (happ : ∀ X : A, HEq (η₁.toNatTrans.app X) (η₂.toNatTrans.app X)) :
    HEq η₁ η₂ := by
  subst hF hG
  refine heq_of_eq (Cat.Hom₂.ext ?_)
  ext X
  exact eq_of_heq (happ X)

/-- Componentwise characterization of the unit coherence condition `unit_coh` for lax morphisms
between strict `T_σ`-pseudo-algebras. -/
theorem strict_unit_coh_iff (A B : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (f : A.carrier ⟶ B.carrier) (lax : tsigmaTwoMonad.{u}.map f ≫ B.act ⟶ A.act ≫ f)
    (hA : tsigmaTwoMonad.{u}.η.app A.carrier ≫ A.act = 𝟙 A.carrier)
    (hB : tsigmaTwoMonad.{u}.η.app B.carrier ≫ B.act = 𝟙 B.carrier)
    (pA : A.unit = eqToIso hA.symm) (pB : B.unit = eqToIso hB.symm) :
    (eqToHom (Bicategory.Strict.comp_id f).symm ≫
        f ◁ B.unit.hom ≫
        eqToHom (((Bicategory.Strict.assoc f (tsigmaTwoMonad.{u}.η.app B.carrier)
            B.act).symm.trans
          (congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.eta_naturality f))).trans
          (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.η.app A.carrier)
            (tsigmaTwoMonad.{u}.map f) B.act)) ≫
        tsigmaTwoMonad.{u}.η.app A.carrier ◁ lax =
      eqToHom (Bicategory.Strict.id_comp f).symm ≫
        A.unit.hom ▷ f ≫
        eqToHom (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.η.app A.carrier) A.act f)) ↔
      ∀ X : A.carrier,
        HEq (lax.toNatTrans.app ((tsigmaTwoMonad.{u}.η.app A.carrier).toFunctor.obj X))
          (𝟙 (f.toFunctor.obj X)) := by
  have hF : tsigmaTwoMonad.{u}.η.app A.carrier ≫ tsigmaTwoMonad.{u}.map f ≫ B.act = f :=
    (Bicategory.Strict.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.eta_naturality f).symm).trans <|
      (Bicategory.Strict.assoc _ _ _).trans <|
      (congrArg (f ≫ ·) hB).trans (Bicategory.Strict.comp_id f)
  have hG : tsigmaTwoMonad.{u}.η.app A.carrier ≫ A.act ≫ f = f :=
    (Bicategory.Strict.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ f) hA).trans (Bicategory.Strict.id_comp f)
  have hL :
      HEq (eqToHom (Bicategory.Strict.comp_id f).symm ≫
          f ◁ B.unit.hom ≫
          eqToHom (((Bicategory.Strict.assoc f (tsigmaTwoMonad.{u}.η.app B.carrier)
              B.act).symm.trans
            (congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.eta_naturality f))).trans
            (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.η.app A.carrier)
              (tsigmaTwoMonad.{u}.map f) B.act)) ≫
          tsigmaTwoMonad.{u}.η.app A.carrier ◁ lax)
        (tsigmaTwoMonad.{u}.η.app A.carrier ◁ lax) :=
    heq_eqToHom_left _ (heq_comp_eqToHom_id_left _ (congrArg (f ≫ ·) hB.symm)
      ((Bicategory.Strict.comp_id f).symm.trans hF.symm) rfl
      (heq_whiskerLeft_eqToIso_hom f B.unit hB.symm pB) HEq.rfl)
  have hR :
      HEq (eqToHom (Bicategory.Strict.id_comp f).symm ≫
          A.unit.hom ▷ f ≫
          eqToHom (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.η.app A.carrier) A.act f))
        (𝟙 f) :=
    heq_eqToHom_left _ (heq_eqToHom_right _
      ((heq_eqToIso_whiskerRight_hom A.unit hA.symm pA f).trans
        (id_heq_id (Bicategory.Strict.id_comp f))))
  constructor
  · intro heq X
    have hcore : HEq (tsigmaTwoMonad.{u}.η.app A.carrier ◁ lax) (𝟙 f) :=
      (hL.symm.trans (heq_of_eq heq)).trans hR
    have happ := cat_hom₂_app_heq hF hG hcore X
    have hwL :
        (tsigmaTwoMonad.{u}.η.app A.carrier ◁ lax).toNatTrans.app X =
          lax.toNatTrans.app ((tsigmaTwoMonad.{u}.η.app A.carrier).toFunctor.obj X) :=
      Cat.whiskerLeft_app (C := A.carrier) (D := tsigmaTwoMonad.{u}.obj A.carrier)
        (E := B.carrier) (tsigmaTwoMonad.{u}.η.app A.carrier) lax X
    have hid := Cat.Hom₂.id_app f X
    rwa [hwL, hid] at happ
  · intro happ
    refine eq_of_heq (hL.trans ((cat_hom₂_heq_of_app _ (𝟙 f) hF hG fun X ↦ ?_).trans hR.symm))
    have hwL :
        (tsigmaTwoMonad.{u}.η.app A.carrier ◁ lax).toNatTrans.app X =
          lax.toNatTrans.app ((tsigmaTwoMonad.{u}.η.app A.carrier).toFunctor.obj X) :=
      Cat.whiskerLeft_app (C := A.carrier) (D := tsigmaTwoMonad.{u}.obj A.carrier)
        (E := B.carrier) (tsigmaTwoMonad.{u}.η.app A.carrier) lax X
    have hid := Cat.Hom₂.id_app f X
    rw [hwL, hid]
    exact happ X

/-- Componentwise characterization of the multiplication coherence condition `mul_coh` for lax
morphisms between strict `T_σ`-pseudo-algebras. -/
theorem strict_mul_coh_iff (A B : tsigmaTwoMonad.{u}.PseudoAlgebra)
    (f : A.carrier ⟶ B.carrier) (lax : tsigmaTwoMonad.{u}.map f ≫ B.act ⟶ A.act ≫ f)
    (hMulA : tsigmaTwoMonad.{u}.map A.act ≫ A.act = tsigmaTwoMonad.{u}.μ.app A.carrier ≫ A.act)
    (hMulB : tsigmaTwoMonad.{u}.map B.act ≫ B.act = tsigmaTwoMonad.{u}.μ.app B.carrier ≫ B.act)
    (pA : A.mul = eqToIso hMulA) (pB : B.mul = eqToIso hMulB) :
    (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f) ◁ B.mul.hom ≫
        eqToHom (((Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f))
            (tsigmaTwoMonad.{u}.μ.app B.carrier) B.act).symm.trans
          (congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.mu_naturality f))).trans
          (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.μ.app A.carrier)
            (tsigmaTwoMonad.{u}.map f) B.act)) ≫
        tsigmaTwoMonad.{u}.μ.app A.carrier ◁ lax =
      eqToHom ((Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f))
            (tsigmaTwoMonad.{u}.map B.act) B.act).symm.trans
          (congrArg (· ≫ B.act)
            (tsigmaTwoMonad.{u}.map_comp (tsigmaTwoMonad.{u}.map f) B.act).symm)) ≫
        tsigmaTwoMonad.{u}.map₂ lax ▷ B.act ≫
        eqToHom ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
          (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
            (tsigmaTwoMonad.{u}.map f) B.act)) ≫
        tsigmaTwoMonad.{u}.map A.act ◁ lax ≫
        eqToHom (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act) A.act f).symm ≫
        A.mul.hom ▷ f ≫
        eqToHom (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.μ.app A.carrier) A.act f)) ↔
      ∀ W : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier),
        HEq (lax.toNatTrans.app ((tsigmaTwoMonad.{u}.μ.app A.carrier).toFunctor.obj W))
          (B.act.toFunctor.map ((tsigmaTwoMonad.{u}.map₂ lax).toNatTrans.app W) ≫
            eqToHom (congrArg
              (fun H : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶ B.carrier ↦
                H.toFunctor.obj W)
              ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
                (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
                  (tsigmaTwoMonad.{u}.map f) B.act))) ≫
            lax.toNatTrans.app ((tsigmaTwoMonad.{u}.map A.act).toFunctor.obj W)) := by
  have hF :
      tsigmaTwoMonad.{u}.μ.app A.carrier ≫ tsigmaTwoMonad.{u}.map f ≫ B.act =
        tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f ≫ B.act) ≫ B.act :=
    (Bicategory.Strict.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.mu_naturality f).symm).trans <|
      (Bicategory.Strict.assoc _ _ _).trans <|
      (congrArg (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f) ≫ ·) hMulB.symm).trans <|
      (Bicategory.Strict.assoc _ _ _).symm.trans
        (congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp (tsigmaTwoMonad.{u}.map f) B.act).symm)
  have hG :
      tsigmaTwoMonad.{u}.μ.app A.carrier ≫ A.act ≫ f =
        tsigmaTwoMonad.{u}.map A.act ≫ A.act ≫ f :=
    (Bicategory.Strict.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ f) hMulA.symm).trans (Bicategory.Strict.assoc _ _ _)
  have hL :
      HEq (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f) ◁ B.mul.hom ≫
          eqToHom (((Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f))
              (tsigmaTwoMonad.{u}.μ.app B.carrier) B.act).symm.trans
            (congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.mu_naturality f))).trans
            (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.μ.app A.carrier)
              (tsigmaTwoMonad.{u}.map f) B.act)) ≫
          tsigmaTwoMonad.{u}.μ.app A.carrier ◁ lax)
        (tsigmaTwoMonad.{u}.μ.app A.carrier ◁ lax) :=
    heq_comp_eqToHom_id_left _ (congrArg _ hMulB)
      ((congrArg (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f) ≫ ·) hMulB).trans <|
        (Bicategory.Strict.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.mu_naturality f)).trans
        (Bicategory.Strict.assoc _ _ _))
      rfl (heq_whiskerLeft_eqToIso_hom _ B.mul hMulB pB) HEq.rfl
  have hR :
      HEq (eqToHom ((Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map (tsigmaTwoMonad.{u}.map f))
              (tsigmaTwoMonad.{u}.map B.act) B.act).symm.trans
            (congrArg (· ≫ B.act)
              (tsigmaTwoMonad.{u}.map_comp (tsigmaTwoMonad.{u}.map f) B.act).symm)) ≫
          tsigmaTwoMonad.{u}.map₂ lax ▷ B.act ≫
          eqToHom ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
            (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
              (tsigmaTwoMonad.{u}.map f) B.act)) ≫
          tsigmaTwoMonad.{u}.map A.act ◁ lax ≫
          eqToHom (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act) A.act f).symm ≫
          A.mul.hom ▷ f ≫
          eqToHom (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.μ.app A.carrier) A.act f))
        (tsigmaTwoMonad.{u}.map₂ lax ▷ B.act ≫
          eqToHom ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
            (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
              (tsigmaTwoMonad.{u}.map f) B.act)) ≫
          tsigmaTwoMonad.{u}.map A.act ◁ lax) := by
    refine heq_eqToHom_left _ ?_
    refine heq_comp rfl rfl hG HEq.rfl (heq_eqToHom_left _ (heq_eqToHom_left_target _ ?_))
    exact heq_comp_eqToHom_id_right _ rfl rfl
      ((congrArg (· ≫ f) hMulA).trans (Bicategory.Strict.assoc _ _ _)) HEq.rfl
      (heq_eqToHom_right _ (heq_eqToIso_whiskerRight_hom A.mul hMulA pA f))
  have hLapp : ∀ W : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier),
      (tsigmaTwoMonad.{u}.μ.app A.carrier ◁ lax).toNatTrans.app W =
        lax.toNatTrans.app ((tsigmaTwoMonad.{u}.μ.app A.carrier).toFunctor.obj W) := fun W ↦
    Cat.whiskerLeft_app (C := tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier))
      (D := tsigmaTwoMonad.{u}.obj A.carrier) (E := B.carrier)
      (tsigmaTwoMonad.{u}.μ.app A.carrier) lax W
  have hRapp : ∀ W : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier),
      (tsigmaTwoMonad.{u}.map₂ lax ▷ B.act ≫
          eqToHom ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
            (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
              (tsigmaTwoMonad.{u}.map f) B.act)) ≫
          tsigmaTwoMonad.{u}.map A.act ◁ lax).toNatTrans.app W =
        B.act.toFunctor.map ((tsigmaTwoMonad.{u}.map₂ lax).toNatTrans.app W) ≫
          eqToHom (congrArg
            (fun H : tsigmaTwoMonad.{u}.obj (tsigmaTwoMonad.{u}.obj A.carrier) ⟶ B.carrier ↦
              H.toFunctor.obj W)
            ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
              (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
                (tsigmaTwoMonad.{u}.map f) B.act))) ≫
          lax.toNatTrans.app ((tsigmaTwoMonad.{u}.map A.act).toFunctor.obj W) := by
    intro W
    have hc1 := Cat.Hom₂.comp_app
      (tsigmaTwoMonad.{u}.map₂ lax ▷ B.act)
      (eqToHom ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
          (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
            (tsigmaTwoMonad.{u}.map f) B.act)) ≫
        tsigmaTwoMonad.{u}.map A.act ◁ lax) W
    have hc2 := Cat.Hom₂.comp_app
      (eqToHom ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
          (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
            (tsigmaTwoMonad.{u}.map f) B.act)))
      (tsigmaTwoMonad.{u}.map A.act ◁ lax) W
    have hwR := Cat.whiskerRight_app B.act (tsigmaTwoMonad.{u}.map₂ lax) W
    have heq0 := Cat.eqToHom_app _ _
      ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
        (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
          (tsigmaTwoMonad.{u}.map f) B.act)) W
    have hwL := Cat.whiskerLeft_app (tsigmaTwoMonad.{u}.map A.act) lax W
    rw [hc1, hc2, hwR, heq0, hwL]
  constructor
  · intro heq W
    have hcore : HEq (tsigmaTwoMonad.{u}.μ.app A.carrier ◁ lax)
        (tsigmaTwoMonad.{u}.map₂ lax ▷ B.act ≫
          eqToHom ((congrArg (· ≫ B.act) (tsigmaTwoMonad.{u}.map_comp A.act f)).trans
            (Bicategory.Strict.assoc (tsigmaTwoMonad.{u}.map A.act)
              (tsigmaTwoMonad.{u}.map f) B.act)) ≫
          tsigmaTwoMonad.{u}.map A.act ◁ lax) :=
      (hL.symm.trans (heq_of_eq heq)).trans hR
    have happ := cat_hom₂_app_heq hF hG hcore W
    rwa [hLapp W, hRapp W] at happ
  · intro happ
    refine eq_of_heq (hL.trans ((cat_hom₂_heq_of_app _ _ hF hG fun W ↦ ?_).trans hR.symm))
    rw [hLapp W, hRapp W]
    exact happ W

/-- Heterogeneous congruence for `(u₁ ⊗ₘ u₂) ≫ m` across equal object endpoints. -/
theorem heq_tensorHom_comp_mu {E : Type u₁} [Category.{v₁} E] [MonoidalCategory.{v₁} E]
    {a₁ a₁' a₂ a₂' b₁ b₂ b₁' b₂' z z' : E}
    {u₁ : a₁ ⟶ b₁} {v₁ : a₁' ⟶ b₁'}
    {u₂ : a₂ ⟶ b₂} {v₂ : a₂' ⟶ b₂'}
    (ha₁ : a₁ = a₁') (ha₂ : a₂ = a₂')
    (hb₁ : b₁ = b₁') (hb₂ : b₂ = b₂') (hz : z = z')
    (hu : HEq u₁ v₁) (hv : HEq u₂ v₂)
    (m : b₁ ⊗ b₂ ⟶ z) (m' : b₁' ⊗ b₂' ⟶ z') (hm : HEq m m') :
    HEq ((u₁ ⊗ₘ u₂) ≫ m) ((v₁ ⊗ₘ v₂) ≫ m') := by
  subst ha₁ ha₂ hb₁ hb₂ hz
  rw [eq_of_heq hu, eq_of_heq hv, eq_of_heq hm]

@[reassoc]
private theorem tensorHom_comp_eqToHom_comp_tensorHom {E : Type u₁} [Category.{v₁} E]
    [MonoidalCategory.{v₁} E] {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : E}
    (p : b₁ ⊗ b₂ = c₁ ⊗ c₂) (p₁ : b₁ = c₁) (p₂ : b₂ = c₂)
    (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂) (g₁ : c₁ ⟶ d₁) (g₂ : c₂ ⟶ d₂) :
    (f₁ ⊗ₘ f₂) ≫ eqToHom p ≫ (g₁ ⊗ₘ g₂) =
      (f₁ ≫ eqToHom p₁ ≫ g₁) ⊗ₘ (f₂ ≫ eqToHom p₂ ≫ g₂) := by
  subst p₁ p₂
  simp [MonoidalCategory.tensorHom_comp_tensorHom]

private theorem laxDistortedFunctor_mu_heq {C D : DistMon.{u, u}} (F : LaxDistortedFunctor C D)
    {x₁ x₂ y₁ y₂ : C} (hx : x₁ = y₁) (hy : x₂ = y₂) :
    HEq (F.μ x₁ x₂) (F.μ y₁ y₂) := by
  subst hx hy; rfl

private theorem lift_map_mu_obj {C D : DistMon.{u, u}} (F : LaxDistortedFunctor C D)
    (Z : FreeDistorted (FreeDistorted C)) :
    (FreeDistorted.lift (𝟭 D)).obj ((mapFunctor F.toFunctor).obj ((muFunctor C).obj Z)) =
      (FreeDistorted.lift (𝟭 D)).obj
        ((mapFunctor (mapFunctor F.toFunctor ⋙ FreeDistorted.lift (𝟭 D))).obj Z) := by
  induction Z using FreeDistorted.induction with
  | of X => rfl
  | unit => rfl
  | tensor U V hU hV =>
      simp only [FreeDistorted.tensor_eq_tensor, muFunctor_obj_tensor, mapFunctor_obj_tensor,
        FreeDistorted.lift_obj_tensor]
      rw [hU, hV]

private theorem toPseudoAlgebraLax_mul_app {C D : DistMon.{u, u}} (F : LaxDistortedFunctor C D)
    (W : FreeDistorted (FreeDistorted C))
    (hp :
      (FreeDistorted.lift (𝟭 D.carrier)).obj
          ((mapFunctor (FreeDistorted.lift (𝟭 C.carrier) ⋙ F.toFunctor)).obj W) =
        (FreeDistorted.lift (𝟭 D.carrier)).obj
          ((mapFunctor F.toFunctor).obj ((mapFunctor (FreeDistorted.lift (𝟭 C.carrier))).obj W))) :
    HEq (toPseudoAlgebraLaxApp F ((muFunctor C).obj W))
      ((FreeDistorted.lift (𝟭 D)).map ((mapNatTrans (toPseudoAlgebraLaxNatTrans F)).app W) ≫
        eqToHom hp ≫
        toPseudoAlgebraLaxApp F ((mapFunctor (FreeDistorted.lift (𝟭 C))).obj W)) := by
  induction W using FreeDistorted.induction with
  | of X =>
      simp only [muFunctor_obj_of, mapNatTrans_app_of, FreeDistorted.lift_map_ofHom,
        mapFunctor_obj_of, toPseudoAlgebraLaxApp_of]
      change HEq (toPseudoAlgebraLaxApp F X)
        (toPseudoAlgebraLaxApp F X ≫ eqToHom hp ≫ 𝟙 (F.obj ((FreeDistorted.lift (𝟭 C)).obj X)))
      exact (heq_comp_eqToHom_id_right _ rfl rfl rfl HEq.rfl HEq.rfl).symm
  | unit =>
      simp only [muFunctor_obj_tensorUnit, FreeDistorted.unit_eq_unit, mapNatTrans_app_tensorUnit,
        mapFunctor_obj_tensorUnit, toPseudoAlgebraLaxApp_tensorUnit]
      have hid :
          (FreeDistorted.lift (𝟭 D.carrier)).map (𝟙 (𝟙_ (FreeDistorted D.carrier))) =
            𝟙 (𝟙_ D.carrier) :=
        (FreeDistorted.lift (𝟭 D.carrier)).map_id _
      exact (heq_comp_eqToHom_id_left _ rfl rfl rfl (heq_of_eq hid) HEq.rfl).symm
  | tensor U V hU hV =>
      have hsub1 :
          (FreeDistorted.lift (𝟭 C)).obj ((muFunctor C).obj U) =
            (FreeDistorted.lift (𝟭 C)).obj ((mapFunctor (FreeDistorted.lift (𝟭 C))).obj U) :=
        Functor.congr_obj (lift_id_comp_strict C).symm U
      have hsub2 :
          (FreeDistorted.lift (𝟭 C)).obj ((muFunctor C).obj V) =
            (FreeDistorted.lift (𝟭 C)).obj ((mapFunctor (FreeDistorted.lift (𝟭 C))).obj V) :=
        Functor.congr_obj (lift_id_comp_strict C).symm V
      have hp1 :
          (FreeDistorted.lift (𝟭 D.carrier)).obj
              ((mapFunctor (FreeDistorted.lift (𝟭 C.carrier) ⋙ F.toFunctor)).obj U) =
            (FreeDistorted.lift (𝟭 D.carrier)).obj
              ((mapFunctor F.toFunctor).obj
                ((mapFunctor (FreeDistorted.lift (𝟭 C.carrier))).obj U)) :=
        Functor.congr_obj (congrArg (· ⋙ FreeDistorted.lift (𝟭 D))
          (mapFunctor_comp (FreeDistorted.lift (𝟭 C)) F.toFunctor)) U
      have hp2 :
          (FreeDistorted.lift (𝟭 D.carrier)).obj
              ((mapFunctor (FreeDistorted.lift (𝟭 C.carrier) ⋙ F.toFunctor)).obj V) =
            (FreeDistorted.lift (𝟭 D.carrier)).obj
              ((mapFunctor F.toFunctor).obj
                ((mapFunctor (FreeDistorted.lift (𝟭 C.carrier))).obj V)) :=
        Functor.congr_obj (congrArg (· ⋙ FreeDistorted.lift (𝟭 D))
          (mapFunctor_comp (FreeDistorted.lift (𝟭 C)) F.toFunctor)) V
      simp only [FreeDistorted.tensor_eq_tensor, muFunctor_obj_tensor, mapNatTrans_app_tensor,
        FreeDistorted.lift_obj_tensor, FreeDistorted.lift_map_tensor, mapFunctor_obj_tensor,
        toPseudoAlgebraLaxApp_tensor, Functor.comp_obj]
      simp only [FreeDistorted.tensor_eq_tensor, mapFunctor_obj_tensor,
        FreeDistorted.lift_obj_tensor] at hp
      rw [tensorHom_comp_eqToHom_comp_tensorHom_assoc hp hp1 hp2]
      exact heq_tensorHom_comp_mu
        (lift_map_mu_obj F U) (lift_map_mu_obj F V)
        (congrArg F.obj hsub1) (congrArg F.obj hsub2)
        (congrArg F.obj (congrArg₂ (· ⊗ ·) hsub1 hsub2))
        (hU hp1) (hV hp2) _ _ (laxDistortedFunctor_mu_heq F hsub1 hsub2)

/-- `1`-cell action of `distMonToPseudoAlgebra`: sends a `σ`-lax monoidal functor `F : C ⟶ D`
to a lax `T_σ`-morphism between the corresponding strict `T_σ`-pseudo-algebras. -/
@[expose]
noncomputable def distMonToPseudoAlgebraMap {C D : DistMon.{u, u}}
    (F : LaxDistortedFunctor C D) :
    TwoMonad.LaxHom (distMonToPseudoAlgebraObj C) (distMonToPseudoAlgebraObj D) where
  hom := F.toFunctor.toCatHom
  lax := (toPseudoAlgebraLaxNatTrans F).toCatHom₂
  unit_coh := by
    refine (strict_unit_coh_iff (distMonToPseudoAlgebraObj C) (distMonToPseudoAlgebraObj D)
      F.toFunctor.toCatHom (toPseudoAlgebraLaxNatTrans F).toCatHom₂
      (distMonToPseudoAlgebraObj_unit_eq_raw C) (distMonToPseudoAlgebraObj_unit_eq_raw D)
      (distMonToPseudoAlgebraObj_unit_eq C) (distMonToPseudoAlgebraObj_unit_eq D)).mpr
      fun X ↦ HEq.rfl
  mul_coh := by
    refine (strict_mul_coh_iff (distMonToPseudoAlgebraObj C) (distMonToPseudoAlgebraObj D)
      F.toFunctor.toCatHom (toPseudoAlgebraLaxNatTrans F).toCatHom₂
      (distMonToPseudoAlgebraObj_mul_eq_raw C) (distMonToPseudoAlgebraObj_mul_eq_raw D)
      (distMonToPseudoAlgebraObj_mul_eq C) (distMonToPseudoAlgebraObj_mul_eq D)).mpr
      fun W ↦ toPseudoAlgebraLax_mul_app F W _

@[simp]
theorem distMonToPseudoAlgebraMap_hom {C D : DistMon.{u, u}} (F : LaxDistortedFunctor C D) :
    (distMonToPseudoAlgebraMap F).hom = F.toFunctor.toCatHom := rfl

@[simp]
theorem distMonToPseudoAlgebraMap_lax_app {C D : DistMon.{u, u}}
    (F : LaxDistortedFunctor C D) (W : FreeDistorted C) :
    (distMonToPseudoAlgebraMap F).lax.toNatTrans.app W = toPseudoAlgebraLaxApp F W := rfl

/-- `2`-cell action of `distMonToPseudoAlgebra`: sends a monoidal natural transformation
`θ : F ⟶ G` to a `T_σ`-algebra `2`-cell
`distMonToPseudoAlgebraMap F ⟶ distMonToPseudoAlgebraMap G`. -/
@[expose]
def distMonToPseudoAlgebraMap₂ {C D : DistMon.{u, u}} {F G : LaxDistortedFunctor C D}
    (θ : F ⟶ G) : distMonToPseudoAlgebraMap F ⟶ distMonToPseudoAlgebraMap G where
  cell₂ := θ.hom.toCatHom₂
  comm := by
    apply Cat.Hom₂.ext
    refine NatTrans.ext (funext fun (W : FreeDistorted C) ↦ ?_)
    change (FreeDistorted.lift (𝟭 D)).map ((mapNatTrans θ.hom).app W) ≫
        toPseudoAlgebraLaxApp G W =
      toPseudoAlgebraLaxApp F W ≫ θ.hom.app ((FreeDistorted.lift (𝟭 C)).obj W)
    induction W using FreeDistorted.induction with
    | of X =>
        erw [mapNatTrans_app_of, FreeDistorted.lift_map_ofHom, Functor.id_map,
          toPseudoAlgebraLaxApp_of, toPseudoAlgebraLaxApp_of, Category.comp_id, Category.id_comp]
        rfl
    | unit =>
        change (FreeDistorted.lift (𝟭 D)).map ((mapNatTrans θ.hom).app (𝟙_ (FreeDistorted C))) ≫
            G.ε =
          F.ε ≫ θ.hom.app (𝟙_ C)
        erw [mapNatTrans_app_tensorUnit, (FreeDistorted.lift (𝟭 D)).map_id, Category.id_comp]
        exact θ.unit.symm
    | tensor U V hU hV =>
        erw [mapNatTrans_app_tensor, FreeDistorted.lift_map_tensor, toPseudoAlgebraLaxApp_tensor,
          toPseudoAlgebraLaxApp_tensor, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hU, hV,
          ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, θ.tensor]
        rfl

@[simp]
theorem distMonToPseudoAlgebraMap₂_cell₂ {C D : DistMon.{u, u}} {F G : LaxDistortedFunctor C D}
    (θ : F ⟶ G) :
    (distMonToPseudoAlgebraMap₂ θ).cell₂ = θ.hom.toCatHom₂ := rfl

private theorem heq_tensorHom_comp_id {E : Type u₁} [Category.{v₁} E] [MonoidalCategory.{v₁} E]
    {a₁ a₂ b₁ b₂ : E} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (h₁ : b₁ = a₁) (h₂ : b₂ = a₂)
    (hf₁ : HEq f₁ (𝟙 b₁)) (hf₂ : HEq f₂ (𝟙 b₂)) :
    HEq ((f₁ ⊗ₘ f₂) ≫ 𝟙 (b₁ ⊗ b₂)) (𝟙 (b₁ ⊗ b₂)) := by
  subst h₁ h₂
  rw [eq_of_heq hf₁, eq_of_heq hf₂, MonoidalCategory.id_tensorHom_id, Category.comp_id]

private theorem heq_tensorHom_comp_mu_dom {E : Type u₁} [Category.{v₁} E] [MonoidalCategory.{v₁} E]
    {a₁ a₁' a₂ a₂' b₁ b₂ z : E}
    {u₁ : a₁ ⟶ b₁} {v₁ : a₁' ⟶ b₁} {u₂ : a₂ ⟶ b₂} {v₂ : a₂' ⟶ b₂}
    (ha₁ : a₁ = a₁') (ha₂ : a₂ = a₂') (hu₁ : HEq u₁ v₁) (hu₂ : HEq u₂ v₂)
    (m : b₁ ⊗ b₂ ⟶ z) :
    HEq ((u₁ ⊗ₘ u₂) ≫ m) ((v₁ ⊗ₘ v₂) ≫ m) := by
  subst ha₁ ha₂
  rw [eq_of_heq hu₁, eq_of_heq hu₂]

private theorem toPseudoAlgebraLaxApp_id (C : DistMon.{u, u}) (W : FreeDistorted C) :
    HEq (toPseudoAlgebraLaxApp (LaxDistortedFunctor.id C) W)
      (𝟙 ((FreeDistorted.lift (𝟭 C)).obj W)) := by
  have hmap : mapFunctor (LaxDistortedFunctor.id C).toFunctor = 𝟭 (FreeDistorted C) := by
    rw [LaxDistortedFunctor.id_toFunctor, mapFunctor_id]
  have hobj : ∀ Z : FreeDistorted C,
      (FreeDistorted.lift (𝟭 C)).obj ((mapFunctor (LaxDistortedFunctor.id C).toFunctor).obj Z) =
        (FreeDistorted.lift (𝟭 C)).obj Z := fun Z ↦
    congrArg (FreeDistorted.lift (𝟭 C)).obj (Functor.congr_obj hmap Z)
  induction W using FreeDistorted.induction with
  | of X => rfl
  | unit =>
      simp only [FreeDistorted.unit_eq_unit, toPseudoAlgebraLaxApp_tensorUnit,
        LaxDistortedFunctor.id_ε, FreeDistorted.lift_obj_tensorUnit]
      exact HEq.rfl
  | tensor U V hU hV =>
      simp only [FreeDistorted.tensor_eq_tensor, toPseudoAlgebraLaxApp_tensor,
        LaxDistortedFunctor.id_μ, FreeDistorted.lift_obj_tensor]
      exact heq_tensorHom_comp_id (hobj U).symm (hobj V).symm hU hV

private theorem toPseudoAlgebraLaxApp_comp {C D E : DistMon.{u, u}}
    (F : LaxDistortedFunctor C D) (G : LaxDistortedFunctor D E) (W : FreeDistorted C) :
    HEq (toPseudoAlgebraLaxApp (F.comp G) W)
      (toPseudoAlgebraLaxApp G ((mapFunctor F.toFunctor).obj W) ≫
        G.map (toPseudoAlgebraLaxApp F W)) := by
  have hmap :
      mapFunctor (F.comp G).toFunctor = mapFunctor F.toFunctor ⋙ mapFunctor G.toFunctor := by
    rw [LaxDistortedFunctor.comp_toFunctor, mapFunctor_comp]
  have hobj : ∀ Z : FreeDistorted C,
      (FreeDistorted.lift (𝟭 E)).obj ((mapFunctor (F.comp G).toFunctor).obj Z) =
        (FreeDistorted.lift (𝟭 E)).obj
          ((mapFunctor G.toFunctor).obj ((mapFunctor F.toFunctor).obj Z)) := fun Z ↦
    congrArg (FreeDistorted.lift (𝟭 E)).obj (Functor.congr_obj hmap Z)
  induction W using FreeDistorted.induction with
  | of X =>
      simp only [toPseudoAlgebraLaxApp_of, mapFunctor_obj_of]
      change HEq (𝟙 ((F.comp G).obj X)) (𝟙 (G.obj (F.obj X)) ≫ G.toFunctor.map (𝟙 (F.obj X)))
      rw [G.toFunctor.map_id, Category.comp_id]
      rfl
  | unit =>
      simp only [FreeDistorted.unit_eq_unit, toPseudoAlgebraLaxApp_tensorUnit,
        LaxDistortedFunctor.comp_ε, mapFunctor_obj_tensorUnit]
      rfl
  | tensor U V hU hV =>
      simp only [FreeDistorted.tensor_eq_tensor, toPseudoAlgebraLaxApp_tensor,
        mapFunctor_obj_tensor, LaxDistortedFunctor.comp_μ]
      have hr :
          ((toPseudoAlgebraLaxApp G ((mapFunctor F.toFunctor).obj U) ⊗ₘ
              toPseudoAlgebraLaxApp G ((mapFunctor F.toFunctor).obj V)) ≫
            G.μ ((FreeDistorted.lift (𝟭 D)).obj ((mapFunctor F.toFunctor).obj U))
              ((FreeDistorted.lift (𝟭 D)).obj ((mapFunctor F.toFunctor).obj V))) ≫
            G.map ((toPseudoAlgebraLaxApp F U ⊗ₘ toPseudoAlgebraLaxApp F V) ≫
              F.μ ((FreeDistorted.lift (𝟭 C)).obj U) ((FreeDistorted.lift (𝟭 C)).obj V)) =
          ((toPseudoAlgebraLaxApp G ((mapFunctor F.toFunctor).obj U) ≫
              G.map (toPseudoAlgebraLaxApp F U)) ⊗ₘ
            (toPseudoAlgebraLaxApp G ((mapFunctor F.toFunctor).obj V) ≫
              G.map (toPseudoAlgebraLaxApp F V))) ≫
            G.μ (F.obj ((FreeDistorted.lift (𝟭 C)).obj U))
              (F.obj ((FreeDistorted.lift (𝟭 C)).obj V)) ≫
            G.map (F.μ ((FreeDistorted.lift (𝟭 C)).obj U)
              ((FreeDistorted.lift (𝟭 C)).obj V)) := by
        dsimp only [Functor.comp_obj]
        rw [Functor.map_comp, Category.assoc, ← G.μ_natural_assoc,
          ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
      exact (heq_tensorHom_comp_mu_dom (hobj U) (hobj V) hU hV _).trans (heq_of_eq hr.symm)

/-- The strict pseudofunctor
`distMonToPseudoAlgebra : DistMon.{u, u} ⥤ᵖ tsigmaTwoMonad.{u}.PseudoAlgebra`
sending each distorted monoidal category to its `T_σ`-pseudo-algebra (`T1.tex:1077-1084`). -/
@[expose]
noncomputable def distMonToPseudoAlgebra :
    StrictPseudofunctor DistMon.{u, u} tsigmaTwoMonad.{u}.PseudoAlgebra :=
  StrictPseudofunctor.mk''
    { obj := distMonToPseudoAlgebraObj
      map := distMonToPseudoAlgebraMap
      map₂ := distMonToPseudoAlgebraMap₂
      map₂_id := fun _ ↦ TwoMonad.LaxHom.Hom₂.ext rfl
      map₂_comp := fun _ _ ↦ TwoMonad.LaxHom.Hom₂.ext rfl
      map_id := fun C ↦ by
        refine TwoMonad.LaxHom.ext rfl ?_
        have hF :
            tsigmaTwoMonad.{u}.map (𝟙 (distMonToPseudoAlgebraObj C).carrier) ≫
              (distMonToPseudoAlgebraObj C).act =
              (distMonToPseudoAlgebraObj C).act := by
          rw [tsigmaTwoMonad.{u}.map_id, Bicategory.Strict.id_comp]
        have hG :
            (distMonToPseudoAlgebraObj C).act ≫
              𝟙 (distMonToPseudoAlgebraObj C).carrier =
              (distMonToPseudoAlgebraObj C).act :=
          Bicategory.Strict.comp_id _
        have hL :
            HEq (distMonToPseudoAlgebraMap (LaxDistortedFunctor.id C)).lax
              (𝟙 (distMonToPseudoAlgebraObj C).act) :=
          cat_hom₂_heq_of_app _ _ hF hG fun W ↦ by
            rw [Cat.Hom₂.id_app]
            exact toPseudoAlgebraLaxApp_id C W
        have hR :
            HEq (TwoMonad.LaxHom.id (distMonToPseudoAlgebraObj C)).lax
              (𝟙 (distMonToPseudoAlgebraObj C).act) := by
          rw [TwoMonad.LaxHom.id_lax]
          exact heq_eqToHom_id _ ((congrArg (· ≫ (distMonToPseudoAlgebraObj C).act)
            (tsigmaTwoMonad.{u}.map_id (distMonToPseudoAlgebraObj C).carrier)).trans
            (Bicategory.Strict.id_comp (distMonToPseudoAlgebraObj C).act))
        exact hL.trans hR.symm
      map_comp := fun F G ↦ by
        refine TwoMonad.LaxHom.ext rfl ?_
        have hcomp :
            HEq ((distMonToPseudoAlgebraMap F).comp (distMonToPseudoAlgebraMap G)).lax
              (tsigmaTwoMonad.{u}.map (distMonToPseudoAlgebraMap F).hom ◁
                  (distMonToPseudoAlgebraMap G).lax ≫
                eqToHom (Bicategory.Strict.assoc _ _ _).symm ≫
                (distMonToPseudoAlgebraMap F).lax ▷ (distMonToPseudoAlgebraMap G).hom) := by
          rw [TwoMonad.LaxHom.comp_lax]
          exact heq_eqToHom_left _ (heq_comp rfl rfl
            (Bicategory.Strict.assoc _ _ _).symm HEq.rfl
            (heq_comp rfl rfl (Bicategory.Strict.assoc _ _ _).symm HEq.rfl
              (heq_eqToHom_right _ HEq.rfl)))
        have hF :
            tsigmaTwoMonad.{u}.map (F.comp G).toFunctor.toCatHom ≫
              (distMonToPseudoAlgebraObj _).act =
              tsigmaTwoMonad.{u}.map (distMonToPseudoAlgebraMap F).hom ≫
                tsigmaTwoMonad.{u}.map (distMonToPseudoAlgebraMap G).hom ≫
                (distMonToPseudoAlgebraObj _).act := by
          rw [← Bicategory.Strict.assoc, ← tsigmaTwoMonad.{u}.map_comp]
          rfl
        have hL :
            HEq (distMonToPseudoAlgebraMap (F.comp G)).lax
              (tsigmaTwoMonad.{u}.map (distMonToPseudoAlgebraMap F).hom ◁
                  (distMonToPseudoAlgebraMap G).lax ≫
                eqToHom (Bicategory.Strict.assoc _ _ _).symm ≫
                (distMonToPseudoAlgebraMap F).lax ▷ (distMonToPseudoAlgebraMap G).hom) :=
          cat_hom₂_heq_of_app _ _ hF rfl fun W ↦ by
            rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app,
              Cat.whiskerRight_app]
            have hsimp :
                toPseudoAlgebraLaxApp G ((mapFunctor F.toFunctor).obj W) ≫
                    eqToHom rfl ≫ G.map (toPseudoAlgebraLaxApp F W) =
                  toPseudoAlgebraLaxApp G ((mapFunctor F.toFunctor).obj W) ≫
                    G.map (toPseudoAlgebraLaxApp F W) := by
              rw [eqToHom_refl, Category.id_comp]
            exact (toPseudoAlgebraLaxApp_comp F G W).trans (heq_of_eq hsimp.symm)
        exact hL.trans hcomp.symm
      map₂_whisker_left := fun {C₁ C₂ C₃} f g h η ↦ by
        apply TwoMonad.LaxHom.Hom₂.ext
        apply Cat.Hom₂.ext
        ext (X : C₁)
        have hL : ((f ◁ η).hom.toCatHom₂).toNatTrans.app X = η.hom.app (f.obj X) :=
          LaxDistortedFunctor.Hom.whiskerLeft_hom_app f η X
        erw [distMonToPseudoAlgebraMap₂_cell₂, hL]
        erw [TwoMonad.LaxHom.comp_cell₂, TwoMonad.LaxHom.comp_cell₂,
          TwoMonad.LaxHom.eqToHom_cell₂, TwoMonad.LaxHom.whiskerLeft_cell₂,
          TwoMonad.LaxHom.eqToHom_cell₂, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Cat.Hom₂.eqToHom_toNatTrans, Cat.Hom₂.eqToHom_toNatTrans,
          CategoryTheory.eqToHom_app, CategoryTheory.eqToHom_app,
          eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Cat.whiskerLeft_app]
        rfl
      map₂_whisker_right := fun {C₁ C₂ C₃} {f₁ f₂} η g ↦ by
        apply TwoMonad.LaxHom.Hom₂.ext
        apply Cat.Hom₂.ext
        ext (X : C₁)
        have hR : ((η ▷ g).hom.toCatHom₂).toNatTrans.app X = g.map (η.hom.app X) :=
          LaxDistortedFunctor.Hom.whiskerRight_hom_app η g X
        erw [distMonToPseudoAlgebraMap₂_cell₂, hR]
        erw [TwoMonad.LaxHom.comp_cell₂, TwoMonad.LaxHom.comp_cell₂,
          TwoMonad.LaxHom.eqToHom_cell₂, TwoMonad.LaxHom.whiskerRight_cell₂,
          TwoMonad.LaxHom.eqToHom_cell₂, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Cat.Hom₂.eqToHom_toNatTrans, Cat.Hom₂.eqToHom_toNatTrans,
          CategoryTheory.eqToHom_app, CategoryTheory.eqToHom_app,
          eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Cat.whiskerRight_app]
        rfl }

@[simp]
theorem distMonToPseudoAlgebra_obj (C : DistMon.{u, u}) :
    distMonToPseudoAlgebra.{u}.obj C = distMonToPseudoAlgebraObj C := rfl

@[simp]
theorem distMonToPseudoAlgebra_map {C D : DistMon.{u, u}} (F : LaxDistortedFunctor C D) :
    distMonToPseudoAlgebra.{u}.map F = distMonToPseudoAlgebraMap F := rfl

@[simp]
theorem distMonToPseudoAlgebra_map₂ {C D : DistMon.{u, u}} {F G : LaxDistortedFunctor C D}
    (θ : F ⟶ G) :
    distMonToPseudoAlgebra.{u}.map₂ θ = distMonToPseudoAlgebraMap₂ θ := rfl

end OneCells

end ForwardFunctor

end Papers.arxiv_2511_17544
