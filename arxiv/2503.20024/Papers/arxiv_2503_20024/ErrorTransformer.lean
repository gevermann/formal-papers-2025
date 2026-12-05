module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Manzyuk, "Calculating monad
   transformers with category theory", arXiv:2503.20024 (v1), https://arxiv.org/abs/2503.20024v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20024.AdjunctionTranslation
public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Monad.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.Control.Monad.Basic

/-!
# Error Monad Transformer

This module formalizes Section 6 of Oleksandr Manzyuk, *Calculating monad transformers with
category theory* (`arXiv:2503.20024v1`), under standard Lean axioms.

Given an object `E : C` in a category `C` with binary coproducts, Mathlib's coslice category
`Under E` admits the adjunction `Under.costarAdjForget E : Under.costar E ⊣ Under.forget E`,
whose induced monad is canonically isomorphic to the coproduct monad `coprodMonad E` (`X ↦ E ⨿ X`).
Unlike the writer and reader cases, lifting a monad `T : Monad C` to `liftMonadToUnder E T` on
`Under E` requires no tensorial strength on `T` and works in an arbitrary category `C`: objects
`φ : E ⟶ X` map to `T.η.app E ≫ T.map φ.hom`, while `T.η` and `T.μ` lift componentwise via
naturality of `T.η`, naturality of `T.μ`, and the right unit axiom of `T`. Translating
`liftMonadToUnder E T` along `Under.costarAdjForget E` yields `cccErrorTMonad E T`, and
specializing to `Type u` via the explicit sum-type adjunction `typeErrorAdj E` yields
`errorTMonad E T` (`X ↦ T.obj (E ⊕ X)`). We verify the paper's step-by-step Haskell `join` /
bind calculation, construct the canonical monad isomorphism
`errorTMonadIso E m : errorTMonad E (ofTypeMonad m) ≅ ofTypeMonad (ExceptT E m)`, and exhibit a
concrete witness on `ExceptT String Option`.

## Main declarations

- `Papers.arxiv_2503_20024.costarAdjForget_toMonad_eq_coprodMonad`,
  `Papers.arxiv_2503_20024.errorMonadIso`: strict equality and canonical monad isomorphism
  `(Under.costarAdjForget E).toMonad ≅ coprodMonad E` in any category with binary coproducts.
- `Papers.arxiv_2503_20024.typeErrorFunctor`,
  `Papers.arxiv_2503_20024.typeErrorAdj`,
  `Papers.arxiv_2503_20024.typeErrorFunctorIsoCostar`,
  `Papers.arxiv_2503_20024.errorAdjMonadIsoExceptType`,
  `Papers.arxiv_2503_20024.costarAdjForgetMonadIsoExceptType`: explicit `Type u` coslice
  adjunction with `F(X) = Sum.inl : E ⟶ E ⊕ X`, `η_X = Sum.inr`, `ε_φ = Sum.elim φ.hom id`,
  and comparison with `Under.costarAdjForget E` and `CategoryTheory.Monad.exceptTypeMonad E`.
- `Papers.arxiv_2503_20024.liftFunctorToUnder`,
  `Papers.arxiv_2503_20024.liftMonadToUnder`,
  `Papers.arxiv_2503_20024.liftMonadToUnderMapIso`: lifting any monad `T : Monad C` to
  `Under E` without strength assumptions.
- `Papers.arxiv_2503_20024.cccErrorTMonad`,
  `Papers.arxiv_2503_20024.cccErrorTMonadIdIso`,
  `Papers.arxiv_2503_20024.cccErrorTMonadMapIso`,
  `Papers.arxiv_2503_20024.errorTMonad`,
  `Papers.arxiv_2503_20024.cccErrorTMonadIsoErrorTMonad`: general and `Type u` error monad
  transformers `translateMonad (Under.costarAdjForget E) (liftMonadToUnder E T)` and
  `translateMonad (typeErrorAdj E) (liftMonadToUnder E T)`.
- `Papers.arxiv_2503_20024.errorTMonad_μ_step_eta_id`,
  `Papers.arxiv_2503_20024.errorTMonad_μ_step_assoc`,
  `Papers.arxiv_2503_20024.errorTMonad_μ_step_bind_eps`,
  `Papers.arxiv_2503_20024.errorTMonad_μ_step_cases`,
  `Papers.arxiv_2503_20024.errorTMonad_μ_eq_monadBind`,
  `Papers.arxiv_2503_20024.errorTMonad_monadBind`: step-by-step categorical verification of
  the paper's Haskell `join` / bind calculation for the error monad transformer.
- `Papers.arxiv_2503_20024.exceptEquivSum`,
  `Papers.arxiv_2503_20024.errorTMonadIso`,
  `Papers.arxiv_2503_20024.errorTMonad_string_option_witness`: canonical monad isomorphism
  `errorTMonad E (ofTypeMonad m) ≅ ofTypeMonad (ExceptT E m)` and concrete witness on
  `ExceptT String Option`.

## Source correspondence

All references point to `calc-mts-with-cat-th.tex`
(`arXiv:2503.20024v1`):
- Section 6, coslice `E/\C` and adjunction `(F, U, η, ε)` (L927–943):
  `costarAdjForget_toMonad_eq_coprodMonad`, `errorMonadIso`, `typeErrorFunctor`, `typeErrorAdj`,
  `typeErrorAdj_unit_apply`, `typeErrorAdj_counit_apply`, `typeErrorFunctorIsoCostar`,
  `errorAdjMonadIsoExceptType`, `costarAdjForgetMonadIsoExceptType`.
- Section 6, lifting `T` to `E/\C` (L945–964): `liftFunctorToUnder`, `liftUnitToUnder`,
  `liftMulToUnder`, `liftMonadToUnder`, `liftMonadToUnderIdIso`, `liftMonadToUnderMapIso`.
- Section 6, translated monad `(P, e^P, m^P)` (L964–966): `cccErrorTMonad`,
  `cccErrorTMonadIdIso`, `cccErrorTMonadMapIso`, `errorTMonad`, `errorTMonad_obj`,
  `errorTMonad_map_apply`, `errorTMonad_η_apply`, `errorTMonad_μ_apply`,
  `errorTMonad_μ_apply_eta`, `cccErrorTMonadIsoErrorTMonad`.
- Section 6, Haskell `join` / `bind` calculation (L968–997): `errorTMonad_μ_step_eta_id`,
  `errorTMonad_μ_step_assoc`, `errorTMonad_μ_step_bind_eps`, `errorTMonad_μ_step_cases`,
  `errorTMonad_μ_eq_monadBind`, `errorTMonad_monadBind`.
- Section 6, identification with `ErrorT` / Lean `ExceptT` (L999–1000): `exceptEquivSum`,
  `errorTMonadIso`, `errorTMonad_string_option_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20024

open CategoryTheory Category Limits

universe v₁ u₁ u

section GeneralErrorAdjunction

variable {C : Type u₁} [Category.{v₁} C]

private lemma costar_obj_right (E X : C) [HasBinaryCoproducts C] :
    ((Under.costar E).obj X).right = (E ⨿ X) :=
  rfl

/-- The morphism component of `(Under.costar E).obj X` is `coprod.inl`. -/
lemma costar_obj_hom (E X : C) [HasBinaryCoproducts C] :
    ((Under.costar E).obj X).hom = coprod.inl := by
  change coprod.inl ≫ coprod.desc coprod.inl (𝟙 (E ⨿ X)) = coprod.inl
  exact coprod.inl_desc _ _

private lemma costarAdjForget_unit_app (E X : C) [HasBinaryCoproducts C] :
    (Under.costarAdjForget E).unit.app X = coprod.inr := by
  simp only [Functor.id_obj, Functor.comp_obj, Under.forget_obj, costar_obj_right,
    Under.costarAdjForget, Monad.forget, Equivalence.toAdjunction, Equivalence.unit,
    algebraEquivUnder_unitIso, Monad.Algebra.isoMk, Iso.refl_hom, Iso.refl_inv,
    Adjunction.comp_unit_app, Monad.free_obj_A, Monad.adj_unit, coprodMonad_η_app,
    NatIso.ofComponents_hom_app]
  exact Category.comp_id _

private lemma costarAdjForget_counit_app_right (E : C) [HasBinaryCoproducts C] (φ : Under E) :
    ((Under.costarAdjForget E).counit.app φ).right = coprod.desc φ.hom (𝟙 φ.right) := by
  simp only [Functor.comp_obj, Under.forget_obj, costar_obj_right, Functor.id_obj,
    Under.costarAdjForget, algebraEquivUnder, algebraToUnder, underToAlgebra, Under.mk_right,
    Under.mk_hom, Equivalence.toAdjunction, Equivalence.counit, Adjunction.comp_counit_app,
    Monad.forget_obj, Monad.free_obj_A, Monad.free_obj_a, Monad.adj_counit, Under.comp_right]
  dsimp [NatIso.ofComponents, Under.isoMk, StructuredArrow.isoMk, Under.homMk,
    StructuredArrow.homMk, Comma.isoMk]
  exact Category.comp_id _

/-- The monad induced by `Under.costarAdjForget E` is definitionally equal to `coprodMonad E`
on functors and strictly equal as monads in `Monad C`. -/
theorem costarAdjForget_toMonad_eq_coprodMonad (E : C) [HasBinaryCoproducts C] :
    (Under.costarAdjForget E).toMonad = coprodMonad E := by
  have heq :
      ∀ {M₁ M₂ : Monad C}
        (hF : M₁.toFunctor = M₂.toFunctor),
        (∀ X, HEq (M₁.η.app X) (M₂.η.app X)) →
        (∀ X, HEq (M₁.μ.app X) (M₂.μ.app X)) →
        M₁ = M₂ := by
    intro M₁ M₂ hF' hη' hμ'
    cases M₁ with
    | mk F₁ η₁ μ₁ assoc₁ l₁ r₁ =>
      cases M₂ with
      | mk F₂ η₂ μ₂ assoc₂ l₂ r₂ =>
        dsimp at hF'
        cases hF'
        have hη'' : η₁ = η₂ := NatTrans.ext (funext fun X ↦ eq_of_heq (hη' X))
        have hμ'' : μ₁ = μ₂ := NatTrans.ext (funext fun X ↦ eq_of_heq (hμ' X))
        cases hη''
        cases hμ''
        rfl
  refine heq
    (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
    (fun X ↦ heq_of_eq (costarAdjForget_unit_app E X))
    (fun X ↦ heq_of_eq ?_)
  refine (costarAdjForget_counit_app_right E ((Under.costar E).obj X)).trans ?_
  apply coprod.hom_ext
  · exact (coprod.inl_desc _ _).trans ((costar_obj_hom E X).trans (coprod.inl_desc _ _).symm)
  · exact (coprod.inr_desc _ _).trans (coprod.inr_desc _ _).symm

private lemma monad_eqToIso_hom_app {M₁ M₂ : Monad C} (h : M₁ = M₂) (X : C) :
    (eqToIso h).hom.app X = eqToHom (congrArg (fun M ↦ M.obj X) h) := by
  subst h
  rfl

private lemma monad_eqToIso_inv_app {M₁ M₂ : Monad C} (h : M₁ = M₂) (X : C) :
    (eqToIso h).inv.app X = eqToHom (congrArg (fun M ↦ M.obj X) h.symm) := by
  subst h
  rfl

/-- Canonical monad isomorphism `(Under.costarAdjForget E).toMonad ≅ coprodMonad E` in any
category `C` with binary coproducts, matching the general error monad `X ↦ E ⨿ X`. -/
@[expose] noncomputable def errorMonadIso (E : C) [HasBinaryCoproducts C] :
    (Under.costarAdjForget E).toMonad ≅ coprodMonad E :=
  eqToIso (costarAdjForget_toMonad_eq_coprodMonad E)

@[simp]
lemma errorMonadIso_hom_app (E : C) [HasBinaryCoproducts C] (X : C) :
    ((errorMonadIso E).hom.app X : E ⨿ X ⟶ E ⨿ X) = 𝟙 (E ⨿ X) :=
  (monad_eqToIso_hom_app (costarAdjForget_toMonad_eq_coprodMonad E) X).trans
    (eqToHom_refl (E ⨿ X) rfl)

@[simp]
lemma errorMonadIso_inv_app (E : C) [HasBinaryCoproducts C] (X : C) :
    ((errorMonadIso E).inv.app X : E ⨿ X ⟶ E ⨿ X) = 𝟙 (E ⨿ X) :=
  (monad_eqToIso_inv_app (costarAdjForget_toMonad_eq_coprodMonad E) X).trans
    (eqToHom_refl (E ⨿ X) rfl)

end GeneralErrorAdjunction

section TypeErrorAdjunction

/-- Left adjoint functor `F : Type u ⥤ Under E` sending `X` to `Sum.inl : E ⟶ E ⊕ X` and
`f : X ⟶ Y` to `Sum.map id f`. -/
@[expose] def typeErrorFunctor (E : Type u) : Type u ⥤ Under E where
  obj X := Under.mk (↾(Sum.inl : E → E ⊕ X))
  map f := Under.homMk (↾(Sum.map _root_.id f)) rfl
  map_id _ := by
    ext x
    cases x <;> rfl
  map_comp _ _ := by
    ext x
    cases x <;> rfl

@[simp]
lemma typeErrorFunctor_obj_right (E X : Type u) :
    ((typeErrorFunctor E).obj X).right = (E ⊕ X) :=
  rfl

@[simp]
lemma typeErrorFunctor_obj_hom (E X : Type u) :
    ((typeErrorFunctor E).obj X).hom = ↾(Sum.inl : E → E ⊕ X) :=
  rfl

@[simp]
lemma typeErrorFunctor_map_right (E : Type u) {X Y : Type u} (f : X ⟶ Y) :
    ((typeErrorFunctor E).map f).right = ↾(Sum.map _root_.id f) :=
  rfl

/-- Unit `η_X = Sum.inr : X ⟶ E ⊕ X` for the `Type u` coslice adjunction. -/
@[expose] def typeErrorUnit (E : Type u) :
    𝟭 (Type u) ⟶ typeErrorFunctor E ⋙ Under.forget E where
  app _ := ↾Sum.inr
  naturality _ _ _ := rfl

@[simp]
lemma typeErrorUnit_app (E X : Type u) :
    (typeErrorUnit E).app X = ↾(Sum.inr : X → E ⊕ X) :=
  rfl

/-- Counit `ε_φ = Sum.elim φ.hom id : E ⊕ X ⟶ X` for the `Type u` coslice adjunction. -/
@[expose] def typeErrorCounit (E : Type u) :
    Under.forget E ⋙ typeErrorFunctor E ⟶ 𝟭 (Under E) where
  app φ := Under.homMk (↾Sum.elim φ.hom _root_.id) rfl
  naturality _ _ f := by
    ext x
    cases x with
    | inl e => exact (ConcreteCategory.congr_hom f.w e).symm
    | inr _ => rfl

@[simp]
lemma typeErrorCounit_app_right (E : Type u) (φ : Under E) :
    ((typeErrorCounit E).app φ).right = ↾Sum.elim φ.hom _root_.id :=
  rfl

/-- Explicit coslice adjunction `typeErrorFunctor E ⊣ Under.forget E` on `Type u` from
Section 6, matching `F(X) = inl`, `η_X = inr`, and `ε_φ = φ ∨ id`. -/
@[expose] def typeErrorAdj (E : Type u) : typeErrorFunctor E ⊣ Under.forget E where
  unit := typeErrorUnit E
  counit := typeErrorCounit E
  left_triangle_components X := by
    ext x
    cases x <;> rfl
  right_triangle_components _ := rfl

@[simp]
lemma typeErrorAdj_unit_app (E X : Type u) :
    (typeErrorAdj E).unit.app X = ↾(Sum.inr : X → E ⊕ X) :=
  rfl

@[simp]
lemma typeErrorAdj_counit_app_right (E : Type u) (φ : Under E) :
    ((typeErrorAdj E).counit.app φ).right = ↾Sum.elim φ.hom _root_.id :=
  rfl

@[simp]
lemma typeErrorAdj_unit_apply (E X : Type u) (x : X) :
    (dsimp% (typeErrorAdj E).unit.app X x) = (Sum.inr x : E ⊕ X) :=
  rfl

@[simp]
lemma typeErrorAdj_counit_apply (E : Type u) (φ : Under E) (s : E ⊕ φ.right) :
    (dsimp% ((typeErrorAdj E).counit.app φ).right s) = Sum.elim φ.hom _root_.id s :=
  rfl

/-- Natural isomorphism `typeErrorFunctor E ≅ Under.costar E` on `Type u` induced by
`Types.binaryCoproductIso`. -/
@[expose] noncomputable def typeErrorFunctorIsoCostar (E : Type u) :
    typeErrorFunctor E ≅ Under.costar E :=
  NatIso.ofComponents
    (fun X ↦ Under.isoMk (Types.binaryCoproductIso E X).symm
      ((Types.binaryCoproductIso_inl_comp_inv E X).trans (costar_obj_hom E X).symm))
    (fun {X Y} f ↦ by
      have h : (↾Sum.map _root_.id f : E ⊕ X ⟶ E ⊕ Y) ≫ (Types.binaryCoproductIso E Y).inv =
          (Types.binaryCoproductIso E X).inv ≫ coprod.map (𝟙 E) f := by
        ext s
        cases s with
        | inl e =>
          change ((↾Sum.inl ≫ ↾Sum.map _root_.id f ≫
              (Types.binaryCoproductIso E Y).inv) e) =
            ((↾Sum.inl ≫ (Types.binaryCoproductIso E X).inv ≫ coprod.map (𝟙 E) f) e)
          have hl : (↾Sum.inl : E ⟶ E ⊕ X) ≫ ↾Sum.map _root_.id f = ↾Sum.inl := rfl
          rw [reassoc_of% hl, Types.binaryCoproductIso_inl_comp_inv,
            reassoc_of% (Types.binaryCoproductIso_inl_comp_inv E X),
            coprod.inl_map, Category.id_comp]
        | inr x =>
          change ((↾Sum.inr ≫ ↾Sum.map _root_.id f ≫
              (Types.binaryCoproductIso E Y).inv) x) =
            ((↾Sum.inr ≫ (Types.binaryCoproductIso E X).inv ≫ coprod.map (𝟙 E) f) x)
          have hr : (↾Sum.inr : X ⟶ E ⊕ X) ≫ ↾Sum.map _root_.id f = f ≫ ↾Sum.inr := rfl
          rw [reassoc_of% hr, Types.binaryCoproductIso_inr_comp_inv,
            reassoc_of% (Types.binaryCoproductIso_inr_comp_inv E X), coprod.inr_map]
      ext x
      exact ConcreteCategory.congr_hom h x)

/-- Canonical monad isomorphism `(typeErrorAdj E).toMonad ≅ CategoryTheory.Monad.exceptTypeMonad E`
identifying the adjunction monad of `typeErrorAdj E` with `exceptTypeMonad E`. -/
@[expose] def errorAdjMonadIsoExceptType (E : Type u) :
    (typeErrorAdj E).toMonad ≅ CategoryTheory.Monad.exceptTypeMonad E :=
  MonadIso.mk
    (NatIso.ofComponents (fun X ↦ Iso.refl (E ⊕ X)) fun f ↦ by
      ext x
      cases x <;> rfl)
    (fun X ↦ rfl)
    (fun X ↦ by
      ext x
      cases x <;> rfl)

/-- Canonical monad isomorphism `(Under.costarAdjForget E).toMonad ≅ exceptTypeMonad E` on
`Type u`. -/
@[expose] noncomputable def costarAdjForgetMonadIsoExceptType (E : Type u) :
    (Under.costarAdjForget E).toMonad ≅ CategoryTheory.Monad.exceptTypeMonad E :=
  (errorMonadIso E).trans <|
    MonadIso.mk
      (NatIso.ofComponents
        (fun X ↦ show (coprodMonad E).obj X ≅ (CategoryTheory.Monad.exceptTypeMonad E).obj X from
          Types.binaryCoproductIso E X)
        fun {X Y} f ↦ by
          dsimp
          change coprod.map (𝟙 E) f ≫ (Types.binaryCoproductIso E Y).hom =
            (Types.binaryCoproductIso E X).hom ≫ ↾Sum.map _root_.id f
          apply coprod.hom_ext
          · rw [coprod.inl_map_assoc, Category.id_comp, Types.binaryCoproductIso_inl_comp_hom,
              reassoc_of% (Types.binaryCoproductIso_inl_comp_hom E X)]
            rfl
          · rw [coprod.inr_map_assoc, Types.binaryCoproductIso_inr_comp_hom,
              reassoc_of% (Types.binaryCoproductIso_inr_comp_hom E X)]
            rfl)
      (fun X ↦ by
        dsimp
        change coprod.inr ≫ (Types.binaryCoproductIso E X).hom = ↾Sum.inr
        exact Types.binaryCoproductIso_inr_comp_hom E X)
      (fun X ↦ by
        dsimp
        change coprod.desc coprod.inl (𝟙 (E ⨿ X)) ≫ (Types.binaryCoproductIso E X).hom =
          (coprod.map (𝟙 E) (Types.binaryCoproductIso E X).hom ≫
            (Types.binaryCoproductIso E (E ⊕ X)).hom) ≫
            ↾Sum.elim Sum.inl _root_.id
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc, Types.binaryCoproductIso_inl_comp_hom,
            Category.assoc, coprod.inl_map_assoc, Category.id_comp,
            reassoc_of% (Types.binaryCoproductIso_inl_comp_hom E (E ⊕ X))]
          rfl
        · rw [coprod.inr_desc_assoc, Category.id_comp, Category.assoc,
            coprod.inr_map_assoc,
            reassoc_of% (Types.binaryCoproductIso_inr_comp_hom E (E ⊕ X))]
          have hright : (↾Sum.inr : (E ⊕ X) ⟶ E ⊕ (E ⊕ X)) ≫ ↾Sum.elim Sum.inl _root_.id =
              𝟙 (E ⊕ X) := by
            ext x
            rfl
          rw [hright, Category.comp_id])

end TypeErrorAdjunction

section LiftMonadToUnder

variable {C : Type u₁} [Category.{v₁} C]

/-- Lifting any endofunctor / monad `T : Monad C` to a functor `Under E ⥤ Under E`:
an object `φ : E ⟶ X` maps to `T.η.app E ≫ T.map φ.hom`, and `f : φ ⟶ ψ` maps to `T.map f.right`.
Unlike Writer and Reader, this requires no strength on `T`. -/
@[expose] def liftFunctorToUnder (E : C) (T : Monad C) : Under E ⥤ Under E where
  obj φ := Under.mk (T.η.app E ≫ T.map φ.hom)
  map f := Under.homMk (T.map f.right) (by
    dsimp
    rw [Category.assoc, ← (T : C ⥤ C).map_comp, f.w])
  map_id φ := by
    ext
    exact (T : C ⥤ C).map_id φ.right
  map_comp f g := by
    ext
    exact (T : C ⥤ C).map_comp f.right g.right

@[simp]
lemma liftFunctorToUnder_obj_right (E : C) (T : Monad C) (φ : Under E) :
    ((liftFunctorToUnder E T).obj φ).right = T.obj φ.right :=
  rfl

@[simp]
lemma liftFunctorToUnder_obj_hom (E : C) (T : Monad C) (φ : Under E) :
    ((liftFunctorToUnder E T).obj φ).hom = T.η.app E ≫ T.map φ.hom :=
  rfl

@[simp]
lemma liftFunctorToUnder_map_right (E : C) (T : Monad C) {φ ψ : Under E} (f : φ ⟶ ψ) :
    ((liftFunctorToUnder E T).map f).right = T.map f.right :=
  rfl

/-- Lifted unit `e^{\bar T}_φ = T.η.app φ.right`, which is a morphism in `Under E` by naturality
of `T.η`. -/
@[expose] def liftUnitToUnder (E : C) (T : Monad C) :
    𝟭 (Under E) ⟶ liftFunctorToUnder E T where
  app φ := Under.homMk (T.η.app φ.right) (by
    dsimp
    exact T.η.naturality φ.hom)
  naturality _ _ f := by
    ext
    exact T.η.naturality f.right

@[simp]
lemma liftUnitToUnder_app_right (E : C) (T : Monad C) (φ : Under E) :
    ((liftUnitToUnder E T).app φ).right = T.η.app φ.right :=
  rfl

/-- Lifted multiplication `m^{\bar T}_φ = T.μ.app φ.right`, which is a morphism in `Under E` by
naturality of `T.μ` and the right unit axiom `T.right_unit E`. -/
@[expose] def liftMulToUnder (E : C) (T : Monad C) :
    liftFunctorToUnder E T ⋙ liftFunctorToUnder E T ⟶ liftFunctorToUnder E T where
  app φ := Under.homMk (T.μ.app φ.right) (by
    dsimp
    rw [Category.assoc, (T : C ⥤ C).map_comp, Category.assoc,
      CategoryTheory.Monad.mu_naturality C T φ.hom, ← Category.assoc,
      ← Category.assoc, Category.assoc (T.η.app E), T.right_unit E, Category.comp_id])
  naturality _ _ f := by
    ext
    exact T.μ.naturality f.right

@[simp]
lemma liftMulToUnder_app_right (E : C) (T : Monad C) (φ : Under E) :
    ((liftMulToUnder E T).app φ).right = T.μ.app φ.right :=
  rfl

/-- Canonical lifting of any monad `T : Monad C` to a monad on the coslice category `Under E`,
requiring no tensorial strength on `T`. -/
@[expose] def liftMonadToUnder (E : C) (T : Monad C) : Monad (Under E) where
  toFunctor := liftFunctorToUnder E T
  η := liftUnitToUnder E T
  μ := liftMulToUnder E T
  assoc φ := by
    ext
    dsimp
    exact T.assoc φ.right
  left_unit φ := by
    ext
    dsimp
    exact T.left_unit φ.right
  right_unit φ := by
    ext
    dsimp
    exact T.right_unit φ.right

@[simp]
lemma liftMonadToUnder_obj_right (E : C) (T : Monad C) (φ : Under E) :
    ((liftMonadToUnder E T).obj φ).right = T.obj φ.right :=
  rfl

@[simp]
lemma liftMonadToUnder_obj_hom (E : C) (T : Monad C) (φ : Under E) :
    ((liftMonadToUnder E T).obj φ).hom = T.η.app E ≫ T.map φ.hom :=
  rfl

@[simp]
lemma liftMonadToUnder_map_right (E : C) (T : Monad C) {φ ψ : Under E} (f : φ ⟶ ψ) :
    ((liftMonadToUnder E T).map f).right = T.map f.right :=
  rfl

@[simp]
lemma liftMonadToUnder_η_app_right (E : C) (T : Monad C) (φ : Under E) :
    ((liftMonadToUnder E T).η.app φ).right = T.η.app φ.right :=
  rfl

@[simp]
lemma liftMonadToUnder_μ_app_right (E : C) (T : Monad C) (φ : Under E) :
    ((liftMonadToUnder E T).μ.app φ).right = T.μ.app φ.right :=
  rfl

/-- Lifting the identity monad `Monad.id C` to `Under E` is canonically isomorphic to
`Monad.id (Under E)`. -/
@[expose] def liftMonadToUnderIdIso (E : C) :
    liftMonadToUnder E (Monad.id C) ≅ Monad.id (Under E) :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun φ ↦ Under.isoMk (Iso.refl φ.right) (by
        dsimp
        change (𝟙 E ≫ φ.hom) ≫ 𝟙 φ.right = φ.hom
        rw [Category.id_comp, Category.comp_id]))
      fun f ↦ by
        ext
        dsimp
        change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right
        rw [Category.comp_id, Category.id_comp])
    (fun φ ↦ by
      ext
      dsimp
      change 𝟙 φ.right ≫ 𝟙 φ.right = 𝟙 φ.right
      rw [Category.id_comp])
    (fun φ ↦ by
      ext
      dsimp
      change 𝟙 φ.right ≫ 𝟙 φ.right = (𝟙 φ.right ≫ 𝟙 φ.right) ≫ 𝟙 φ.right
      rw [Category.id_comp, Category.id_comp])

/-- Lifting a monad isomorphism `e : T₁ ≅ T₂` along `liftMonadToUnder E`. -/
@[expose] def liftMonadToUnderMapIso (E : C) {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    liftMonadToUnder E T₁ ≅ liftMonadToUnder E T₂ :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun φ ↦ Under.isoMk ((MonadIso.toNatIso e).app φ.right) (by
        dsimp [MonadIso.toNatIso]
        rw [Category.assoc, e.hom.toNatTrans.naturality φ.hom,
          ← Category.assoc, e.hom.app_η E]))
      fun f ↦ by
        ext
        dsimp [MonadIso.toNatIso]
        exact e.hom.toNatTrans.naturality f.right)
    (fun φ ↦ by
      ext
      dsimp [MonadIso.toNatIso]
      exact e.hom.app_η φ.right)
    (fun φ ↦ by
      ext
      dsimp [MonadIso.toNatIso]
      exact e.hom.app_μ φ.right)

end LiftMonadToUnder

section ErrorMonadTransformer

variable {C : Type u₁} [Category.{v₁} C]

/-- Error monad transformer on any category `C` with binary coproducts, translating
`liftMonadToUnder E T` along `Under.costarAdjForget E : Under.costar E ⊣ Under.forget E`. -/
@[expose] noncomputable def cccErrorTMonad (E : C) [HasBinaryCoproducts C] (T : Monad C) :
    Monad C :=
  translateMonad (Under.costarAdjForget E) (liftMonadToUnder E T)

@[simp]
lemma cccErrorTMonad_obj (E : C) [HasBinaryCoproducts C] (T : Monad C) (X : C) :
    (cccErrorTMonad E T).obj X = T.obj (E ⨿ X) :=
  rfl

@[simp]
lemma cccErrorTMonad_map (E : C) [HasBinaryCoproducts C] (T : Monad C)
    {X Y : C} (f : X ⟶ Y) :
    (cccErrorTMonad E T).map f = T.map (coprod.map (𝟙 E) f) :=
  rfl

@[simp]
lemma cccErrorTMonad_η_app (E : C) [HasBinaryCoproducts C] (T : Monad C) (X : C) :
    (cccErrorTMonad E T).η.app X = coprod.inr ≫ T.η.app (E ⨿ X) := by
  dsimp [cccErrorTMonad]
  rw [costarAdjForget_unit_app]
  rfl

@[simp]
lemma cccErrorTMonad_μ_app (E : C) [HasBinaryCoproducts C] (T : Monad C) (X : C) :
    (cccErrorTMonad E T).μ.app X =
      T.map (coprod.desc (T.η.app E ≫ T.map coprod.inl) (𝟙 (T.obj (E ⨿ X)))) ≫
        T.μ.app (E ⨿ X) := by
  change T.map ((Under.costarAdjForget E).counit.app
      ((liftMonadToUnder E T).obj ((Under.costar E).obj X))).right ≫
    T.μ.app (E ⨿ X) = _
  rw [costarAdjForget_counit_app_right, liftMonadToUnder_obj_hom, costar_obj_hom]
  rfl

/-- Applying `cccErrorTMonad E` to the identity monad recovers `coprodMonad E` up to
canonical monad isomorphism. -/
@[expose] noncomputable def cccErrorTMonadIdIso (E : C) [HasBinaryCoproducts C] :
    cccErrorTMonad E (Monad.id C) ≅ coprodMonad E :=
  (translateMonadIso (Under.costarAdjForget E) (liftMonadToUnderIdIso E)).trans <|
    (translateMonadIdIso (Under.costarAdjForget E)).trans (errorMonadIso E)

/-- Functoriality on isomorphisms for `cccErrorTMonad E`. -/
@[expose] noncomputable def cccErrorTMonadMapIso (E : C) [HasBinaryCoproducts C] {T₁ T₂ : Monad C}
    (e : T₁ ≅ T₂) :
    cccErrorTMonad E T₁ ≅ cccErrorTMonad E T₂ :=
  translateMonadIso (Under.costarAdjForget E) (liftMonadToUnderMapIso E e)

/-- The error monad transformer on `Type u`, translating `liftMonadToUnder E T` along the explicit
coslice adjunction `typeErrorAdj E`. -/
@[expose] def errorTMonad (E : Type u) (T : Monad (Type u)) : Monad (Type u) :=
  translateMonad (typeErrorAdj E) (liftMonadToUnder E T)

@[simp]
lemma errorTMonad_obj (E : Type u) (T : Monad (Type u)) (X : Type u) :
    (errorTMonad E T).obj X = T.obj (E ⊕ X) :=
  rfl

@[simp]
lemma errorTMonad_map_apply (E : Type u) (T : Monad (Type u)) {X Y : Type u}
    (f : X ⟶ Y) (c : T.obj (E ⊕ X)) :
    (dsimp% (errorTMonad E T).map f c) = T.map (↾Sum.map _root_.id f) c :=
  rfl

@[simp]
lemma errorTMonad_η_apply (E : Type u) (T : Monad (Type u)) (X : Type u) (x : X) :
    (dsimp% (errorTMonad E T).η.app X x) = T.η.app (E ⊕ X) (Sum.inr x) :=
  rfl

@[simp]
lemma errorTMonad_μ_apply (E : Type u) (T : Monad (Type u)) (X : Type u)
    (z : T.obj (E ⊕ T.obj (E ⊕ X))) :
    (dsimp% (errorTMonad E T).μ.app X z) =
      T.μ.app (E ⊕ X)
        (T.map (↾Sum.elim (fun e ↦ T.map (↾Sum.inl) (T.η.app E e)) _root_.id) z) := by
  rfl

/-- Alternate closed form of `(errorTMonad E T).μ.app X z` after applying naturality of `T.η`
at `Sum.inl`. -/
theorem errorTMonad_μ_apply_eta (E : Type u) (T : Monad (Type u)) (X : Type u)
    (z : T.obj (E ⊕ T.obj (E ⊕ X))) :
    (dsimp% (errorTMonad E T).μ.app X z) =
      T.μ.app (E ⊕ X)
        (T.map (↾Sum.elim (fun e ↦ T.η.app (E ⊕ X) (Sum.inl e)) _root_.id) z) := by
  have h :
      (↾Sum.elim (fun e ↦ T.map (↾Sum.inl) (T.η.app E e)) _root_.id :
          E ⊕ T.obj (E ⊕ X) ⟶ T.obj (E ⊕ X)) =
        ↾Sum.elim (fun e ↦ T.η.app (E ⊕ X) (Sum.inl e)) _root_.id := by
    ext s
    cases s with
    | inl e =>
      exact (ConcreteCategory.congr_hom (T.η.naturality (↾Sum.inl)) e).symm
    | inr _ => rfl
  rw [errorTMonad_μ_apply, h]

/-- Applying `errorTMonad E` to the identity monad yields a monad canonically isomorphic to
`CategoryTheory.Monad.exceptTypeMonad E`. -/
@[expose] def errorTMonadIdIso (E : Type u) :
    errorTMonad E (Monad.id (Type u)) ≅ CategoryTheory.Monad.exceptTypeMonad E :=
  (translateMonadIso (typeErrorAdj E) (liftMonadToUnderIdIso E)).trans <|
    (translateMonadIdIso (typeErrorAdj E)).trans (errorAdjMonadIsoExceptType E)

private noncomputable def cccErrorTNatIso (E : Type u) (T : Monad (Type u)) :
    ((cccErrorTMonad E T : Monad (Type u)) : Type u ⥤ Type u) ≅ errorTMonad E T where
  hom :=
    { app X :=
        (T.map (Types.binaryCoproductIso E X).hom :
          (cccErrorTMonad E T).obj X ⟶ (errorTMonad E T).obj X)
      naturality {X Y} f := by
        change T.map (coprod.map (𝟙 E) f) ≫ T.map (Types.binaryCoproductIso E Y).hom =
          T.map (Types.binaryCoproductIso E X).hom ≫ T.map (↾Sum.map _root_.id f)
        rw [← T.map_comp, ← T.map_comp]
        congr 1
        apply coprod.hom_ext
        · rw [coprod.inl_map_assoc, Category.id_comp, Types.binaryCoproductIso_inl_comp_hom,
            ← Category.assoc, Types.binaryCoproductIso_inl_comp_hom]
          rfl
        · rw [coprod.inr_map_assoc, Types.binaryCoproductIso_inr_comp_hom,
            ← Category.assoc, Types.binaryCoproductIso_inr_comp_hom]
          rfl }
  inv :=
    { app X :=
        (T.map (Types.binaryCoproductIso E X).inv :
          (errorTMonad E T).obj X ⟶ (cccErrorTMonad E T).obj X)
      naturality {X Y} f := by
        change T.map (↾Sum.map _root_.id f) ≫ T.map (Types.binaryCoproductIso E Y).inv =
          T.map (Types.binaryCoproductIso E X).inv ≫ T.map (coprod.map (𝟙 E) f)
        rw [← T.map_comp, ← T.map_comp]
        congr 1
        ext s
        cases s with
        | inl e =>
          change (↾Sum.inl ≫ ↾Sum.map _root_.id f ≫ (Types.binaryCoproductIso E Y).inv) e =
            (↾Sum.inl ≫ (Types.binaryCoproductIso E X).inv ≫ coprod.map (𝟙 E) f) e
          have hl : (↾Sum.inl : E ⟶ E ⊕ X) ≫ ↾Sum.map _root_.id f = ↾Sum.inl := rfl
          rw [reassoc_of% hl, Types.binaryCoproductIso_inl_comp_inv,
            reassoc_of% (Types.binaryCoproductIso_inl_comp_inv E X), coprod.inl_map,
            Category.id_comp]
        | inr x =>
          change (↾Sum.inr ≫ ↾Sum.map _root_.id f ≫ (Types.binaryCoproductIso E Y).inv) x =
            (↾Sum.inr ≫ (Types.binaryCoproductIso E X).inv ≫ coprod.map (𝟙 E) f) x
          have hr : (↾Sum.inr : X ⟶ E ⊕ X) ≫ ↾Sum.map _root_.id f = f ≫ ↾Sum.inr := rfl
          rw [reassoc_of% hr, Types.binaryCoproductIso_inr_comp_inv,
            reassoc_of% (Types.binaryCoproductIso_inr_comp_inv E X), coprod.inr_map] }
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    change T.map (Types.binaryCoproductIso E X).hom ≫ T.map (Types.binaryCoproductIso E X).inv =
      𝟙 (T.obj (E ⨿ X))
    rw [← T.map_comp, Iso.hom_inv_id, T.map_id]
  inv_hom_id := by
    apply NatTrans.ext
    funext X
    change T.map (Types.binaryCoproductIso E X).inv ≫ T.map (Types.binaryCoproductIso E X).hom =
      𝟙 (T.obj (E ⊕ X))
    rw [← T.map_comp, Iso.inv_hom_id, T.map_id]

/-- Canonical monad isomorphism `cccErrorTMonad E T ≅ errorTMonad E T` on `Type u`, bridging the
general `HasBinaryCoproducts` construction with the explicit `E ⊕ X` error monad transformer. -/
noncomputable def cccErrorTMonadIsoErrorTMonad (E : Type u) (T : Monad (Type u)) :
    cccErrorTMonad E T ≅ errorTMonad E T :=
  MonadIso.mk (cccErrorTNatIso E T)
    (fun X ↦ by
      change (coprod.inr ≫ T.η.app (E ⨿ X)) ≫ T.map (Types.binaryCoproductIso E X).hom =
        ↾Sum.inr ≫ T.η.app (E ⊕ X)
      rw [Category.assoc, ← T.η.naturality, ← Category.assoc]
      dsimp only [Functor.id_map]
      rw [Types.binaryCoproductIso_inr_comp_hom])
    (fun X ↦ by
      have heps :
          coprod.desc (T.η.app E ≫ T.map coprod.inl) (𝟙 (T.obj (E ⨿ X))) ≫
              T.map (Types.binaryCoproductIso E X).hom =
            (Types.binaryCoproductIso E (T.obj (E ⨿ X))).hom ≫
              ↾Sum.map _root_.id (T.map (Types.binaryCoproductIso E X).hom) ≫
              ↾Sum.elim (T.η.app E ≫ T.map (↾Sum.inl)) _root_.id := by
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc, Category.assoc, ← T.map_comp,
            Types.binaryCoproductIso_inl_comp_hom, ← Category.assoc, ← Category.assoc]
          dsimp only [Functor.id_obj]
          rw [Types.binaryCoproductIso_inl_comp_hom]
          rfl
        · rw [coprod.inr_desc_assoc, Category.id_comp, ← Category.assoc, ← Category.assoc]
          dsimp only [Functor.id_obj]
          rw [Types.binaryCoproductIso_inr_comp_hom]
          rfl
      have hnat :
          coprod.map (𝟙 E) (T.map (Types.binaryCoproductIso E X).hom) ≫
              (Types.binaryCoproductIso E (T.obj (E ⊕ X))).hom =
            (Types.binaryCoproductIso E (T.obj (E ⨿ X))).hom ≫
              ↾Sum.map _root_.id (T.map (Types.binaryCoproductIso E X).hom) := by
        apply coprod.hom_ext
        · rw [coprod.inl_map_assoc, Category.id_comp, Types.binaryCoproductIso_inl_comp_hom,
            ← Category.assoc, Types.binaryCoproductIso_inl_comp_hom]
          rfl
        · rw [coprod.inr_map_assoc, Types.binaryCoproductIso_inr_comp_hom,
            ← Category.assoc, Types.binaryCoproductIso_inr_comp_hom]
          rfl
      refine (congrArg (· ≫ T.map (Types.binaryCoproductIso E X).hom)
        (cccErrorTMonad_μ_app E T X)).trans ?_
      change (T.map (coprod.desc (T.η.app E ≫ T.map coprod.inl)
            (𝟙 (T.obj (E ⨿ X)))) ≫ T.μ.app (E ⨿ X)) ≫
          T.map (Types.binaryCoproductIso E X).hom =
        (T.map (coprod.map (𝟙 E) (T.map (Types.binaryCoproductIso E X).hom)) ≫
          T.map (Types.binaryCoproductIso E (T.obj (E ⊕ X))).hom) ≫
          T.map (↾Sum.elim (T.η.app E ≫ T.map (↾Sum.inl)) _root_.id) ≫
          T.μ.app (E ⊕ X)
      rw [Category.assoc, ← T.μ.naturality]
      dsimp only [Functor.comp_map]
      rw [← Category.assoc, ← T.map_comp, heps]
      simp only [T.map_comp, Category.assoc]
      rw [← Category.assoc (T.map (coprod.map (𝟙 E) (T.map (Types.binaryCoproductIso E X).hom))),
        ← T.map_comp, hnat, T.map_comp, Category.assoc])

/-- Step 1 of Manzyuk's Haskell `join` derivation: unfolding `join` and `fmap` in
`errorTMonad_μ_apply` via `monadBind`. -/
theorem errorTMonad_μ_step_eta_id (E : Type u) (T : Monad (Type u)) (X : Type u)
    (z : T.obj (E ⊕ T.obj (E ⊕ X))) :
    (dsimp% (errorTMonad E T).μ.app X z) =
      monadBind T
        (monadBind T z
          (fun y ↦ T.η.app (T.obj (E ⊕ X))
            (Sum.elim (fun e ↦ T.map (↾Sum.inl) (T.η.app E e)) _root_.id y)))
        _root_.id := by
  rw [errorTMonad_μ_apply, μ_app_eq_monadBind_id, map_eq_monadBind_pure]
  rfl

/-- Step 2 of the Haskell `join` derivation: applying the monad associativity axiom to reassociate
`monadBind`. -/
theorem errorTMonad_μ_step_assoc (E : Type u) (T : Monad (Type u)) (X : Type u)
    (z : T.obj (E ⊕ T.obj (E ⊕ X))) :
    (dsimp% (errorTMonad E T).μ.app X z) =
      monadBind T z
        (fun y ↦ monadBind T
          (T.η.app (T.obj (E ⊕ X))
            (Sum.elim (fun e ↦ T.map (↾Sum.inl) (T.η.app E e)) _root_.id y))
          _root_.id) := by
  rw [errorTMonad_μ_step_eta_id, monadBind_assoc]

/-- Step 3 of the Haskell `join` derivation: applying left unit to collapse `join z = z >>= eps`. -/
theorem errorTMonad_μ_step_bind_eps (E : Type u) (T : Monad (Type u)) (X : Type u)
    (z : T.obj (E ⊕ T.obj (E ⊕ X))) :
    (dsimp% (errorTMonad E T).μ.app X z) =
      monadBind T z (Sum.elim (fun e ↦ T.map (↾Sum.inl) (T.η.app E e)) _root_.id) := by
  rw [errorTMonad_μ_step_assoc]
  simp only [monadBind_pure_left, _root_.id_eq]
  rfl

/-- Step 4 of the Haskell `join` derivation: expanding `either` (`Sum.elim`) by case analysis on
`E ⊕ T (E ⊕ X)`. -/
theorem errorTMonad_μ_step_cases (E : Type u) (T : Monad (Type u)) (X : Type u)
    (z : T.obj (E ⊕ T.obj (E ⊕ X))) :
    (dsimp% (errorTMonad E T).μ.app X z) =
      monadBind T z (fun y ↦ match y with
        | Sum.inl e => T.map (↾Sum.inl) (T.η.app E e)
        | Sum.inr c => c) := by
  rw [errorTMonad_μ_step_bind_eps]
  congr 1
  funext y
  cases y <;> rfl

/-- Step 5 of the Haskell `join` derivation: using naturality of `return`
(`T.map Sum.inl ∘ T.η.app E = T.η.app (E ⊕ X) ∘ Sum.inl`) to obtain the `ExceptT` / `ErrorT`
multiplication formula. -/
theorem errorTMonad_μ_eq_monadBind (E : Type u) (T : Monad (Type u)) (X : Type u)
    (z : T.obj (E ⊕ T.obj (E ⊕ X))) :
    (dsimp% (errorTMonad E T).μ.app X z) =
      monadBind T z (fun y ↦ match y with
        | Sum.inl e => T.η.app (E ⊕ X) (Sum.inl e)
        | Sum.inr c => c) := by
  rw [errorTMonad_μ_step_cases]
  congr 1
  funext y
  cases y with
  | inl e => exact (ConcreteCategory.congr_hom (T.η.naturality (↾Sum.inl)) e).symm
  | inr _ => rfl

/-- Explicit Kleisli bind formula for `errorTMonad E T`:
`c >>= k = monadBind T c (Sum.elim (fun e ↦ T.η.app (E ⊕ Y) (Sum.inl e)) k)`. -/
theorem errorTMonad_monadBind (E : Type u) (T : Monad (Type u)) {X Y : Type u}
    (c : T.obj (E ⊕ X)) (k : X → T.obj (E ⊕ Y)) :
    (show T.obj (E ⊕ Y) from monadBind (errorTMonad E T) c k) =
      monadBind T c (fun y ↦ match y with
        | Sum.inl e => T.η.app (E ⊕ Y) (Sum.inl e)
        | Sum.inr x => k x) := by
  change (dsimp% (errorTMonad E T).μ.app Y ((errorTMonad E T).map (↾k) c)) = _
  rw [errorTMonad_μ_eq_monadBind]
  change monadBind T (T.map (↾Sum.map _root_.id k) c) _ = _
  rw [map_eq_monadBind_pure, monadBind_assoc]
  congr 1
  funext y
  rw [monadBind_pure_left]
  cases y <;> rfl

end ErrorMonadTransformer

section ExceptTComparisonAndWitness

/-- Canonical equivalence `E ⊕ X ≃ Except E X` identifying `Sum.inl e ↔ Except.error e` and
`Sum.inr x ↔ Except.ok x`. -/
@[expose] def exceptEquivSum (E X : Type u) : E ⊕ X ≃ Except E X where
  toFun := Sum.elim Except.error Except.ok
  invFun
    | Except.error e => Sum.inl e
    | Except.ok x => Sum.inr x
  left_inv s := by cases s <;> rfl
  right_inv r := by cases r <;> rfl

@[simp]
lemma exceptEquivSum_inl (E X : Type u) (e : E) :
    exceptEquivSum E X (Sum.inl e) = Except.error e :=
  rfl

@[simp]
lemma exceptEquivSum_inr (E X : Type u) (x : X) :
    exceptEquivSum E X (Sum.inr x) = Except.ok x :=
  rfl

@[simp]
lemma exceptEquivSum_symm_error (E X : Type u) (e : E) :
    (exceptEquivSum E X).symm (Except.error e) = Sum.inl e :=
  rfl

@[simp]
lemma exceptEquivSum_symm_ok (E X : Type u) (x : X) :
    (exceptEquivSum E X).symm (Except.ok x) = Sum.inr x :=
  rfl

/-- Canonical monad isomorphism `errorTMonad E (ofTypeMonad m) ≅ ofTypeMonad (ExceptT E m)`
for any lawful monad `m`, realizing Manzyuk's identification with `ErrorT e m` in Section 6. -/
@[expose] def errorTMonadIso (E : Type u) (m : Type u → Type u)
    [_root_.Monad m] [LawfulMonad m] :
    errorTMonad E (ofTypeMonad m) ≅ ofTypeMonad (ExceptT E m) :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        let e : (errorTMonad E (ofTypeMonad m)).obj X ≃ (ofTypeMonad (ExceptT E m)).obj X :=
          { toFun := fun (c : m (E ⊕ X)) ↦ ExceptT.mk (exceptEquivSum E X <$> c)
            invFun := fun (c : ExceptT E m X) ↦
              ((exceptEquivSum E X).symm <$> c.run : m (E ⊕ X))
            left_inv := fun (c : m (E ⊕ X)) ↦ by
              change (exceptEquivSum E X).symm <$> (exceptEquivSum E X <$> c) = c
              have h : (fun a ↦ (exceptEquivSum E X).symm ((exceptEquivSum E X) a)) =
                  _root_.id :=
                funext fun s ↦ by cases s <;> rfl
              rw [Functor.map_map]
              change (fun a ↦ (exceptEquivSum E X).symm ((exceptEquivSum E X) a)) <$> c = c
              rw [h, id_map]
            right_inv := fun (c : ExceptT E m X) ↦ by
              apply ExceptT.ext
              change exceptEquivSum E X <$> ((exceptEquivSum E X).symm <$> c.run) = c.run
              have h : (fun a ↦ exceptEquivSum E X ((exceptEquivSum E X).symm a)) =
                  _root_.id :=
                funext fun r ↦ by cases r <;> rfl
              rw [Functor.map_map]
              change (fun a ↦ exceptEquivSum E X ((exceptEquivSum E X).symm a)) <$> c.run = c.run
              rw [h, id_map] }
        Equiv.toIso e)
      fun {X Y} f ↦ by
        ext (c : m (E ⊕ X))
        apply ExceptT.ext
        change exceptEquivSum E Y <$> (Sum.map _root_.id f <$> c) =
          (f <$> ExceptT.mk (exceptEquivSum E X <$> c)).run
        rw [ExceptT.run_map]
        change exceptEquivSum E Y <$> (Sum.map _root_.id f <$> c) =
          Except.map f <$> (exceptEquivSum E X <$> c)
        rw [Functor.map_map, Functor.map_map]
        congr 1
        funext s
        cases s <;> rfl)
    (fun X ↦ by
      ext (x : X)
      apply ExceptT.ext
      change exceptEquivSum E X <$> (pure (Sum.inr x) : m (E ⊕ X)) =
        (pure x : ExceptT E m X).run
      rw [map_pure, exceptEquivSum_inr, ExceptT.run_pure])
    (fun X ↦ by
      ext (z : m (E ⊕ m (E ⊕ X)))
      apply ExceptT.ext
      have hz :
          (errorTMonad E (ofTypeMonad m)).μ.app X z =
            z >>= fun y ↦ match y with
              | Sum.inl e => pure (Sum.inl e)
              | Sum.inr c => c := by
        refine (errorTMonad_μ_apply_eta E (ofTypeMonad m) X z).trans ?_
        change joinM (Sum.elim (fun e ↦ pure (Sum.inl e)) _root_.id <$> z) = _
        simp only [joinM, bind_map_left]
        congr 1
        funext y
        cases y <;> rfl
      let toE : ∀ Y, m (E ⊕ Y) → ExceptT E m Y := fun _ c ↦
        ExceptT.mk (exceptEquivSum E _ <$> c)
      change (toE X ((errorTMonad E (ofTypeMonad m)).μ.app X z)).run =
        (joinM (toE (ExceptT E m X) (Sum.map _root_.id (toE X) <$> z))).run
      rw [hz]
      have hlhs :
          (toE X (z >>= fun y ↦ match y with
              | Sum.inl e => pure (Sum.inl e)
              | Sum.inr c => c)).run =
            z >>= fun y ↦ match y with
              | Sum.inl e => pure (Except.error e)
              | Sum.inr c => exceptEquivSum E X <$> c := by
        change exceptEquivSum E X <$>
            (z >>= fun y ↦ match y with
              | Sum.inl e => pure (Sum.inl e)
              | Sum.inr c => c) = _
        rw [map_eq_pure_bind, bind_assoc]
        refine congrArg (z >>= ·) (funext fun y ↦ ?_)
        cases y with
        | inl e =>
          rw [pure_bind]
          rfl
        | inr c =>
          exact (map_eq_pure_bind (exceptEquivSum E X) c).symm
      have hrhs :
          (joinM (toE (ExceptT E m X) (Sum.map _root_.id (toE X) <$> z))).run =
            z >>= fun y ↦ match y with
              | Sum.inl e => pure (Except.error e)
              | Sum.inr c => exceptEquivSum E X <$> c := by
        have hjoin :
            (joinM (toE (ExceptT E m X) (Sum.map _root_.id (toE X) <$> z))).run =
              (toE (ExceptT E m X) (Sum.map _root_.id (toE X) <$> z)).run >>= fun
                | Except.ok c => c.run
                | Except.error e => pure (Except.error e) := by
          simp only [joinM, ExceptT.run_bind, id_eq]
          congr 1
          funext x
          cases x <;> rfl
        rw [hjoin]
        change (exceptEquivSum E (ExceptT E m X) <$> (Sum.map _root_.id (toE X) <$> z)) >>= _ = _
        rw [Functor.map_map, map_eq_pure_bind, bind_assoc]
        refine congrArg (z >>= ·) (funext fun y ↦ ?_)
        cases y with
        | inl e =>
          rw [pure_bind]
          rfl
        | inr c =>
          rw [pure_bind]
          rfl
      exact hlhs.trans hrhs.symm)

@[simp]
lemma errorTMonadIso_hom_apply (E : Type u) (m : Type u → Type u) [_root_.Monad m] [LawfulMonad m]
    (X : Type u) (c : m (E ⊕ X)) :
    ((dsimp% (errorTMonadIso E m).hom.app X c) : ExceptT E m X).run =
      exceptEquivSum E X <$> c :=
  rfl

@[simp]
lemma errorTMonadIso_inv_apply (E : Type u) (m : Type u → Type u) [_root_.Monad m] [LawfulMonad m]
    (X : Type u) (c : ExceptT E m X) :
    (dsimp% (errorTMonadIso E m).inv.app X c) = (exceptEquivSum E X).symm <$> c.run :=
  rfl

/-- Concrete non-vacuity witness on `ExceptT String Option`: verifies error short-circuiting,
underlying `Option.none` failure propagation, and success binding under `errorTMonadIso`. -/
theorem errorTMonad_string_option_witness :
    let okComp : (errorTMonad String (ofTypeMonad Option)).obj ℕ := some (Sum.inr 5)
    let errComp : (errorTMonad String (ofTypeMonad Option)).obj ℕ := some (Sum.inl "bad")
    let noneComp : (errorTMonad String (ofTypeMonad Option)).obj ℕ := none
    let cont : ℕ → (errorTMonad String (ofTypeMonad Option)).obj Bool :=
      fun n ↦ if n = 0 then some (Sum.inl "zero") else some (Sum.inr (decide (n > 3)))
    ((dsimp% (errorTMonadIso String Option).hom.app Bool
          (monadBind (errorTMonad String (ofTypeMonad Option)) errComp cont)) :
          ExceptT String Option Bool).run =
        some (Except.error "bad") ∧
      ((dsimp% (errorTMonadIso String Option).hom.app Bool
          (monadBind (errorTMonad String (ofTypeMonad Option)) noneComp cont)) :
          ExceptT String Option Bool).run = none ∧
      ((dsimp% (errorTMonadIso String Option).hom.app Bool
          (monadBind (errorTMonad String (ofTypeMonad Option)) okComp cont)) :
          ExceptT String Option Bool).run =
        some (Except.ok true) ∧
      ((dsimp% (errorTMonadIso String Option).hom.app Bool
          (monadBind (errorTMonad String (ofTypeMonad Option)) okComp cont)) :
          ExceptT String Option Bool) =
        ((show ExceptT String Option ℕ from
            dsimp% (errorTMonadIso String Option).hom.app ℕ okComp) >>=
          fun n ↦ (show ExceptT String Option Bool from
            dsimp% (errorTMonadIso String Option).hom.app Bool (cont n))) := by
  intro okComp errComp noneComp cont
  exact ⟨rfl, rfl, rfl, rfl⟩

end ExceptTComparisonAndWitness

end Papers.arxiv_2503_20024
