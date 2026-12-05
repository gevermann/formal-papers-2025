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
public import PaperLib.CategoryTheory.Monad.Strong
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monad.EquivMon
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.Control.Monad.Basic

/-!
# Reader Monad Transformer via Parametrized Categories and Strong Monads

This module formalizes Section 5 of Oleksandr Manzyuk, *Calculating monad transformers with
category theory* (`arXiv:2503.20024v1`), under standard Lean axioms.

Given a cartesian monoidal category `C` and an environment object `E : C`, we construct the
parametrized category `EnvCat C E` whose objects are those of `C` and whose morphisms from `X` to
`Y` are morphisms `X ⊗ E ⟶ Y` in `C`, with identity `fst X E` and diagrammatic composition
matching Manzyuk's diagonal-associator formula. Whenever `E` is closed (`[Closed E]`), the
extension functor `envFree C E : C ⥤ EnvCat C E` is left adjoint to
`envForget C E : EnvCat C E ⥤ C` sending `X` to `E ⟹ X`, yielding the reader monad
`cccReaderMonad C E`. Every monad `T : Monad C` equipped with a right tensorial strength
`τ : T.RightStrength` lifts to a monad `liftMonadToEnvCat E τ` on `EnvCat C E` via Manzyuk's
three diagrams. Translating along `envAdj (Type u) E` yields `readerTMonad E T τ`, whose
multiplication matches the step-by-step Haskell `do`-notation derivation and is canonically
isomorphic (`readerTMonadIso`) to `ofTypeMonad (ReaderT E m)`. Finally, we formalize Remarks 5.1
and 5.2: the monoidal functor `internalHom : Cᵒᵖ ⥤ (C ⥤ C)` maps the canonical comonoid
structure on `E` (viewed as a monoid in `Cᵒᵖ`) to a monad isomorphic to `cccReaderMonad C E`,
and `EnvCat C E` is isomorphic (`envCatIsoKleisli`) to `Kleisli (cccReaderMonad C E)` compatibly
with both adjunctions.

## Main declarations

- `Papers.arxiv_2503_20024.EnvCat`, `Papers.arxiv_2503_20024.EnvCat.category`: the
  parametrized category `D` with morphisms `X.unop ⊗ E ⟶ Y.unop` in any cartesian monoidal
  category `C`.
- `Papers.arxiv_2503_20024.envFree`, `Papers.arxiv_2503_20024.envForget`,
  `Papers.arxiv_2503_20024.envAdj`, `Papers.arxiv_2503_20024.cccReaderMonad`: the
  adjunction `F ⊣ U` between `C` and `EnvCat C E` and the induced reader monad `X ↦ E ⟹ X`.
- `Papers.arxiv_2503_20024.liftFunctorToEnvCat`,
  `Papers.arxiv_2503_20024.liftMonadToEnvCat`: lifting of any strong monad `(T, τ)` on `C`
  to `EnvCat C E` via Manzyuk's diagrammatic proofs.
- `Papers.arxiv_2503_20024.readerTMonad`, `Papers.arxiv_2503_20024.readerTMonad_haskell_step1`,
  `Papers.arxiv_2503_20024.readerTMonad_μ_eq_monadBind`,
  `Papers.arxiv_2503_20024.readerTMonadIso`,
  `Papers.arxiv_2503_20024.readerTMonadIso_nat_option`,
  `Papers.arxiv_2503_20024.readerTMonad_nat_option_witness`: translation along `envAdj`, the
  Haskell `join`/`bind` derivation, the `MonadIso` with `ofTypeMonad (ReaderT E m)`, and a
  concrete `ReaderT Nat Option` witness.
- `Papers.arxiv_2503_20024.internalHomMonoidal`,
  `Papers.arxiv_2503_20024.monadOfComon`,
  `Papers.arxiv_2503_20024.monadOfComonIsoCCCReader`: Remark 5.1 explaining `X ↦ E ⟹ X` as
  the image of the canonical monoid `(cartesianComon C).obj E` in `Cᵒᵖ` under the monoidal
  functor `internalHom : Cᵒᵖ ⥤ (C ⥤ C)`.
- `Papers.arxiv_2503_20024.envCatEquivKleisli`,
  `Papers.arxiv_2503_20024.envCatIsoKleisli`,
  `Papers.arxiv_2503_20024.envFree_comp_envCatToKleisli`,
  `Papers.arxiv_2503_20024.envCatToKleisli_comp_fromKleisli`: Remark 5.2 identifying
  `EnvCat C E` with `Kleisli (cccReaderMonad C E)` and intertwining the adjunctions `envAdj` and
  `Kleisli.Adjunction.adj`.

## Source correspondence

All references point to `calc-mts-with-cat-th.tex`
(`arXiv:2503.20024v1`), Section 5:
- Parametrized category `D` (L646–666): `EnvCat`, `EnvCat.category`, `EnvCat.comp_type_apply`.
- Adjunction `F ⊣ U` and reader monad (L667–695): `envFree`, `envForget`, `envAdj`,
  `cccReaderMonad`, `cccReaderMonad_type_η`, `cccReaderMonad_type_μ`.
- Lifting a strong monad `(T, τ)` to `D` (L697–835): `liftFunctorToEnvCat`,
  `liftFunctorToEnvCat_map_comp`, `liftFunctorToEnvCat_map_id`,
  `liftFunctorToEnvCat_mu_naturality`, `liftMonadToEnvCat`.
- Reader monad transformer & Haskell derivation (L836–890): `readerTMonad`,
  `readerTMonad_η_apply`, `readerTMonad_μ_apply`, `readerTMonad_haskell_step1`–`step6`,
  `readerTMonad_μ_eq_monadBind`, `readerTMonadIso`.
- Remark 5.1 (L891–908): `internalHomMonoidal`, `monadOfComon`, `monadOfComonIsoCCCReader`.
- Remark 5.2 (L910–923): `envCatToKleisli`, `kleisliToEnvCat`, `envCatEquivKleisli`,
  `envCatIsoKleisli`, `envFree_comp_envCatToKleisli`, `envCatToKleisli_comp_fromKleisli`.

## Formalization Notes

Three minor typographical slips in Section 5 of `calc-mts-with-cat-th.tex` (`arXiv:2503.20024v1`)
are recorded:
1. L660: the codomain of `g` at the end of the composition diagram for `g * f` is printed as `X`
   instead of `Z` (`g : Y × E → Z`).
2. L691: the codomain of the unit `η_X` is printed as `FUX = X^E` instead of `UFX = X^E`.
3. L821: the rightmost vertical arrow `T T Y → T Y` in the diagram for naturality of `m^{\bar T}`
   is labeled `t^T_Y` instead of `m^T_Y`.
-/

public section

namespace Papers.arxiv_2503_20024

open CategoryTheory Category MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  CartesianClosed

universe v u u₁ v₁

section ParametrizedCategory

/-- Objects of the parametrized category `D` associated with an environment object `E : C`
(same objects as `C`, wrapped to distinguish the category structure). -/
@[ext]
structure EnvCat (C : Type u₁) (E : C) where
  /-- Construct an object of `EnvCat C E` from an object of `C`. -/
  of ::
  /-- Underlying object in `C`. -/
  unop : C

namespace EnvCat

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] {E : C}

/-- Morphisms in `EnvCat C E` from `X` to `Y` are morphisms `X.unop ⊗ E ⟶ Y.unop` in `C`. -/
@[ext]
structure Hom (X Y : EnvCat C E) where
  /-- Underlying morphism `X.unop ⊗ E ⟶ Y.unop` in `C`. -/
  toHom : X.unop ⊗ E ⟶ Y.unop

/-- Identity morphism `fst X.unop E : X.unop ⊗ E ⟶ X.unop` in `EnvCat C E`. -/
@[expose] def idHom (X : EnvCat C E) : Hom X X :=
  ⟨fst X.unop E⟩

/-- Diagrammatic composition in `EnvCat C E`:
`(X ◁ lift (𝟙 E) (𝟙 E)) ≫ (α_ X E E).inv ≫ (f ▷ E) ≫ g`. -/
@[expose] def compHom {X Y Z : EnvCat C E} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨(X.unop ◁ lift (𝟙 E) (𝟙 E)) ≫ (α_ X.unop E E).inv ≫ (f.toHom ▷ E) ≫ g.toHom⟩

@[simp]
lemma idHom_toHom (X : EnvCat C E) : (idHom X).toHom = fst X.unop E := rfl

lemma compHom_toHom {X Y Z : EnvCat C E} (f : Hom X Y) (g : Hom Y Z) :
    (compHom f g).toHom =
      (X.unop ◁ lift (𝟙 E) (𝟙 E)) ≫ (α_ X.unop E E).inv ≫ (f.toHom ▷ E) ≫ g.toHom :=
  rfl

private lemma envAssocLift (A : C) :
    (A ◁ lift (𝟙 E) (𝟙 E)) ≫ (α_ A E E).inv = lift (𝟙 (A ⊗ E)) (snd A E) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp

private lemma compHom_toHom_eq_lift {X Y Z : EnvCat C E} (f : Hom X Y) (g : Hom Y Z) :
    (compHom f g).toHom = lift f.toHom (snd X.unop E) ≫ g.toHom := by
  rw [compHom_toHom, reassoc_of% (envAssocLift X.unop), lift_whiskerRight_assoc, Category.id_comp]

/-- Category structure on `EnvCat C E` for any cartesian monoidal category `C`. -/
@[instance_reducible, expose]
def category : Category (EnvCat C E) where
  Hom X Y := Hom X Y
  id X := idHom X
  comp f g := compHom f g
  id_comp f := by
    ext
    rw [compHom_toHom_eq_lift, idHom_toHom, lift_fst_snd, Category.id_comp]
  comp_id f := by
    ext
    rw [compHom_toHom_eq_lift, idHom_toHom, lift_fst]
  assoc f g h := by
    ext
    simp only [compHom_toHom_eq_lift]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp

@[instance_reducible]
instance instCategory : Category (EnvCat C E) := EnvCat.category

@[ext]
lemma hom_ext {X Y : EnvCat C E} {f g : X ⟶ Y} (h : f.toHom = g.toHom) : f = g :=
  Hom.ext h

@[simp]
lemma id_toHom (X : EnvCat C E) : (𝟙 X : X ⟶ X).toHom = fst X.unop E := rfl

lemma comp_toHom {X Y Z : EnvCat C E} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom =
      (X.unop ◁ lift (𝟙 E) (𝟙 E)) ≫ (α_ X.unop E E).inv ≫ (f.toHom ▷ E) ≫ g.toHom :=
  rfl

lemma comp_toHom_eq_lift {X Y Z : EnvCat C E} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = lift f.toHom (snd X.unop E) ≫ g.toHom :=
  compHom_toHom_eq_lift f g

/-- On `Type u`, the identity morphism in `EnvCat (Type u) E` sends `(x, e)` to `x`. -/
lemma id_type_apply {E : Type u} (X : EnvCat (Type u) E) (x : X.unop) (e : E) :
    (𝟙 X : X ⟶ X).toHom (x, e) = x :=
  rfl

/-- On `Type u`, composition in `EnvCat (Type u) E` satisfies
`(f ≫ g).toHom (x, e) = g.toHom (f.toHom (x, e), e)`. -/
@[simp]
lemma comp_type_apply {E : Type u} {X Y Z : EnvCat (Type u) E}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.unop) (e : E) :
    (f ≫ g).toHom (x, e) = g.toHom (f.toHom (x, e), e) := by
  rw [comp_toHom_eq_lift]
  rfl

end EnvCat

end ParametrizedCategory

noncomputable section

section ReaderAdjunction

open EnvCat

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]

/-- Cartesian product symmetry `A ⊗ B ⟶ B ⊗ A` defined via `lift (snd A B) (fst A B)`. -/
@[expose] def swapCart (A B : C) : A ⊗ B ⟶ B ⊗ A :=
  lift (snd A B) (fst A B)

@[simp]
lemma swapCart_fst (A B : C) : swapCart A B ≫ fst B A = snd A B :=
  lift_fst _ _

@[simp]
lemma swapCart_snd (A B : C) : swapCart A B ≫ snd B A = fst A B :=
  lift_snd _ _

@[simp]
lemma swapCart_swapCart (A B : C) : swapCart A B ≫ swapCart B A = 𝟙 (A ⊗ B) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]

@[simp]
lemma swapCart_lift {T A B : C} (f : T ⟶ A) (g : T ⟶ B) :
    lift f g ≫ swapCart A B = lift g f := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]

@[simp]
lemma swapCart_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ swapCart A' B' = swapCart A B ≫ (g ⊗ₘ f) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]

variable (C) (E : C)

/-- Free/extension functor `F : C ⥤ EnvCat C E` mapping `X ↦ ⟨X⟩` and `f : X ⟶ Y` to
`fst X E ≫ f`. -/
@[implicit_reducible, expose] def envFree : C ⥤ EnvCat C E where
  obj X := ⟨X⟩
  map f := ⟨fst _ E ≫ f⟩
  map_id X := by
    apply EnvCat.hom_ext
    simp
  map_comp {X Y Z} f g := by
    apply EnvCat.hom_ext
    rw [comp_toHom_eq_lift]
    simp

@[simp]
lemma envFree_obj_unop (X : C) : ((envFree C E).obj X).unop = X := rfl

@[simp]
lemma envFree_map_toHom {X Y : C} (f : X ⟶ Y) :
    ((envFree C E).map f).toHom = fst X E ≫ f := rfl

section ClosedEnvironment

variable [Closed E]

/-- Counit component `ε_X : ⟨E ⟹ X.unop⟩ ⟶ X` in `EnvCat C E`, represented by evaluation
`ev : (E ⟹ X.unop) ⊗ E ⟶ X.unop`. -/
@[expose] def envAdjCounitApp (X : EnvCat C E) :
    (envFree C E).obj (E ⟹ X.unop) ⟶ X :=
  ⟨swapCart (E ⟹ X.unop) E ≫ (ihom.ev E).app X.unop⟩

@[simp]
lemma envAdjCounitApp_toHom (X : EnvCat C E) :
    (envAdjCounitApp C E X).toHom = swapCart (E ⟹ X.unop) E ≫ (ihom.ev E).app X.unop := rfl

private lemma envForget_eq_lift_aux (A B : EnvCat C E) (h : A ⟶ B) :
    swapCart E (E ⟹ A.unop) ≫ (envAdjCounitApp C E A ≫ h).toHom =
      lift ((ihom.ev E).app A.unop) (fst E (E ⟹ A.unop)) ≫ h.toHom := by
  rw [comp_toHom_eq_lift, envAdjCounitApp_toHom]
  change swapCart E (E ⟹ A.unop) ≫
      lift (swapCart (E ⟹ A.unop) E ≫ (ihom.ev E).app A.unop)
        (snd (E ⟹ A.unop) E) ≫ h.toHom = _
  rw [← Category.assoc]
  congr 1
  rw [comp_lift]
  apply CartesianMonoidalCategory.hom_ext
  · simp [← Category.assoc]
  · simp

/-- Forgetful/exponential functor `U : EnvCat C E ⥤ C` sending `⟨X⟩` to `E ⟹ X` (`X^E`)
and `f : X ⊗ E ⟶ Y` to `curry (swap ≫ (ev * f))` matching Manzyuk L677–680. -/
@[implicit_reducible, expose] def envForget : EnvCat C E ⥤ C where
  obj X := E ⟹ X.unop
  map {X Y} f := curry (swapCart E (E ⟹ X.unop) ≫ (envAdjCounitApp C E X ≫ f).toHom)
  map_id X := by
    apply uncurry_injective
    simp only [uncurry_curry, uncurry_id_eq_ev, Category.comp_id]
    rw [envAdjCounitApp_toHom, ← Category.assoc, swapCart_swapCart, Category.id_comp]
  map_comp {X Y Z} f g := by
    apply uncurry_injective
    simp only [uncurry_curry, uncurry_natural_left]
    rw [envForget_eq_lift_aux C E X Y f, envForget_eq_lift_aux C E Y Z g,
      envForget_eq_lift_aux C E X Z (f ≫ g), comp_toHom_eq_lift]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    have hev : E ◁ curry (lift ((ihom.ev E).app X.unop) (fst E (E ⟹ X.unop)) ≫ f.toHom) ≫
        (ihom.ev E).app Y.unop =
        lift ((ihom.ev E).app X.unop) (fst E (E ⟹ X.unop)) ≫ f.toHom := by
      simp only [whiskerLeft_curry_ihom_ev_app]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_lift, lift_fst]
      exact hev.symm
    · simp

@[simp]
lemma envForget_obj (X : EnvCat C E) : (envForget C E).obj X = (E ⟹ X.unop) := rfl

lemma envForget_map_eq_diag {X Y : EnvCat C E} (f : X ⟶ Y) :
    (envForget C E).map f =
      curry (swapCart E (E ⟹ X.unop) ≫
        ((E ⟹ X.unop) ◁ lift (𝟙 E) (𝟙 E)) ≫ (α_ (E ⟹ X.unop) E E).inv ≫
        ((swapCart (E ⟹ X.unop) E ≫ (ihom.ev E).app X.unop) ▷ E) ≫ f.toHom) :=
  rfl

lemma envForget_map_eq_lift {X Y : EnvCat C E} (f : X ⟶ Y) :
    (envForget C E).map f =
      curry (lift ((ihom.ev E).app X.unop) (fst E (E ⟹ X.unop)) ≫ f.toHom) := by
  change curry (swapCart E (E ⟹ X.unop) ≫ (envAdjCounitApp C E X ≫ f).toHom) = _
  rw [envForget_eq_lift_aux C E X Y f]

/-- Unit natural transformation `η_X = curry (snd E X) : X ⟶ E ⟹ X` of `envAdj C E`. -/
@[expose] def envAdjUnit : 𝟭 C ⟶ envFree C E ⋙ envForget C E where
  app X := curry (snd E X)
  naturality X Y f := by
    apply uncurry_injective
    dsimp
    rw [envForget_map_eq_lift]
    simp [uncurry_natural_left]

@[simp]
lemma envAdjUnit_app (X : C) : (envAdjUnit C E).app X = curry (snd E X) := rfl

/-- Counit natural transformation `ε : envForget C E ⋙ envFree C E ⟶ 𝟭 (EnvCat C E)` of
`envAdj C E`. -/
@[expose] def envAdjCounit : envForget C E ⋙ envFree C E ⟶ 𝟭 (EnvCat C E) where
  app X := envAdjCounitApp C E X
  naturality X Y f := by
    apply EnvCat.hom_ext
    rw [Functor.comp_map, Functor.id_map, EnvCat.comp_toHom_eq_lift, EnvCat.comp_toHom_eq_lift,
      envFree_map_toHom, envForget_map_eq_lift, envAdjCounitApp_toHom, envAdjCounitApp_toHom]
    have h1 : lift (fst ((envForget C E).obj X) E ≫
          curry (lift ((ihom.ev E).app X.unop) (fst E (E ⟹ X.unop)) ≫ f.toHom))
          (snd ((envForget C E ⋙ envFree C E).obj X).unop E) ≫ swapCart (E ⟹ Y.unop) E =
        swapCart (E ⟹ X.unop) E ≫
          (E ◁ curry (lift ((ihom.ev E).app X.unop) (fst E (E ⟹ X.unop)) ≫ f.toHom)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]
    rw [← Category.assoc]
    have h2 : (lift (fst ((envForget C E).obj X) E ≫
          curry (lift ((ihom.ev E).app X.unop) (fst E (E ⟹ X.unop)) ≫ f.toHom))
          (snd ((envForget C E ⋙ envFree C E).obj X).unop E) ≫ swapCart (E ⟹ Y.unop) E) ≫
          (ihom.ev E).app Y.unop =
        (swapCart (E ⟹ X.unop) E ≫
          (E ◁ curry (lift ((ihom.ev E).app X.unop) (fst E (E ⟹ X.unop)) ≫ f.toHom))) ≫
          (ihom.ev E).app Y.unop :=
      congrArg (· ≫ (ihom.ev E).app Y.unop) h1
    rw [h2, Category.assoc, whiskerLeft_curry_ihom_ev_app, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]

@[simp]
lemma envAdjCounit_app_toHom (X : EnvCat C E) :
    ((envAdjCounit C E).app X).toHom =
      swapCart (E ⟹ X.unop) E ≫ (ihom.ev E).app X.unop := rfl

/-- The reader adjunction `envFree C E ⊣ envForget C E` between `C` and `EnvCat C E`
(Manzyuk Section 5, L667–695). -/
@[expose] def envAdj : envFree C E ⊣ envForget C E where
  unit := envAdjUnit C E
  counit := envAdjCounit C E
  left_triangle_components X := by
    apply EnvCat.hom_ext
    simp only [Functor.id_obj, EnvCat.comp_toHom_eq_lift, envFree_map_toHom, envAdjUnit_app,
      envAdjCounit_app_toHom, envFree_obj_unop, EnvCat.id_toHom]
    have h1 : lift (fst X E ≫ curry (snd E X)) (snd X E) ≫ swapCart (E ⟹ X) E =
        swapCart X E ≫ (E ◁ curry (snd E X)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]
    rw [← Category.assoc, h1, Category.assoc, whiskerLeft_curry_ihom_ev_app, swapCart_snd]
  right_triangle_components X := by
    apply uncurry_injective
    simp only [Functor.id_obj, uncurry_natural_left, envForget_map_eq_lift, uncurry_curry,
      envAdjUnit_app, envAdjCounit_app_toHom]
    dsimp only [envForget_obj, envFree_obj_unop]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : (E ◁ curry (snd E (E ⟹ X.unop))) ≫
          lift ((ihom.ev E).app (E ⟹ X.unop)) (fst E (E ⟹ E ⟹ X.unop)) =
        swapCart E (E ⟹ X.unop) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]
    rw [h1, swapCart_swapCart, Category.id_comp]
    exact (uncurry_id_eq_ev E X.unop).symm

/-- Reader monad `X ↦ E ⟹ X` on `C` induced by the adjunction `envAdj C E`. -/
@[expose] def cccReaderMonad : Monad C :=
  (envAdj C E).toMonad

@[simp]
lemma cccReaderMonad_obj (X : C) : (cccReaderMonad C E).obj X = (E ⟹ X) := rfl

@[simp]
lemma cccReaderMonad_map {X Y : C} (f : X ⟶ Y) :
    (cccReaderMonad C E).map f = (ihom E).map f := by
  change (envForget C E).map ((envFree C E).map f) = (ihom E).map f
  apply uncurry_injective
  rw [envForget_map_eq_lift, uncurry_curry, uncurry_ihom_map]
  simp

@[simp]
lemma cccReaderMonad_η_app (X : C) :
    (cccReaderMonad C E).η.app X = curry (snd E X) := rfl

@[simp]
lemma cccReaderMonad_μ_app (X : C) :
    (cccReaderMonad C E).μ.app X =
      curry (lift (fst E (E ⟹ E ⟹ X)) ((ihom.ev E).app (E ⟹ X)) ≫ (ihom.ev E).app X) := by
  change (envForget C E).map (envAdjCounitApp C E ⟨X⟩) = _
  apply uncurry_injective
  rw [envForget_map_eq_lift, uncurry_curry, uncurry_curry, envAdjCounitApp_toHom]
  dsimp only [envFree_obj_unop]
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]

/-- On `Type u`, the unit of `cccReaderMonad (Type u) E` sends `x` to `fun _ ↦ x`. -/
lemma cccReaderMonad_type_η (E X : Type u) (x : X) (e : E) :
    ((show E ⟶ X from (cccReaderMonad (Type u) E).η.app X x) e) = x := by
  rw [cccReaderMonad_η_app]
  rfl

/-- On `Type u`, the multiplication of `cccReaderMonad (Type u) E` sends `h` to `fun e ↦ h e e`. -/
lemma cccReaderMonad_type_μ (E X : Type u) (h : E ⟶ (E ⟶ X)) (e : E) :
    ((show E ⟶ X from (cccReaderMonad (Type u) E).μ.app X h) e) = h e e := by
  rw [cccReaderMonad_μ_app]
  rfl

end ClosedEnvironment

end ReaderAdjunction

section LiftStrongMonad

open EnvCat

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]

/-- Diagrammatic identity-preservation proof for lifting a strong monad `(T, τ)` to `EnvCat C E`
(Manzyuk Section 5, L741–754). -/
theorem liftFunctorToEnvCat_map_id (E : C) {T : Monad C} (τ : T.RightStrength) (X : C) :
    τ.app X E ≫ T.map (fst X E) = fst (T.obj X) E := by
  have hsq : τ.app X E ≫ T.map (X ◁ toUnit E) = (T.obj X ◁ toUnit E) ≫ τ.app X (𝟙_ C) :=
    (τ.naturality_right X (toUnit E)).symm
  rw [← whiskerLeft_toUnit_comp_rightUnitor_hom X E, (T : C ⥤ C).map_comp, reassoc_of% hsq,
    τ.rightUnitor, whiskerLeft_toUnit_comp_rightUnitor_hom]

/-- Diagrammatic composition-preservation proof for lifting a strong monad `(T, τ)` to
`EnvCat C E` (Manzyuk Section 5, L712–735). -/
theorem liftFunctorToEnvCat_map_comp (E : C) {T : Monad C} (τ : T.RightStrength)
    {X Y Z : EnvCat C E} (f : X ⟶ Y) (g : Y ⟶ Z) :
    τ.app X.unop E ≫ T.map (f ≫ g).toHom =
      (compHom
        (⟨τ.app X.unop E ≫ T.map f.toHom⟩ : (⟨T.obj X.unop⟩ : EnvCat C E) ⟶ ⟨T.obj Y.unop⟩)
        (⟨τ.app Y.unop E ≫ T.map g.toHom⟩ :
          (⟨T.obj Y.unop⟩ : EnvCat C E) ⟶ ⟨T.obj Z.unop⟩)).toHom := by
  rw [EnvCat.comp_toHom, compHom_toHom]
  simp only [(T : C ⥤ C).map_comp]
  have h1 :
      τ.app X.unop E ≫ T.map (X.unop ◁ lift (𝟙 E) (𝟙 E)) ≫ T.map (α_ X.unop E E).inv ≫
          T.map (f.toHom ▷ E) ≫ T.map g.toHom =
        (T.obj X.unop ◁ lift (𝟙 E) (𝟙 E)) ≫
          (τ.app X.unop (E ⊗ E) ≫ T.map (α_ X.unop E E).inv) ≫
          T.map (f.toHom ▷ E) ≫ T.map g.toHom := by
    have hnat :
        τ.app X.unop E ≫ T.map (X.unop ◁ lift (𝟙 E) (𝟙 E)) =
          (T.obj X.unop ◁ lift (𝟙 E) (𝟙 E)) ≫ τ.app X.unop (E ⊗ E) :=
      (τ.naturality_right X.unop (lift (𝟙 E) (𝟙 E))).symm
    simp only [Category.assoc]
    rw [← Category.assoc (τ.app X.unop E), hnat, Category.assoc]
  rw [h1]
  have h2 :
      τ.app X.unop (E ⊗ E) ≫ T.map (α_ X.unop E E).inv =
        (α_ (T.obj X.unop) E E).inv ≫ (τ.app X.unop E ▷ E) ≫ τ.app (X.unop ⊗ E) E := by
    simpa only [Category.assoc] using (τ.associator_inv X.unop E E).symm
  rw [h2]
  simp only [Category.assoc]
  congr 2
  have h3 : τ.app (X.unop ⊗ E) E ≫ T.map (f.toHom ▷ E) =
      (T.map f.toHom ▷ E) ≫ τ.app Y.unop E := (τ.naturality_left f.toHom E).symm
  rw [reassoc_of% h3, comp_whiskerRight, Category.assoc]

/-- Lifting of a strong monad `(T, τ)` on `C` to an endofunctor on `EnvCat C E`
(Manzyuk Section 5, L701–763). -/
@[implicit_reducible, expose] def liftFunctorToEnvCat (E : C) {T : Monad C} (τ : T.RightStrength) :
    EnvCat C E ⥤ EnvCat C E where
  obj X := ⟨T.obj X.unop⟩
  map f := ⟨τ.app _ E ≫ T.map f.toHom⟩
  map_id X := by
    apply EnvCat.hom_ext
    exact liftFunctorToEnvCat_map_id E τ X.unop
  map_comp f g := by
    apply EnvCat.hom_ext
    exact liftFunctorToEnvCat_map_comp E τ f g

@[simp]
lemma liftFunctorToEnvCat_obj (E : C) {T : Monad C} (τ : T.RightStrength) (X : EnvCat C E) :
    (liftFunctorToEnvCat E τ).obj X = ⟨T.obj X.unop⟩ := rfl

@[simp]
lemma liftFunctorToEnvCat_map_toHom (E : C) {T : Monad C} (τ : T.RightStrength)
    {X Y : EnvCat C E} (f : X ⟶ Y) :
    ((liftFunctorToEnvCat E τ).map f).toHom = τ.app X.unop E ≫ T.map f.toHom := rfl

/-- Compatibility of `liftFunctorToEnvCat E τ` with `envFree C E`: `F ⋙ lift = T ⋙ F`. -/
@[simp]
lemma liftFunctorToEnvCat_map_envFree (E : C) {T : Monad C} (τ : T.RightStrength)
    {X Y : C} (g : X ⟶ Y) :
    (liftFunctorToEnvCat E τ).map ((envFree C E).map g) = (envFree C E).map (T.map g) := by
  apply EnvCat.hom_ext
  change τ.app X E ≫ T.map (fst X E ≫ g) = fst (T.obj X) E ≫ T.map g
  rw [(T : C ⥤ C).map_comp, reassoc_of% (liftFunctorToEnvCat_map_id E τ X)]

/-- Unit natural transformation `e^{\bar T}_X = F(e^T_X)` on `EnvCat C E` (L767–768). -/
@[expose] def liftMonadUnit (E : C) {T : Monad C} (τ : T.RightStrength) :
    𝟭 (EnvCat C E) ⟶ liftFunctorToEnvCat E τ where
  app X := ⟨fst X.unop E ≫ T.η.app X.unop⟩
  naturality X Y f := by
    apply EnvCat.hom_ext
    simp only [Functor.id_map, EnvCat.comp_toHom_eq_lift, liftFunctorToEnvCat_map_toHom,
      Functor.id_obj, liftFunctorToEnvCat_obj]
    have h1 : lift (fst X.unop E ≫ T.η.app X.unop) (snd X.unop E) = T.η.app X.unop ▷ E := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h1, ← Category.assoc, lift_fst, ← Category.assoc (T.η.app X.unop ▷ E),
      τ.unit X.unop E, CategoryTheory.Monad.unit_naturality]

@[simp]
lemma liftMonadUnit_app (E : C) {T : Monad C} (τ : T.RightStrength) (X : EnvCat C E) :
    (liftMonadUnit E τ).app X = ⟨fst X.unop E ≫ T.η.app X.unop⟩ := rfl

private lemma liftAssocFstCancel (E A : C) :
    (A ◁ lift (𝟙 E) (𝟙 E)) ≫ (α_ A E E).inv ≫ (fst A E ▷ E) = 𝟙 (A ⊗ E) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma liftAssocFstSelfCancel (E A : C) :
    (A ◁ lift (𝟙 E) (𝟙 E)) ≫ (α_ A E E).inv ≫ fst (A ⊗ E) E = 𝟙 (A ⊗ E) := by
  rw [← Category.assoc, envAssocLift, lift_fst]

/-- Naturality of the lifted multiplication `m^{\bar T}_X = F(m^T_X)` via Manzyuk's diagram
(Section 5, L793–828). -/
theorem liftFunctorToEnvCat_mu_naturality (E : C) {T : Monad C} (τ : T.RightStrength)
    {X Y : EnvCat C E} (f : X ⟶ Y) :
    ((liftFunctorToEnvCat E τ).map ((liftFunctorToEnvCat E τ).map f) ≫
        (⟨fst (T.obj (T.obj Y.unop)) E ≫ T.μ.app Y.unop⟩ :
          (⟨T.obj (T.obj Y.unop)⟩ : EnvCat C E) ⟶ ⟨T.obj Y.unop⟩)).toHom =
      ((⟨fst (T.obj (T.obj X.unop)) E ≫ T.μ.app X.unop⟩ :
          (⟨T.obj (T.obj X.unop)⟩ : EnvCat C E) ⟶ ⟨T.obj X.unop⟩) ≫
        (liftFunctorToEnvCat E τ).map f).toHom := by
  rw [EnvCat.comp_toHom, EnvCat.comp_toHom, liftFunctorToEnvCat_map_toHom,
    liftFunctorToEnvCat_map_toHom]
  have hmid :
      ((τ.app (T.obj X.unop) E ≫ T.map (τ.app X.unop E ≫ T.map f.toHom)) ▷ E) ≫
          fst (T.obj (T.obj Y.unop)) E =
        fst (T.obj (T.obj X.unop) ⊗ E) E ≫
          τ.app (T.obj X.unop) E ≫ T.map (τ.app X.unop E ≫ T.map f.toHom) :=
    whiskerRight_fst _ _
  have hlhs_top :
      (T.obj (T.obj X.unop) ◁ lift (𝟙 E) (𝟙 E)) ≫
          (α_ (T.obj (T.obj X.unop)) E E).inv ≫
          ((τ.app (T.obj X.unop) E ≫ T.map (τ.app X.unop E ≫ T.map f.toHom)) ▷ E) ≫
          fst (T.obj (T.obj Y.unop)) E =
        τ.app (T.obj X.unop) E ≫ T.map (τ.app X.unop E) ≫ T.map (T.map f.toHom) := by
    rw [hmid, ← Category.assoc (α_ _ _ _).inv, ← Category.assoc (_ ◁ lift _ _),
      liftAssocFstSelfCancel E (T.obj (T.obj X.unop)), Category.id_comp, (T : C ⥤ C).map_comp]
  have hrhs_left :
      (T.obj (T.obj X.unop) ◁ lift (𝟙 E) (𝟙 E)) ≫
          (α_ (T.obj (T.obj X.unop)) E E).inv ≫
          ((fst (T.obj (T.obj X.unop)) E ≫ T.μ.app X.unop) ▷ E) =
        T.μ.app X.unop ▷ E := by
    rw [comp_whiskerRight, reassoc_of% (liftAssocFstCancel E (T.obj (T.obj X.unop)))]
  dsimp
  have hlhs :
      (T.obj (T.obj X.unop) ◁ lift (𝟙 E) (𝟙 E)) ≫
          (α_ (T.obj (T.obj X.unop)) E E).inv ≫
          ((τ.app (T.obj X.unop) E ≫ T.map (τ.app X.unop E ≫ T.map f.toHom)) ▷ E) ≫
          fst (T.obj (T.obj Y.unop)) E ≫ T.μ.app Y.unop =
        τ.app (T.obj X.unop) E ≫ T.map (τ.app X.unop E) ≫
          T.map (T.map f.toHom) ≫ T.μ.app Y.unop := by
    have h := congrArg (· ≫ T.μ.app Y.unop) hlhs_top
    simpa only [Category.assoc] using h
  have hrhs :
      (T.obj (T.obj X.unop) ◁ lift (𝟙 E) (𝟙 E)) ≫
          (α_ (T.obj (T.obj X.unop)) E E).inv ≫
          ((fst (T.obj (T.obj X.unop)) E ≫ T.μ.app X.unop) ▷ E) ≫
          τ.app X.unop E ≫ T.map f.toHom =
        (T.μ.app X.unop ▷ E) ≫ τ.app X.unop E ≫ T.map f.toHom := by
    have h := congrArg (· ≫ τ.app X.unop E ≫ T.map f.toHom) hrhs_left
    simpa only [Category.assoc] using h
  rw [hlhs, hrhs, CategoryTheory.Monad.mu_naturality C T f.toHom, τ.mul_assoc X.unop E]

/-- Multiplication natural transformation `m^{\bar T}_X = F(m^T_X)` on `EnvCat C E`
(L770–771). -/
@[expose] def liftMonadMul (E : C) {T : Monad C} (τ : T.RightStrength) :
    liftFunctorToEnvCat E τ ⋙ liftFunctorToEnvCat E τ ⟶ liftFunctorToEnvCat E τ where
  app X := ⟨fst (T.obj (T.obj X.unop)) E ≫ T.μ.app X.unop⟩
  naturality _ _ f := EnvCat.hom_ext (liftFunctorToEnvCat_mu_naturality E τ f)

@[simp]
lemma liftMonadMul_app (E : C) {T : Monad C} (τ : T.RightStrength) (X : EnvCat C E) :
    (liftMonadMul E τ).app X = ⟨fst (T.obj (T.obj X.unop)) E ≫ T.μ.app X.unop⟩ := rfl

/-- Lifted monad `\bar T` on `EnvCat C E` associated with a strong monad `(T, τ)` on `C`
(Manzyuk Section 5, L697–835). -/
@[expose] def liftMonadToEnvCat (E : C) {T : Monad C} (τ : T.RightStrength) :
    Monad (EnvCat C E) where
  toFunctor := liftFunctorToEnvCat E τ
  η := liftMonadUnit E τ
  μ := liftMonadMul E τ
  assoc X := by
    apply EnvCat.hom_ext
    change ((liftFunctorToEnvCat E τ).map ((liftMonadMul E τ).app X) ≫
        (liftMonadMul E τ).app X).toHom =
      ((liftMonadMul E τ).app ((liftFunctorToEnvCat E τ).obj X) ≫
        (liftMonadMul E τ).app X).toHom
    rw [EnvCat.comp_toHom_eq_lift, EnvCat.comp_toHom_eq_lift]
    dsimp only [Functor.comp_obj, liftFunctorToEnvCat_obj]
    simp only [liftFunctorToEnvCat_map_toHom, liftMonadMul_app, (T : C ⥤ C).map_comp,
      ← Category.assoc, lift_fst, liftFunctorToEnvCat_map_id]
    simp only [Category.assoc, T.assoc]
  left_unit X := by
    apply EnvCat.hom_ext
    change ((liftMonadUnit E τ).app ((liftFunctorToEnvCat E τ).obj X) ≫
        (liftMonadMul E τ).app X).toHom = fst (T.obj X.unop) E
    rw [EnvCat.comp_toHom_eq_lift]
    dsimp only [Functor.id_obj, liftFunctorToEnvCat_obj]
    simp only [liftMonadUnit_app, liftMonadMul_app, ← Category.assoc, lift_fst]
    rw [Category.assoc, T.left_unit X.unop, Category.comp_id]
  right_unit X := by
    apply EnvCat.hom_ext
    change ((liftFunctorToEnvCat E τ).map ((liftMonadUnit E τ).app X) ≫
        (liftMonadMul E τ).app X).toHom = fst (T.obj X.unop) E
    rw [EnvCat.comp_toHom_eq_lift]
    dsimp only [Functor.id_obj, liftFunctorToEnvCat_obj]
    simp only [liftFunctorToEnvCat_map_toHom, liftMonadUnit_app, liftMonadMul_app,
      (T : C ⥤ C).map_comp]
    rw [← Category.assoc, lift_fst, ← Category.assoc, liftFunctorToEnvCat_map_id,
      Category.assoc, T.right_unit, Category.comp_id]

@[simp]
lemma liftMonadToEnvCat_obj (E : C) {T : Monad C} (τ : T.RightStrength) (X : EnvCat C E) :
    (liftMonadToEnvCat E τ).obj X = ⟨T.obj X.unop⟩ := rfl

@[simp]
lemma liftMonadToEnvCat_map (E : C) {T : Monad C} (τ : T.RightStrength)
    {X Y : EnvCat C E} (f : X ⟶ Y) :
    (liftMonadToEnvCat E τ).map f = ⟨τ.app X.unop E ≫ T.map f.toHom⟩ := rfl

@[simp]
lemma liftMonadToEnvCat_η_app (E : C) {T : Monad C} (τ : T.RightStrength) (X : EnvCat C E) :
    (liftMonadToEnvCat E τ).η.app X = ⟨fst X.unop E ≫ T.η.app X.unop⟩ := rfl

@[simp]
lemma liftMonadToEnvCat_μ_app (E : C) {T : Monad C} (τ : T.RightStrength) (X : EnvCat C E) :
    (liftMonadToEnvCat E τ).μ.app X = ⟨fst (T.obj (T.obj X.unop)) E ≫ T.μ.app X.unop⟩ := rfl

end LiftStrongMonad

section ReaderTransformerType

open EnvCat

/-- Reader monad transformer `P = translateMonad (envAdj (Type u) E) (liftMonadToEnvCat E τ)`
on `Type u` (Manzyuk Section 5, L836–840). -/
@[expose] def readerTMonad (E : Type u) (T : Monad (Type u))
    (τ : T.RightStrength := typeRightStrength T) : Monad (Type u) :=
  translateMonad (envAdj (Type u) E) (liftMonadToEnvCat E τ)

@[simp]
lemma readerTMonad_obj (E : Type u) (T : Monad (Type u)) (τ : T.RightStrength) (X : Type u) :
    (readerTMonad E T τ).obj X = (E ⟶ T.obj X) := rfl

lemma readerTMonad_map_apply (E : Type u) (T : Monad (Type u)) (τ : T.RightStrength)
    {X Y : Type u} (g : X ⟶ Y) (f : E ⟶ T.obj X) (e : E) :
    ((readerTMonad E T τ).map g f).hom e = T.map g (f e) := by
  change (((envForget (Type u) E).map
      ((liftFunctorToEnvCat E τ).map ((envFree (Type u) E).map g))) f).hom e = T.map g (f e)
  rw [liftFunctorToEnvCat_map_envFree, envForget_map_eq_lift]
  rfl

/-- Unit evaluation of `readerTMonad E T τ`: `(e^P_X x) e = e^T_X x` (Manzyuk L842–843). -/
lemma readerTMonad_η_apply (E : Type u) (T : Monad (Type u)) (τ : T.RightStrength)
    {X : Type u} (x : X) (e : E) :
    ((readerTMonad E T τ).η.app X x).hom e = T.η.app X x := by
  have hη : (readerTMonad E T τ).η.app X =
      (envAdjUnit (Type u) E).app X ≫
        (envForget (Type u) E).map ((liftMonadToEnvCat E τ).η.app ⟨X⟩) := rfl
  change (((readerTMonad E T τ).η.app X) x).hom e = T.η.app X x
  rw [hη]
  dsimp only [CategoryTheory.types_comp_apply]
  rw [envForget_map_eq_lift]
  rfl

private lemma readerTMonad_μ_app_eq (E : Type u) (T : Monad (Type u)) (τ : T.RightStrength)
    (X : Type u) :
    (readerTMonad E T τ).μ.app X =
      (envForget (Type u) E).map
          ((liftMonadToEnvCat E τ).map ((envAdjCounit (Type u) E).app ⟨T.obj X⟩)) ≫
        (envForget (Type u) E).map ((liftMonadToEnvCat E τ).μ.app ⟨X⟩) :=
  rfl

/-- Multiplication evaluation of `readerTMonad E T τ` (Manzyuk L844–851):
`(m^P_X h) e = m^T_X (T(ev) (τ_{(TX)^E, E} (h e, e)))`. -/
theorem readerTMonad_μ_apply (E : Type u) (T : Monad (Type u)) (τ : T.RightStrength)
    {X : Type u} (h : E ⟶ T.obj (E ⟶ T.obj X)) (e : E) :
    ((readerTMonad E T τ).μ.app X h).hom e =
      T.μ.app X (T.map (↾fun p : (E ⟶ T.obj X) × E ↦ p.1 p.2)
        (τ.app (E ⟶ T.obj X) E (h e, e))) := by
  have hμ : ((readerTMonad E T τ).μ.app X h) =
      (envForget (Type u) E).map ((liftMonadToEnvCat E τ).μ.app ⟨X⟩)
        ((envForget (Type u) E).map
          ((liftMonadToEnvCat E τ).map ((envAdjCounit (Type u) E).app ⟨T.obj X⟩)) h) := by
    rw [readerTMonad_μ_app_eq]
    rfl
  rw [hμ, envForget_map_eq_lift, envForget_map_eq_lift]
  dsimp [curry, liftMonadToEnvCat, liftMonadMul, liftFunctorToEnvCat, envAdjCounit,
    envAdjCounitApp]
  have hf1 :
      ∀ x : E ⟶ T.obj (E ⟶ T.obj X),
        ((curry
          (lift ((ihom.ev E).app (T.obj (E ⟹ T.obj X)))
              (fst E (E ⟹ T.obj (E ⟹ T.obj X))) ≫
            (τ.app (E ⟹ T.obj X) E ≫
              T.map (swapCart (E ⟹ T.obj X) E ≫ (ihom.ev E).app (T.obj X))))) x).hom e =
          T.map (↾fun p : (E ⟶ T.obj X) × E ↦ p.1 p.2) (τ.app (E ⟶ T.obj X) E (x e, e)) :=
    fun _ ↦ rfl
  have hf2 :
      ∀ y : E ⟶ T.obj (T.obj X),
        ((curry
          (lift ((ihom.ev E).app (T.obj (T.obj X))) (fst E (E ⟹ T.obj (T.obj X))) ≫
            (fst (T.obj (T.obj X)) E ≫ T.μ.app X))) y).hom e =
          T.μ.app X (y e) :=
    fun _ ↦ rfl
  exact (hf2 _).trans (congrArg (T.μ.app X) (hf1 h))

/-- Step 1 (L864): unfold `join` and `fmap` in `readerTMonad_μ_apply` using `monadBind`. -/
theorem readerTMonad_haskell_step1 (T : Monad (Type u)) (τ : T.RightStrength)
    {E X : Type u} (h : E ⟶ T.obj (E ⟶ T.obj X)) (e : E) :
    ((readerTMonad E T τ).μ.app X h).hom e =
      monadBind T (monadBind T (τ.app (E ⟶ T.obj X) E (h e, e))
        (fun p ↦ T.η.app (T.obj X) (p.1 p.2))) _root_.id := by
  rw [readerTMonad_μ_apply, μ_app_eq_monadBind_id, map_eq_monadBind_pure]
  rfl

/-- Step 2 (L867): apply associativity of `monadBind`. -/
theorem readerTMonad_haskell_step2 (T : Monad (Type u)) (τ : T.RightStrength)
    {E X : Type u} (h : E ⟶ T.obj (E ⟶ T.obj X)) (e : E) :
    ((readerTMonad E T τ).μ.app X h).hom e =
      monadBind T (τ.app (E ⟶ T.obj X) E (h e, e))
        (fun p ↦ monadBind T (T.η.app (T.obj X) (p.1 p.2)) _root_.id) := by
  rw [readerTMonad_haskell_step1, monadBind_assoc]

/-- Steps 3–4 (L870–873): apply left identity to eliminate `return (p.1 p.2) >>= id`. -/
theorem readerTMonad_haskell_step4 (T : Monad (Type u)) (τ : T.RightStrength)
    {E X : Type u} (h : E ⟶ T.obj (E ⟶ T.obj X)) (e : E) :
    ((readerTMonad E T τ).μ.app X h).hom e =
      monadBind T (τ.app (E ⟶ T.obj X) E (h e, e)) (fun p ↦ p.1 p.2) := by
  rw [readerTMonad_haskell_step2]
  simp only [monadBind_pure_left, _root_.id_eq]
  rfl

/-- Step 5 (L876): substitute the bind formula `typeRightStrength_eq_monadBind` for strength. -/
theorem readerTMonad_haskell_step5 (T : Monad (Type u)) (τ : T.RightStrength)
    {E X : Type u} (h : E ⟶ T.obj (E ⟶ T.obj X)) (e : E) :
    ((readerTMonad E T τ).μ.app X h).hom e =
      monadBind T (monadBind T (h e) (fun x ↦ T.η.app ((E ⟶ T.obj X) × E) (x, e)))
        (fun p ↦ p.1 p.2) := by
  rw [readerTMonad_haskell_step4, eq_typeRightStrength T τ, typeRightStrength_eq_monadBind]
  rfl

/-- Step 6 (L879): reassociate `monadBind`. -/
theorem readerTMonad_haskell_step6 (T : Monad (Type u)) (τ : T.RightStrength)
    {E X : Type u} (h : E ⟶ T.obj (E ⟶ T.obj X)) (e : E) :
    ((readerTMonad E T τ).μ.app X h).hom e =
      monadBind T (h e)
        (fun x ↦ monadBind T (T.η.app ((E ⟶ T.obj X) × E) (x, e)) (fun p ↦ p.1 p.2)) := by
  rw [readerTMonad_haskell_step5, monadBind_assoc]

/-- Step 7 (L882–886): simplify `return (x, e) >>= (fun p ↦ p.1 p.2)` to `x e`, obtaining
`do f ← h e; f e`. -/
theorem readerTMonad_μ_eq_monadBind (T : Monad (Type u)) (τ : T.RightStrength)
    {E X : Type u} (h : E ⟶ T.obj (E ⟶ T.obj X)) (e : E) :
    ((readerTMonad E T τ).μ.app X h).hom e =
      monadBind T (h e) (fun f ↦ f e) := by
  rw [readerTMonad_haskell_step6]
  simp only [monadBind_pure_left]
  rfl

/-- Canonical monad isomorphism between the categorically calculated reader monad transformer
`readerTMonad E (ofTypeMonad m)` and `ofTypeMonad (ReaderT E m)` (Manzyuk L888–889). -/
@[expose] def readerTMonadIso (E : Type u) (m : Type u → Type u) [_root_.Monad m] [LawfulMonad m] :
    readerTMonad E (ofTypeMonad m) ≅ ofTypeMonad (ReaderT E m) := by
  let τ : (ofTypeMonad m).RightStrength := typeRightStrength (ofTypeMonad m)
  refine MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        { hom := ↾fun (f : (readerTMonad E (ofTypeMonad m) τ).obj X) ↦
            ReaderT.mk (fun e ↦ f.hom e)
          inv := ↾fun (r : ReaderT E m X) ↦
            ((↾fun e ↦ r.run e : E ⟶ m X) : (readerTMonad E (ofTypeMonad m) τ).obj X)
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun {X Y} g ↦ ?_))
    (fun X ↦ ?_)
    (fun X ↦ ?_)
  · ext (f : E ⟶ m X)
    apply ReaderT.ext
    intro e
    exact readerTMonad_map_apply E (ofTypeMonad m) τ g f e
  · ext x
    apply ReaderT.ext
    intro e
    exact readerTMonad_η_apply E (ofTypeMonad m) τ x e
  · ext (h : E ⟶ m (E ⟶ m X))
    apply ReaderT.ext
    intro e
    have hbind : ((readerTMonad E (ofTypeMonad m) τ).μ.app X h).hom e =
        (h e >>= fun (f : E ⟶ m X) ↦ f e) :=
      (readerTMonad_μ_eq_monadBind (ofTypeMonad m) τ h e).trans
        (ofTypeMonad_monadBind m (h e) (fun f ↦ f e))
    have hmap : ∀ (e' : E),
        ((readerTMonad E (ofTypeMonad m) τ).map
            (↾fun (f : E ⟶ m X) ↦ ReaderT.mk (fun e ↦ f e)) h).hom e' =
          Functor.map (fun (f : E ⟶ m X) ↦ ReaderT.mk (fun e ↦ f e)) (h e') := by
      intro e'
      exact readerTMonad_map_apply E (ofTypeMonad m) τ
        (↾fun (f : E ⟶ m X) ↦ ReaderT.mk (fun e ↦ f e)) h e'
    have hrhs :
        (joinM (m := ReaderT E m)
            (ReaderT.mk fun e' ↦
              ((readerTMonad E (ofTypeMonad m) τ).map
                (↾fun (f : E ⟶ m X) ↦ ReaderT.mk (fun e ↦ f e)) h).hom e')).run e =
          (h e >>= fun (f : E ⟶ m X) ↦ f e) := by
      simp only [hmap]
      simp [joinM, bind_map_left]
    change ((readerTMonad E (ofTypeMonad m) τ).μ.app X h).hom e = _
    rw [hbind]
    exact hrhs.symm

/-- Concrete witness of `readerTMonadIso` instantiated at `E = ℕ` and `m = Option`. -/
def readerTMonadIso_nat_option :
    readerTMonad ℕ (ofTypeMonad Option) ≅ ofTypeMonad (ReaderT ℕ Option) :=
  readerTMonadIso ℕ Option

/-- Concrete non-vacuity witness on `ReaderT ℕ Option`: running `monadBind` on
`readerTMonad ℕ (ofTypeMonad Option)` matches `ReaderT ℕ Option` bind via
`readerTMonadIso_nat_option` on failure (`0`) and success (`5`). -/
theorem readerTMonad_nat_option_witness :
    let step : (readerTMonad ℕ (ofTypeMonad Option)).obj ℕ :=
      (↾fun e : ℕ ↦ if e = 0 then none else some (e + 1) : ℕ ⟶ Option ℕ)
    let cont : ℕ → (readerTMonad ℕ (ofTypeMonad Option)).obj Bool :=
      fun a ↦ (↾fun e : ℕ ↦ some (decide (a < 2 * e)) : ℕ ⟶ Option Bool)
    let bound := monadBind (readerTMonad ℕ (ofTypeMonad Option)) step cont
    (readerTMonadIso_nat_option.hom.app Bool bound).run 0 = none ∧
      (readerTMonadIso_nat_option.hom.app Bool bound).run 5 = some true ∧
      (readerTMonadIso_nat_option.hom.app Bool bound).run 5 =
        (((readerTMonadIso_nat_option.hom.app ℕ step >>=
          fun a ↦ readerTMonadIso_nat_option.hom.app Bool (cont a)) :
          ReaderT ℕ Option Bool).run 5) := by
  intro step cont bound
  have hev : ∀ e : ℕ,
      (readerTMonadIso_nat_option.hom.app Bool bound).run e =
        (step.hom e >>= fun a ↦ (cont a).hom e) := fun e ↦ by
    let h0 : ℕ ⟶ Option (ℕ ⟶ Option Bool) :=
      (readerTMonad ℕ (ofTypeMonad Option)).map (↾cont) step
    have hμ := (readerTMonad_μ_eq_monadBind (ofTypeMonad Option)
      (typeRightStrength (ofTypeMonad Option)) h0 e).trans
        (ofTypeMonad_monadBind Option (h0 e) (fun f ↦ f e))
    let k : (readerTMonad ℕ (ofTypeMonad Option)).obj Bool → Option Bool := fun f ↦ f.hom e
    have hmap : h0.hom e = (cont <$> (step : ℕ ⟶ Option ℕ).hom e) :=
      readerTMonad_map_apply ℕ (ofTypeMonad Option) _ (↾cont) step e
    exact hμ.trans ((congrArg (· >>= k) hmap).trans (bind_map_left _ _ k))
  exact ⟨by rw [hev 0]; rfl, by rw [hev 5]; rfl, by rw [hev 5]; rfl⟩

end ReaderTransformerType

section RemarkComonoidInternalHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

private lemma ihomUncurry_natural_z (x y : C) {z z' : C} (g : z ⟶ z') :
    ihomUncurry x y z ≫ (ihom (x ⊗ y)).map g =
      (ihom y).map ((ihom x).map g) ≫ ihomUncurry x y z' := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_ihomUncurry, uncurry_natural_left, uncurry_ihomUncurry]
  dsimp
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ihom.ev_naturality, MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality]
  simp only [Category.assoc]

private lemma ihomUncurry_natural_x {x x' : C} (y z : C) (f : x ⟶ x') :
    (ihom y).map ((pre f).app z) ≫ ihomUncurry x y z =
      ihomUncurry x' y z ≫ (pre (f ▷ y)).app z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_ihomUncurry, uncurry_pre_app, uncurry_ihomUncurry]
  dsimp
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ihom.ev_naturality, MonoidalCategory.whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev]
  have hw : x ◁ (ihom.ev y).app (x' ⟹ z) ≫ f ▷ (x' ⟹ z) =
      (α_ x y (y ⟹ x' ⟹ z)).inv ≫ (f ▷ y ▷ (y ⟹ x' ⟹ z)) ≫
        (α_ x' y (y ⟹ x' ⟹ z)).hom ≫ x' ◁ (ihom.ev y).app (x' ⟹ z) := by
    have hwe : x ◁ (ihom.ev y).app (x' ⟹ z) ≫ f ▷ (x' ⟹ z) =
        f ▷ (y ⊗ (y ⟹ x' ⟹ z)) ≫ x' ◁ (ihom.ev y).app (x' ⟹ z) :=
      whisker_exchange f ((ihom.ev y).app (x' ⟹ z))
    rw [hwe, whiskerRight_tensor_assoc]
  rw [reassoc_of% hw, Iso.hom_inv_id_assoc]

private lemma ihomUncurry_natural_y (x : C) {y y' : C} (z : C) (g : y ⟶ y') :
    (pre g).app ((ihom x).obj z) ≫ ihomUncurry x y z =
      ihomUncurry x y' z ≫ (pre (x ◁ g)).app z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_ihomUncurry, uncurry_pre_app, uncurry_ihomUncurry]
  dsimp
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    id_tensor_pre_app_comp_ev, MonoidalCategory.whiskerLeft_comp_assoc, whisker_assoc_assoc,
    Iso.inv_hom_id_assoc]

private lemma ihomUncurry_associativity (x y w z : C) :
    (ihom w).map (ihomUncurry x y z) ≫ ihomUncurry (x ⊗ y) w z ≫
        (pre (α_ x y w).inv).app z =
      ihomUncurry y w ((ihom x).obj z) ≫ ihomUncurry x (y ⊗ w) z := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, uncurry_ihomUncurry]
  dsimp
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ihom.ev_naturality, MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_ihomUncurry]
  rw [uncurry_natural_left, uncurry_ihomUncurry]
  dsimp
  rw [associator_naturality_right_assoc]
  rw [← Category.assoc, ← Category.assoc]
  have hrhs0 :
      (x ⊗ y ⊗ w) ◁ ihomUncurry y w (x ⟹ z) ≫
          (α_ x (y ⊗ w) (y ⊗ w ⟹ x ⟹ z)).hom ≫
            x ◁ (ihom.ev (y ⊗ w)).app (x ⟹ z) ≫ (ihom.ev x).app z =
        ((α_ x (y ⊗ w) (w ⟹ y ⟹ x ⟹ z)).hom ≫
          x ◁ ((y ⊗ w) ◁ ihomUncurry y w (x ⟹ z) ≫ (ihom.ev (y ⊗ w)).app (x ⟹ z))) ≫
            (ihom.ev x).app z := by
    rw [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc]
  rw [hrhs0]
  have hu : (y ⊗ w) ◁ ihomUncurry y w (x ⟹ z) ≫ (ihom.ev (y ⊗ w)).app (x ⟹ z) =
      (α_ y w (w ⟹ y ⟹ x ⟹ z)).hom ≫
        y ◁ (ihom.ev w).app (y ⟹ x ⟹ z) ≫ (ihom.ev y).app (x ⟹ z) := by
    change uncurry (ihomUncurry y w (x ⟹ z)) = _
    exact uncurry_ihomUncurry y w (x ⟹ z)
  rw [hu]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hpent :
      ((α_ x y w).inv ▷ (w ⟹ y ⟹ x ⟹ z)) ≫ (α_ (x ⊗ y) w (w ⟹ y ⟹ x ⟹ z)).hom ≫
          (α_ x y (w ⊗ (w ⟹ y ⟹ x ⟹ z))).hom =
        (α_ x (y ⊗ w) (w ⟹ y ⟹ x ⟹ z)).hom ≫ x ◁ (α_ y w (w ⟹ y ⟹ x ⟹ z)).hom := by
    monoidal_coherence
  have hnat :
      (α_ x y (w ⊗ (w ⟹ y ⟹ x ⟹ z))).hom ≫ (x ◁ y ◁ (ihom.ev w).app (y ⟹ x ⟹ z)) =
        ((x ⊗ y) ◁ (ihom.ev w).app (y ⟹ x ⟹ z)) ≫ (α_ x y (y ⟹ x ⟹ z)).hom :=
    (associator_naturality_right x y ((ihom.ev w).app (y ⟹ x ⟹ z))).symm
  have h1 :
      (α_ x y (w ⊗ (w ⟹ y ⟹ x ⟹ z))).hom ≫
          x ◁ y ◁ (ihom.ev w).app (y ⟹ x ⟹ z) ≫
            x ◁ (ihom.ev y).app (x ⟹ z) ≫ (ihom.ev x).app z =
        ((x ⊗ y) ◁ (ihom.ev w).app (y ⟹ x ⟹ z) ≫ (α_ x y (y ⟹ x ⟹ z)).hom) ≫
          x ◁ (ihom.ev y).app (x ⟹ z) ≫ (ihom.ev x).app z := by
    calc
      (α_ x y (w ⊗ (w ⟹ y ⟹ x ⟹ z))).hom ≫
          x ◁ y ◁ (ihom.ev w).app (y ⟹ x ⟹ z) ≫
            x ◁ (ihom.ev y).app (x ⟹ z) ≫ (ihom.ev x).app z
        = ((α_ x y (w ⊗ (w ⟹ y ⟹ x ⟹ z))).hom ≫ x ◁ y ◁ (ihom.ev w).app (y ⟹ x ⟹ z)) ≫
            x ◁ (ihom.ev y).app (x ⟹ z) ≫ (ihom.ev x).app z := by
            simp only [Category.assoc]
      _ = ((x ⊗ y) ◁ (ihom.ev w).app (y ⟹ x ⟹ z) ≫ (α_ x y (y ⟹ x ⟹ z)).hom) ≫
            x ◁ (ihom.ev y).app (x ⟹ z) ≫ (ihom.ev x).app z := by
            rw [hnat]
  have h2 :
      ((α_ x y w).inv ▷ (w ⟹ y ⟹ x ⟹ z) ≫
          (α_ (x ⊗ y) w (w ⟹ y ⟹ x ⟹ z)).hom ≫
            (α_ x y (w ⊗ (w ⟹ y ⟹ x ⟹ z))).hom) ≫
          x ◁ y ◁ (ihom.ev w).app (y ⟹ x ⟹ z) ≫
            x ◁ (ihom.ev y).app (x ⟹ z) ≫ (ihom.ev x).app z =
        (α_ x (y ⊗ w) (w ⟹ y ⟹ x ⟹ z)).hom ≫
          x ◁ (α_ y w (w ⟹ y ⟹ x ⟹ z)).hom ≫
            x ◁ y ◁ (ihom.ev w).app (y ⟹ x ⟹ z) ≫
              x ◁ (ihom.ev y).app (x ⟹ z) ≫ (ihom.ev x).app z := by
    rw [hpent]
    simp only [Category.assoc]
  rw [← h2]
  simp only [Category.assoc]

private lemma ihomUncurry_left_unitality (x z : C) :
    (ihom x).map ((unitNatIso (C := C)).hom.app z) ≫ ihomUncurry (𝟙_ C) x z ≫
        (pre (λ_ x).inv).app z =
      𝟙 ((ihom x).obj z) := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, uncurry_ihomUncurry,
    uncurry_id_eq_ev]
  dsimp
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ihom.ev_naturality, MonoidalCategory.whiskerLeft_comp_assoc]
  have hunit :
      𝟙_ C ◁ (unitNatIso (C := C)).hom.app z ≫ (ihom.ev (𝟙_ C)).app z = (λ_ z).hom := by
    simpa [unitNatIso, conjugateIsoEquiv] using
      conjugateEquiv_counit (Adjunction.id (C := C)) (ihom.adjunction (𝟙_ C))
        (leftUnitorNatIso C).hom z
  have hnat :
      𝟙_ C ◁ (ihom.ev x).app z ≫ (λ_ z).hom = (λ_ (x ⊗ (x ⟹ z))).hom ≫ (ihom.ev x).app z := by
    simp
  rw [hunit, hnat, ← Category.assoc, ← Category.assoc]
  have hcoh :
      ((λ_ x).inv ▷ (x ⟹ z) ≫ (α_ (𝟙_ C) x (x ⟹ z)).hom) ≫ (λ_ (x ⊗ (x ⟹ z))).hom = 𝟙 _ := by
    monoidal_coherence
  rw [hcoh, Category.id_comp]

private lemma ihomUncurry_right_unitality (x z : C) :
    (unitNatIso (C := C)).hom.app ((ihom x).obj z) ≫ ihomUncurry x (𝟙_ C) z ≫
        (pre (ρ_ x).inv).app z =
      𝟙 ((ihom x).obj z) := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, uncurry_ihomUncurry,
    uncurry_id_eq_ev]
  dsimp
  have hunit :
      𝟙_ C ◁ (unitNatIso (C := C)).hom.app ((ihom x).obj z) ≫
          (ihom.ev (𝟙_ C)).app ((ihom x).obj z) =
        (λ_ ((ihom x).obj z)).hom := by
    simpa [unitNatIso, conjugateIsoEquiv] using
      conjugateEquiv_counit (Adjunction.id (C := C)) (ihom.adjunction (𝟙_ C))
        (leftUnitorNatIso C).hom ((ihom x).obj z)
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hunit,
    ← Category.assoc, ← Category.assoc]
  have hcoh :
      ((ρ_ x).inv ▷ (x ⟹ z) ≫ (α_ x (𝟙_ C) (x ⟹ z)).hom) ≫ x ◁ (λ_ (x ⟹ z)).hom =
        𝟙 (x ⊗ (x ⟹ z)) := by
    monoidal_coherence
  rw [hcoh, Category.id_comp]

/-- Monoidal tensorator `ihom X ⋙ ihom Y ≅ ihom (X ⊗ Y)` for `internalHom : Cᵒᵖ ⥤ (C ⥤ C)`
under `endofunctorMonoidalCategory C`, with forward morphism `ihomUncurry X.unop Y.unop` and
inverse `ihomCurry X.unop Y.unop` (Manzyuk Remark 5.1, L896–898). -/
@[expose] def internalHomMulIso (X Y : Cᵒᵖ) :
    ((internalHom (C := C)).obj X ⋙ (internalHom (C := C)).obj Y) ≅
      (internalHom (C := C)).obj (X ⊗ Y) :=
  NatIso.ofComponents (fun Z ↦ (ihomCurryIso X.unop Y.unop Z).symm)
    (fun {Z Z'} g ↦ by
      change (ihom Y.unop).map ((ihom X.unop).map g) ≫ ihomUncurry X.unop Y.unop Z' =
        ihomUncurry X.unop Y.unop Z ≫ (ihom (X.unop ⊗ Y.unop)).map g
      exact (ihomUncurry_natural_z X.unop Y.unop g).symm)

@[simp]
lemma internalHomMulIso_hom_app (X Y : Cᵒᵖ) (Z : C) :
    (internalHomMulIso (C := C) X Y).hom.app Z = ihomUncurry X.unop Y.unop Z :=
  rfl

@[simp]
lemma internalHomMulIso_inv_app (X Y : Cᵒᵖ) (Z : C) :
    (internalHomMulIso (C := C) X Y).inv.app Z = ihomCurry X.unop Y.unop Z :=
  rfl

/-- `internalHom : Cᵒᵖ ⥤ (C ⥤ C)` is a monoidal functor when `C ⥤ C` carries the endofunctor
composition monoidal structure `endofunctorMonoidalCategory C` (Manzyuk Remark 5.1, L894–898). -/
@[expose] def internalHomCoreMonoidal :
    @Functor.CoreMonoidal Cᵒᵖ _ _ (C ⥤ C) _ (endofunctorMonoidalCategory C)
      (internalHom (C := C)) :=
  @Functor.CoreMonoidal.mk Cᵒᵖ _ _ (C ⥤ C) _ (endofunctorMonoidalCategory C)
    (internalHom (C := C)) unitNatIso (internalHomMulIso (C := C))
    (fun f X' ↦ by ext z; exact ihomUncurry_natural_x X'.unop z f.unop)
    (fun X' f ↦ by ext z; exact ihomUncurry_natural_y X'.unop z f.unop)
    (fun X Y Z ↦ by
      ext w
      dsimp
      rw [Category.id_comp]
      exact ihomUncurry_associativity X.unop Y.unop Z.unop w)
    (fun X ↦ by ext z; exact (ihomUncurry_left_unitality X.unop z).symm)
    (fun X ↦ by ext z; exact (ihomUncurry_right_unitality X.unop z).symm)

/-- Monoidal structure on `internalHom : Cᵒᵖ ⥤ (C ⥤ C)` with respect to
`endofunctorMonoidalCategory C` (Manzyuk Remark 5.1, L894–898). -/
@[instance_reducible, expose] def internalHomMonoidal :
    @Functor.Monoidal Cᵒᵖ _ _ (C ⥤ C) _ (endofunctorMonoidalCategory C)
      (internalHom (C := C)) :=
  @Functor.CoreMonoidal.toMonoidal Cᵒᵖ _ _ (C ⥤ C) _ (endofunctorMonoidalCategory C)
    (internalHom (C := C)) (internalHomCoreMonoidal (C := C))

end RemarkComonoidInternalHom

section CartesianComonoidMonad

/-- Given a cartesian closed category `C` and an object `E : C`, mapping the canonical comonoid
`(cartesianComon C).obj E` to `Mon Cᵒᵖ`, pushing forward along the monoidal functor
`internalHomMonoidal : Cᵒᵖ ⥤ (C ⥤ C)`, and passing from `Mon (C ⥤ C)` to `Monad C` equips
`ihom E` with a monad structure `monadOfComon C E` (Manzyuk Remark 5.1, L898–907). -/
@[expose] def monadOfComon (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (E : C) : Monad C :=
  let := endofunctorMonoidalCategory C
  let := internalHomMonoidal (C := C)
  @Monad.ofMon C _
    ((@Functor.mapMon Cᵒᵖ _ _ (C ⥤ C) _ (endofunctorMonoidalCategory C) (internalHom (C := C))
        (internalHomMonoidal (C := C)).toLaxMonoidal).obj
      (Comon.ComonToMonOpOpObj ((cartesianComon C).obj E)))

@[simp]
lemma monadOfComon_obj (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (E X : C) :
    (monadOfComon C E).obj X = (E ⟹ X) :=
  rfl

lemma monadOfComon_η_app (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (E X : C) :
    (monadOfComon C E).η.app X =
      (unitNatIso (C := C)).hom.app X ≫ (pre (toUnit E)).app X := by
  let := endofunctorMonoidalCategory C
  let := internalHomMonoidal (C := C)
  change (Functor.LaxMonoidal.ε (internalHom (C := C)) ≫
      (internalHom (C := C)).map
        ((Comon.ComonToMonOpOpObj ((cartesianComon C).obj E)).mon.one)).app X = _
  rfl

lemma monadOfComon_μ_app (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (E X : C) :
    (monadOfComon C E).μ.app X =
      ihomUncurry E E X ≫ (pre (lift (𝟙 E) (𝟙 E))).app X := by
  let := endofunctorMonoidalCategory C
  let := internalHomMonoidal (C := C)
  change (Functor.LaxMonoidal.μ (internalHom (C := C)) (Opposite.op E) (Opposite.op E) ≫
      (internalHom (C := C)).map
        ((Comon.ComonToMonOpOpObj ((cartesianComon C).obj E)).mon.mul)).app X = _
  rfl

/-- The monad `monadOfComon C E` obtained from the canonical comonoid structure on `E` via
`internalHomMonoidal` is canonically isomorphic to `cccReaderMonad C E`
(Manzyuk Remark 5.1, L891–908). -/
@[expose] def monadOfComonIsoCCCReader (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (E : C) :
    monadOfComon C E ≅ cccReaderMonad C E := by
  refine MonadIso.mk (NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_) ?_ ?_
  · intro X Y f
    change (ihom E).map f ≫ 𝟙 (E ⟹ Y) = 𝟙 (E ⟹ X) ≫ (cccReaderMonad C E).map f
    rw [cccReaderMonad_map]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro X
    have hη : (monadOfComon C E).η.app X =
        (unitNatIso (C := C)).hom.app X ≫ (pre (toUnit E)).app X :=
      monadOfComon_η_app C E X
    change (monadOfComon C E).η.app X ≫ 𝟙 (E ⟹ X) = (cccReaderMonad C E).η.app X
    rw [hη, cccReaderMonad_η_app]
    change ((unitNatIso (C := C)).hom.app X ≫ (pre (toUnit E)).app X) ≫ 𝟙 (E ⟹ X) =
      curry (snd E X)
    rw [Category.comp_id]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
    have hunit :
        𝟙_ C ◁ (unitNatIso (C := C)).hom.app X ≫ (ihom.ev (𝟙_ C)).app X = (λ_ X).hom := by
      simpa [unitNatIso, conjugateIsoEquiv] using
        conjugateEquiv_counit (Adjunction.id (C := C)) (ihom.adjunction (𝟙_ C))
          (leftUnitorNatIso C).hom X
    change toUnit E ▷ X ≫ uncurry ((unitNatIso (C := C)).hom.app X) = snd E X
    rw [uncurry_eq, ← Category.assoc]
    have hwe :
        (toUnit E ▷ X ≫ 𝟙_ C ◁ (unitNatIso (C := C)).hom.app X) ≫ (ihom.ev (𝟙_ C)).app X =
          toUnit E ▷ X ≫ 𝟙_ C ◁ (unitNatIso (C := C)).hom.app X ≫ (ihom.ev (𝟙_ C)).app X := by
      simp only [Category.assoc]
    rw [hwe, hunit]
    exact whiskerRight_toUnit_comp_leftUnitor_hom E X
  · intro X
    have hμ : (monadOfComon C E).μ.app X =
        ihomUncurry E E X ≫ (pre (lift (𝟙 E) (𝟙 E))).app X :=
      monadOfComon_μ_app C E X
    change (monadOfComon C E).μ.app X ≫ 𝟙 (E ⟹ X) =
      ((monadOfComon C E).map (𝟙 (E ⟹ X)) ≫ 𝟙 (E ⟹ E ⟹ X)) ≫ (cccReaderMonad C E).μ.app X
    have hmap : (monadOfComon C E).map (𝟙 (E ⟹ X)) = 𝟙 (E ⟹ E ⟹ X) :=
      (monadOfComon C E).map_id (E ⟹ X)
    rw [hmap, hμ, cccReaderMonad_μ_app]
    change (ihomUncurry E E X ≫ (pre (lift (𝟙 E) (𝟙 E))).app X) ≫ 𝟙 (E ⟹ X) =
      (𝟙 (E ⟹ E ⟹ X) ≫ 𝟙 (E ⟹ E ⟹ X)) ≫
        curry (lift (fst E (E ⟹ E ⟹ X)) ((ihom.ev E).app (E ⟹ X)) ≫ (ihom.ev E).app X)
    rw [Category.comp_id, Category.comp_id, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_ihomUncurry]
    have hassoc :
        (lift (𝟙 E) (𝟙 E) ▷ (E ⟹ E ⟹ X)) ≫ (α_ E E (E ⟹ E ⟹ X)).hom =
          lift (fst E (E ⟹ E ⟹ X)) (lift (fst E (E ⟹ E ⟹ X)) (snd E (E ⟹ E ⟹ X))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    have h1 :
        lift (fst E (E ⟹ E ⟹ X)) (lift (fst E (E ⟹ E ⟹ X)) (snd E (E ⟹ E ⟹ X))) ≫
            E ◁ (ihom.ev E).app (E ⟹ X) =
          lift (fst E (E ⟹ E ⟹ X)) ((ihom.ev E).app (E ⟹ X)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hassoc, ← Category.assoc, h1]

end CartesianComonoidMonad

section RemarkKleisli

open EnvCat

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] (E : C) [Closed E]

/-- Comparison functor `EnvCat C E ⥤ Kleisli (cccReaderMonad C E)` acting as the identity on
objects and currying morphisms `X ⊗ E ⟶ Y` via `swapCart` (Manzyuk Remark 5.2, L910–919). -/
@[implicit_reducible, expose] def envCatToKleisli : EnvCat C E ⥤ Kleisli (cccReaderMonad C E) where
  obj X := .mk (cccReaderMonad C E) X.unop
  map {X Y} f := .mk (curry (swapCart E X.unop ≫ f.toHom))
  map_id X := by
    apply Kleisli.hom_ext
    change curry (swapCart E X.unop ≫ fst X.unop E) = (cccReaderMonad C E).η.app X.unop
    rw [cccReaderMonad_η_app]
    congr 1
    simp [swapCart]
  map_comp {X Y Z} f g := by
    apply Kleisli.hom_ext
    change curry (swapCart E X.unop ≫ (f ≫ g).toHom) =
      (curry (swapCart E X.unop ≫ f.toHom) : X.unop ⟶ E ⟹ Y.unop) ≫
        (cccReaderMonad C E).map (curry (swapCart E Y.unop ≫ g.toHom)) ≫
        (cccReaderMonad C E).μ.app Z.unop
    rw [cccReaderMonad_map, cccReaderMonad_μ_app]
    apply uncurry_injective
    rw [uncurry_curry]
    have hun :
        uncurry ((curry (swapCart E X.unop ≫ f.toHom) : X.unop ⟶ E ⟹ Y.unop) ≫
            ((ihom E).map (curry (swapCart E Y.unop ≫ g.toHom)) ≫
              curry (lift (fst E (E ⟹ E ⟹ Z.unop)) ((ihom.ev E).app (E ⟹ Z.unop)) ≫
                (ihom.ev E).app Z.unop))) =
          E ◁ (curry (swapCart E X.unop ≫ f.toHom) ≫
              (ihom E).map (curry (swapCart E Y.unop ≫ g.toHom))) ≫
            lift (fst E (E ⟹ E ⟹ Z.unop)) ((ihom.ev E).app (E ⟹ Z.unop)) ≫
              (ihom.ev E).app Z.unop := by
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hgoal :
        uncurry (curry (swapCart E X.unop ≫ f.toHom) ≫
            (ihom E).map (curry (swapCart E Y.unop ≫ g.toHom)) ≫
            curry (lift (fst E (E ⟹ E ⟹ Z.unop)) ((ihom.ev E).app (E ⟹ Z.unop)) ≫
              (ihom.ev E).app Z.unop)) =
          swapCart E X.unop ≫ (f ≫ g).toHom := by
      rw [hun, comp_toHom_eq_lift]
      have hmid :
          E ◁ (curry (swapCart E X.unop ≫ f.toHom) ≫
              (ihom E).map (curry (swapCart E Y.unop ≫ g.toHom))) ≫
            lift (fst E (E ⟹ E ⟹ Z.unop)) ((ihom.ev E).app (E ⟹ Z.unop)) =
            lift (fst E X.unop) (swapCart E X.unop ≫ f.toHom) ≫
              (E ◁ curry (swapCart E Y.unop ≫ g.toHom)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · dsimp only [Functor.id_obj]
          simp
      rw [← Category.assoc, hmid, Category.assoc, whiskerLeft_curry_ihom_ev_app, ← Category.assoc]
      have hswap :
          lift (fst E X.unop) (swapCart E X.unop ≫ f.toHom) ≫ swapCart E Y.unop =
            swapCart E X.unop ≫ lift f.toHom (snd X.unop E) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]
      rw [hswap, Category.assoc]
    exact hgoal.symm

/-- Inverse functor `Kleisli (cccReaderMonad C E) ⥤ EnvCat C E` acting as the identity on
objects and uncurrying morphisms `X ⟶ E ⟹ Y` via `swapCart` (Manzyuk Remark 5.2, L910–919). -/
@[implicit_reducible, expose] def kleisliToEnvCat : Kleisli (cccReaderMonad C E) ⥤ EnvCat C E where
  obj X := ⟨X.of⟩
  map {X Y} f := ⟨swapCart X.of E ≫ uncurry f.of⟩
  map_id X := by
    apply EnvCat.hom_ext
    change swapCart X.of E ≫ uncurry ((cccReaderMonad C E).η.app X.of) = fst X.of E
    rw [cccReaderMonad_η_app, uncurry_curry]
    simp [swapCart]
  map_comp {X Y Z} f g := by
    apply EnvCat.hom_ext
    let f0 : X.of ⟶ E ⟹ Y.of := f.of
    let g0 : Y.of ⟶ E ⟹ Z.of := g.of
    let fE : (⟨X.of⟩ : EnvCat C E) ⟶ ⟨Y.of⟩ := ⟨swapCart X.of E ≫ uncurry f0⟩
    let gE : (⟨Y.of⟩ : EnvCat C E) ⟶ ⟨Z.of⟩ := ⟨swapCart Y.of E ≫ uncurry g0⟩
    have hcomp :
        ((f ≫ g).of : X.of ⟶ (cccReaderMonad C E).obj Z.of) =
          f.of ≫ (cccReaderMonad C E).map g.of ≫ (cccReaderMonad C E).μ.app Z.of :=
      rfl
    have hRHS :
        (fE ≫ gE).toHom =
          lift (swapCart X.of E ≫ uncurry f0) (snd X.of E) ≫ swapCart Y.of E ≫ uncurry g0 :=
      comp_toHom_eq_lift fE gE
    change swapCart X.of E ≫ uncurry (f ≫ g).of = (fE ≫ gE).toHom
    rw [hcomp, hRHS, cccReaderMonad_map, cccReaderMonad_μ_app]
    have hun :
        uncurry (f0 ≫ ((ihom E).map g0 ≫
            curry (lift (fst E (E ⟹ E ⟹ Z.of)) ((ihom.ev E).app (E ⟹ Z.of)) ≫
              (ihom.ev E).app Z.of))) =
          E ◁ (f0 ≫ (ihom E).map g0) ≫
            lift (fst E (E ⟹ E ⟹ Z.of)) ((ihom.ev E).app (E ⟹ Z.of)) ≫
              (ihom.ev E).app Z.of := by
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
    change swapCart X.of E ≫
        uncurry (f0 ≫ ((ihom E).map g0 ≫
          curry (lift (fst E (E ⟹ E ⟹ Z.of)) ((ihom.ev E).app (E ⟹ Z.of)) ≫
            (ihom.ev E).app Z.of))) = _
    rw [hun]
    have hev : E ◁ f0 ≫ (ihom.ev E).app Y.of = uncurry f0 := (uncurry_eq f0).symm
    have hmid :
        E ◁ (f0 ≫ (ihom E).map g0) ≫
            lift (fst E (E ⟹ E ⟹ Z.of)) ((ihom.ev E).app (E ⟹ Z.of)) =
          lift (fst E X.of) (uncurry f0) ≫ (E ◁ g0) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, lift_snd, MonoidalCategory.whiskerLeft_comp]
        rw [ihom.ev_naturality]
        change E ◁ f0 ≫ (ihom.ev E).app Y.of ≫ g0 =
          lift (fst E X.of) (uncurry f0) ≫ E ◁ g0 ≫ snd E (E ⟹ Z.of)
        rw [← Category.assoc, hev]
        simp
    have hunc : E ◁ g0 ≫ (ihom.ev E).app Z.of = uncurry g0 := (uncurry_eq g0).symm
    have hmid' :
        swapCart X.of E ≫
            (E ◁ (f0 ≫ (ihom E).map g0) ≫
              lift (fst E (E ⟹ E ⟹ Z.of)) ((ihom.ev E).app (E ⟹ Z.of))) ≫
              (ihom.ev E).app Z.of =
          swapCart X.of E ≫ lift (fst E X.of) (uncurry f0) ≫ (E ◁ g0 ≫ (ihom.ev E).app Z.of) := by
      rw [hmid]
      simp only [Category.assoc]
    have hLassoc :
        swapCart X.of E ≫
            E ◁ (f0 ≫ (ihom E).map g0) ≫
              lift (fst E (E ⟹ E ⟹ Z.of)) ((ihom.ev E).app (E ⟹ Z.of)) ≫
              (ihom.ev E).app Z.of =
          swapCart X.of E ≫
            (E ◁ (f0 ≫ (ihom E).map g0) ≫
              lift (fst E (E ⟹ E ⟹ Z.of)) ((ihom.ev E).app (E ⟹ Z.of))) ≫
              (ihom.ev E).app Z.of := by
      simp only [Category.assoc]
    have hswap :
        swapCart X.of E ≫ lift (fst E X.of) (uncurry f0) =
          lift (swapCart X.of E ≫ uncurry f0) (snd X.of E) ≫ swapCart Y.of E := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]
    rw [hLassoc, hmid', hunc, ← Category.assoc, hswap, Category.assoc]

/-- Equivalence of categories `EnvCat C E ≌ Kleisli (cccReaderMonad C E)` with strict identity
on objects (Manzyuk Remark 5.2, L910–919). -/
@[expose] def envCatEquivKleisli : EnvCat C E ≌ Kleisli (cccReaderMonad C E) where
  functor := envCatToKleisli C E
  inverse := kleisliToEnvCat C E
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := 𝟙 X
        inv := 𝟙 X
        hom_inv_id := Category.comp_id (𝟙 X)
        inv_hom_id := Category.comp_id (𝟙 X) })
    (fun {X Y} f ↦ by
      apply EnvCat.hom_ext
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
        Category.comp_id, Category.id_comp]
      change f.toHom = swapCart X.unop E ≫ uncurry (curry (swapCart E X.unop ≫ f.toHom))
      rw [uncurry_curry, ← Category.assoc, swapCart_swapCart, Category.id_comp])
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := 𝟙 X
        inv := 𝟙 X
        hom_inv_id := Category.comp_id (𝟙 X)
        inv_hom_id := Category.comp_id (𝟙 X) })
    (fun {X Y} f ↦ by
      change (envCatToKleisli C E).map ((kleisliToEnvCat C E).map f) ≫
          𝟙 ((kleisliToEnvCat C E ⋙ envCatToKleisli C E).obj Y) =
        𝟙 ((kleisliToEnvCat C E ⋙ envCatToKleisli C E).obj X) ≫ f
      have hc : (envCatToKleisli C E).map ((kleisliToEnvCat C E).map f) ≫
          𝟙 ((kleisliToEnvCat C E ⋙ envCatToKleisli C E).obj Y) =
          (envCatToKleisli C E).map ((kleisliToEnvCat C E).map f) :=
        Category.comp_id _
      have hi : 𝟙 ((kleisliToEnvCat C E ⋙ envCatToKleisli C E).obj X) ≫ f = f :=
        Category.id_comp _
      rw [hc, hi]
      apply Kleisli.hom_ext
      let f0 : X.of ⟶ E ⟹ Y.of := f.of
      change curry (swapCart E X.of ≫ (swapCart X.of E ≫ uncurry f0)) = f0
      rw [← Category.assoc, swapCart_swapCart, Category.id_comp]
      exact curry_uncurry f0)
  functor_unitIso_comp X := by
    apply Kleisli.hom_ext
    have h1 : (envCatToKleisli C E).map (𝟙 X) = 𝟙 ((envCatToKleisli C E).obj X) :=
      (envCatToKleisli C E).map_id X
    have h2 : (envCatToKleisli C E).map (𝟙 X) ≫ 𝟙 ((envCatToKleisli C E).obj X) =
        𝟙 ((envCatToKleisli C E).obj X) := by
      rw [h1, Category.comp_id]
    exact congrArg Kleisli.Hom.of h2

/-- Isomorphism in `Cat` between `Cat.of (EnvCat C E)` and `Cat.of (Kleisli (cccReaderMonad C E))`
induced by `envCatEquivKleisli` (Manzyuk Remark 5.2, L910–919). -/
@[expose] def envCatIsoKleisli :
    Cat.of (EnvCat C E) ≅ Cat.of (Kleisli (cccReaderMonad C E)) :=
  Cat.isoOfEquiv (envCatEquivKleisli C E) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ Eq.symm (eqToHom_refl _ _)) (fun _ ↦ Eq.symm (eqToHom_refl _ _))

/-- Compatibility of the left adjoints under `envCatToKleisli C E`:
`envFree C E ⋙ envCatToKleisli C E = Kleisli.Adjunction.toKleisli (cccReaderMonad C E)`
(Manzyuk Remark 5.2, L919–923). -/
theorem envFree_comp_envCatToKleisli :
    envFree C E ⋙ envCatToKleisli C E = Kleisli.Adjunction.toKleisli (cccReaderMonad C E) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {X Y} f ↦ ?_)
  apply Kleisli.hom_ext
  have heq1 : (envFree C E ⋙ envCatToKleisli C E).obj X =
      (Kleisli.Adjunction.toKleisli (cccReaderMonad C E)).obj X := rfl
  have heq2 : (envFree C E ⋙ envCatToKleisli C E).obj Y =
      (Kleisli.Adjunction.toKleisli (cccReaderMonad C E)).obj Y := rfl
  change curry (swapCart E X ≫ fst X E ≫ f) =
    (eqToHom heq1 ≫ Kleisli.Hom.mk (f ≫ (cccReaderMonad C E).η.app Y) ≫ eqToHom heq2).of
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change curry (swapCart E X ≫ fst X E ≫ f) = f ≫ (cccReaderMonad C E).η.app Y
  rw [cccReaderMonad_η_app]
  apply uncurry_injective
  rw [uncurry_curry]
  change swapCart E X ≫ fst X E ≫ f = uncurry (f ≫ curry (snd E Y))
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
  have hswap : swapCart E X ≫ fst X E = snd E X := by simp [swapCart]
  rw [hswap]
  simp

/-- Compatibility of the right adjoints under `envCatToKleisli C E`:
`envCatToKleisli C E ⋙ Kleisli.Adjunction.fromKleisli (cccReaderMonad C E) = envForget C E`
(Manzyuk Remark 5.2, L919–923). -/
theorem envCatToKleisli_comp_fromKleisli :
    envCatToKleisli C E ⋙ Kleisli.Adjunction.fromKleisli (cccReaderMonad C E) =
      envForget C E := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {X Y} f ↦ ?_)
  have hL :
      ((envCatToKleisli C E ⋙ Kleisli.Adjunction.fromKleisli (cccReaderMonad C E)).map f :
          E ⟹ X.unop ⟶ E ⟹ Y.unop) =
        (cccReaderMonad C E).map (curry (swapCart E X.unop ≫ f.toHom)) ≫
          (cccReaderMonad C E).μ.app Y.unop :=
    rfl
  change ((envCatToKleisli C E ⋙ Kleisli.Adjunction.fromKleisli (cccReaderMonad C E)).map f :
      E ⟹ X.unop ⟶ E ⟹ Y.unop) =
    𝟙 (E ⟹ X.unop) ≫ (envForget C E).map f ≫ 𝟙 (E ⟹ Y.unop)
  rw [hL]
  change ((cccReaderMonad C E).map (curry (swapCart E X.unop ≫ f.toHom)) :
      E ⟹ X.unop ⟶ E ⟹ E ⟹ Y.unop) ≫
      ((cccReaderMonad C E).μ.app Y.unop : E ⟹ E ⟹ Y.unop ⟶ E ⟹ Y.unop) =
    𝟙 (E ⟹ X.unop) ≫ (envForget C E).map f ≫ 𝟙 (E ⟹ Y.unop)
  rw [Category.id_comp, envForget_map_eq_lift, cccReaderMonad_map, cccReaderMonad_μ_app]
  change (ihom E).map (curry (swapCart E X.unop ≫ f.toHom)) ≫
      curry (lift (fst E (E ⟹ E ⟹ Y.unop)) ((ihom.ev E).app (E ⟹ Y.unop)) ≫
        (ihom.ev E).app Y.unop) =
    curry (lift ((ihom.ev E).app X.unop) (fst E (E ⟹ X.unop)) ≫ f.toHom) ≫ 𝟙 (E ⟹ Y.unop)
  rw [Category.comp_id]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
  have hmid :
      E ◁ (ihom E).map (curry (swapCart E X.unop ≫ f.toHom)) ≫
          lift (fst E (E ⟹ E ⟹ Y.unop)) ((ihom.ev E).app (E ⟹ Y.unop)) =
        lift (fst E (E ⟹ X.unop)) ((ihom.ev E).app X.unop) ≫
          (E ◁ curry (swapCart E X.unop ≫ f.toHom)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd]
      rw [ihom.ev_naturality]
      change (ihom.ev E).app X.unop ≫ curry (swapCart E X.unop ≫ f.toHom) =
        lift (fst E (E ⟹ X.unop)) ((ihom.ev E).app X.unop) ≫
          E ◁ curry (swapCart E X.unop ≫ f.toHom) ≫ snd E (E ⟹ Y.unop)
      simp
  rw [← Category.assoc, hmid, Category.assoc, whiskerLeft_curry_ihom_ev_app, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapCart]

end RemarkKleisli

end

end Papers.arxiv_2503_20024
