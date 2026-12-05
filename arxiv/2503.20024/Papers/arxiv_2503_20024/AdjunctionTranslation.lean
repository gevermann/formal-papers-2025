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

public import PaperLib.CategoryTheory.Monad.Strong
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Types

/-!
# Translating Monads Along Adjunctions

This module formalizes Section 2 of Oleksandr Manzyuk, *Calculating monad transformers with
category theory* (`arXiv:2503.20024v1`), under standard Lean axioms.

Given an adjunction `adj : F ⊣ U` from `C` to `D` and a monad `T : Monad D`, the composite
endofunctor `F ⋙ T ⋙ U : C ⥤ C` carries a canonical monad structure `translateMonad adj T`
whose unit and multiplication are built from the unit and counit of `adj` together with the
unit and multiplication of `T`. Taking `T = Monad.id D` recovers `adj.toMonad`. We also prove
functoriality in `T`, compatibility with composition of adjunctions, the Kleisli `monadBind`
combinator API on `Monad (Type u)`, and the canonical (and unique) right tensorial strength
`typeRightStrength T : T.RightStrength` on any `Type u` monad.

## Main declarations

- `Papers.arxiv_2503_20024.coreHomEquivEquivAdjunction`,
  `Papers.arxiv_2503_20024.adjunction_homEquiv_eq_unit_comp`,
  `Papers.arxiv_2503_20024.adjunction_homEquiv_symm_eq_map_comp_counit`,
  `Papers.arxiv_2503_20024.adjunction_counit_unit_triangles`: equivalence between hom-set
  adjunctions and unit-counit adjunctions together with the Yoneda formulas and triangle
  identities.
- `Papers.arxiv_2503_20024.translateMonad`: translation of a monad `T : Monad D` along an
  adjunction `adj : F ⊣ U` to a monad on `C`.
- `Papers.arxiv_2503_20024.translateMonad_left_unit`,
  `Papers.arxiv_2503_20024.translateMonad_right_unit`,
  `Papers.arxiv_2503_20024.translateMonad_assoc`: diagrammatic proofs of the left identity,
  right identity, and associativity laws of `translateMonad adj T`.
- `Papers.arxiv_2503_20024.translateMonad_id`,
  `Papers.arxiv_2503_20024.translateMonadFunctor`,
  `Papers.arxiv_2503_20024.translateMonadCompIso`: recovery of `adj.toMonad` at `Monad.id D`,
  functoriality `Monad D ⥤ Monad C`, and compatibility with adjunction composition.
- `Papers.arxiv_2503_20024.monadBind`,
  `Papers.arxiv_2503_20024.typeRightStrength`,
  `Papers.arxiv_2503_20024.uniqueTypeRightStrength`: Kleisli bind laws and the unique right
  tensorial strength on any `T : Monad (Type u)`.

## Source correspondence

All references point to `calc-mts-with-cat-th.tex`
(`arXiv:2503.20024v1`):
- Section 2, Definition (L103–113) and Equations `\label{eq-varphi}`, `\label{eq-U-eps-eta-id}`
  (L115–163):
  `coreHomEquivEquivAdjunction`, `adjunction_homEquiv_eq_unit_comp`,
  `adjunction_homEquiv_symm_eq_map_comp_counit`, `adjunction_counit_unit_triangles`.
- Section 2 (L165–169): `translateMonad_id`.
- Section 2, Proposition `\label{pro-trans-monad-along-adjunction}` (L171–260),
  Diagram `\label{dia-identity-axioms-P}` (L189–219), and
  Diagram `\label{dia-assoc-axiom-P}` (L231–259):
  `translateMonad`, `translateMonad_dia1_topLeft_upper`, `translateMonad_dia1_topLeft_lower`,
  `translateMonad_dia1_topRight_sq`, `translateMonad_dia1_botLeft_sq`,
  `translateMonad_dia1_botRight_upper`, `translateMonad_dia1_botRight_lower`,
  `translateMonad_left_unit`, `translateMonad_right_unit`,
  `translateMonad_dia2_topLeft_sq`, `translateMonad_dia2_botLeft_sq`,
  `translateMonad_dia2_topRight_sq`, `translateMonad_dia2_botRight_sq`, `translateMonad_assoc`.
- Section 2, Remark (L262–280): `CategoryTheory.Monad.RightStrength`, `typeRightStrength`,
  `typeRightStrength_eq_monadBind`, `uniqueTypeRightStrength`.

## Formalization Notes

- Section 2, Equation `\label{eq-U-eps-eta-id}` (L148): the second arrow `UFUY → UY` in the
  right triangle identity is printed as `\eps_{U(\eps_Y)}` instead of `U(\eps_Y)`
  (`adjunction_counit_unit_triangles` formalizes the corrected identity
  `adj.unit.app (U.obj Y) ≫ U.map (adj.counit.app Y) = 𝟙 (U.obj Y)`).
-/

public section

namespace Papers.arxiv_2503_20024

open CategoryTheory Category MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃ u

section AdjunctionEquivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Extracts the natural hom-set equivalence `Adjunction.CoreHomEquiv F U` from a unit-counit
adjunction `adj : F ⊣ U`. -/
@[expose] def coreHomEquivOfAdjunction {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    Adjunction.CoreHomEquiv F U where
  homEquiv := adj.homEquiv
  homEquiv_naturality_left_symm := adj.homEquiv_naturality_left_symm
  homEquiv_naturality_right := adj.homEquiv_naturality_right

@[simp]
lemma coreHomEquivOfAdjunction_homEquiv {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    (coreHomEquivOfAdjunction adj).homEquiv = adj.homEquiv :=
  rfl

/-- Canonical bijection between hom-set adjunctions `Adjunction.CoreHomEquiv F U` and unit-counit
adjunctions `F ⊣ U` between functors `F : C ⥤ D` and `U : D ⥤ C`. -/
@[expose] def coreHomEquivEquivAdjunction (F : C ⥤ D) (U : D ⥤ C) :
    Adjunction.CoreHomEquiv F U ≃ (F ⊣ U) where
  toFun := Adjunction.mkOfHomEquiv
  invFun := coreHomEquivOfAdjunction
  left_inv c := by
    cases c
    simp [coreHomEquivOfAdjunction]
  right_inv adj := by
    ext X
    simp [coreHomEquivOfAdjunction, Adjunction.homEquiv_id]

@[simp]
lemma coreHomEquivEquivAdjunction_apply {F : C ⥤ D} {U : D ⥤ C}
    (c : Adjunction.CoreHomEquiv F U) :
    coreHomEquivEquivAdjunction F U c = Adjunction.mkOfHomEquiv c :=
  rfl

@[simp]
lemma coreHomEquivEquivAdjunction_symm_apply {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    (coreHomEquivEquivAdjunction F U).symm adj = coreHomEquivOfAdjunction adj :=
  rfl

/-- Yoneda formula expressing the forward hom-set bijection `adj.homEquiv X Y` in terms of the
adjunction unit `adj.unit.app X = adj.homEquiv X (F.obj X) (𝟙 (F.obj X))`. -/
theorem adjunction_homEquiv_eq_unit_comp {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    (X : C) (Y : D) (f : F.obj X ⟶ Y) :
    adj.homEquiv X Y f = adj.unit.app X ≫ U.map f ∧
      adj.unit.app X = adj.homEquiv X (F.obj X) (𝟙 (F.obj X)) :=
  ⟨Adjunction.homEquiv_unit adj X Y f, (adj.homEquiv_id X).symm⟩

/-- Yoneda formula expressing the inverse hom-set bijection `(adj.homEquiv X Y).symm` in terms of
the adjunction counit `adj.counit.app Y = (adj.homEquiv (U.obj Y) Y).symm (𝟙 (U.obj Y))`. -/
theorem adjunction_homEquiv_symm_eq_map_comp_counit {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    (X : C) (Y : D) (g : X ⟶ U.obj Y) :
    (adj.homEquiv X Y).symm g = F.map g ≫ adj.counit.app Y ∧
      adj.counit.app Y = (adj.homEquiv (U.obj Y) Y).symm (𝟙 (U.obj Y)) :=
  ⟨Adjunction.homEquiv_counit adj X Y g, (adj.homEquiv_symm_id Y).symm⟩

/-- Both triangular counit-unit identities for an adjunction `adj : F ⊣ U`. -/
theorem adjunction_counit_unit_triangles {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    (X : C) (Y : D) :
    F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X) = 𝟙 (F.obj X) ∧
      adj.unit.app (U.obj Y) ≫ U.map (adj.counit.app Y) = 𝟙 (U.obj Y) :=
  ⟨adj.left_triangle_components X, adj.right_triangle_components Y⟩

end AdjunctionEquivalence

section TranslateMonad

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {F : C ⥤ D} {U : D ⥤ C}

/-- Unit natural transformation `e^P : 𝟭 C ⟶ F ⋙ T ⋙ U` for the translation of `T : Monad D`
along `adj : F ⊣ U`, with components `adj.unit.app X ≫ U.map (T.η.app (F.obj X))`. -/
@[expose] def translateMonadUnit (adj : F ⊣ U) (T : Monad D) :
    𝟭 C ⟶ F ⋙ (T : D ⥤ D) ⋙ U where
  app X := adj.unit.app X ≫ U.map (T.η.app (F.obj X))
  naturality X Y f := by
    dsimp
    rw [Category.assoc, ← U.map_comp, ← CategoryTheory.Monad.unit_naturality D T (F.map f),
      U.map_comp, ← Category.assoc, ← adj.unit_naturality f, Category.assoc]

@[simp]
lemma translateMonadUnit_app (adj : F ⊣ U) (T : Monad D) (X : C) :
    (translateMonadUnit adj T).app X = adj.unit.app X ≫ U.map (T.η.app (F.obj X)) :=
  rfl

/-- Multiplication natural transformation `m^P` on `F ⋙ T ⋙ U` for the translation of
`T : Monad D` along `adj : F ⊣ U`, with components
`U.map (T.map (adj.counit.app (T.obj (F.obj X)))) ≫ U.map (T.μ.app (F.obj X))`. -/
@[expose] def translateMonadMul (adj : F ⊣ U) (T : Monad D) :
    (F ⋙ (T : D ⥤ D) ⋙ U) ⋙ (F ⋙ (T : D ⥤ D) ⋙ U) ⟶ F ⋙ (T : D ⥤ D) ⋙ U where
  app X := U.map (T.map (adj.counit.app (T.obj (F.obj X)))) ≫ U.map (T.μ.app (F.obj X))
  naturality X Y f := by
    dsimp
    simp only [← U.map_comp]
    congr 1
    have hnat : F.map (U.map (T.map (F.map f))) ≫ adj.counit.app (T.obj (F.obj Y)) =
        adj.counit.app (T.obj (F.obj X)) ≫ T.map (F.map f) :=
      adj.counit.naturality (T.map (F.map f))
    rw [← Category.assoc, ← (T : D ⥤ D).map_comp, hnat, (T : D ⥤ D).map_comp, Category.assoc,
      CategoryTheory.Monad.mu_naturality D T (F.map f), Category.assoc]

@[simp]
lemma translateMonadMul_app (adj : F ⊣ U) (T : Monad D) (X : C) :
    (translateMonadMul adj T).app X =
      U.map (T.map (adj.counit.app (T.obj (F.obj X)))) ≫ U.map (T.μ.app (F.obj X)) :=
  rfl

/-- Upper top-left triangle in the identity-axioms diagram for `translateMonad adj T`:
the right counit-unit identity evaluated at `T.obj (F.obj X)`. -/
theorem translateMonad_dia1_topLeft_upper (adj : F ⊣ U) (T : Monad D) (X : C) :
    adj.unit.app (U.obj (T.obj (F.obj X))) ≫ U.map (adj.counit.app (T.obj (F.obj X))) =
      𝟙 (U.obj (T.obj (F.obj X))) :=
  adj.right_triangle_components (T.obj (F.obj X))

/-- Lower top-left triangle in the identity-axioms diagram for `translateMonad adj T`:
image under `U ∘ T` of the left counit-unit identity evaluated at `X`. -/
theorem translateMonad_dia1_topLeft_lower (adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.map (F.map (adj.unit.app X))) ≫ U.map (T.map (adj.counit.app (F.obj X))) =
      𝟙 (U.obj (T.obj (F.obj X))) := by
  rw [← U.map_comp, ← (T : D ⥤ D).map_comp, adj.left_triangle_components X]
  dsimp
  rw [(T : D ⥤ D).map_id, U.map_id]

/-- Top-right naturality square in the identity-axioms diagram for `translateMonad adj T`,
derived from naturality of `T.η` at `adj.counit.app (T.obj (F.obj X))`. -/
theorem translateMonad_dia1_topRight_sq (adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.η.app (F.obj (U.obj (T.obj (F.obj X))))) ≫
        U.map (T.map (adj.counit.app (T.obj (F.obj X)))) =
      U.map (adj.counit.app (T.obj (F.obj X))) ≫ U.map (T.η.app (T.obj (F.obj X))) := by
  rw [← U.map_comp, ← U.map_comp, ← CategoryTheory.Monad.unit_naturality D T]
  dsimp

/-- Bottom-left naturality square in the identity-axioms diagram for `translateMonad adj T`,
derived from naturality of `adj.counit` at `T.η.app (F.obj X)`. -/
theorem translateMonad_dia1_botLeft_sq (adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.map (F.map (U.map (T.η.app (F.obj X))))) ≫
        U.map (T.map (adj.counit.app (T.obj (F.obj X)))) =
      U.map (T.map (adj.counit.app (F.obj X))) ≫ U.map (T.map (T.η.app (F.obj X))) := by
  rw [← U.map_comp, ← (T : D ⥤ D).map_comp, ← U.map_comp, ← (T : D ⥤ D).map_comp]
  congr 2
  exact adj.counit.naturality (T.η.app (F.obj X))

/-- Upper bottom-right triangle in the identity-axioms diagram for `translateMonad adj T`,
derived from the left unit axiom of `T` at `F.obj X`. -/
theorem translateMonad_dia1_botRight_upper {F : C ⥤ D} {U : D ⥤ C}
    (_adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.η.app (T.obj (F.obj X))) ≫ U.map (T.μ.app (F.obj X)) =
      𝟙 (U.obj (T.obj (F.obj X))) := by
  rw [← U.map_comp]
  exact (congrArg U.map (T.left_unit (F.obj X))).trans (U.map_id (T.obj (F.obj X)))

/-- Lower bottom-right triangle in the identity-axioms diagram for `translateMonad adj T`,
derived from the right unit axiom of `T` at `F.obj X`. -/
theorem translateMonad_dia1_botRight_lower {F : C ⥤ D} {U : D ⥤ C}
    (_adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.map (T.η.app (F.obj X))) ≫ U.map (T.μ.app (F.obj X)) =
      𝟙 (U.obj (T.obj (F.obj X))) := by
  rw [← U.map_comp]
  exact (congrArg U.map (T.right_unit (F.obj X))).trans (U.map_id (T.obj (F.obj X)))

/-- Left identity axiom `e^P_{PX} ≫ m^P_X = 𝟙 (PX)` for `translateMonad adj T`, proved by
chasing the upper cells of the identity-axioms diagram. -/
theorem translateMonad_left_unit (adj : F ⊣ U) (T : Monad D) (X : C) :
    (translateMonadUnit adj T).app (U.obj (T.obj (F.obj X))) ≫
        (translateMonadMul adj T).app X =
      𝟙 (U.obj (T.obj (F.obj X))) := by
  rw [translateMonadUnit_app, translateMonadMul_app]
  calc
    (adj.unit.app (U.obj (T.obj (F.obj X))) ≫
        U.map (T.η.app (F.obj (U.obj (T.obj (F.obj X)))))) ≫
        U.map (T.map (adj.counit.app (T.obj (F.obj X)))) ≫ U.map (T.μ.app (F.obj X))
      = adj.unit.app (U.obj (T.obj (F.obj X))) ≫
          (U.map (T.η.app (F.obj (U.obj (T.obj (F.obj X))))) ≫
            U.map (T.map (adj.counit.app (T.obj (F.obj X))))) ≫
          U.map (T.μ.app (F.obj X)) := by simp only [Category.assoc]
    _ = adj.unit.app (U.obj (T.obj (F.obj X))) ≫
          (U.map (adj.counit.app (T.obj (F.obj X))) ≫
            U.map (T.η.app (T.obj (F.obj X)))) ≫
          U.map (T.μ.app (F.obj X)) := by
          rw [translateMonad_dia1_topRight_sq adj T X]
    _ = (adj.unit.app (U.obj (T.obj (F.obj X))) ≫
          U.map (adj.counit.app (T.obj (F.obj X)))) ≫
          (U.map (T.η.app (T.obj (F.obj X))) ≫ U.map (T.μ.app (F.obj X))) := by
          simp only [Category.assoc]
    _ = 𝟙 (U.obj (T.obj (F.obj X))) := by
          rw [translateMonad_dia1_topLeft_upper adj T X,
            translateMonad_dia1_botRight_upper adj T X]
          exact Category.id_comp _

/-- Right identity axiom `P(e^P_X) ≫ m^P_X = 𝟙 (PX)` for `translateMonad adj T`, proved by
chasing the lower cells of the identity-axioms diagram. -/
theorem translateMonad_right_unit (adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.map (F.map ((translateMonadUnit adj T).app X))) ≫
        (translateMonadMul adj T).app X =
      𝟙 (U.obj (T.obj (F.obj X))) := by
  rw [translateMonadUnit_app, translateMonadMul_app, F.map_comp, (T : D ⥤ D).map_comp, U.map_comp]
  calc
    (U.map (T.map (F.map (adj.unit.app X))) ≫
        U.map (T.map (F.map (U.map (T.η.app (F.obj X)))))) ≫
        U.map (T.map (adj.counit.app (T.obj (F.obj X)))) ≫ U.map (T.μ.app (F.obj X))
      = U.map (T.map (F.map (adj.unit.app X))) ≫
          (U.map (T.map (F.map (U.map (T.η.app (F.obj X))))) ≫
            U.map (T.map (adj.counit.app (T.obj (F.obj X))))) ≫
          U.map (T.μ.app (F.obj X)) := by simp only [Category.assoc]
    _ = U.map (T.map (F.map (adj.unit.app X))) ≫
          (U.map (T.map (adj.counit.app (F.obj X))) ≫
            U.map (T.map (T.η.app (F.obj X)))) ≫
          U.map (T.μ.app (F.obj X)) := by
          rw [translateMonad_dia1_botLeft_sq adj T X]
    _ = (U.map (T.map (F.map (adj.unit.app X))) ≫
          U.map (T.map (adj.counit.app (F.obj X)))) ≫
          (U.map (T.map (T.η.app (F.obj X))) ≫ U.map (T.μ.app (F.obj X))) := by
          simp only [Category.assoc]
    _ = 𝟙 (U.obj (T.obj (F.obj X))) := by
          rw [translateMonad_dia1_topLeft_lower adj T X,
            translateMonad_dia1_botRight_lower adj T X]
          exact Category.id_comp _

/-- Top-left square in the associativity diagram for `translateMonad adj T`, derived from
naturality of `adj.counit` at `T.map (adj.counit.app (T.obj (F.obj X)))`. -/
theorem translateMonad_dia2_topLeft_sq (adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.map (adj.counit.app (T.obj (F.obj (U.obj (T.obj (F.obj X))))))) ≫
        U.map (T.map (T.map (adj.counit.app (T.obj (F.obj X))))) =
      U.map (T.map (F.map (U.map (T.map (adj.counit.app (T.obj (F.obj X))))))) ≫
        U.map (T.map (adj.counit.app (T.obj (T.obj (F.obj X))))) := by
  simp only [← U.map_comp, ← (T : D ⥤ D).map_comp]
  congr 2
  exact (adj.counit.naturality (T.map (adj.counit.app (T.obj (F.obj X))))).symm

/-- Bottom-left square in the associativity diagram for `translateMonad adj T`, derived from
naturality of `adj.counit` at `T.μ.app (F.obj X)`. -/
theorem translateMonad_dia2_botLeft_sq (adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.map (adj.counit.app (T.obj (T.obj (F.obj X))))) ≫
        U.map (T.map (T.μ.app (F.obj X))) =
      U.map (T.map (F.map (U.map (T.μ.app (F.obj X))))) ≫
        U.map (T.map (adj.counit.app (T.obj (F.obj X)))) := by
  simp only [← U.map_comp, ← (T : D ⥤ D).map_comp]
  congr 2
  exact (adj.counit.naturality (T.μ.app (F.obj X))).symm

/-- Top-right square in the associativity diagram for `translateMonad adj T`, derived from
naturality of `T.μ` at `adj.counit.app (T.obj (F.obj X))`. -/
theorem translateMonad_dia2_topRight_sq (adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.μ.app (F.obj (U.obj (T.obj (F.obj X))))) ≫
        U.map (T.map (adj.counit.app (T.obj (F.obj X)))) =
      U.map (T.map (T.map (adj.counit.app (T.obj (F.obj X))))) ≫
        U.map (T.μ.app (T.obj (F.obj X))) := by
  rw [← U.map_comp, ← U.map_comp, ← CategoryTheory.Monad.mu_naturality D T]
  dsimp

/-- Bottom-right square in the associativity diagram for `translateMonad adj T`, derived from
the associativity axiom of the monad `T` at `F.obj X`. -/
theorem translateMonad_dia2_botRight_sq {F : C ⥤ D} {U : D ⥤ C}
    (_adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.μ.app (T.obj (F.obj X))) ≫ U.map (T.μ.app (F.obj X)) =
      U.map (T.map (T.μ.app (F.obj X))) ≫ U.map (T.μ.app (F.obj X)) := by
  rw [← U.map_comp, ← U.map_comp, T.assoc (F.obj X)]

/-- Associativity axiom `P(m^P_X) ≫ m^P_X = m^P_{PX} ≫ m^P_X` for `translateMonad adj T`,
proved by chasing the four squares of the associativity diagram. -/
theorem translateMonad_assoc (adj : F ⊣ U) (T : Monad D) (X : C) :
    U.map (T.map (F.map ((translateMonadMul adj T).app X))) ≫
        (translateMonadMul adj T).app X =
      (translateMonadMul adj T).app (U.obj (T.obj (F.obj X))) ≫
        (translateMonadMul adj T).app X := by
  rw [translateMonadMul_app, translateMonadMul_app, F.map_comp, (T : D ⥤ D).map_comp, U.map_comp]
  symm
  calc
    (U.map (T.map (adj.counit.app (T.obj (F.obj (U.obj (T.obj (F.obj X))))))) ≫
        U.map (T.μ.app (F.obj (U.obj (T.obj (F.obj X)))))) ≫
        U.map (T.map (adj.counit.app (T.obj (F.obj X)))) ≫ U.map (T.μ.app (F.obj X))
      = U.map (T.map (adj.counit.app (T.obj (F.obj (U.obj (T.obj (F.obj X))))))) ≫
          (U.map (T.μ.app (F.obj (U.obj (T.obj (F.obj X))))) ≫
            U.map (T.map (adj.counit.app (T.obj (F.obj X))))) ≫
          U.map (T.μ.app (F.obj X)) := by simp only [Category.assoc]
    _ = (U.map (T.map (adj.counit.app (T.obj (F.obj (U.obj (T.obj (F.obj X))))))) ≫
          U.map (T.map (T.map (adj.counit.app (T.obj (F.obj X)))))) ≫
          U.map (T.μ.app (T.obj (F.obj X))) ≫ U.map (T.μ.app (F.obj X)) := by
          rw [translateMonad_dia2_topRight_sq adj T X]
          simp only [Category.assoc]
    _ = U.map (T.map (F.map (U.map (T.map (adj.counit.app (T.obj (F.obj X))))))) ≫
          U.map (T.map (adj.counit.app (T.obj (T.obj (F.obj X))))) ≫
          (U.map (T.μ.app (T.obj (F.obj X))) ≫ U.map (T.μ.app (F.obj X))) := by
          rw [translateMonad_dia2_topLeft_sq adj T X]
          simp only [Category.assoc]
    _ = U.map (T.map (F.map (U.map (T.map (adj.counit.app (T.obj (F.obj X))))))) ≫
          (U.map (T.map (adj.counit.app (T.obj (T.obj (F.obj X))))) ≫
            U.map (T.map (T.μ.app (F.obj X)))) ≫
          U.map (T.μ.app (F.obj X)) := by
          rw [translateMonad_dia2_botRight_sq adj T X]
          simp only [Category.assoc]
    _ = (U.map (T.map (F.map (U.map (T.map (adj.counit.app (T.obj (F.obj X))))))) ≫
          U.map (T.map (F.map (U.map (T.μ.app (F.obj X)))))) ≫
          U.map (T.map (adj.counit.app (T.obj (F.obj X)))) ≫ U.map (T.μ.app (F.obj X)) := by
          rw [translateMonad_dia2_botLeft_sq adj T X]
          simp only [Category.assoc]

/-- Translation of a monad `T : Monad D` along an adjunction `adj : F ⊣ U` from `C` to `D`,
producing a monad on `C` with underlying functor `F ⋙ T ⋙ U`. -/
@[expose] def translateMonad (adj : F ⊣ U) (T : Monad D) : Monad C where
  toFunctor := F ⋙ (T : D ⥤ D) ⋙ U
  η := translateMonadUnit adj T
  μ := translateMonadMul adj T
  assoc := translateMonad_assoc adj T
  left_unit := translateMonad_left_unit adj T
  right_unit := translateMonad_right_unit adj T

lemma translateMonad_toFunctor (adj : F ⊣ U) (T : Monad D) :
    ((translateMonad adj T : Monad C) : C ⥤ C) = F ⋙ (T : D ⥤ D) ⋙ U :=
  rfl

@[simp]
lemma translateMonad_obj (adj : F ⊣ U) (T : Monad D) (X : C) :
    (translateMonad adj T).obj X = U.obj (T.obj (F.obj X)) :=
  rfl

@[simp]
lemma translateMonad_map (adj : F ⊣ U) (T : Monad D) {X Y : C} (f : X ⟶ Y) :
    (translateMonad adj T).map f = U.map (T.map (F.map f)) :=
  rfl

@[simp]
lemma translateMonad_η_app (adj : F ⊣ U) (T : Monad D) (X : C) :
    (translateMonad adj T).η.app X = adj.unit.app X ≫ U.map (T.η.app (F.obj X)) :=
  rfl

@[simp]
lemma translateMonad_μ_app (adj : F ⊣ U) (T : Monad D) (X : C) :
    (translateMonad adj T).μ.app X =
      U.map (T.map (adj.counit.app (T.obj (F.obj X)))) ≫ U.map (T.μ.app (F.obj X)) :=
  rfl

/-- Translating the identity monad `Monad.id D` along `adj : F ⊣ U` recovers the monad
`adj.toMonad` canonically associated with the adjunction. -/
@[simp]
theorem translateMonad_id (adj : F ⊣ U) :
    translateMonad adj (Monad.id D) = adj.toMonad := by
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
    (fun X ↦ ?_) (fun X ↦ ?_)
  · dsimp [translateMonad, translateMonadUnit, Monad.id, Adjunction.toMonad]
    rw [U.map_id, Category.comp_id]
  · dsimp [translateMonad, translateMonadMul, Monad.id, Adjunction.toMonad]
    rw [U.map_id, Category.comp_id]

/-- Canonical monad isomorphism `translateMonad adj (Monad.id D) ≅ adj.toMonad`. -/
def translateMonadIdIso (adj : F ⊣ U) :
    translateMonad adj (Monad.id D) ≅ adj.toMonad :=
  eqToIso (translateMonad_id adj)

/-- A monad morphism `θ : T₁ ⟶ T₂` on `D` induces a monad morphism
`translateMonad adj T₁ ⟶ translateMonad adj T₂` on `C`. -/
@[expose] def translateMonadHom (adj : F ⊣ U) {T₁ T₂ : Monad D} (θ : T₁ ⟶ T₂) :
    translateMonad adj T₁ ⟶ translateMonad adj T₂ where
  app X := U.map (θ.app (F.obj X))
  naturality X Y f := by
    change U.map (T₁.map (F.map f)) ≫ U.map (θ.app (F.obj Y)) =
      U.map (θ.app (F.obj X)) ≫ U.map (T₂.map (F.map f))
    rw [← U.map_comp, ← U.map_comp, θ.toNatTrans.naturality (F.map f)]
  app_η X := by
    change (adj.unit.app X ≫ U.map (T₁.η.app (F.obj X))) ≫ U.map (θ.app (F.obj X)) =
      adj.unit.app X ≫ U.map (T₂.η.app (F.obj X))
    rw [Category.assoc, ← U.map_comp, θ.app_η (F.obj X)]
  app_μ X := by
    dsimp
    simp only [← U.map_comp]
    congr 1
    calc
      (T₁.map (adj.counit.app (T₁.obj (F.obj X))) ≫ T₁.μ.app (F.obj X)) ≫ θ.app (F.obj X)
        = T₁.map (adj.counit.app (T₁.obj (F.obj X))) ≫
            (T₁.μ.app (F.obj X) ≫ θ.app (F.obj X)) := by simp only [Category.assoc]
      _ = T₁.map (adj.counit.app (T₁.obj (F.obj X))) ≫
            T₁.map (θ.app (F.obj X)) ≫ θ.app (T₂.obj (F.obj X)) ≫ T₂.μ.app (F.obj X) := by
            rw [θ.app_μ (F.obj X)]
            simp only [Category.assoc]
      _ = (T₁.map (adj.counit.app (T₁.obj (F.obj X))) ≫ T₁.map (θ.app (F.obj X))) ≫
            θ.app (T₂.obj (F.obj X)) ≫ T₂.μ.app (F.obj X) := by
            simp only [Category.assoc]
      _ = T₁.map (adj.counit.app (T₁.obj (F.obj X)) ≫ θ.app (F.obj X)) ≫
            θ.app (T₂.obj (F.obj X)) ≫ T₂.μ.app (F.obj X) := by
            rw [← (T₁ : D ⥤ D).map_comp]
      _ = T₁.map (F.map (U.map (θ.app (F.obj X))) ≫ adj.counit.app (T₂.obj (F.obj X))) ≫
            θ.app (T₂.obj (F.obj X)) ≫ T₂.μ.app (F.obj X) := by
            have hnat : F.map (U.map (θ.app (F.obj X))) ≫ adj.counit.app (T₂.obj (F.obj X)) =
                adj.counit.app (T₁.obj (F.obj X)) ≫ θ.app (F.obj X) :=
              adj.counit.naturality (θ.app (F.obj X))
            rw [← hnat]
      _ = T₁.map (F.map (U.map (θ.app (F.obj X)))) ≫
            (T₁.map (adj.counit.app (T₂.obj (F.obj X))) ≫ θ.app (T₂.obj (F.obj X))) ≫
            T₂.μ.app (F.obj X) := by
            rw [(T₁ : D ⥤ D).map_comp]
            simp only [Category.assoc]
      _ = (T₁.map (F.map (U.map (θ.app (F.obj X)))) ≫
            θ.app (F.obj (U.obj (T₂.obj (F.obj X))))) ≫
            T₂.map (adj.counit.app (T₂.obj (F.obj X))) ≫ T₂.μ.app (F.obj X) := by
            have hnat : T₁.map (adj.counit.app (T₂.obj (F.obj X))) ≫ θ.app (T₂.obj (F.obj X)) =
                θ.app (F.obj (U.obj (T₂.obj (F.obj X)))) ≫
                  T₂.map (adj.counit.app (T₂.obj (F.obj X))) :=
              θ.toNatTrans.naturality (adj.counit.app (T₂.obj (F.obj X)))
            rw [hnat]
            simp only [Category.assoc]

@[simp]
lemma translateMonadHom_app (adj : F ⊣ U) {T₁ T₂ : Monad D} (θ : T₁ ⟶ T₂) (X : C) :
    (translateMonadHom adj θ).app X = U.map (θ.app (F.obj X)) :=
  rfl

/-- Functor `Monad D ⥤ Monad C` given by translating monads along `adj : F ⊣ U`. -/
@[expose] def translateMonadFunctor (adj : F ⊣ U) : Monad D ⥤ Monad C where
  obj := translateMonad adj
  map := translateMonadHom adj
  map_id T := by
    ext X
    change U.map (𝟙 (T.obj (F.obj X))) = 𝟙 (U.obj (T.obj (F.obj X)))
    exact U.map_id (T.obj (F.obj X))
  map_comp θ₁ θ₂ := by
    ext X
    change U.map (θ₁.app (F.obj X) ≫ θ₂.app (F.obj X)) =
      U.map (θ₁.app (F.obj X)) ≫ U.map (θ₂.app (F.obj X))
    exact U.map_comp (θ₁.app (F.obj X)) (θ₂.app (F.obj X))

@[simp]
lemma translateMonadFunctor_obj (adj : F ⊣ U) (T : Monad D) :
    (translateMonadFunctor adj).obj T = translateMonad adj T :=
  rfl

@[simp]
lemma translateMonadFunctor_map (adj : F ⊣ U) {T₁ T₂ : Monad D} (θ : T₁ ⟶ T₂) :
    (translateMonadFunctor adj).map θ = translateMonadHom adj θ :=
  rfl

/-- An isomorphism of monads `T₁ ≅ T₂` on `D` induces an isomorphism of translated monads on `C`. -/
@[expose] def translateMonadIso (adj : F ⊣ U) {T₁ T₂ : Monad D} (e : T₁ ≅ T₂) :
    translateMonad adj T₁ ≅ translateMonad adj T₂ :=
  (translateMonadFunctor adj).mapIso e

@[simp]
lemma translateMonadIso_hom_app (adj : F ⊣ U) {T₁ T₂ : Monad D} (e : T₁ ≅ T₂) (X : C) :
    (translateMonadIso adj e).hom.app X = U.map (e.hom.app (F.obj X)) :=
  rfl

@[simp]
lemma translateMonadIso_inv_app (adj : F ⊣ U) {T₁ T₂ : Monad D} (e : T₁ ≅ T₂) (X : C) :
    (translateMonadIso adj e).inv.app X = U.map (e.inv.app (F.obj X)) :=
  rfl

/-- Translating a monad `T : Monad E` along a composite adjunction `adj₁.comp adj₂` is canonically
equal to translating `T` first along `adj₂` and then along `adj₁`. -/
theorem translateMonad_comp {E : Type u₃} [Category.{v₃} E]
    {F₁ : C ⥤ D} {U₁ : D ⥤ C} {F₂ : D ⥤ E} {U₂ : E ⥤ D}
    (adj₁ : F₁ ⊣ U₁) (adj₂ : F₂ ⊣ U₂) (T : Monad E) :
    translateMonad (adj₁.comp adj₂) T = translateMonad adj₁ (translateMonad adj₂ T) := by
  have heq :
      ∀ {M₁ M₂ : Monad C}
        (hF : M₁.toFunctor = M₂.toFunctor),
        (∀ X, HEq (M₁.η.app X) (M₂.η.app X)) →
        (∀ X, HEq (M₁.μ.app X) (M₂.μ.app X)) →
        M₁ = M₂ := by
    intro M₁ M₂ hF' hη' hμ'
    cases M₁ with
    | mk F₁' η₁ μ₁ assoc₁ l₁ r₁ =>
      cases M₂ with
      | mk F₂' η₂ μ₂ assoc₂ l₂ r₂ =>
        dsimp at hF'
        cases hF'
        have hη'' : η₁ = η₂ := NatTrans.ext (funext fun X ↦ eq_of_heq (hη' X))
        have hμ'' : μ₁ = μ₂ := NatTrans.ext (funext fun X ↦ eq_of_heq (hμ' X))
        cases hη''
        cases hμ''
        rfl
  refine heq
    (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
    (fun X ↦ ?_) (fun X ↦ ?_)
  · dsimp [translateMonad, translateMonadUnit]
    rw [Adjunction.comp_unit_app, U₁.map_comp, Category.assoc]
  · dsimp [translateMonad, translateMonadMul]
    rw [Adjunction.comp_counit_app, (T : E ⥤ E).map_comp, U₂.map_comp, U₁.map_comp,
      U₁.map_comp, Category.assoc]

/-- Translating a monad `T : Monad E` along a composite adjunction `adj₁.comp adj₂` is canonically
isomorphic to translating `T` first along `adj₂` and then along `adj₁`. -/
def translateMonadCompIso {E : Type u₃} [Category.{v₃} E]
    {F₁ : C ⥤ D} {U₁ : D ⥤ C} {F₂ : D ⥤ E} {U₂ : E ⥤ D}
    (adj₁ : F₁ ⊣ U₁) (adj₂ : F₂ ⊣ U₂) (T : Monad E) :
    translateMonad (adj₁.comp adj₂) T ≅ translateMonad adj₁ (translateMonad adj₂ T) :=
  eqToIso (translateMonad_comp adj₁ adj₂ T)

end TranslateMonad

section TypeKleisliAndStrength

/-- Categorical Kleisli bind combinator `c >>= k := μ_Y (T(k) c)` associated with any category
monad `T : Monad (Type u)`. -/
@[expose] def monadBind (T : Monad (Type u)) {X Y : Type u} (c : T.obj X) (k : X → T.obj Y) :
    T.obj Y :=
  T.μ.app Y (T.map (↾k) c)

lemma monadBind_def (T : Monad (Type u)) {X Y : Type u} (c : T.obj X) (k : X → T.obj Y) :
    monadBind T c k = T.μ.app Y (T.map (↾k) c) :=
  rfl

/-- Left identity law `(return x) >>= k = k x` for `monadBind T`. -/
@[simp]
theorem monadBind_pure_left (T : Monad (Type u)) {X Y : Type u} (x : X) (k : X → T.obj Y) :
    monadBind T (dsimp% T.η.app X x) k = k x := by
  have hnat := ConcreteCategory.congr_hom (T.η.naturality (↾k)) x
  have hunit := ConcreteCategory.congr_hom (T.left_unit Y) (k x)
  dsimp at hnat hunit
  rw [monadBind_def, ← hnat]
  exact hunit

/-- Right identity law `c >>= return = c` for `monadBind T`. -/
@[simp]
theorem monadBind_pure_right (T : Monad (Type u)) {X : Type u} (c : T.obj X) :
    monadBind T c (fun x ↦ dsimp% T.η.app X x) = c := by
  rw [monadBind_def]
  exact ConcreteCategory.congr_hom (T.right_unit X) c

/-- Associativity law `(c >>= f) >>= g = c >>= (fun x ↦ f x >>= g)` for `monadBind T`. -/
@[simp]
theorem monadBind_assoc (T : Monad (Type u)) {X Y Z : Type u}
    (c : T.obj X) (f : X → T.obj Y) (g : Y → T.obj Z) :
    monadBind T (monadBind T c f) g = monadBind T c (fun x ↦ monadBind T (f x) g) := by
  have hnat := ConcreteCategory.congr_hom (T.μ.naturality (↾g)) (T.map (↾f) c)
  have hassoc := ConcreteCategory.congr_hom (T.assoc Z) (T.map (T.map (↾g)) (T.map (↾f) c))
  dsimp at hnat hassoc
  have hcomp : (↾fun x ↦ monadBind T (f x) g) = (↾f) ≫ T.map (↾g) ≫ T.μ.app Z := by
    ext x
    simp [monadBind_def]
  rw [monadBind_def, monadBind_def, ← hnat, ← hassoc, monadBind_def, hcomp,
    T.map_comp, T.map_comp]
  rfl

/-- Expresses `T.map f c` in bind-return form `c >>= (return ∘ f)`. -/
theorem map_eq_monadBind_pure (T : Monad (Type u)) {X Y : Type u} (f : X ⟶ Y) (c : T.obj X) :
    T.map f c = monadBind T c (fun x ↦ T.η.app Y (f x)) := by
  have hcomp : (↾fun x ↦ T.η.app Y (f x)) = f ≫ T.η.app Y := rfl
  rw [monadBind_def, hcomp, T.map_comp]
  exact (ConcreteCategory.congr_hom (T.right_unit Y) (T.map f c)).symm

/-- Expresses `T.μ.app X z` (`join z`) in bind form `z >>= id`. -/
theorem μ_app_eq_monadBind_id (T : Monad (Type u)) {X : Type u} (z : T.obj (T.obj X)) :
    T.μ.app X z = monadBind T z _root_.id := by
  have hid : (↾(_root_.id : T.obj X → T.obj X)) = 𝟙 (T.obj X) := rfl
  rw [monadBind_def, hid, T.map_id]
  rfl

/-- Agreement of `monadBind` on `ofTypeMonad m` with Lean's `(· >>= ·)` for any lawful `Type u`
monad `m`. -/
@[simp]
theorem ofTypeMonad_monadBind (m : Type u → Type u) [_root_.Monad m] [LawfulMonad m]
    {X Y : Type u} (c : m X) (k : X → m Y) :
    monadBind (ofTypeMonad m) c k = (c >>= k) := by
  change (ofTypeMonad m).μ.app Y ((ofTypeMonad m).map (↾k) c) = (c >>= k)
  change joinM (k <$> c) = (c >>= k)
  simp [joinM, bind_map_left]

/-- Canonical right tensorial strength `t_{X, Y} : T X × Y ⟶ T (X × Y)` on any `Type u` monad `T`,
sending `(c, y)` to `T.map (fun x ↦ (x, y)) c`. -/
def typeRightStrength (T : Monad (Type u)) : T.RightStrength where
  app X Y := ↾fun p : T.obj X × Y ↦ T.map (↾fun x : X ↦ (x, p.2)) p.1
  naturality {X X' Y Y'} f g := by
    ext ⟨c, y⟩
    change T.map (↾fun x' : X' ↦ (x', g y)) (T.map f c) =
      T.map (f ⊗ₘ g) (T.map (↾fun x : X ↦ (x, y)) c)
    have h₁ : T.map (↾fun x' : X' ↦ (x', g y)) (T.map f c) =
        (T.map f ≫ T.map (↾fun x' : X' ↦ (x', g y))) c := rfl
    have h₂ : T.map (f ⊗ₘ g) (T.map (↾fun x : X ↦ (x, y)) c) =
        (T.map (↾fun x : X ↦ (x, y)) ≫ T.map (f ⊗ₘ g)) c := rfl
    rw [h₁, h₂, ← T.map_comp, ← T.map_comp]
    rfl
  rightUnitor X := by
    ext ⟨c, u⟩
    cases u
    change T.map (ρ_ X).hom (T.map (↾fun x : X ↦ (x, PUnit.unit)) c) = c
    have hcomp : (↾fun x : X ↦ (x, PUnit.unit)) ≫ (ρ_ X).hom = 𝟙 X := rfl
    have h₁ : T.map (ρ_ X).hom (T.map (↾fun x : X ↦ (x, PUnit.unit)) c) =
        (T.map (↾fun x : X ↦ (x, PUnit.unit)) ≫ T.map (ρ_ X).hom) c := rfl
    rw [h₁, ← T.map_comp, hcomp, T.map_id]
    rfl
  associator A B D := by
    ext ⟨⟨c, b⟩, d⟩
    change T.map (α_ A B D).hom
        (T.map (↾fun ab : A × B ↦ (ab, d)) (T.map (↾fun a : A ↦ (a, b)) c)) =
      T.map (↾fun a : A ↦ (a, (b, d))) c
    have h₁ : T.map (α_ A B D).hom
        (T.map (↾fun ab : A × B ↦ (ab, d)) (T.map (↾fun a : A ↦ (a, b)) c)) =
        (T.map (↾fun a : A ↦ (a, b)) ≫ T.map (↾fun ab : A × B ↦ (ab, d)) ≫
          T.map (α_ A B D).hom) c := rfl
    rw [h₁, ← T.map_comp, ← T.map_comp]
    rfl
  unit A B := by
    ext ⟨a, b⟩
    exact (ConcreteCategory.congr_hom (T.η.naturality (↾fun x : A ↦ (x, b))) a).symm
  mul A B := by
    ext ⟨cc, b⟩
    let pairB : A ⟶ A ⊗ B := ↾fun x : A ↦ (x, b)
    let appAB : T.obj A × B ⟶ T.obj (A × B) :=
      ↾fun p : T.obj A × B ↦ T.map (↾fun x : A ↦ (x, p.2)) p.1
    change T.map pairB (T.μ.app A cc) =
      T.μ.app (A × B) (T.map appAB (T.map (↾fun c : T.obj A ↦ (c, b)) cc))
    have hpair : (↾fun c : T.obj A ↦ (c, b)) ≫ appAB = T.map pairB := rfl
    have hcomp : T.map appAB (T.map (↾fun c : T.obj A ↦ (c, b)) cc) =
        T.map (T.map pairB) cc := by
      change (T.map (↾fun c : T.obj A ↦ (c, b)) ≫ T.map appAB) cc = _
      rw [← T.map_comp, hpair]
    rw [hcomp]
    exact (ConcreteCategory.congr_hom (T.μ.naturality pairB) cc).symm

@[simp]
lemma typeRightStrength_app_apply (T : Monad (Type u)) {X Y : Type u} (p : T.obj X × Y) :
    (dsimp% (typeRightStrength T).app X Y p) = T.map (↾fun x : X ↦ (x, p.2)) p.1 := by
  rfl

/-- Expresses `typeRightStrength T` via Kleisli bind:
`strength (c, y) = c >>= (fun x ↦ return (x, y))`. -/
theorem typeRightStrength_eq_monadBind (T : Monad (Type u)) {X Y : Type u}
    (c : T.obj X) (y : Y) :
    (dsimp% (typeRightStrength T).app X Y (c, y)) =
      monadBind T c (fun x ↦ T.η.app (X × Y) (x, y)) := by
  rw [typeRightStrength_app_apply, map_eq_monadBind_pure]
  rfl

/-- Every right tensorial strength on a `Type u` monad `T` coincides with `typeRightStrength T`:
on `Set`, tensorial strength is uniquely determined by naturality and the right-unitor axiom. -/
theorem eq_typeRightStrength (T : Monad (Type u)) (τ : T.RightStrength) :
    τ = typeRightStrength T := by
  ext X Y ⟨c, y⟩
  let constY : 𝟙_ (Type u) ⟶ Y := ↾fun _ ↦ y
  have hnat := ConcreteCategory.congr_hom (τ.naturality_right X constY) ((ρ_ (T.obj X)).inv c)
  have hunitor := ConcreteCategory.congr_hom (τ.rightUnitor X) ((ρ_ (T.obj X)).inv c)
  have hinj : (ρ_ X).inv ≫ (X ◁ constY) = ↾fun x : X ↦ (x, y) := rfl
  have hlhs : ((T.obj X ◁ constY) ≫ τ.app X Y) ((ρ_ (T.obj X)).inv c) =
      (ConcreteCategory.hom (τ.app X Y)).toFun (c, y) := rfl
  have hrhs : (τ.app X (𝟙_ (Type u)) ≫ T.map (X ◁ constY)) ((ρ_ (T.obj X)).inv c) =
      T.map (↾fun x : X ↦ (x, y)) c := by
    have hρ : (ρ_ X).hom ≫ (ρ_ X).inv = 𝟙 (X ⊗ 𝟙_ (Type u)) := Iso.hom_inv_id (ρ_ X)
    have hinv : T.map (ρ_ X).inv
        (T.map (ρ_ X).hom (τ.app X (𝟙_ (Type u)) ((ρ_ (T.obj X)).inv c))) =
        τ.app X (𝟙_ (Type u)) ((ρ_ (T.obj X)).inv c) := by
      change (T.map (ρ_ X).hom ≫ T.map (ρ_ X).inv)
          (τ.app X (𝟙_ (Type u)) ((ρ_ (T.obj X)).inv c)) = _
      rw [← T.map_comp, hρ, T.map_id]
      rfl
    have hunitor' : T.map (ρ_ X).hom (τ.app X (𝟙_ (Type u)) ((ρ_ (T.obj X)).inv c)) = c := by
      change (τ.app X (𝟙_ (Type u)) ≫ T.map (ρ_ X).hom) ((ρ_ (T.obj X)).inv c) = c
      exact hunitor
    change T.map (X ◁ constY) (τ.app X (𝟙_ (Type u)) ((ρ_ (T.obj X)).inv c)) = _
    rw [← hinv, hunitor']
    change (T.map (ρ_ X).inv ≫ T.map (X ◁ constY)) c = _
    rw [← T.map_comp, hinj]
  change (ConcreteCategory.hom (τ.app X Y)).toFun (c, y) =
    (ConcreteCategory.hom ((typeRightStrength T).app X Y)).toFun (c, y)
  rw [← hlhs, hnat, hrhs]
  rfl

/-- Uniqueness of right tensorial strength on any `Type u` monad `T`. -/
@[instance_reducible]
def uniqueTypeRightStrength (T : Monad (Type u)) : Unique T.RightStrength where
  default := typeRightStrength T
  uniq := eq_typeRightStrength T

end TypeKleisliAndStrength

end Papers.arxiv_2503_20024
